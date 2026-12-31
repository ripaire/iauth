// SPDX-License-Identifier: GPL-3.0-or-later
//
// Out-of-tree AuthKit / AppleAccount / Keychain / CDP / MobileActivation /
// App Store (AMS / Mescal / FairPlay guard / Storefront / MediaToken) compatibility
// tweak for iDroid. Talks to local idroid-anisetted (127.0.0.1:6969) over plain
// POSIX sockets so NSURLSession hooks never re-enter.

#include "function_hooks.h"
#include "jbroot.h"

#import <CommonCrypto/CommonDigest.h>
#import <Foundation/Foundation.h>
#import <Security/Security.h>
#import <UIKit/UIKit.h>  // Types only: UIKit isn't linked, as most of these processes have no UI.
#include <arpa/inet.h>
#include <atomic>
#include <cerrno>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <dlfcn.h>
#include <fcntl.h>
#include <mach-o/dyld.h>
#include <mach-o/fat.h>
#include <mach-o/loader.h>
#include <memory>
#include <netinet/in.h>
#include <objc/message.h>
#include <objc/runtime.h>
#include <pthread.h>
#include <string>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <unistd.h>
#include <unordered_map>
#include <vector>

@interface IDroidNoRedirectDelegate : NSObject <NSURLSessionTaskDelegate>
@end

// Stands in for the IXAppInstallCoordinator that AppInstallObserver reads the bundle ID from.
@interface IDroidProgressCoordinator : NSObject
@property (nonatomic, copy) NSString* bundleID;
@property (nonatomic, strong) NSUUID* uniqueIdentifier;
@end
@implementation IDroidProgressCoordinator
@end

// The parts of IXAppInstallCoordinator and IXPromisedStreamingZipTransfer used below.
@protocol IDroidInstallCoordinator
- (BOOL)hasAppAssetPromise;
- (BOOL)setAppAssetPromise:(id)promise error:(NSError* __autoreleasing*)error;
@end
@protocol IDroidZipPromise
- (instancetype)initWithName:(NSString*)name
                      client:(unsigned long long)client
         streamingZipOptions:(NSDictionary*)options
                 archiveSize:(unsigned long long)archiveSize
             diskSpaceNeeded:(unsigned long long)diskSpaceNeeded;
- (void)setPercentComplete:(double)fraction;
@end

@implementation IDroidNoRedirectDelegate
- (void)URLSession:(NSURLSession*)session
              task:(NSURLSessionTask*)task
willPerformHTTPRedirection:(NSHTTPURLResponse*)response
        newRequest:(NSURLRequest*)request
 completionHandler:(void (^)(NSURLRequest* _Nullable))completionHandler {
  (void)session;
  (void)task;
  (void)response;
  (void)request;
  if (completionHandler) completionHandler(nil);
}
@end

namespace {

#ifndef IDROID_PKG_VERSION
#define IDROID_PKG_VERSION "0.2.5"
#endif

constexpr uint16_t kDaemonPort = 6969;
constexpr uint16_t kNacRelayPort = 19836;
constexpr uint16_t kFairplayPort = 6968;
constexpr off_t kLogMaxBytes = 512 * 1024;
constexpr const char* kDefaultStorefront = "143465-19,29";  // CN App Store fallback when unsigned-in

static const char* const kAbsintheRequestsJSON =
    "[{\"criteria\":{\"path\":\"/buyProduct\",\"buyParams\":{\"addFunds\":\"true\"},\"host\":\"buy.itunes.apple.com\"},\"body\":true},"
    "{\"headers\":[\"X-Apple-I-Client-Time\"],\"criteria\":{\"regex\":\"^https://.*-?buy[.]itunes[.]apple[.]com.*/offers/device($|[?].*)\"},\"body\":true},"
    "{\"criteria\":{\"regex\":\"^(http|https)://.*-?buy[.]itunes[.]apple[.]com/commerce/adoption/eligibility.*\"},\"body\":true},"
    "{\"criteria\":{\"regex\":\"^(http|https)://.*-?buy[.]itunes[.]apple[.]com/WebObjects/MZFinance[.]woa/wa((/com[.]apple[.]jingle[.]app[.]finance[.]DirectAction)?)/adopt.*\"},\"body\":false,\"params\":[\"udid\",\"serial-no\"]},"
    "{\"criteria\":{\"regex\":\"^(http|https)://play[.]itunes[.]apple[.]com/WebObjects/MZPlay[.]woa/wa/eligibility/deviceAccountCheck.*\"},\"body\":true},"
    "{\"criteria\":{\"regex\":\"^(http|https)://musicstatus[.]itunes[.]apple[.]com/v1/eligibility/deviceAccountCheck.*\"},\"body\":true},"
    "{\"criteria\":{\"regex\":\"^(http|https)://mzstorekit(-sb)?[.]itunes[.]apple[.]com/inApps/v1/refund.*\"},\"body\":false,\"params\":[\"guid\"]},"
    "{\"criteria\":{\"path\":\"/v1/owl/signToken\",\"host\":\"news-client.apple.com\",\"params\":[\"udid\",\"serial-no\"]},\"body\":true},"
    "{\"criteria\":{\"path\":\"/account/reengagement/token/evaluate\"},\"body\":true},"
    "{\"criteria\":{\"path\":\"/adAttribution/reengagement/token/evaluate\"},\"body\":true},"
    "{\"criteria\":{\"regex\":\"^(http|https)://amp-api[.]apps-marketplace[.]apple[.]com/report/2/xp_app_install\"},\"body\":true}]";

char g_proc[64] = "?";
bool g_is_auth_proc = false;
bool g_is_store_proc = false;
bool g_is_appstore = false;
bool g_is_appstored = false;
bool g_is_installd = false;
bool g_is_preferences = false;
bool g_is_akd = false;
bool g_is_accountsd = false;
bool g_is_appleaccountd = false;
bool g_is_cdpd = false;
bool g_is_mad = false;
bool g_wants_baa_hooks = false;
bool g_wants_aa_hooks = false;
bool g_wants_icloud_align = false;
bool g_wants_aa_token_align = false;

NSString* g_storefront = nil;

pthread_mutex_t g_hook_mu = PTHREAD_MUTEX_INITIALIZER;
std::atomic<int> g_in_add_image_register{0};

pthread_mutex_t g_cache_mu = PTHREAD_MUTEX_INITIALIZER;
NSString* g_cached_device_id = nil;
NSString* g_cached_client_info = nil;
NSString* g_cached_md_lu = nil;
NSString* g_cached_serial_no = nil;
int64_t g_gsa_cache_ts_ms = 0;

const char* log_path() {
  static const char* const path = idroid_jbpath("/tmp/auth-compat.log");
  return path;
}

const char* log_backup_path() {
  static const char* const path = idroid_jbpath("/tmp/auth-compat.log.1");
  return path;
}

int64_t monotonic_ms() {
  struct timespec ts{};
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return static_cast<int64_t>(time(nullptr)) * 1000LL;
  return static_cast<int64_t>(ts.tv_sec) * 1000LL + static_cast<int64_t>(ts.tv_nsec / 1000000L);
}

void logf(const char* fmt, ...) {
  struct timeval tv{};
  gettimeofday(&tv, nullptr);
  struct tm tm_buf{};
  localtime_r(&tv.tv_sec, &tm_buf);

  char msg[1024];
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(msg, sizeof(msg), fmt, ap);
  va_end(ap);

  char line[1152];
  int n = snprintf(line, sizeof(line), "[%02d:%02d:%02d.%03d] [%s:%d] %s\n",
                   tm_buf.tm_hour, tm_buf.tm_min, tm_buf.tm_sec,
                   static_cast<int>(tv.tv_usec / 1000), g_proc, getpid(), msg);
  if (n <= 0) return;
  int fd = open(log_path(), O_WRONLY | O_CREAT | O_APPEND, 0666);
  if (fd >= 0) {
    struct stat st{};
    if (fstat(fd, &st) == 0 && st.st_size >= kLogMaxBytes) {
      close(fd);
      rename(log_path(), log_backup_path());
      fd = open(log_path(), O_WRONLY | O_CREAT | O_APPEND, 0666);
    }
    if (fd >= 0) {
      fchmod(fd, 0666);
      (void)write(fd, line, static_cast<size_t>(n));
      close(fd);
    }
  }
}

bool hook_method(const char* cls_name, const char* sel_name, bool is_class_method,
                 IMP replacement, IMP* orig_out) {
  Class cls = objc_getClass(cls_name);
  if (!cls) return false;
  SEL sel = sel_registerName(sel_name);
  Method m = is_class_method ? class_getClassMethod(cls, sel) : class_getInstanceMethod(cls, sel);
  if (!m) return false;
  IMP cur = method_getImplementation(m);
  if (cur == replacement) return false;
  IMP prev = method_setImplementation(m, replacement);
  if (orig_out) *orig_out = prev;
  return true;
}

typedef id (*objc_alloc_fn_t)(id, SEL) __attribute__((ns_returns_retained));
typedef id (*objc_init_fn_t)(__attribute__((ns_consumed)) id, SEL) __attribute__((ns_returns_retained));
typedef id (*objc_init1_fn_t)(__attribute__((ns_consumed)) id, SEL, id) __attribute__((ns_returns_retained));

// --- Plain POSIX HTTP client to 127.0.0.1:<port> ---

bool local_http_port(uint16_t port, const char* method, const char* path,
                     const char* content_type, const void* body, size_t body_len,
                     int* status_out, std::vector<uint8_t>& resp_out) {
  if (status_out) *status_out = 0;
  resp_out.clear();

  int fd = socket(AF_INET, SOCK_STREAM, 0);
  if (fd < 0) return false;
  struct timeval tv{35, 0};
  setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
  setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));

  struct sockaddr_in sin{};
  sin.sin_family = AF_INET;
  sin.sin_port = htons(port);
  sin.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (connect(fd, reinterpret_cast<struct sockaddr*>(&sin), sizeof(sin)) != 0) {
    close(fd);
    return false;
  }

  char hdr[512];
  int hlen = 0;
  if (content_type && content_type[0]) {
    hlen = snprintf(hdr, sizeof(hdr),
                    "%s %s HTTP/1.1\r\n"
                    "Host: 127.0.0.1:%u\r\n"
                    "Content-Type: %s\r\n"
                    "Content-Length: %zu\r\n"
                    "Connection: close\r\n\r\n",
                    method, path, port, content_type, body_len);
  } else {
    hlen = snprintf(hdr, sizeof(hdr),
                    "%s %s HTTP/1.1\r\n"
                    "Host: 127.0.0.1:%u\r\n"
                    "Content-Length: %zu\r\n"
                    "Connection: close\r\n\r\n",
                    method, path, port, body_len);
  }

  auto send_all = [fd](const uint8_t* p, size_t n) -> bool {
    while (n > 0) {
      ssize_t w = write(fd, p, n);
      if (w < 0 && errno == EINTR) continue;
      if (w <= 0) return false;
      p += w;
      n -= static_cast<size_t>(w);
    }
    return true;
  };
  if (!send_all(reinterpret_cast<const uint8_t*>(hdr), static_cast<size_t>(hlen)) ||
      (body_len > 0 && !send_all(static_cast<const uint8_t*>(body), body_len))) {
    close(fd);
    return false;
  }

  std::vector<uint8_t> raw;
  raw.reserve(4096);
  uint8_t tmp[4096];
  while (raw.size() < 1048576) {
    ssize_t r = read(fd, tmp, sizeof(tmp));
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) break;
    raw.insert(raw.end(), tmp, tmp + r);
  }
  close(fd);

  std::string_view sv(reinterpret_cast<const char*>(raw.data()), raw.size());
  size_t pos = sv.find("\r\n\r\n");
  if (pos == std::string_view::npos) return false;
  int st = 0;
  size_t sp = sv.find(' ');
  if (sp != std::string_view::npos && sp < pos) {
    st = atoi(sv.data() + sp + 1);
  }
  if (status_out) *status_out = st;
  resp_out.assign(raw.begin() + pos + 4, raw.end());
  return true;
}

bool local_http(const char* method, const char* path, const char* content_type,
                const void* body, size_t body_len, int* status_out,
                std::vector<uint8_t>& resp_out) {
  return local_http_port(kDaemonPort, method, path, content_type, body, body_len,
                         status_out, resp_out);
}

bool is_internal_key(NSString* k) {
  if (![k isKindOfClass:[NSString class]]) return true;
  return [k isEqualToString:@"ok"] || [k isEqualToString:@"mid"] ||
         [k isEqualToString:@"otp"] || [k isEqualToString:@"routing"] ||
         [k hasPrefix:@"X-Idroid-"] || [k hasPrefix:@"_"];
}

uint64_t parse_u64_obj(id obj) {
  if ([obj isKindOfClass:[NSNumber class]]) return [(NSNumber*)obj unsignedLongLongValue];
  if ([obj isKindOfClass:[NSString class]]) {
    const char* s = [(NSString*)obj UTF8String];
    return s ? strtoull(s, nullptr, 10) : 0ULL;
  }
  return 0ULL;
}

NSDictionary* fetch_anisette_json(bool force_reprovision = false) {
  int st = 0;
  std::vector<uint8_t> body;
  const char* path = force_reprovision ? "/reprovision" : "/v1/anisette";
  if (!local_http("GET", path, nullptr, nullptr, 0, &st, body) || st != 200 || body.empty()) {
    logf("anisette HTTP %s failed status=%d bytes=%zu", path, st, body.size());
    return nil;
  }
  NSData* d = [NSData dataWithBytes:body.data() length:body.size()];
  id obj = [NSJSONSerialization JSONObjectWithData:d options:0 error:nil];
  if (![obj isKindOfClass:[NSDictionary class]]) return nil;
  NSDictionary* dict = (NSDictionary*)obj;

  NSString* did = dict[@"X-Idroid-GSA-Device-Id"];
  NSString* ci = dict[@"X-Idroid-GSA-Client-Info"];
  NSString* lu = dict[@"X-Apple-I-MD-LU"];
  NSString* srl = dict[@"X-Apple-I-SRL-NO"];
  pthread_mutex_lock(&g_cache_mu);
  if ([did isKindOfClass:[NSString class]] && did.length > 0) g_cached_device_id = [did copy];
  if ([ci isKindOfClass:[NSString class]] && ci.length > 0) g_cached_client_info = [ci copy];
  if ([lu isKindOfClass:[NSString class]] && lu.length > 0) g_cached_md_lu = [lu copy];
  if ([srl isKindOfClass:[NSString class]] && srl.length > 0) g_cached_serial_no = [srl copy];
  g_gsa_cache_ts_ms = monotonic_ms();
  pthread_mutex_unlock(&g_cache_mu);
  return dict;
}

bool get_cached_gsa_identity(NSString* __autoreleasing* ciOut,
                             NSString* __autoreleasing* didOut,
                             NSString* __autoreleasing* luOut,
                             NSString* __autoreleasing* srlOut = nullptr) {
  int64_t now = monotonic_ms();
  pthread_mutex_lock(&g_cache_mu);
  bool fresh = (g_gsa_cache_ts_ms > 0 && (now - g_gsa_cache_ts_ms) < 60000LL &&
                g_cached_client_info.length > 0 && g_cached_device_id.length > 0);
  NSString* ci = fresh ? g_cached_client_info : nil;
  NSString* did = fresh ? g_cached_device_id : nil;
  NSString* lu = fresh ? g_cached_md_lu : nil;
  NSString* srl = fresh ? g_cached_serial_no : nil;
  pthread_mutex_unlock(&g_cache_mu);
  if (fresh) {
    if (ciOut) *ciOut = ci;
    if (didOut) *didOut = did;
    if (luOut) *luOut = lu;
    if (srlOut) *srlOut = srl;
    return true;
  }
  NSDictionary* hdrs = fetch_anisette_json(false);
  if (!hdrs) return false;
  ci = hdrs[@"X-Idroid-GSA-Client-Info"];
  did = hdrs[@"X-Idroid-GSA-Device-Id"];
  lu = hdrs[@"X-Apple-I-MD-LU"];
  srl = hdrs[@"X-Apple-I-SRL-NO"];
  if (![ci isKindOfClass:[NSString class]] || ci.length == 0 ||
      ![did isKindOfClass:[NSString class]] || did.length == 0) {
    return false;
  }
  if (ciOut) *ciOut = ci;
  if (didOut) *didOut = did;
  if (luOut) *luOut = ([lu isKindOfClass:[NSString class]] && lu.length > 0) ? lu : nil;
  if (srlOut) *srlOut = ([srl isKindOfClass:[NSString class]] && srl.length > 0) ? srl : nil;
  return true;
}

id build_ak_anisette_data(NSDictionary* json) {
  if (!json) return nil;
  Class cls = objc_getClass("AKAnisetteData");
  if (!cls) return nil;
  NSString* mid = json[@"X-Apple-I-MD-M"];
  NSString* otp = json[@"X-Apple-I-MD"];
  if (![mid isKindOfClass:[NSString class]] || mid.length == 0 ||
      ![otp isKindOfClass:[NSString class]] || otp.length == 0) {
    return nil;
  }
  uint64_t rinfo = parse_u64_obj(json[@"X-Apple-I-MD-RINFO"]);
  id allocObj = ((objc_alloc_fn_t)objc_msgSend)((id)cls, sel_registerName("alloc"));
  id data = allocObj ? ((objc_init_fn_t)objc_msgSend)(allocObj, sel_registerName("init")) : nil;
  if (!data) return nil;
  ((void (*)(id, SEL, id))objc_msgSend)(data, sel_registerName("setMachineID:"), mid);
  ((void (*)(id, SEL, id))objc_msgSend)(data, sel_registerName("setOneTimePassword:"), otp);
  ((void (*)(id, SEL, uint64_t))objc_msgSend)(data, sel_registerName("setRoutingInfo:"), rinfo);
  return data;
}

id build_ak_attestation_data(NSDictionary* hdrs) {
  if (!hdrs) return nil;
  Class cls = objc_getClass("AKAttestationData");
  if (!cls) return nil;
  NSMutableDictionary* att = [NSMutableDictionary dictionaryWithCapacity:4];
  for (NSString* k in @[@"X-Apple-I-MD", @"X-Apple-I-MD-M", @"X-Apple-I-MD-RINFO", @"X-Apple-I-MD-LU"]) {
    id v = hdrs[k];
    if ([v isKindOfClass:[NSString class]] && [(NSString*)v length] > 0) att[k] = v;
  }
  if (!att[@"X-Apple-I-MD"] || !att[@"X-Apple-I-MD-M"]) return nil;
  id allocObj = ((objc_alloc_fn_t)objc_msgSend)((id)cls, sel_registerName("alloc"));
  return allocObj ? ((objc_init1_fn_t)objc_msgSend)(allocObj, sel_registerName("initWithDictionary:"), att) : nil;
}

id build_ak_baa_attestation_data(NSDictionary* hdrs) {
  id akd = build_ak_anisette_data(hdrs);
  if (!akd) return nil;
  Class cls = objc_getClass("AKBAAAttestationData");
  if (!cls) return nil;
  id allocObj = ((objc_alloc_fn_t)objc_msgSend)((id)cls, sel_registerName("alloc"));
  id baa = allocObj ? ((objc_init_fn_t)objc_msgSend)(allocObj, sel_registerName("init")) : nil;
  if (!baa) return nil;
  SEL updSel = sel_registerName("updateFromAnisetteData:");
  if ([baa respondsToSelector:updSel]) {
    ((void (*)(id, SEL, id))objc_msgSend)(baa, updSel, akd);
  } else {
    ((void (*)(id, SEL, id))objc_msgSend)(baa, sel_registerName("setMachineID:"), hdrs[@"X-Apple-I-MD-M"]);
    ((void (*)(id, SEL, id))objc_msgSend)(baa, sel_registerName("setOneTimePassword:"), hdrs[@"X-Apple-I-MD"]);
    ((void (*)(id, SEL, uint64_t))objc_msgSend)(baa, sel_registerName("setRoutingInfo:"),
                                                parse_u64_obj(hdrs[@"X-Apple-I-MD-RINFO"]));
  }
  SEL exclSel = sel_registerName("setClientOrHostExcludesBAA:");
  if ([baa respondsToSelector:exclSel]) {
    ((void (*)(id, SEL, BOOL))objc_msgSend)(baa, exclSel, YES);
  }
  return baa;
}

id fetch_ak_anisette_data(const char* caller) {
  NSDictionary* j = fetch_anisette_json(false);
  id data = build_ak_anisette_data(j);
  static std::atomic<uint32_t> s_cnt{0};
  uint32_t c = s_cnt.fetch_add(1, std::memory_order_relaxed) + 1;
  if (c <= 12 || (c % 25) == 0) {
    logf("%s -> AKAnisetteData #%u ok=%d", caller, c, data != nil ? 1 : 0);
  }
  return data;
}

bool url_is_gsa_host(NSString* urlStr) {
  if (![urlStr isKindOfClass:[NSString class]] || urlStr.length < 16) return false;
  NSURL* u = [NSURL URLWithString:urlStr];
  if (!u || ![u.scheme.lowercaseString isEqualToString:@"https"]) return false;
  NSString* host = u.host.lowercaseString;
  if (!host) return false;
  return [host isEqualToString:@"gsa.apple.com"] ||
         [host isEqualToString:@"gsas.apple.com"] ||
         [host isEqualToString:@"idmsa.apple.com"] ||
         [host isEqualToString:@"appleid.apple.com"] ||
         [host hasSuffix:@".appleid.apple.com"];
}

bool url_is_icloud_host(NSString* urlStr) {
  if (![urlStr isKindOfClass:[NSString class]] || urlStr.length < 16) return false;
  NSURL* u = [NSURL URLWithString:urlStr];
  if (!u || ![u.scheme.lowercaseString isEqualToString:@"https"]) return false;
  NSString* host = u.host.lowercaseString;
  if (!host) return false;
  return [host isEqualToString:@"icloud.com"] || [host hasSuffix:@".icloud.com"] ||
         [host isEqualToString:@"icloud.com.cn"] || [host hasSuffix:@".icloud.com.cn"];
}

// Where accountsd fetches the service tokens again when it renews an Apple Account in the background.
static NSString* const kPrefpaneDelegatesPath = @"/setup/prefpane/loginDelegates";

bool url_is_aa_token_exchange(NSString* urlStr) {
  if (!url_is_icloud_host(urlStr)) return false;
  NSURL* u = [NSURL URLWithString:urlStr];
  NSString* host = u.host.lowercaseString;
  NSString* path = u.path;
  if (!host || !path) return false;
  if (![host isEqualToString:@"setup.icloud.com"] && ![host isEqualToString:@"setup.icloud.com.cn"]) {
    return false;
  }
  return [path hasPrefix:@"/setup/iosbuddy/loginDelegates"] ||
         [path hasPrefix:kPrefpaneDelegatesPath] ||
         [path hasPrefix:@"/setup/signin/v2/login"] ||
         [path hasPrefix:@"/setup/account/loginOrCreateAccount"];
}

bool url_wants_aligned_identity(NSString* urlStr) {
  if (url_is_gsa_host(urlStr)) return true;
  return g_wants_icloud_align && url_is_icloud_host(urlStr);
}

void dict_set_ci(NSMutableDictionary* dict, NSString* key, id val) {
  if (!dict || !key) return;
  NSMutableArray<NSString*>* dups = nil;
  for (id ek in dict) {
    if ([ek isKindOfClass:[NSString class]] &&
        [(NSString*)ek caseInsensitiveCompare:key] == NSOrderedSame &&
        ![(NSString*)ek isEqualToString:key]) {
      if (!dups) dups = [NSMutableArray arrayWithCapacity:2];
      [dups addObject:(NSString*)ek];
    }
  }
  for (NSString* dk in dups) [dict removeObjectForKey:dk];
  if (val != nil) dict[key] = val;
}

id dict_get_ci(NSDictionary* dict, NSString* key) {
  if (!dict || !key) return nil;
  id v = dict[key];
  if (v) return v;
  for (id ek in dict) {
    if ([ek isKindOfClass:[NSString class]] &&
        [(NSString*)ek caseInsensitiveCompare:key] == NSOrderedSame) {
      return dict[ek];
    }
  }
  return nil;
}

void apply_gsa_identity_to_mreq(NSMutableURLRequest* mreq, NSDictionary* hdrs, const char* tag) {
  if (!mreq) return;
  NSString* urlStr = mreq.URL.absoluteString;
  if (!url_wants_aligned_identity(urlStr)) return;

  bool isIcloud = url_is_icloud_host(urlStr);
  NSString* ci = nil;
  NSString* did = nil;
  NSString* lu = nil;
  NSString* srl = nil;
  if (hdrs) {
    ci = hdrs[@"X-Idroid-GSA-Client-Info"];
    did = hdrs[@"X-Idroid-GSA-Device-Id"];
    lu = hdrs[@"X-Apple-I-MD-LU"];
    srl = hdrs[@"X-Apple-I-SRL-NO"];
  }
  if (!ci || !did || !srl) (void)get_cached_gsa_identity(&ci, &did, &lu, &srl);
  if (![ci isKindOfClass:[NSString class]] || ci.length == 0 ||
      ![did isKindOfClass:[NSString class]] || did.length == 0) {
    return;
  }
  [mreq setValue:ci forHTTPHeaderField:@"X-MMe-Client-Info"];
  [mreq setValue:did forHTTPHeaderField:@"X-Mme-Device-Id"];
  [mreq setValue:did forHTTPHeaderField:@"X-Apple-I-Provisioning-Device-Id"];
  if (isIcloud) {
    [mreq setValue:did forHTTPHeaderField:@"Device-UDID"];
    [mreq setValue:did forHTTPHeaderField:@"X-Apple-Device-Id"];
    if ([mreq valueForHTTPHeaderField:@"X-Client-UDID"] != nil) {
      [mreq setValue:did forHTTPHeaderField:@"X-Client-UDID"];
    }
  }
  if ([lu isKindOfClass:[NSString class]] && lu.length > 0) {
    [mreq setValue:lu forHTTPHeaderField:@"X-Apple-I-MD-LU"];
  }
  if ([srl isKindOfClass:[NSString class]] && srl.length > 0) {
    [mreq setValue:srl forHTTPHeaderField:@"X-Apple-I-SRL-NO"];
  }
  static std::atomic<uint32_t> s_align_log{0};
  if (s_align_log.fetch_add(1, std::memory_order_relaxed) < 20) {
    logf("aligned %s host=%s path=%s", tag,
         mreq.URL.host.UTF8String ?: "?", mreq.URL.path.UTF8String ?: "/");
  }
}

// ============================================================================
// PART 1: AuthKit / BAA / AIASSession / AppleAccount hooks
// ============================================================================

static __thread int t_in_baa_hook = 0;

bool baa_has_mid_otp(id obj) {
  if (!obj) return false;
  SEL midSel = sel_registerName("machineID");
  SEL otpSel = sel_registerName("oneTimePassword");
  if (![obj respondsToSelector:midSel] || ![obj respondsToSelector:otpSel]) return false;
  id mid = ((id (*)(id, SEL))objc_msgSend)(obj, midSel);
  id otp = ((id (*)(id, SEL))objc_msgSend)(obj, otpSel);
  return [mid isKindOfClass:[NSString class]] && [(NSString*)mid length] > 0 &&
         [otp isKindOfClass:[NSString class]] && [(NSString*)otp length] > 0;
}

void baa_fill_from_hdrs(id baa, NSDictionary* hdrs) {
  if (!baa || !hdrs) return;
  id mid = hdrs[@"X-Apple-I-MD-M"];
  id otp = hdrs[@"X-Apple-I-MD"];
  if (![mid isKindOfClass:[NSString class]] || [(NSString*)mid length] == 0 ||
      ![otp isKindOfClass:[NSString class]] || [(NSString*)otp length] == 0) {
    return;
  }
  uint64_t rinfo = parse_u64_obj(hdrs[@"X-Apple-I-MD-RINFO"]);
  SEL setMid = sel_registerName("setMachineID:");
  SEL setOtp = sel_registerName("setOneTimePassword:");
  SEL setRi = sel_registerName("setRoutingInfo:");
  SEL setExcl = sel_registerName("setClientOrHostExcludesBAA:");
  if ([baa respondsToSelector:setMid]) ((void (*)(id, SEL, id))objc_msgSend)(baa, setMid, mid);
  if ([baa respondsToSelector:setOtp]) ((void (*)(id, SEL, id))objc_msgSend)(baa, setOtp, otp);
  if ([baa respondsToSelector:setRi]) ((void (*)(id, SEL, uint64_t))objc_msgSend)(baa, setRi, rinfo);
  if ([baa respondsToSelector:setExcl]) ((void (*)(id, SEL, BOOL))objc_msgSend)(baa, setExcl, YES);
}

static BOOL (*orig_ak_device_strong_id)(id, SEL) = nullptr;
static BOOL hook_ak_device_strong_id(id, SEL) { return NO; }

static void (*orig_ak_should_exclude_baa)(id, SEL, id, id, void (^)(BOOL, NSError*)) = nullptr;
static void hook_ak_should_exclude_baa(id, SEL, id, id, void (^completion)(BOOL, NSError*)) {
  if (!completion) return;
  void (^cb)(BOOL, NSError*) = [completion copy];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{ cb(YES, nil); });
}

static BOOL (*orig_nat_vm_baa_exempt)(id, SEL) = nullptr;
static BOOL hook_nat_vm_baa_exempt(id, SEL) { return YES; }

static void (*orig_baa_update_from_anisette)(id, SEL, id) = nullptr;
static void hook_baa_update_from_anisette(id self, SEL _cmd, id anisetteData) {
  if (t_in_baa_hook > 0) {
    if (orig_baa_update_from_anisette) orig_baa_update_from_anisette(self, _cmd, anisetteData);
    return;
  }
  t_in_baa_hook++;
  NSDictionary* hdrs = nil;
  id useData = anisetteData;
  if (!baa_has_mid_otp(useData)) {
    hdrs = fetch_anisette_json(false);
    id made = build_ak_anisette_data(hdrs);
    if (made) useData = made;
  }
  if (orig_baa_update_from_anisette) orig_baa_update_from_anisette(self, _cmd, useData);
  if (!baa_has_mid_otp(self)) {
    if (!hdrs) hdrs = fetch_anisette_json(false);
    baa_fill_from_hdrs(self, hdrs);
  }
  t_in_baa_hook--;
}

static void (*orig_baa_encode_with_coder)(id, SEL, id) = nullptr;
static void hook_baa_encode_with_coder(id self, SEL _cmd, id coder) {
  if (t_in_baa_hook == 0 && !baa_has_mid_otp(self)) {
    t_in_baa_hook++;
    baa_fill_from_hdrs(self, fetch_anisette_json(false));
    t_in_baa_hook--;
  }
  if (orig_baa_encode_with_coder) orig_baa_encode_with_coder(self, _cmd, coder);
}

static NSDictionary* (*orig_baa_all_headers)(id, SEL) = nullptr;
static NSDictionary* hook_baa_all_headers(id self, SEL _cmd) {
  if (t_in_baa_hook > 0) {
    return orig_baa_all_headers ? orig_baa_all_headers(self, _cmd) : nil;
  }
  t_in_baa_hook++;
  NSDictionary* hdrs = nil;
  if (!baa_has_mid_otp(self)) {
    hdrs = fetch_anisette_json(false);
    baa_fill_from_hdrs(self, hdrs);
  }
  NSDictionary* origDict = orig_baa_all_headers ? orig_baa_all_headers(self, _cmd) : nil;
  bool origIsDict = [origDict isKindOfClass:[NSDictionary class]];
  bool hasMd = origIsDict && [origDict[@"X-Apple-I-MD"] isKindOfClass:[NSString class]] &&
               [(NSString*)origDict[@"X-Apple-I-MD"] length] > 0;
  bool hasMdm = origIsDict && [origDict[@"X-Apple-I-MD-M"] isKindOfClass:[NSString class]] &&
                [(NSString*)origDict[@"X-Apple-I-MD-M"] length] > 0;
  bool hasRinfo = origIsDict && origDict[@"X-Apple-I-MD-RINFO"] != nil;

  NSDictionary* res = origDict;
  if (!origIsDict || !hasMd || !hasMdm || !hasRinfo) {
    if (!hdrs) hdrs = fetch_anisette_json(false);
    if (hdrs) {
      NSMutableDictionary* merged = origIsDict
          ? [NSMutableDictionary dictionaryWithDictionary:origDict]
          : [NSMutableDictionary dictionaryWithCapacity:hdrs.count];
      for (NSString* k in hdrs) {
        if (is_internal_key(k)) continue;
        id v = hdrs[k];
        if ([v isKindOfClass:[NSString class]] && [(NSString*)v length] > 0) merged[k] = v;
      }
      res = [merged copy];
    }
  }
  t_in_baa_hook--;
  return res;
}

static void reply_anisette_async(const char* caller, void (^completion)(id, NSError*)) {
  if (!completion) return;
  void (^cb)(id, NSError*) = [completion copy];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    id data = fetch_ak_anisette_data(caller);
    if (data) {
      cb(data, nil);
    } else {
      cb(nil, [NSError errorWithDomain:@"AKAnisetteError" code:-8004 userInfo:nil]);
    }
  });
}

static void reply_ok_bool_async(void (^completion)(BOOL, NSError*), BOOL ok) {
  if (!completion) return;
  void (^cb)(BOOL, NSError*) = [completion copy];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{ cb(ok, nil); });
}

static void reply_ok_err_async(void (^completion)(NSError*)) {
  if (!completion) return;
  void (^cb)(NSError*) = [completion copy];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{ cb(nil); });
}

// AKNativeAnisetteService
static void (*orig_nat_fetch)(id, SEL, BOOL, void (^)(id, NSError*)) = nullptr;
static void hook_nat_fetch(id, SEL, BOOL, void (^completion)(id, NSError*)) {
  reply_anisette_async("AKNativeAnisetteService.fetch", completion);
}

static void (*orig_nat_prov)(id, SEL, void (^)(BOOL, NSError*)) = nullptr;
static void hook_nat_prov(id, SEL, void (^completion)(BOOL, NSError*)) {
  if (!completion) return;
  void (^cb)(BOOL, NSError*) = [completion copy];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    id data = fetch_ak_anisette_data("provision");
    cb(data != nil, data ? nil : [NSError errorWithDomain:@"AKAnisetteError" code:-8004 userInfo:nil]);
  });
}

static std::atomic<int64_t> g_last_reprov_ms{0};

static bool trigger_anisette_reprovision(const char* reason) {
  int64_t now = monotonic_ms();
  int64_t prev = g_last_reprov_ms.load(std::memory_order_acquire);
  if (prev > 0 && (now - prev) < 15000LL) {
    return fetch_anisette_json(false) != nil;
  }
  if (!g_last_reprov_ms.compare_exchange_strong(prev, now, std::memory_order_acq_rel)) {
    return fetch_anisette_json(false) != nil;
  }
  NSDictionary* j = fetch_anisette_json(true);
  logf("reprovision (%s) -> ok=%d", reason, j != nil ? 1 : 0);
  return j != nil;
}

// GSA can answer a request with "provision again" (HTTP 433) or "sync" (434). AuthKit then erases or
// syncs, and sends the same request once more, for as long as it is told that this went well. If GSA
// does not take the new identity either, that never ends: hundreds of requests a minute, a new
// identity every 15 s, and a sign-in sheet that only spins. So a run of such orders gets one new
// identity, longer and longer waits, and in the end an error, which ends the request.
constexpr int64_t kResetRunGapMs = 60000;  // without an order for this long, the next one starts a run
constexpr uint32_t kResetRunMax = 6;       // orders carried out in a run, after 0, 1, 2, 4, 8, 16 s

static pthread_mutex_t g_reset_mu = PTHREAD_MUTEX_INITIALIZER;
static int64_t g_last_reset_ms = 0;
static uint32_t g_reset_run = 0;

static void answer_anisette_reset(const char* reason, void (^completion)(BOOL, NSError*)) {
  if (!completion) return;
  void (^cb)(BOOL, NSError*) = [completion copy];
  int64_t now = monotonic_ms();
  pthread_mutex_lock(&g_reset_mu);
  if (g_last_reset_ms == 0 || now - g_last_reset_ms > kResetRunGapMs) g_reset_run = 0;
  g_last_reset_ms = now;
  uint32_t run = ++g_reset_run;
  bool give_up = run > kResetRunMax;
  if (give_up) g_reset_run = 0;  // the next attempt is a new run
  pthread_mutex_unlock(&g_reset_mu);

  dispatch_queue_t q = dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0);
  if (give_up) {
    logf("%s: GSA refused the identity %u times in a row, giving up", reason, run);
    dispatch_async(q, ^{
      cb(NO, [NSError errorWithDomain:@"AKAnisetteError" code:-8004 userInfo:nil]);
    });
    return;
  }
  if (run == 1) {
    dispatch_async(q, ^{ cb(trigger_anisette_reprovision(reason) ? YES : NO, nil); });
    return;
  }
  int64_t wait_s = 1LL << (run - 2);
  logf("%s: order %u in a row, keeping the identity, retry in %lld s", reason, run,
       static_cast<long long>(wait_s));
  dispatch_after(dispatch_time(DISPATCH_TIME_NOW, wait_s * static_cast<int64_t>(NSEC_PER_SEC)), q, ^{
    cb(fetch_anisette_json(false) != nil ? YES : NO, nil);
  });
}

static void (*orig_nat_sync)(id, SEL, id, void (^)(BOOL, NSError*)) = nullptr;
static void hook_nat_sync(id, SEL, id, void (^completion)(BOOL, NSError*)) {
  answer_anisette_reset("nat_sync", completion);
}

static void (*orig_nat_erase)(id, SEL, void (^)(BOOL, NSError*)) = nullptr;
static void hook_nat_erase(id, SEL, void (^completion)(BOOL, NSError*)) {
  answer_anisette_reset("nat_erase", completion);
}

static void (*orig_nat_legacy)(id, SEL, id, void (^)(id, NSError*)) = nullptr;
static void hook_nat_legacy(id, SEL, id, void (^completion)(id, NSError*)) {
  reply_anisette_async("AKNativeAnisetteService.legacy", completion);
}

static void (*orig_nat_att)(id, SEL, id, void (^)(id, NSError*)) = nullptr;
static void hook_nat_att(id, SEL, id, void (^completion)(id, NSError*)) {
  if (!completion) return;
  void (^cb)(id, NSError*) = [completion copy];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    id baa = build_ak_baa_attestation_data(fetch_anisette_json(false));
    static std::atomic<uint32_t> s_cnt{0};
    uint32_t c = s_cnt.fetch_add(1, std::memory_order_relaxed) + 1;
    if (c <= 5 || (c % 50) == 0 || baa == nil) {
      logf("AKNativeAnisetteService.fetchAttestationData #%u -> baa=%d", c, baa != nil ? 1 : 0);
    }
    cb(baa, nil);
  });
}

// AKAnisetteProvisioningService
static void (*orig_svc_fetch_ctx)(id, SEL, id, BOOL, void (^)(id, NSError*)) = nullptr;
static void hook_svc_fetch_ctx(id, SEL, id, BOOL, void (^completion)(id, NSError*)) {
  reply_anisette_async("AKAnisetteProvisioningService.fetchCtx", completion);
}

static void (*orig_svc_fetch_dev)(id, SEL, BOOL, id, void (^)(id, NSError*)) = nullptr;
static void hook_svc_fetch_dev(id, SEL, BOOL, id, void (^completion)(id, NSError*)) {
  reply_anisette_async("AKAnisetteProvisioningService.fetchDev", completion);
}

static void (*orig_svc_prov_ctx)(id, SEL, id, void (^)(BOOL, NSError*)) = nullptr;
static void hook_svc_prov_ctx(id self, SEL _cmd, id, void (^completion)(BOOL, NSError*)) {
  hook_nat_prov(self, _cmd, completion);
}

static void (*orig_svc_prov_dev)(id, SEL, id, void (^)(BOOL, NSError*)) = nullptr;
static void hook_svc_prov_dev(id self, SEL _cmd, id, void (^completion)(BOOL, NSError*)) {
  hook_nat_prov(self, _cmd, completion);
}

static void (*orig_svc_sync_ctx)(id, SEL, id, id, void (^)(BOOL, NSError*)) = nullptr;
static void hook_svc_sync_ctx(id, SEL, id, id, void (^completion)(BOOL, NSError*)) {
  answer_anisette_reset("svc_sync_ctx", completion);
}

static void (*orig_svc_sync_dev)(id, SEL, id, id, void (^)(BOOL, NSError*)) = nullptr;
static void hook_svc_sync_dev(id, SEL, id, id, void (^completion)(BOOL, NSError*)) {
  answer_anisette_reset("svc_sync_dev", completion);
}

static void (*orig_svc_erase_dev)(id, SEL, id, void (^)(BOOL, NSError*)) = nullptr;
static void hook_svc_erase_dev(id self, SEL _cmd, id, void (^completion)(BOOL, NSError*)) {
  hook_nat_erase(self, _cmd, completion);
}

static void (*orig_svc_reset_id)(id, SEL, void (^)(NSError*)) = nullptr;
static void hook_svc_reset_id(id, SEL, void (^completion)(NSError*)) {
  if (!completion) return;
  void (^cb)(NSError*) = [completion copy];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    (void)trigger_anisette_reprovision("svc_reset_id");
    cb(nil);
  });
}

// Daemon protocol signature takes (uint64_t, NSError*)!
static void (*orig_svc_time_adj)(id, SEL, id, void (^)(uint64_t, NSError*)) = nullptr;
static void hook_svc_time_adj(id, SEL, id, void (^completion)(uint64_t, NSError*)) {
  if (!completion) return;
  void (^cb)(uint64_t, NSError*) = [completion copy];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{ cb(1ULL, nil); });
}

static void (*orig_svc_refresh_baa)(id, SEL, void (^)(NSError*)) = nullptr;
static void hook_svc_refresh_baa(id, SEL, void (^completion)(NSError*)) {
  reply_ok_err_async(completion);
}

static void (*orig_svc_legacy_dev)(id, SEL, id, id, void (^)(id, NSError*)) = nullptr;
static void hook_svc_legacy_dev(id, SEL, id, id, void (^completion)(id, NSError*)) {
  reply_anisette_async("AKAnisetteProvisioningService.legacyDev", completion);
}

static void (*orig_svc_legacy_ctx)(id, SEL, id, id, void (^)(id, NSError*)) = nullptr;
static void hook_svc_legacy_ctx(id, SEL, id, id, void (^completion)(id, NSError*)) {
  reply_anisette_async("AKAnisetteProvisioningService.legacyCtx", completion);
}

static void (*orig_svc_att_req)(id, SEL, id, void (^)(id, NSError*)) = nullptr;
static void hook_svc_att_req(id, SEL, id, void (^completion)(id, NSError*)) {
  if (!completion) return;
  void (^cb)(id, NSError*) = [completion copy];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    id baa = build_ak_baa_attestation_data(fetch_anisette_json(false));
    static std::atomic<uint32_t> s_cnt{0};
    uint32_t c = s_cnt.fetch_add(1, std::memory_order_relaxed) + 1;
    if (c <= 5 || (c % 100) == 0 || baa == nil) {
      logf("AKAnisetteProvisioningService.attestationReq #%u -> baa=%d", c, baa != nil ? 1 : 0);
    }
    cb(baa, nil);
  });
}

static void (*orig_svc_att_dev)(id, SEL, id, id, void (^)(id, NSError*)) = nullptr;
static void hook_svc_att_dev(id, SEL, id, id, void (^completion)(id, NSError*)) {
  if (!completion) return;
  void (^cb)(id, NSError*) = [completion copy];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    id att = build_ak_attestation_data(fetch_anisette_json(false));
    static std::atomic<uint32_t> s_cnt{0};
    uint32_t c = s_cnt.fetch_add(1, std::memory_order_relaxed) + 1;
    if (c <= 5 || (c % 50) == 0 || att == nil) {
      logf("AKAnisetteProvisioningService.attestationDev #%u -> att=%d", c, att != nil ? 1 : 0);
    }
    cb(att, nil);
  });
}

// AKAnisetteProvisioningController (public + private selectors)
static id (*orig_apc_data_err)(id, SEL, NSError* __autoreleasing*) = nullptr;
static id hook_apc_data_err(id, SEL, NSError* __autoreleasing* error) {
  id data = fetch_ak_anisette_data("APC.dataErr");
  if (error) *error = data ? nil : [NSError errorWithDomain:@"AKAnisetteError" code:-8004 userInfo:nil];
  return data;
}

static void (*orig_apc_data_comp)(id, SEL, void (^)(id, NSError*)) = nullptr;
static void hook_apc_data_comp(id, SEL, void (^completion)(id, NSError*)) {
  reply_anisette_async("APC.dataComp", completion);
}

static id (*orig_apc_req_err)(id, SEL, id, NSError* __autoreleasing*) = nullptr;
static id hook_apc_req_err(id, SEL, id, NSError* __autoreleasing* error) {
  id data = fetch_ak_anisette_data("APC.reqErr");
  if (error) *error = data ? nil : [NSError errorWithDomain:@"AKAnisetteError" code:-8004 userInfo:nil];
  return data;
}

static void (*orig_apc_req_comp)(id, SEL, id, void (^)(id, NSError*)) = nullptr;
static void hook_apc_req_comp(id, SEL, id, void (^completion)(id, NSError*)) {
  reply_anisette_async("APC.reqComp", completion);
}

static id (*orig_apc_fetch_err)(id, SEL, BOOL, NSError* __autoreleasing*) = nullptr;
static id hook_apc_fetch_err(id, SEL, BOOL, NSError* __autoreleasing* error) {
  id data = fetch_ak_anisette_data("APC.fetchErr");
  if (error) *error = data ? nil : [NSError errorWithDomain:@"AKAnisetteError" code:-8004 userInfo:nil];
  return data;
}

static void (*orig_apc_fetch_comp)(id, SEL, BOOL, void (^)(id, NSError*)) = nullptr;
static void hook_apc_fetch_comp(id, SEL, BOOL, void (^completion)(id, NSError*)) {
  reply_anisette_async("APC.fetchComp", completion);
}

static id (*orig_apc_ifetch_err)(id, SEL, BOOL, NSError* __autoreleasing*) = nullptr;
static id hook_apc_ifetch_err(id, SEL, BOOL, NSError* __autoreleasing* error) {
  id data = fetch_ak_anisette_data("APC._fetchErr");
  if (error) *error = data ? nil : [NSError errorWithDomain:@"AKAnisetteError" code:-8004 userInfo:nil];
  return data;
}

static void (*orig_apc_ifetch_comp)(id, SEL, BOOL, void (^)(id, NSError*)) = nullptr;
static void hook_apc_ifetch_comp(id, SEL, BOOL, void (^completion)(id, NSError*)) {
  reply_anisette_async("APC._fetchComp", completion);
}

static void (*orig_apc_legacy_comp)(id, SEL, id, void (^)(id, NSError*)) = nullptr;
static void hook_apc_legacy_comp(id, SEL, id, void (^completion)(id, NSError*)) {
  reply_anisette_async("APC.legacyComp", completion);
}

static void (*orig_apc_sync_comp)(id, SEL, id, void (^)(BOOL, NSError*)) = nullptr;
static void hook_apc_sync_comp(id, SEL, id, void (^completion)(BOOL, NSError*)) {
  answer_anisette_reset("apc_sync_comp", completion);
}

static void (*orig_apc_erase_comp)(id, SEL, void (^)(BOOL, NSError*)) = nullptr;
static void hook_apc_erase_comp(id self, SEL _cmd, void (^completion)(BOOL, NSError*)) {
  hook_nat_erase(self, _cmd, completion);
}

static void (*orig_apc_reset_id)(id, SEL, void (^)(NSError*)) = nullptr;
static void hook_apc_reset_id(id self, SEL _cmd, void (^completion)(NSError*)) {
  hook_svc_reset_id(self, _cmd, completion);
}

static void (*orig_apc_time_adj)(id, SEL, id, void (^)(NSError*)) = nullptr;
static void hook_apc_time_adj(id, SEL, id, void (^completion)(NSError*)) {
  reply_ok_err_async(completion);
}

static void (*orig_apc_refresh_baa)(id, SEL, void (^)(NSError*)) = nullptr;
static void hook_apc_refresh_baa(id, SEL, void (^completion)(NSError*)) {
  reply_ok_err_async(completion);
}

static void (*orig_apc_prov_comp)(id, SEL, void (^)(BOOL, NSError*)) = nullptr;
static void hook_apc_prov_comp(id self, SEL _cmd, void (^completion)(BOOL, NSError*)) {
  hook_nat_prov(self, _cmd, completion);
}

// AIASSession (akd): align GSA GsService2 headers + Request.cpd to provisioned ADI identity!
static id (*orig_aias_req_with_url)(id, SEL, id, id, id, id, id, id, id, id) = nullptr;
static __thread int t_in_aias_hook = 0;

static id hook_aias_request_with_url(id self, SEL _cmd, id url, id data, id clientInfo,
                                     id proxiedClientInfo, id companionClientInfo,
                                     id teamId, id clientId, id additionalHeaders) {
  id effData = data;
  id effClientInfo = clientInfo;
  id effAddHdrs = additionalHeaders;

  if (t_in_aias_hook == 0 && g_is_akd && [url isKindOfClass:[NSURL class]]) {
    NSString* urlStr = [(NSURL*)url absoluteString];
    if (url_is_gsa_host(urlStr)) {
      t_in_aias_hook++;
      NSDictionary* hdrs = fetch_anisette_json(false);
      NSString* gsaCi = hdrs[@"X-Idroid-GSA-Client-Info"];
      NSString* gsaDevId = hdrs[@"X-Idroid-GSA-Device-Id"];
      const char* op = "none";
      if ([data isKindOfClass:[NSDictionary class]]) {
        id oObj = ((NSDictionary*)data)[@"o"];
        if ([oObj isKindOfClass:[NSString class]]) op = [(NSString*)oObj UTF8String] ?: "none";
      }
      if ([gsaCi isKindOfClass:[NSString class]] && gsaCi.length > 0 &&
          [gsaDevId isKindOfClass:[NSString class]] && gsaDevId.length > 0) {
        effClientInfo = gsaCi;
        NSMutableDictionary* mHdrs = [additionalHeaders isKindOfClass:[NSDictionary class]]
            ? [(NSDictionary*)additionalHeaders mutableCopy]
            : [NSMutableDictionary dictionaryWithCapacity:8];
        dict_set_ci(mHdrs, @"X-MMe-Client-Info", gsaCi);
        dict_set_ci(mHdrs, @"X-Mme-Device-Id", gsaDevId);
        if (dict_get_ci(mHdrs, @"X-Apple-I-Provisioning-Device-Id") != nil) {
          dict_set_ci(mHdrs, @"X-Apple-I-Provisioning-Device-Id", gsaDevId);
        }
        for (NSString* k in @[@"X-Apple-I-MD", @"X-Apple-I-MD-M", @"X-Apple-I-MD-RINFO", @"X-Apple-I-MD-LU", @"X-Apple-I-SRL-NO"]) {
          id v = hdrs[k];
          if ([v isKindOfClass:[NSString class]] && [(NSString*)v length] > 0) dict_set_ci(mHdrs, k, v);
        }
        effAddHdrs = [mHdrs copy];

        bool hasCpd = false;
        if ([data isKindOfClass:[NSDictionary class]]) {
          NSDictionary* dd = (NSDictionary*)data;
          id cpdObj = dd[@"cpd"];
          if ([cpdObj isKindOfClass:[NSDictionary class]]) {
            hasCpd = true;
            NSMutableDictionary* mData = [dd mutableCopy];
            NSMutableDictionary* mCpd = [(NSDictionary*)cpdObj mutableCopy];
            dict_set_ci(mCpd, @"X-Mme-Device-Id", gsaDevId);
            if (dict_get_ci(mCpd, @"X-MMe-Client-Info") != nil) {
              dict_set_ci(mCpd, @"X-MMe-Client-Info", gsaCi);
            }
            if (dict_get_ci(mCpd, @"X-Apple-I-Provisioning-Device-Id") != nil) {
              dict_set_ci(mCpd, @"X-Apple-I-Provisioning-Device-Id", gsaDevId);
            }
            id srlVal = hdrs[@"X-Apple-I-SRL-NO"];
            if ([srlVal isKindOfClass:[NSString class]] && [(NSString*)srlVal length] > 0 &&
                dict_get_ci(mCpd, @"X-Apple-I-SRL-NO") != nil) {
              dict_set_ci(mCpd, @"X-Apple-I-SRL-NO", srlVal);
            }
            for (NSString* k in @[@"X-Apple-I-MD", @"X-Apple-I-MD-M", @"X-Apple-I-MD-RINFO", @"X-Apple-I-MD-LU"]) {
              id v = hdrs[k];
              if (![v isKindOfClass:[NSString class]] || [(NSString*)v length] == 0) continue;
              if ([k isEqualToString:@"X-Apple-I-MD-RINFO"] &&
                  [dict_get_ci(mCpd, k) isKindOfClass:[NSNumber class]]) {
                dict_set_ci(mCpd, k, @(parse_u64_obj(v)));
              } else {
                dict_set_ci(mCpd, k, v);
              }
            }
            mData[@"cpd"] = [mCpd copy];
            effData = [mData copy];
          }
        }
        logf("AIASSession GSA path=%s op=%s has_cpd=%d aligned=1",
             [(NSURL*)url path].UTF8String ?: "/", op, hasCpd ? 1 : 0);
      } else {
        logf("AIASSession GSA path=%s op=%s aligned=0 (no anisette)",
             [(NSURL*)url path].UTF8String ?: "/", op);
      }
      t_in_aias_hook--;
    }
  }
  return orig_aias_req_with_url
      ? orig_aias_req_with_url(self, _cmd, url, effData, effClientInfo, proxiedClientInfo,
                               companionClientInfo, teamId, clientId, effAddHdrs)
      : nil;
}

// akd: AKAppleIDPushHelperService _publicAPSToken fast-nil guard (avoids 30s hang)
static NSData* (*orig_ak_public_aps_token)(id, SEL) = nullptr;
static __thread int t_in_ak_aps_probe = 0;

static NSData* hook_ak_public_aps_token(id self, SEL _cmd) {
  if (t_in_ak_aps_probe > 0 || !self) {
    return orig_ak_public_aps_token ? orig_ak_public_aps_token(self, _cmd) : nil;
  }
  Class cls = object_getClass(self);
  Ivar q_ivar = cls ? class_getInstanceVariable(cls, "_pushServiceQueue") : nullptr;
  Ivar conn_ivar = cls ? class_getInstanceVariable(cls, "_apsConnection") : nullptr;
  if (!q_ivar || !conn_ivar || ivar_getOffset(q_ivar) <= 0 || ivar_getOffset(conn_ivar) <= 0) {
    return orig_ak_public_aps_token ? orig_ak_public_aps_token(self, _cmd) : nil;
  }
  id q_obj = object_getIvar(self, q_ivar);
  if (!q_obj) return orig_ak_public_aps_token ? orig_ak_public_aps_token(self, _cmd) : nil;
  dispatch_queue_t q = (dispatch_queue_t)q_obj;
  __block bool has_conn = false;
  __block bool has_tok = false;
  SEL pub_sel = sel_registerName("publicToken");

  t_in_ak_aps_probe++;
  const char* cur_lbl = dispatch_queue_get_label(DISPATCH_CURRENT_QUEUE_LABEL);
  const char* q_lbl = dispatch_queue_get_label(q);
  if (cur_lbl && q_lbl && q_lbl[0] && strcmp(cur_lbl, q_lbl) == 0) {
    id conn = object_getIvar(self, conn_ivar);
    has_conn = (conn != nil);
    if (conn && [conn respondsToSelector:pub_sel]) {
      has_tok = (((NSData* (*)(id, SEL))objc_msgSend)(conn, pub_sel) != nil);
    }
  } else {
    dispatch_sync(q, ^{
      id conn = object_getIvar(self, conn_ivar);
      has_conn = (conn != nil);
      if (conn && [conn respondsToSelector:pub_sel]) {
        has_tok = (((NSData* (*)(id, SEL))objc_msgSend)(conn, pub_sel) != nil);
      }
    });
  }
  t_in_ak_aps_probe--;

  if (has_conn && has_tok) {
    return orig_ak_public_aps_token ? orig_ak_public_aps_token(self, _cmd) : nil;
  }
  static std::atomic<uint32_t> s_aps_log{0};
  if (s_aps_log.fetch_add(1, std::memory_order_relaxed) < 6) {
    logf("AKAppleIDPushHelperService._publicAPSToken fast-nil (conn=%d)", has_conn ? 1 : 0);
  }
  return nil;
}

static BOOL (*orig_ak_should_process_push)(id, SEL, id, id) = nullptr;
static BOOL hook_ak_should_process_push(id self, SEL _cmd, id message, id account) {
  if (g_is_akd && message && [message respondsToSelector:sel_registerName("command")]) {
    NSUInteger cmd = ((NSUInteger (*)(id, SEL))objc_msgSend)(message, sel_registerName("command"));
    if (cmd == 100) {
      logf("AKAppleIDPushHelperService suppressing 2FA code-gen push cmd=100");
      return NO;
    }
  }
  return orig_ak_should_process_push ? orig_ak_should_process_push(self, _cmd, message, account) : NO;
}

// Sign Out flow diagnostic tracing (zero PII: logs stage + NSError domain/code only)
static void log_err_brief(const char* tag, BOOL ok, NSError* err) {
  const char* dom = (err && err.domain.UTF8String) ? err.domain.UTF8String : "none";
  long code = err ? static_cast<long>(err.code) : 0L;
  NSError* under = err ? err.userInfo[NSUnderlyingErrorKey] : nil;
  const char* udom = (under && under.domain.UTF8String) ? under.domain.UTF8String : "none";
  long ucode = under ? static_cast<long>(under.code) : 0L;
  if (err && [err.domain isEqualToString:@"com.apple.accounts"] && code == 17L) {
    id dbgObj = err.userInfo[NSDebugDescriptionErrorKey];
    const char* dbg = [dbgObj isKindOfClass:[NSString class]] ? [(NSString*)dbgObj UTF8String] : "none";
    logf("SignOut %s ok=%d err=%s:%ld under=%s:%ld dbg=%.120s",
         tag, ok ? 1 : 0, dom, code, udom, ucode, dbg ?: "none");
  } else {
    logf("SignOut %s ok=%d err=%s:%ld under=%s:%ld", tag, ok ? 1 : 0, dom, code, udom, ucode);
  }
}

static NSString* acct_type_ident(id account) {
  if (!account || ![account respondsToSelector:sel_registerName("accountType")]) return nil;
  id at = ((id (*)(id, SEL))objc_msgSend)(account, sel_registerName("accountType"));
  if (!at || ![at respondsToSelector:sel_registerName("identifier")]) return nil;
  id ident = ((id (*)(id, SEL))objc_msgSend)(at, sel_registerName("identifier"));
  return [ident isKindOfClass:[NSString class]] ? (NSString*)ident : nil;
}

static BOOL (*orig_acd_can_remove)(id, SEL, id, id, NSError* __autoreleasing*) = nullptr;
static BOOL hook_acd_can_remove(id self, SEL _cmd, id account, id store, NSError* __autoreleasing* error) {
  NSError* localErr = nil;
  BOOL ok = orig_acd_can_remove ? orig_acd_can_remove(self, _cmd, account, store, &localErr) : YES;
  NSString* acctType = acct_type_ident(account);
  if (!ok) {
    const char* dom = (localErr && localErr.domain.UTF8String) ? localErr.domain.UTF8String : "none";
    long code = localErr ? static_cast<long>(localErr.code) : 0L;
    id dbgObj = localErr ? localErr.userInfo[NSDebugDescriptionErrorKey] : nil;
    const char* dbg = [dbgObj isKindOfClass:[NSString class]] ? [(NSString*)dbgObj UTF8String] : "none";
    logf("ACDAccountNotifier.canRemoveAccount type=%s ok=0 err=%s:%ld dbg=%.120s",
         acctType.UTF8String ?: "?", dom, code, dbg ?: "none");
    // On iDroid, missing hardware/daemons (Find My SEP, backupd, etc.) can cause
    // a notification plugin to reject AppleAccount removal with ACErrorDeniedByPlugin (17).
    if ([acctType isEqualToString:@"com.apple.account.AppleAccount"] &&
        localErr && [localErr.domain isEqualToString:@"com.apple.accounts"] &&
        localErr.code == 17L) {
      logf("ACDAccountNotifier.canRemoveAccount override AppleAccount ACErrorDeniedByPlugin -> YES");
      if (error) *error = nil;
      return YES;
    }
  } else if ([acctType isEqualToString:@"com.apple.account.AppleAccount"]) {
    logf("ACDAccountNotifier.canRemoveAccount type=%s ok=1", acctType.UTF8String ?: "?");
  }
  if (error) *error = localErr;
  return ok;
}

// On iDroid, bird passes persona validation (#4767) but still aborts creating its FPFS
// domain because ikernel does not yet persist file ACLs (libfssync cannotSetACL / EPERM).
// Skip BRAccountNotificationPlugin in accountsd so BRXPCSyncProxy cannot stall sign-in/sign-out.
static BOOL (*orig_br_will_change)(id, SEL, id, int, id, id) = nullptr;
static BOOL hook_br_will_change(id, SEL, id, int changeType, id, id) {
  static std::atomic<uint32_t> s_cnt{0};
  uint32_t n = s_cnt.fetch_add(1, std::memory_order_relaxed) + 1;
  if (n <= 3 || (n % 100) == 0) {
    logf("BRAccountNotificationPlugin skip willChange #%u type=%d (bird FPFS ACL unsupported)", n, changeType);
  }
  return NO;
}

static void (*orig_br_did_change)(id, SEL, id, int, id, id) = nullptr;
static void hook_br_did_change(id, SEL, id, int changeType, id, id) {
  static std::atomic<uint32_t> s_cnt{0};
  uint32_t n = s_cnt.fetch_add(1, std::memory_order_relaxed) + 1;
  if (n <= 3 || (n % 100) == 0) {
    logf("BRAccountNotificationPlugin skip didChange #%u type=%d (bird FPFS ACL unsupported)", n, changeType);
  }
}

static pthread_mutex_t g_aa_renew_mu = PTHREAD_MUTEX_INITIALIZER;
// Under the mutex, for each root AppleAccount: when it was last renewed (monotonic ms), and how
// many further requests have been answered from that since.
static NSMutableDictionary<NSString*, NSArray<NSNumber*>*>* g_aa_renewed = nil;
static NSMutableDictionary<NSString*, NSNumber*>* g_aa_renew_failed = nil;
constexpr int64_t kRenewFreshMs = 600000;
constexpr int64_t kRenewFailBackoffMs = 600000;
constexpr long long kRenewFreshAnswers = 5;  // more, and somebody retries in a loop: that gets "rejected"

static NSString* acct_ident(id account) {
  if (!account || ![account respondsToSelector:sel_registerName("identifier")]) return nil;
  id v = ((id (*)(id, SEL))objc_msgSend)(account, sel_registerName("identifier"));
  return ([v isKindOfClass:[NSString class]] && [(NSString*)v length] > 0) ? [(NSString*)v copy] : nil;
}

static NSString* acct_parent_type_ident(id account) {
  if (!account || ![account respondsToSelector:sel_registerName("parentAccount")]) return nil;
  id parent = ((id (*)(id, SEL))objc_msgSend)(account, sel_registerName("parentAccount"));
  return acct_type_ident(parent);
}

static NSString* acct_root_aa_ident(id account) {
  if (account && [account respondsToSelector:sel_registerName("parentAccount")]) {
    id parent = ((id (*)(id, SEL))objc_msgSend)(account, sel_registerName("parentAccount"));
    if (parent && [acct_type_ident(parent) isEqualToString:@"com.apple.account.AppleAccount"]) {
      NSString* pid = acct_ident(parent);
      if (pid) return pid;
    }
  }
  return acct_ident(account);
}

static void (*orig_acd_renew)(id, SEL, id, id, id) = nullptr;
static void hook_acd_renew(id self, SEL _cmd, id account, id options, id comp) {
  NSString* acctType = acct_type_ident(account);
  NSString* parentType = acct_parent_type_ident(account);
  bool isAA = [acctType isEqualToString:@"com.apple.account.AppleAccount"] ||
              [parentType isEqualToString:@"com.apple.account.AppleAccount"] ||
              [acctType isEqualToString:@"com.apple.account.CloudKit"] ||
              [acctType isEqualToString:@"com.apple.account.DeviceLocator"] ||
              [acctType isEqualToString:@"com.apple.account.FindMyFriends"];
  if (isAA) {
    NSString* rootIdent = acct_root_aa_ident(account);
    id client = [self respondsToSelector:sel_registerName("client")]
        ? ((id (*)(id, SEL))objc_msgSend)(self, sel_registerName("client")) : nil;
    NSString* bid = (client && [client respondsToSelector:sel_registerName("bundleID")])
        ? ((id (*)(id, SEL))objc_msgSend)(client, sel_registerName("bundleID")) : nil;
    NSString* cname = (client && [client respondsToSelector:sel_registerName("name")])
        ? ((id (*)(id, SEL))objc_msgSend)(client, sel_registerName("name")) : nil;
    NSString* clientTag = ([bid isKindOfClass:[NSString class]] && bid.length > 0) ? [bid copy]
                        : (([cname isKindOfClass:[NSString class]] && cname.length > 0) ? [cname copy] : @"unknown");
    const char* cstr = clientTag.UTF8String ?: "unknown";
    // On-demand Find My daemons (findmydeviced / findmylocated / searchpartyd; fmflocatord is
    // disabled upstream by fwprep #4768) lack APNs / Find My hardware support on iDroid and can
    // spam renewCredentialsForAccount: with ShouldForce=YES.
    bool is_findmy_daemon = (strstr(cstr, "findmy") != nullptr ||
                             strstr(cstr, "searchpartyd") != nullptr);
    bool is_interactive = (strstr(cstr, "Preferences") != nullptr ||
                           strstr(cstr, "Setup") != nullptr ||
                           strstr(cstr, "PurpleBuddy") != nullptr);
    if (is_findmy_daemon) {
      static std::atomic<uint32_t> s_fmf_drop{0};
      uint32_t n = s_fmf_drop.fetch_add(1, std::memory_order_relaxed) + 1;
      if (n <= 3 || (n % 200) == 0) {
        logf("ACD renewCredentials blocked FindMy storm #%u client=%s type=%s",
             n, cstr, acctType.UTF8String ?: "?");
      }
      if (comp) {
        void (^cb)(NSNumber*, NSError*) = comp;
        cb(@(1), nil);  // ACAccountCredentialRenewResultRejected (signals backoff)
      }
      return;
    }
    if (!is_interactive && !get_cached_gsa_identity(nullptr, nullptr, nullptr)) {
      // Without idroid-anisetted no renewal can work, and AuthKit reports that as "rejected": the
      // credentials then count as bad, and iOS asks for the password even once the daemon is back.
      logf("ACD renewCredentials postponed, no anisette: client=%s type=%s", cstr, acctType.UTF8String ?: "?");
      if (comp) {
        void (^cb)(NSNumber*, NSError*) = comp;
        cb(@(2), [NSError errorWithDomain:NSURLErrorDomain code:NSURLErrorCannotConnectToHost userInfo:nil]);  // ...ResultFailed
      }
      return;
    }
    if (!is_interactive) {
      int64_t now = monotonic_ms();
      pthread_mutex_lock(&g_aa_renew_mu);
      NSArray<NSNumber*>* last = rootIdent ? g_aa_renewed[rootIdent] : nil;
      bool recent = last != nil && now - last[0].longLongValue < kRenewFreshMs;
      long long answers = recent ? last[1].longLongValue + 1 : 0;
      if (recent) g_aa_renewed[rootIdent] = @[ last[0], @(answers) ];
      NSNumber* lastFail = (!recent && rootIdent) ? g_aa_renew_failed[rootIdent] : nil;
      bool recentFail = lastFail != nil && now - lastFail.longLongValue < kRenewFailBackoffMs;
      pthread_mutex_unlock(&g_aa_renew_mu);
      if (recent) {
        static std::atomic<uint32_t> s_bg_drop{0};
        uint32_t n = s_bg_drop.fetch_add(1, std::memory_order_relaxed) + 1;
        if (n <= 5 || (n % 100) == 0) {
          logf("ACD renewCredentials answered from the last renewal #%u client=%s type=%s",
               n, cstr, acctType.UTF8String ?: "?");
        }
        if (comp) {
          void (^cb)(NSNumber*, NSError*) = comp;
          // ACAccountCredentialRenewResultRenewed: this account's were, just now. Rejected (1) backs off.
          cb(@(answers <= kRenewFreshAnswers ? 0 : 1), nil);
        }
        return;
      }
      if (recentFail) {
        static std::atomic<uint32_t> s_bg_fail_drop{0};
        uint32_t n = s_bg_fail_drop.fetch_add(1, std::memory_order_relaxed) + 1;
        if (n <= 5 || (n % 100) == 0) {
          logf("ACD renewCredentials backoff after recent failure #%u client=%s type=%s",
               n, cstr, acctType.UTF8String ?: "?");
        }
        if (comp) {
          void (^cb)(NSNumber*, NSError*) = comp;
          cb(@(1), nil);  // ACAccountCredentialRenewResultRejected (signals backoff)
        }
        return;
      }
      // Strip ShouldForce and avoid UI prompts for background daemons so they neither bypass
      // accountsd's own ACRateLimiter nor pop up blocking modal password alerts.
      NSMutableDictionary* m = [options isKindOfClass:[NSDictionary class]]
          ? [(NSDictionary*)options mutableCopy]
          : [NSMutableDictionary dictionaryWithCapacity:2];
      [m removeObjectForKey:@"ShouldForce"];
      m[@"ShouldAvoidUI"] = @YES;
      options = m;
    }
    NSString* typeCopy = [acctType copy];
    void (^origCb)(NSNumber*, NSError*) = comp;
    void (^wrap)(NSNumber*, NSError*) = ^(NSNumber* resObj, NSError* err) {
      long rv = [resObj respondsToSelector:@selector(longValue)] ? [resObj longValue] : -1L;
      pthread_mutex_lock(&g_aa_renew_mu);
      if (rootIdent) {
        if (rv == 0L) {
          if (!g_aa_renewed) g_aa_renewed = [NSMutableDictionary dictionaryWithCapacity:4];
          g_aa_renewed[rootIdent] = @[ @(monotonic_ms()), @0 ];
          [g_aa_renew_failed removeObjectForKey:rootIdent];
        } else if (!is_interactive) {
          if (!g_aa_renew_failed) g_aa_renew_failed = [NSMutableDictionary dictionaryWithCapacity:4];
          g_aa_renew_failed[rootIdent] = @(monotonic_ms());
        }
      }
      pthread_mutex_unlock(&g_aa_renew_mu);
      logf("ACD renewCredentials client=%s type=%s res=%ld err=%s:%ld",
           clientTag.UTF8String ?: "unknown", typeCopy.UTF8String ?: "?", rv,
           (err && err.domain.UTF8String) ? err.domain.UTF8String : "none",
           err ? static_cast<long>(err.code) : 0L);
      if (origCb) origCb(resObj, err);
    };
    if (orig_acd_renew) orig_acd_renew(self, _cmd, account, options, wrap);
    return;
  }
  if (orig_acd_renew) orig_acd_renew(self, _cmd, account, options, comp);
}

static void (*orig_aa_so_start)(id, SEL, id, id) = nullptr;
static void hook_aa_so_start(id self, SEL _cmd, id acct, id comp) {
  logf("SignOut signOutAppleAccount:start");
  void (^origCb)(BOOL, NSError*) = comp;
  void (^wrap)(BOOL, NSError*) = ^(BOOL ok, NSError* err) {
    log_err_brief("signOutAppleAccount:done", ok, err);
    if (origCb) origCb(ok, err);
  };
  if (orig_aa_so_start) orig_aa_so_start(self, _cmd, acct, wrap);
}

// iDroid lacks hardware APNs registration for iMessage/FaceTime, so IDSSignInController's
// default waitUntilRegistered=YES + 180s signInTimeout stalls Settings "Signing in..." for 3 minutes.
static double (*orig_ids_signin_timeout)(id, SEL) = nullptr;
static double hook_ids_signin_timeout(id self, SEL _cmd) {
  double orig = orig_ids_signin_timeout ? orig_ids_signin_timeout(self, _cmd) : 5.0;
  return (orig > 5.0 || orig <= 0.0) ? 5.0 : orig;
}

static void (*orig_ids_signin_cred)(id, SEL, id, id, unsigned long long, BOOL, id) = nullptr;
static void hook_ids_signin_cred(id self, SEL _cmd, id user, id cred, unsigned long long svc,
                                 BOOL waitReg, id comp) {
  if (waitReg) {
    logf("IDSSignInController svc=%llu waitUntilRegistered=1 -> NO (avoid 180s APNs stall)", svc);
  }
  if (orig_ids_signin_cred) orig_ids_signin_cred(self, _cmd, user, cred, svc, NO, comp);
}

static void (*orig_ids_signin_user)(id, SEL, id, unsigned long long, BOOL, id) = nullptr;
static void hook_ids_signin_user(id self, SEL _cmd, id user, unsigned long long svc,
                                 BOOL waitReg, id comp) {
  if (waitReg) {
    logf("IDSSignInController(noCred) svc=%llu waitUntilRegistered=1 -> NO", svc);
  }
  if (orig_ids_signin_user) orig_ids_signin_user(self, _cmd, user, svc, NO, comp);
}

static void (*orig_aida_signin_svc)(id, SEL, id, id, id) = nullptr;
static void hook_aida_signin_svc(id self, SEL _cmd, id service, id ctx, id comp) {
  NSString* svcName = [service isKindOfClass:[NSString class]] ? [(NSString*)service copy] : @"?";
  struct timespec ts0{};
  clock_gettime(CLOCK_MONOTONIC, &ts0);
  void (^origCb)(BOOL, NSError*) = comp;
  void (^wrap)(BOOL, NSError*) = ^(BOOL ok, NSError* err) {
    struct timespec ts1{};
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    long ms = (ts1.tv_sec - ts0.tv_sec) * 1000L + (ts1.tv_nsec - ts0.tv_nsec) / 1000000L;
    logf("AIDASignIn svc=%s ok=%d err=%s:%ld ms=%ld",
         svcName.UTF8String ?: "?", ok ? 1 : 0,
         (err && err.domain.UTF8String) ? err.domain.UTF8String : "none",
         err ? static_cast<long>(err.code) : 0L, ms);
    if (origCb) origCb(ok, err);
  };
  if (orig_aida_signin_svc) orig_aida_signin_svc(self, _cmd, service, ctx, wrap);
}

// iDroid has no backupd (MobileBackup) or SEP Find My Activation Lock hardware:
// - _completedRestoreFromiCloud: otherwise returns NO -> AAError -12 ("restoring from iCloud")
// - AAUIDeviceLocatorService otherwise reports unknown state (4) -> AAError -11 ("FMiP unknown")
static void (*orig_aaui_completed_restore)(id, SEL, id) = nullptr;
static void hook_aaui_completed_restore(id self, SEL _cmd, id comp) {
  (void)self;
  (void)_cmd;
  logf("SignOut _completedRestoreFromiCloud -> YES (no backupd on iDroid)");
  void (^cb)(BOOL) = comp;
  if (cb) cb(YES);
}

static void (*orig_aaui_conv_completed_restore)(id, SEL, id) = nullptr;
static void hook_aaui_conv_completed_restore(id self, SEL _cmd, id comp) {
  (void)self;
  (void)_cmd;
  logf("SignOut conv._completedRestoreFromiCloud -> YES");
  void (^cb)(BOOL) = comp;
  if (cb) cb(YES);
}

static BOOL (*orig_aaui_dls_state_known)(id, SEL) = nullptr;
static BOOL hook_aaui_dls_state_known(id self, SEL _cmd) {
  BOOL orig = orig_aaui_dls_state_known ? orig_aaui_dls_state_known(self, _cmd) : NO;
  if (!orig) {
    static std::atomic<uint32_t> s_cnt{0};
    if (s_cnt.fetch_add(1, std::memory_order_relaxed) < 6) {
      logf("AAUIDeviceLocatorService.isStateKnown orig=0 -> YES");
    }
  }
  return YES;
}

static BOOL (*orig_aaui_dls_enabled)(id, SEL) = nullptr;
static BOOL hook_aaui_dls_enabled(id self, SEL _cmd) {
  BOOL known = orig_aaui_dls_state_known ? orig_aaui_dls_state_known(self, sel_registerName("isStateKnown")) : NO;
  BOOL en = orig_aaui_dls_enabled ? orig_aaui_dls_enabled(self, _cmd) : NO;
  static std::atomic<uint32_t> s_cnt{0};
  if (s_cnt.fetch_add(1, std::memory_order_relaxed) < 8) {
    logf("AAUIDeviceLocatorService.isEnabled known=%d orig=%d -> NO", known ? 1 : 0, en ? 1 : 0);
  }
  // iDroid has no SEP / hardware Activation Lock; report Find My off during sign-out
  // so AASignOutFlowController proceeds directly to account removal.
  return NO;
}

static BOOL (*orig_aa_better_signout)(id, SEL) = nullptr;
static BOOL hook_aa_better_signout(id self, SEL _cmd) {
  (void)self;
  (void)_cmd;
  return NO;
}

static BOOL (*orig_aaui_signout_redesign)(id, SEL) = nullptr;
static BOOL hook_aaui_signout_redesign(id self, SEL _cmd) {
  (void)self;
  (void)_cmd;
  return NO;
}

// On iDroid many dataclass daemons (backupd, homed, healthd, etc.) are absent, so
// [ACAccountStore dataclassActionsForAccountDeletion:error:] blocks for minutes.
// Returning empty @{} lets AAUISignOutController proceed immediately to confirmation & removal.
static id (*orig_aaui_so_dataclass_opts)(id, SEL) = nullptr;
static id hook_aaui_so_dataclass_opts(id self, SEL _cmd) {
  (void)self;
  (void)_cmd;
  return @{};
}

// NSMutableURLRequest AuthKit & AppleAccount header alignment
static void (*orig_ak_add_anisette_hdrs)(id, SEL) = nullptr;
static void hook_ak_add_anisette_hdrs(id self, SEL _cmd) {
  if ([self isKindOfClass:[NSMutableURLRequest class]]) {
    NSMutableURLRequest* mreq = (NSMutableURLRequest*)self;
    NSDictionary* hdrs = fetch_anisette_json(false);
    if (hdrs) {
      for (NSString* k in hdrs) {
        if (is_internal_key(k)) continue;
        id v = hdrs[k];
        if ([v isKindOfClass:[NSString class]] && [(NSString*)v length] > 0) {
          [mreq setValue:(NSString*)v forHTTPHeaderField:k];
        }
      }
      if (url_wants_aligned_identity(mreq.URL.absoluteString)) {
        apply_gsa_identity_to_mreq(mreq, hdrs, "ak_addAnisette");
      }
      return;
    }
  }
  if (orig_ak_add_anisette_hdrs) orig_ak_add_anisette_hdrs(self, _cmd);
}

static void (*orig_ak_add_attest_hdrs)(id, SEL) = nullptr;
static void hook_ak_add_attest_hdrs(id self, SEL _cmd) {
  if (orig_ak_add_attest_hdrs) orig_ak_add_attest_hdrs(self, _cmd);
  if ([self isKindOfClass:[NSMutableURLRequest class]]) {
    NSMutableURLRequest* mreq = (NSMutableURLRequest*)self;
    if (url_wants_aligned_identity(mreq.URL.absoluteString)) {
      NSDictionary* hdrs = fetch_anisette_json(false);
      if (hdrs) {
        for (NSString* k in @[@"X-Apple-I-MD", @"X-Apple-I-MD-M", @"X-Apple-I-MD-RINFO", @"X-Apple-I-MD-LU"]) {
          id v = hdrs[k];
          if ([v isKindOfClass:[NSString class]] && [(NSString*)v length] > 0) {
            [mreq setValue:(NSString*)v forHTTPHeaderField:k];
          }
        }
        apply_gsa_identity_to_mreq(mreq, hdrs, "ak_addAttest");
      }
    }
  }
}

static void (*orig_ak_add_client_info_hdr)(id, SEL) = nullptr;
static void hook_ak_add_client_info_hdr(id self, SEL _cmd) {
  if (orig_ak_add_client_info_hdr) orig_ak_add_client_info_hdr(self, _cmd);
  if ([self isKindOfClass:[NSMutableURLRequest class]]) {
    NSMutableURLRequest* mreq = (NSMutableURLRequest*)self;
    if (url_wants_aligned_identity(mreq.URL.absoluteString)) {
      NSString* ci = nil;
      if (get_cached_gsa_identity(&ci, nullptr, nullptr) && ci.length > 0) {
        [mreq setValue:ci forHTTPHeaderField:@"X-MMe-Client-Info"];
      }
    }
  }
}

static void (*orig_ak_add_device_udid_hdr)(id, SEL) = nullptr;
static void hook_ak_add_device_udid_hdr(id self, SEL _cmd) {
  if (orig_ak_add_device_udid_hdr) orig_ak_add_device_udid_hdr(self, _cmd);
  if ([self isKindOfClass:[NSMutableURLRequest class]]) {
    apply_gsa_identity_to_mreq((NSMutableURLRequest*)self, nil, "ak_addDeviceUDID");
  }
}

static void (*orig_ak_add_prov_udid_hdr)(id, SEL) = nullptr;
static void hook_ak_add_prov_udid_hdr(id self, SEL _cmd) {
  if (orig_ak_add_prov_udid_hdr) orig_ak_add_prov_udid_hdr(self, _cmd);
  if ([self isKindOfClass:[NSMutableURLRequest class]]) {
    NSMutableURLRequest* mreq = (NSMutableURLRequest*)self;
    if (url_wants_aligned_identity(mreq.URL.absoluteString)) {
      NSString* did = nil;
      if (get_cached_gsa_identity(nullptr, &did, nullptr) && did.length > 0) {
        [mreq setValue:did forHTTPHeaderField:@"X-Apple-I-Provisioning-Device-Id"];
      }
    }
  }
}

static void (*orig_ak_add_serial_hdr)(id, SEL) = nullptr;
static void hook_ak_add_serial_hdr(id self, SEL _cmd) {
  if (orig_ak_add_serial_hdr) orig_ak_add_serial_hdr(self, _cmd);
  if ([self isKindOfClass:[NSMutableURLRequest class]]) {
    apply_gsa_identity_to_mreq((NSMutableURLRequest*)self, nil, "ak_addSerial");
  }
}

static void (*orig_aa_add_devid_hdr)(id, SEL) = nullptr;
static void hook_aa_add_devid_hdr(id self, SEL _cmd) {
  if (orig_aa_add_devid_hdr) orig_aa_add_devid_hdr(self, _cmd);
  if ([self isKindOfClass:[NSMutableURLRequest class]]) {
    apply_gsa_identity_to_mreq((NSMutableURLRequest*)self, nil, "aa_addDeviceID");
  }
}

// WebView / ResourceLoadDelegate / RUIHTTPRequest header alignment
static void align_webview_request(NSMutableURLRequest* req) {
  if (![req isKindOfClass:[NSMutableURLRequest class]] || !req.URL) return;
  NSString* us = req.URL.absoluteString;
  if (!url_is_icloud_host(us) && !url_is_gsa_host(us)) return;
  NSDictionary* hdrs = fetch_anisette_json(false);
  if (!hdrs) return;
  for (NSString* k in @[@"X-Apple-I-MD", @"X-Apple-I-MD-M", @"X-Apple-I-MD-RINFO", @"X-Apple-I-MD-LU"]) {
    id v = hdrs[k];
    if ([v isKindOfClass:[NSString class]] && [(NSString*)v length] > 0) {
      [req setValue:(NSString*)v forHTTPHeaderField:k];
    }
  }
  apply_gsa_identity_to_mreq(req, hdrs, "webview");
}

static void (*orig_ak_srl_sign_req)(id, SEL, NSMutableURLRequest*) = nullptr;
static void hook_ak_srl_sign_req(id self, SEL _cmd, NSMutableURLRequest* req) {
  if (orig_ak_srl_sign_req) orig_ak_srl_sign_req(self, _cmd, req);
  align_webview_request(req);
}

// Verified iOS 27 ABI: completionHandler is void (^)(BOOL success, NSError *error)
static void (*orig_ak_srl_sign_req_comp)(id, SEL, NSMutableURLRequest*, void (^)(BOOL, NSError*)) = nullptr;
static void hook_ak_srl_sign_req_comp(id self, SEL _cmd, NSMutableURLRequest* req,
                                      void (^completion)(BOOL, NSError*)) {
  if (orig_ak_srl_sign_req_comp) {
    void (^cb)(BOOL, NSError*) = completion ? [completion copy] : nil;
    orig_ak_srl_sign_req_comp(self, _cmd, req, ^(BOOL ok, NSError* err) {
      if (ok) align_webview_request(req);
      if (cb) cb(ok, err);
    });
  } else {
    align_webview_request(req);
    if (completion) completion(YES, nil);
  }
}

static void (*orig_ak_srl_sign_common)(id, SEL, NSMutableURLRequest*) = nullptr;
static void hook_ak_srl_sign_common(id self, SEL _cmd, NSMutableURLRequest* req) {
  if (orig_ak_srl_sign_common) orig_ak_srl_sign_common(self, _cmd, req);
  align_webview_request(req);
}

static void (*orig_rui_load_req)(id, SEL, NSMutableURLRequest*) = nullptr;
static void hook_rui_load_req(id self, SEL _cmd, NSMutableURLRequest* req) {
  if (req.URL.path && [req.URL.path containsString:@"genericTermsUI"]) {
    logf("AATermsReq method=%s host=%s path=%s bodyBytes=%lu",
         req.HTTPMethod.UTF8String ?: "?", req.URL.host.UTF8String ?: "?",
         req.URL.path.UTF8String ?: "/",
         (unsigned long)req.HTTPBody.length);
  }
  align_webview_request(req);
  if (orig_rui_load_req) orig_rui_load_req(self, _cmd, req);
}

static void (*orig_rui_load_req_main)(id, SEL, NSMutableURLRequest*) = nullptr;
static void hook_rui_load_req_main(id self, SEL _cmd, NSMutableURLRequest* req) {
  align_webview_request(req);
  if (orig_rui_load_req_main) orig_rui_load_req_main(self, _cmd, req);
}

// AADeviceProvisioningSession -> exact keys @"mid_data" and @"otp_data"!
static NSDictionary* (*orig_aa_dev_prov_info)(id, SEL) = nullptr;
static NSDictionary* hook_aa_dev_prov_info(id self, SEL _cmd) {
  Class cls = object_getClass(self);
  Ivar dsid_ivar = cls ? class_getInstanceVariable(cls, "_dsid") : nullptr;
  if (dsid_ivar && ivar_getOffset(dsid_ivar) > 0 && object_getIvar(self, dsid_ivar) == nil) {
    return nil;
  }
  NSDictionary* hdrs = fetch_anisette_json(false);
  NSString* mid = [hdrs[@"X-Apple-I-MD-M"] isKindOfClass:[NSString class]] ? hdrs[@"X-Apple-I-MD-M"] : nil;
  NSString* otp = [hdrs[@"X-Apple-I-MD"] isKindOfClass:[NSString class]] ? hdrs[@"X-Apple-I-MD"] : nil;
  if (mid.length > 0 && otp.length > 0) {
    return @{@"mid_data": mid, @"otp_data": otp};
  }
  return orig_aa_dev_prov_info ? orig_aa_dev_prov_info(self, _cmd) : nil;
}

static NSString* join_key_names(NSDictionary* d);

// Optional loopback NAC/Absinthe test relay client (127.0.0.1:19836 via adb reverse).
// When unreachable, fails fast with a 5s backoff and falls back to skipping local Absinthe
// (avoiding X-MMe-Nas-E: -42184 poison header).
static std::atomic<int64_t> g_nac_dead_until_ms{0};

static NSData* fetch_nac_relay_sig(NSData* data) {
  int64_t now = monotonic_ms();
  if (now < g_nac_dead_until_ms.load(std::memory_order_acquire)) return nil;
  const void* ptr = (data && data.length > 0) ? data.bytes : "";
  size_t len = (data && data.length > 0) ? static_cast<size_t>(data.length) : 0;
  int st = 0;
  std::vector<uint8_t> resp;
  if (local_http_port(kNacRelayPort, "POST", "/absinthe-sign",
                      "application/octet-stream", ptr, len, &st, resp) &&
      st == 200 && !resp.empty() && resp.size() <= 16384) {
    return [NSData dataWithBytes:resp.data() length:resp.size()];
  }
  g_nac_dead_until_ms.store(now + 5000LL, std::memory_order_release);
  return nil;
}

static void (*orig_aa_absinthe_hdrs)(id, SEL, id, id, void (^)(NSDictionary*, NSError*)) = nullptr;
static void hook_aa_absinthe_hdrs(id, SEL, id data, id flowID, void (^completion)(NSDictionary*, NSError*)) {
  if (!completion) return;
  void (^cb)(NSDictionary*, NSError*) = [completion copy];
  NSData* bodyCopy = [data isKindOfClass:[NSData class]] ? [(NSData*)data copy] : [NSData data];
  int hasFlow = flowID != nil ? 1 : 0;
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    @autoreleasepool {
      NSData* sig = fetch_nac_relay_sig(bodyCopy);
      if (sig.length > 0) {
        NSString* b64 = [sig base64EncodedStringWithOptions:0];
        logf("AAURLSessionContext NAC relay OK data=%lu flow=%d sig=%lu b64=%lu",
             static_cast<unsigned long>(bodyCopy.length), hasFlow,
             static_cast<unsigned long>(sig.length), static_cast<unsigned long>(b64.length));
        cb(@{@"X-MMe-Nas-Qualify": b64}, nil);
      } else {
        logf("AAURLSessionContext skip Absinthe data=%lu flow=%d",
             static_cast<unsigned long>(bodyCopy.length), hasFlow);
        cb(nil, nil);
      }
    }
  });
}

static NSString* (*orig_ak_absinthe_sig_req)(id, SEL, NSURLRequest*) = nullptr;
static NSString* hook_ak_absinthe_sig_req(id, SEL, NSURLRequest* req) {
  NSData* sig = fetch_nac_relay_sig(req.HTTPBody ?: [NSData data]);
  if (sig.length > 0) {
    logf("AKAbsintheSigner NAC relay sync OK path=%s sig=%lu",
         req.URL.path.UTF8String ?: "none", static_cast<unsigned long>(sig.length));
    return [sig base64EncodedStringWithOptions:0];
  }
  logf("AKAbsintheSigner skip sync path=%s", req.URL.path.UTF8String ?: "none");
  return nil;
}

static void (*orig_ak_absinthe_sig_req_comp)(id, SEL, NSURLRequest*, void (^)(NSString*, NSError*)) = nullptr;
static void hook_ak_absinthe_sig_req_comp(id, SEL, NSURLRequest* req, void (^completion)(NSString*, NSError*)) {
  if (!completion) return;
  void (^cb)(NSString*, NSError*) = [completion copy];
  NSData* bodyCopy = req.HTTPBody ? [req.HTTPBody copy] : [NSData data];
  NSString* pathCopy = [req.URL.path copy];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    @autoreleasepool {
      NSData* sig = fetch_nac_relay_sig(bodyCopy);
      if (sig.length > 0) {
        logf("AKAbsintheSigner NAC relay async OK path=%s sig=%lu",
             pathCopy.UTF8String ?: "none", static_cast<unsigned long>(sig.length));
        cb([sig base64EncodedStringWithOptions:0], nil);
      } else {
        logf("AKAbsintheSigner skip async path=%s", pathCopy.UTF8String ?: "none");
        cb(nil, nil);
      }
    }
  });
}

static void (*orig_aa_absinthe_signer_sig)(id, SEL, NSData*, void (^)(NSData*, NSError*)) = nullptr;
static void hook_aa_absinthe_signer_sig(id, SEL, NSData* data, void (^completion)(NSData*, NSError*)) {
  if (!completion) return;
  void (^cb)(NSData*, NSError*) = [completion copy];
  NSData* bodyCopy = [data isKindOfClass:[NSData class]] ? [(NSData*)data copy] : [NSData data];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    @autoreleasepool {
      NSData* sig = fetch_nac_relay_sig(bodyCopy);
      if (sig.length > 0) {
        logf("AAAbsintheSigner NAC relay OK data=%lu sig=%lu",
             static_cast<unsigned long>(bodyCopy.length), static_cast<unsigned long>(sig.length));
        cb(sig, nil);
      } else {
        logf("AAAbsintheSigner skip local sig data=%lu",
             static_cast<unsigned long>(bodyCopy.length));
        cb(nil, nil);
      }
    }
  });
}

// AppleAccount PET->iCloud token exchange alignment & zero-PII response observer
static id align_aa_token_exchange_req(id reqObj, const char* tag) {
  if (!reqObj || ![reqObj isKindOfClass:[NSURLRequest class]]) return reqObj;
  NSString* us = [(NSURLRequest*)reqObj URL].absoluteString;
  if (!url_is_aa_token_exchange(us)) return reqObj;
  NSDictionary* hdrs = fetch_anisette_json(false);
  NSString* ci = hdrs[@"X-Idroid-GSA-Client-Info"];
  NSString* did = hdrs[@"X-Idroid-GSA-Device-Id"];
  NSString* lu = hdrs[@"X-Apple-I-MD-LU"];
  NSString* srl = hdrs[@"X-Apple-I-SRL-NO"];
  NSString* md = hdrs[@"X-Apple-I-MD"];
  NSString* mdm = hdrs[@"X-Apple-I-MD-M"];
  if (![ci isKindOfClass:[NSString class]] || ci.length == 0 ||
      ![did isKindOfClass:[NSString class]] || did.length == 0) {
    return reqObj;
  }
  NSMutableURLRequest* mreq = [reqObj isKindOfClass:[NSMutableURLRequest class]]
      ? (NSMutableURLRequest*)reqObj
      : [(NSURLRequest*)reqObj mutableCopy];
  if (!mreq) return reqObj;
  NSString* origCi = [mreq valueForHTTPHeaderField:@"X-MMe-Client-Info"] ?: @"none";
  [mreq setValue:ci forHTTPHeaderField:@"X-MMe-Client-Info"];
  [mreq setValue:did forHTTPHeaderField:@"X-Mme-Device-Id"];
  [mreq setValue:did forHTTPHeaderField:@"Device-UDID"];
  [mreq setValue:did forHTTPHeaderField:@"X-Apple-I-Provisioning-Device-Id"];
  if ([mreq valueForHTTPHeaderField:@"X-Client-UDID"]) [mreq setValue:did forHTTPHeaderField:@"X-Client-UDID"];
  if ([mreq valueForHTTPHeaderField:@"X-Apple-Device-Id"]) [mreq setValue:did forHTTPHeaderField:@"X-Apple-Device-Id"];
  if ([lu isKindOfClass:[NSString class]] && lu.length > 0) [mreq setValue:lu forHTTPHeaderField:@"X-Apple-I-MD-LU"];
  if ([srl isKindOfClass:[NSString class]] && srl.length > 0) [mreq setValue:srl forHTTPHeaderField:@"X-Apple-I-SRL-NO"];
  if ([md isKindOfClass:[NSString class]] && md.length > 0 &&
      [mdm isKindOfClass:[NSString class]] && mdm.length > 0) {
    [mreq setValue:md forHTTPHeaderField:@"X-Apple-MD"];
    [mreq setValue:mdm forHTTPHeaderField:@"X-Apple-MD-M"];
  }
  // Unlike the sign-in requests, this one does not pass through an Absinthe signer, so sign it here.
  if ([mreq.URL.path hasPrefix:kPrefpaneDelegatesPath] &&
      [mreq valueForHTTPHeaderField:@"X-MMe-Nas-Qualify"] == nil) {
    NSData* sig = fetch_nac_relay_sig(mreq.HTTPBody ?: [NSData data]);
    if (sig.length > 0) {
      [mreq setValue:[sig base64EncodedStringWithOptions:0] forHTTPHeaderField:@"X-MMe-Nas-Qualify"];
    }
    logf("%s prefpane NAC sig=%lu", tag, static_cast<unsigned long>(sig.length));
  }
  NSString* hkeys = join_key_names(mreq.allHTTPHeaderFields);
  NSString* auth = [mreq valueForHTTPHeaderField:@"Authorization"];
  NSString* authScheme = @"none";
  if (auth.length > 0) {
    NSRange sp = [auth rangeOfString:@" "];
    authScheme = (sp.location != NSNotFound) ? [auth substringToIndex:sp.location] : @"raw";
  }
  NSString* ct = [mreq valueForHTTPHeaderField:@"Content-Type"] ?: @"none";
  NSString* ua = [mreq valueForHTTPHeaderField:@"User-Agent"] ?: @"none";
  NSString* bkeys = @"none";
  NSString* uikeys = @"none";
  NSData* bd = mreq.HTTPBody;
  if (bd.length > 0 && bd.length < 262144) {
    id parsed = [NSPropertyListSerialization propertyListWithData:bd options:0 format:NULL error:nil];
    if (![parsed isKindOfClass:[NSDictionary class]]) {
      parsed = [NSJSONSerialization JSONObjectWithData:bd options:0 error:nil];
    }
    if ([parsed isKindOfClass:[NSDictionary class]]) {
      NSDictionary* pd = (NSDictionary*)parsed;
      bkeys = join_key_names(pd);
      if ([pd[@"userInfo"] isKindOfClass:[NSDictionary class]]) {
        uikeys = join_key_names((NSDictionary*)pd[@"userInfo"]);
      }
    }
  }
  logf("aligned %s %s %s auth=%s(%lu) ct=%s origCi=%.40s ua=%.60s hkeys=[%s] body=%lu bkeys=[%s] uikeys=[%s]",
       tag, mreq.HTTPMethod.UTF8String ?: "?", mreq.URL.path.UTF8String ?: "/",
       authScheme.UTF8String ?: "none", static_cast<unsigned long>(auth.length),
       ct.UTF8String ?: "none", origCi.UTF8String ?: "none", ua.UTF8String ?: "none",
       hkeys.UTF8String ?: "none", static_cast<unsigned long>(bd.length),
       bkeys.UTF8String ?: "none", uikeys.UTF8String ?: "none");
  return mreq;
}

static id (*orig_aa_base_req_url_req)(id, SEL) = nullptr;
static id hook_aa_base_req_url_req(id self, SEL _cmd) {
  id reqObj = orig_aa_base_req_url_req ? orig_aa_base_req_url_req(self, _cmd) : nil;
  if (!reqObj || ![reqObj isKindOfClass:[NSURLRequest class]]) return reqObj;
  if (!url_is_icloud_host([(NSURLRequest*)reqObj URL].absoluteString)) return reqObj;
  NSMutableURLRequest* mreq = [reqObj isKindOfClass:[NSMutableURLRequest class]]
      ? (NSMutableURLRequest*)reqObj
      : [(NSURLRequest*)reqObj mutableCopy];
  if (mreq) apply_gsa_identity_to_mreq(mreq, nil, "AAReq");
  return mreq ?: reqObj;
}

static id (*orig_aa_login_delegates_url_req)(id, SEL) = nullptr;
static id hook_aa_login_delegates_url_req(id self, SEL _cmd) {
  id reqObj = orig_aa_login_delegates_url_req ? orig_aa_login_delegates_url_req(self, _cmd) : nil;
  return align_aa_token_exchange_req(reqObj, "AALoginDelegatesReq");
}

static id (*orig_aa_login_acct_url_req)(id, SEL) = nullptr;
static id hook_aa_login_acct_url_req(id self, SEL _cmd) {
  id reqObj = orig_aa_login_acct_url_req ? orig_aa_login_acct_url_req(self, _cmd) : nil;
  return align_aa_token_exchange_req(reqObj, "AALoginAccountReq");
}

static void (*orig_aa_ctx_appleid_hdrs)(id, SEL, id, id, id, void (^)(BOOL, NSDictionary*)) = nullptr;
static void hook_aa_ctx_appleid_hdrs(id self, SEL _cmd, id session, id task, id response,
                                     void (^completionHandler)(BOOL, NSDictionary*)) {
  if (!orig_aa_ctx_appleid_hdrs) {
    if (completionHandler) completionHandler(NO, nil);
    return;
  }
  NSString* taskUrlStr = nil;
  bool hasClientUdid = false;
  if (completionHandler && task) {
    id req = [task respondsToSelector:@selector(currentRequest)]
        ? ((id (*)(id, SEL))objc_msgSend)(task, @selector(currentRequest))
        : nil;
    if (!req && [task respondsToSelector:@selector(originalRequest)]) {
      req = ((id (*)(id, SEL))objc_msgSend)(task, @selector(originalRequest));
    }
    if ([req isKindOfClass:[NSURLRequest class]]) {
      NSURLRequest* ur = (NSURLRequest*)req;
      taskUrlStr = ur.URL.absoluteString;
      hasClientUdid = ([ur valueForHTTPHeaderField:@"X-Client-UDID"] != nil);
    }
  }
  if (!url_is_icloud_host(taskUrlStr)) {
    orig_aa_ctx_appleid_hdrs(self, _cmd, session, task, response, completionHandler);
    return;
  }
  void (^cb)(BOOL, NSDictionary*) = [completionHandler copy];
  NSString* urlCopy = [taskUrlStr copy];
  long respSt = [response isKindOfClass:[NSHTTPURLResponse class]]
      ? static_cast<long>([(NSHTTPURLResponse*)response statusCode]) : -1L;
  orig_aa_ctx_appleid_hdrs(self, _cmd, session, task, response, ^(BOOL shouldRetry, NSDictionary* hdrsIn) {
    NSString* inKeys = join_key_names(hdrsIn);
    if (shouldRetry) {
      NSString* ci = nil;
      NSString* did = nil;
      NSString* lu = nil;
      NSString* srl = nil;
      if (get_cached_gsa_identity(&ci, &did, &lu, &srl) && ci.length > 0 && did.length > 0) {
        NSMutableDictionary* m = [hdrsIn isKindOfClass:[NSDictionary class]]
            ? [hdrsIn mutableCopy]
            : [NSMutableDictionary dictionaryWithCapacity:10];
        dict_set_ci(m, @"X-MMe-Client-Info", ci);
        dict_set_ci(m, @"X-Mme-Device-Id", did);
        dict_set_ci(m, @"Device-UDID", did);
        dict_set_ci(m, @"X-Apple-I-Provisioning-Device-Id", did);
        dict_set_ci(m, @"X-Apple-Device-Id", did);
        if (hasClientUdid) dict_set_ci(m, @"X-Client-UDID", did);
        if (lu.length > 0) dict_set_ci(m, @"X-Apple-I-MD-LU", lu);
        if (srl.length > 0) dict_set_ci(m, @"X-Apple-I-SRL-NO", srl);
        NSURL* pu = [NSURL URLWithString:urlCopy];
        id srlObj = dict_get_ci(m, @"X-Apple-I-SRL-NO");
        unsigned long srlLen = [srlObj isKindOfClass:[NSString class]] ? (unsigned long)[(NSString*)srlObj length] : 0UL;
        logf("AAURLSessionCtx path=%s resp=%ld retry=1 srlLen=%lu in=[%s] out=[%s]",
             pu.path.UTF8String ?: "/", respSt, srlLen, inKeys.UTF8String ?: "none",
             join_key_names(m).UTF8String ?: "none");
        cb(shouldRetry, [m copy]);
        return;
      }
    }
    NSURL* pu = [NSURL URLWithString:urlCopy];
    logf("AAURLSessionCtx path=%s resp=%ld retry=%d in=[%s]",
         pu.path.UTF8String ?: "/", respSt, shouldRetry ? 1 : 0, inKeys.UTF8String ?: "none");
    cb(shouldRetry, hdrsIn);
  });
}

// The prefpane answer names the account only inside its delegates, but AppleAccount reads a "dsid" at
// the top, as the iosbuddy answer has it. Returns the answer with that added, or `data` as it was.
static id add_delegates_dsid(id httpResponse, id data) {
  if (![httpResponse isKindOfClass:[NSHTTPURLResponse class]] || ![data isKindOfClass:[NSData class]]) return data;
  NSHTTPURLResponse* hr = (NSHTTPURLResponse*)httpResponse;
  NSData* body = (NSData*)data;
  if (hr.statusCode != 200 || ![hr.URL.path hasPrefix:kPrefpaneDelegatesPath] ||
      body.length == 0 || body.length >= 262144) {
    return data;
  }
  NSPropertyListFormat fmt = NSPropertyListXMLFormat_v1_0;
  id root = [NSPropertyListSerialization propertyListWithData:body options:0 format:&fmt error:nil];
  if (![root isKindOfClass:[NSDictionary class]] || root[@"dsid"] != nil) return data;
  auto as_dict = [](id o) -> NSDictionary* { return [o isKindOfClass:[NSDictionary class]] ? o : nil; };
  NSDictionary* info = as_dict(as_dict(as_dict(as_dict(root[@"delegates"])[@"com.apple.mobileme"])
                                           [@"service-data"])[@"appleAccountInfo"]);
  id dsid = info[@"dsid"] ?: info[@"dsPrsID"];
  if ([dsid isKindOfClass:[NSNumber class]]) dsid = [dsid stringValue];
  if (![dsid isKindOfClass:[NSString class]] || [(NSString*)dsid length] == 0) {
    logf("AAResponse prefpane delegates without a dsid");
    return data;
  }
  NSMutableDictionary* patched = [root mutableCopy];
  patched[@"dsid"] = dsid;
  NSData* out = [NSPropertyListSerialization dataWithPropertyList:patched format:fmt options:0 error:nil];
  logf("AAResponse prefpane delegates: added dsid ok=%d", out.length > 0 ? 1 : 0);
  return out.length > 0 ? out : data;
}

typedef id (*aa_resp_init_fn_t)(__attribute__((ns_consumed)) id, SEL, id, id, id)
    __attribute__((ns_returns_retained));
static aa_resp_init_fn_t orig_aa_resp_init_media = nullptr;
__attribute__((ns_returns_retained))
static id hook_aa_resp_init_media(__attribute__((ns_consumed)) id self, SEL _cmd,
                                  id httpResponse, id data, id mediaType) {
  if (!orig_aa_resp_init_media) return nil;
  data = add_delegates_dsid(httpResponse, data);
  id ret = orig_aa_resp_init_media(self, _cmd, httpResponse, data, mediaType);
  if (ret && [httpResponse isKindOfClass:[NSHTTPURLResponse class]]) {
    NSHTTPURLResponse* hr = (NSHTTPURLResponse*)httpResponse;
    NSString* host = hr.URL.host;
    NSString* path = hr.URL.path;
    long httpSt = static_cast<long>(hr.statusCode);
    long plistSt = -9999;
    if ([ret respondsToSelector:sel_registerName("status")]) {
      id stObj = ((id (*)(id, SEL))objc_msgSend)(ret, sel_registerName("status"));
      if ([stObj respondsToSelector:@selector(integerValue)]) plistSt = [stObj integerValue];
    }
    NSString* rhkeys = join_key_names(hr.allHeaderFields);
    NSString* mmeErr = [hr valueForHTTPHeaderField:@"X-MMe-Error"] ?: @"none";
    NSString* reasonCode = [hr valueForHTTPHeaderField:@"x-apple-reason-code"] ?:
                           [hr valueForHTTPHeaderField:@"X-Apple-Reason"] ?:
                           [hr valueForHTTPHeaderField:@"X-MMe-Nas-Error"] ?: @"none";
    NSString* part = [hr valueForHTTPHeaderField:@"x-apple-user-partition"] ?: @"none";
    NSString* rct = [hr valueForHTTPHeaderField:@"Content-Type"] ?: @"none";
    NSString* bkeys = @"none";
    NSDictionary* dialog = nil;
    if ([data isKindOfClass:[NSData class]] && [(NSData*)data length] > 0 && [(NSData*)data length] < 131072) {
      id pl = [NSPropertyListSerialization propertyListWithData:(NSData*)data options:0 format:NULL error:nil];
      if (![pl isKindOfClass:[NSDictionary class]]) {
        pl = [NSJSONSerialization JSONObjectWithData:(NSData*)data options:0 error:nil];
      }
      if ([pl isKindOfClass:[NSDictionary class]]) {
        bkeys = join_key_names((NSDictionary*)pl);
        dialog = (NSDictionary*)pl;
      }
    }
    logf("AAResponse host=%s path=%s http=%ld status=%ld bytes=%lu ct=%s reasonCode=%s part=%s mmeErr=%s rhkeys=[%s] bkeys=[%s]",
         host.UTF8String ?: "?", path.UTF8String ?: "/", httpSt, plistSt,
         [data isKindOfClass:[NSData class]] ? (unsigned long)[(NSData*)data length] : 0UL,
         rct.UTF8String ?: "none", reasonCode.UTF8String ?: "none", part.UTF8String ?: "none",
         mmeErr.UTF8String ?: "none", rhkeys.UTF8String ?: "none",
         bkeys.UTF8String ?: "none");
    // Diagnostic branch only (diag-409-dialog): reveal Apple's dialog reason
    // for HTTP errors. Allowlisted keys only, NSString/NSNumber only,
    // truncated, control chars stripped, emails/long digit runs redacted.
    if (httpSt >= 400 && dialog) {
      NSString* (^field)(NSString*) = ^NSString*(NSString* key) {
        id v = dialog[key];
        NSString* s = nil;
        if ([v isKindOfClass:[NSString class]]) s = (NSString*)v;
        else if ([v isKindOfClass:[NSNumber class]]) s = [(NSNumber*)v stringValue];
        if (!s) return @"-";
        if (s.length > 300) s = [s substringToIndex:300];
        NSMutableString* m = [NSMutableString stringWithCapacity:s.length];
        for (NSUInteger i = 0; i < s.length; i++) {
          unichar c = [s characterAtIndex:i];
          [m appendFormat:@"%C", (c < 0x20 || c == 0x7f) ? (unichar)' ' : c];
        }
        s = m;
        NSRegularExpression* emailRe = [NSRegularExpression
            regularExpressionWithPattern:@"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+"
                                 options:0 error:nil];
        s = [emailRe stringByReplacingMatchesInString:s options:0
                                                range:NSMakeRange(0, s.length)
                                         withTemplate:@"[email]"];
        NSRegularExpression* digitRe = [NSRegularExpression
            regularExpressionWithPattern:@"[0-9]{7,}" options:0 error:nil];
        s = [digitRe stringByReplacingMatchesInString:s options:0
                                                range:NSMakeRange(0, s.length)
                                         withTemplate:@"[digits]"];
        return s;
      };
      // Link targets: host+path only, query/fragment stripped (may carry tokens).
      NSString* (^linkfield)(NSString*) = ^NSString*(NSString* key) {
        id v = dialog[key];
        if (![v isKindOfClass:[NSString class]] || [(NSString*)v length] == 0) return @"-";
        NSURL* u = [NSURL URLWithString:(NSString*)v];
        if (!u.host) return @"(relative)";
        return [NSString stringWithFormat:@"%@%@", u.host, u.path ?: @"/"];
      };
      logf("AADialog http=%ld errorID=\"%s\" dialogType=\"%s\" header=\"%s\" body=\"%s\" desc=\"%s\" localizedError=\"%s\" defaultButton=\"%s\" alternateButton=\"%s\" protocolVersion=\"%s\" defaultLink=%s alternateLink=%s helpLink=%s",
           httpSt,
           field(@"ErrorID").UTF8String ?: "-",
           field(@"DialogType").UTF8String ?: "-",
           field(@"Header").UTF8String ?: "-",
           field(@"Body").UTF8String ?: "-",
           field(@"description").UTF8String ?: "-",
           field(@"localizedError").UTF8String ?: "-",
           field(@"DefaultButtonLabel").UTF8String ?: "-",
           field(@"AlternateButtonLabel").UTF8String ?: "-",
           field(@"protocolVersion").UTF8String ?: "-",
           linkfield(@"DefaultButtonLink").UTF8String ?: "-",
           linkfield(@"AlternateButtonLink").UTF8String ?: "-",
           linkfield(@"HelpLink").UTF8String ?: "-");
    }
    // Terms-acceptance flow diagnosis: did genericTermsUI answer, and with what shape?
    if (path && [path containsString:@"genericTermsUI"]) {
      logf("AATermsResp http=%ld bytes=%lu ct=%s bkeys=[%s]",
           httpSt,
           [data isKindOfClass:[NSData class]] ? (unsigned long)[(NSData*)data length] : 0UL,
           rct.UTF8String ?: "none", bkeys.UTF8String ?: "none");
    }
  }
  return ret;
}

// ============================================================================
// PART 2: mobileactivationd local activation state (strictly mobileactivationd)
// ============================================================================

static BOOL (*orig_mad_should_hactivate)(id, SEL) = nullptr;
static BOOL hook_mad_should_hactivate(id, SEL) { return YES; }

static void (*orig_mad_get_state)(id, SEL, void (^)(id, id)) = nullptr;
static void hook_mad_get_state(id self, SEL _cmd, void (^completion)(id, id)) {
  if (!orig_mad_get_state) {
    if (completion) completion(@"Activated", nil);
    return;
  }
  if (!completion) {
    orig_mad_get_state(self, _cmd, completion);
    return;
  }
  void (^cb)(id, id) = [completion copy];
  orig_mad_get_state(self, _cmd, ^(id state, id err) {
    if ([state isKindOfClass:[NSDictionary class]]) {
      NSDictionary* d = (NSDictionary*)state;
      id cur = d[@"ActivationState"];
      if ([cur isKindOfClass:[NSString class]] && [(NSString*)cur isEqualToString:@"Activated"] && !err) {
        cb(state, nil);
        return;
      }
      NSMutableDictionary* md = [d mutableCopy];
      md[@"ActivationState"] = @"Activated";
      cb(md, nil);
      return;
    }
    if ([state isKindOfClass:[NSString class]]) {
      cb(@"Activated", nil);
      return;
    }
    cb(state ?: @"Activated", state ? err : nil);
  });
}

// ============================================================================
// PART 3: Keychain akpu -> cku ObjC hooks + cdpd non-SEP guard
// ============================================================================

static id remap_accessibility_obj(id acc) {
  if ([acc isKindOfClass:[NSString class]] &&
      [acc isEqualToString:(__bridge NSString*)kSecAttrAccessibleWhenPasscodeSetThisDeviceOnly]) {
    return (__bridge id)kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly;
  }
  return acc;
}

static NSDictionary* remap_kc_options(id opts) {
  if (![opts isKindOfClass:[NSDictionary class]]) return opts;
  NSDictionary* d = (NSDictionary*)opts;
  id acc = d[(__bridge id)kSecAttrAccessible];
  id ac = d[(__bridge id)kSecAttrAccessControl];
  bool need = (ac != nil) ||
              ([acc isKindOfClass:[NSString class]] &&
               [acc isEqualToString:(__bridge NSString*)kSecAttrAccessibleWhenPasscodeSetThisDeviceOnly]);
  if (!need) return d;
  NSMutableDictionary* m = [d mutableCopy];
  if (ac) [m removeObjectForKey:(__bridge id)kSecAttrAccessControl];
  m[(__bridge id)kSecAttrAccessible] = (__bridge id)kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly;
  return m;
}

static void (*orig_acd_kc_add)(id, SEL, id, id, id, id, id, NSError* __autoreleasing*) = nullptr;
static void hook_acd_kc_add(id self, SEL _cmd, id svc, id user, id grp, id pwd, id opts, NSError* __autoreleasing* err) {
  if (orig_acd_kc_add) orig_acd_kc_add(self, _cmd, svc, user, grp, pwd, remap_kc_options(opts), err);
}

static void (*orig_acd_kc_update)(id, SEL, id, id, id, id, id, NSError* __autoreleasing*) = nullptr;
static void hook_acd_kc_update(id self, SEL _cmd, id svc, id user, id grp, id vals, id opts, NSError* __autoreleasing* err) {
  if (orig_acd_kc_update) orig_acd_kc_update(self, _cmd, svc, user, grp, remap_kc_options(vals), remap_kc_options(opts), err);
}

static BOOL (*orig_acd_mgr_add)(id, SEL, id, id, id, id, id, BOOL, BOOL, NSError* __autoreleasing*) = nullptr;
static BOOL hook_acd_mgr_add(id self, SEL _cmd, id item, id svc, id user, id grp, id acc, BOOL syncable, BOOL, NSError* __autoreleasing* err) {
  return orig_acd_mgr_add ? orig_acd_mgr_add(self, _cmd, item, svc, user, grp, remap_accessibility_obj(acc), syncable, NO, err) : NO;
}

static BOOL (*orig_acd_mgr_set)(id, SEL, id, id, id, id, id, BOOL, BOOL, id, NSError* __autoreleasing*) = nullptr;
static BOOL hook_acd_mgr_set(id self, SEL _cmd, id item, id svc, id user, id grp, id acc, BOOL syncable, BOOL, id opts, NSError* __autoreleasing* err) {
  return orig_acd_mgr_set ? orig_acd_mgr_set(self, _cmd, item, svc, user, grp, remap_accessibility_obj(acc), syncable, NO, remap_kc_options(opts), err) : NO;
}

static void (*orig_cdpd_handle_state)(id, SEL, id, id, void (^)(BOOL, BOOL, NSError*)) = nullptr;
static void hook_cdpd_handle_state(id self, SEL _cmd, id ctx, id uiProvider, void (^completion)(BOOL, BOOL, NSError*)) {
  if (uiProvider != nil) {
    logf("cdpd: handleCloudDataProtectionState interactive -> short-circuit (YES, NO, nil)");
    if (completion) {
      void (^cb)(BOOL, BOOL, NSError*) = [completion copy];
      dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{ cb(YES, NO, nil); });
    }
    return;
  }
  if (orig_cdpd_handle_state) orig_cdpd_handle_state(self, _cmd, ctx, uiProvider, completion);
}

static void (*orig_cdpd_repair_cdp)(id, SEL, id, id, void (^)(BOOL, NSError*)) = nullptr;
static void hook_cdpd_repair_cdp(id self, SEL _cmd, id ctx, id uiProvider, void (^completion)(BOOL, NSError*)) {
  if (uiProvider != nil) {
    logf("cdpd: repairCloudDataProtectionState interactive -> short-circuit");
    reply_ok_bool_async(completion, YES);
    return;
  }
  if (orig_cdpd_repair_cdp) orig_cdpd_repair_cdp(self, _cmd, ctx, uiProvider, completion);
}

static void (*orig_cdpd_repair_pdp)(id, SEL, id, id, void (^)(BOOL, NSError*)) = nullptr;
static void hook_cdpd_repair_pdp(id self, SEL _cmd, id ctx, id uiProvider, void (^completion)(BOOL, NSError*)) {
  if (uiProvider != nil) {
    logf("cdpd: repairPDPState interactive -> short-circuit");
    reply_ok_bool_async(completion, YES);
    return;
  }
  if (orig_cdpd_repair_pdp) orig_cdpd_repair_pdp(self, _cmd, ctx, uiProvider, completion);
}

static void (*orig_cdpd_should_repair)(id, SEL, id, BOOL, void (^)(BOOL, NSError*)) = nullptr;
static void hook_cdpd_should_repair(id, SEL, id, BOOL, void (^completion)(BOOL, NSError*)) {
  reply_ok_bool_async(completion, NO);
}

static void (*orig_cdpd_should_auth_repair)(id, SEL, id, BOOL, void (^)(BOOL, NSError*)) = nullptr;
static void hook_cdpd_should_auth_repair(id, SEL, id, BOOL, void (^completion)(BOOL, NSError*)) {
  reply_ok_bool_async(completion, NO);
}

static void (*orig_cdpd_should_silent_escrow)(id, SEL, id, BOOL, void (^)(BOOL, NSError*)) = nullptr;
static void hook_cdpd_should_silent_escrow(id, SEL, id, BOOL, void (^completion)(BOOL, NSError*)) {
  reply_ok_bool_async(completion, NO);
}

static BOOL (*orig_cdpd_allow_enroll)(id, SEL) = nullptr;
static BOOL hook_cdpd_allow_enroll(id, SEL) { return NO; }

// ============================================================================
// PART 4: App Store / Store / AMS / Mescal / FairPlay-guard / MediaToken hooks
// ============================================================================

// Storefront apiToken capture + AMSMediaTokenService fallback (for AppStore browse)
static pthread_mutex_t g_token_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t g_token_cv = PTHREAD_COND_INITIALIZER;
static char g_api_token[1536] = "";

static void capture_api_token(NSData* data) {
  if (!data || data.length < 40 || data.length > 65536) return;
  NSString* str = [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding];
  const char* body = str.UTF8String;
  if (!body) return;
  char best[1536] = "";
  size_t best_len = 0;
  for (const char* p = body; *p != '\0'; ++p) {
    if (*p == '"') {
      const char* end = strchr(p + 1, '"');
      if (!end) break;
      size_t len = static_cast<size_t>(end - p - 1);
      if (len > best_len && len < sizeof(best)) {
        best_len = len;
        memcpy(best, p + 1, len);
        best[len] = '\0';
      }
      p = end;
    }
  }
  if (best_len > 40) {
    pthread_mutex_lock(&g_token_mu);
    bool changed = (strcmp(g_api_token, best) != 0);
    if (changed) {
      strlcpy(g_api_token, best, sizeof(g_api_token));
      pthread_cond_broadcast(&g_token_cv);
    }
    pthread_mutex_unlock(&g_token_mu);
    if (changed) {
      static std::atomic<uint32_t> s_tok_cnt{0};
      uint32_t c = s_tok_cnt.fetch_add(1, std::memory_order_relaxed) + 1;
      if (c <= 3 || (c % 25) == 0) {
        logf("captured storefront apiToken #%u (%zu chars)", c, best_len);
      }
    }
  }
}

static id make_media_token() {
  Class tokCls = objc_getClass("AMSMediaToken");
  if (!tokCls) return nil;
  char buf[1536] = "";
  pthread_mutex_lock(&g_token_mu);
  strlcpy(buf, g_api_token, sizeof(buf));
  pthread_mutex_unlock(&g_token_mu);
  NSString* tokStr = buf[0] ? [NSString stringWithUTF8String:buf] : @"idroid-media-token";
  NSDate* exp = [NSDate dateWithTimeIntervalSinceNow:36000.0];
  typedef id (*media_tok_init_fn_t)(__attribute__((ns_consumed)) id, SEL, id, id, double, BOOL)
      __attribute__((ns_returns_retained));
  id allocObj = ((objc_alloc_fn_t)objc_msgSend)((id)tokCls, sel_registerName("alloc"));
  if (!allocObj) return nil;
  return ((media_tok_init_fn_t)objc_msgSend)(
      allocObj, sel_registerName("initWithString:expirationDate:lifetime:valid:"),
      tokStr, exp, 36000.0, YES);
}

static id (*orig_fetch_media_token)(id, SEL) = nullptr;
static id hook_fetch_media_token(id self, SEL _cmd) {
  if (!orig_fetch_media_token) return nil;
  if (!g_is_appstore) return orig_fetch_media_token(self, _cmd);
  Class mutCls = objc_getClass("AMSMutablePromise");
  id ours = mutCls ? [[mutCls alloc] init] : nil;
  id real = orig_fetch_media_token(self, _cmd);
  if (!ours || !real || ![real respondsToSelector:sel_registerName("addFinishBlock:")]) return real;
  void (^finishBlock)(id, id) = ^(id result, id error) {
    if (((BOOL (*)(id, SEL))objc_msgSend)(ours, sel_registerName("isFinished"))) return;
    if (result) {
      static std::atomic<uint32_t> s_mt_ok{0};
      uint32_t c = s_mt_ok.fetch_add(1, std::memory_order_relaxed) + 1;
      if (c <= 3 || (c % 25) == 0) {
        logf("AppStore fetchMediaToken #%u -> real token OK", c);
      }
      ((void (*)(id, SEL, id))objc_msgSend)(ours, sel_registerName("finishWithResult:"), result);
      return;
    }
    logf("AppStore fetchMediaToken failed (%s); waiting for storefront apiToken",
         [error isKindOfClass:[NSError class]] ? [(NSError*)error localizedDescription].UTF8String : "nil");
    dispatch_async(dispatch_get_global_queue(QOS_CLASS_DEFAULT, 0), ^{
      int64_t end_ms = monotonic_ms() + 12000LL;
      pthread_mutex_lock(&g_token_mu);
      while (g_api_token[0] == '\0') {
        int64_t rem_ms = end_ms - monotonic_ms();
        if (rem_ms <= 0) break;
        struct timespec rel{};
        rel.tv_sec = static_cast<time_t>(rem_ms / 1000LL);
        rel.tv_nsec = static_cast<long>((rem_ms % 1000LL) * 1000000LL);
        if (pthread_cond_timedwait_relative_np(&g_token_cv, &g_token_mu, &rel) != 0) break;
      }
      pthread_mutex_unlock(&g_token_mu);
      if (!((BOOL (*)(id, SEL))objc_msgSend)(ours, sel_registerName("isFinished"))) {
        id made = make_media_token();
        if (made) {
          logf("AppStore fetchMediaToken -> fallback token served");
          ((void (*)(id, SEL, id))objc_msgSend)(ours, sel_registerName("finishWithResult:"), made);
        } else if ([ours respondsToSelector:sel_registerName("finishWithError:")]) {
          NSError* ferr = [error isKindOfClass:[NSError class]]
              ? (NSError*)error
              : [NSError errorWithDomain:@"AMSErrorDomain" code:301 userInfo:nil];
          ((void (*)(id, SEL, id))objc_msgSend)(ours, sel_registerName("finishWithError:"), ferr);
        }
      }
    });
  };
  ((void (*)(id, SEL, id))objc_msgSend)(real, sel_registerName("addFinishBlock:"), finishBlock);
  return ours;
}

// AMSURLSession capture apiToken (and trace AppStore/Store URLs briefly)
enum class AuthNativeMode { kOff = 0, kFast = 1, kItunesUa = 2, kMacFast = 3 };

static AuthNativeMode read_auth_native_mode() {
  char buf[32] = "";
  static const char* const path = idroid_jbpath("/var/db/idroid-auth/auth_native_mode.txt");
  int fd = open(path, O_RDONLY);
  if (fd < 0) return AuthNativeMode::kMacFast;  // default: /auth/v1/native/fast + macOS dt:1 UA (matches SAP-200)
  ssize_t n = read(fd, buf, sizeof(buf) - 1);
  close(fd);
  if (n <= 0) return AuthNativeMode::kMacFast;
  buf[n] = '\0';
  buf[strcspn(buf, "\r\n \t")] = '\0';
  if (strcasecmp(buf, "off") == 0) return AuthNativeMode::kOff;
  if (strcasecmp(buf, "fast") == 0) return AuthNativeMode::kFast;
  if (strcasecmp(buf, "itunes-ua") == 0) return AuthNativeMode::kItunesUa;
  return AuthNativeMode::kMacFast;
}

static NSString* join_key_names(NSDictionary* d) {
  if (![d isKindOfClass:[NSDictionary class]] || d.count == 0) return @"none";
  NSArray* sorted = [[d allKeys] sortedArrayUsingComparator:^NSComparisonResult(id a, id b) {
    NSString* sa = [a isKindOfClass:[NSString class]] ? (NSString*)a : @"";
    NSString* sb = [b isKindOfClass:[NSString class]] ? (NSString*)b : @"";
    return [sa caseInsensitiveCompare:sb];
  }];
  NSMutableString* out = [NSMutableString string];
  for (id k in sorted) {
    if (![k isKindOfClass:[NSString class]]) continue;
    if (out.length > 0) [out appendString:@","];
    [out appendString:(NSString*)k];
    if (out.length > 600) {
      [out appendString:@",..."];
      break;
    }
  }
  return out.length > 0 ? out : @"none";
}

static NSString* const kMacStoreUA =
    @"MacAppStore/3.0 TestFlight/4.4.0 (Macintosh; OS X 13.1; 22C65) AppleWebKit/8614.3.7.1.5 AMS/1 (dt:1)";

// buyProduct refuses an app whose Mac version needs a newer macOS than the one named here, so name the
// macOS idroid-anisetted already gives iCloud (kClientInfoGsa). Sign-in keeps kMacStoreUA: the store
// tokens are aligned with it.
static NSString* const kMacStoreBuyUA =
    @"MacAppStore/3.0 TestFlight/4.4.0 (Macintosh; OS X 26.6; 25F84) AppleWebKit/8614.3.7.1.5 AMS/1 (dt:1)";

// MZBuy answers HTTP 500 when an app that has both a Mac and an iPhone build is got for the first time.
// AMS takes no other answer in place of that one, so the hook gets the app through the Configurator,
// has the purchase repeated as the download of an owned app, and answers the repeated one.
static pthread_mutex_t g_redownload_mu = PTHREAD_MUTEX_INITIALIZER;
static NSMutableDictionary<NSNumber*, NSNumber*>* g_redownload_since = nil;  // item -> monotonic_ms
static NSMutableDictionary<NSNumber*, NSDictionary*>* g_redownload_answer = nil;  // item -> what to answer

// False when the item was already repeated a moment ago, so that a lasting error reaches the App Store.
static bool begin_redownload(uint64_t item) {
  const int64_t now = monotonic_ms();
  pthread_mutex_lock(&g_redownload_mu);
  if (!g_redownload_since) g_redownload_since = [NSMutableDictionary dictionary];
  NSNumber* since = g_redownload_since[@(item)];
  const bool fresh = !since || now - since.longLongValue > 30000LL;
  if (fresh) g_redownload_since[@(item)] = @(now);
  pthread_mutex_unlock(&g_redownload_mu);
  return fresh;
}

static void set_redownload_answer(uint64_t item, NSDictionary* answer) {
  pthread_mutex_lock(&g_redownload_mu);
  if (!g_redownload_answer) g_redownload_answer = [NSMutableDictionary dictionary];
  g_redownload_answer[@(item)] = answer;
  g_redownload_since[@(item)] = @(monotonic_ms());
  pthread_mutex_unlock(&g_redownload_mu);
}

static NSDictionary* take_redownload_answer(uint64_t item) {
  pthread_mutex_lock(&g_redownload_mu);
  NSDictionary* answer = g_redownload_answer[@(item)];
  NSNumber* since = g_redownload_since[@(item)];
  if (answer) {
    [g_redownload_answer removeObjectForKey:@(item)];
    [g_redownload_since removeObjectForKey:@(item)];
  }
  pthread_mutex_unlock(&g_redownload_mu);
  return since && monotonic_ms() - since.longLongValue <= 30000LL ? answer : nil;
}

static void rewrite_buy_as_redownload(NSMutableURLRequest* req) {
  NSData* body = req.HTTPBody;
  if (body.length == 0) return;
  NSPropertyListFormat format = NSPropertyListXMLFormat_v1_0;
  id fields = [NSPropertyListSerialization propertyListWithData:body options:0 format:&format error:nil];
  if (![fields isKindOfClass:[NSDictionary class]] || ![fields[@"pricingParameters"] isEqual:@"STDQ"]) return;
  id item = fields[@"salableAdamId"];
  if (![item respondsToSelector:@selector(longLongValue)]) return;
  pthread_mutex_lock(&g_redownload_mu);
  NSNumber* since = g_redownload_since[@([item longLongValue])];
  pthread_mutex_unlock(&g_redownload_mu);
  if (!since || monotonic_ms() - since.longLongValue > 30000LL) return;
  NSMutableDictionary* changed = [(NSDictionary*)fields mutableCopy];
  changed[@"pricingParameters"] = @"STDRDL";
  [changed removeObjectForKey:@"appExtVrsId"];  // the App Store names no version for an owned app
  NSData* data = [NSPropertyListSerialization dataWithPropertyList:changed format:format options:0 error:nil];
  if (data.length == 0) return;
  req.HTTPBody = data;
  if ([req valueForHTTPHeaderField:@"Content-Length"]) {
    [req setValue:[NSString stringWithFormat:@"%lu", static_cast<unsigned long>(data.length)]
        forHTTPHeaderField:@"Content-Length"];
  }
  logf("rewrite buyProduct item=%lld as a redownload", [item longLongValue]);
}

static bool dd_is_buy_path(NSString* path);
static bool dd_is_store_buy_host(NSString* host);

static id rewrite_store_request(id req) {
  if (!g_is_store_proc || !req || ![req isKindOfClass:[NSURLRequest class]]) return req;
  NSURLRequest* urlReq = (NSURLRequest*)req;
  NSURL* url = urlReq.URL;
  NSString* method = urlReq.HTTPMethod;
  NSString* host = url.host;
  NSString* path = url.path;
  if (!url || !method || !host || !path) return req;
  if ([method caseInsensitiveCompare:@"POST"] != NSOrderedSame) return req;

  // 1) buyProduct on *-buy.itunes.apple.com and confirmBuy on *-buylite.itunes.apple.com:
  //    Use MacAppStore (dt:1) UA to match our SAP-200 / mz_at0 / X-Token (dt:1) session and
  //    12-hex store_guid + kbsync(hardware6). Live-verified to return HTTP 200 st=0 songs=1
  //    dp=0 (plaintext universal iOS IPA from iosapps.itunes.apple.com) + sinfs=1!
  if (g_is_appstored && dd_is_store_buy_host(host) && dd_is_buy_path(path)) {
    NSMutableURLRequest* mreq = [urlReq mutableCopy];
    if (!mreq) return req;
    [mreq setValue:kMacStoreBuyUA forHTTPHeaderField:@"User-Agent"];
    [mreq setValue:nil forHTTPHeaderField:@"X-Apple-TA-Device"];
    [mreq setValue:nil forHTTPHeaderField:@"X-Apple-TA-OS-Version"];
    logf("rewrite POST %s User-Agent -> MacAppStore (dt:1)", path.UTF8String ?: "/");
    rewrite_buy_as_redownload(mreq);
    return mreq;
  }

  // 2) Store auth: /auth/v1/native -> /auth/v1/native/fast + MacAppStore (dt:1) UA
  if ([host caseInsensitiveCompare:@"auth.itunes.apple.com"] != NSOrderedSame) return req;
  if (![path isEqualToString:@"/auth/v1/native"]) return req;

  AuthNativeMode mode = read_auth_native_mode();
  if (mode == AuthNativeMode::kOff) return req;
  NSMutableURLRequest* mreq = [urlReq mutableCopy];
  if (!mreq) return req;
  if (mode == AuthNativeMode::kMacFast || mode == AuthNativeMode::kFast) {
    NSURLComponents* comps = [NSURLComponents componentsWithURL:url resolvingAgainstBaseURL:NO];
    if (!comps) return req;
    // Apple 301-redirects the slashed path and AMS treats the redirect as a sign-in failure; the canonical path has no trailing slash.
    comps.path = @"/auth/v1/native/fast";
    if (!comps.URL) return req;
    mreq.URL = comps.URL;
    if (mode == AuthNativeMode::kMacFast) {
      [mreq setValue:kMacStoreUA forHTTPHeaderField:@"User-Agent"];
      NSString* lu = nil;
      if (get_cached_gsa_identity(nullptr, nullptr, &lu) && lu.length > 0) {
        [mreq setValue:lu forHTTPHeaderField:@"X-Apple-I-MD-LU"];
      }
      logf("rewrite POST /auth/v1/native -> /auth/v1/native/fast + MacAppStore (dt:1)");
    } else {
      logf("rewrite POST /auth/v1/native -> /auth/v1/native/fast");
    }
    return mreq;
  }
  if (mode == AuthNativeMode::kItunesUa) {
    [mreq setValue:@"iTunes/12.13 (Macintosh; OS X 14.5)" forHTTPHeaderField:@"User-Agent"];
    logf("rewrite POST /auth/v1/native User-Agent -> iTunes/12.13");
    return mreq;
  }
  return req;
}

static bool is_thinning_header_name(NSString* k) {
  if (![k isKindOfClass:[NSString class]]) return false;
  NSString* low = k.lowercaseString;
  return [low isEqualToString:@"x-apple-ta-device"] ||
         [low isEqualToString:@"x-apple-ta-os-version"] ||
         [low hasPrefix:@"x-apple-ta-"] ||
         [low hasPrefix:@"x-apple-thinning"] ||
         [low hasPrefix:@"x-apple-asset-thinning"] ||
         [low isEqualToString:@"x-apple-asset-version"] ||
         [low isEqualToString:@"x-apple-hardware-model"];
}

static void dd_capture_purchase_bag(id bag);
static void dd_capture_request(id req);
static NSString* set_cookie_names_only(NSHTTPURLResponse* hr);
static NSData* fetch_mescal_signature(NSData* data);
static NSDictionary* fetch_store_amd_headers();
static NSDictionary* fetch_store_md_headers(uint64_t dsid);
static NSData* fetch_kbsync_with_hw(uint64_t dsid, NSString* hwHint, char* outHexGuid, size_t outCap);

static std::atomic<int> g_dd_last_purchase_free{-1};
static std::atomic<int64_t> g_dd_last_purchase_free_ms{0};

// The account of the purchase being sent. MZBuy (dt:1) does not know its name and asks to
// "Enter the password for [?].", so the prompt gets it from here. Never log the name.
static uint64_t account_extract_dsid(id account);
static pthread_mutex_t g_buy_account_mu = PTHREAD_MUTEX_INITIALIZER;
static NSString* g_buy_account_name = nil;
static uint64_t g_buy_account_dsid = 0ULL;

static void remember_buy_account(id account) {
  SEL nameSel = sel_registerName("username");
  if (![account respondsToSelector:nameSel]) return;
  id name = ((id (*)(id, SEL))objc_msgSend)(account, nameSel);
  uint64_t dsid = account_extract_dsid(account);
  if (![name isKindOfClass:[NSString class]] || [(NSString*)name length] == 0 || dsid == 0) return;
  pthread_mutex_lock(&g_buy_account_mu);
  g_buy_account_name = [(NSString*)name copy];
  g_buy_account_dsid = dsid;
  pthread_mutex_unlock(&g_buy_account_mu);
}

// Text for a log line, without the account name name_account_in_dialog may have put in it.
static NSString* without_buy_account_name(NSString* text) {
  pthread_mutex_lock(&g_buy_account_mu);
  NSString* name = g_buy_account_name;
  pthread_mutex_unlock(&g_buy_account_mu);
  if (!name || ![text isKindOfClass:[NSString class]]) return text;
  return [text stringByReplacingOccurrencesOfString:name withString:@"[account]"];
}

// A copy of a purchase response whose dialog names the account where Apple left "[?]".
// The placeholder is the same in every language.
static id name_account_in_dialog(id response, uint64_t dsid) {
  if (![response isKindOfClass:[NSDictionary class]]) return response;
  NSDictionary* dialog = ((NSDictionary*)response)[@"dialog"];
  if (![dialog isKindOfClass:[NSDictionary class]]) return response;
  pthread_mutex_lock(&g_buy_account_mu);
  NSString* name = (dsid != 0 && dsid == g_buy_account_dsid) ? g_buy_account_name : nil;
  pthread_mutex_unlock(&g_buy_account_mu);
  if (!name) return response;
  NSMutableDictionary* named = nil;
  for (NSString* key in @[@"message", @"explanation"]) {
    NSString* text = dialog[key];
    if (![text isKindOfClass:[NSString class]] || ![text containsString:@"[?]"]) continue;
    if (!named) named = [dialog mutableCopy];
    named[key] = [text stringByReplacingOccurrencesOfString:@"[?]" withString:name];
  }
  if (!named) return response;
  NSMutableDictionary* copy = [(NSDictionary*)response mutableCopy];
  copy[@"dialog"] = named;
  return copy;
}

static id (*orig_ams_encode_purchase)(id, SEL) = nullptr;
static id hook_ams_encode_purchase(id self, SEL _cmd) {
  int has_acct = 0;
  int is_free = -1;
  int has_bp = 0;
  int stripped_thin = 0;
  if (g_is_appstored && self && [self respondsToSelector:sel_registerName("bag")]) {
    id bag = ((id (*)(id, SEL))objc_msgSend)(self, sel_registerName("bag"));
    if (bag) dd_capture_purchase_bag(bag);
  }
  SEL infoSel = sel_registerName("purchaseInfo");
  id info = (self && [self respondsToSelector:infoSel])
      ? ((id (*)(id, SEL))objc_msgSend)(self, infoSel) : nil;
  if (info) {
    if ([info respondsToSelector:sel_registerName("account")]) {
      id account = ((id (*)(id, SEL))objc_msgSend)(info, sel_registerName("account"));
      has_acct = (account != nil) ? 1 : 0;
      if (g_is_appstored) remember_buy_account(account);
    }
    if ([info respondsToSelector:sel_registerName("isFree")]) {
      is_free = ((BOOL (*)(id, SEL))objc_msgSend)(info, sel_registerName("isFree")) ? 1 : 0;
    }
    if ([info respondsToSelector:sel_registerName("buyParams")]) {
      has_bp = (((id (*)(id, SEL))objc_msgSend)(info, sel_registerName("buyParams")) != nil) ? 1 : 0;
    }
    if (g_is_appstored &&
        [info respondsToSelector:sel_registerName("additionalHeaders")] &&
        [info respondsToSelector:sel_registerName("setAdditionalHeaders:")]) {
      id ahObj = ((id (*)(id, SEL))objc_msgSend)(info, sel_registerName("additionalHeaders"));
      if ([ahObj isKindOfClass:[NSDictionary class]] && [(NSDictionary*)ahObj count] > 0) {
        NSDictionary* ah = (NSDictionary*)ahObj;
        NSMutableDictionary* cleanAh = [NSMutableDictionary dictionaryWithCapacity:ah.count];
        NSMutableArray<NSString*>* strippedList = [NSMutableArray array];
        for (id k in ah) {
          if (is_thinning_header_name(k)) {
            stripped_thin++;
            if ([k isKindOfClass:[NSString class]]) [strippedList addObject:(NSString*)k];
            continue;
          }
          cleanAh[k] = ah[k];
        }
        if (stripped_thin > 0) {
          ((void (*)(id, SEL, id))objc_msgSend)(info, sel_registerName("setAdditionalHeaders:"), cleanAh);
          logf("AMSPurchaseRequestEncoder stripped thinning headers (%d: %s)",
               stripped_thin, [strippedList componentsJoinedByString:@","].UTF8String ?: "?");
        }
      }
    }
  }
  logf("AMSPurchaseRequestEncoder encodeRequest acct=%d free=%d bp=%d thin_strip=%d",
       has_acct, is_free, has_bp, stripped_thin);
  if (g_is_appstored && is_free >= 0) {
    g_dd_last_purchase_free.store(is_free, std::memory_order_release);
    g_dd_last_purchase_free_ms.store(monotonic_ms(), std::memory_order_release);
  }
  return orig_ams_encode_purchase ? orig_ams_encode_purchase(self, _cmd) : nil;
}

static void (*orig_asd_start_purchase)(id, SEL, id, id) = nullptr;
static void hook_asd_start_purchase(id self, SEL _cmd, id purchase, id handler) {
  long long item_id = 0;
  NSString* bidStr = nil;
  if (purchase) {
    if ([purchase respondsToSelector:sel_registerName("itemID")]) {
      id num = ((id (*)(id, SEL))objc_msgSend)(purchase, sel_registerName("itemID"));
      if ([num isKindOfClass:[NSNumber class]]) item_id = [(NSNumber*)num longLongValue];
    }
    if ([purchase respondsToSelector:sel_registerName("bundleID")]) {
      id bid = ((id (*)(id, SEL))objc_msgSend)(purchase, sel_registerName("bundleID"));
      if ([bid isKindOfClass:[NSString class]]) bidStr = (NSString*)bid;
    }
  }
  logf("ASDPurchaseManager startPurchase item=%lld bundle=%s has_handler=%d",
       item_id, bidStr.UTF8String ?: "nil", handler != nil ? 1 : 0);
  if (handler) {
    void (^origH)(id, NSError*) = [(void (^)(id, NSError*))handler copy];
    NSString* bidCopy = [bidStr copy];
    void (^wrapped)(id, NSError*) = ^(id resp, NSError* err) {
      logf("ASDPurchaseManager result item=%lld bundle=%s resp=%d err=%s:%ld(%s)",
           item_id, bidCopy.UTF8String ?: "nil", resp != nil ? 1 : 0,
           err ? (err.domain.UTF8String ?: "?") : "nil",
           err ? static_cast<long>(err.code) : 0L,
           err ? (err.localizedDescription.UTF8String ?: "nil") : "nil");
      origH(resp, err);
    };
    if (orig_asd_start_purchase) orig_asd_start_purchase(self, _cmd, purchase, wrapped);
    return;
  }
  if (orig_asd_start_purchase) orig_asd_start_purchase(self, _cmd, purchase, handler);
}

static bool host_wants_store_trace(NSString* host) {
  if (!host) return false;
  if (!g_is_accountsd && !g_is_appstored && !g_is_appstore && strcmp(g_proc, "amsaccountsd") != 0) {
    return false;
  }
  if ([host hasPrefix:@"sf-api-token-service."] ||
      [host hasPrefix:@"bag."] ||
      [host hasPrefix:@"init."] ||
      [host hasPrefix:@"metrics."]) {
    return false;
  }
  return [host isEqualToString:@"itunes.apple.com"] ||
         [host hasSuffix:@".itunes.apple.com"];
}

static id get_ivar_obj(id obj, const char* name) {
  if (!obj || !name) return nil;
  Class cls = object_getClass(obj);
  while (cls) {
    Ivar iv = class_getInstanceVariable(cls, name);
    if (iv) return object_getIvar(obj, iv);
    cls = class_getSuperclass(cls);
  }
  return nil;
}

static NSString* describe_dialog_request(id req) {
  if (!req) return @"nil";
  NSString* title = [req respondsToSelector:sel_registerName("title")]
      ? ((id (*)(id, SEL))objc_msgSend)(req, sel_registerName("title")) : nil;
  NSString* msg = [req respondsToSelector:sel_registerName("message")]
      ? ((id (*)(id, SEL))objc_msgSend)(req, sel_registerName("message")) : nil;
  NSArray* btns = [req respondsToSelector:sel_registerName("buttonActions")]
      ? ((id (*)(id, SEL))objc_msgSend)(req, sel_registerName("buttonActions")) : nil;
  NSMutableArray<NSString*>* bdesc = [NSMutableArray array];
  if ([btns isKindOfClass:[NSArray class]]) {
    for (id b in btns) {
      NSString* bt = [b respondsToSelector:sel_registerName("title")]
          ? ((id (*)(id, SEL))objc_msgSend)(b, sel_registerName("title")) : nil;
      NSString* bi = [b respondsToSelector:sel_registerName("identifier")]
          ? ((id (*)(id, SEL))objc_msgSend)(b, sel_registerName("identifier")) : nil;
      [bdesc addObject:[NSString stringWithFormat:@"%@(%@)", bt ?: @"?", bi ?: @"?"]];
    }
  }
  return [NSString stringWithFormat:@"title=\"%@\" msg=\"%@\" btns=[%@]",
          [title isKindOfClass:[NSString class]] ? without_buy_account_name(title) : @"none",
          [msg isKindOfClass:[NSString class]] ? without_buy_account_name(msg) : @"none",
          [bdesc componentsJoinedByString:@","]];
}

static NSString* describe_error_brief(id err) {
  if (![err isKindOfClass:[NSError class]]) return @"nil:0";
  NSError* e = (NSError*)err;
  NSDictionary* ui = e.userInfo;
  id sc = ui[@"AMSServerErrorCode"] ?: ui[@"AMSStatusCode"];
  id desc = ui[@"AMSDescription"] ?: ui[@"NSLocalizedFailureReason"] ?: e.localizedDescription;
  return [NSString stringWithFormat:@"%@:%ld(sub=%@,%@)",
          e.domain ?: @"?", static_cast<long>(e.code),
          sc ? [sc description] : @"0",
          [desc isKindOfClass:[NSString class]] ? (NSString*)desc : @"nil"];
}

static char kSynthBuyAssocKey;
static std::atomic<int64_t> g_last_cfg_boot_ms{0};

static bool dd_is_buy_path(NSString* path);
static void dd_cache_sinf(uint64_t itemId, NSString* bid, NSData* sinf);
static void dd_cache_sinfs(uint64_t itemId, NSString* bid, NSArray<NSData*>* sinfs);
static NSArray<NSData*>* dd_extract_sinfs_array(id sinfsObj);
static void dd_fairplay_prefetch(NSDictionary* buyReply);
static void dd_extract_buy_context_from_task(id task, uint64_t* itemIdOut, uint64_t* evidOut,
                                             uint64_t* dsidOut, NSString* __autoreleasing* hostOut,
                                             NSString* __autoreleasing* sfOut,
                                             NSString* __autoreleasing* xtokOut,
                                             NSString* __autoreleasing* cookieOut,
                                             bool* isFreeOrRedownloadOut);
static bool request_configurator_acquire(uint64_t itemId, uint64_t evid, uint64_t dsid,
                                         NSString* buyHost, NSString* sf, NSString* xtok,
                                         NSString* cookieRaw, bool autoPurchase,
                                         bool savedSessionOnly,
                                         NSData* __autoreleasing* outData,
                                         NSDictionary* __autoreleasing* outDict,
                                         NSArray<NSNumber*>* __autoreleasing* outBundleItems,
                                         NSString* __autoreleasing* outErr);
static bool acquire_bundle_items(NSArray<NSNumber*>* items, uint64_t dsid, NSString* buyHost,
                                 NSString* sf, NSString* xtok, NSString* cookieRaw,
                                 bool autoPurchase, bool savedSessionOnly,
                                 NSData* __autoreleasing* outData,
                                 NSDictionary* __autoreleasing* outDict,
                                 NSString* __autoreleasing* outErr);

static bool is_sign_in_required_buy_response(NSDictionary* pd) {
  if (![pd isKindOfClass:[NSDictionary class]]) return false;
  NSArray* list = [pd[@"songList"] isKindOfClass:[NSArray class]] ? pd[@"songList"]
                : ([pd[@"items"] isKindOfClass:[NSArray class]] ? pd[@"items"] : nil);
  if (list.count > 0) return false;
  id ft = pd[@"failureType"];
  // Apple sends either one with the same dialog. When it picks which is not known.
  const long type = [ft respondsToSelector:@selector(integerValue)] ? static_cast<long>([ft integerValue]) : 0;
  return type == 2071 || type == 2072;
}

static bool str_contains_any_ci(NSString* s, NSArray<NSString*>* needles) {
  if (![s isKindOfClass:[NSString class]] || s.length == 0) return false;
  for (NSString* n in needles) {
    if ([s rangeOfString:n options:NSCaseInsensitiveSearch].location != NSNotFound) return true;
  }
  return false;
}

static bool is_incompatible_buy_response(NSDictionary* pd) {
  if (![pd isKindOfClass:[NSDictionary class]]) return false;
  NSArray* list = [pd[@"songList"] isKindOfClass:[NSArray class]] ? pd[@"songList"]
                : ([pd[@"items"] isKindOfClass:[NSArray class]] ? pd[@"items"] : nil);
  if (list.count > 0 && [list[0] isKindOfClass:[NSDictionary class]]) {
    id u = ((NSDictionary*)list[0])[@"URL"] ?: ((NSDictionary*)list[0])[@"url"];
    if ([u isKindOfClass:[NSString class]] && [(NSString*)u length] > 0) return false;
  }

  long failType = 0;
  id ft = pd[@"failureType"];
  if ([ft respondsToSelector:@selector(integerValue)]) failType = [ft integerValue];
  // Never intercept auth/password/2FA/billing/license-exists responses
  if (failType == 2034 || failType == 2042 || failType == 1008 || failType == 5002 ||
      failType == 5300 || failType == 2059 || failType == 9610) {
    return false;
  }
  if (failType == 3050 || failType == 3076 || failType == 3077 || failType == 3103) {
    return true;
  }

  static NSArray<NSString*>* kNeedles = nil;
  static dispatch_once_t once;
  dispatch_once(&once, ^{
    kNeedles = @[
      @"not compatible", @"incompatible", @"not available for mac",
      @"requires ios", @"requires iphone", @"not supported on this",
      @"不兼容", @"不相容", @"不支持此设备", @"不支持此装置", @"不支援此裝置",
      @"互換性がありません", @"互換性がない",
      @"mzbuy.incompatible", @"incompatibledevice", @"devicenotsupported",
      @"notsupportedondevice", @"app not compatible",
      // The app needs a newer macOS than kMacStoreBuyUA names; its iPhone build does not.
      @"requires macos", @"requires os x", @"需要 macos", @"需要macos",
    ];
  });

  if (str_contains_any_ci(pd[@"customerMessage"], kNeedles)) return true;
  if (str_contains_any_ci(pd[@"errorMessageKey"], kNeedles)) return true;
  if ([pd[@"dialog"] isKindOfClass:[NSDictionary class]]) {
    NSDictionary* dd = (NSDictionary*)pd[@"dialog"];
    if (str_contains_any_ci(dd[@"message"], kNeedles) ||
        str_contains_any_ci(dd[@"explanation"], kNeedles) ||
        str_contains_any_ci(dd[@"title"], kNeedles)) {
      return true;
    }
  }
  return false;
}

static void apply_synth_buy_to_result(id result, NSDictionary* synth) {
  if (!result || ![synth isKindOfClass:[NSDictionary class]]) return;
  objc_setAssociatedObject(result, &kSynthBuyAssocKey, synth, OBJC_ASSOCIATION_RETAIN);
  NSData* data = [synth[@"data"] isKindOfClass:[NSData class]] ? synth[@"data"] : nil;
  NSDictionary* obj = [synth[@"obj"] isKindOfClass:[NSDictionary class]] ? synth[@"obj"] : nil;
  if (data) {
    SEL setDataSel = sel_registerName("setData:");
    if ([result respondsToSelector:setDataSel]) {
      ((void (*)(id, SEL, id))objc_msgSend)(result, setDataSel, data);
    } else {
      Ivar iv = class_getInstanceVariable(object_getClass(result), "_data");
      if (iv) object_setIvar(result, iv, data);
    }
  }
  if (obj) {
    SEL setObjSel = sel_registerName("setObject:");
    if ([result respondsToSelector:setObjSel]) {
      ((void (*)(id, SEL, id))objc_msgSend)(result, setObjSel, obj);
    } else {
      Ivar iv = class_getInstanceVariable(object_getClass(result), "_object");
      if (iv) object_setIvar(result, iv, obj);
    }
  }
}

// Extract {email, password} JSON in memory from POST /auth/v1/native (never logged).
static NSData* extract_configurator_auth_payload(id req) {
  if (!g_is_store_proc || ![req isKindOfClass:[NSURLRequest class]]) return nil;
  NSURLRequest* ur = (NSURLRequest*)req;
  NSURL* u = ur.URL;
  if (!u || ![ur.HTTPMethod isEqualToString:@"POST"]) return nil;
  if ([u.host caseInsensitiveCompare:@"auth.itunes.apple.com"] != NSOrderedSame) return nil;
  if (![u.path isEqualToString:@"/auth/v1/native"] &&
      ![u.path isEqualToString:@"/auth/v1/native/fast"]) {
    return nil;
  }
  NSData* bd = ur.HTTPBody;
  if (bd.length == 0 || bd.length > 65536) return nil;
  id parsed = [NSPropertyListSerialization propertyListWithData:bd options:0 format:NULL error:nil];
  if (![parsed isKindOfClass:[NSDictionary class]]) {
    parsed = [NSJSONSerialization JSONObjectWithData:bd options:0 error:nil];
  }
  if (![parsed isKindOfClass:[NSDictionary class]]) return nil;
  NSDictionary* pd = (NSDictionary*)parsed;
  NSString* email = [pd[@"appleId"] isKindOfClass:[NSString class]] ? pd[@"appleId"]
                  : ([pd[@"accountName"] isKindOfClass:[NSString class]] ? pd[@"accountName"] : nil);
  NSString* password = [pd[@"password"] isKindOfClass:[NSString class]] ? pd[@"password"] : nil;
  if (email.length == 0 || password.length == 0) return nil;
  if ([password hasPrefix:@"PET:"]) return nil;
  id credSrc = pd[@"credentialSource"];
  if ([credSrc respondsToSelector:@selector(integerValue)] && [credSrc integerValue] == 5) return nil;
  return [NSJSONSerialization dataWithJSONObject:@{@"email": email, @"password": password}
                                         options:0 error:nil];
}

// When the App Store's password sheet for a purchase was last answered.
static std::atomic<int64_t> g_last_auth_done_ms{0};

static bool store_password_just_entered() {
  const int64_t at = g_last_auth_done_ms.load(std::memory_order_acquire);
  return at > 0 && monotonic_ms() - at < 60000LL;
}

// How long accountsd waits after the App Store's password check before it signs in as Configurator.
constexpr int64_t kConfiguratorBootstrapDelayMs = 3000;

// Apple stops accepting purchases from a Configurator session some time after its sign-in. In the logs it
// took them for up to 10 minutes and refused them after 23, so an older one is renewed when it can be.
constexpr long long kConfiguratorSessionFreshSec = 600;

// GET /v1/configurator/status, true only when the daemon answers that there is no session.
static bool configurator_signed_out() {
  int st = 0;
  std::vector<uint8_t> resp;
  if (!local_http("GET", "/v1/configurator/status", nullptr, nullptr, 0, &st, resp) || st != 200 || resp.empty()) {
    return false;
  }
  id status = [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:resp.data() length:resp.size()]
                                              options:0 error:nil];
  return [status isKindOfClass:[NSDictionary class]] && status[@"authenticated"] && ![status[@"authenticated"] boolValue];
}

// The App Store just checked the password. If Apple accepted it, or only turned the check away, accountsd
// is starting a Configurator session with it (schedule_configurator_bootstrap); wait for that. False if
// none is on its way, as after a cancelled or wrong password.
static bool wait_for_configurator_session() {
  const int64_t start = monotonic_ms();
  bool begun = false;
  for (;;) {
    int st = 0;
    std::vector<uint8_t> resp;
    if (!local_http("GET", "/v1/configurator/status", nullptr, nullptr, 0, &st, resp) || st != 200 || resp.empty()) {
      return false;
    }
    id status = [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:resp.data() length:resp.size()]
                                                options:0 error:nil];
    if (![status isKindOfClass:[NSDictionary class]]) return false;
    if ([status[@"authenticated"] boolValue]) return true;
    const bool running = [status[@"authenticating"] boolValue];
    if (begun && !running) return false;  // refused, or it needs a two-factor code
    begun = begun || running;
    const int64_t waited = monotonic_ms() - start;
    if (waited > (begun ? 40000LL : kConfiguratorBootstrapDelayMs + 1500LL)) return false;
    usleep(250000);
  }
}

// The purchase went through, but for the Mac build of an app that also has an iPhone one. The reply's
// version, metadata and asset all describe that build, and installd refuses the iPhone app under them.
static bool is_mac_build_buy_response(NSDictionary* pd) {
  if (![pd isKindOfClass:[NSDictionary class]]) return false;
  NSArray* list = [pd[@"songList"] isKindOfClass:[NSArray class]] ? pd[@"songList"]
                : ([pd[@"items"] isKindOfClass:[NSArray class]] ? pd[@"items"] : nil);
  if (list.count != 1 || ![list[0] isKindOfClass:[NSDictionary class]]) return false;
  NSDictionary* item = (NSDictionary*)list[0];
  id url = item[@"URL"] ?: item[@"url"];
  if (![url isKindOfClass:[NSString class]]) return false;
  NSString* host = [NSURL URLWithString:(NSString*)url].host.lowercaseString;
  return [host isEqualToString:@"osxapps.itunes.apple.com"];
}

// The purchase went through but brings nothing to download. MZBuy answers a free app bundle like this
// when it sells it to a Mac: the account owns the apps, and appstored has nothing to install.
static bool is_empty_buy_response(NSDictionary* pd) {
  if (![pd isKindOfClass:[NSDictionary class]]) return false;
  if (!pd[@"jingleDocType"] || pd[@"failureType"] || pd[@"dialog"]) return false;
  id status = pd[@"status"];
  if (![status respondsToSelector:@selector(integerValue)] || [status integerValue] != 0) return false;
  for (NSString* key in @[@"songList", @"items"]) {
    if ([pd[key] isKindOfClass:[NSArray class]] && [(NSArray*)pd[key] count] > 0) return false;
  }
  return true;
}

// An in-app purchase or a subscription has nothing to download either, and rightly so.
static bool is_in_app_buy_request(id task) {
  if (![task isKindOfClass:[NSURLSessionTask class]]) return false;
  NSURLSessionTask* t = (NSURLSessionTask*)task;
  NSData* body = t.currentRequest.HTTPBody ?: t.originalRequest.HTTPBody;
  if (body.length == 0) return false;
  id fields = [NSPropertyListSerialization propertyListWithData:body options:0 format:NULL error:nil];
  return [fields isKindOfClass:[NSDictionary class]] && [fields[@"productType"] isEqual:@"A"];
}

// "App Not Compatible" is a dead end when all that is missing is the Configurator session. Say so, and
// where to start one: Apple wants a two-factor code for it, which only the iAuth app can ask for.
// The iAuth app's own translation of `english`, so the dialog names its section the way the app
// does. nil if the file can't be read from here or has no such text.
static NSString* iauth_app_text(NSString* english) {
  static const char* const appPath = idroid_jbpath("/Applications/AppleAuthImporter.app");
  NSBundle* app = [NSBundle bundleWithPath:@(appPath)];
  NSString* lang = [NSBundle preferredLocalizationsFromArray:app.localizations ?: @[]
                                              forPreferences:NSLocale.preferredLanguages].firstObject;
  NSString* path = lang ? [app pathForResource:@"Localizable" ofType:@"strings"
                                   inDirectory:nil forLocalization:lang] : nil;
  NSString* text = path ? [NSDictionary dictionaryWithContentsOfFile:path][english] : nil;
  return [text isKindOfClass:[NSString class]] ? text : nil;
}

static id ask_for_configurator_sign_in(id response) {
  if (![response isKindOfClass:[NSDictionary class]]) return response;
  NSDictionary* dialog = ((NSDictionary*)response)[@"dialog"];
  if (![dialog isKindOfClass:[NSDictionary class]]) return response;
  bool chinese = [NSLocale.preferredLanguages.firstObject hasPrefix:@"zh"];
  NSMutableDictionary* pointer = [dialog mutableCopy];
  NSString* title = @"Sign In with iAuth";
  NSString* body = @"Open the iAuth app, sign in under “iPhone-only apps”, then download this app again.";
  pointer[@"message"] = iauth_app_text(title) ?: (chinese ? @"需要在 iAuth 中登录" : title);
  pointer[@"explanation"] = iauth_app_text(body)
      ?: (chinese ? @"请打开 iAuth App，在“仅限 iPhone 的 App”下登录，然后重新下载此 App。" : body);
  NSMutableDictionary* copy = [(NSDictionary*)response mutableCopy];
  copy[@"dialog"] = pointer;
  return copy;
}

// iCloud's refusal reaches the user as an alert that says only "ICLOUD_UNSUPPORTED_DEVICE". Say what
// usually helps instead, and link to the guide. The code stays in the text, for searches and reports.
static void explain_unsupported_device(UIAlertController* alert) {
  NSString* const code = @"ICLOUD_UNSUPPORTED_DEVICE";
  if (![alert.title containsString:code] && ![alert.message containsString:code]) return;
  bool chinese = [NSLocale.preferredLanguages.firstObject hasPrefix:@"zh"];
  NSString* title = @"iCloud Refused This Device";
  NSString* body = @"This often happens when an Apple Account has never used iCloud. In a browser, sign in at icloud.com (icloud.com.cn for accounts from mainland China) and accept the iCloud terms, then sign in here again.";
  alert.title = iauth_app_text(title) ?: (chinese ? @"iCloud 拒绝了此设备" : title);
  alert.message = [NSString stringWithFormat:@"%@\n\n%@", iauth_app_text(body)
      ?: (chinese ? @"这通常是因为该 Apple 账户从未使用过 iCloud。请先在浏览器中登录 icloud.com（中国大陆账户请使用 icloud.com.cn）并同意 iCloud 条款，然后回到这里重新登录。" : body), code];

  // The sign-in waits for the alert's own button, so the added one has to do that button's work too.
  UIAlertAction* dismiss = alert.actions.count == 1 ? alert.actions.firstObject : nil;
  SEL handlerSel = sel_registerName("handler");
  bool linked = [dismiss respondsToSelector:handlerSel];
  if (linked) {
    NSString* guide = @"View Instructions";
    NSURL* url = [NSURL URLWithString:chinese ? @"https://iauth.cc/zh/troubleshooting/#unsupported-device"
                                              : @"https://iauth.cc/troubleshooting/#unsupported-device"];
    [alert addAction:[objc_getClass("UIAlertAction")
        actionWithTitle:iauth_app_text(guide) ?: (chinese ? @"查看使用说明" : guide)
                  style:UIAlertActionStyleDefault
                handler:^(UIAlertAction*) {
      void (^original)(UIAlertAction*) = ((id (*)(id, SEL))objc_msgSend)(dismiss, handlerSel);
      if (original) original(dismiss);
      [[objc_getClass("UIApplication") sharedApplication] openURL:url options:@{} completionHandler:nil];
    }]];
  }
  logf("explained ICLOUD_UNSUPPORTED_DEVICE alert (guide button=%d)", linked ? 1 : 0);
}

static void (*orig_present_vc)(id, SEL, id, BOOL, id) = nullptr;
static void hook_present_vc(id self, SEL _cmd, id presented, BOOL animated, id completion) {
  if ([presented isKindOfClass:objc_getClass("UIAlertController")]) explain_unsupported_device(presented);
  orig_present_vc(self, _cmd, presented, animated, completion);
}

// True when Apple turned the password check away without judging the password: rate limit or outage.
static bool store_auth_was_throttled(id error) {
  if (![error isKindOfClass:[NSError class]]) return false;
  id status = ((NSError*)error).userInfo[@"AMSStatusCode"];
  if (![status respondsToSelector:@selector(integerValue)]) return false;
  long http = static_cast<long>([status integerValue]);
  return http == 429 || http == 503;
}

// Schedule Configurator session bootstrap AFTER /auth/v1/native/fast has answered (avoids HTTP 429 race).
static void schedule_configurator_bootstrap(NSData* jbody, NSString* dsidStr) {
  if (!jbody.length) return;
  int64_t now = monotonic_ms();
  int64_t prev = g_last_cfg_boot_ms.load(std::memory_order_acquire);
  if (prev > 0 && (now - prev) < 30000LL) return;
  if (!g_last_cfg_boot_ms.compare_exchange_strong(prev, now, std::memory_order_acq_rel)) return;

  NSData* bodyCopy = [jbody copy];
  NSString* dsidCopy = [dsidStr copy];
  dispatch_after(dispatch_time(DISPATCH_TIME_NOW, kConfiguratorBootstrapDelayMs * NSEC_PER_MSEC),
                 dispatch_get_global_queue(QOS_CLASS_UTILITY, 0), ^{
    @autoreleasepool {
      int sst = 0;
      std::vector<uint8_t> sresp;
      if (local_http("GET", "/v1/configurator/status", nullptr, nullptr, 0, &sst, sresp) &&
          sst == 200 && !sresp.empty()) {
        id sj = [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:sresp.data() length:sresp.size()]
                                                options:0 error:nil];
        if ([sj isKindOfClass:[NSDictionary class]] && [sj[@"authenticated"] boolValue]) {
          NSString* curDsid = [sj[@"dsid"] isKindOfClass:[NSString class]] ? sj[@"dsid"] : @"";
          id ageObj = sj[@"age"];
          const long long age = [ageObj isKindOfClass:[NSNumber class]] ? [ageObj longLongValue] : -1;
          if ((dsidCopy.length == 0 || [curDsid isEqualToString:dsidCopy]) &&
              age >= 0 && age < kConfiguratorSessionFreshSec) {
            logf("Configurator bootstrap skipped (signed in %llds ago)", age);
            return;
          }
        }
      }
      int st = 0;
      std::vector<uint8_t> resp;
      bool ok = local_http("POST", "/v1/configurator/auth", "application/json",
                           bodyCopy.bytes, bodyCopy.length, &st, resp);
      logf("Configurator bootstrap auth ok=%d http=%d", ok ? 1 : 0, st);
    }
  });
}

// Make the Configurator's reply the one appstored reads for this purchase, and keep its keys.
static void adopt_configurator_reply(id task, NSData* data, NSDictionary* reply, uint64_t itemId, bool isBundle) {
  if (task) {
    objc_setAssociatedObject(task, &kSynthBuyAssocKey, @{@"data": data, @"obj": reply}, OBJC_ASSOCIATION_RETAIN);
  }
  NSArray* songs = [reply[@"songList"] isKindOfClass:[NSArray class]] ? (NSArray*)reply[@"songList"] : nil;
  for (id song in songs) {
    if (![song isKindOfClass:[NSDictionary class]]) continue;
    NSDictionary* it0 = (NSDictionary*)song;
    NSDictionary* md = [it0[@"metadata"] isKindOfClass:[NSDictionary class]] ? it0[@"metadata"] : nil;
    NSString* bid = [md[@"softwareVersionBundleId"] isKindOfClass:[NSString class]]
        ? md[@"softwareVersionBundleId"] : nil;
    // A bundle's apps each have their own key; a single app is the one asked for.
    uint64_t songItem = isBundle ? parse_u64_obj(it0[@"songId"] ?: md[@"itemId"] ?: md[@"item-id"]) : itemId;
    NSArray<NSData*>* sinfBlobs = dd_extract_sinfs_array(it0[@"sinfs"]);
    if (sinfBlobs.count > 0) {
      dd_cache_sinf(songItem, bid, sinfBlobs[0]);
      dd_cache_sinfs(songItem, bid, sinfBlobs);
    }
  }
}

// What to answer once the purchase that ended in a server error is repeated: the app, or, when only
// the Configurator session is missing, the pointer to the iAuth app. nil if there is neither.
static NSDictionary* answer_for_redownload(uint64_t itemId, uint64_t dsid, NSString* host, NSString* sf,
                                           NSString* xtok, NSString* cookieRaw) {
  for (int attempt = 0; attempt < 2; ++attempt) {
    NSData* data = nil;
    NSDictionary* reply = nil;
    NSString* err = nil;
    if (request_configurator_acquire(itemId, 0, dsid, host, sf, xtok, cookieRaw, true, false,
                                     &data, &reply, nullptr, &err)) {
      return @{@"data": data, @"obj": reply};
    }
    logf("Configurator miss after a server error item=%llu err=%s",
         static_cast<unsigned long long>(itemId), err.UTF8String ?: "unknown");
    if (![err hasPrefix:@"HTTP 401"]) return nil;
    if (attempt > 0 || !store_password_just_entered() || !wait_for_configurator_session()) break;
  }
  if (!configurator_signed_out()) return nil;
  NSDictionary* dialog = @{@"message": @"", @"explanation": @"", @"defaultButton": @"ok", @"okButtonString": @"OK"};
  id reply = ask_for_configurator_sign_in(@{
    @"failureType": @"", @"customerMessage": @"", @"cancel-purchase-batch": @YES, @"dialog": dialog,
  });
  return @{@"obj": reply};
}

// Observe EVERY buyProduct / purchase protocol response (including intermediate retries/dialogs)
static void (*orig_purchase_proto_handle)(id, SEL, id, id, id, id) = nullptr;
static void hook_purchase_proto_handle(id self, SEL _cmd, id task, id metrics, id decodedObj, id completion) {
  NSString* host = @"?";
  NSString* path = @"/";
  long httpSt = 0;
  NSString* actHdr = nil;
  unsigned long actDataLen = 0;
  NSString* setCk = @"none";
  if ([task isKindOfClass:[NSURLSessionTask class]]) {
    NSURLSessionTask* t = (NSURLSessionTask*)task;
    NSURL* u = t.currentRequest.URL ?: t.originalRequest.URL;
    if (u.host) host = u.host;
    if (u.path) path = u.path;
    if ([t.response isKindOfClass:[NSHTTPURLResponse class]]) {
      NSHTTPURLResponse* hr = (NSHTTPURLResponse*)t.response;
      httpSt = static_cast<long>(hr.statusCode);
      actHdr = [hr valueForHTTPHeaderField:@"X-Apple-Action"];
      NSString* ad = [hr valueForHTTPHeaderField:@"X-Apple-Action-Data"];
      if ([ad isKindOfClass:[NSString class]]) actDataLen = static_cast<unsigned long>(ad.length);
      setCk = set_cookie_names_only(hr);
    }
  }
  NSString* keys = @"none";
  long failType = 0;
  long statusNum = -9999;
  long errNum = 0;
  NSString* errKey = nil;
  NSString* custMsg = nil;
  NSString* dlgSummary = @"none";
  NSString* actSummary = @"none";
  int itemCnt = 0;
  unsigned long dpLen = 0;
  int sinfCnt = 0;
  NSString* assetHost = @"none";
  if ([decodedObj isKindOfClass:[NSDictionary class]]) {
    NSDictionary* pd = (NSDictionary*)decodedObj;
    keys = join_key_names(pd);
    id ft = pd[@"failureType"];
    if ([ft respondsToSelector:@selector(integerValue)]) failType = [ft integerValue];
    id st = pd[@"status"];
    if ([st respondsToSelector:@selector(integerValue)]) statusNum = [st integerValue];
    id en = pd[@"errorNumber"];
    if ([en respondsToSelector:@selector(integerValue)]) errNum = [en integerValue];
    if ([pd[@"errorMessageKey"] isKindOfClass:[NSString class]]) errKey = pd[@"errorMessageKey"];
    if ([pd[@"customerMessage"] isKindOfClass:[NSString class]]) custMsg = pd[@"customerMessage"];
    if ([pd[@"dialog"] isKindOfClass:[NSDictionary class]]) {
      NSDictionary* dd = (NSDictionary*)pd[@"dialog"];
      id m = dd[@"message"];
      id ex = dd[@"explanation"];
      id okb = dd[@"okButtonString"];
      id cnb = dd[@"cancelButtonString"];
      id kind = dd[@"kind"];
      dlgSummary = [NSString stringWithFormat:@"kind=%@ msg=\"%@\" expl=\"%@\" ok=\"%@\" cancel=\"%@\"",
                    kind ? [kind description] : @"none",
                    [m isKindOfClass:[NSString class]] ? m : @"none",
                    [ex isKindOfClass:[NSString class]] ? ex : @"none",
                    [okb isKindOfClass:[NSString class]] ? okb : @"none",
                    [cnb isKindOfClass:[NSString class]] ? cnb : @"none"];
    }
    if ([pd[@"action"] isKindOfClass:[NSDictionary class]]) {
      NSDictionary* ad = (NSDictionary*)pd[@"action"];
      id ak = ad[@"kind"];
      id au = ad[@"url"];
      NSString* auHost = @"none";
      if ([au isKindOfClass:[NSString class]]) {
        NSURL* parsed = [NSURL URLWithString:(NSString*)au];
        auHost = parsed.host ? [NSString stringWithFormat:@"%@%@", parsed.host, parsed.path ?: @""] : @"raw";
      }
      actSummary = [NSString stringWithFormat:@"kind=%@ url=%@", ak ? [ak description] : @"none", auHost];
    }
    NSArray* list = [pd[@"songList"] isKindOfClass:[NSArray class]] ? pd[@"songList"]
                  : ([pd[@"items"] isKindOfClass:[NSArray class]] ? pd[@"items"] : nil);
    if (list) {
      itemCnt = static_cast<int>(list.count);
      if (list.count > 0 && [list[0] isKindOfClass:[NSDictionary class]]) {
        NSDictionary* it0 = (NSDictionary*)list[0];
        id dp = it0[@"dpInfo"] ?: it0[@"dp-info"];
        if ([dp isKindOfClass:[NSData class]]) dpLen = [(NSData*)dp length];
        else if ([dp isKindOfClass:[NSString class]]) dpLen = [(NSString*)dp length];
        id sinfs = it0[@"sinfs"];
        if ([sinfs isKindOfClass:[NSArray class]]) sinfCnt = static_cast<int>([(NSArray*)sinfs count]);
        NSArray<NSData*>* sinfBlobs = dd_extract_sinfs_array(sinfs);
        if (sinfBlobs.count > 0) {
          NSDictionary* md = [it0[@"metadata"] isKindOfClass:[NSDictionary class]] ? it0[@"metadata"] : nil;
          uint64_t respItemId = parse_u64_obj(it0[@"songId"] ?: md[@"itemId"] ?: md[@"item-id"]);
          NSString* respBid = [md[@"softwareVersionBundleId"] isKindOfClass:[NSString class]]
              ? md[@"softwareVersionBundleId"] : nil;
          if (respItemId > 0 || respBid.length > 0) dd_cache_sinfs(respItemId, respBid, sinfBlobs);
        }
        id au = it0[@"URL"] ?: it0[@"url"];
        if ([au isKindOfClass:[NSString class]]) {
          NSURL* parsed = [NSURL URLWithString:(NSString*)au];
          if (parsed.host) assetHost = parsed.host;
        }
      }
    }
  }
  logf("PurchaseProtoResp host=%s path=%s http=%ld act=%s(len=%lu) setck=[%s] keys=[%s] fail=%ld st=%ld errNo=%ld errKey=%s items=%d dp=%lu sinfs=%d asset=%s action=[%s] msg=\"%s\" dlg=[%s]",
       host.UTF8String ?: "?", path.UTF8String ?: "/", httpSt,
       actHdr ? actHdr.UTF8String : "none", actDataLen,
       setCk.UTF8String ?: "none", keys.UTF8String ?: "none",
       failType, statusNum, errNum, errKey ? errKey.UTF8String : "none",
       itemCnt, dpLen, sinfCnt, assetHost.UTF8String ?: "none",
       actSummary.UTF8String ?: "none",
       custMsg ? custMsg.UTF8String : "none",
       dlgSummary.UTF8String ?: "none");

  if (g_is_appstored && dd_is_buy_path(path)) {
    uint64_t dsid = 0;
    dd_extract_buy_context_from_task(task, nullptr, nullptr, &dsid, nullptr, nullptr, nullptr, nullptr, nullptr);
    decodedObj = name_account_in_dialog(decodedObj, dsid);
  }

  if (completion) {
    void (^origComp)(id) = [(void (^)(id))completion copy];
    NSString* pathCopy = [path copy];
    void (^wrapped)(id) = ^(id urlAction) {
      long atype = -1;
      NSString* rsn = nil;
      NSString* rid = nil;
      unsigned long ubpLen = 0;
      NSString* dlgSel = nil;
      id aerr = nil;
      if (urlAction) {
        if ([urlAction respondsToSelector:sel_registerName("actionType")]) {
          atype = ((long (*)(id, SEL))objc_msgSend)(urlAction, sel_registerName("actionType"));
        }
        if ([urlAction respondsToSelector:sel_registerName("reason")]) {
          rsn = ((id (*)(id, SEL))objc_msgSend)(urlAction, sel_registerName("reason"));
        }
        if ([urlAction respondsToSelector:sel_registerName("retryIdentifier")]) {
          rid = ((id (*)(id, SEL))objc_msgSend)(urlAction, sel_registerName("retryIdentifier"));
        }
        if ([urlAction respondsToSelector:sel_registerName("updatedBuyParams")]) {
          id ubp = ((id (*)(id, SEL))objc_msgSend)(urlAction, sel_registerName("updatedBuyParams"));
          if ([ubp isKindOfClass:[NSString class]]) ubpLen = [(NSString*)ubp length];
        }
        if ([urlAction respondsToSelector:sel_registerName("dialogResult")]) {
          id dr = ((id (*)(id, SEL))objc_msgSend)(urlAction, sel_registerName("dialogResult"));
          if (dr && [dr respondsToSelector:sel_registerName("selectedActionIdentifier")]) {
            dlgSel = ((id (*)(id, SEL))objc_msgSend)(dr, sel_registerName("selectedActionIdentifier"));
          }
        }
        if ([urlAction respondsToSelector:sel_registerName("error")]) {
          aerr = ((id (*)(id, SEL))objc_msgSend)(urlAction, sel_registerName("error"));
        }
      }
      logf("PurchaseProtoAction path=%s actionType=%ld reason=%s retryId=%s ubpLen=%lu dlgSel=%s err=%s",
           pathCopy.UTF8String ?: "/", atype,
           [rsn isKindOfClass:[NSString class]] ? rsn.UTF8String : "none",
           [rid isKindOfClass:[NSString class]] ? rid.UTF8String : "none",
           ubpLen,
           [dlgSel isKindOfClass:[NSString class]] ? dlgSel.UTF8String : "none",
           describe_error_brief(aerr).UTF8String ?: "nil:0");
      origComp(urlAction);
    };

    if (g_is_appstored && dd_is_buy_path(path) && httpSt == 500 &&
        ![decodedObj isKindOfClass:[NSDictionary class]]) {
      uint64_t itemId = 0;
      uint64_t evid = 0;
      uint64_t dsid = 0;
      NSString* buyHost = nil;
      NSString* sf = nil;
      NSString* xtok = nil;
      NSString* cookieRaw = nil;
      bool isFreeOrRdl = false;
      dd_extract_buy_context_from_task(task, &itemId, &evid, &dsid, &buyHost, &sf, &xtok,
                                       &cookieRaw, &isFreeOrRdl);
      Class actionClass = objc_getClass("AMSURLAction");
      SEL retrySel = sel_registerName("retryAction");
      if (itemId > 0 && isFreeOrRdl && [(id)actionClass respondsToSelector:retrySel] &&
          begin_redownload(itemId)) {
        logf("PurchaseProtoResp server error on a free purchase item=%llu -> Configurator",
             static_cast<unsigned long long>(itemId));
        id selfStrong = self;
        dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
          @autoreleasepool {
            NSDictionary* answer = answer_for_redownload(itemId, dsid, buyHost, sf, xtok, cookieRaw);
            if (answer) {
              set_redownload_answer(itemId, answer);
              wrapped(((id (*)(id, SEL))objc_msgSend)((id)actionClass, retrySel));
            } else if (orig_purchase_proto_handle) {
              orig_purchase_proto_handle(selfStrong, _cmd, task, metrics, decodedObj, wrapped);
            }
          }
        });
        return;
      }
    }

    if (g_is_appstored && dd_is_buy_path(path) && [decodedObj isKindOfClass:[NSDictionary class]]) {
      uint64_t itemId = 0;
      dd_extract_buy_context_from_task(task, &itemId, nullptr, nullptr, nullptr, nullptr, nullptr,
                                       nullptr, nullptr);
      NSDictionary* answer = itemId > 0 ? take_redownload_answer(itemId) : nil;
      if (answer) {
        NSDictionary* reply = answer[@"obj"];
        NSData* data = answer[@"data"];
        logf("PurchaseProtoResp repeated purchase item=%llu: answering with %s",
             static_cast<unsigned long long>(itemId), data ? "the Configurator's reply" : "the way to sign in");
        if (data) {
          adopt_configurator_reply(task, data, reply, itemId, false);
          dd_fairplay_prefetch(reply);
        }
        if (orig_purchase_proto_handle) {
          orig_purchase_proto_handle(self, _cmd, task, metrics, reply, wrapped);
        }
        return;
      }
    }

    // Route buyProduct through idroid-anisetted's Apple Configurator channel when:
    //   (a) MZBuy under MacAppStore (dt:1) rejects an iOS-only app as "App Not Compatible", OR
    //   (b) MZBuy returns fail=2072 ("Sign-In Required") on a free/redownload purchase AND a
    //       Configurator session is already authenticated (avoids Apple's HTTP 429 on rapid
    //       /auth/v1/native/fast re-auth and directly acquires iOS-only apps in one shot), OR
    //   (c) MZBuy sells the Mac build of an app: the Configurator reply describes the iPhone build, OR
    //   (d) MZBuy sells an app bundle but lists none of its apps: get them one by one.
    if (g_is_appstored && dd_is_buy_path(path) &&
        [decodedObj isKindOfClass:[NSDictionary class]]) {
      NSDictionary* decDict = (NSDictionary*)decodedObj;
      bool isIncompat = is_incompatible_buy_response(decDict);
      bool isSignInReq = !isIncompat && is_sign_in_required_buy_response(decDict);
      bool isMacBuild = !isIncompat && !isSignInReq && is_mac_build_buy_response(decDict);
      bool isEmpty = !isIncompat && !isSignInReq && is_empty_buy_response(decDict) &&
                     !is_in_app_buy_request(task);
      if (isIncompat || isSignInReq || isMacBuild || isEmpty) {
        uint64_t itemId = 0;
        uint64_t evid = 0;
        uint64_t dsid = 0;
        NSString* buyHost = nil;
        NSString* sf = nil;
        NSString* xtok = nil;
        NSString* cookieRaw = nil;
        bool isFreeOrRdl = false;
        dd_extract_buy_context_from_task(task, &itemId, &evid, &dsid, &buyHost, &sf, &xtok,
                                         &cookieRaw, &isFreeOrRdl);
        // names the Mac build; the daemon looks up the iPhone one, or a bundle's apps
        if (isMacBuild || isEmpty) evid = 0;
        if (itemId > 0 && (isIncompat || isMacBuild || isFreeOrRdl)) {
          const char* reasonTag = isIncompat ? "incompatible" : isMacBuild ? "mac-build"
                                : isEmpty ? "empty" : "signin-2072-free";
          bool savedOnly = isSignInReq;
          bool autoPurch = isFreeOrRdl;
          logf("PurchaseProtoResp %s item=%llu evid=%llu dsid=%llu free=%d host=%s -> Configurator fallback",
               reasonTag, static_cast<unsigned long long>(itemId),
               static_cast<unsigned long long>(evid), static_cast<unsigned long long>(dsid),
               isFreeOrRdl ? 1 : 0, buyHost.UTF8String ?: "none");
          id selfStrong = self;
          id taskStrong = task;
          id metricsStrong = metrics;
          id origDecoded = decodedObj;
          NSString* hostStrong = [buyHost copy];
          NSString* sfStrong = [sf copy];
          NSString* xtokStrong = [xtok copy];
          NSString* ckStrong = [cookieRaw copy];
          // Acquires the app and answers the purchase with it; false, unanswered, if it can't be had.
          __block bool sessionMissing = false;
          bool (^acquire)() = ^bool() {
            @autoreleasepool {
              NSData* synthData = nil;
              NSDictionary* synthDict = nil;
              NSString* cfgErr = nil;
              NSArray<NSNumber*>* bundleItems = nil;
              bool acquired = request_configurator_acquire(
                  itemId, evid, dsid, hostStrong, sfStrong, xtokStrong, ckStrong,
                  autoPurch && !isEmpty,  // this one was just bought; it may be a pre-order
                  savedOnly, &synthData, &synthDict, &bundleItems, &cfgErr);
              if (!acquired && bundleItems.count > 0) {
                acquired = acquire_bundle_items(bundleItems, dsid, hostStrong, sfStrong, xtokStrong,
                                                ckStrong, autoPurch, savedOnly,
                                                &synthData, &synthDict, &cfgErr);
              }
              if (acquired && synthData.length > 0 && synthDict.count > 0) {
                adopt_configurator_reply(taskStrong, synthData, synthDict, itemId, bundleItems.count > 0);
                NSArray* songs = [synthDict[@"songList"] isKindOfClass:[NSArray class]]
                    ? (NSArray*)synthDict[@"songList"] : nil;
                logf("Configurator buyProduct fallback OK (%s) item=%llu songs=%lu bytes=%lu",
                     reasonTag, static_cast<unsigned long long>(itemId),
                     static_cast<unsigned long>(songs.count),
                     static_cast<unsigned long>(synthData.length));
                dd_fairplay_prefetch(synthDict);
                if (orig_purchase_proto_handle) {
                  orig_purchase_proto_handle(selfStrong, _cmd, taskStrong, metricsStrong, synthDict, wrapped);
                }
                return true;
              }
              logf("Configurator buyProduct fallback miss (%s) item=%llu err=%s",
                   reasonTag, static_cast<unsigned long long>(itemId), cfgErr.UTF8String ?: "unknown");
              sessionMissing = [cfgErr hasPrefix:@"HTTP 401"];
              return false;
            }
          };
          // With the original answer the App Store asks for the password. If Apple turns that away
          // but a Configurator session comes out of it, finish the purchase here, not on a second tap.
          void (^afterSignIn)(id) = ^(id urlAction) {
            id failure = [urlAction respondsToSelector:sel_registerName("error")]
                ? ((id (*)(id, SEL))objc_msgSend)(urlAction, sel_registerName("error")) : nil;
            if (!failure || !sessionMissing) {
              wrapped(urlAction);
              return;
            }
            dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
              @autoreleasepool {
                if (wait_for_configurator_session()) {
                  logf("Configurator session ready after the failed sign-in: finishing the purchase");
                  if (acquire()) return;
                }
                wrapped(urlAction);
              }
            });
          };
          dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
            @autoreleasepool {
              if (acquire()) return;
              // Right after an accepted password the App Store repeats the purchase before the
              // Configurator session is there. The first try went without it; try again with it.
              if (!isSignInReq && sessionMissing && store_password_just_entered() &&
                  wait_for_configurator_session()) {
                logf("Configurator session ready after the sign-in: finishing the purchase");
                if (acquire()) return;
              }
              id answer = origDecoded;
              if (isIncompat && configurator_signed_out()) {
                logf("Configurator session missing: pointing the dialog to the iAuth app");
                answer = ask_for_configurator_sign_in(origDecoded);
              }
              if (orig_purchase_proto_handle) {
                orig_purchase_proto_handle(selfStrong, _cmd, taskStrong, metricsStrong, answer,
                                           isSignInReq ? afterSignIn : wrapped);
              }
            }
          });
          return;
        }
      }
    }

    if (g_is_appstored && dd_is_buy_path(path)) dd_fairplay_prefetch(decodedObj);
    if (orig_purchase_proto_handle) orig_purchase_proto_handle(self, _cmd, task, metrics, decodedObj, wrapped);
    return;
  }
  if (orig_purchase_proto_handle) orig_purchase_proto_handle(self, _cmd, task, metrics, decodedObj, completion);
}

// appstored PerformPurchaseTask / FailPurchaseTask / PurchaseImportTask / AppInstallDownloadTask
static NSString* pick_password_policy_action_id(id req, NSString* __autoreleasing* outTitle, bool* outHasAsn) {
  if (outTitle) *outTitle = nil;
  if (outHasAsn) *outHasAsn = false;
  if (!req) return nil;
  NSString* reqTitle = [req respondsToSelector:sel_registerName("title")]
      ? ((id (*)(id, SEL))objc_msgSend)(req, sel_registerName("title")) : nil;
  NSArray* btns = [req respondsToSelector:sel_registerName("buttonActions")]
      ? ((id (*)(id, SEL))objc_msgSend)(req, sel_registerName("buttonActions")) : nil;
  id defAct = [req respondsToSelector:sel_registerName("defaultAction")]
      ? ((id (*)(id, SEL))objc_msgSend)(req, sel_registerName("defaultAction")) : nil;

  bool isPolicy = false;
  bool anyAsn = false;
  id preferBtn = nil;
  id firstNonCancel = nil;

  if ([reqTitle isKindOfClass:[NSString class]]) {
    NSString* low = reqTitle.lowercaseString;
    if ([low containsString:@"require password for additional purchases"] ||
        [low containsString:@"save password"] ||
        [reqTitle containsString:@"额外购买"] ||
        [reqTitle containsString:@"需要密码"] ||
        [reqTitle containsString:@"存储密码"]) {
      isPolicy = true;
    }
  }

  if ([btns isKindOfClass:[NSArray class]]) {
    for (id b in btns) {
      NSString* bt = [b respondsToSelector:sel_registerName("title")]
          ? ((id (*)(id, SEL))objc_msgSend)(b, sel_registerName("title")) : nil;
      NSString* bp = [b respondsToSelector:sel_registerName("ams_buyParams")]
          ? ((id (*)(id, SEL))objc_msgSend)(b, sel_registerName("ams_buyParams")) : nil;
      NSInteger style = [b respondsToSelector:sel_registerName("style")]
          ? ((NSInteger (*)(id, SEL))objc_msgSend)(b, sel_registerName("style")) : 0;
      if ([bp isKindOfClass:[NSString class]] &&
          [bp.lowercaseString containsString:@"asn="]) {
        anyAsn = true;
        isPolicy = true;
      }
      if ([bt isKindOfClass:[NSString class]]) {
        NSString* low = bt.lowercaseString;
        if ([low containsString:@"15 minutes"] || [bt containsString:@"15 分钟"] ||
            [bt containsString:@"15分钟"]) {
          isPolicy = true;
          preferBtn = b;
        } else if (!preferBtn && isPolicy &&
                   ([low isEqualToString:@"yes"] || [low containsString:@"save"] ||
                    [bt isEqualToString:@"是"] || [bt containsString:@"存储"])) {
          preferBtn = b;
        }
      }
      if (!firstNonCancel && style != 2) firstNonCancel = b;
    }
  }
  if (outHasAsn) *outHasAsn = anyAsn;
  if (!isPolicy) return nil;

  id chosen = preferBtn ?: (defAct ?: firstNonCancel);
  if (!chosen && [btns isKindOfClass:[NSArray class]] && btns.count > 0) chosen = btns[0];
  if (!chosen) return nil;
  NSString* cid = [chosen respondsToSelector:sel_registerName("identifier")]
      ? ((id (*)(id, SEL))objc_msgSend)(chosen, sel_registerName("identifier")) : nil;
  NSString* ctitle = [chosen respondsToSelector:sel_registerName("title")]
      ? ((id (*)(id, SEL))objc_msgSend)(chosen, sel_registerName("title")) : nil;
  if (outTitle && [ctitle isKindOfClass:[NSString class]]) *outTitle = ctitle;
  return ([cid isKindOfClass:[NSString class]] && cid.length > 0) ? cid : nil;
}

static void (*orig_ppt_dialog)(id, SEL, id, id, id, id) = nullptr;
static void hook_ppt_dialog(id self, SEL _cmd, id req, id purchase, id queue, id completion) {
  NSString* desc = describe_dialog_request(req);
  NSString* chosenTitle = nil;
  bool hasAsn = false;
  NSString* policyActionId = pick_password_policy_action_id(req, &chosenTitle, &hasAsn);
  logf("PerformPurchaseTask handleDialog START hasAsn=%d policyMatch=%d %s",
       hasAsn ? 1 : 0, policyActionId != nil ? 1 : 0, desc.UTF8String ?: "nil");

  if (policyActionId.length > 0 && completion != nil) {
    Class resCls = objc_getClass("AMSDialogResult");
    SEL initSel = sel_registerName("initWithOriginalRequest:selectedActionIdentifier:");
    if (resCls && [resCls instancesRespondToSelector:initSel]) {
      typedef id (*objc_init2_fn_t)(__attribute__((ns_consumed)) id, SEL, id, id) __attribute__((ns_returns_retained));
      id allocObj = ((objc_alloc_fn_t)objc_msgSend)((id)resCls, sel_registerName("alloc"));
      id dlgRes = allocObj ? ((objc_init2_fn_t)objc_msgSend)(allocObj, initSel, req, policyActionId) : nil;
      if (dlgRes) {
        void (^origC)(id, id) = [(void (^)(id, id))completion copy];
        NSString* cidCopy = [policyActionId copy];
        NSString* ctitleCopy = [chosenTitle copy];
        dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 100LL * NSEC_PER_MSEC),
                       dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
          logf("PerformPurchaseTask handleDialog AUTO-RESOLVED policy -> \"%s\"(%s)",
               ctitleCopy.UTF8String ?: "?", cidCopy.UTF8String ?: "?");
          origC(dlgRes, nil);
        });
        return;
      }
    }
  }

  id wrappedComp = completion;
  if (completion) {
    void (^origC)(id, id) = [(void (^)(id, id))completion copy];
    void (^wrapped)(id, id) = ^(id res, id err) {
      NSString* selId = (res && [res respondsToSelector:sel_registerName("selectedActionIdentifier")])
          ? ((id (*)(id, SEL))objc_msgSend)(res, sel_registerName("selectedActionIdentifier")) : nil;
      logf("PerformPurchaseTask handleDialog DONE sel=%s err=%s",
           [selId isKindOfClass:[NSString class]] ? selId.UTF8String : "none",
           describe_error_brief(err).UTF8String ?: "nil:0");
      origC(res, err);
    };
    wrappedComp = [wrapped copy];
  }

  int64_t sinceAuth = monotonic_ms() - g_last_auth_done_ms.load(std::memory_order_acquire);
  if (sinceAuth >= 0 && sinceAuth < 1800LL && orig_ppt_dialog) {
    logf("PerformPurchaseTask handleDialog delaying 1200ms after auth sheet dismissal");
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 1200LL * NSEC_PER_MSEC),
                   dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
      orig_ppt_dialog(self, _cmd, req, purchase, queue, wrappedComp);
    });
    return;
  }
  if (orig_ppt_dialog) orig_ppt_dialog(self, _cmd, req, purchase, queue, wrappedComp);
}

static void (*orig_ppt_auth)(id, SEL, id, id, id, id) = nullptr;
static void hook_ppt_auth(id self, SEL _cmd, id req, id purchase, id queue, id completion) {
  logf("PerformPurchaseTask handleAuth START req=%d", req != nil ? 1 : 0);
  if (completion) {
    void (^origC)(id, id) = [(void (^)(id, id))completion copy];
    void (^wrapped)(id, id) = ^(id res, id err) {
      g_last_auth_done_ms.store(monotonic_ms(), std::memory_order_release);
      logf("PerformPurchaseTask handleAuth DONE res=%d err=%s",
           res != nil ? 1 : 0, describe_error_brief(err).UTF8String ?: "nil:0");
      origC(res, err);
    };
    if (orig_ppt_auth) orig_ppt_auth(self, _cmd, req, purchase, queue, wrapped);
    return;
  }
  if (orig_ppt_auth) orig_ppt_auth(self, _cmd, req, purchase, queue, completion);
}

static void (*orig_ppt_eng)(id, SEL, id, id, id, id) = nullptr;
static void hook_ppt_eng(id self, SEL _cmd, id req, id purchase, id queue, id completion) {
  NSURL* u = (req && [req respondsToSelector:sel_registerName("URL")])
      ? ((NSURL* (*)(id, SEL))objc_msgSend)(req, sel_registerName("URL")) : nil;
  logf("PerformPurchaseTask handleEngagement START host=%s path=%s",
       u.host.UTF8String ?: "none", u.path.UTF8String ?: "none");
  if (completion) {
    void (^origC)(id, id) = [(void (^)(id, id))completion copy];
    void (^wrapped)(id, id) = ^(id res, id err) {
      logf("PerformPurchaseTask handleEngagement DONE res=%d err=%s",
           res != nil ? 1 : 0, describe_error_brief(err).UTF8String ?: "nil:0");
      origC(res, err);
    };
    if (orig_ppt_eng) orig_ppt_eng(self, _cmd, req, purchase, queue, wrapped);
    return;
  }
  if (orig_ppt_eng) orig_ppt_eng(self, _cmd, req, purchase, queue, completion);
}

static void (*orig_ppt_auth_dialog)(id, SEL, id, id, id) = nullptr;
static void hook_ppt_auth_dialog(id self, SEL _cmd, id task, id req, id completion) {
  NSString* desc = describe_dialog_request(req);
  logf("PerformPurchaseTask authDialog START %s", desc.UTF8String ?: "nil");
  if (completion) {
    void (^origC)(id, id) = [(void (^)(id, id))completion copy];
    void (^wrapped)(id, id) = ^(id res, id err) {
      NSString* selId = (res && [res respondsToSelector:sel_registerName("selectedActionIdentifier")])
          ? ((id (*)(id, SEL))objc_msgSend)(res, sel_registerName("selectedActionIdentifier")) : nil;
      logf("PerformPurchaseTask authDialog DONE sel=%s err=%s",
           [selId isKindOfClass:[NSString class]] ? selId.UTF8String : "none",
           describe_error_brief(err).UTF8String ?: "nil:0");
      origC(res, err);
    };
    if (orig_ppt_auth_dialog) orig_ppt_auth_dialog(self, _cmd, task, req, wrapped);
    return;
  }
  if (orig_ppt_auth_dialog) orig_ppt_auth_dialog(self, _cmd, task, req, completion);
}

static void (*orig_fail_purchase_main)(id, SEL) = nullptr;
static void hook_fail_purchase_main(id self, SEL _cmd) {
  id err = get_ivar_obj(self, "_purchaseError");
  logf("FailPurchaseTask main err=%s", describe_error_brief(err).UTF8String ?: "nil:0");
  if (orig_fail_purchase_main) orig_fail_purchase_main(self, _cmd);
}

static void (*orig_import_purchase_main)(id, SEL) = nullptr;
static void hook_import_purchase_main(id self, SEL _cmd) {
  id items = get_ivar_obj(self, "_storeItems");
  unsigned long cnt = [items isKindOfClass:[NSArray class]] ? static_cast<unsigned long>([(NSArray*)items count]) : 0UL;
  logf("PurchaseImportTask main items=%lu", cnt);
  if (orig_import_purchase_main) orig_import_purchase_main(self, _cmd);
}

// ============================================================================
// Plaintext Universal .ipa Download Compat (appstored only)
// When buyProduct returns FairPlay dp_info ("hi32"), fetch a non-dpInfo
// universal .ipa via ClonedBuy / FinanceBuy / volumeStoreDownloadProduct /
// DownloadDispatch and rewrite AppPackage._propertyValues so appstored skips
// DecryptDataConsumer (fairplayd.H2 is unavailable without SEP).
// ============================================================================

static pthread_mutex_t g_dd_mu = PTHREAD_MUTEX_INITIALIZER;
static id g_dd_bag = nil;
static NSString* g_dd_buy_url = nil;
static NSString* g_dd_buy_host = nil;
static NSString* g_dd_buy_ua = nil;
static NSString* g_dd_buy_cookie_raw = nil;
static NSString* g_dd_buy_xtoken = nil;
static NSString* g_dd_any_xtoken = nil;
static NSString* g_dd_adsid = nil;
static NSString* g_dd_storefront = nil;
static uint64_t g_dd_dsid = 0ULL;
static NSString* g_dd_buy_guid = nil;
static NSMutableDictionary<NSString*, NSString*>* g_dd_buy_hdrs = nil;
static NSDictionary* g_dd_buy_body = nil;
static NSMutableDictionary<NSNumber*, NSData*>* g_dd_sinf_by_item = nil;
static NSMutableDictionary<NSString*, NSData*>* g_dd_sinf_by_bundle = nil;
static NSMutableDictionary<NSNumber*, NSArray<NSData*>*>* g_dd_sinfs_by_item = nil;
static NSMutableDictionary<NSString*, NSArray<NSData*>*>* g_dd_sinfs_by_bundle = nil;
static NSMutableDictionary<NSNumber*, NSString*>* g_dd_fp_asset_by_item = nil;
static NSMutableDictionary<NSString*, NSString*>* g_dd_fp_asset_by_bundle = nil;
static __thread int t_in_dd_fetch = 0;

static void dd_set_hdr_ci(NSMutableDictionary<NSString*, NSString*>* d, NSString* key, NSString* val) {
  if (!d || !key) return;
  NSMutableArray<NSString*>* rm = nil;
  for (NSString* ek in d) {
    if ([ek caseInsensitiveCompare:key] == NSOrderedSame && ![ek isEqualToString:key]) {
      if (!rm) rm = [NSMutableArray arrayWithCapacity:2];
      [rm addObject:ek];
    }
  }
  for (NSString* k in rm) [d removeObjectForKey:k];
  if (val.length > 0) d[key] = val;
  else [d removeObjectForKey:key];
}

static void dd_set_hdr_ci_if_missing(NSMutableDictionary<NSString*, NSString*>* d, NSString* key, NSString* val) {
  if (!d || !key || val.length == 0) return;
  for (NSString* ek in d) {
    if ([ek caseInsensitiveCompare:key] == NSOrderedSame && d[ek].length > 0) return;
  }
  d[key] = val;
}

static bool dd_is_buy_path(NSString* path) {
  return [path isEqualToString:@"/WebObjects/MZBuy.woa/wa/buyProduct"] ||
         [path isEqualToString:@"/WebObjects/MZFinance.woa/wa/buyProduct"] ||
         [path isEqualToString:@"/buy/v1/confirmBuy"];
}

static bool dd_is_buy_host(NSString* host) {
  if (!host.length) return false;
  NSString* low = host.lowercaseString;
  return [low isEqualToString:@"buy.itunes.apple.com"] ||
         ([low hasSuffix:@"-buy.itunes.apple.com"] && [low hasPrefix:@"p"]);
}

static bool dd_is_buylite_host(NSString* host) {
  if (!host.length) return false;
  NSString* low = host.lowercaseString;
  return [low isEqualToString:@"buylite.itunes.apple.com"] ||
         ([low hasSuffix:@"-buylite.itunes.apple.com"] && [low hasPrefix:@"p"]);
}

static bool dd_is_store_buy_host(NSString* host) {
  return dd_is_buy_host(host) || dd_is_buylite_host(host);
}

static bool dd_is_cloneable_buy_header(NSString* key) {
  if (![key isKindOfClass:[NSString class]] || key.length == 0) return false;
  if (is_thinning_header_name(key)) return false;
  static NSSet<NSString*>* skip = nil;
  static dispatch_once_t once;
  dispatch_once(&once, ^{
    skip = [NSSet setWithArray:@[
      @"host", @"content-length", @"connection", @"proxy-connection", @"keep-alive",
      @"transfer-encoding", @"te", @"trailer", @"upgrade", @"accept-encoding",
      @"x-apple-actionsignature",
      @"x-apple-amd", @"x-apple-amd-m", @"x-apple-amd-rinfo",
      @"x-apple-md", @"x-apple-md-m",
      @"x-apple-i-md", @"x-apple-i-md-m", @"x-apple-i-md-rinfo", @"x-apple-i-md-lu",
    ]];
  });
  return ![skip containsObject:key.lowercaseString];
}

static void dd_capture_purchase_bag(id bag) {
  if (!g_is_appstored || !bag) return;
  pthread_mutex_lock(&g_dd_mu);
  g_dd_bag = bag;
  pthread_mutex_unlock(&g_dd_mu);
}

static void dd_capture_request(id req) {
  if (!g_is_appstored || t_in_dd_fetch > 0 || ![req isKindOfClass:[NSURLRequest class]]) return;
  NSURLRequest* ur = (NSURLRequest*)req;
  NSURL* u = ur.URL;
  NSString* host = u.host.lowercaseString;
  NSString* path = u.path ?: @"";
  if (!host || !([host isEqualToString:@"itunes.apple.com"] || [host hasSuffix:@".itunes.apple.com"])) return;

  NSDictionary<NSString*, NSString*>* hdrs = ur.allHTTPHeaderFields;
  NSString* xtok = [ur valueForHTTPHeaderField:@"X-Token"];
  NSString* adsid = [ur valueForHTTPHeaderField:@"X-Apple-ADSID"];
  NSString* sf = [ur valueForHTTPHeaderField:@"X-Apple-Store-Front"];
  NSString* dsidStr = [ur valueForHTTPHeaderField:@"X-DSID"] ?: [ur valueForHTTPHeaderField:@"X-Dsid"];
  uint64_t dsid = dsidStr.length ? strtoull(dsidStr.UTF8String, nullptr, 10) : 0ULL;
  bool isBuy = dd_is_buy_path(path);

  NSDictionary* parsedBody = nil;
  NSString* bodyGuid = nil;
  if (isBuy && ur.HTTPBody.length > 0 && ur.HTTPBody.length < 262144) {
    id pl = [NSPropertyListSerialization propertyListWithData:ur.HTTPBody options:0 format:NULL error:nil];
    if ([pl isKindOfClass:[NSDictionary class]]) {
      parsedBody = (NSDictionary*)pl;
      if ([parsedBody[@"guid"] isKindOfClass:[NSString class]]) bodyGuid = parsedBody[@"guid"];
    }
  }

  pthread_mutex_lock(&g_dd_mu);
  if (xtok.length > 0) g_dd_any_xtoken = [xtok copy];
  if (adsid.length > 0) g_dd_adsid = [adsid copy];
  if (sf.length > 0) g_dd_storefront = [sf copy];
  if (dsid > 0ULL) g_dd_dsid = dsid;
  if (dd_is_buy_host(host)) g_dd_buy_host = [host copy];
  if (isBuy) {
    if (u.absoluteString.length > 0 && dd_is_buy_host(host)) g_dd_buy_url = [u.absoluteString copy];
    NSString* ua = [ur valueForHTTPHeaderField:@"User-Agent"];
    if (ua.length > 0) g_dd_buy_ua = [ua copy];
    NSString* ck = [ur valueForHTTPHeaderField:@"Cookie"];
    if (ck.length > 0) g_dd_buy_cookie_raw = [ck copy];
    if (xtok.length > 0) g_dd_buy_xtoken = [xtok copy];
    if (bodyGuid.length > 0) g_dd_buy_guid = [bodyGuid copy];
    if (parsedBody.count > 0) g_dd_buy_body = [parsedBody copy];
    if (hdrs.count > 0) {
      NSMutableDictionary<NSString*, NSString*>* kept = [NSMutableDictionary dictionaryWithCapacity:hdrs.count];
      for (NSString* k in hdrs) {
        if (dd_is_cloneable_buy_header(k) && hdrs[k].length > 0) kept[k] = hdrs[k];
      }
      g_dd_buy_hdrs = kept;
    }
  }
  pthread_mutex_unlock(&g_dd_mu);
}

static NSURLSession* dd_http_session() {
  static NSURLSession* sess = nil;
  static IDroidNoRedirectDelegate* del = nil;
  static dispatch_once_t once;
  dispatch_once(&once, ^{
    NSURLSessionConfiguration* cfg = [NSURLSessionConfiguration ephemeralSessionConfiguration];
    cfg.HTTPShouldSetCookies = NO;
    cfg.HTTPCookieAcceptPolicy = NSHTTPCookieAcceptPolicyNever;
    cfg.URLCache = nil;
    cfg.timeoutIntervalForRequest = 12.0;
    cfg.timeoutIntervalForResource = 15.0;
    del = [[IDroidNoRedirectDelegate alloc] init];
    sess = [NSURLSession sessionWithConfiguration:cfg delegate:del delegateQueue:nil];
  });
  return sess;
}

static NSData* dd_sync_http(NSURLRequest* req, long* outStatus, NSString* __autoreleasing* outLoc) {
  if (outStatus) *outStatus = 0;
  if (outLoc) *outLoc = nil;
  if (!req) return nil;
  __block NSData* respData = nil;
  __block long status = 0;
  __block NSString* loc = nil;
  dispatch_semaphore_t sem = dispatch_semaphore_create(0);
  NSURLSessionDataTask* task = [dd_http_session() dataTaskWithRequest:req
      completionHandler:^(NSData* data, NSURLResponse* response, NSError* error) {
        (void)error;
        if ([response isKindOfClass:[NSHTTPURLResponse class]]) {
          NSHTTPURLResponse* hr = (NSHTTPURLResponse*)response;
          status = static_cast<long>(hr.statusCode);
          NSString* l = [hr valueForHTTPHeaderField:@"Location"];
          if (l.length > 0) loc = [l copy];
        }
        if (data.length > 0 && data.length <= 2u * 1024u * 1024u) respData = [data copy];
        dispatch_semaphore_signal(sem);
      }];
  [task resume];
  if (dispatch_semaphore_wait(sem, dispatch_time(DISPATCH_TIME_NOW, 12LL * NSEC_PER_SEC)) != 0) {
    [task cancel];
    return nil;
  }
  if (outStatus) *outStatus = status;
  if (outLoc) *outLoc = loc;
  return respData;
}

static bool dd_apple_cdn_url_ok(NSString* urlStr) {
  if (![urlStr isKindOfClass:[NSString class]] || urlStr.length < 16 || urlStr.length > 16384) return false;
  NSURL* u = [NSURL URLWithString:urlStr];
  if (!u || ![u.scheme.lowercaseString isEqualToString:@"https"]) return false;
  NSString* host = u.host.lowercaseString;
  if (!host.length) return false;
  return [host hasSuffix:@".apple.com"] || [host hasSuffix:@".mzstatic.com"] ||
         [host hasSuffix:@".cdn-apple.com"];
}

static NSString* dd_sign_mescal(NSMutableURLRequest* req, NSData* xmlBody, id bag, bool tryBag, const char** outMode) {
  if (outMode) *outMode = "none";
  if (!xmlBody.length) return nil;
  if (tryBag && bag && req) {
    Class mescalCls = objc_getClass("AMSMescal");
    SEL sigSel = sel_registerName("signaturePromiseFromRequest:type:bag:");
    if (mescalCls && [(id)mescalCls respondsToSelector:sigSel]) {
      id prom = ((id (*)(id, SEL, id, NSInteger, id))objc_msgSend)((id)mescalCls, sigSel, req, (NSInteger)1, bag);
      if (prom && [prom respondsToSelector:sel_registerName("addFinishBlock:")]) {
        __block NSString* sig = nil;
        dispatch_semaphore_t sem = dispatch_semaphore_create(0);
        void (^fin)(id, id) = ^(id res, id err) {
          (void)err;
          if ([res isKindOfClass:[NSString class]] && [(NSString*)res length] > 0) sig = [(NSString*)res copy];
          else if ([res isKindOfClass:[NSData class]] && [(NSData*)res length] > 0) sig = [(NSData*)res base64EncodedStringWithOptions:0];
          dispatch_semaphore_signal(sem);
        };
        ((void (*)(id, SEL, id))objc_msgSend)(prom, sel_registerName("addFinishBlock:"), fin);
        if (dispatch_semaphore_wait(sem, dispatch_time(DISPATCH_TIME_NOW, 4LL * NSEC_PER_SEC)) == 0 && sig.length > 0) {
          if (outMode) *outMode = "ams_bag";
          return sig;
        }
      }
    }
  }
  uint8_t sha20[CC_SHA1_DIGEST_LENGTH];
  CC_SHA1(xmlBody.bytes, static_cast<CC_LONG>(xmlBody.length), sha20);
  NSData* sigData = fetch_mescal_signature([NSData dataWithBytes:sha20 length:sizeof(sha20)]);
  if (sigData.length > 0) {
    if (outMode) *outMode = "sha1_20";
    return [sigData base64EncodedStringWithOptions:0];
  }
  return nil;
}

static NSData* dd_post_plist(NSString* urlStr, NSDictionary<NSString*, NSString*>* hdrs, NSDictionary* bodyDict,
                             bool allowRedirects, int signMode, id bag, const char** outSigMode, long* outStatus) {
  if (outStatus) *outStatus = 0;
  if (outSigMode) *outSigMode = "none";
  if (!urlStr.length || !bodyDict.count) return nil;
  NSData* xmlBody = [NSPropertyListSerialization dataWithPropertyList:bodyDict
                                                               format:NSPropertyListXMLFormat_v1_0
                                                              options:0 error:nil];
  if (!xmlBody.length) return nil;
  NSURL* curURL = [NSURL URLWithString:urlStr];
  if (!curURL) return nil;
  NSMutableDictionary<NSString*, NSString*>* eff = hdrs ? [hdrs mutableCopy] : [NSMutableDictionary dictionary];
  if (signMode > 0) {
    NSMutableURLRequest* sreq = [NSMutableURLRequest requestWithURL:curURL];
    sreq.HTTPMethod = @"POST";
    sreq.HTTPBody = xmlBody;
    for (NSString* k in eff) [sreq setValue:eff[k] forHTTPHeaderField:k];
    NSString* sig = dd_sign_mescal(sreq, xmlBody, bag, signMode == 2, outSigMode);
    if (sig.length > 0) dd_set_hdr_ci(eff, @"X-Apple-ActionSignature", sig);
  }
  NSString* origHost = curURL.host.lowercaseString;
  NSData* finalData = nil;
  long finalStatus = 0;
  int hops = allowRedirects ? 4 : 1;
  for (int h = 0; h < hops; ++h) {
    NSMutableURLRequest* req = [NSMutableURLRequest requestWithURL:curURL];
    req.HTTPMethod = @"POST";
    req.HTTPBody = xmlBody;
    for (NSString* k in eff) [req setValue:eff[k] forHTTPHeaderField:k];
    t_in_dd_fetch++;
    long st = 0;
    NSString* loc = nil;
    NSData* resp = dd_sync_http(req, &st, &loc);
    t_in_dd_fetch--;
    finalStatus = st;
    finalData = resp;
    if (!allowRedirects || !loc.length || h + 1 >= hops) break;
    NSURL* next = [NSURL URLWithString:loc relativeToURL:curURL].absoluteURL;
    if (!next || !dd_apple_cdn_url_ok(next.absoluteString)) break;
    if (origHost && ![origHost isEqualToString:next.host.lowercaseString]) {
      dd_set_hdr_ci(eff, @"X-Token", nil);
      dd_set_hdr_ci(eff, @"X-Apple-GS-Token", nil);
      dd_set_hdr_ci(eff, @"X-Apple-GS-Token-Identifier", nil);
    }
    curURL = next;
  }
  if (outStatus) *outStatus = finalStatus;
  return finalData;
}

struct PlaintextAsset {
  NSString* url = nil;
  uint64_t fileSize = 0;
  uint64_t uncompressedSize = 0;
  NSArray<NSString*>* chunkHashes = nil;
  uint32_t chunkSize = 0;
  NSData* sinf = nil;
  NSArray<NSData*>* sinfs = nil;
  const char* src = "none";
  long failCode = 0;
  int songs = 0;
  unsigned long dpLen = 0;
  NSString* keys = @"none";
  NSString* msg = @"none";
};

static bool dd_parse_plaintext_plist(NSData* data, const char* srcTag, PlaintextAsset& out) {
  out.src = srcTag;
  if (!data.length) { out.msg = @"empty"; return false; }
  id pl = [NSPropertyListSerialization propertyListWithData:data options:0 format:NULL error:nil];
  if (![pl isKindOfClass:[NSDictionary class]]) { out.msg = @"not_plist"; return false; }
  NSDictionary* root = (NSDictionary*)pl;
  out.keys = join_key_names(root);
  if ([root[@"customerMessage"] isKindOfClass:[NSString class]]) out.msg = root[@"customerMessage"];
  id ft = root[@"failureType"];
  if ([ft respondsToSelector:@selector(integerValue)] && [ft integerValue] != 0) {
    out.failCode = [ft integerValue];
    return false;
  }
  if ([ft isKindOfClass:[NSString class]] && [(NSString*)ft length] > 0) {
    out.failCode = strtol([(NSString*)ft UTF8String], nullptr, 10) ?: -1;
    return false;
  }
  id st = root[@"status"];
  if ([st isKindOfClass:[NSNumber class]] && [(NSNumber*)st integerValue] != 0) {
    out.failCode = [(NSNumber*)st integerValue];
    return false;
  }
  NSArray* songs = [root[@"songList"] isKindOfClass:[NSArray class]] ? (NSArray*)root[@"songList"] : nil;
  out.songs = static_cast<int>(songs.count);
  if (songs.count == 0 || ![songs[0] isKindOfClass:[NSDictionary class]]) return false;
  NSDictionary* item = (NSDictionary*)songs[0];
  id dp = item[@"dpInfo"] ?: item[@"dp-info"];
  if ([dp isKindOfClass:[NSData class]]) out.dpLen = [(NSData*)dp length];
  else if ([dp isKindOfClass:[NSString class]]) out.dpLen = [(NSString*)dp length];
  NSString* urlStr = [item[@"URL"] isKindOfClass:[NSString class]] ? item[@"URL"] : nil;
  if (out.dpLen > 0 || !dd_apple_cdn_url_ok(urlStr)) return false;

  out.url = urlStr;
  NSDictionary* ai = [item[@"asset-info"] isKindOfClass:[NSDictionary class]] ? item[@"asset-info"] : nil;
  if (ai) {
    out.fileSize = parse_u64_obj(ai[@"file-size"]);
    out.uncompressedSize = parse_u64_obj(ai[@"uncompressedSize"] ?: ai[@"uncompressed-size"]);
  }
  if (out.uncompressedSize == 0) {
    out.uncompressedSize = parse_u64_obj(item[@"uncompressedSize"] ?: item[@"uncompressed-size"]);
  }
  NSDictionary* md = [item[@"metadata"] isKindOfClass:[NSDictionary class]] ? item[@"metadata"] : nil;
  if (out.uncompressedSize == 0 && md) {
    out.uncompressedSize = parse_u64_obj(md[@"uncompressedSize"] ?: md[@"uncompressed-size"]);
  }
  NSDictionary* chunks = [item[@"chunks"] isKindOfClass:[NSDictionary class]] ? item[@"chunks"] : nil;
  if (chunks) {
    uint64_t csz = parse_u64_obj(chunks[@"chunkSize"]);
    NSArray* hashes = [chunks[@"hashes"] isKindOfClass:[NSArray class]] ? chunks[@"hashes"] : nil;
    if (csz > 0 && csz <= UINT32_MAX && hashes.count > 0) {
      out.chunkSize = static_cast<uint32_t>(csz);
      out.chunkHashes = hashes;
    }
  }
  out.sinfs = dd_extract_sinfs_array(item[@"sinfs"]);
  if (out.sinfs.count > 0) out.sinf = out.sinfs[0];
  return true;
}

static bool dd_parse_hex_tail4(const char* hex, uint8_t tail4[4]) {
  size_t len = hex ? strlen(hex) : 0;
  if (len < 8) return false;
  const char* p = hex + (len - 8);
  for (int i = 0; i < 4; ++i) {
    char b[3] = {p[i * 2], p[i * 2 + 1], '\0'};
    char* end = nullptr;
    unsigned long v = strtoul(b, &end, 16);
    if (!end || *end != '\0') return false;
    tail4[i] = static_cast<uint8_t>(v & 0xffu);
  }
  return true;
}

static void dd_extract_buy_context_from_task(id task, uint64_t* itemIdOut, uint64_t* evidOut,
                                             uint64_t* dsidOut, NSString* __autoreleasing* hostOut,
                                             NSString* __autoreleasing* sfOut,
                                             NSString* __autoreleasing* xtokOut,
                                             NSString* __autoreleasing* cookieOut,
                                             bool* isFreeOrRedownloadOut) {
  uint64_t itemId = 0;
  uint64_t evid = 0;
  uint64_t dsid = 0;
  NSString* host = nil;
  NSString* sf = nil;
  NSString* xtok = nil;
  NSString* cookie = nil;
  bool isFreeOrRdl = false;

  auto check_body_free = [&](NSDictionary* pd) {
    if (![pd isKindOfClass:[NSDictionary class]]) return;
    id pp = pd[@"pricingParameters"];
    if ([pp isKindOfClass:[NSString class]] && [(NSString*)pp isEqualToString:@"STDRDL"]) {
      isFreeOrRdl = true;
    }
    id pr = pd[@"price"];
    if ([pr isKindOfClass:[NSString class]] && [(NSString*)pr isEqualToString:@"0"]) {
      isFreeOrRdl = true;
    } else if ([pr isKindOfClass:[NSNumber class]] && [(NSNumber*)pr doubleValue] == 0.0) {
      isFreeOrRdl = true;
    }
  };

  if ([task isKindOfClass:[NSURLSessionTask class]]) {
    NSURLSessionTask* t = (NSURLSessionTask*)task;
    NSURLRequest* ur = t.currentRequest ?: t.originalRequest;
    if ([ur isKindOfClass:[NSURLRequest class]]) {
      if (ur.URL.host.length > 0 && dd_is_buy_host(ur.URL.host)) host = ur.URL.host;
      sf = [ur valueForHTTPHeaderField:@"X-Apple-Store-Front"];
      xtok = [ur valueForHTTPHeaderField:@"X-Token"];
      cookie = [ur valueForHTTPHeaderField:@"Cookie"];
      NSString* dsidStr = [ur valueForHTTPHeaderField:@"X-DSID"]
                       ?: [ur valueForHTTPHeaderField:@"X-Dsid"]
                       ?: [ur valueForHTTPHeaderField:@"iCloud-DSID"];
      if (dsidStr.length > 0) dsid = strtoull(dsidStr.UTF8String, nullptr, 10);
      NSData* bd = ur.HTTPBody ?: t.originalRequest.HTTPBody;
      if (bd.length > 0 && bd.length < 262144) {
        id pl = [NSPropertyListSerialization propertyListWithData:bd options:0 format:NULL error:nil];
        if ([pl isKindOfClass:[NSDictionary class]]) {
          NSDictionary* pd = (NSDictionary*)pl;
          itemId = parse_u64_obj(pd[@"salableAdamId"] ?: pd[@"adamId"] ?: pd[@"appAdamId"]);
          evid = parse_u64_obj(pd[@"appExtVrsId"] ?: pd[@"externalVersionId"]);
          check_body_free(pd);
        }
      }
    }
  }

  pthread_mutex_lock(&g_dd_mu);
  if (itemId == 0 && g_dd_buy_body) {
    itemId = parse_u64_obj(g_dd_buy_body[@"salableAdamId"] ?: g_dd_buy_body[@"adamId"] ?: g_dd_buy_body[@"appAdamId"]);
  }
  if (evid == 0 && g_dd_buy_body) {
    evid = parse_u64_obj(g_dd_buy_body[@"appExtVrsId"] ?: g_dd_buy_body[@"externalVersionId"]);
  }
  if (!isFreeOrRdl && g_dd_buy_body) check_body_free(g_dd_buy_body);
  if (dsid == 0) dsid = g_dd_dsid;
  if (!host.length) host = g_dd_buy_host;
  if (!sf.length) sf = g_dd_storefront;
  if (!xtok.length) xtok = g_dd_buy_xtoken.length ? g_dd_buy_xtoken : g_dd_any_xtoken;
  if (!cookie.length) cookie = g_dd_buy_cookie_raw;
  pthread_mutex_unlock(&g_dd_mu);

  if (!isFreeOrRdl) {
    int64_t age = monotonic_ms() - g_dd_last_purchase_free_ms.load(std::memory_order_acquire);
    if (age >= 0 && age < 30000LL && g_dd_last_purchase_free.load(std::memory_order_acquire) == 1) {
      isFreeOrRdl = true;
    }
  }

  if (!sf.length) sf = g_storefront ?: [NSString stringWithUTF8String:kDefaultStorefront];
  if (itemIdOut) *itemIdOut = itemId;
  if (evidOut) *evidOut = evid;
  if (dsidOut) *dsidOut = dsid;
  if (hostOut) *hostOut = host;
  if (sfOut) *sfOut = sf;
  if (xtokOut) *xtokOut = xtok;
  if (cookieOut) *cookieOut = cookie;
  if (isFreeOrRedownloadOut) *isFreeOrRedownloadOut = isFreeOrRdl;
}

static bool request_configurator_acquire(uint64_t itemId, uint64_t evid, uint64_t dsid,
                                         NSString* buyHost, NSString* sf, NSString* xtok,
                                         NSString* cookieRaw, bool autoPurchase,
                                         bool savedSessionOnly,
                                         NSData* __autoreleasing* outData,
                                         NSDictionary* __autoreleasing* outDict,
                                         NSArray<NSNumber*>* __autoreleasing* outBundleItems,
                                         NSString* __autoreleasing* outErr) {
  if (outData) *outData = nil;
  if (outDict) *outDict = nil;
  if (outBundleItems) *outBundleItems = nil;
  if (outErr) *outErr = nil;
  if (itemId == 0) {
    if (outErr) *outErr = @"missing item_id";
    return false;
  }
  NSMutableDictionary* reqObj = [NSMutableDictionary dictionaryWithDictionary:@{
    @"item_id": @(itemId),
    @"auto_purchase": @(autoPurchase),
    @"saved_session_only": @(savedSessionOnly),
  }];
  if (evid > 0) reqObj[@"external_version_id"] = [NSString stringWithFormat:@"%llu", static_cast<unsigned long long>(evid)];
  if (dsid > 0) reqObj[@"dsid"] = [NSString stringWithFormat:@"%llu", static_cast<unsigned long long>(dsid)];
  if (buyHost.length > 0) reqObj[@"pod"] = buyHost;
  if (sf.length > 0) reqObj[@"storefront"] = sf;
  if (xtok.length > 0) reqObj[@"x_token"] = xtok;
  if (cookieRaw.length > 0) reqObj[@"cookie"] = cookieRaw;

  NSData* jbody = [NSJSONSerialization dataWithJSONObject:reqObj options:0 error:nil];
  if (!jbody.length) {
    if (outErr) *outErr = @"json encode failed";
    return false;
  }
  int st = 0;
  std::vector<uint8_t> resp;
  if (!local_http("POST", "/v1/configurator/acquire", "application/json",
                  jbody.bytes, jbody.length, &st, resp)) {
    if (outErr) *outErr = @"idroid-anisetted unreachable";
    return false;
  }
  if (st != 200 || resp.empty()) {
    NSString* errStr = [NSString stringWithFormat:@"HTTP %d", st];
    if (!resp.empty()) {
      NSData* ed = [NSData dataWithBytes:resp.data() length:resp.size()];
      id ej = [NSJSONSerialization JSONObjectWithData:ed options:0 error:nil];
      if ([ej isKindOfClass:[NSDictionary class]] && [ej[@"error"] isKindOfClass:[NSString class]]) {
        errStr = [NSString stringWithFormat:@"HTTP %d (%@)", st, ej[@"error"]];
        if (outBundleItems && [ej[@"bundle_items"] isKindOfClass:[NSArray class]]) {
          *outBundleItems = ej[@"bundle_items"];
        }
      }
    }
    if (outErr) *outErr = errStr;
    return false;
  }
  NSData* plistData = [NSData dataWithBytes:resp.data() length:resp.size()];
  id parsed = [NSPropertyListSerialization propertyListWithData:plistData options:0 format:NULL error:nil];
  if (![parsed isKindOfClass:[NSDictionary class]]) {
    if (outErr) *outErr = @"invalid plist from configurator/acquire";
    return false;
  }
  NSDictionary* dict = (NSDictionary*)parsed;
  NSArray* songs = [dict[@"songList"] isKindOfClass:[NSArray class]] ? (NSArray*)dict[@"songList"] : nil;
  if (songs.count == 0) {
    if (outErr) *outErr = @"empty songList from configurator/acquire";
    return false;
  }
  if (outData) *outData = plistData;
  if (outDict) *outDict = dict;
  return true;
}

// Get a bundle's apps one by one and answer with all of them in one reply, the shape Apple's own
// has for a bundle. An app that can't be had is left out; false only when none could.
static bool acquire_bundle_items(NSArray<NSNumber*>* items, uint64_t dsid, NSString* buyHost,
                                 NSString* sf, NSString* xtok, NSString* cookieRaw,
                                 bool autoPurchase, bool savedSessionOnly,
                                 NSData* __autoreleasing* outData,
                                 NSDictionary* __autoreleasing* outDict,
                                 NSString* __autoreleasing* outErr) {
  NSMutableDictionary* reply = nil;
  NSMutableArray* songs = [NSMutableArray array];
  for (id item in items) {
    uint64_t itemId = parse_u64_obj(item);
    if (itemId == 0) continue;
    NSData* data = nil;
    NSDictionary* dict = nil;
    NSString* err = nil;
    if (!request_configurator_acquire(itemId, 0, dsid, buyHost, sf, xtok, cookieRaw, autoPurchase,
                                      savedSessionOnly, &data, &dict, nullptr, &err)) {
      logf("Configurator bundle app miss item=%llu err=%s", static_cast<unsigned long long>(itemId),
           err.UTF8String ?: "unknown");
      if (outErr) *outErr = err;
      if ([err hasPrefix:@"HTTP 401"]) break;  // the session is gone, for the others too
      continue;
    }
    if (!reply) reply = [dict mutableCopy];
    [songs addObjectsFromArray:dict[@"songList"]];
  }
  if (!reply) return false;
  reply[@"songList"] = songs;
  NSData* data = [NSPropertyListSerialization dataWithPropertyList:reply
                                                            format:NSPropertyListXMLFormat_v1_0
                                                           options:0 error:nil];
  if (!data.length) return false;
  if (outData) *outData = data;
  if (outDict) *outDict = reply;
  return true;
}

static bool dd_fetch_plaintext_ipa(uint64_t itemId, uint64_t evid, uint64_t dsidHint, NSString* sfHint, PlaintextAsset& out) {
  int64_t t0 = monotonic_ms();
  id bag = nil;
  NSString* buyURL = nil;
  NSString* buyHost = nil;
  NSString* buyUA = nil;
  NSString* buyCookieRaw = nil;
  NSString* buyXtok = nil;
  NSString* anyXtok = nil;
  NSString* adsid = nil;
  NSString* sf = sfHint;
  NSString* buyGuid = nil;
  NSDictionary<NSString*, NSString*>* buyHdrs = nil;
  NSDictionary* buyBody = nil;
  uint64_t dsid = dsidHint;

  pthread_mutex_lock(&g_dd_mu);
  bag = g_dd_bag;
  buyURL = g_dd_buy_url;
  buyHost = g_dd_buy_host;
  buyUA = g_dd_buy_ua;
  buyCookieRaw = g_dd_buy_cookie_raw;
  buyXtok = g_dd_buy_xtoken;
  anyXtok = g_dd_any_xtoken;
  adsid = g_dd_adsid;
  if (!sf.length) sf = g_dd_storefront;
  if (dsid == 0ULL) dsid = g_dd_dsid;
  buyGuid = g_dd_buy_guid;
  buyHdrs = g_dd_buy_hdrs ? [g_dd_buy_hdrs copy] : nil;
  buyBody = g_dd_buy_body ? [g_dd_buy_body copy] : nil;
  pthread_mutex_unlock(&g_dd_mu);

  if (dsid == 0ULL) {
    logf("PlaintextIPA skip item=%llu (no dsid)", static_cast<unsigned long long>(itemId));
    return false;
  }
  if (!sf.length) sf = g_storefront ?: [NSString stringWithUTF8String:kDefaultStorefront];
  if (!buyHost.length) buyHost = @"p25-buy.itunes.apple.com";

  char hexGuid[48] = "";
  NSData* kbsync = fetch_kbsync_with_hw(dsid, buyGuid, hexGuid, sizeof(hexGuid));
  if (kbsync.length < 64 || hexGuid[0] == '\0') {
    logf("PlaintextIPA skip item=%llu (no kbsync/guid)", static_cast<unsigned long long>(itemId));
    return false;
  }
  uint8_t tail4[4] = {};
  if (!dd_parse_hex_tail4(hexGuid, tail4)) return false;
  uint8_t serial9[9] = {0x54, 0xc8, 0xb0, 0xa9, 0x88, tail4[0], tail4[1], tail4[2], tail4[3]};
  NSString* serialB64 = [[NSData dataWithBytes:serial9 length:sizeof(serial9)] base64EncodedStringWithOptions:0];
  NSString* kbsyncB64 = [kbsync base64EncodedStringWithOptions:0];
  NSString* effGuid = buyGuid.length ? buyGuid : [NSString stringWithUTF8String:hexGuid];
  NSString* dsidStr = [NSString stringWithFormat:@"%llu", static_cast<unsigned long long>(dsid)];
  NSString* itemStr = [NSString stringWithFormat:@"%llu", static_cast<unsigned long long>(itemId)];
  NSString* evidStr = (evid > 0ULL) ? [NSString stringWithFormat:@"%llu", static_cast<unsigned long long>(evid)] : nil;
  NSString* xtok = buyXtok.length ? buyXtok : anyXtok;

  NSDictionary* amdHdrs = fetch_store_amd_headers();
  NSDictionary* mdHdrs = fetch_store_md_headers(dsid);
  NSDictionary* imdHdrs = fetch_anisette_json(false);

  auto apply_ani = ^(NSMutableDictionary<NSString*, NSString*>* dst) {
    if (imdHdrs) {
      for (NSString* k in @[@"X-Apple-I-MD", @"X-Apple-I-MD-M", @"X-Apple-I-MD-RINFO", @"X-Apple-I-MD-LU", @"X-Apple-I-Client-Time", @"X-Apple-I-TimeZone", @"X-Apple-I-Locale"]) {
        if ([imdHdrs[k] isKindOfClass:[NSString class]] && [imdHdrs[k] length] > 0) dd_set_hdr_ci(dst, k, imdHdrs[k]);
      }
    }
    if (amdHdrs) {
      for (NSString* k in amdHdrs) dd_set_hdr_ci(dst, k, amdHdrs[k]);
    }
    if (mdHdrs) {
      for (NSString* k in mdHdrs) dd_set_hdr_ci(dst, k, mdHdrs[k]);
    }
  };

  NSMutableDictionary<NSString*, NSString*>* cloneHdrs = buyHdrs ? [buyHdrs mutableCopy] : [NSMutableDictionary dictionary];
  dd_set_hdr_ci_if_missing(cloneHdrs, @"Accept", @"*/*");
  dd_set_hdr_ci_if_missing(cloneHdrs, @"Accept-Language", @"en-US");
  dd_set_hdr_ci_if_missing(cloneHdrs, @"X-Dsid", dsidStr);
  dd_set_hdr_ci_if_missing(cloneHdrs, @"iCloud-DSID", dsidStr);
  dd_set_hdr_ci_if_missing(cloneHdrs, @"X-Apple-Store-Front", sf);
  dd_set_hdr_ci_if_missing(cloneHdrs, @"X-Apple-Tz", @"0");
  if (xtok.length) dd_set_hdr_ci_if_missing(cloneHdrs, @"X-Token", xtok);
  if (adsid.length) dd_set_hdr_ci_if_missing(cloneHdrs, @"X-Apple-ADSID", adsid);
  if (buyUA.length) dd_set_hdr_ci(cloneHdrs, @"User-Agent", buyUA);
  if (buyCookieRaw.length) dd_set_hdr_ci(cloneHdrs, @"Cookie", buyCookieRaw);
  dd_set_hdr_ci(cloneHdrs, @"Content-Type", @"application/x-apple-plist");
  apply_ani(cloneHdrs);

  static NSString* const kConfigUA = @"Configurator/2.21 (Macintosh; OS X 27.0.1; 26A434) AppleWebKit/0625.2.5.11.6";
  NSMutableDictionary<NSString*, NSString*>* cfgHdrs = [cloneHdrs mutableCopy];
  dd_set_hdr_ci(cfgHdrs, @"User-Agent", kConfigUA);
  dd_set_hdr_ci(cfgHdrs, @"X-Apple-Client-Application", @"me.majd.ipatool");
  dd_set_hdr_ci(cfgHdrs, @"X-Guid", effGuid);

  // Stage 0: Prefer idroid-anisetted's Configurator acquire endpoint (handles MDM evid + ent/download + STDQ/GAME)
  {
    NSData* synthData = nil;
    NSDictionary* synthDict = nil;
    NSString* cfgErr = nil;
    if (request_configurator_acquire(itemId, evid, dsid, buyHost, sf, xtok, buyCookieRaw,
                                     true, false, &synthData, &synthDict, nullptr, &cfgErr) &&
        synthData.length > 0) {
      PlaintextAsset cand;
      if (dd_parse_plaintext_plist(synthData, "Configurator-Daemon", cand)) {
        out = cand;
        return true;
      }
    } else if (cfgErr.length > 0) {
      logf("PlaintextIPA stage0(configurator) miss item=%llu err=%s",
           static_cast<unsigned long long>(itemId), cfgErr.UTF8String ?: "?");
    }
  }

  auto build_cloned_body = ^NSMutableDictionary*(NSString* pricingOverride, NSString* corrSuffix) {
    NSMutableDictionary* b = buyBody.count ? [buyBody mutableCopy] : [NSMutableDictionary dictionary];
    if (!b.count) {
      b[@"buyWithoutAuthorization"] = @"true";
      b[@"creditDisplay"] = @"";
      b[@"hasAskedToFulfillPreorder"] = @"true";
      b[@"hasDoneAgeCheck"] = @"true";
      b[@"productType"] = @"C";
      b[@"serialNumber"] = serialB64;
    }
    if (!b[@"salableAdamId"]) b[@"salableAdamId"] = itemStr;
    b[@"guid"] = effGuid;
    if ([b[@"kbsync"] isKindOfClass:[NSData class]]) b[@"kbsync"] = kbsync;
    else b[@"kbsync"] = kbsyncB64;
    [b removeObjectForKey:@"asn"];
    if (pricingOverride.length) b[@"pricingParameters"] = pricingOverride;
    b[@"needDiv"] = @"0";
    if (evidStr.length && !b[@"appExtVrsId"] && !b[@"externalVersionId"]) b[@"appExtVrsId"] = evidStr;
    if (b[@"mtEventTime"]) {
      struct timeval tv;
      gettimeofday(&tv, nullptr);
      unsigned long long ms = static_cast<unsigned long long>(tv.tv_sec) * 1000ULL + tv.tv_usec / 1000ULL;
      b[@"mtEventTime"] = [b[@"mtEventTime"] isKindOfClass:[NSNumber class]] ? @(ms) : [NSString stringWithFormat:@"%llu", ms];
    }
    if (corrSuffix.length && [b[@"clientCorrelationKey"] isKindOfClass:[NSString class]]) {
      b[@"clientCorrelationKey"] = [(NSString*)b[@"clientCorrelationKey"] stringByAppendingString:corrSuffix];
    }
    return b;
  };

  logf("PlaintextIPA start item=%llu evid=%llu host=%s hasBody=%d hasCk=%d hasTok=%d hasBag=%d",
       static_cast<unsigned long long>(itemId), static_cast<unsigned long long>(evid),
       buyHost.UTF8String ?: "?", buyBody.count > 0 ? 1 : 0, buyCookieRaw.length > 0 ? 1 : 0,
       xtok.length > 0 ? 1 : 0, bag != nil ? 1 : 0);

  NSString* mzBuyURL = buyURL.length ? buyURL : [NSString stringWithFormat:@"https://%@/WebObjects/MZBuy.woa/wa/buyProduct", buyHost];
  bool sawDpOnClone = false;

  // Stage 1: ClonedBuy STDRDL + needDiv=0 (runs immediately while buyProduct tokens & OTPs are fresh)
  if (monotonic_ms() - t0 < 22000LL) {
    PlaintextAsset cand;
    const char* sigMode = "none";
    long st = 0;
    NSData* resp = dd_post_plist(mzBuyURL, cloneHdrs, build_cloned_body(@"STDRDL", @".r1"), false, bag ? 2 : 1, bag, &sigMode, &st);
    if (st == 200 && dd_parse_plaintext_plist(resp, "ClonedBuy-STDRDL", cand)) { out = cand; return true; }
    if (st != 200) dd_parse_plaintext_plist(resp, "ClonedBuy-STDRDL", cand);
    if (cand.songs > 0 && cand.dpLen > 0) sawDpOnClone = true;
    logf("PlaintextIPA stage1(clone-stdrdl) miss http=%ld fail=%ld songs=%d dp=%lu sig=%s keys=%s msg=\"%s\"",
         st, cand.failCode, cand.songs, cand.dpLen, sigMode, cand.keys.UTF8String ?: "none", cand.msg.UTF8String ?: "none");
  }

  // Stage 2: ClonedBuy native pricingParameters + needDiv=0
  if (monotonic_ms() - t0 < 22000LL) {
    PlaintextAsset cand;
    const char* sigMode = "none";
    long st = 0;
    NSData* resp = dd_post_plist(mzBuyURL, cloneHdrs, build_cloned_body(nil, @".r2"), false, 1, bag, &sigMode, &st);
    if (st == 200 && dd_parse_plaintext_plist(resp, "ClonedBuy-Native", cand)) { out = cand; return true; }
    if (st != 200) dd_parse_plaintext_plist(resp, "ClonedBuy-Native", cand);
    if (cand.songs > 0 && cand.dpLen > 0) sawDpOnClone = true;
    logf("PlaintextIPA stage2(clone-native) miss http=%ld fail=%ld songs=%d dp=%lu sig=%s keys=%s msg=\"%s\"",
         st, cand.failCode, cand.songs, cand.dpLen, sigMode, cand.keys.UTF8String ?: "none", cand.msg.UTF8String ?: "none");
  }

  // Stage 3: MZFinance.woa/wa/buyProduct (Configurator UA if clone saw dpInfo)
  if (monotonic_ms() - t0 < 22000LL) {
    PlaintextAsset cand;
    const char* sigMode = "none";
    long st = 0;
    NSString* finURL = [NSString stringWithFormat:@"https://%@/WebObjects/MZFinance.woa/wa/buyProduct", buyHost];
    NSDictionary<NSString*, NSString*>* h3 = sawDpOnClone ? cfgHdrs : cloneHdrs;
    NSData* resp = dd_post_plist(finURL, h3, build_cloned_body(@"STDRDL", @".r3"), false, bag ? 2 : 1, bag, &sigMode, &st);
    if (st == 200 && dd_parse_plaintext_plist(resp, "FinanceBuy", cand)) { out = cand; return true; }
    if (st != 200) dd_parse_plaintext_plist(resp, "FinanceBuy", cand);
    logf("PlaintextIPA stage3(fin-buy) miss http=%ld fail=%ld songs=%d dp=%lu sig=%s keys=%s msg=\"%s\"",
         st, cand.failCode, cand.songs, cand.dpLen, sigMode, cand.keys.UTF8String ?: "none", cand.msg.UTF8String ?: "none");
  }

  // Stage 4: volumeStoreDownloadProduct on account pod
  if (monotonic_ms() - t0 < 22000LL) {
    PlaintextAsset cand;
    long st = 0;
    NSMutableDictionary* b4 = [NSMutableDictionary dictionaryWithDictionary:@{
      @"creditDisplay": @"",
      @"guid": effGuid,
      @"salableAdamId": @(itemId),
      @"serialNumber": @"0",
    }];
    if (evidStr.length) b4[@"externalVersionId"] = evidStr;
    NSString* u4 = [NSString stringWithFormat:@"https://%@/WebObjects/MZFinance.woa/wa/volumeStoreDownloadProduct?guid=%@", buyHost, effGuid];
    NSData* resp = dd_post_plist(u4, cfgHdrs, b4, true, 0, nil, nullptr, &st);
    if (st == 200 && dd_parse_plaintext_plist(resp, "VolumeStore", cand)) { out = cand; return true; }
    if (st != 200) dd_parse_plaintext_plist(resp, "VolumeStore", cand);
    logf("PlaintextIPA stage4(vol) miss http=%ld fail=%ld songs=%d dp=%lu keys=%s msg=\"%s\"",
         st, cand.failCode, cand.songs, cand.dpLen, cand.keys.UTF8String ?: "none", cand.msg.UTF8String ?: "none");
  }

  // Stage 5: DownloadDispatch ent/download
  if (monotonic_ms() - t0 < 22000LL) {
    PlaintextAsset cand;
    long st = 0;
    NSMutableDictionary<NSString*, NSString*>* h5 = [cfgHdrs mutableCopy];
    h5[@"Content-Type"] = @"application/x-www-form-urlencoded; charset=utf-8";
    NSMutableDictionary* b5 = [NSMutableDictionary dictionaryWithDictionary:@{
      @"creditDisplay": @"",
      @"guid": effGuid,
      @"salableAdamId": itemStr,
      @"serialNumber": serialB64,
      @"kbsync": kbsyncB64,
    }];
    if (evidStr.length) b5[@"externalVersionId"] = evidStr;
    NSString* u5 = [NSString stringWithFormat:@"https://downloaddispatch.itunes.apple.com/WebObjects/DownloadDispatch.woa/wa/ent/download?guid=%@", effGuid];
    NSData* resp = dd_post_plist(u5, h5, b5, false, 0, nil, nullptr, &st);
    if (st == 200 && dd_parse_plaintext_plist(resp, "DownloadDispatch-ent", cand)) { out = cand; return true; }
    if (st != 200) dd_parse_plaintext_plist(resp, "DownloadDispatch-ent", cand);
    logf("PlaintextIPA stage5(ent) miss http=%ld fail=%ld songs=%d dp=%lu keys=%s msg=\"%s\"",
         st, cand.failCode, cand.songs, cand.dpLen, cand.keys.UTF8String ?: "none", cand.msg.UTF8String ?: "none");
  }

  // Stage 6: DownloadDispatch /r/redownload
  if (monotonic_ms() - t0 < 22000LL) {
    PlaintextAsset cand;
    long st = 0;
    NSMutableDictionary* b6 = [NSMutableDictionary dictionaryWithDictionary:@{
      @"creditDisplay": @"",
      @"guid": effGuid,
      @"salableAdamId": @(itemId),
      @"serialNumber": @"0",
    }];
    if (evidStr.length) b6[@"appExtVrsId"] = evidStr;
    NSString* u6 = [NSString stringWithFormat:@"https://downloaddispatch.itunes.apple.com/r/redownload?guid=%@", effGuid];
    NSData* resp = dd_post_plist(u6, cfgHdrs, b6, true, 0, nil, nullptr, &st);
    if (st == 200 && dd_parse_plaintext_plist(resp, "DownloadDispatch-rdl", cand)) { out = cand; return true; }
    if (st != 200) dd_parse_plaintext_plist(resp, "DownloadDispatch-rdl", cand);
    logf("PlaintextIPA stage6(rdl) miss http=%ld fail=%ld songs=%d dp=%lu keys=%s msg=\"%s\"",
         st, cand.failCode, cand.songs, cand.dpLen, cand.keys.UTF8String ?: "none", cand.msg.UTF8String ?: "none");
  }
  return false;
}

static std::string dd_sinf_path(uint64_t itemId) {
  static const char* const dir = idroid_jbpath("/tmp");
  return std::string(dir) + "/idroid_sinf_" + std::to_string(itemId) + ".bin";
}

static void dd_cache_sinf(uint64_t itemId, NSString* bid, NSData* sinf) {
  if (!sinf.length) return;
  pthread_mutex_lock(&g_dd_mu);
  if (!g_dd_sinf_by_item) g_dd_sinf_by_item = [NSMutableDictionary dictionary];
  if (!g_dd_sinf_by_bundle) g_dd_sinf_by_bundle = [NSMutableDictionary dictionary];
  if (itemId > 0) g_dd_sinf_by_item[@(itemId)] = [sinf copy];
  if (bid.length > 0) g_dd_sinf_by_bundle[bid] = [sinf copy];
  pthread_mutex_unlock(&g_dd_mu);
  if (itemId > 0) {
    int fd = open(dd_sinf_path(itemId).c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (fd >= 0) { (void)write(fd, sinf.bytes, sinf.length); close(fd); }
  }
}

static NSData* dd_load_sinf(uint64_t itemId, NSString* bid) {
  pthread_mutex_lock(&g_dd_mu);
  NSData* found = (itemId > 0 && g_dd_sinf_by_item) ? g_dd_sinf_by_item[@(itemId)] : nil;
  if (!found && bid.length > 0 && g_dd_sinf_by_bundle) found = g_dd_sinf_by_bundle[bid];
  pthread_mutex_unlock(&g_dd_mu);
  if (found.length > 0) return found;
  if (itemId > 0) {
    NSData* d = [NSData dataWithContentsOfFile:@(dd_sinf_path(itemId).c_str())];
    if (d.length > 0) return d;
  }
  return nil;
}


static NSArray<NSData*>* dd_extract_sinfs_array(id sinfsObj) {
  if (![sinfsObj isKindOfClass:[NSArray class]]) return nil;
  NSMutableArray<NSData*>* out = [NSMutableArray array];
  for (id entry in (NSArray*)sinfsObj) {
    if ([entry isKindOfClass:[NSDictionary class]] && [entry[@"sinf"] isKindOfClass:[NSData class]]) {
      NSData* s = (NSData*)entry[@"sinf"];
      if (s.length > 0) [out addObject:s];
    }
  }
  return out.count > 0 ? out : nil;
}

static void dd_cache_sinfs(uint64_t itemId, NSString* bid, NSArray<NSData*>* sinfs) {
  if (!sinfs.count) return;
  NSArray<NSData*>* copy = [[NSArray alloc] initWithArray:sinfs copyItems:YES];
  pthread_mutex_lock(&g_dd_mu);
  if (!g_dd_sinfs_by_item) g_dd_sinfs_by_item = [NSMutableDictionary dictionary];
  if (!g_dd_sinfs_by_bundle) g_dd_sinfs_by_bundle = [NSMutableDictionary dictionary];
  if (itemId > 0) g_dd_sinfs_by_item[@(itemId)] = copy;
  if (bid.length > 0) g_dd_sinfs_by_bundle[bid] = copy;
  pthread_mutex_unlock(&g_dd_mu);
}

static NSArray<NSData*>* dd_load_sinfs(uint64_t itemId, NSString* bid) {
  pthread_mutex_lock(&g_dd_mu);
  NSArray<NSData*>* found = (itemId > 0 && g_dd_sinfs_by_item) ? g_dd_sinfs_by_item[@(itemId)] : nil;
  if (!found && bid.length > 0 && g_dd_sinfs_by_bundle) found = g_dd_sinfs_by_bundle[bid];
  pthread_mutex_unlock(&g_dd_mu);
  return found.count > 0 ? found : nil;
}

static void dd_fairplay_remove_asset_id(NSString* assetId) {
  if (!assetId.length) return;
  NSData* body = [NSJSONSerialization dataWithJSONObject:@{@"id": assetId} options:0 error:nil];
  if (!body.length) return;
  int st = 0;
  std::vector<uint8_t> resp;
  (void)local_http_port(kFairplayPort, "POST", "/v1/fairplay/asset/remove", "application/json",
                        body.bytes, body.length, &st, resp);
}

static void dd_fairplay_track_asset(uint64_t itemId, NSString* bid, NSString* assetId) {
  if (!assetId.length) return;
  NSString* prev = nil;
  pthread_mutex_lock(&g_dd_mu);
  if (!g_dd_fp_asset_by_item) g_dd_fp_asset_by_item = [NSMutableDictionary dictionary];
  if (!g_dd_fp_asset_by_bundle) g_dd_fp_asset_by_bundle = [NSMutableDictionary dictionary];
  if (itemId > 0) {
    prev = g_dd_fp_asset_by_item[@(itemId)];
    g_dd_fp_asset_by_item[@(itemId)] = [assetId copy];
  }
  if (bid.length > 0) {
    if (!prev) prev = g_dd_fp_asset_by_bundle[bid];
    g_dd_fp_asset_by_bundle[bid] = [assetId copy];
  }
  pthread_mutex_unlock(&g_dd_mu);
  if (prev.length && ![prev isEqualToString:assetId]) {
    dd_fairplay_remove_asset_id(prev);
  }
}

static NSString* dd_fairplay_pop_asset(uint64_t itemId, NSString* bid) {
  NSString* found = nil;
  pthread_mutex_lock(&g_dd_mu);
  if (itemId > 0 && g_dd_fp_asset_by_item) {
    found = g_dd_fp_asset_by_item[@(itemId)];
    if (found) [g_dd_fp_asset_by_item removeObjectForKey:@(itemId)];
  }
  if (bid.length > 0 && g_dd_fp_asset_by_bundle) {
    NSString* byBid = g_dd_fp_asset_by_bundle[bid];
    if (!found) found = byBid;
    if (byBid && (!found || [byBid isEqualToString:found])) [g_dd_fp_asset_by_bundle removeObjectForKey:bid];
  }
  pthread_mutex_unlock(&g_dd_mu);
  return found;
}

// Offline FairPlay daemon (127.0.0.1:6968).  It only applies when the user has imported
// an authorization: its status says available=no without one, so the old install path is
// left exactly as it was for every other device.
static bool dd_fairplay_available(void) {
  int st = 0;
  std::vector<uint8_t> resp;
  if (!local_http_port(kFairplayPort, "GET", "/v1/fairplay/status", nullptr, nullptr, 0, &st, resp) ||
      st != 200 || resp.empty())
    return false;
  NSData* d = [NSData dataWithBytes:resp.data() length:resp.size()];
  id obj = [NSJSONSerialization JSONObjectWithData:d options:0 error:nil];
  return [obj isKindOfClass:[NSDictionary class]] && [((NSDictionary*)obj)[@"available"] boolValue];
}

// Hand the source IPA to the daemon, which starts on it at once. Returns the asset id.
static NSString* dd_fairplay_queue_asset(NSString* sourceURL, NSArray<NSData*>* sinfs,
                                         uint64_t itemId, NSString* bid) {
  NSMutableDictionary* req = [NSMutableDictionary dictionaryWithDictionary:@{
    @"url": sourceURL,
    @"item_id": [NSString stringWithFormat:@"%llu", static_cast<unsigned long long>(itemId)],
    @"bundle_id": bid ?: @"",
  }];
  if (sinfs.count > 0) {
    NSMutableArray<NSString*>* b64 = [NSMutableArray arrayWithCapacity:sinfs.count];
    for (NSData* s in sinfs) {
      if ([s isKindOfClass:[NSData class]] && s.length > 0) {
        [b64 addObject:[s base64EncodedStringWithOptions:0]];
      }
    }
    if (b64.count > 0) req[@"sinfs"] = b64;
  }
  NSData* body = [NSJSONSerialization dataWithJSONObject:req options:0 error:nil];
  int st = 0;
  std::vector<uint8_t> resp;
  if (!body.length ||
      !local_http_port(kFairplayPort, "POST", "/v1/fairplay/asset", "application/json",
                       body.bytes, body.length, &st, resp) ||
      st != 200 || resp.empty()) {
    logf("FairPlay asset queue failed item=%llu status=%d", static_cast<unsigned long long>(itemId), st);
    return nil;
  }
  NSData* d = [NSData dataWithBytes:resp.data() length:resp.size()];
  id obj = [NSJSONSerialization JSONObjectWithData:d options:0 error:nil];
  NSString* assetId = [obj isKindOfClass:[NSDictionary class]] ? ((NSDictionary*)obj)[@"id"] : nil;
  if (![assetId isKindOfClass:[NSString class]] || assetId.length == 0) {
    logf("FairPlay asset queue invalid response item=%llu", static_cast<unsigned long long>(itemId));
    return nil;
  }
  return assetId;
}

// Downloads and decryptions started when the purchase was answered, by item id. appstored takes up
// one app at a time, and only some ten seconds after its purchase, so this time is otherwise lost.
// The daemon runs four jobs at most (kMaxRunningJobs): the apps appstored is on, as many as the App
// Store downloads at a time, and one that was just bought.
constexpr long kMaxPreparing = 3;
constexpr NSUInteger kMaxPrefetched = 1;
// The daemon vouches for a decrypted app for 15 minutes; past this, start over instead.
constexpr int64_t kPrefetchMaxAgeMs = 10LL * 60LL * 1000LL;
static NSMutableDictionary<NSNumber*, NSDictionary*>* g_dd_fp_prefetched = nil;

static bool dd_same_asset(NSString* a, NSString* b) {
  NSURL* ua = a.length ? [NSURL URLWithString:a] : nil;
  NSURL* ub = b.length ? [NSURL URLWithString:b] : nil;
  return ua.path.length > 0 && [ua.path isEqualToString:ub.path] && [ua.host isEqualToString:ub.host];
}

static void dd_fairplay_prefetch_song(NSDictionary* song) {
  if (song[@"dpInfo"] != nil || song[@"dp-info"] != nil) return;
  NSString* url = [song[@"URL"] isKindOfClass:[NSString class]] ? song[@"URL"] : nil;
  NSString* host = url.length ? [NSURL URLWithString:url].host.lowercaseString : nil;
  if (![host isEqualToString:@"iosapps.itunes.apple.com"]) return;
  NSDictionary* md = [song[@"metadata"] isKindOfClass:[NSDictionary class]] ? song[@"metadata"] : nil;
  uint64_t itemId = parse_u64_obj(song[@"songId"] ?: md[@"itemId"] ?: md[@"item-id"]);
  if (itemId == 0) return;
  NSString* bid = [md[@"softwareVersionBundleId"] isKindOfClass:[NSString class]]
      ? md[@"softwareVersionBundleId"] : nil;
  NSArray<NSData*>* sinfs = dd_extract_sinfs_array(song[@"sinfs"]);

  static dispatch_queue_t queue = nil;
  static dispatch_once_t once;
  dispatch_once(&once, ^{
    queue = dispatch_queue_create("dev.idroid.authcompat.prefetch", DISPATCH_QUEUE_SERIAL);
  });
  dispatch_async(queue, ^{
    @autoreleasepool {
      if (!dd_fairplay_available()) return;
      const int64_t now = monotonic_ms();
      NSMutableArray<NSString*>* drop = [NSMutableArray array];
      bool start = true;
      pthread_mutex_lock(&g_dd_mu);
      if (!g_dd_fp_prefetched) g_dd_fp_prefetched = [NSMutableDictionary dictionary];
      for (NSNumber* key in g_dd_fp_prefetched.allKeys) {
        NSDictionary* entry = g_dd_fp_prefetched[key];
        bool stale = now - [entry[@"ms"] longLongValue] > kPrefetchMaxAgeMs;
        bool sameItem = key.unsignedLongLongValue == itemId;
        if (!stale && sameItem && dd_same_asset(entry[@"url"], url)) {
          start = false;
        } else if (stale || sameItem) {
          [drop addObject:entry[@"id"]];
          [g_dd_fp_prefetched removeObjectForKey:key];
        }
      }
      if (g_dd_fp_prefetched.count >= kMaxPrefetched) start = false;
      pthread_mutex_unlock(&g_dd_mu);
      for (NSString* old in drop) dd_fairplay_remove_asset_id(old);
      if (!start) return;

      NSString* assetId = dd_fairplay_queue_asset(url, sinfs, itemId, bid);
      if (!assetId) return;
      pthread_mutex_lock(&g_dd_mu);
      g_dd_fp_prefetched[@(itemId)] = @{@"id": assetId, @"url": url, @"ms": @(now)};
      pthread_mutex_unlock(&g_dd_mu);
      logf("FairPlay asset prefetch item=%llu id=%s", static_cast<unsigned long long>(itemId),
           assetId.UTF8String ?: "?");
    }
  });
}

static void dd_fairplay_prefetch(NSDictionary* buyReply) {
  if (![buyReply isKindOfClass:[NSDictionary class]]) return;
  NSArray* songs = [buyReply[@"songList"] isKindOfClass:[NSArray class]] ? buyReply[@"songList"] : nil;
  // appstored takes the apps of a bundle in an order of its own. One fetched ahead of its turn would
  // only slow down those the App Store shows as downloading.
  if (songs.count == 1 && [songs[0] isKindOfClass:[NSDictionary class]]) dd_fairplay_prefetch_song(songs[0]);
}

// The prefetched asset for this download, if it is still good. It is the caller's from here on.
static NSString* dd_fairplay_take_prefetched(uint64_t itemId, NSString* sourceURL) {
  pthread_mutex_lock(&g_dd_mu);
  NSDictionary* entry = g_dd_fp_prefetched[@(itemId)];
  if (entry) [g_dd_fp_prefetched removeObjectForKey:@(itemId)];
  pthread_mutex_unlock(&g_dd_mu);
  if (!entry) return nil;
  if (monotonic_ms() - [entry[@"ms"] longLongValue] <= kPrefetchMaxAgeMs &&
      dd_same_asset(entry[@"url"], sourceURL)) {
    return entry[@"id"];
  }
  dd_fairplay_remove_asset_id(entry[@"id"]);
  return nil;
}

// Ask the daemon to fetch, inject store SINF(s) if absent, and decrypt the source IPA.
// It returns when the file is ready to be served (or failed); appstored then downloads
// that local file itself.
// Download progress in the App Store.
//
// While idroid-fairplayd fetches an app, appstored has not started its own transfer, so the App
// Store would show nothing. The way in is appstored's observer callback for install progress. It
// places an app on the ring at 0.6 + 0.4 * progress (downloading is the first 0.6, installing the
// rest) without a lower bound, so a negative progress lands in the download part. The ASDProgress
// setters, which appstored calls next, tell ours by that sign and make it a download.
constexpr double kRingDownload = 0.6;
constexpr double kRingInstall = 0.4;
static char kProgressMarkedKey;

static void (*orig_asd_set_install_units)(id, SEL, long long) = nullptr;
static void hook_asd_set_install_units(id self, SEL _cmd, long long units) {
  if (units < 0) {
    objc_setAssociatedObject(self, &kProgressMarkedKey, @YES, OBJC_ASSOCIATION_RETAIN);
    units = 0;
  }
  if (orig_asd_set_install_units) orig_asd_set_install_units(self, _cmd, units);
}

static void (*orig_asd_set_phase)(id, SEL, long long) = nullptr;
static void hook_asd_set_phase(id self, SEL _cmd, long long phase) {
  constexpr long long kDownloading = 2, kInstalling = 4;
  if (phase == kInstalling && objc_getAssociatedObject(self, &kProgressMarkedKey)) {
    objc_setAssociatedObject(self, &kProgressMarkedKey, nil, OBJC_ASSOCIATION_RETAIN);
    phase = kDownloading;
  }
  if (orig_asd_set_phase) orig_asd_set_phase(self, _cmd, phase);
}

static void dd_show_download_progress(NSString* bid, double fraction) {
  if (bid.length == 0 || !orig_asd_set_install_units || !orig_asd_set_phase) return;
  static id observer = nil;
  static dispatch_once_t once;
  SEL sel = sel_registerName("coordinator:didUpdateProgress:forPhase:overallProgress:");
  dispatch_once(&once, ^{
    // The callback uses nothing of the observer itself, and init would register a second one.
    Class cls = objc_getClass("AppInstallObserver");
    if (cls && class_getInstanceMethod(cls, sel)) observer = [cls alloc];
    logf("download progress %s", observer ? "on" : "unavailable");
  });
  if (!observer) return;
  IDroidProgressCoordinator* coordinator = [[IDroidProgressCoordinator alloc] init];
  coordinator.bundleID = bid;
  coordinator.uniqueIdentifier = [NSUUID UUID];
  // Short of the end, where the progress would no longer be negative.
  const double shown = std::min(std::max(fraction, 0.0), 0.99) * kRingDownload;
  const double value = (shown - kRingDownload) / kRingInstall;
  constexpr unsigned long long kPhaseInstalling = 1;  // IXCoordinatorProgressPhaseInstalling
  // appstored takes a percentage here.
  ((void (*)(id, SEL, id, double, unsigned long long, double))objc_msgSend)(
      observer, sel, coordinator, value * 100.0, kPhaseInstalling, 0.0);
}

// Download progress on the Home Screen.
//
// installcoordinationd computes the icon's progress from the coordinator's app asset promise, which
// appstored only sets once its own transfer starts. Until then a stand-in promise carries the
// daemon's progress. appstored's promise then supersedes it: installcoordinationd detaches the old
// one before cancelling it, so the install goes on. The stand-in never completes, which is what
// would start an install. appstored uses an empty promise of this kind itself ("fake-promise").
static char kHomePromiseKey;

static id<IDroidZipPromise> dd_start_home_progress(id dlTask, uint64_t total) {
  constexpr unsigned long long kClientAppStore = 1;  // IXClientAppStore
  id coordinator = dlTask ? get_ivar_obj(dlTask, "_coordinator") : nil;
  Class cls = objc_getClass("IXPromisedStreamingZipTransfer");
  if (!cls || ![coordinator respondsToSelector:@selector(hasAppAssetPromise)] ||
      ![coordinator respondsToSelector:@selector(setAppAssetPromise:error:)] ||
      ![cls instancesRespondToSelector:@selector(setPercentComplete:)] ||
      ![cls instancesRespondToSelector:@selector(initWithName:client:streamingZipOptions:archiveSize:diskSpaceNeeded:)]) {
    logf("home screen progress unavailable");
    return nil;
  }
  // One from an earlier attempt may hold data already: leave it alone.
  if ([(id<IDroidInstallCoordinator>)coordinator hasAppAssetPromise]) return nil;
  id<IDroidZipPromise> promise = [(id<IDroidZipPromise>)[cls alloc] initWithName:@"iAuth download"
                                                                          client:kClientAppStore
                                                             streamingZipOptions:@{}
                                                                     archiveSize:total
                                                                 diskSpaceNeeded:0];
  if (!promise) return nil;
  NSError* error = nil;
  if (![(id<IDroidInstallCoordinator>)coordinator setAppAssetPromise:promise error:&error]) {
    logf("home screen progress refused err=%s:%ld", error.domain.UTF8String ?: "nil",
         static_cast<long>(error.code));
    return nil;
  }
  // Kept until the task is done, by when appstored has set its own.
  objc_setAssociatedObject(dlTask, &kHomePromiseKey, promise, OBJC_ASSOCIATION_RETAIN);
  return promise;
}

// appstored's own transfer, from the daemon, only takes a moment. Its progress would throw the
// ring back to zero, so it is not reported. Refcounted per active task so future real transfers
// of the same size are not permanently muted if authorization is erased.
static std::unordered_map<long long, int> g_dd_local_size_counts;  // guarded by g_dd_mu
static char kMutedSizeKey;

static void dd_unmute_local_transfer(id dlTask) {
  if (!dlTask) return;
  NSNumber* prev = objc_getAssociatedObject(dlTask, &kMutedSizeKey);
  if (!prev) return;
  objc_setAssociatedObject(dlTask, &kMutedSizeKey, nil, OBJC_ASSOCIATION_RETAIN);
  const long long sz = prev.longLongValue;
  pthread_mutex_lock(&g_dd_mu);
  auto it = g_dd_local_size_counts.find(sz);
  if (it != g_dd_local_size_counts.end()) {
    if (--it->second <= 0) g_dd_local_size_counts.erase(it);
  }
  pthread_mutex_unlock(&g_dd_mu);
}

static void dd_mute_local_transfer(id dlTask, uint64_t size) {
  if (!orig_asd_set_install_units || !orig_asd_set_phase || !dlTask || size == 0) return;
  dd_unmute_local_transfer(dlTask);
  const long long sz = static_cast<long long>(size);
  pthread_mutex_lock(&g_dd_mu);
  g_dd_local_size_counts[sz]++;
  pthread_mutex_unlock(&g_dd_mu);
  objc_setAssociatedObject(dlTask, &kMutedSizeKey, @(sz), OBJC_ASSOCIATION_RETAIN);
}

typedef void (^AssetProgressBlock)(long started, long long received, long long total);
static void (*orig_asset_set_progress)(id, SEL, id) = nullptr;
static void hook_asset_set_progress(id self, SEL _cmd, id block) {
  if (block && orig_asset_set_progress) {
    AssetProgressBlock report = [(AssetProgressBlock)block copy];
    AssetProgressBlock filtered = ^(long started, long long received, long long total) {
      pthread_mutex_lock(&g_dd_mu);
      auto it = g_dd_local_size_counts.find(total);
      bool local = (it != g_dd_local_size_counts.end() && it->second > 0);
      pthread_mutex_unlock(&g_dd_mu);
      if (!local) report(started, received, total);
    };
    orig_asset_set_progress(self, _cmd, filtered);
    return;
  }
  if (orig_asset_set_progress) orig_asset_set_progress(self, _cmd, block);
}

static bool dd_fairplay_prepare_asset(id dlTask, NSString* sourceURL, NSArray<NSData*>* sinfs,
                                      uint64_t itemId, NSString* bid,
                                      NSString* __autoreleasing* outURL, uint64_t* outSize,
                                      bool* outPlaintextVerified, bool* outPassthrough,
                                      NSString* __autoreleasing* outError) {
  if (outError) *outError = nil;
  if (!sourceURL.length) return false;
  NSString* assetId = dd_fairplay_take_prefetched(itemId, sourceURL);
  bool prefetched = assetId != nil;
  if (!assetId) assetId = dd_fairplay_queue_asset(sourceURL, sinfs, itemId, bid);
  if (!assetId) return false;
  NSString* statusPath = [NSString stringWithFormat:@"/v1/fairplay/asset/status?id=%@", assetId];
  // A prefetch that went wrong must not cost the download its own attempt.
  auto requeue = [&]() -> bool {
    if (!prefetched) return false;
    prefetched = false;
    dd_fairplay_remove_asset_id(assetId);
    NSString* fresh = dd_fairplay_queue_asset(sourceURL, sinfs, itemId, bid);
    if (!fresh) return false;
    assetId = fresh;
    statusPath = [NSString stringWithFormat:@"/v1/fairplay/asset/status?id=%@", assetId];
    return true;
  };
  // Counts from the last data to arrive: a large app may take longer than this, above all next to
  // others. The daemon ends a download that takes an hour.
  constexpr int64_t kStalledMs = 15LL * 60LL * 1000LL;
  int64_t deadline = monotonic_ms() + kStalledMs;
  uint64_t arrived = 0;
  int shown = -1;  // percent last shown
  id<IDroidZipPromise> homePromise = nil;
  for (;;) {
    if (dlTask && [dlTask respondsToSelector:@selector(isCancelled)] &&
        ((BOOL (*)(id, SEL))objc_msgSend)(dlTask, sel_registerName("isCancelled"))) {
      logf("FairPlay asset cancelled item=%llu id=%s", static_cast<unsigned long long>(itemId),
           assetId.UTF8String ?: "?");
      dd_fairplay_remove_asset_id(assetId);
      if (outError) *outError = @"cancelled";
      return false;
    }
    if (monotonic_ms() >= deadline) {
      logf("FairPlay asset timeout item=%llu id=%s", static_cast<unsigned long long>(itemId),
           assetId.UTF8String ?: "?");
      dd_fairplay_remove_asset_id(assetId);
      if (outError) *outError = @"timeout";
      return false;
    }
    int sst = 0;
    std::vector<uint8_t> sr;
    if (!local_http_port(kFairplayPort, "GET", statusPath.UTF8String, nullptr, nullptr, 0, &sst, sr) ||
        sst != 200 || sr.empty()) {
      logf("FairPlay asset status failed item=%llu status=%d", static_cast<unsigned long long>(itemId), sst);
      if (requeue()) continue;
      if (outError) *outError = [NSString stringWithFormat:@"status HTTP %d", sst];
      return false;
    }
    NSData* sd = [NSData dataWithBytes:sr.data() length:sr.size()];
    id so = [NSJSONSerialization JSONObjectWithData:sd options:0 error:nil];
    if (![so isKindOfClass:[NSDictionary class]]) return false;
    NSDictionary* dict = (NSDictionary*)so;
    NSString* state = [dict[@"state"] isKindOfClass:[NSString class]] ? dict[@"state"] : nil;
    if ([state isEqualToString:@"ready"]) {
      dd_fairplay_track_asset(itemId, bid, assetId);
      if (outURL) *outURL = [NSString stringWithFormat:@"http://127.0.0.1:%u/v1/fairplay/asset/%@",
                                                        kFairplayPort, assetId];
      const uint64_t size = parse_u64_obj(dict[@"bytes"]);
      if (shown >= 0) {
        dd_show_download_progress(bid, 1.0);
        dd_mute_local_transfer(dlTask, size);
      }
      if (outSize) *outSize = size;
      if (outPlaintextVerified) *outPlaintextVerified = [dict[@"plaintext_verified"] boolValue];
      if (outPassthrough) *outPassthrough = [dict[@"passthrough"] boolValue];
      return true;
    }
    if ([state isEqualToString:@"failed"]) {
      NSString* err = [dict[@"error"] isKindOfClass:[NSString class]] ? dict[@"error"] : @"unknown";
      logf("FairPlay asset failed item=%llu error=%s", static_cast<unsigned long long>(itemId),
           err.UTF8String ?: "?");
      if (requeue()) continue;
      dd_fairplay_remove_asset_id(assetId);
      if (outError) *outError = err;
      return false;
    }
    const uint64_t total = parse_u64_obj(dict[@"source_total"]);
    if (total > 0) {
      const uint64_t received = std::min(parse_u64_obj(dict[@"source_received"]), total);
      if (received != arrived) {
        arrived = received;
        deadline = monotonic_ms() + kStalledMs;
      }
      const int percent = static_cast<int>(received * 100 / total);
      if (percent != shown) {
        if (shown < 0) homePromise = dd_start_home_progress(dlTask, total);
        shown = percent;
        const double fraction = static_cast<double>(received) / static_cast<double>(total);
        dd_show_download_progress(bid, fraction);
        [homePromise setPercentComplete:std::min(fraction, 0.99)];
      }
    }
    usleep(200000);
  }
}

// Rewrite the package's download properties to a new URL.  With no chunk hashes the
// daemon-served file gets the same "no hash_array" shape the existing Configurator path
// already uses; the original hashes cannot describe the new (decrypted) bytes.
static BOOL dd_rewrite_package_asset(id pkg, id pprops, NSString* urlStr, uint64_t fileSize,
                                     uint64_t uncompressedSize, NSArray* chunkHashes, uint32_t chunkSize,
                                     NSData* sinf, uint64_t itemId, NSString* bid) {
  NSURL* newURL = urlStr.length ? [NSURL URLWithString:urlStr] : nil;
  if (!newURL || ![pprops isKindOfClass:[NSDictionary class]]) return NO;
  NSMutableDictionary* mut = [pprops isKindOfClass:[NSMutableDictionary class]]
      ? (NSMutableDictionary*)pprops : [(NSDictionary*)pprops mutableCopy];
  uint64_t oldDisk = parse_u64_obj(mut[@"disk_usage"]);
  uint64_t need = 0;
  if (fileSize > 0) {
    uint64_t est = fileSize + (fileSize / 2ULL);
    need = (uncompressedSize > est) ? uncompressedSize : est;
  }
  uint64_t newDisk = (need > oldDisk) ? need : oldDisk;

  mut[@"package_url"] = newURL;
  [mut removeObjectForKey:@"dp_info"];
  [mut removeObjectForKey:@"clear_hash_array"];
  [mut removeObjectForKey:@"data_promise_id"];
  [mut removeObjectForKey:@"variant_id"];
  [mut removeObjectForKey:@"bytes_offset"];
  [mut removeObjectForKey:@"bytes_remaining"];
  [mut removeObjectForKey:@"delta_algorithm"];
  mut[@"compression"] = @0;
  mut[@"streaming_zip"] = @0;
  if (fileSize > 0) mut[@"bytes_total"] = @(fileSize);
  else [mut removeObjectForKey:@"bytes_total"];
  if (newDisk > 0) mut[@"disk_usage"] = @(newDisk);
  if (chunkHashes.count > 0 && chunkSize > 0) {
    mut[@"hash_array"] = chunkHashes;
    mut[@"hash_size"] = @(chunkSize);
    mut[@"hash_type"] = @1;
  } else {
    [mut removeObjectForKey:@"hash_array"];
    [mut removeObjectForKey:@"hash_size"];
    [mut removeObjectForKey:@"hash_type"];
  }
  if (sinf.length > 0) {
    mut[@"sinf"] = sinf;
    dd_cache_sinf(itemId, bid, sinf);
  }
  if (mut != pprops) {
    Ivar iv = class_getInstanceVariable(object_getClass(pkg), "_propertyValues");
    if (!iv) iv = class_getInstanceVariable(class_getSuperclass(object_getClass(pkg)), "_propertyValues");
    if (iv) object_setIvar(pkg, iv, mut);
  }
  return YES;
}

// When a FairPlay authorization is imported, a CDN/network failure in idroid-fairplayd must not
// silently fall back to installing the still-encrypted App Store IPA (which crashes on launch with
// errno 80). Authorization mismatches keep the original fallback path.
static bool dd_is_abortable_fairplay_error(NSString* err) {
  if (![err isKindOfClass:[NSString class]] || err.length == 0) return false;
  return [err hasPrefix:@"download:"] ||
         [err isEqualToString:@"timeout"] ||
         [err isEqualToString:@"downloaded IPA is empty"] ||
         [err hasPrefix:@"status HTTP "];
}

static void (*orig_app_dl_main)(id, SEL, id) = nullptr;
static __thread int t_in_app_dl = 0;
static NSError* dd_prepare_app_download(id self) {
  NSError* abortError = nil;
  if (g_is_appstored && t_in_app_dl == 0 && self != nil) {
    t_in_app_dl++;
    @autoreleasepool {
      id pkg = get_ivar_obj(self, "_package");
      id inst = get_ivar_obj(self, "_install");
      id pprops = get_ivar_obj(pkg, "_propertyValues");
      id iprops = get_ivar_obj(inst, "_propertyValues");
      uint64_t itemId = 0;
      uint64_t evid = 0;
      uint64_t dsid = 0;
      NSString* bid = nil;
      NSString* sf = nil;
      unsigned long dpLen = 0;
      unsigned long sinfLen = 0;
      uint64_t bytesTotal = 0;
      int streamZip = -1;
      NSString* pkgHost = @"none";
      if ([iprops isKindOfClass:[NSDictionary class]]) {
        NSDictionary* idict = (NSDictionary*)iprops;
        itemId = parse_u64_obj(idict[@"item_id"] ?: idict[@"adam_id"]);
        evid = parse_u64_obj(idict[@"evid"] ?: idict[@"store_software_version_id"] ?: idict[@"external_version_id"]);
        dsid = parse_u64_obj(idict[@"account_id"] ?: idict[@"dsid"]);
        if ([idict[@"bundle_id"] isKindOfClass:[NSString class]]) bid = idict[@"bundle_id"];
        if ([idict[@"storefront"] isKindOfClass:[NSString class]]) sf = idict[@"storefront"];
      }
      if ([pprops isKindOfClass:[NSDictionary class]]) {
        NSDictionary* pdict = (NSDictionary*)pprops;
        if (evid == 0) evid = parse_u64_obj(pdict[@"evid"]);
        if ([pdict[@"dp_info"] isKindOfClass:[NSData class]]) dpLen = [(NSData*)pdict[@"dp_info"] length];
        if ([pdict[@"sinf"] isKindOfClass:[NSData class]]) sinfLen = [(NSData*)pdict[@"sinf"] length];
        bytesTotal = parse_u64_obj(pdict[@"bytes_total"]);
        if ([pdict[@"streaming_zip"] respondsToSelector:@selector(intValue)]) streamZip = [pdict[@"streaming_zip"] intValue];
        id pu = pdict[@"package_url"];
        if ([pu isKindOfClass:[NSURL class]] && [(NSURL*)pu host]) pkgHost = [(NSURL*)pu host];
        else if ([pu isKindOfClass:[NSString class]]) {
          NSURL* parsed = [NSURL URLWithString:(NSString*)pu];
          if (parsed.host) pkgHost = parsed.host;
        }
      }
      logf("AppInstallDownloadTask main item=%llu evid=%llu bundle=%s dp=%lu sinf=%lu bytes=%llu szip=%d host=%s",
           static_cast<unsigned long long>(itemId), static_cast<unsigned long long>(evid),
           bid.UTF8String ?: "nil", dpLen, sinfLen,
           static_cast<unsigned long long>(bytesTotal), streamZip, pkgHost.UTF8String ?: "none");

      if (itemId > 0 && [pprops isKindOfClass:[NSDictionary class]]) {
        NSDictionary* pdict = (NSDictionary*)pprops;
        PlaintextAsset asset;
        bool haveAsset = false;
        bool isLoopback = false;
        if (dpLen > 0) {
          haveAsset = dd_fetch_plaintext_ipa(itemId, evid, dsid, sf, asset) && asset.url.length > 0;
        } else {
          id pu = pdict[@"package_url"];
          NSString* us = nil;
          if ([pu isKindOfClass:[NSURL class]]) us = [(NSURL*)pu absoluteString];
          else if ([pu isKindOfClass:[NSString class]]) us = (NSString*)pu;
          if (us.length > 0) {
            NSURL* parsedPU = [NSURL URLWithString:us];
            NSString* puHost = parsedPU.host.lowercaseString;
            isLoopback = [puHost isEqualToString:@"127.0.0.1"] ||
                         [puHost isEqualToString:@"localhost"] ||
                         [puHost isEqualToString:@"::1"];
            asset.url = us;
            asset.fileSize = bytesTotal;
            if ([pdict[@"sinf"] isKindOfClass:[NSData class]]) asset.sinf = (NSData*)pdict[@"sinf"];
            asset.uncompressedSize = parse_u64_obj(pdict[@"uncompressedSize"] ?: pdict[@"uncompressed_size"]);
            asset.src = "StoreURL";
            haveAsset = true;
          }
        }

        bool fairplayDone = false;
        if (haveAsset && !isLoopback && dd_fairplay_available()) {
          NSArray<NSData*>* sinfsToSend = nil;
          if (asset.sinfs.count > 0) {
            sinfsToSend = asset.sinfs;
          } else {
            NSArray<NSData*>* cached = dd_load_sinfs(itemId, bid);
            if (asset.sinf.length > 0) {
              if (cached.count > 0 && [cached[0] isEqualToData:asset.sinf]) sinfsToSend = cached;
              else sinfsToSend = @[asset.sinf];
            } else if (cached.count > 0) {
              sinfsToSend = cached;
            } else {
              NSData* single = dd_load_sinf(itemId, bid);
              if (single.length > 0) sinfsToSend = @[single];
            }
          }
          NSString* localURL = nil;
          NSString* fpErr = nil;
          uint64_t newSize = 0;
          bool verified = false, passthrough = false;
          if (dd_fairplay_prepare_asset(self, asset.url, sinfsToSend, itemId, bid,
                                        &localURL, &newSize, &verified, &passthrough, &fpErr)) {
            if (dd_rewrite_package_asset(pkg, pprops, localURL, newSize, asset.uncompressedSize,
                                         nil, 0, asset.sinf, itemId, bid)) {
              fairplayDone = true;
              logf("FairPlay asset OK item=%llu bytes=%llu sinfs=%lu verified=%d passthrough=%d",
                   static_cast<unsigned long long>(itemId),
                   static_cast<unsigned long long>(newSize),
                   static_cast<unsigned long>(sinfsToSend.count),
                   verified ? 1 : 0, passthrough ? 1 : 0);
            }
          } else if (dd_is_abortable_fairplay_error(fpErr)) {
            objc_setAssociatedObject(self, &kHomePromiseKey, nil, OBJC_ASSOCIATION_RETAIN);
            logf("FairPlay asset download failed item=%llu (%s); aborting install instead of installing encrypted IPA",
                 static_cast<unsigned long long>(itemId), fpErr.UTF8String ?: "?");
            NSInteger code = [fpErr isEqualToString:@"timeout"]
                ? NSURLErrorTimedOut : NSURLErrorNetworkConnectionLost;
            abortError = [NSError errorWithDomain:NSURLErrorDomain
                                             code:code
                                         userInfo:@{
                                           NSLocalizedDescriptionKey: [NSString stringWithFormat:
                                               @"iAuth FairPlay download failed (%@)", fpErr ?: @"unknown"]
                                         }];
          } else {
            logf("FairPlay asset unavailable item=%llu (%s); keeping the original download path",
                 static_cast<unsigned long long>(itemId), fpErr.UTF8String ?: "none");
          }
        }

        if (!abortError && !fairplayDone && dpLen > 0 && haveAsset) {
          if (dd_rewrite_package_asset(pkg, pprops, asset.url, asset.fileSize, asset.uncompressedSize,
                                       asset.chunkHashes, asset.chunkSize, asset.sinf, itemId, bid)) {
            logf("PlaintextIPA rewrite OK src=%s item=%llu bytes=%llu chunks=%lu sinf=%lu host=%s",
                 asset.src, static_cast<unsigned long long>(itemId),
                 static_cast<unsigned long long>(asset.fileSize),
                 static_cast<unsigned long>(asset.chunkHashes.count),
                 static_cast<unsigned long>(asset.sinf.length),
                 [NSURL URLWithString:asset.url].host.UTF8String ?: "none");
          }
        }
      }
    }
    t_in_app_dl--;
  }
  return abortError;
}

// appstored starts and installs every app on one operation queue that runs a single task at a time.
// Waiting there for idroid-fairplayd would hold up apps that are ready, so the queue gets an extra
// slot for each waiting download, and the download itself starts in the regular one.
static void dd_add_waiting_download(NSOperationQueue* queue, NSInteger change) {
  if (!queue) return;
  static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
  struct QueueSlots {
    NSInteger waiting = 0;
    NSInteger regular = 1;
  };
  static std::unordered_map<uintptr_t, QueueSlots> slotsByQueue;
  const uintptr_t key = reinterpret_cast<uintptr_t>((__bridge const void*)queue);
  pthread_mutex_lock(&mu);
  auto& st = slotsByQueue[key];
  if (st.waiting == 0 && change > 0) {
    st.regular = std::max<NSInteger>(1, queue.maxConcurrentOperationCount);
  }
  st.waiting = std::max<NSInteger>(0, st.waiting + change);
  queue.maxConcurrentOperationCount = st.regular + st.waiting;
  if (st.waiting == 0) slotsByQueue.erase(key);
  pthread_mutex_unlock(&mu);
}

static void hook_app_dl_main(id self, SEL _cmd, id handler) {
  if (!orig_app_dl_main) return;
  NSOperationQueue* queue = NSOperationQueue.currentQueue;
  if (!g_is_appstored || !self || !handler || !queue || queue == NSOperationQueue.mainQueue ||
      queue.maxConcurrentOperationCount < 1) {
    NSError* abortError = dd_prepare_app_download(self);
    if (abortError && handler) {
      dd_unmute_local_transfer(self);
      void (^finish)(NSError*) = [handler copy];
      finish(abortError);
      return;
    }
    if (handler) {
      void (^finish)(NSError*) = [handler copy];
      orig_app_dl_main(self, _cmd, ^(NSError* error) {
        dd_unmute_local_transfer(self);
        finish(error);
      });
    } else {
      orig_app_dl_main(self, _cmd, handler);
      dd_unmute_local_transfer(self);
    }
    return;
  }
  static dispatch_semaphore_t preparing = nil;
  static dispatch_once_t once;
  dispatch_once(&once, ^{ preparing = dispatch_semaphore_create(kMaxPreparing); });

  void (^finish)(NSError*) = [handler copy];
  dd_add_waiting_download(queue, 1);
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_UTILITY, 0), ^{
    dispatch_semaphore_wait(preparing, DISPATCH_TIME_FOREVER);
    NSError* abortError = dd_prepare_app_download(self);
    dispatch_semaphore_signal(preparing);

    auto started = std::make_shared<std::atomic<bool>>(false);
    auto finished = std::make_shared<std::atomic<bool>>(false);
    void (^download)() = ^{
      if (started->exchange(true, std::memory_order_acq_rel)) return;
      if (abortError) {
        if (!finished->exchange(true, std::memory_order_acq_rel)) {
          dd_unmute_local_transfer(self);
          dd_add_waiting_download(queue, -1);
          finish(abortError);
        }
        return;
      }
      dispatch_semaphore_t done = dispatch_semaphore_create(0);
      orig_app_dl_main(self, _cmd, ^(NSError* error) {
        if (!finished->exchange(true, std::memory_order_acq_rel)) {
          dd_unmute_local_transfer(self);
          dd_add_waiting_download(queue, -1);
          finish(error);
          dispatch_semaphore_signal(done);
        }
      });
      dispatch_semaphore_wait(done, DISPATCH_TIME_FOREVER);
    };
    NSBlockOperation* turn = [NSBlockOperation blockOperationWithBlock:^{
      download();
    }];
    if ([self isKindOfClass:[NSOperation class]]) {
      turn.queuePriority = ((NSOperation*)self).queuePriority;
      turn.qualityOfService = ((NSOperation*)self).qualityOfService;
    }
    // Cancelled before its turn: the task still has to finish.
    turn.completionBlock = ^{
      download();
    };
    [queue addOperation:turn];
  });
}

static void (*orig_app_inst_main)(id, SEL) = nullptr;
static void hook_app_inst_main(id self, SEL _cmd) {
  if (g_is_appstored && self != nil) {
    @autoreleasepool {
      id pkg = get_ivar_obj(self, "_package");
      id inst = get_ivar_obj(self, "_install");
      id pprops = get_ivar_obj(pkg, "_propertyValues");
      id iprops = get_ivar_obj(inst, "_propertyValues");
      uint64_t itemId = 0;
      NSString* bid = nil;
      if ([iprops isKindOfClass:[NSDictionary class]]) {
        NSDictionary* idict = (NSDictionary*)iprops;
        itemId = parse_u64_obj(idict[@"item_id"] ?: idict[@"adam_id"]);
        if ([idict[@"bundle_id"] isKindOfClass:[NSString class]]) bid = idict[@"bundle_id"];
      }
      NSString* fpAssetId = dd_fairplay_pop_asset(itemId, bid);
      if (fpAssetId.length > 0) {
        NSString* idCopy = [fpAssetId copy];
        dispatch_async(dispatch_get_global_queue(QOS_CLASS_UTILITY, 0), ^{
          dd_fairplay_remove_asset_id(idCopy);
        });
      }
      NSData* cachedSinf = dd_load_sinf(itemId, bid);
      if (cachedSinf.length > 0 && [pprops isKindOfClass:[NSDictionary class]]) {
        NSMutableDictionary* mut = [pprops isKindOfClass:[NSMutableDictionary class]]
            ? (NSMutableDictionary*)pprops : [(NSDictionary*)pprops mutableCopy];
        mut[@"sinf"] = cachedSinf;
        [mut removeObjectForKey:@"dp_info"];
        if (mut != pprops) {
          Ivar iv = class_getInstanceVariable(object_getClass(pkg), "_propertyValues");
          if (!iv) iv = class_getInstanceVariable(class_getSuperclass(object_getClass(pkg)), "_propertyValues");
          if (iv) object_setIvar(pkg, iv, mut);
        }
        logf("AppInstallInstallTask injected rewritten SINF item=%llu bundle=%s sinf=%lu",
             static_cast<unsigned long long>(itemId), bid.UTF8String ?: "nil",
             static_cast<unsigned long>(cachedSinf.length));
      } else {
        logf("AppInstallInstallTask main item=%llu bundle=%s",
             static_cast<unsigned long long>(itemId), bid.UTF8String ?: "nil");
      }
    }
  }
  if (orig_app_inst_main) orig_app_inst_main(self, _cmd);
}

// --- installd FairPlay-decrypted binary verification support ---
// After idroid-fairplayd decrypts an App Store IPA (setting cryptid=0 and verifying
// pre-encryption CodeDirectory hashes), the main CodeDirectory page hashes still
// reference the pre-decrypt ciphertext so libmis rejects the binary with 0xe8008019.
// Only for exact Mach-O SHA-256 digests freshly registered by idroid-fairplayd
// (/v1/fairplay/verified), extract the binary's own untouched LC_CODE_SIGNATURE
// metadata (SigningID, TeamID, Entitlements, CdHash, leaf certificate) so installd
// completes installation with the app's genuine Apple entitlements intact.

static NSString* fp_resolve_macho_path_for_url(NSURL* url, NSString* __autoreleasing* outBundleId) {
  if (outBundleId) *outBundleId = nil;
  if (![url isKindOfClass:[NSURL class]] || !url.isFileURL || !url.path.length) return nil;
  NSString* path = url.path;
  BOOL isDir = NO;
  if (![[NSFileManager defaultManager] fileExistsAtPath:path isDirectory:&isDir]) return nil;
  if (!isDir) return path;
  NSDictionary* info = [NSDictionary dictionaryWithContentsOfFile:
      [path stringByAppendingPathComponent:@"Info.plist"]];
  if (![info isKindOfClass:[NSDictionary class]]) return nil;
  if (outBundleId && [info[@"CFBundleIdentifier"] isKindOfClass:[NSString class]]) {
    *outBundleId = info[@"CFBundleIdentifier"];
  }
  NSString* exec = [info[@"CFBundleExecutable"] isKindOfClass:[NSString class]]
      ? info[@"CFBundleExecutable"] : nil;
  if (!exec.length || [exec containsString:@"/"] || [exec isEqualToString:@".."]) return nil;
  return [path stringByAppendingPathComponent:exec];
}

static bool fp_sha256_file_hex(NSString* path, char outHex[65]) {
  if (!path.length) return false;
  int fd = open(path.fileSystemRepresentation, O_RDONLY | O_CLOEXEC);
  if (fd < 0) return false;
  CC_SHA256_CTX ctx;
  CC_SHA256_Init(&ctx);
  uint8_t buf[65536];
  for (;;) {
    ssize_t n = read(fd, buf, sizeof(buf));
    if (n < 0 && errno == EINTR) continue;
    if (n < 0) { close(fd); return false; }
    if (n == 0) break;
    CC_SHA256_Update(&ctx, buf, static_cast<CC_LONG>(n));
  }
  close(fd);
  uint8_t dig[CC_SHA256_DIGEST_LENGTH];
  CC_SHA256_Final(dig, &ctx);
  static const char kHex[] = "0123456789abcdef";
  for (size_t i = 0; i < CC_SHA256_DIGEST_LENGTH; ++i) {
    outHex[i * 2] = kHex[dig[i] >> 4];
    outHex[i * 2 + 1] = kHex[dig[i] & 0x0f];
  }
  outHex[64] = '\0';
  return true;
}

static bool fp_query_verified_binary(const char* sha256Hex) {
  if (!sha256Hex || strlen(sha256Hex) != 64) return false;
  char reqPath[128];
  snprintf(reqPath, sizeof(reqPath), "/v1/fairplay/verified?sha256=%s", sha256Hex);
  int st = 0;
  std::vector<uint8_t> resp;
  if (!local_http_port(kFairplayPort, "GET", reqPath, nullptr, nullptr, 0, &st, resp) ||
      st != 200 || resp.empty()) {
    return false;
  }
  NSData* d = [NSData dataWithBytes:resp.data() length:resp.size()];
  id obj = [NSJSONSerialization JSONObjectWithData:d options:0 error:nil];
  return [obj isKindOfClass:[NSDictionary class]] && [((NSDictionary*)obj)[@"verified"] boolValue];
}

static inline uint32_t fp_be32(const uint8_t* p) {
  return (static_cast<uint32_t>(p[0]) << 24) | (static_cast<uint32_t>(p[1]) << 16) |
         (static_cast<uint32_t>(p[2]) << 8) | static_cast<uint32_t>(p[3]);
}

static NSString* fp_read_cstr_bounded(const uint8_t* base, size_t len, size_t off) {
  if (off >= len) return nil;
  size_t maxLen = len - off;
  const void* nul = memchr(base + off, 0, maxLen);
  if (!nul) return nil;
  size_t slen = static_cast<const uint8_t*>(nul) - (base + off);
  if (slen == 0) return nil;
  return [[NSString alloc] initWithBytes:base + off length:slen encoding:NSUTF8StringEncoding];
}

static NSData* fp_extract_leaf_cert_der(const uint8_t* cms, size_t cmsLen) {
  NSData* fallback = nil;
  for (size_t k = 0; k + 4 < cmsLen; ++k) {
    if (cms[k] != 0x30 || cms[k + 1] != 0x82) continue;
    size_t bodyLen = (static_cast<size_t>(cms[k + 2]) << 8) | cms[k + 3];
    size_t total = 4 + bodyLen;
    if (total < 64 || k + total > cmsLen) continue;
    NSData* cand = [NSData dataWithBytes:cms + k length:total];
    SecCertificateRef cert = SecCertificateCreateWithData(NULL, (__bridge CFDataRef)cand);
    if (!cert) continue;
    CFStringRef subj = SecCertificateCopySubjectSummary(cert);
    NSString* s = subj ? (__bridge NSString*)subj : @"";
    bool isAppStoreLeaf = [s isEqualToString:@"Apple iPhone OS Application Signing"];
    bool isCA = [s containsString:@"Root CA"] || [s containsString:@"Certification Authority"];
    if (!fallback) fallback = cand;
    if (isAppStoreLeaf) {
      if (subj) CFRelease(subj);
      CFRelease(cert);
      return cand;
    }
    if (!isCA && fallback == cand) {
      // keep first non-CA cert as preferred fallback
    } else if (!isCA && fallback) {
      // prefer non-CA over earlier CA if any
      fallback = cand;
    }
    if (subj) CFRelease(subj);
    CFRelease(cert);
    k += total - 1;
  }
  return fallback;
}

static NSDictionary* fp_extract_mis_info_from_macho(NSString* execPath, NSString* bundleIdFallback) {
  NSData* bin = [NSData dataWithContentsOfFile:execPath options:NSDataReadingMappedIfSafe error:nil];
  if (bin.length < sizeof(struct mach_header_64)) return nil;
  const uint8_t* base = static_cast<const uint8_t*>(bin.bytes);
  size_t totalLen = bin.length;

  uint64_t sliceOff = 0;
  uint64_t sliceSize = totalLen;
  uint32_t magic = 0;
  memcpy(&magic, base, sizeof(magic));
  if (magic == FAT_CIGAM || magic == FAT_MAGIC) {
    uint32_t nfat = fp_be32(base + 4);
    if (8ULL + static_cast<uint64_t>(nfat) * sizeof(struct fat_arch) > totalLen) return nil;
    bool picked = false;
    for (uint32_t i = 0; i < nfat; ++i) {
      const struct fat_arch* fa = reinterpret_cast<const struct fat_arch*>(base + 8 + i * sizeof(struct fat_arch));
      uint32_t ct = OSSwapBigToHostInt32(fa->cputype);
      uint32_t off = OSSwapBigToHostInt32(fa->offset);
      uint32_t sz = OSSwapBigToHostInt32(fa->size);
      if (static_cast<uint64_t>(off) + sz > totalLen) continue;
      if (!picked || ct == CPU_TYPE_ARM64) {
        sliceOff = off;
        sliceSize = sz;
        picked = true;
        if (ct == CPU_TYPE_ARM64) break;
      }
    }
    if (!picked) return nil;
  } else if (magic == FAT_CIGAM_64 || magic == FAT_MAGIC_64) {
    uint32_t nfat = fp_be32(base + 4);
    if (8ULL + static_cast<uint64_t>(nfat) * sizeof(struct fat_arch_64) > totalLen) return nil;
    bool picked = false;
    for (uint32_t i = 0; i < nfat; ++i) {
      const struct fat_arch_64* fa =
          reinterpret_cast<const struct fat_arch_64*>(base + 8 + i * sizeof(struct fat_arch_64));
      uint32_t ct = OSSwapBigToHostInt32(fa->cputype);
      uint64_t off = OSSwapBigToHostInt64(fa->offset);
      uint64_t sz = OSSwapBigToHostInt64(fa->size);
      if (off > totalLen || sz > totalLen - off) continue;
      if (!picked || ct == CPU_TYPE_ARM64) {
        sliceOff = off;
        sliceSize = sz;
        picked = true;
        if (ct == CPU_TYPE_ARM64) break;
      }
    }
    if (!picked) return nil;
  }

  if (sliceOff > totalLen || sliceSize < sizeof(struct mach_header_64) || sliceSize > totalLen - sliceOff) {
    return nil;
  }
  const uint8_t* sp = base + sliceOff;
  const struct mach_header_64* mh = reinterpret_cast<const struct mach_header_64*>(sp);
  if (mh->magic != MH_MAGIC_64) return nil;
  if (sizeof(struct mach_header_64) + mh->sizeofcmds > sliceSize) return nil;

  uint32_t sigOff = 0, sigSize = 0;
  size_t lcPos = sizeof(struct mach_header_64);
  for (uint32_t i = 0; i < mh->ncmds; ++i) {
    if (lcPos + sizeof(struct load_command) > sizeof(struct mach_header_64) + mh->sizeofcmds) break;
    const struct load_command* lc = reinterpret_cast<const struct load_command*>(sp + lcPos);
    if (lc->cmdsize < sizeof(struct load_command) ||
        lcPos + lc->cmdsize > sizeof(struct mach_header_64) + mh->sizeofcmds) {
      break;
    }
    if (lc->cmd == LC_CODE_SIGNATURE && lc->cmdsize >= sizeof(struct linkedit_data_command)) {
      const struct linkedit_data_command* ld = reinterpret_cast<const struct linkedit_data_command*>(lc);
      sigOff = ld->dataoff;
      sigSize = ld->datasize;
      break;
    }
    lcPos += lc->cmdsize;
  }
  if (!sigOff || sigSize < 12 || static_cast<uint64_t>(sigOff) + sigSize > sliceSize) return nil;

  const uint8_t* sb = sp + sigOff;
  if (fp_be32(sb) != 0xfade0cc0u) return nil;  // CSMAGIC_EMBEDDED_SIGNATURE
  uint32_t sbLen = fp_be32(sb + 4);
  uint32_t count = fp_be32(sb + 8);
  if (sbLen < 12 || sbLen > sigSize || count > (sbLen - 12) / 8) return nil;

  NSString* signingId = nil;
  NSString* teamId = nil;
  uint32_t sigVersion = 0;
  NSData* cdHash = nil;
  uint8_t bestHashType = 0;
  NSDictionary* entitlements = nil;
  NSData* leafCert = nil;

  for (uint32_t i = 0; i < count; ++i) {
    uint32_t btype = fp_be32(sb + 12 + i * 8);
    uint32_t boff = fp_be32(sb + 16 + i * 8);
    if (boff + 8 > sbLen) continue;
    uint32_t bmagic = fp_be32(sb + boff);
    uint32_t blen = fp_be32(sb + boff + 4);
    if (blen < 8 || boff + blen > sbLen) continue;
    const uint8_t* blob = sb + boff;

    if (bmagic == 0xfade0c02u && blen >= 44) {  // CSMAGIC_CODEDIRECTORY
      uint32_t ver = fp_be32(blob + 8);
      uint32_t identOff = fp_be32(blob + 20);
      uint8_t hashType = blob[37];
      // Prefer SHA-256 CodeDirectory over SHA-1 if both exist.
      bool prefer = (!cdHash) || (hashType >= 2 && bestHashType < 2);
      if (prefer) {
        bestHashType = hashType;
        sigVersion = ver;
        NSString* ident = fp_read_cstr_bounded(blob, blen, identOff);
        if (ident.length) signingId = ident;
        if (ver >= 0x20200 && blen >= 52) {
          uint32_t teamOff = fp_be32(blob + 48);
          if (teamOff > 0) {
            NSString* t = fp_read_cstr_bounded(blob, blen, teamOff);
            if (t.length) teamId = t;
          }
        }
        if (hashType == 1) {
          uint8_t d1[CC_SHA1_DIGEST_LENGTH];
          CC_SHA1(blob, static_cast<CC_LONG>(blen), d1);
          cdHash = [NSData dataWithBytes:d1 length:sizeof(d1)];
        } else {
          uint8_t d2[CC_SHA256_DIGEST_LENGTH];
          CC_SHA256(blob, static_cast<CC_LONG>(blen), d2);
          cdHash = [NSData dataWithBytes:d2 length:20];
        }
      }
    } else if (bmagic == 0xfade7171u && blen > 8) {  // CSMAGIC_EMBEDDED_ENTITLEMENTS
      NSData* xml = [NSData dataWithBytes:blob + 8 length:blen - 8];
      id pl = [NSPropertyListSerialization propertyListWithData:xml options:0 format:NULL error:nil];
      if ([pl isKindOfClass:[NSDictionary class]]) entitlements = (NSDictionary*)pl;
    } else if ((btype == 0x10000u || bmagic == 0xfade0b01u) && blen > 8 && !leafCert) {
      leafCert = fp_extract_leaf_cert_der(blob + 8, blen - 8);
    }
  }

  if (!signingId.length) signingId = bundleIdFallback;
  if (!teamId.length && entitlements) {
    id ti = entitlements[@"com.apple.developer.team-identifier"];
    if ([ti isKindOfClass:[NSString class]] && [(NSString*)ti length] > 0) {
      teamId = (NSString*)ti;
    } else if ([entitlements[@"application-identifier"] isKindOfClass:[NSString class]]) {
      NSString* ai = entitlements[@"application-identifier"];
      NSRange dot = [ai rangeOfString:@"."];
      if (dot.location != NSNotFound && dot.location > 0) teamId = [ai substringToIndex:dot.location];
    }
  }
  if (!signingId.length || !leafCert.length || !cdHash.length) return nil;

  NSMutableDictionary* info = [NSMutableDictionary dictionary];
  info[@"SignerType"] = @(4);  // MISSignerTypeAppStore -> MICodeSignerTypeAppStore
  info[@"ValidatedByProfile"] = @NO;
  info[@"ValidatedByUniversalProfile"] = @NO;
  info[@"ValidatedByLocalProfile"] = @NO;
  info[@"IsNativeForPlatform"] = @YES;
  info[@"SigningID"] = signingId;
  info[@"SignerCertificate"] = leafCert;
  info[@"CdHash"] = cdHash;
  if (sigVersion > 0) info[@"SignatureVersion"] = @(sigVersion);
  if (teamId.length > 0) info[@"TeamID"] = teamId;
  if (entitlements.count > 0) info[@"Entitlements"] = entitlements;
  return info;
}

static id (*orig_mi_validate_sig)(id, SEL, NSURL*, NSDictionary*, NSError* __autoreleasing*) = nullptr;
static id hook_mi_validate_sig(id self, SEL _cmd, NSURL* url, NSDictionary* options,
                               NSError* __autoreleasing* errorOut) {
  NSError* origErr = nil;
  id res = orig_mi_validate_sig ? orig_mi_validate_sig(self, _cmd, url, options, &origErr) : nil;
  if (res != nil) {
    if (errorOut) *errorOut = origErr;
    return res;
  }
  if (g_is_installd && url != nil) {
    @autoreleasepool {
      NSString* bundleId = nil;
      NSString* execPath = fp_resolve_macho_path_for_url(url, &bundleId);
      char shaHex[65] = "";
      if (execPath.length && fp_sha256_file_hex(execPath, shaHex) && fp_query_verified_binary(shaHex)) {
        NSDictionary* synth = fp_extract_mis_info_from_macho(execPath, bundleId);
        if (synth) {
          logf("installd FairPlay verified fallback name=%s id=%s team=%s ent=%lu cert=%lu",
               url.lastPathComponent.UTF8String ?: "?",
               [synth[@"SigningID"] UTF8String] ?: "?",
               [synth[@"TeamID"] isKindOfClass:[NSString class]] ? [synth[@"TeamID"] UTF8String] : "none",
               static_cast<unsigned long>([synth[@"Entitlements"] isKindOfClass:[NSDictionary class]]
                                              ? [(NSDictionary*)synth[@"Entitlements"] count] : 0),
               static_cast<unsigned long>([synth[@"SignerCertificate"] length]));
          if (errorOut) *errorOut = nil;
          return synth;
        }
        logf("installd FairPlay verified binary failed LC_CODE_SIGNATURE parse name=%s",
             url.lastPathComponent.UTF8String ?: "?");
      }
    }
  }
  if (errorOut) *errorOut = origErr;
  return nil;
}

static NSString* cookie_names_only(NSString* hdr) {
  if (![hdr isKindOfClass:[NSString class]] || hdr.length == 0) return @"none";
  NSMutableArray<NSString*>* names = [NSMutableArray array];
  for (NSString* part in [hdr componentsSeparatedByString:@";"]) {
    NSString* trimmed = [part stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceAndNewlineCharacterSet]];
    NSRange eq = [trimmed rangeOfString:@"="];
    NSString* nm = (eq.location != NSNotFound) ? [trimmed substringToIndex:eq.location] : trimmed;
    if (nm.length > 0) [names addObject:nm];
  }
  return names.count > 0 ? [names componentsJoinedByString:@","] : @"none";
}

static NSString* set_cookie_names_only(NSHTTPURLResponse* hr) {
  if (!hr) return @"none";
  NSArray<NSHTTPCookie*>* cks = [NSHTTPCookie cookiesWithResponseHeaderFields:hr.allHeaderFields forURL:hr.URL];
  if (cks.count == 0) return @"none";
  NSMutableArray<NSString*>* names = [NSMutableArray arrayWithCapacity:cks.count];
  for (NSHTTPCookie* c in cks) {
    if (c.name.length > 0) [names addObject:[NSString stringWithFormat:@"%@(%lu)", c.name, static_cast<unsigned long>(c.value.length)]];
  }
  return names.count > 0 ? [names componentsJoinedByString:@","] : @"none";
}

static BOOL (*orig_ams_set_sec_tok)(id, SEL, id, id, NSError* __autoreleasing*) = nullptr;
static BOOL hook_ams_set_sec_tok(id self, SEL _cmd, id tok, id acct, NSError* __autoreleasing* err) {
  NSError* localErr = nil;
  BOOL ok = orig_ams_set_sec_tok ? orig_ams_set_sec_tok(self, _cmd, tok, acct, &localErr) : NO;
  if (err) *err = localErr;
  unsigned long tlen = [tok isKindOfClass:[NSString class]] ? static_cast<unsigned long>([(NSString*)tok length]) : 0UL;
  logf("AMSSecureToken SET tok_len=%lu ok=%d err=%s:%ld",
       tlen, ok ? 1 : 0,
       localErr ? (localErr.domain.UTF8String ?: "?") : "nil",
       localErr ? static_cast<long>(localErr.code) : 0L);
  return ok;
}

static id (*orig_ams_get_sec_tok)(id, SEL, id) = nullptr;
static id hook_ams_get_sec_tok(id self, SEL _cmd, id acct) {
  id tok = orig_ams_get_sec_tok ? orig_ams_get_sec_tok(self, _cmd, acct) : nil;
  static std::atomic<uint32_t> s_get_cnt{0};
  uint32_t c = s_get_cnt.fetch_add(1, std::memory_order_relaxed) + 1;
  if (c <= 15 || (c % 25) == 0) {
    unsigned long tlen = [tok isKindOfClass:[NSString class]] ? static_cast<unsigned long>([(NSString*)tok length]) : 0UL;
    logf("AMSSecureToken GET #%u -> len=%lu", c, tlen);
  }
  return tok;
}

static void (*orig_sess_create)(id, SEL, id, unsigned long long, id, id, id) = nullptr;
static void hook_sess_create(id self, SEL _cmd, id req, unsigned long long sp,
                             id activity, id h1, id h2) {
  NSData* cfgAuthBody = extract_configurator_auth_payload(req);
  id effReq = rewrite_store_request(req);
  if (g_is_appstored) dd_capture_request(effReq);
  NSURL* u = [effReq respondsToSelector:@selector(URL)]
      ? ((NSURL* (*)(id, SEL))objc_msgSend)(effReq, @selector(URL))
      : nil;
  NSString* us = u.absoluteString;
  NSString* host = u.host.lowercaseString;
  NSString* path = u.path ?: @"/";
  bool want_api_tok = (us != nil && [us containsString:@"apiToken"]);
  bool want_store_trace = host_wants_store_trace(host) &&
                          ![host hasPrefix:@"bag."] &&
                          ![host hasPrefix:@"init."] &&
                          ![path containsString:@"/bag."];
  if (want_store_trace && [effReq isKindOfClass:[NSURLRequest class]]) {
    NSURLRequest* ur = (NSURLRequest*)effReq;
    NSString* ct = [ur valueForHTTPHeaderField:@"Content-Type"] ?: @"none";
    NSString* ua = [ur valueForHTTPHeaderField:@"User-Agent"] ?: @"none";
    NSString* sigHdr = [ur valueForHTTPHeaderField:@"X-Apple-ActionSignature"];
    NSString* ckNames = cookie_names_only([ur valueForHTTPHeaderField:@"Cookie"]);
    NSString* hkeys = join_key_names(ur.allHTTPHeaderFields);
    NSString* bkeys = @"none";
    NSString* bguid = @"none";
    NSString* bpp = @"none";
    const char* bkb = "none";
    NSData* bd = ur.HTTPBody;
    if (bd.length > 0 && bd.length < 262144) {
      id parsed = [NSJSONSerialization JSONObjectWithData:bd options:0 error:nil];
      if (![parsed isKindOfClass:[NSDictionary class]]) {
        parsed = [NSPropertyListSerialization propertyListWithData:bd options:0 format:NULL error:nil];
      }
      if ([parsed isKindOfClass:[NSDictionary class]]) {
        NSDictionary* pd = (NSDictionary*)parsed;
        bkeys = join_key_names(pd);
        if ([pd[@"guid"] isKindOfClass:[NSString class]]) bguid = pd[@"guid"];
        if ([pd[@"pricingParameters"] isKindOfClass:[NSString class]]) bpp = pd[@"pricingParameters"];
        if ([pd[@"kbsync"] isKindOfClass:[NSData class]]) bkb = "data";
        else if ([pd[@"kbsync"] isKindOfClass:[NSString class]]) bkb = "str";
      }
    }
    logf("StoreReq %s %s%s ct=%s sig=%lu guid=%s pp=%s kb=%s ck=[%s] ua=%.80s hkeys=[%s] body=%lu bkeys=[%s]",
         ur.HTTPMethod.UTF8String ?: "?", host.UTF8String ?: "?", path.UTF8String ?: "/",
         ct.UTF8String ?: "none", static_cast<unsigned long>(sigHdr.length),
         bguid.UTF8String ?: "none", bpp.UTF8String ?: "none", bkb,
         ckNames.UTF8String ?: "none",
         ua.UTF8String ?: "none", hkeys.UTF8String ?: "none",
         static_cast<unsigned long>(bd.length), bkeys.UTF8String ?: "none");
  }
  if ((want_api_tok || want_store_trace || cfgAuthBody != nil) && h2 != nil) {
    void (^origDone)(id, id) = [(void (^)(id, id))h2 copy];
    NSString* hostCopy = [host copy];
    NSString* pathCopy = [path copy];
    NSData* cfgAuthCopy = [cfgAuthBody copy];
    void (^wrapped)(id, id) = ^(id result, id error) {
      if (g_is_appstored && result) {
        id taskObj = [result respondsToSelector:sel_registerName("task")]
            ? ((id (*)(id, SEL))objc_msgSend)(result, sel_registerName("task")) : nil;
        NSDictionary* synth = taskObj
            ? objc_getAssociatedObject(taskObj, &kSynthBuyAssocKey) : nil;
        if (!synth) synth = objc_getAssociatedObject(result, &kSynthBuyAssocKey);
        if ([synth isKindOfClass:[NSDictionary class]]) {
          apply_synth_buy_to_result(result, synth);
          error = nil;
        }
      }
      if (want_api_tok && result && [result respondsToSelector:sel_registerName("data")]) {
        NSData* d = ((NSData* (*)(id, SEL))objc_msgSend)(result, sel_registerName("data"));
        capture_api_token(d);
      }
      if (want_store_trace) {
        long httpSt = 0;
        NSString* actHdr = nil;
        unsigned long actDataLen = 0;
        NSString* retryAfter = nil;
        NSString* rct = nil;
        NSString* setCk = @"none";
        if (result && [result respondsToSelector:sel_registerName("response")]) {
          id r = ((id (*)(id, SEL))objc_msgSend)(result, sel_registerName("response"));
          if ([r isKindOfClass:[NSHTTPURLResponse class]]) {
            NSHTTPURLResponse* hr = (NSHTTPURLResponse*)r;
            httpSt = static_cast<long>(hr.statusCode);
            actHdr = [hr valueForHTTPHeaderField:@"X-Apple-Action"];
            NSString* ad = [hr valueForHTTPHeaderField:@"X-Apple-Action-Data"];
            if ([ad isKindOfClass:[NSString class]]) actDataLen = static_cast<unsigned long>(ad.length);
            retryAfter = [hr valueForHTTPHeaderField:@"Retry-After"];
            rct = [hr valueForHTTPHeaderField:@"Content-Type"];
            setCk = set_cookie_names_only(hr);
          }
        }
        long failType = 0;
        long statusNum = -9999;
        long errNum = 0;
        int hasAcct = 0;
        int hasTok = 0;
        int clrTok = -1;
        int hasDialog = 0;
        int itemCnt = 0;
        unsigned long dpLen = 0;
        NSString* custMsg = nil;
        NSString* errKey = nil;
        NSString* dlgTitle = nil;
        NSString* pkeys = @"none";
        unsigned long dlen = 0;
        if (result && [result respondsToSelector:sel_registerName("data")]) {
          NSData* d = ((NSData* (*)(id, SEL))objc_msgSend)(result, sel_registerName("data"));
          if ([d isKindOfClass:[NSData class]]) {
            dlen = static_cast<unsigned long>(d.length);
            if (d.length > 0 && d.length < 524288) {
              id pl = [NSPropertyListSerialization propertyListWithData:d options:0 format:NULL error:nil];
              if (![pl isKindOfClass:[NSDictionary class]]) {
                pl = [NSJSONSerialization JSONObjectWithData:d options:0 error:nil];
              }
              if ([pl isKindOfClass:[NSDictionary class]]) {
                NSDictionary* pd = (NSDictionary*)pl;
                pkeys = join_key_names(pd);
                id ft = pd[@"failureType"];
                if ([ft respondsToSelector:@selector(integerValue)]) failType = [ft integerValue];
                id st = pd[@"status"];
                if ([st respondsToSelector:@selector(integerValue)]) statusNum = [st integerValue];
                id en = pd[@"errorNumber"];
                if ([en respondsToSelector:@selector(integerValue)]) errNum = [en integerValue];
                if ([pd[@"errorMessageKey"] isKindOfClass:[NSString class]]) errKey = pd[@"errorMessageKey"];
                hasAcct = (pd[@"accountInfo"] != nil || pd[@"dsPersonId"] != nil) ? 1 : 0;
                hasTok = (pd[@"passwordToken"] != nil) ? 1 : 0;
                if (pd[@"clearToken"] != nil) {
                  clrTok = [pd[@"clearToken"] respondsToSelector:@selector(boolValue)] ? ([pd[@"clearToken"] boolValue] ? 1 : 0) : 2;
                }
                if ([pd[@"dialog"] isKindOfClass:[NSDictionary class]]) {
                  hasDialog = 1;
                  NSDictionary* dd = (NSDictionary*)pd[@"dialog"];
                  id dt = dd[@"explanation"] ?: dd[@"message"] ?: dd[@"title"];
                  if ([dt isKindOfClass:[NSString class]]) dlgTitle = (NSString*)dt;
                }
                if ([pd[@"customerMessage"] isKindOfClass:[NSString class]]) custMsg = pd[@"customerMessage"];
                NSArray* list = [pd[@"songList"] isKindOfClass:[NSArray class]] ? pd[@"songList"]
                              : ([pd[@"items"] isKindOfClass:[NSArray class]] ? pd[@"items"] : nil);
                if (list) {
                  itemCnt = static_cast<int>(list.count);
                  if (list.count > 0 && [list[0] isKindOfClass:[NSDictionary class]]) {
                    NSDictionary* it0 = (NSDictionary*)list[0];
                    id dp = it0[@"dpInfo"] ?: it0[@"dp-info"];
                    if ([dp isKindOfClass:[NSData class]]) dpLen = [(NSData*)dp length];
                    else if ([dp isKindOfClass:[NSString class]]) dpLen = [(NSString*)dp length];
                  }
                }
              }
            }
          }
        }
        long errCode = 0;
        long errHttp = 0;
        NSString* errDom = @"nil";
        NSString* errDesc = @"nil";
        if ([error isKindOfClass:[NSError class]]) {
          NSError* e = (NSError*)error;
          errDom = e.domain ?: @"nil";
          errCode = static_cast<long>(e.code);
          NSDictionary* ui = e.userInfo;
          id sc = ui[@"AMSStatusCode"];
          if ([sc respondsToSelector:@selector(integerValue)]) errHttp = [sc integerValue];
          id ed = ui[@"AMSDescription"] ?: ui[@"NSLocalizedFailureReason"] ?: e.localizedDescription;
          if ([ed isKindOfClass:[NSString class]]) errDesc = (NSString*)ed;
        }
        logf("StoreResp host=%s path=%s http=%ld bytes=%lu ct=%s setck=[%s] keys=[%s] fail=%ld st=%ld errNo=%ld errKey=%s acct=%d tok=%d clr=%d items=%d dp=%lu dlg=%d act=%s(len=%lu) ra=%s msg=%s dlgTxt=%s err=%s:%ld(http=%ld,%s)",
             hostCopy.UTF8String ?: "?", pathCopy.UTF8String ?: "/", httpSt, dlen,
             rct ? rct.UTF8String : "none", setCk.UTF8String ?: "none", pkeys.UTF8String ?: "none",
             failType, statusNum, errNum, errKey ? errKey.UTF8String : "none",
             hasAcct, hasTok, clrTok, itemCnt, dpLen, hasDialog,
             actHdr ? actHdr.UTF8String : "none", actDataLen,
             retryAfter ? retryAfter.UTF8String : "none",
             custMsg ? custMsg.UTF8String : "none",
             dlgTitle ? without_buy_account_name(dlgTitle).UTF8String : "none",
             errDom.UTF8String ?: "nil", errCode, errHttp, errDesc.UTF8String ?: "nil");
      }
      if (cfgAuthCopy.length > 0 && store_auth_was_throttled(error)) {
        // The Configurator channel signs in elsewhere and may still be open. appstored waits for this
        // session (wait_for_configurator_session) to finish the purchase that asked for the password.
        logf("StoreAuth throttled: starting the Configurator session with this sign-in");
        schedule_configurator_bootstrap(cfgAuthCopy, nil);
      }
      if (cfgAuthCopy.length > 0 && !error && result &&
          [result respondsToSelector:@selector(response)] &&
          [result respondsToSelector:@selector(data)]) {
        id r = ((id (*)(id, SEL))objc_msgSend)(result, sel_registerName("response"));
        NSData* d = ((NSData* (*)(id, SEL))objc_msgSend)(result, sel_registerName("data"));
        long st = [r isKindOfClass:[NSHTTPURLResponse class]]
            ? static_cast<long>([(NSHTTPURLResponse*)r statusCode]) : 0;
        if (st == 200 && [d isKindOfClass:[NSData class]] && d.length > 0 && d.length < 262144) {
          id pl = [NSPropertyListSerialization propertyListWithData:d options:0 format:NULL error:nil];
          if ([pl isKindOfClass:[NSDictionary class]] && ((NSDictionary*)pl)[@"passwordToken"] != nil) {
            id dsObj = ((NSDictionary*)pl)[@"dsPersonId"];
            NSString* dsidStr = [dsObj isKindOfClass:[NSString class]] ? (NSString*)dsObj
                              : ([dsObj isKindOfClass:[NSNumber class]] ? [(NSNumber*)dsObj stringValue] : nil);
            schedule_configurator_bootstrap(cfgAuthCopy, dsidStr);
          }
        }
      }
      origDone(result, error);
    };
    if (orig_sess_create) orig_sess_create(self, _cmd, effReq, sp, activity, h1, wrapped);
    return;
  }
  if (orig_sess_create) orig_sess_create(self, _cmd, effReq, sp, activity, h1, h2);
}

// Observe AMSAuthenticateTask result/error in store procs (zero PII)
static id (*orig_ams_auth_perform)(id, SEL) = nullptr;
static id hook_ams_auth_perform(id self, SEL _cmd) {
  id p = orig_ams_auth_perform ? orig_ams_auth_perform(self, _cmd) : nil;
  if (g_is_store_proc && p && [p respondsToSelector:sel_registerName("addFinishBlock:")]) {
    void (^obs)(id, id) = ^(id res, id err) {
      if ([err isKindOfClass:[NSError class]]) {
        NSError* e = (NSError*)err;
        id fail = e.userInfo[@"AMSServerErrorCode"] ?: e.userInfo[@"AMSStatusCode"] ?: @"none";
        id desc = e.userInfo[@"AMSDescription"] ?: e.localizedDescription ?: @"nil";
        logf("AMSAuthenticateTask FAIL %s:%ld detail=%s desc=%s",
             e.domain.UTF8String ?: "?", static_cast<long>(e.code),
             [[fail description] UTF8String] ?: "none",
             [desc isKindOfClass:[NSString class]] ? [(NSString*)desc UTF8String] : "nil");
      } else {
        logf("AMSAuthenticateTask OK res=%d", res != nil ? 1 : 0);
      }
    };
    ((void (*)(id, SEL, id))objc_msgSend)(p, sel_registerName("addFinishBlock:"), obs);
  }
  return p;
}

// Fix Placeholder.mill iconArtwork URLs in AppStore amp-api responses
static int fix_icons_walk(id obj, int depth) {
  if (!obj || depth >= 32) return 0;
  int changed = 0;
  if ([obj isKindOfClass:[NSDictionary class]]) {
    static NSString* const iconKeys[4] = {@"iconArtwork", @"customIconArtwork", @"circularIconArtwork", @"ovalIconArtwork"};
    static NSString* const artKeys[4] = {@"artwork", @"customArtwork", @"circularArtwork", @"ovalArtwork"};
    NSDictionary* dict = (NSDictionary*)obj;
    for (int i = 0; i < 4; ++i) {
      id ia = dict[iconKeys[i]];
      id aw = dict[artKeys[i]];
      if ([ia isKindOfClass:[NSMutableDictionary class]] && [aw isKindOfClass:[NSDictionary class]]) {
        id iau = ((NSDictionary*)ia)[@"url"];
        id awu = ((NSDictionary*)aw)[@"url"];
        if ([iau isKindOfClass:[NSString class]] && [awu isKindOfClass:[NSString class]] &&
            [(NSString*)iau containsString:@"Placeholder.mill"] &&
            ![(NSString*)awu containsString:@"Placeholder.mill"]) {
          ((NSMutableDictionary*)ia)[@"url"] = awu;
          changed++;
        }
      }
    }
    for (id val in dict.allValues) changed += fix_icons_walk(val, depth + 1);
  } else if ([obj isKindOfClass:[NSArray class]]) {
    for (id item in (NSArray*)obj) changed += fix_icons_walk(item, depth + 1);
  }
  return changed;
}

static id (*orig_result_data)(id, SEL) = nullptr;
static id hook_result_data(id self, SEL _cmd) {
  if (g_is_appstored && self) {
    NSDictionary* synth = objc_getAssociatedObject(self, &kSynthBuyAssocKey);
    if (!synth && [self respondsToSelector:sel_registerName("task")]) {
      id taskObj = ((id (*)(id, SEL))objc_msgSend)(self, sel_registerName("task"));
      if (taskObj) synth = objc_getAssociatedObject(taskObj, &kSynthBuyAssocKey);
    }
    if ([synth isKindOfClass:[NSDictionary class]] && [synth[@"data"] isKindOfClass:[NSData class]]) {
      return synth[@"data"];
    }
  }
  if (!orig_result_data) return nil;
  NSData* data = orig_result_data(self, _cmd);
  if (!g_is_appstore || !data) return data;
  static char kIconCacheKey;
  id cached = objc_getAssociatedObject(self, &kIconCacheKey);
  if (cached) return cached == (id)kCFBooleanFalse ? data : cached;
  id resp = [self respondsToSelector:@selector(response)] ? ((id (*)(id, SEL))objc_msgSend)(self, @selector(response)) : nil;
  NSURL* u = [resp respondsToSelector:@selector(URL)] ? ((NSURL* (*)(id, SEL))objc_msgSend)(resp, @selector(URL)) : nil;
  NSString* us = u.absoluteString;
  NSData* patched = nil;
  if (us && [us containsString:@"amp-api"] && data.length >= 16 && data.length <= 4 * 1024 * 1024 &&
      memmem(data.bytes, data.length, "Placeholder.mill", 16) != nullptr) {
    id root = [NSJSONSerialization JSONObjectWithData:data options:NSJSONReadingMutableContainers error:nil];
    if (root && fix_icons_walk(root, 0) > 0) {
      patched = [NSJSONSerialization dataWithJSONObject:root options:0 error:nil];
    }
  }
  objc_setAssociatedObject(self, &kIconCacheKey, patched ? (id)patched : (id)kCFBooleanFalse, OBJC_ASSOCIATION_RETAIN);
  return patched ?: data;
}

static id (*orig_result_object)(id, SEL) = nullptr;
static id hook_result_object(id self, SEL _cmd) {
  if (g_is_appstored && self) {
    NSDictionary* synth = objc_getAssociatedObject(self, &kSynthBuyAssocKey);
    if (!synth && [self respondsToSelector:sel_registerName("task")]) {
      id taskObj = ((id (*)(id, SEL))objc_msgSend)(self, sel_registerName("task"));
      if (taskObj) synth = objc_getAssociatedObject(taskObj, &kSynthBuyAssocKey);
    }
    if ([synth isKindOfClass:[NSDictionary class]] && synth[@"obj"] != nil) {
      return synth[@"obj"];
    }
  }
  return orig_result_object ? orig_result_object(self, _cmd) : nil;
}

// Disable AppSSO and HTTP/3 on amp-api / mzstatic in store procs
static void apply_store_request_flags(id req, NSURL* url) {
  if (!req) return;
  SEL ssoSel = sel_registerName("set_preventsAppSSO:");
  if ([req respondsToSelector:ssoSel]) ((void (*)(id, SEL, BOOL))objc_msgSend)(req, ssoSel, YES);
  NSString* host = url.host;
  if (host && ([host containsString:@"amp-api"] || [host containsString:@"mzstatic.com"])) {
    SEL h3Sel = sel_registerName("setAssumesHTTP3Capable:");
    if ([req respondsToSelector:h3Sel]) ((void (*)(id, SEL, BOOL))objc_msgSend)(req, h3Sel, NO);
  }
}

typedef id (*mreq_init_fn_t)(__attribute__((ns_consumed)) id, SEL, NSURL*, NSURLRequestCachePolicy, NSTimeInterval)
    __attribute__((ns_returns_retained));
static mreq_init_fn_t orig_mreq_initURL = nullptr;
__attribute__((ns_returns_retained))
static id hook_mreq_initURL(__attribute__((ns_consumed)) id self, SEL _cmd, NSURL* url,
                            NSURLRequestCachePolicy policy, NSTimeInterval timeout) {
  id r = orig_mreq_initURL ? orig_mreq_initURL(self, _cmd, url, policy, timeout) : nil;
  apply_store_request_flags(r, url);
  return r;
}

static void (*orig_mreq_setURL)(id, SEL, NSURL*) = nullptr;
static void hook_mreq_setURL(id self, SEL _cmd, NSURL* url) {
  if (orig_mreq_setURL) orig_mreq_setURL(self, _cmd, url);
  apply_store_request_flags(self, url);
}

// accountsd: ensure iTunes Store account type exists
static id (*orig_acd_moc)(id, SEL) = nullptr;
static id hook_acd_moc(id self, SEL _cmd) {
  static std::atomic<int> ran{0};
  id ctx = orig_acd_moc ? orig_acd_moc(self, _cmd) : nil;
  if (ran.exchange(1, std::memory_order_acq_rel) == 0) {
    Class initCls = objc_getClass("ACDDatabaseInitializer");
    if (initCls) {
      id allocObj = ((objc_alloc_fn_t)objc_msgSend)((id)initCls, sel_registerName("alloc"));
      id initr = allocObj ? ((objc_init1_fn_t)objc_msgSend)(
          allocObj, sel_registerName("initWithDatabaseConnection:"), self) : nil;
      if (initr) {
        ((void (*)(id, SEL))objc_msgSend)(initr, sel_registerName("_addiTunesStoreAccountType"));
        NSError* err = nil;
        BOOL ok = ((BOOL (*)(id, SEL, NSError* __autoreleasing*))objc_msgSend)(
            self, sel_registerName("saveWithError:"), &err);
        logf("accountsd: _addiTunesStoreAccountType saved=%d err=%s",
             ok ? 1 : 0, err ? err.localizedDescription.UTF8String : "none");
      }
    }
  }
  return ctx;
}

// Storefront fallback getters (only when orig returns nil!)
static id (*orig_ams_storefront)(id, SEL) = nullptr;
static id hook_ams_storefront(id self, SEL _cmd) {
  id was = orig_ams_storefront ? orig_ams_storefront(self, _cmd) : nil;
  return was ?: g_storefront;
}

static id (*orig_ams_storefront_media)(id, SEL, id) = nullptr;
static id hook_ams_storefront_media(id self, SEL _cmd, id mediaType) {
  id was = orig_ams_storefront_media ? orig_ams_storefront_media(self, _cmd, mediaType) : nil;
  return was ?: g_storefront;
}

static id (*orig_cached_storefront)(id, SEL) = nullptr;
static id hook_cached_storefront(id self, SEL _cmd) {
  id was = orig_cached_storefront ? orig_cached_storefront(self, _cmd) : nil;
  return was ?: g_storefront;
}

static id (*orig_bag_storefront_fixed)(id, SEL, id) = nullptr;
static id hook_bag_storefront_fixed(id self, SEL _cmd, id mediaType) {
  id was = orig_bag_storefront_fixed ? orig_bag_storefront_fixed(self, _cmd, mediaType) : nil;
  return was ?: g_storefront;
}

static id (*orig_bag_storefront_active)(id, SEL, id) = nullptr;
static id hook_bag_storefront_active(id self, SEL _cmd, id mediaType) {
  id was = orig_bag_storefront_active ? orig_bag_storefront_active(self, _cmd, mediaType) : nil;
  return was ?: g_storefront;
}

// Local iTunes account & cookie deadlock guards
static id acct_continue_block(id self, SEL, id block) {
  if (block) ((void (^)(id, id))block)(self, nil);
  Class pCls = objc_getClass("AMSPromise");
  return pCls ? ((id (*)(id, SEL, id))objc_msgSend)((id)pCls, sel_registerName("promiseWithResult:"), nil) : nil;
}

static void teach_account_promise() {
  static std::atomic<int> done{0};
  if (done.exchange(1, std::memory_order_acq_rel) != 0) return;
  Class cls = objc_getClass("ACAccount");
  if (!cls) return;
  if (!class_getInstanceMethod(cls, sel_registerName("continueWithBlock:"))) {
    class_addMethod(cls, sel_registerName("continueWithBlock:"), (IMP)acct_continue_block, "@@:@?");
  }
  if (!class_getInstanceMethod(cls, sel_registerName("thenWithBlock:"))) {
    class_addMethod(cls, sel_registerName("thenWithBlock:"), (IMP)acct_continue_block, "@@:@?");
  }
}

// On iOS 27, -[ACAccountStore ams_localiTunesAccount] calls this method internally;
// force updateStorefront=NO and pass through to orig to avoid infinite recursion!
static id (*orig_acct_for_media)(id, SEL, id, BOOL) = nullptr;
static id hook_acct_for_media(id self, SEL _cmd, id mediaType, BOOL) {
  teach_account_promise();
  return orig_acct_for_media ? orig_acct_for_media(self, _cmd, mediaType, NO) : nil;
}

static id (*orig_update_sf)(id, SEL, id) = nullptr;
static id hook_update_sf(id self, SEL _cmd, id account) {
  Class bpCls = objc_getClass("AMSBinaryPromise");
  if (bpCls) return ((id (*)(id, SEL))objc_msgSend)((id)bpCls, sel_registerName("promiseWithSuccess"));
  return orig_update_sf ? orig_update_sf(self, _cmd, account) : nil;
}

static void (*orig_add_cookies4)(id, SEL, id, id, id, BOOL) = nullptr;
static void hook_add_cookies4(id self, SEL _cmd, id account, id client, id bag, BOOL cleanup) {
  if (!account) return;
  SEL localSel = sel_registerName("ams_isLocalAccount");
  if ([account respondsToSelector:localSel] && ((BOOL (*)(id, SEL))objc_msgSend)(account, localSel)) {
    return;
  }
  if (orig_add_cookies4) orig_add_cookies4(self, _cmd, account, client, bag, cleanup);
}

// AMS Reverse Push disable (PROPER TYPES: NSInteger=2 and AMSPromise<AMSBoolean*>!)
static NSInteger hook_ams_reverse_push_enabled(id, SEL) { return 2; }

static id (*orig_ams_should_enable_rp)(id, SEL, id) = nullptr;
static id hook_ams_should_enable_rp(id self, SEL _cmd, id task) {
  Class promiseCls = objc_getClass("AMSPromise");
  Class boolCls = objc_getClass("AMSBoolean");
  if (promiseCls && boolCls) {
    id noObj = ((id (*)(id, SEL, BOOL))objc_msgSend)((id)boolCls, sel_registerName("booleanWithBool:"), NO);
    id p = noObj ? ((id (*)(id, SEL, id))objc_msgSend)((id)promiseCls, sel_registerName("promiseWithResult:"), noObj) : nil;
    if (p) return p;
  }
  return orig_ams_should_enable_rp ? orig_ams_should_enable_rp(self, _cmd, task) : nil;
}

static BOOL hook_return_no(id, SEL) { return NO; }

// ISAMSBagShim absinthe-requests fallback
static NSArray* absinthe_array() {
  static NSArray* arr = nil;
  static dispatch_once_t once;
  dispatch_once(&once, ^{
    NSData* d = [NSData dataWithBytes:kAbsintheRequestsJSON length:strlen(kAbsintheRequestsJSON)];
    id obj = [NSJSONSerialization JSONObjectWithData:d options:0 error:nil];
    if ([obj isKindOfClass:[NSArray class]]) arr = (NSArray*)obj;
  });
  return arr;
}

static id (*orig_shim_arrayForKey)(id, SEL, id) = nullptr;
static id hook_shim_arrayForKey(id self, SEL _cmd, id key) {
  id r = orig_shim_arrayForKey ? orig_shim_arrayForKey(self, _cmd, key) : nil;
  if (!r && [key isKindOfClass:[NSString class]] && [(NSString*)key isEqualToString:@"absinthe-requests"]) {
    return absinthe_array();
  }
  return r;
}

static id (*orig_shim_bagVal)(id, SEL, id, NSInteger) = nullptr;
static id hook_shim_bagVal(id self, SEL _cmd, id key, NSInteger valType) {
  id r = orig_shim_bagVal ? orig_shim_bagVal(self, _cmd, key, valType) : nil;
  if (!r && [key isKindOfClass:[NSString class]] && [(NSString*)key isEqualToString:@"absinthe-requests"]) {
    return absinthe_array();
  }
  return r;
}

// FairPlay guard hooks (since fairplayd.H2 is disabled on iDroid)
// Return "dt:1" to match our SAP-200 (SapPlatform::macos = dt:1) and mz_at0/X-Token session binding!
// (buyProduct itself is rewritten to MacAppStore/3.0 ... (dt:1) so MZBuy returns plaintext dp=0 IPAs!)
static id hook_fp_devtype_dt1(id, SEL) { return @"dt:1"; }

// Persistent 12-hex hardware6 Store GUID (matches MacAppStore dt:1 + kbsync(hardware6) + buyProduct!)
static pthread_mutex_t g_sguid_mu = PTHREAD_MUTEX_INITIALIZER;
static NSString* g_cached_store_guid = nil;

static NSString* get_cached_store_guid() {
  pthread_mutex_lock(&g_sguid_mu);
  NSString* cached = g_cached_store_guid;
  pthread_mutex_unlock(&g_sguid_mu);
  if (cached.length == 12) return cached;

  NSString* found = nil;
  int st = 0;
  std::vector<uint8_t> body;
  if (local_http("GET", "/health", nullptr, nullptr, 0, &st, body) && st == 200 && !body.empty()) {
    id obj = [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:body.data() length:body.size()]
                                             options:0 error:nil];
    if ([obj isKindOfClass:[NSDictionary class]]) {
      id sg = ((NSDictionary*)obj)[@"store_guid"];
      if ([sg isKindOfClass:[NSString class]] && [(NSString*)sg length] == 12) found = [(NSString*)sg uppercaseString];
    }
  }
  if (!found) {
    NSData* d = [NSData dataWithContentsOfFile:@(idroid_jbpath("/var/db/idroid-auth/identity.json"))];
    if (d.length > 0) {
      id obj = [NSJSONSerialization JSONObjectWithData:d options:0 error:nil];
      if ([obj isKindOfClass:[NSDictionary class]]) {
        id sg = ((NSDictionary*)obj)[@"store_guid"];
        if ([sg isKindOfClass:[NSString class]] && [(NSString*)sg length] == 12) found = [(NSString*)sg uppercaseString];
      }
    }
  }
  if (found.length == 12) {
    pthread_mutex_lock(&g_sguid_mu);
    g_cached_store_guid = [found copy];
    pthread_mutex_unlock(&g_sguid_mu);
    static std::atomic<int> s_logged{0};
    if (s_logged.exchange(1, std::memory_order_relaxed) == 0) {
      logf("Store GUID aligned -> %s (12-hex hardware6)", found.UTF8String ?: "?");
    }
    return found;
  }
  return nil;
}

static id (*orig_ams_device_guid)(id, SEL) = nullptr;
static id hook_ams_device_guid(id self, SEL _cmd) {
  NSString* g = get_cached_store_guid();
  if (g.length == 12) return g;
  return orig_ams_device_guid ? orig_ams_device_guid(self, _cmd) : nil;
}

static id (*orig_ams_unique_dev_id)(id, SEL) = nullptr;
static id hook_ams_unique_dev_id(id self, SEL _cmd) {
  NSString* g = get_cached_store_guid();
  if (g.length == 12) return g;
  return orig_ams_unique_dev_id ? orig_ams_unique_dev_id(self, _cmd) : nil;
}

static id (*orig_ss_unique_dev_id)(id, SEL) = nullptr;
static id hook_ss_unique_dev_id(id self, SEL _cmd) {
  NSString* g = get_cached_store_guid();
  if (g.length == 12) return g;
  return orig_ss_unique_dev_id ? orig_ss_unique_dev_id(self, _cmd) : nil;
}

static unsigned int hook_fp_ctx_unavailable(id, SEL, NSError* __autoreleasing* error) {
  if (error) {
    *error = [NSError errorWithDomain:@"AMSErrorDomain" code:505
                             userInfo:@{NSLocalizedDescriptionKey: @"FairPlay unavailable"}];
  }
  return 0u;
}

static BOOL hook_kb_import_div(id, SEL, id, NSError* __autoreleasing* error) {
  if (error) {
    *error = [NSError errorWithDomain:@"AMSErrorDomain" code:505
                             userInfo:@{NSLocalizedDescriptionKey: @"FairPlay diversity bag unavailable"}];
  }
  return NO;
}

static id hook_ss_fp_devtype(id, SEL) { return @"dt:1"; }
static void hook_ssv_sub_enum(id, SEL, id) {}
static id hook_ssv_sub_status(id, SEL, unsigned long long) { return nil; }
static BOOL hook_ssv_sub_fail1(id, SEL, NSError* __autoreleasing* error) {
  if (error) *error = [NSError errorWithDomain:@"SSVFairPlayErrorDomain" code:-1 userInfo:nil];
  return NO;
}
static BOOL hook_ssv_sub_fail2(id, SEL, id, NSError* __autoreleasing* error) {
  if (error) *error = [NSError errorWithDomain:@"SSVFairPlayErrorDomain" code:-1 userInfo:nil];
  return NO;
}
static BOOL hook_ssv_sub_fail3(id, SEL, id, id, NSError* __autoreleasing* error) {
  if (error) *error = [NSError errorWithDomain:@"SSVFairPlayErrorDomain" code:-1 userInfo:nil];
  return NO;
}
static BOOL hook_ssv_sub_genbag(id, SEL, unsigned long long, unsigned int, id,
                                NSData* __autoreleasing* outBag, NSError* __autoreleasing* error) {
  if (outBag) *outBag = nil;
  if (error) *error = [NSError errorWithDomain:@"SSVFairPlayErrorDomain" code:-1 userInfo:nil];
  return NO;
}

__attribute__((ns_returns_retained))
static id hook_ssv_sap_ctx_init(__attribute__((ns_consumed)) id, SEL, NSInteger) {
  return nil;
}

typedef id (*xpc_init_mach_fn_t)(__attribute__((ns_consumed)) id, SEL, id, NSUInteger)
    __attribute__((ns_returns_retained));
static xpc_init_mach_fn_t orig_fp_xpc_init_mach = nullptr;

__attribute__((ns_returns_retained))
static id hook_fp_xpc_init_mach(__attribute__((ns_consumed)) id self, SEL _cmd,
                                id serviceName, NSUInteger options) {
  const char* svc = [serviceName isKindOfClass:[NSString class]] ? [(NSString*)serviceName UTF8String] : nullptr;
  if (svc && (strncmp(svc, "com.apple.fairplayd", 19) == 0 || strncmp(svc, "com.apple.fpsd", 14) == 0)) {
    Class listenerCls = objc_getClass("NSXPCListener");
    SEL s_anon = sel_registerName("anonymousListener");
    SEL s_ep = sel_registerName("endpoint");
    SEL s_init_ep = sel_registerName("initWithListenerEndpoint:");
    SEL s_inv = sel_registerName("invalidate");
    if (listenerCls && [(id)listenerCls respondsToSelector:s_anon] && [self respondsToSelector:s_init_ep]) {
      id listener = ((id (*)(id, SEL))objc_msgSend)((id)listenerCls, s_anon);
      id ep = (listener && [listener respondsToSelector:s_ep]) ? ((id (*)(id, SEL))objc_msgSend)(listener, s_ep) : nil;
      if (ep) {
        id conn = ((objc_init1_fn_t)objc_msgSend)(self, s_init_ep, ep);
        if ([listener respondsToSelector:s_inv]) ((void (*)(id, SEL))objc_msgSend)(listener, s_inv);
        if (conn && [conn respondsToSelector:s_inv]) ((void (*)(id, SEL))objc_msgSend)(conn, s_inv);
        return conn;
      }
      if (listener && [listener respondsToSelector:s_inv]) ((void (*)(id, SEL))objc_msgSend)(listener, s_inv);
    }
  }
  return orig_fp_xpc_init_mach ? orig_fp_xpc_init_mach(self, _cmd, serviceName, options) : nil;
}

// Complete Mescal / SAP-200 hooks
static NSData* fetch_mescal_signature(NSData* data) {
  if (![data isKindOfClass:[NSData class]]) return nil;
  int st = 0;
  std::vector<uint8_t> sig;
  if (!local_http("POST", "/v1/mescal-sign", "application/octet-stream", data.bytes, data.length, &st, sig) ||
      st != 200 || sig.empty()) {
    logf("mescal-sign failed status=%d in=%lu", st, static_cast<unsigned long>(data.length));
    return nil;
  }
  static std::atomic<uint32_t> s_cnt{0};
  uint32_t c = s_cnt.fetch_add(1, std::memory_order_relaxed) + 1;
  if (c <= 10 || (c % 50) == 0) {
    logf("mescal-sign #%u in=%lu -> sig=%zu", c, static_cast<unsigned long>(data.length), sig.size());
  }
  return [NSData dataWithBytes:sig.data() length:sig.size()];
}

static id (*orig_mescal_sign_err)(id, SEL, id, id, NSError* __autoreleasing*) = nullptr;
static id hook_mescal_sign_err(id self, SEL _cmd, id data, id bag, NSError* __autoreleasing* error) {
  NSData* sig = fetch_mescal_signature(data);
  if (sig) {
    if (error) *error = nil;
    return sig;
  }
  return orig_mescal_sign_err ? orig_mescal_sign_err(self, _cmd, data, bag, error) : nil;
}

static id (*orig_mescal_sign_bag)(id, SEL, id, id) = nullptr;
static id hook_mescal_sign_bag(id self, SEL _cmd, id data, id bag) {
  Class promiseCls = objc_getClass("AMSPromise");
  if (promiseCls && [data isKindOfClass:[NSData class]]) {
    NSData* sig = fetch_mescal_signature(data);
    if (sig) return ((id (*)(id, SEL, id))objc_msgSend)((id)promiseCls, sel_registerName("promiseWithResult:"), sig);
  }
  return orig_mescal_sign_bag ? orig_mescal_sign_bag(self, _cmd, data, bag) : nil;
}

static id (*orig_mescal_sig_promise)(id, SEL, id, NSInteger, id) = nullptr;
static id hook_mescal_sig_promise(id self, SEL _cmd, id data, NSInteger type, id bag) {
  Class promiseCls = objc_getClass("AMSPromise");
  if (promiseCls && [data isKindOfClass:[NSData class]]) {
    NSData* sig = fetch_mescal_signature(data);
    if (sig) return ((id (*)(id, SEL, id))objc_msgSend)((id)promiseCls, sel_registerName("promiseWithResult:"), sig);
  }
  return orig_mescal_sig_promise ? orig_mescal_sig_promise(self, _cmd, data, type, bag) : nil;
}

static const void* kFpStubKey = &kFpStubKey;

__attribute__((ns_returns_retained))
static id hook_fp_init_type(__attribute__((ns_consumed)) id, SEL, NSInteger, id, NSError* __autoreleasing* error) {
  if (error) *error = nil;
  Class cls = objc_getClass("AMSMescalFairPlay");
  if (!cls) return nil;
  id stub = ((objc_alloc_fn_t)objc_msgSend)((id)cls, sel_registerName("alloc"));
  if (stub) objc_setAssociatedObject(stub, kFpStubKey, @YES, OBJC_ASSOCIATION_RETAIN);
  return stub;
}

static id (*orig_fp_sign_data)(id, SEL, id, NSError* __autoreleasing*) = nullptr;
static id hook_fp_sign_data(id self, SEL _cmd, id data, NSError* __autoreleasing* error) {
  NSData* sig = fetch_mescal_signature(data);
  if (sig) {
    if (error) *error = nil;
    return sig;
  }
  return orig_fp_sign_data ? orig_fp_sign_data(self, _cmd, data, error) : nil;
}

static id (*orig_fp_exchange_data)(id, SEL, id, NSError* __autoreleasing*) = nullptr;
static id hook_fp_exchange_data(id self, SEL _cmd, id data, NSError* __autoreleasing* error) {
  if (objc_getAssociatedObject(self, kFpStubKey)) {
    if (error) *error = [NSError errorWithDomain:@"AMSErrorDomain" code:204 userInfo:nil];
    return nil;
  }
  return orig_fp_exchange_data ? orig_fp_exchange_data(self, _cmd, data, error) : nil;
}

static BOOL hook_fp_is_complete(id, SEL) { return YES; }

static BOOL (*orig_fp_verify_sig)(id, SEL, id, id, NSError* __autoreleasing*) = nullptr;
static BOOL hook_fp_verify_sig(id self, SEL _cmd, id sig, id data, NSError* __autoreleasing* error) {
  if (objc_getAssociatedObject(self, kFpStubKey)) {
    if (error) *error = nil;
    return YES;
  }
  return orig_fp_verify_sig ? orig_fp_verify_sig(self, _cmd, sig, data, error) : NO;
}

static BOOL (*orig_fp_verify_prime)(id, SEL, id, NSError* __autoreleasing*) = nullptr;
static BOOL hook_fp_verify_prime(id self, SEL _cmd, id sig, NSError* __autoreleasing* error) {
  if (objc_getAssociatedObject(self, kFpStubKey)) {
    if (error) *error = nil;
    return YES;
  }
  return orig_fp_verify_prime ? orig_fp_verify_prime(self, _cmd, sig, error) : NO;
}

// SSVFairPlaySAPSession
static id (*orig_ssv_sig_err)(id, SEL, id, NSError* __autoreleasing*) = nullptr;
static id hook_ssv_sig_err(id self, SEL _cmd, id data, NSError* __autoreleasing* error) {
  NSData* sig = fetch_mescal_signature(data);
  if (sig) {
    if (error) *error = nil;
    return sig;
  }
  return orig_ssv_sig_err ? orig_ssv_sig_err(self, _cmd, data, error) : nil;
}

static id (*orig_ssv_isig_err)(id, SEL, id, NSError* __autoreleasing*) = nullptr;
static id hook_ssv_isig_err(id self, SEL _cmd, id data, NSError* __autoreleasing* error) {
  NSData* sig = fetch_mescal_signature(data);
  if (sig) {
    if (error) *error = nil;
    return sig;
  }
  return orig_ssv_isig_err ? orig_ssv_isig_err(self, _cmd, data, error) : nil;
}

static void (*orig_ssv_sign_comp)(id, SEL, id, void (^)(NSData*, NSError*)) = nullptr;
static void hook_ssv_sign_comp(id self, SEL _cmd, id data, void (^completion)(NSData*, NSError*)) {
  if (completion && data) {
    void (^cb)(NSData*, NSError*) = [completion copy];
    NSData* copy = [data copy];
    dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
      NSData* sig = fetch_mescal_signature(copy);
      cb(sig, nil);
    });
    return;
  }
  if (orig_ssv_sign_comp) orig_ssv_sign_comp(self, _cmd, data, completion);
}

static BOOL hook_ssv_primed(id, SEL) { return YES; }

// AMSAnisette & AMSAnisetteProvisionTask (Store AMD type=2 via /store, Store V1 MD type=1 via /md?dsid=N)
static uint64_t account_extract_dsid(id account) {
  if (!account) return 0ULL;
  SEL dsidSel = sel_registerName("ams_DSID");
  if (![account respondsToSelector:dsidSel]) return 0ULL;
  id d = ((id (*)(id, SEL))objc_msgSend)(account, dsidSel);
  return parse_u64_obj(d);
}

static NSDictionary* fetch_store_amd_headers() {
  int st = 0;
  std::vector<uint8_t> body;
  if (!local_http("GET", "/store", nullptr, nullptr, 0, &st, body) || st != 200 || body.empty()) {
    return nil;
  }
  NSData* d = [NSData dataWithBytes:body.data() length:body.size()];
  id obj = [NSJSONSerialization JSONObjectWithData:d options:0 error:nil];
  if (![obj isKindOfClass:[NSDictionary class]]) return nil;
  NSDictionary* dict = (NSDictionary*)obj;
  id otp = dict[@"X-Apple-AMD"];
  id mid = dict[@"X-Apple-AMD-M"];
  if (![otp isKindOfClass:[NSString class]] || [(NSString*)otp length] == 0 ||
      ![mid isKindOfClass:[NSString class]] || [(NSString*)mid length] == 0) {
    return nil;
  }
  return @{@"X-Apple-AMD": otp, @"X-Apple-AMD-M": mid};
}

static NSDictionary* fetch_store_md_headers(uint64_t dsid) {
  if (dsid == 0 || dsid == UINT64_MAX || dsid == (UINT64_MAX - 1)) return @{};
  char path[64];
  snprintf(path, sizeof(path), "/md?dsid=%llu", static_cast<unsigned long long>(dsid));
  int st = 0;
  std::vector<uint8_t> body;
  if (!local_http("GET", path, nullptr, nullptr, 0, &st, body)) return nil;
  if (st == 404) {
    static std::atomic<uint32_t> s_unprov{0};
    if (s_unprov.fetch_add(1, std::memory_order_relaxed) < 5) {
      logf("AMSAnisette type=1 dsid=%llu unprovisioned (404) -> empty dict (await SP)",
           static_cast<unsigned long long>(dsid));
    }
    return @{};
  }
  if (st != 200 || body.empty()) return nil;
  id obj = [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:body.data() length:body.size()]
                                           options:0 error:nil];
  if (![obj isKindOfClass:[NSDictionary class]]) return nil;
  NSDictionary* dict = (NSDictionary*)obj;
  id otp = dict[@"X-Apple-MD"];
  id mid = dict[@"X-Apple-MD-M"];
  if (![otp isKindOfClass:[NSString class]] || [(NSString*)otp length] == 0 ||
      ![mid isKindOfClass:[NSString class]] || [(NSString*)mid length] == 0) {
    return nil;
  }
  return @{@"X-Apple-MD": otp, @"X-Apple-MD-M": mid};
}

static id (*orig_ams_anisette_ihdrs)(id, SEL, id, id, long) = nullptr;
static id hook_ams_anisette_ihdrs(id self, SEL _cmd, id req, id account, long type) {
  if (type == 2L) {
    NSDictionary* hdrs = fetch_store_amd_headers();
    if (hdrs) return hdrs;
  }
  if (type == 1L) {
    uint64_t dsid = account_extract_dsid(account);
    NSDictionary* hdrs = fetch_store_md_headers(dsid);
    if (hdrs) return hdrs;
  }
  return orig_ams_anisette_ihdrs ? orig_ams_anisette_ihdrs(self, _cmd, req, account, type) : nil;
}

static id (*orig_ams_ani_handle_resp)(id, SEL, id, long, id, id) = nullptr;
static id hook_ams_ani_handle_resp(id self, SEL _cmd, id resp, long type, id bag, id account) {
  if ([resp isKindOfClass:[NSHTTPURLResponse class]]) {
    NSHTTPURLResponse* hr = (NSHTTPURLResponse*)resp;
    NSString* act = [hr valueForHTTPHeaderField:@"X-Apple-Action"];
    if (act.length > 0) {
      NSString* ad = [hr valueForHTTPHeaderField:@"X-Apple-Action-Data"];
      logf("AMSAnisette handleResponse type=%ld act=%s data=%lu host=%s",
           type, act.UTF8String ?: "?", static_cast<unsigned long>(ad.length),
           hr.URL.host.UTF8String ?: "?");
    }
  }
  return orig_ams_ani_handle_resp ? orig_ams_ani_handle_resp(self, _cmd, resp, type, bag, account) : nil;
}

static id (*orig_ams_ani_handle_action)(id, SEL, id, id, id, long, id) = nullptr;
static id hook_ams_ani_handle_action(id self, SEL _cmd, id actionName, id actionData, id account, long type, id bag) {
  const char* an = [actionName isKindOfClass:[NSString class]] ? [(NSString*)actionName UTF8String] : "(nil)";
  unsigned long dlen = [actionData isKindOfClass:[NSData class]] ? static_cast<unsigned long>([(NSData*)actionData length]) : 0UL;
  uint64_t dsid = account_extract_dsid(account);
  logf("AMSAnisette _handleActionName=%s type=%ld data=%lu dsid=%llu",
       an ?: "(nil)", type, dlen, static_cast<unsigned long long>(dsid));
  return orig_ams_ani_handle_action
      ? orig_ams_ani_handle_action(self, _cmd, actionName, actionData, account, type, bag)
      : nil;
}

static pthread_mutex_t g_store_erase_mu = PTHREAD_MUTEX_INITIALIZER;
static int64_t g_last_store_erase[4] = {0, 0, 0, 0};

static id trigger_store_erase_or_sync(long type, id account) {
  if (type != 1L && type != 2L) return nil;
  uint64_t dsid = (type == 1L) ? account_extract_dsid(account) : 0ULL;
  if (type == 1L && (dsid == 0 || dsid == UINT64_MAX || dsid == (UINT64_MAX - 1))) return nil;
  int64_t now = static_cast<int64_t>(time(nullptr));
  pthread_mutex_lock(&g_store_erase_mu);
  if (g_last_store_erase[type] > 0 && (now - g_last_store_erase[type]) < 15) {
    pthread_mutex_unlock(&g_store_erase_mu);
    logf("AMSAnisette erase/sync rate-limited (type=%ld dsid=%llu)",
         type, static_cast<unsigned long long>(dsid));
    return nil;
  }
  g_last_store_erase[type] = now;
  pthread_mutex_unlock(&g_store_erase_mu);

  char path[64];
  if (type == 2L) {
    strlcpy(path, "/store/erase", sizeof(path));
  } else {
    snprintf(path, sizeof(path), "/md/erase?dsid=%llu", static_cast<unsigned long long>(dsid));
  }
  int st = 0;
  std::vector<uint8_t> body;
  local_http("POST", path, nullptr, nullptr, 0, &st, body);
  logf("AMSAnisette local erase type=%ld dsid=%llu http=%d",
       type, static_cast<unsigned long long>(dsid), st);
  Class actCls = objc_getClass("AMSURLAction");
  if (st == 200 && actCls) {
    return ((id (*)(id, SEL))objc_msgSend)((id)actCls, sel_registerName("retryAction"));
  }
  return nil;
}

static id (*orig_ams_ani_erase)(id, SEL, long, id) = nullptr;
static id hook_ams_ani_erase(id self, SEL _cmd, long type, id account) {
  if (type == 1L || type == 2L) {
    return trigger_store_erase_or_sync(type, account);
  }
  return orig_ams_ani_erase ? orig_ams_ani_erase(self, _cmd, type, account) : nil;
}

static id (*orig_ams_ani_sync)(id, SEL, id, long, id, id) = nullptr;
static id hook_ams_ani_sync(id self, SEL _cmd, id actionData, long type, id account, id bag) {
  if (type == 1L || type == 2L) {
    return trigger_store_erase_or_sync(type, account);
  }
  return orig_ams_ani_sync ? orig_ams_ani_sync(self, _cmd, actionData, type, account, bag) : nil;
}

static NSData* (*orig_ams_prov_start)(id, SEL, uint32_t*, NSError* __autoreleasing*) = nullptr;
static NSData* hook_ams_prov_start(id self, SEL _cmd, uint32_t* outSid, NSError* __autoreleasing* error) {
  long type = [self respondsToSelector:sel_registerName("type")]
      ? ((long (*)(id, SEL))objc_msgSend)(self, sel_registerName("type")) : 0L;
  id account = [self respondsToSelector:sel_registerName("account")]
      ? ((id (*)(id, SEL))objc_msgSend)(self, sel_registerName("account")) : nil;
  id dataObj = [self respondsToSelector:sel_registerName("data")]
      ? ((id (*)(id, SEL))objc_msgSend)(self, sel_registerName("data")) : nil;
  NSData* spim = [dataObj isKindOfClass:[NSData class]] ? (NSData*)dataObj : nil;
  uint64_t dsid = (type == 1L) ? account_extract_dsid(account) : 0ULL;
  bool relay = (spim.length > 0) &&
               (type == 2L || (type == 1L && dsid != 0 && dsid != UINT64_MAX && dsid != (UINT64_MAX - 1)));
  if (relay) {
    char path[64];
    if (type == 2L) {
      strlcpy(path, "/store/start", sizeof(path));
    } else {
      snprintf(path, sizeof(path), "/md/start?dsid=%llu", static_cast<unsigned long long>(dsid));
    }
    int st = 0;
    std::vector<uint8_t> body;
    if (local_http("POST", path, "application/octet-stream", spim.bytes, spim.length, &st, body) &&
        st == 200 && !body.empty()) {
      id parsed = [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:body.data() length:body.size()]
                                                  options:0 error:nil];
      if ([parsed isKindOfClass:[NSDictionary class]]) {
        uint32_t sid = [((NSDictionary*)parsed)[@"session_id"] unsignedIntValue];
        NSString* cpimB64 = ((NSDictionary*)parsed)[@"cpim"];
        NSData* cpim = [cpimB64 isKindOfClass:[NSString class]]
            ? [[NSData alloc] initWithBase64EncodedString:cpimB64 options:NSDataBase64DecodingIgnoreUnknownCharacters]
            : nil;
        if (sid > 0 && cpim.length > 0) {
          if (outSid) *outSid = sid;
          if (error) *error = nil;
          logf("AMSAnisetteProvisionTask start OK type=%ld dsid=%llu sid=%u spim=%lu -> cpim=%lu",
               type, static_cast<unsigned long long>(dsid), sid,
               static_cast<unsigned long>(spim.length), static_cast<unsigned long>(cpim.length));
          return cpim;
        }
      }
    }
    logf("AMSAnisetteProvisionTask start FAIL type=%ld dsid=%llu http=%d",
         type, static_cast<unsigned long long>(dsid), st);
    if (error) *error = [NSError errorWithDomain:@"AMSErrorDomain" code:307 userInfo:nil];
    return nil;
  }
  return orig_ams_prov_start ? orig_ams_prov_start(self, _cmd, outSid, error) : nil;
}

static BOOL (*orig_ams_prov_finish)(id, SEL, id, uint32_t, NSError* __autoreleasing*) = nullptr;
static BOOL hook_ams_prov_finish(id self, SEL _cmd, id result, uint32_t sid, NSError* __autoreleasing* error) {
  long type = [self respondsToSelector:sel_registerName("type")]
      ? ((long (*)(id, SEL))objc_msgSend)(self, sel_registerName("type")) : 0L;
  id account = [self respondsToSelector:sel_registerName("account")]
      ? ((id (*)(id, SEL))objc_msgSend)(self, sel_registerName("account")) : nil;
  uint64_t dsid = (type == 1L) ? account_extract_dsid(account) : 0ULL;
  bool relay = (sid > 0) &&
               (type == 2L || (type == 1L && dsid != 0 && dsid != UINT64_MAX && dsid != (UINT64_MAX - 1)));
  if (relay) {
    id obj = (result && [result respondsToSelector:sel_registerName("object")])
        ? ((id (*)(id, SEL))objc_msgSend)(result, sel_registerName("object")) : nil;
    NSDictionary* dict = [obj isKindOfClass:[NSDictionary class]] ? (NSDictionary*)obj : nil;
    id si = dict[@"settingInfo"];
    id tk = dict[@"transportKey"];
    id kb = dict[@"keybag"];
    NSData* kbData = [kb isKindOfClass:[NSData class]] ? (NSData*)kb
                   : ([kb isKindOfClass:[NSString class]]
                          ? [[NSData alloc] initWithBase64EncodedString:(NSString*)kb
                                                                options:NSDataBase64DecodingIgnoreUnknownCharacters]
                          : nil);
    if (kbData.length > 0) {
      Class kbCls = objc_getClass("AMSKeybag");
      id kbInst = kbCls ? ((id (*)(id, SEL))objc_msgSend)((id)kbCls, sel_registerName("sharedInstance")) : nil;
      if (kbInst && [kbInst respondsToSelector:sel_registerName("importKeybagWithData:error:")]) {
        NSError* kbErr = nil;
        ((BOOL (*)(id, SEL, id, NSError* __autoreleasing*))objc_msgSend)(
            kbInst, sel_registerName("importKeybagWithData:error:"), kbData, &kbErr);
      }
    }
    NSString* siStr = [si isKindOfClass:[NSString class]] ? (NSString*)si
                    : ([si isKindOfClass:[NSData class]] ? [(NSData*)si base64EncodedStringWithOptions:0] : nil);
    NSString* tkStr = [tk isKindOfClass:[NSString class]] ? (NSString*)tk
                    : ([tk isKindOfClass:[NSData class]] ? [(NSData*)tk base64EncodedStringWithOptions:0] : nil);
    if (siStr.length > 0 && tkStr.length > 0) {
      NSData* jbody = [NSJSONSerialization dataWithJSONObject:@{@"settingInfo": siStr, @"transportKey": tkStr}
                                                      options:0 error:nil];
      char path[96];
      if (type == 2L) {
        snprintf(path, sizeof(path), "/store/finish?session_id=%u", sid);
      } else {
        snprintf(path, sizeof(path), "/md/finish?dsid=%llu&session_id=%u",
                 static_cast<unsigned long long>(dsid), sid);
      }
      int st = 0;
      std::vector<uint8_t> body;
      if (local_http("POST", path, "application/json", jbody.bytes, jbody.length, &st, body) && st == 200) {
        if (error) *error = nil;
        logf("AMSAnisetteProvisionTask finish OK type=%ld dsid=%llu sid=%u",
             type, static_cast<unsigned long long>(dsid), sid);
        return YES;
      }
      logf("AMSAnisetteProvisionTask finish FAIL type=%ld dsid=%llu sid=%u http=%d",
           type, static_cast<unsigned long long>(dsid), sid, st);
    } else {
      logf("AMSAnisetteProvisionTask finish missing si/tk type=%ld dsid=%llu",
           type, static_cast<unsigned long long>(dsid));
    }
    if (error) *error = [NSError errorWithDomain:@"AMSErrorDomain" code:307 userInfo:nil];
    return NO;
  }
  return orig_ams_prov_finish ? orig_ams_prov_finish(self, _cmd, result, sid, error) : NO;
}

// AMSKeybag KBSYNC hooks
static NSData* fetch_kbsync_with_hw(uint64_t dsid, NSString* hwHint, char* outHexGuid, size_t outCap) {
  if (outHexGuid && outCap > 0) outHexGuid[0] = '\0';
  if (dsid == 0) return nil;
  auto extract_hex = [](NSString* src, char out[41]) -> bool {
    out[0] = '\0';
    if (![src isKindOfClass:[NSString class]]) return false;
    const char* s = src.UTF8String;
    size_t n = 0;
    for (size_t i = 0; s && s[i] && n < 40; ++i) {
      char c = s[i];
      if ((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')) out[n++] = c;
    }
    if (n == 12 || n == 40) { out[n] = '\0'; return true; }
    out[0] = '\0';
    return false;
  };
  char hw_buf[41] = "";
  if (!extract_hex(hwHint, hw_buf)) {
    Class devCls = objc_getClass("AMSDevice");
    if (devCls && [(id)devCls respondsToSelector:sel_registerName("deviceGUID")]) {
      id guid = ((id (*)(id, SEL))objc_msgSend)((id)devCls, sel_registerName("deviceGUID"));
      extract_hex(guid, hw_buf);
    }
  }
  char path[160];
  if (hw_buf[0]) {
    snprintf(path, sizeof(path), "/v1/kbsync?dsid=%llu&hw=%s", static_cast<unsigned long long>(dsid), hw_buf);
  } else {
    snprintf(path, sizeof(path), "/v1/kbsync?dsid=%llu", static_cast<unsigned long long>(dsid));
  }
  int st = 0;
  std::vector<uint8_t> body;
  if (!local_http("GET", path, nullptr, nullptr, 0, &st, body) || st != 200 || body.empty()) {
    logf("AMSKeybag kbsync fetch failed path=%s http=%d", path, st);
    return nil;
  }
  id obj = [NSJSONSerialization JSONObjectWithData:[NSData dataWithBytes:body.data() length:body.size()]
                                           options:0 error:nil];
  if (![obj isKindOfClass:[NSDictionary class]]) return nil;
  NSDictionary* dict = (NSDictionary*)obj;
  NSString* b64 = dict[@"kbsync"];
  if (![b64 isKindOfClass:[NSString class]] || b64.length == 0) return nil;
  if (outHexGuid && outCap > 0) {
    if (hw_buf[0]) strlcpy(outHexGuid, hw_buf, outCap);
    else if ([dict[@"guid"] isKindOfClass:[NSString class]]) {
      char gbuf[41] = "";
      if (extract_hex(dict[@"guid"], gbuf)) strlcpy(outHexGuid, gbuf, outCap);
    }
  }
  return [[NSData alloc] initWithBase64EncodedString:b64 options:0];
}

static NSData* fetch_kbsync_for_acct(id acctID) {
  return fetch_kbsync_with_hw(parse_u64_obj(acctID), nil, nullptr, 0);
}

typedef id (*kb_sync_fn_t)(id, SEL, id, uint32_t, NSError* __autoreleasing*);
static kb_sync_fn_t orig_kb_sync_acct = nullptr;
static kb_sync_fn_t orig_kb_sync_legacy = nullptr;
static kb_sync_fn_t orig_kb_sync_swift = nullptr;

static id kb_sync_common(kb_sync_fn_t orig, id self, SEL _cmd, id acctID, uint32_t txType, NSError* __autoreleasing* error) {
  NSData* kb = fetch_kbsync_for_acct(acctID);
  if (kb) {
    if (error) *error = nil;
    logf("AMSKeybag served kbsync (%lu bytes)", static_cast<unsigned long>(kb.length));
    return kb;
  }
  return orig ? orig(self, _cmd, acctID, txType, error) : nil;
}
static id hook_kb_sync_acct(id self, SEL _cmd, id a, uint32_t t, NSError* __autoreleasing* e) {
  return kb_sync_common(orig_kb_sync_acct, self, _cmd, a, t, e);
}
static id hook_kb_sync_legacy(id self, SEL _cmd, id a, uint32_t t, NSError* __autoreleasing* e) {
  return kb_sync_common(orig_kb_sync_legacy, self, _cmd, a, t, e);
}
static id hook_kb_sync_swift(id self, SEL _cmd, id a, uint32_t t, NSError* __autoreleasing* e) {
  return kb_sync_common(orig_kb_sync_swift, self, _cmd, a, t, e);
}

static BOOL hook_kb_import(id, SEL, id, NSError* __autoreleasing* error) {
  if (error) *error = nil;
  return YES;
}

// ============================================================================
// Hook installer + dynamic NSBundle / dyld re-hook
// ============================================================================

void install_all_hooks() {
  pthread_mutex_lock(&g_hook_mu);
  int added = 0;

  if (g_is_mad) {
    added += hook_method("DeviceType", "should_hactivate", false, (IMP)hook_mad_should_hactivate, (IMP*)&orig_mad_should_hactivate);
    added += hook_method("MobileActivationDaemon", "getActivationStateWithCompletionBlock:", false, (IMP)hook_mad_get_state, (IMP*)&orig_mad_get_state);
    pthread_mutex_unlock(&g_hook_mu);
    if (added > 0) logf("installed %d MAD hooks", added);
    return;
  }

  if (g_is_auth_proc || g_is_store_proc) {
    if (g_wants_baa_hooks) {
      added += hook_method("AKDevice", "isStrongDeviceIdentitySupported", false, (IMP)hook_ak_device_strong_id, (IMP*)&orig_ak_device_strong_id);
      added += hook_method("AKStrongDeviceIdentitySigner", "_shouldExcludeBAAForProcessName:requestHostName:completion:", false, (IMP)hook_ak_should_exclude_baa, (IMP*)&orig_ak_should_exclude_baa);
      added += hook_method("AKNativeAnisetteService", "_isProcessExemptedFromVMBAA", false, (IMP)hook_nat_vm_baa_exempt, (IMP*)&orig_nat_vm_baa_exempt);
      added += hook_method("AKBAAAttestationData", "updateFromAnisetteData:", false, (IMP)hook_baa_update_from_anisette, (IMP*)&orig_baa_update_from_anisette);
      added += hook_method("AKBAAAttestationData", "encodeWithCoder:", false, (IMP)hook_baa_encode_with_coder, (IMP*)&orig_baa_encode_with_coder);
      added += hook_method("AKBAAAttestationData", "allHeaders", false, (IMP)hook_baa_all_headers, (IMP*)&orig_baa_all_headers);
    }

    added += hook_method("AKNativeAnisetteService", "fetchAnisetteDataAndProvisionIfNecessary:withCompletion:", false, (IMP)hook_nat_fetch, (IMP*)&orig_nat_fetch);
    added += hook_method("AKNativeAnisetteService", "provisionAnisetteWithCompletion:", false, (IMP)hook_nat_prov, (IMP*)&orig_nat_prov);
    added += hook_method("AKNativeAnisetteService", "syncAnisetteWithSIMData:completion:", false, (IMP)hook_nat_sync, (IMP*)&orig_nat_sync);
    added += hook_method("AKNativeAnisetteService", "eraseAnisetteWithCompletion:", false, (IMP)hook_nat_erase, (IMP*)&orig_nat_erase);
    added += hook_method("AKNativeAnisetteService", "legacyAnisetteDataForDSID:withCompletion:", false, (IMP)hook_nat_legacy, (IMP*)&orig_nat_legacy);
    added += hook_method("AKNativeAnisetteService", "fetchAttestationDataForRequestData:completion:", false, (IMP)hook_nat_att, (IMP*)&orig_nat_att);

    added += hook_method("AKAnisetteProvisioningService", "fetchAnisetteDataForContext:provisionIfNecessary:withCompletion:", false, (IMP)hook_svc_fetch_ctx, (IMP*)&orig_svc_fetch_ctx);
    added += hook_method("AKAnisetteProvisioningService", "fetchAnisetteDataAndProvisionIfNecessary:device:completion:", false, (IMP)hook_svc_fetch_dev, (IMP*)&orig_svc_fetch_dev);
    added += hook_method("AKAnisetteProvisioningService", "provisionAnisetteForContext:withCompletion:", false, (IMP)hook_svc_prov_ctx, (IMP*)&orig_svc_prov_ctx);
    added += hook_method("AKAnisetteProvisioningService", "provisionAnisetteForDevice:completion:", false, (IMP)hook_svc_prov_dev, (IMP*)&orig_svc_prov_dev);
    added += hook_method("AKAnisetteProvisioningService", "syncAnisetteForContext:withSIMData:completion:", false, (IMP)hook_svc_sync_ctx, (IMP*)&orig_svc_sync_ctx);
    added += hook_method("AKAnisetteProvisioningService", "syncAnisetteWithSIMData:device:completion:", false, (IMP)hook_svc_sync_dev, (IMP*)&orig_svc_sync_dev);
    added += hook_method("AKAnisetteProvisioningService", "eraseAnisetteForDevice:completion:", false, (IMP)hook_svc_erase_dev, (IMP*)&orig_svc_erase_dev);
    added += hook_method("AKAnisetteProvisioningService", "resetDeviceIdentityWithCompletion:", false, (IMP)hook_svc_reset_id, (IMP*)&orig_svc_reset_id);
    added += hook_method("AKAnisetteProvisioningService", "setTimeAdjustmentWithServerTime:completion:", false, (IMP)hook_svc_time_adj, (IMP*)&orig_svc_time_adj);
    added += hook_method("AKAnisetteProvisioningService", "refreshBAADeviceTokenWithCompletion:", false, (IMP)hook_svc_refresh_baa, (IMP*)&orig_svc_refresh_baa);
    added += hook_method("AKAnisetteProvisioningService", "legacyAnisetteDataForDSID:device:completion:", false, (IMP)hook_svc_legacy_dev, (IMP*)&orig_svc_legacy_dev);
    added += hook_method("AKAnisetteProvisioningService", "legacyAnisetteDataForContext:DSID:withCompletion:", false, (IMP)hook_svc_legacy_ctx, (IMP*)&orig_svc_legacy_ctx);
    added += hook_method("AKAnisetteProvisioningService", "attestationDataForRequestData:completion:", false, (IMP)hook_svc_att_req, (IMP*)&orig_svc_att_req);
    added += hook_method("AKAnisetteProvisioningService", "attestationDataForDevice:withRequest:completion:", false, (IMP)hook_svc_att_dev, (IMP*)&orig_svc_att_dev);

    added += hook_method("AKAnisetteProvisioningController", "anisetteDataWithError:", false, (IMP)hook_apc_data_err, (IMP*)&orig_apc_data_err);
    added += hook_method("AKAnisetteProvisioningController", "anisetteDataWithCompletion:", false, (IMP)hook_apc_data_comp, (IMP*)&orig_apc_data_comp);
    added += hook_method("AKAnisetteProvisioningController", "anisetteDataForURLRequest:error:", false, (IMP)hook_apc_req_err, (IMP*)&orig_apc_req_err);
    added += hook_method("AKAnisetteProvisioningController", "anisetteDataForURLRequest:completion:", false, (IMP)hook_apc_req_comp, (IMP*)&orig_apc_req_comp);
    added += hook_method("AKAnisetteProvisioningController", "fetchAnisetteDataAndProvisionIfNecessary:error:", false, (IMP)hook_apc_fetch_err, (IMP*)&orig_apc_fetch_err);
    added += hook_method("AKAnisetteProvisioningController", "fetchAnisetteDataAndProvisionIfNecessary:withCompletion:", false, (IMP)hook_apc_fetch_comp, (IMP*)&orig_apc_fetch_comp);
    added += hook_method("AKAnisetteProvisioningController", "_fetchAnisetteDataAndProvisionIfNecessary:error:", false, (IMP)hook_apc_ifetch_err, (IMP*)&orig_apc_ifetch_err);
    added += hook_method("AKAnisetteProvisioningController", "_fetchAnisetteDataAndProvisionIfNecessary:withCompletion:", false, (IMP)hook_apc_ifetch_comp, (IMP*)&orig_apc_ifetch_comp);
    added += hook_method("AKAnisetteProvisioningController", "legacyAnisetteDataForDSID:withCompletion:", false, (IMP)hook_apc_legacy_comp, (IMP*)&orig_apc_legacy_comp);
    added += hook_method("AKAnisetteProvisioningController", "syncWithSIMData:completion:", false, (IMP)hook_apc_sync_comp, (IMP*)&orig_apc_sync_comp);
    added += hook_method("AKAnisetteProvisioningController", "eraseWithCompletion:", false, (IMP)hook_apc_erase_comp, (IMP*)&orig_apc_erase_comp);
    added += hook_method("AKAnisetteProvisioningController", "resetDeviceIdentityWithCompletion:", false, (IMP)hook_apc_reset_id, (IMP*)&orig_apc_reset_id);
    added += hook_method("AKAnisetteProvisioningController", "setTimeAdjustmentWithServerTime:completion:", false, (IMP)hook_apc_time_adj, (IMP*)&orig_apc_time_adj);
    added += hook_method("AKAnisetteProvisioningController", "refreshBAADeviceTokenWithCompletion:", false, (IMP)hook_apc_refresh_baa, (IMP*)&orig_apc_refresh_baa);
    added += hook_method("AKAnisetteProvisioningController", "provisionWithCompletion:", false, (IMP)hook_apc_prov_comp, (IMP*)&orig_apc_prov_comp);

    added += hook_method("NSMutableURLRequest", "ak_addAnisetteHeaders", false, (IMP)hook_ak_add_anisette_hdrs, (IMP*)&orig_ak_add_anisette_hdrs);
    added += hook_method("NSMutableURLRequest", "ak_addAttestationDataHeaders", false, (IMP)hook_ak_add_attest_hdrs, (IMP*)&orig_ak_add_attest_hdrs);
    added += hook_method("NSMutableURLRequest", "ak_addClientInfoHeader", false, (IMP)hook_ak_add_client_info_hdr, (IMP*)&orig_ak_add_client_info_hdr);
    added += hook_method("NSMutableURLRequest", "ak_addDeviceUDIDHeader", false, (IMP)hook_ak_add_device_udid_hdr, (IMP*)&orig_ak_add_device_udid_hdr);
    added += hook_method("NSMutableURLRequest", "ak_addProvisioningUDIDHeader", false, (IMP)hook_ak_add_prov_udid_hdr, (IMP*)&orig_ak_add_prov_udid_hdr);
    added += hook_method("NSMutableURLRequest", "ak_addSerialNumberHeader", false, (IMP)hook_ak_add_serial_hdr, (IMP*)&orig_ak_add_serial_hdr);

    added += hook_method("AKAbsintheSigner", "signatureForURLRequest:", false, (IMP)hook_ak_absinthe_sig_req, (IMP*)&orig_ak_absinthe_sig_req);
    added += hook_method("AKAbsintheSigner", "signatureForURLRequest:completionHandler:", false, (IMP)hook_ak_absinthe_sig_req_comp, (IMP*)&orig_ak_absinthe_sig_req_comp);
    added += hook_method("AKAppleIDServerResourceLoadDelegate", "signRequest:", false, (IMP)hook_ak_srl_sign_req, (IMP*)&orig_ak_srl_sign_req);
    added += hook_method("AKAppleIDServerResourceLoadDelegate", "signRequest:withCompletionHandler:", false, (IMP)hook_ak_srl_sign_req_comp, (IMP*)&orig_ak_srl_sign_req_comp);
    added += hook_method("AKAppleIDServerResourceLoadDelegate", "signRequestWithCommonHeaders:", false, (IMP)hook_ak_srl_sign_common, (IMP*)&orig_ak_srl_sign_common);
    added += hook_method("RUIHTTPRequest", "loadRequest:", false, (IMP)hook_rui_load_req, (IMP*)&orig_rui_load_req);
    added += hook_method("RUIHTTPRequest", "_loadRequestMain:", false, (IMP)hook_rui_load_req_main, (IMP*)&orig_rui_load_req_main);

    if (g_is_akd) {
      added += hook_method("AIASSession",
          "requestWithURL:data:clientInfo:proxiedClientInfo:companionClientInfo:appleITeamId:appleIClientId:additionalHeaders:",
          false, (IMP)hook_aias_request_with_url, (IMP*)&orig_aias_req_with_url);
      added += hook_method("AKAppleIDPushHelperService", "_publicAPSToken", false, (IMP)hook_ak_public_aps_token, (IMP*)&orig_ak_public_aps_token);
      added += hook_method("AKAppleIDPushHelperService", "_shouldProcessPushMessage:withAccount:", false, (IMP)hook_ak_should_process_push, (IMP*)&orig_ak_should_process_push);
    }

    if (g_wants_aa_hooks) {
      added += hook_method("AADeviceProvisioningSession", "deviceProvisioningInfo", false, (IMP)hook_aa_dev_prov_info, (IMP*)&orig_aa_dev_prov_info);
      added += hook_method("AAURLSessionContext", "_additionalAbsintheHeadersForData:withFlowID:completion:", false, (IMP)hook_aa_absinthe_hdrs, (IMP*)&orig_aa_absinthe_hdrs);
      added += hook_method("AAAbsintheSigner", "signatureForData:completion:", false, (IMP)hook_aa_absinthe_signer_sig, (IMP*)&orig_aa_absinthe_signer_sig);
      added += hook_method("AASignOutFlowController", "signOutAppleAccount:completion:", false, (IMP)hook_aa_so_start, (IMP*)&orig_aa_so_start);
      added += hook_method("AAUISignOutFlowControllerDelegate", "_completedRestoreFromiCloud:", false, (IMP)hook_aaui_completed_restore, (IMP*)&orig_aaui_completed_restore);
      added += hook_method("AAUIAccountConversionSignOutFlowControllerDelegate", "_completedRestoreFromiCloud:", false, (IMP)hook_aaui_conv_completed_restore, (IMP*)&orig_aaui_conv_completed_restore);
      added += hook_method("AAUIDeviceLocatorService", "isStateKnown", false, (IMP)hook_aaui_dls_state_known, (IMP*)&orig_aaui_dls_state_known);
      added += hook_method("AAUIDeviceLocatorService", "isEnabled", false, (IMP)hook_aaui_dls_enabled, (IMP*)&orig_aaui_dls_enabled);
      added += hook_method("AAFeatureFlags", "isBetterSignOutEnabled", true, (IMP)hook_aa_better_signout, (IMP*)&orig_aa_better_signout);
      added += hook_method("AAUIFeatureFlags", "isSignOutRedesignEnabled", true, (IMP)hook_aaui_signout_redesign, (IMP*)&orig_aaui_signout_redesign);
      added += hook_method("AAUISignOutController", "_dataclassOptions", false, (IMP)hook_aaui_so_dataclass_opts, (IMP*)&orig_aaui_so_dataclass_opts);
    }
    if (g_is_preferences) {
      added += hook_method("IDSSignInController", "signInTimeout", false, (IMP)hook_ids_signin_timeout, (IMP*)&orig_ids_signin_timeout);
      added += hook_method("IDSSignInController", "signInUsername:withProvidedCredential:onService:waitUntilRegistered:completion:", false, (IMP)hook_ids_signin_cred, (IMP*)&orig_ids_signin_cred);
      added += hook_method("IDSSignInController", "signInUsername:onService:waitUntilRegistered:withCompletion:", false, (IMP)hook_ids_signin_user, (IMP*)&orig_ids_signin_user);
      added += hook_method("AIDAServiceOwnersManager", "signInService:withContext:completion:", false, (IMP)hook_aida_signin_svc, (IMP*)&orig_aida_signin_svc);
    }
    // Only once: other tweaks hook this method too, and hooking it again on top of theirs would loop.
    if (!orig_present_vc && (g_is_preferences || strcmp(g_proc, "Setup") == 0 || strcmp(g_proc, "PurpleBuddy") == 0)) {
      added += hook_method("UIViewController", "presentViewController:animated:completion:", false, (IMP)hook_present_vc, (IMP*)&orig_present_vc);
    }
    if (g_wants_icloud_align) {
      added += hook_method("AARequest", "urlRequest", false, (IMP)hook_aa_base_req_url_req, (IMP*)&orig_aa_base_req_url_req);
      added += hook_method("NSMutableURLRequest", "aa_addDeviceIDHeader", false, (IMP)hook_aa_add_devid_hdr, (IMP*)&orig_aa_add_devid_hdr);
      added += hook_method("AAURLSessionContext", "URLSession:task:getAppleIDHeadersForResponse:completionHandler:", false, (IMP)hook_aa_ctx_appleid_hdrs, (IMP*)&orig_aa_ctx_appleid_hdrs);
    }
    if (g_wants_aa_token_align) {
      added += hook_method("AALoginDelegatesRequest", "urlRequest", false, (IMP)hook_aa_login_delegates_url_req, (IMP*)&orig_aa_login_delegates_url_req);
      added += hook_method("AALoginAccountRequest", "urlRequest", false, (IMP)hook_aa_login_acct_url_req, (IMP*)&orig_aa_login_acct_url_req);
      added += hook_method("AAResponse", "initWithHTTPResponse:data:mediaType:", false, (IMP)hook_aa_resp_init_media, (IMP*)&orig_aa_resp_init_media);
    }

    // Keychain ObjC hooks
    added += hook_method("ACDKeychain", "addItemWithServiceName:username:accessGroup:passwordData:options:error:", true, (IMP)hook_acd_kc_add, (IMP*)&orig_acd_kc_add);
    added += hook_method("ACDKeychain", "updateItemForServiceName:username:accessGroup:newValues:options:error:", true, (IMP)hook_acd_kc_update, (IMP*)&orig_acd_kc_update);
    added += hook_method("ACDKeychainManager", "_keychainLock_addItem:forServiceName:username:accessGroup:accessibility:syncable:requiresTouchID:error:", true, (IMP)hook_acd_mgr_add, (IMP*)&orig_acd_mgr_add);
    added += hook_method("ACDKeychainManager", "_keychainLock_setItem:forServiceName:username:accessGroup:accessibility:syncable:requiresTouchID:options:error:", true, (IMP)hook_acd_mgr_set, (IMP*)&orig_acd_mgr_set);
  }

  if (g_is_cdpd) {
    added += hook_method("CDPDClientHandler", "handleCloudDataProtectionStateWithContext:uiProvider:completion:", false, (IMP)hook_cdpd_handle_state, (IMP*)&orig_cdpd_handle_state);
    added += hook_method("CDPDClientHandler", "repairCloudDataProtectionStateWithContext:uiProvider:completion:", false, (IMP)hook_cdpd_repair_cdp, (IMP*)&orig_cdpd_repair_cdp);
    added += hook_method("CDPDClientHandler", "repairPDPStateWithContext:uiProvider:completion:", false, (IMP)hook_cdpd_repair_pdp, (IMP*)&orig_cdpd_repair_pdp);
    added += hook_method("CDPDClientHandler", "shouldPerformRepairForContext:forceFetch:completion:", false, (IMP)hook_cdpd_should_repair, (IMP*)&orig_cdpd_should_repair);
    added += hook_method("CDPDClientHandler", "shouldPerformAuthenticatedRepairForContext:forceFetch:completion:", false, (IMP)hook_cdpd_should_auth_repair, (IMP*)&orig_cdpd_should_auth_repair);
    added += hook_method("CDPDClientHandler", "shouldPerformSilentEscrowRecordRepairWithContext:usingCache:completion:", false, (IMP)hook_cdpd_should_silent_escrow, (IMP*)&orig_cdpd_should_silent_escrow);
    added += hook_method("CDPDStateMachine", "shouldAllowCDPEnrollment", false, (IMP)hook_cdpd_allow_enroll, (IMP*)&orig_cdpd_allow_enroll);
  }

  if (g_is_store_proc) {
    // Disable AppSSO & HTTP/3 on amp-api/mzstatic
    added += hook_method("NSMutableURLRequest", "initWithURL:cachePolicy:timeoutInterval:", false, (IMP)hook_mreq_initURL, (IMP*)&orig_mreq_initURL);
    added += hook_method("NSMutableURLRequest", "setURL:", false, (IMP)hook_mreq_setURL, (IMP*)&orig_mreq_setURL);

    // Reverse push disable (proper return types!) & disable remote security signing
    added += hook_method("AMSDefaults", "reversePushEnabled", true, (IMP)hook_ams_reverse_push_enabled, nullptr);
    added += hook_method("AMSURLProtocolHandler", "shouldEnableReversePushForTask:", false, (IMP)hook_ams_should_enable_rp, (IMP*)&orig_ams_should_enable_rp);
    added += hook_method("AMSDefaults", "enableRemoteSecuritySigning", true, (IMP)hook_return_no, nullptr);
    added += hook_method("AMSURLRequestEncoder", "enableRemoteSecuritySigning", false, (IMP)hook_return_no, nullptr);

    // Observe AMSSecureToken Keychain reads/writes (lengths & errors only)
    added += hook_method("ACAccountStore", "ams_setSecureToken:forAccount:error:", false, (IMP)hook_ams_set_sec_tok, (IMP*)&orig_ams_set_sec_tok);
    added += hook_method("ACAccountStore", "ams_secureTokenForAccount:", false, (IMP)hook_ams_get_sec_tok, (IMP*)&orig_ams_get_sec_tok);

    // Align Store GUID to persistent 12-hex hardware6 across ALL store processes (matches MacAppStore dt:1 + kbsync!)
    added += hook_method("AMSDevice", "deviceGUID", true, (IMP)hook_ams_device_guid, (IMP*)&orig_ams_device_guid);
    added += hook_method("AMSDevice", "uniqueDeviceId", true, (IMP)hook_ams_unique_dev_id, (IMP*)&orig_ams_unique_dev_id);
    added += hook_method("SSDevice", "uniqueDeviceIdentifier", false, (IMP)hook_ss_unique_dev_id, (IMP*)&orig_ss_unique_dev_id);

    // accountsd iTunes Store account type init + auth tracing + AppleAccount sign-out/renewal guards
    if (g_is_accountsd) {
      added += hook_method("ACDDatabaseConnection", "managedObjectContext", false, (IMP)hook_acd_moc, (IMP*)&orig_acd_moc);
      added += hook_method("ACDAccountNotifier", "canRemoveAccount:inStore:error:", false, (IMP)hook_acd_can_remove, (IMP*)&orig_acd_can_remove);
      added += hook_method("ACDAccountStore", "renewCredentialsForAccount:options:completion:", false, (IMP)hook_acd_renew, (IMP*)&orig_acd_renew);
      added += hook_method("BRAccountNotificationPlugin", "account:willChangeWithType:inStore:oldAccount:", false, (IMP)hook_br_will_change, (IMP*)&orig_br_will_change);
      added += hook_method("BRAccountNotificationPlugin", "account:didChangeWithType:inStore:oldAccount:", false, (IMP)hook_br_did_change, (IMP*)&orig_br_did_change);
      added += hook_method("AMSUserAgent", "_sharedComponentFairPlayDeviceType", false, (IMP)hook_fp_devtype_dt1, nullptr);
      added += hook_method("AMSURLSession", "createDataTaskWithRequest:signpostID:activity:dataTaskCreationCompletionHandler:requestCompletionHandler:", false, (IMP)hook_sess_create, (IMP*)&orig_sess_create);
      added += hook_method("AMSAuthenticateTask", "performAuthentication", false, (IMP)hook_ams_auth_perform, (IMP*)&orig_ams_auth_perform);
    } else {
      // Storefront fallback, local iTunes account guards, media token & icon fixes
      added += hook_method("AMSUserAgent", "_sharedComponentFairPlayDeviceType", false, (IMP)hook_fp_devtype_dt1, nullptr);
      added += hook_method("ACAccount", "ams_storefront", false, (IMP)hook_ams_storefront, (IMP*)&orig_ams_storefront);
      added += hook_method("ACAccount", "ams_storefrontForMediaType:", false, (IMP)hook_ams_storefront_media, (IMP*)&orig_ams_storefront_media);
      added += hook_method("AMSBagNetworkDataSource", "cachedStorefront", false, (IMP)hook_cached_storefront, (IMP*)&orig_cached_storefront);
      added += hook_method("AMSBagFixedAccountProvider", "bagStorefrontForAccountMediaType:", false, (IMP)hook_bag_storefront_fixed, (IMP*)&orig_bag_storefront_fixed);
      added += hook_method("AMSBagActiveAccountProvider", "bagStorefrontForAccountMediaType:", false, (IMP)hook_bag_storefront_active, (IMP*)&orig_bag_storefront_active);
      added += hook_method("ACAccountStore", "_ams_localiTunesAccountForAccountMediaType:updateStorefront:", false, (IMP)hook_acct_for_media, (IMP*)&orig_acct_for_media);
      added += hook_method("ACAccountStore", "_updateStorefrontInLocalAccount:", false, (IMP)hook_update_sf, (IMP*)&orig_update_sf);
      added += hook_method("NSMutableURLRequest", "ams_addCookiesForAccount:clientInfo:bag:cleanupGlobalCookies:", false, (IMP)hook_add_cookies4, (IMP*)&orig_add_cookies4);
      added += hook_method("AMSURLSession", "createDataTaskWithRequest:signpostID:activity:dataTaskCreationCompletionHandler:requestCompletionHandler:", false, (IMP)hook_sess_create, (IMP*)&orig_sess_create);
      added += hook_method("AMSMediaTokenService", "fetchMediaToken", false, (IMP)hook_fetch_media_token, (IMP*)&orig_fetch_media_token);
      added += hook_method("AMSURLResult", "data", false, (IMP)hook_result_data, (IMP*)&orig_result_data);
      if (g_is_appstored) {
        added += hook_method("AMSURLResult", "object", false, (IMP)hook_result_object, (IMP*)&orig_result_object);
      }
      added += hook_method("AMSPurchaseRequestEncoder", "encodeRequest", false, (IMP)hook_ams_encode_purchase, (IMP*)&orig_ams_encode_purchase);
      added += hook_method("ASDPurchaseManager", "startPurchase:withResultHandler:", false, (IMP)hook_asd_start_purchase, (IMP*)&orig_asd_start_purchase);
      added += hook_method("AMSAuthenticateTask", "performAuthentication", false, (IMP)hook_ams_auth_perform, (IMP*)&orig_ams_auth_perform);
      if (g_is_appstored) {
        added += hook_method("AMSPurchaseProtocolHandler", "handleCompletionWithTask:metrics:decodedObject:completionHandler:", false, (IMP)hook_purchase_proto_handle, (IMP*)&orig_purchase_proto_handle);
        added += hook_method("PerformPurchaseTask", "handleDialogRequest:purchase:purchaseQueue:completion:", false, (IMP)hook_ppt_dialog, (IMP*)&orig_ppt_dialog);
        added += hook_method("PerformPurchaseTask", "handleAuthenticateRequest:purchase:purchaseQueue:completion:", false, (IMP)hook_ppt_auth, (IMP*)&orig_ppt_auth);
        added += hook_method("PerformPurchaseTask", "handleEngagementRequest:purchase:purchaseQueue:completion:", false, (IMP)hook_ppt_eng, (IMP*)&orig_ppt_eng);
        added += hook_method("PerformPurchaseTask", "authenticateTask:handleDialogRequest:completion:", false, (IMP)hook_ppt_auth_dialog, (IMP*)&orig_ppt_auth_dialog);
        added += hook_method("FailPurchaseTask", "main", false, (IMP)hook_fail_purchase_main, (IMP*)&orig_fail_purchase_main);
        added += hook_method("PurchaseImportTask", "main", false, (IMP)hook_import_purchase_main, (IMP*)&orig_import_purchase_main);
        added += hook_method("AppInstallDownloadTask", "mainWithCompletionHandler:", false, (IMP)hook_app_dl_main, (IMP*)&orig_app_dl_main);
        added += hook_method("ASDProgress", "setInstallCompletedUnitCount:", false, (IMP)hook_asd_set_install_units, (IMP*)&orig_asd_set_install_units);
        added += hook_method("ASDProgress", "setPhase:", false, (IMP)hook_asd_set_phase, (IMP*)&orig_asd_set_phase);
        added += hook_method("_TtC9appstored12AssetPromise", "setProgress:", false, (IMP)hook_asset_set_progress, (IMP*)&orig_asset_set_progress);
        added += hook_method("AppInstallInstallTask", "main", false, (IMP)hook_app_inst_main, (IMP*)&orig_app_inst_main);
      }
      added += hook_method("ISAMSBagShim", "arrayForKey:", false, (IMP)hook_shim_arrayForKey, (IMP*)&orig_shim_arrayForKey);
      added += hook_method("ISAMSBagShim", "_bagValueForKey:valueType:", false, (IMP)hook_shim_bagVal, (IMP*)&orig_shim_bagVal);
    }

    // FairPlay guard hooks (fairplayd.H2 disabled)
    added += hook_method("AMSFairPlayContext", "fairplayContextIDWithError:", false, (IMP)hook_fp_ctx_unavailable, nullptr);
    added += hook_method("AMSKeybag", "fairplayContextWithError:", false, (IMP)hook_fp_ctx_unavailable, nullptr);
    added += hook_method("AMSKeybag", "fairplayContextWithErrorForSwift:", false, (IMP)hook_fp_ctx_unavailable, nullptr);
    added += hook_method("AMSKeybag", "importDiversityBagWithData:error:", false, (IMP)hook_kb_import_div, nullptr);
    added += hook_method("SSDevice", "_fairPlayDeviceTypeString", false, (IMP)hook_ss_fp_devtype, nullptr);
    added += hook_method("SSVFairPlaySubscriptionController", "_enumerateSubscriptionInfoUsingBlock:", false, (IMP)hook_ssv_sub_enum, nullptr);
    added += hook_method("SSVFairPlaySubscriptionController", "subscriptionStatusForAccountUniqueIdentifier:", false, (IMP)hook_ssv_sub_status, nullptr);
    added += hook_method("SSVFairPlaySubscriptionController", "stopSubscriptionLease:", false, (IMP)hook_ssv_sub_fail1, nullptr);
    added += hook_method("SSVFairPlaySubscriptionController", "importSubscriptionKeyBagData:returningError:", false, (IMP)hook_ssv_sub_fail2, nullptr);
    added += hook_method("SSVFairPlaySubscriptionController", "importSubscriptionKeyBagData:leaseInfoData:returningError:", false, (IMP)hook_ssv_sub_fail3, nullptr);
    added += hook_method("SSVFairPlaySubscriptionController",
        "generateSubscriptionBagRequestWithAccountUniqueIdentifier:transactionType:machineIDData:returningSubscriptionBagData:error:",
        false, (IMP)hook_ssv_sub_genbag, nullptr);
    added += hook_method("SSVFairPlaySAPContext", "initWithSAPVersion:", false, (IMP)hook_ssv_sap_ctx_init, nullptr);
    added += hook_method("NSXPCConnection", "initWithMachServiceName:options:", false, (IMP)hook_fp_xpc_init_mach, (IMP*)&orig_fp_xpc_init_mach);

    // Mescal / SAP-200
    added += hook_method("AMSMescalSession", "signData:bag:error:", false, (IMP)hook_mescal_sign_err, (IMP*)&orig_mescal_sign_err);
    added += hook_method("AMSMescalSession", "signData:bag:", false, (IMP)hook_mescal_sign_bag, (IMP*)&orig_mescal_sign_bag);
    added += hook_method("AMSMescal", "signaturePromiseFromData:type:bag:", true, (IMP)hook_mescal_sig_promise, (IMP*)&orig_mescal_sig_promise);
    added += hook_method("AMSMescalFairPlay", "initWithMescalType:logKey:error:", false, (IMP)hook_fp_init_type, nullptr);
    added += hook_method("AMSMescalFairPlay", "signData:error:", false, (IMP)hook_fp_sign_data, (IMP*)&orig_fp_sign_data);
    added += hook_method("AMSMescalFairPlay", "exchangeData:error:", false, (IMP)hook_fp_exchange_data, (IMP*)&orig_fp_exchange_data);
    added += hook_method("AMSMescalFairPlay", "isComplete", false, (IMP)hook_fp_is_complete, nullptr);
    added += hook_method("AMSMescalFairPlay", "verifySignature:forData:error:", false, (IMP)hook_fp_verify_sig, (IMP*)&orig_fp_verify_sig);
    added += hook_method("AMSMescalFairPlay", "verifyPrimeSignature:error:", false, (IMP)hook_fp_verify_prime, (IMP*)&orig_fp_verify_prime);
    added += hook_method("SSVFairPlaySAPSession", "signatureWithData:error:", false, (IMP)hook_ssv_sig_err, (IMP*)&orig_ssv_sig_err);
    added += hook_method("SSVFairPlaySAPSession", "_signData:error:", false, (IMP)hook_ssv_isig_err, (IMP*)&orig_ssv_isig_err);
    added += hook_method("SSVFairPlaySAPSession", "signData:completionBlock:", false, (IMP)hook_ssv_sign_comp, (IMP*)&orig_ssv_sign_comp);
    added += hook_method("SSVFairPlaySAPSession", "primed", false, (IMP)hook_ssv_primed, nullptr);

    // AMSKeybag KBSYNC
    added += hook_method("AMSKeybag", "keybagSyncDataWithAccountID:transactionType:error:", false, (IMP)hook_kb_sync_acct, (IMP*)&orig_kb_sync_acct);
    added += hook_method("AMSKeybag", "keybagSyncData:transactionType:outError:", false, (IMP)hook_kb_sync_legacy, (IMP*)&orig_kb_sync_legacy);
    added += hook_method("AMSKeybag", "keybagSyncDataWithAccountID:transactionType:errorForSwift:", false, (IMP)hook_kb_sync_swift, (IMP*)&orig_kb_sync_swift);
    added += hook_method("AMSKeybag", "importKeybagWithData:error:", false, (IMP)hook_kb_import, nullptr);
    added += hook_method("AMSKeybag", "importKeybagData:outError:", false, (IMP)hook_kb_import, nullptr);
  }

  // Apple checks the device with these headers before it answers a store account request. Settings
  // needs them too: without them its Media & Purchases page is asked to set the device up again,
  // which iOS can't do here (AMSErrorDomain 307), so the page fails without asking for the password.
  if (g_is_store_proc || g_is_preferences) {
    added += hook_method("AMSAnisette", "_headersForRequest:account:type:", true, (IMP)hook_ams_anisette_ihdrs, (IMP*)&orig_ams_anisette_ihdrs);
    added += hook_method("AMSAnisette", "handleResponse:type:bag:account:", true, (IMP)hook_ams_ani_handle_resp, (IMP*)&orig_ams_ani_handle_resp);
    added += hook_method("AMSAnisette", "_handleActionName:actionData:account:type:bag:", true, (IMP)hook_ams_ani_handle_action, (IMP*)&orig_ams_ani_handle_action);
    added += hook_method("AMSAnisette", "_eraseProvisioningForType:account:", true, (IMP)hook_ams_ani_erase, (IMP*)&orig_ams_ani_erase);
    added += hook_method("AMSAnisette", "_syncMachineWithActionData:type:account:bag:", true, (IMP)hook_ams_ani_sync, (IMP*)&orig_ams_ani_sync);
    added += hook_method("AMSAnisetteProvisionTask", "_startProvisioningWithOutputSessionID:error:", false, (IMP)hook_ams_prov_start, (IMP*)&orig_ams_prov_start);
    added += hook_method("AMSAnisetteProvisionTask", "_processFinishProvisioningResult:sessionID:error:", false, (IMP)hook_ams_prov_finish, (IMP*)&orig_ams_prov_finish);
  }

  if (g_is_installd) {
    added += hook_method("MICodeSigningVerifier", "_validateSignatureAndCopyInfoForURL:withOptions:error:",
                         true, (IMP)hook_mi_validate_sig, (IMP*)&orig_mi_validate_sig);
  }

  pthread_mutex_unlock(&g_hook_mu);
  if (added > 0) {
    logf("installed %d ObjC hooks (auth=%d store=%d cdpd=%d akd=%d installd=%d)",
         added, g_is_auth_proc, g_is_store_proc, g_is_cdpd, g_is_akd, g_is_installd);
  }
}

static BOOL (*orig_bundle_load)(id, SEL) = nullptr;
static BOOL hook_bundle_load(id self, SEL _cmd) {
  BOOL ok = orig_bundle_load ? orig_bundle_load(self, _cmd) : NO;
  if (ok) install_all_hooks();
  return ok;
}

static BOOL (*orig_bundle_load_err)(id, SEL, NSError* __autoreleasing*) = nullptr;
static BOOL hook_bundle_load_err(id self, SEL _cmd, NSError* __autoreleasing* err) {
  BOOL ok = orig_bundle_load_err ? orig_bundle_load_err(self, _cmd, err) : NO;
  if (ok) install_all_hooks();
  return ok;
}

static Class (*orig_bundle_principal_cls)(id, SEL) = nullptr;
static Class hook_bundle_principal_cls(id self, SEL _cmd) {
  Class c = orig_bundle_principal_cls ? orig_bundle_principal_cls(self, _cmd) : Nil;
  if (c != Nil) install_all_hooks();
  return c;
}

static void on_image_added(const struct mach_header*, intptr_t) {
  if (g_in_add_image_register.load(std::memory_order_acquire) != 0) return;
  install_all_hooks();
}

void load_storefront() {
  char buf[64] = "";
  int fd = open(idroid_jbpath("/var/db/idroid-auth/storefront.txt"), O_RDONLY);
  if (fd >= 0) {
    ssize_t n = read(fd, buf, sizeof(buf) - 1);
    close(fd);
    if (n > 0) {
      buf[n] = '\0';
      buf[strcspn(buf, "\r\n \t")] = '\0';
    }
  }
  NSString* parsed = buf[0] ? [NSString stringWithUTF8String:buf] : nil;
  g_storefront = (parsed && parsed.length > 0) ? parsed : [NSString stringWithUTF8String:kDefaultStorefront];
}

bool name_in(const char* name, const char* const* list, size_t count) {
  for (size_t i = 0; i < count; ++i) {
    if (strcmp(name, list[i]) == 0) return true;
  }
  return false;
}

}  // namespace

extern "C" void auth_compat_log_cstr(const char* msg) {
  if (msg) logf("%s", msg);
}

__attribute__((constructor))
static void auth_compat_init(void) {
  const char* p = getprogname();
  snprintf(g_proc, sizeof(g_proc), "%s", p ? p : "?");

  static const char* const kAuthProcs[] = {
      "akd", "accountsd", "appleaccountd", "cdpd", "mobileactivationd",
      "Preferences", "Setup", "PurpleBuddy", "cloudd", "apsd", "ind",
      "identityservicesd", "familycircled",
      "AuthKitUIService", "AuthenticationServicesUI", "AuthorizationPromptService",
  };
  static const char* const kStoreProcs[] = {
      "AppStore", "appstored", "amsaccountsd", "itunesstored", "amsengagementd",
      "storekitd", "jetpackassetd", "MobileStore", "Weather", "weatherd",
      "WeatherWidget", "Stocks", "Music", "accountsd",
  };

  g_is_auth_proc = name_in(g_proc, kAuthProcs, sizeof(kAuthProcs) / sizeof(kAuthProcs[0]));
  g_is_store_proc = name_in(g_proc, kStoreProcs, sizeof(kStoreProcs) / sizeof(kStoreProcs[0]));
  g_is_appstore = (strcmp(g_proc, "AppStore") == 0);
  g_is_appstored = (strcmp(g_proc, "appstored") == 0);
  g_is_installd = (strcmp(g_proc, "installd") == 0);
  g_is_preferences = (strcmp(g_proc, "Preferences") == 0);
  g_is_akd = (strcmp(g_proc, "akd") == 0);
  g_is_accountsd = (strcmp(g_proc, "accountsd") == 0);
  g_is_appleaccountd = (strcmp(g_proc, "appleaccountd") == 0);
  g_is_cdpd = (strcmp(g_proc, "cdpd") == 0);
  g_is_mad = (strcmp(g_proc, "mobileactivationd") == 0);

  g_wants_baa_hooks = g_is_akd || g_is_preferences || g_is_appleaccountd || g_is_accountsd || g_is_appstore ||
                      strcmp(g_proc, "AuthKitUIService") == 0 ||
                      strcmp(g_proc, "AuthenticationServicesUI") == 0 ||
                      strcmp(g_proc, "AuthorizationPromptService") == 0;
  g_wants_aa_hooks = g_is_preferences || g_is_appleaccountd || g_is_accountsd ||
                     strcmp(g_proc, "ind") == 0 || strcmp(g_proc, "familycircled") == 0;
  g_wants_icloud_align = g_wants_aa_hooks || strcmp(g_proc, "cloudd") == 0;
  g_wants_aa_token_align = g_is_preferences || g_is_appleaccountd || g_is_accountsd;

  if (!g_is_auth_proc && !g_is_store_proc && !g_is_installd) return;

  if (g_is_store_proc) load_storefront();

  logf("v%s loaded in pid=%d uid=%u (auth=%d store=%d akd=%d sf=%s)",
       IDROID_PKG_VERSION, getpid(), getuid(), g_is_auth_proc, g_is_store_proc, g_is_akd,
       g_storefront ? g_storefront.UTF8String : "none");

  const int function_hooks = install_function_hooks(g_proc);
  if (function_hooks != 0) {
    logf(function_hooks > 0 ? "HOOK   %d C function(s) hooked"
                            : "HOOK   MSHookFunction not found, C functions not hooked (%d)",
         function_hooks);
  }

  install_all_hooks();
  if (!g_is_mad) {
    hook_method("NSBundle", "load", false, (IMP)hook_bundle_load, (IMP*)&orig_bundle_load);
    hook_method("NSBundle", "loadAndReturnError:", false, (IMP)hook_bundle_load_err, (IMP*)&orig_bundle_load_err);
    hook_method("NSBundle", "principalClass", false, (IMP)hook_bundle_principal_cls, (IMP*)&orig_bundle_principal_cls);
    g_in_add_image_register.store(1, std::memory_order_release);
    _dyld_register_func_for_add_image(on_image_added);
    g_in_add_image_register.store(0, std::memory_order_release);
    install_all_hooks();
  }
}
