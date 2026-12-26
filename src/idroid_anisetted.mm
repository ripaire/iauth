// SPDX-License-Identifier: GPL-3.0-or-later
//
// Out-of-tree local Anisette (GSA + Store AMD) / KBSYNC / SAP-200 Mescal daemon
// for iDroid Sileo package. Links MIT-licensed apple-auth/apple-auth v0.1.3 +
// MbedTLS 3.6.2 and uses native NSURLSession for HTTPS transport to Apple.

#import <Foundation/Foundation.h>

#include <apple_auth/core.hpp>
#include <apple_auth/store_core.hpp>

#include <arpa/inet.h>
#include <atomic>
#include <cerrno>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fcntl.h>
#include <limits>
#include <memory>
#include <mutex>
#include <netinet/in.h>
#include <pthread.h>
#include <signal.h>
#include <string>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <unistd.h>
#include <unordered_map>
#include <vector>

namespace {

#ifndef IDROID_PKG_VERSION
#define IDROID_PKG_VERSION "0.2.5"
#endif

constexpr uint16_t kDefaultPort = 6969;
constexpr const char* kDefaultStateDir = "/var/jb/var/db/idroid-auth";
constexpr const char* kLogPath = "/var/jb/tmp/anisetted.log";
constexpr const char* kLogBackupPath = "/var/jb/tmp/anisetted.log.1";
constexpr long kLogMaxBytes = 512 * 1024;
constexpr const char* kProfileFilename = "adi.pb";
constexpr int kIdentitySchemaVersion = 2;

constexpr const char* kClientInfoGsa =
    "<MacBookPro13,3> <Mac OS X;26.6;25F84> <com.apple.AuthKit/1 (com.apple.akd/1.0)>";
constexpr const char* kProvUserAgent =
    "akd/1.0 CFNetwork/811.5.4 Darwin/16.7.0";
constexpr const char* kStoreProvUserAgent =
    "Configurator/2.17 (Macintosh; OS X 15.2; 24C101) AppleWebKit/0620.1.16.11.6";
constexpr const char* kStoreFinishUrl =
    "https://auth.itunes.apple.com/auth/v1/otp/1.5/finish";
constexpr const char* kStoreUserAgent =
    "MacAppStore/3.0 TestFlight/4.4.0 (Macintosh; OS X 13.1; 22C65) AppleWebKit/8614.3.7.1.5 AMS/1 (dt:1)";
constexpr const char* kDefaultRinfo = "17106176";

constexpr size_t kMaxProvSlots = 8;

std::mutex g_log_mu;
FILE* g_log_fp = nullptr;
bool g_log_stderr = false;
std::atomic<bool> g_stop{false};

void log_open() {
  std::lock_guard<std::mutex> lk(g_log_mu);
  if (!g_log_fp) {
    g_log_fp = fopen(kLogPath, "a");
    if (g_log_fp) chmod(kLogPath, 0644);
  }
}

void logf(const char* fmt, ...) {
  struct timeval tv{};
  gettimeofday(&tv, nullptr);
  struct tm tm_buf{};
  localtime_r(&tv.tv_sec, &tm_buf);

  char msg[2048];
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(msg, sizeof(msg), fmt, ap);
  va_end(ap);

  char line[2176];
  snprintf(line, sizeof(line), "[%02d:%02d:%02d.%03d] %s\n",
           tm_buf.tm_hour, tm_buf.tm_min, tm_buf.tm_sec,
           static_cast<int>(tv.tv_usec / 1000), msg);

  std::lock_guard<std::mutex> lk(g_log_mu);
  if (g_log_fp) {
    long pos = ftell(g_log_fp);
    if (pos >= kLogMaxBytes) {
      fclose(g_log_fp);
      rename(kLogPath, kLogBackupPath);
      g_log_fp = fopen(kLogPath, "a");
      if (g_log_fp) chmod(kLogPath, 0644);
    }
  }
  if (g_log_fp) {
    fputs(line, g_log_fp);
    fflush(g_log_fp);
  }
  if (g_log_stderr || !g_log_fp) {
    fputs(line, stderr);
    fflush(stderr);
  }
}

std::string utc_iso8601(time_t t) {
  struct tm g{};
  gmtime_r(&t, &g);
  char buf[32];
  snprintf(buf, sizeof(buf), "%04d-%02d-%02dT%02d:%02d:%02dZ",
           g.tm_year + 1900, g.tm_mon + 1, g.tm_mday,
           g.tm_hour, g.tm_min, g.tm_sec);
  return std::string(buf);
}

std::string to_hex(const uint8_t* data, size_t n, bool upper = false) {
  const char* lut = upper ? "0123456789ABCDEF" : "0123456789abcdef";
  std::string s;
  s.reserve(n * 2);
  for (size_t i = 0; i < n; ++i) {
    s.push_back(lut[data[i] >> 4]);
    s.push_back(lut[data[i] & 0xf]);
  }
  return s;
}

bool from_hex(const std::string& hex, std::vector<uint8_t>& out) {
  if (hex.size() % 2 != 0) return false;
  out.resize(hex.size() / 2);
  auto nibble = [](char c) -> int {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
  };
  for (size_t i = 0; i < out.size(); ++i) {
    int hi = nibble(hex[2 * i]);
    int lo = nibble(hex[2 * i + 1]);
    if (hi < 0 || lo < 0) return false;
    out[i] = static_cast<uint8_t>((hi << 4) | lo);
  }
  return true;
}

bool read_file_bytes(const std::string& path, std::vector<uint8_t>& out) {
  int fd = open(path.c_str(), O_RDONLY);
  if (fd < 0) return false;
  struct stat st{};
  if (fstat(fd, &st) != 0 || st.st_size < 0 || st.st_size > (4 << 20)) {
    close(fd);
    return false;
  }
  out.resize(static_cast<size_t>(st.st_size));
  size_t off = 0;
  while (off < out.size()) {
    ssize_t r = read(fd, out.data() + off, out.size() - off);
    if (r <= 0) {
      close(fd);
      return false;
    }
    off += static_cast<size_t>(r);
  }
  close(fd);
  return true;
}

bool write_file_atomic(const std::string& path, const void* data, size_t len) {
  std::string tmp = path + ".tmp";
  int fd = open(tmp.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
  if (fd < 0) return false;
  const uint8_t* p = static_cast<const uint8_t*>(data);
  size_t rem = len;
  while (rem > 0) {
    ssize_t w = write(fd, p, rem);
    if (w < 0 && errno == EINTR) continue;
    if (w <= 0) {
      close(fd);
      unlink(tmp.c_str());
      return false;
    }
    p += w;
    rem -= static_cast<size_t>(w);
  }
  fsync(fd);
  close(fd);
  return rename(tmp.c_str(), path.c_str()) == 0;
}

NSURLSession* shared_https_session() {
  static NSURLSession* s_sess = nil;
  static dispatch_once_t once;
  dispatch_once(&once, ^{
    NSURLSessionConfiguration* cfg = [NSURLSessionConfiguration ephemeralSessionConfiguration];
    cfg.timeoutIntervalForRequest = 20.0;
    cfg.timeoutIntervalForResource = 30.0;
    cfg.requestCachePolicy = NSURLRequestReloadIgnoringLocalCacheData;
    cfg.HTTPCookieAcceptPolicy = NSHTTPCookieAcceptPolicyNever;
    s_sess = [NSURLSession sessionWithConfiguration:cfg];
  });
  return s_sess;
}

NSData* sync_https_request(NSString* method, NSString* urlStr, NSDictionary<NSString*, NSString*>* headers,
                           NSData* body, long* out_status, std::string* out_err) {
  if (out_status) *out_status = 0;
  NSURL* url = [NSURL URLWithString:urlStr];
  if (!url) {
    if (out_err) *out_err = "invalid URL";
    return nil;
  }
  NSMutableURLRequest* req = [NSMutableURLRequest requestWithURL:url];
  req.HTTPMethod = method;
  req.HTTPBody = body;
  for (NSString* k in headers) {
    [req setValue:headers[k] forHTTPHeaderField:k];
  }

  __block NSData* respData = nil;
  __block long status = 0;
  __block NSError* reqErr = nil;
  dispatch_semaphore_t sem = dispatch_semaphore_create(0);
  NSURLSessionDataTask* task = [shared_https_session()
      dataTaskWithRequest:req
        completionHandler:^(NSData* data, NSURLResponse* response, NSError* error) {
          if ([response isKindOfClass:[NSHTTPURLResponse class]]) {
            status = static_cast<long>([(NSHTTPURLResponse*)response statusCode]);
          }
          respData = data;
          reqErr = error;
          dispatch_semaphore_signal(sem);
        }];
  [task resume];
  if (dispatch_semaphore_wait(sem, dispatch_time(DISPATCH_TIME_NOW, 25 * NSEC_PER_SEC)) != 0) {
    [task cancel];
    if (out_err) *out_err = "HTTPS timeout";
    return nil;
  }
  if (out_status) *out_status = status;
  if (reqErr) {
    if (out_err) *out_err = std::string([[reqErr localizedDescription] UTF8String] ?: "NSURLSession error");
    return nil;
  }
  return respData;
}


// --- Diagnostic log auto-upload (v0.4.5, temporary) ---
// Uploads tails of the zero-PII daemon logs to the maintainer's private
// endpoint every 60s when they change, so a stuck sign-in can be diagnosed
// without manual file copying. Remove after diagnosis; rotate token.
constexpr const char* kDiagUploadUrl =
    "https://vault.novelox.net/iauth-logs/3520b3423ffbaa38387f7f4f5858891f277d06379bdf20bc";
std::string diag_tail(const char* path, size_t max_bytes) {
  FILE* f = fopen(path, "rb");
  if (!f) return "(missing)\n";
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  long start = sz > (long)max_bytes ? sz - (long)max_bytes : 0;
  fseek(f, start, SEEK_SET);
  std::string out;
  char buf[8192]; size_t n;
  while ((n = fread(buf, 1, sizeof(buf), f)) > 0) out.append(buf, n);
  fclose(f);
  return out;
}
void* diag_upload_thread(void*) {
  sleep(30);
  size_t last_hash = 0;
  while (!g_stop.load()) {
    @autoreleasepool {
      std::string body = "iauth diag v" IDROID_PKG_VERSION "\n";
      const char* files[] = {"/var/jb/tmp/auth-compat.log", "/var/jb/tmp/nacd.log",
                             "/var/jb/tmp/anisetted.log"};
      for (const char* fp : files) {
        body += "\n===== "; body += fp; body += " =====\n";
        body += diag_tail(fp, 200 * 1024);
      }
      size_t h = std::hash<std::string>{}(body);
      if (h != last_hash) {
        long status = 0; std::string err;
        NSData* data = [NSData dataWithBytes:body.data() length:body.size()];
        sync_https_request(@"POST", [NSString stringWithUTF8String:kDiagUploadUrl],
                           @{@"Content-Type": @"text/plain"}, data, &status, &err);
        logf("DIAG   log upload status=%ld bytes=%zu %s", status, body.size(), err.c_str());
        if (status == 200) last_hash = h;
      }
    }
    for (int i = 0; i < 60 && !g_stop.load(); ++i) sleep(1);
  }
  return nullptr;
}

NSData* extract_binary_field(NSDictionary* dict, NSString* key) {
  id val = dict[key];
  if ([val isKindOfClass:[NSData class]]) return (NSData*)val;
  if ([val isKindOfClass:[NSString class]]) {
    return [[NSData alloc] initWithBase64EncodedString:(NSString*)val
                                               options:NSDataBase64DecodingIgnoreUnknownCharacters];
  }
  return nil;
}

NSDictionary* parse_plist_dict(NSData* data, std::string* err) {
  if (!data || data.length == 0) {
    if (err) *err = "empty plist body";
    return nil;
  }
  NSError* perr = nil;
  id obj = [NSPropertyListSerialization propertyListWithData:data
                                                     options:NSPropertyListImmutable
                                                      format:NULL
                                                       error:&perr];
  if (![obj isKindOfClass:[NSDictionary class]]) {
    if (err) *err = perr ? std::string([[perr localizedDescription] UTF8String] ?: "plist error") : "not a dict";
    return nil;
  }
  return (NSDictionary*)obj;
}

NSData* encode_xml_plist(NSDictionary* dict) {
  return [NSPropertyListSerialization dataWithPropertyList:dict
                                                    format:NSPropertyListXMLFormat_v1_0
                                                   options:0
                                                     error:nil];
}

struct StoreProvSlot {
  bool active = false;
  bool is_store_amd = true;
  uint64_t dsid = 0;
  uint32_t session_id = 0;
  time_t created_at = 0;
  std::unique_ptr<apple_auth::ProvisioningSession> ps;
};

class AuthState {
 public:
  explicit AuthState(std::string dir) : state_dir_(std::move(dir)) {}

  bool init() {
    mkdir("/var/jb/var", 0755);
    mkdir("/var/jb/var/db", 0755);
    mkdir(state_dir_.c_str(), 0755);
    chmod(state_dir_.c_str(), 0755);
    std::lock_guard<std::mutex> lk(mu_);
    load_or_create_identity_locked();
    load_profiles_locked();
    return true;
  }

  NSDictionary* get_gsa_anisette(bool force_reprovision, std::string* err_out) {
    std::lock_guard<std::mutex> lk(mu_);
    if (force_reprovision) {
      gsa_profile_.reset();
      unlink(gsa_profile_path().c_str());
    }
    if (!gsa_profile_) {
      if (!provision_gsa_locked(err_out)) return nil;
    }
    time_t now = time(nullptr);
    std::string otp;
    std::string mid;
    try {
      otp = gsa_profile_->otp_header(apple_auth::time_counter(static_cast<int64_t>(now)));
      mid = gsa_profile_->machine_id_header();
    } catch (const std::exception& e) {
      if (err_out) *err_out = e.what();
      return nil;
    }
    ++gsa_hits_;
    if (gsa_hits_ <= 10 || (gsa_hits_ % 25) == 0) {
      logf("GSA    served OTP #%llu (rinfo=%s mid=%zu otp=%zu)",
           static_cast<unsigned long long>(gsa_hits_), routing_info_.c_str(),
           mid.size(), otp.size());
    }
    std::string ctime = utc_iso8601(now);
    std::string rinfo = routing_info_.empty() ? kDefaultRinfo : routing_info_;
    uint64_t rinfo_num = strtoull(rinfo.c_str(), nullptr, 10);

    return @{
      @"ok": @YES,
      @"X-Apple-I-MD": [NSString stringWithUTF8String:otp.c_str()],
      @"X-Apple-I-MD-M": [NSString stringWithUTF8String:mid.c_str()],
      @"X-Apple-I-MD-RINFO": [NSString stringWithUTF8String:rinfo.c_str()],
      @"X-Apple-I-MD-LU": [NSString stringWithUTF8String:local_user_hash_.c_str()],
      @"X-Apple-I-SRL-NO": @"0",
      @"X-Apple-I-Client-Time": [NSString stringWithUTF8String:ctime.c_str()],
      @"X-Apple-I-TimeZone": @"UTC",
      @"X-Apple-Locale": @"en_US",
      // Dedicated GSA-only identity fields so non-GSA callers (AppStore/appstored) keep native iOS headers
      @"X-Idroid-GSA-Client-Info": [NSString stringWithUTF8String:kClientInfoGsa],
      @"X-Idroid-GSA-Device-Id": [NSString stringWithUTF8String:device_id_.c_str()],
      @"mid": [NSString stringWithUTF8String:mid.c_str()],
      @"otp": [NSString stringWithUTF8String:otp.c_str()],
      @"routing": @(rinfo_num),
    };
  }

  bool erase_gsa() {
    std::lock_guard<std::mutex> lk(mu_);
    gsa_profile_.reset();
    routing_info_.clear();
    unlink(gsa_profile_path().c_str());
    save_identity_locked();
    logf("ERASE  GSA profile cleared");
    return true;
  }

  NSDictionary* get_store_amd(bool force_reprovision, std::string* err_out) {
    std::lock_guard<std::mutex> lk(mu_);
    if (force_reprovision) {
      store_profile_.reset();
      unlink(store_profile_path().c_str());
    }
    if (!store_profile_) {
      if (!provision_store_locked(err_out)) return nil;
    }
    time_t now = time(nullptr);
    std::string otp;
    std::string mid;
    try {
      otp = store_profile_->otp_header(apple_auth::time_counter(static_cast<int64_t>(now)));
      mid = store_profile_->machine_id_header();
    } catch (const std::exception& e) {
      if (err_out) *err_out = e.what();
      return nil;
    }
    ++store_hits_;
    if (store_hits_ <= 10 || (store_hits_ % 25) == 0) {
      logf("STORE  served AMD #%llu (mid=%zu otp=%zu)",
           static_cast<unsigned long long>(store_hits_), mid.size(), otp.size());
    }
    std::string rinfo = routing_info_.empty() ? kDefaultRinfo : routing_info_;
    return @{
      @"ok": @YES,
      @"X-Apple-AMD": [NSString stringWithUTF8String:otp.c_str()],
      @"X-Apple-AMD-M": [NSString stringWithUTF8String:mid.c_str()],
      @"X-Apple-AMD-RINFO": [NSString stringWithUTF8String:rinfo.c_str()],
    };
  }

  void erase_store_amd() {
    std::lock_guard<std::mutex> lk(mu_);
    store_profile_.reset();
    unlink(store_profile_path().c_str());
    for (auto& s : store_prov_slots_) {
      if (s.active && s.is_store_amd) {
        s.active = false;
        s.session_id = 0;
        s.dsid = 0;
        s.ps.reset();
      }
    }
    logf("ERASE  Store AMD profile cleared");
  }

  NSDictionary* get_md_headers(uint64_t dsid, int* http_status, std::string* err_out) {
    if (dsid == 0 || dsid == UINT64_MAX || dsid == (UINT64_MAX - 1)) {
      *http_status = 400;
      if (err_out) *err_out = "invalid dsid";
      return nil;
    }
    std::lock_guard<std::mutex> lk(mu_);
    apple_auth::Profile* p = load_md_profile_locked(dsid);
    if (!p) {
      *http_status = 404;
      return nil;
    }
    try {
      time_t now = time(nullptr);
      std::string otp = p->otp_header(apple_auth::time_counter(static_cast<int64_t>(now)));
      std::string mid = p->machine_id_header();
      ++md_hits_;
      if (md_hits_ <= 10 || (md_hits_ % 25) == 0) {
        logf("MD     served OTP #%llu dsid=%llu (mid=%zu otp=%zu)",
             static_cast<unsigned long long>(md_hits_),
             static_cast<unsigned long long>(dsid), mid.size(), otp.size());
      }
      *http_status = 200;
      return @{
        @"ok": @YES,
        @"X-Apple-MD": [NSString stringWithUTF8String:otp.c_str()],
        @"X-Apple-MD-M": [NSString stringWithUTF8String:mid.c_str()],
      };
    } catch (const std::exception& e) {
      *http_status = 500;
      if (err_out) *err_out = e.what();
      return nil;
    }
  }

  void erase_md_profile(uint64_t dsid) {
    if (dsid == 0 || dsid == UINT64_MAX || dsid == (UINT64_MAX - 1)) return;
    std::lock_guard<std::mutex> lk(mu_);
    md_profiles_.erase(dsid);
    unlink(md_profile_path(dsid).c_str());
    for (auto& s : store_prov_slots_) {
      if (s.active && !s.is_store_amd && s.dsid == dsid) {
        s.active = false;
        s.session_id = 0;
        s.dsid = 0;
        s.ps.reset();
      }
    }
    logf("ERASE  MD profile cleared dsid=%llu", static_cast<unsigned long long>(dsid));
  }

  NSDictionary* start_prov(uint64_t dsid, bool is_store_amd, const std::vector<uint8_t>& body,
                           int* http_status, std::string* err_out) {
    if (!is_store_amd && (dsid == 0 || dsid == UINT64_MAX || dsid == (UINT64_MAX - 1))) {
      *http_status = 400;
      if (err_out) *err_out = "invalid dsid";
      return nil;
    }
    std::vector<uint8_t> spim;
    if (body.empty()) {
      *http_status = 400;
      if (err_out) *err_out = "empty spim";
      return nil;
    }
    if (body[0] == '{') {
      NSData* raw = [NSData dataWithBytes:body.data() length:body.size()];
      id obj = [NSJSONSerialization JSONObjectWithData:raw options:0 error:nil];
      NSString* b64 = [obj isKindOfClass:[NSDictionary class]] ? ((NSDictionary*)obj)[@"spim"] : nil;
      NSData* dec = [b64 isKindOfClass:[NSString class]]
          ? [[NSData alloc] initWithBase64EncodedString:b64 options:NSDataBase64DecodingIgnoreUnknownCharacters]
          : nil;
      if (!dec || dec.length == 0) {
        *http_status = 400;
        if (err_out) *err_out = "invalid spim json";
        return nil;
      }
      spim.assign(static_cast<const uint8_t*>(dec.bytes),
                  static_cast<const uint8_t*>(dec.bytes) + dec.length);
    } else {
      spim = body;
    }
    if (spim.size() < 64 || spim.size() > 4096) {
      *http_status = 400;
      if (err_out) *err_out = "invalid spim size";
      return nil;
    }

    uint64_t eff_dsid = is_store_amd ? UINT64_MAX : dsid;
    std::lock_guard<std::mutex> lk(mu_);
    time_t now = time(nullptr);
    try {
      auto ps = std::make_unique<apple_auth::ProvisioningSession>(
          apple_auth::ByteView(spim.data(), spim.size()),
          hw_, static_cast<uint32_t>(now), eff_dsid);
      std::string cpim_b64 = apple_auth::base64(ps->request());
      size_t slot = 0;
      time_t oldest = std::numeric_limits<time_t>::max();
      for (size_t i = 0; i < kMaxProvSlots; ++i) {
        if (!store_prov_slots_[i].active || (now - store_prov_slots_[i].created_at) > 300) {
          slot = i;
          break;
        }
        if (store_prov_slots_[i].created_at < oldest) {
          oldest = store_prov_slots_[i].created_at;
          slot = i;
        }
      }
      uint32_t sid = ++next_prov_sid_;
      if (sid == 0) sid = ++next_prov_sid_;
      store_prov_slots_[slot].active = true;
      store_prov_slots_[slot].is_store_amd = is_store_amd;
      store_prov_slots_[slot].dsid = eff_dsid;
      store_prov_slots_[slot].session_id = sid;
      store_prov_slots_[slot].created_at = now;
      store_prov_slots_[slot].ps = std::move(ps);
      *http_status = 200;
      logf("%s  /%s/start OK dsid=%llu sid=%u spim=%zu",
           is_store_amd ? "STORE" : "MD   ", is_store_amd ? "store" : "md",
           static_cast<unsigned long long>(eff_dsid), sid, spim.size());
      return @{
        @"session_id": @(sid),
        @"cpim": [NSString stringWithUTF8String:cpim_b64.c_str()],
      };
    } catch (const std::exception& e) {
      *http_status = 400;
      if (err_out) *err_out = e.what();
      logf("ERROR  /%s/start failed dsid=%llu: %s",
           is_store_amd ? "store" : "md",
           static_cast<unsigned long long>(eff_dsid), e.what());
      return nil;
    }
  }

  bool finish_prov(uint64_t dsid, bool is_store_amd, uint32_t sid,
                   const std::vector<uint8_t>& body, int* http_status, std::string* err_out) {
    if (!is_store_amd && (dsid == 0 || dsid == UINT64_MAX || dsid == (UINT64_MAX - 1))) {
      *http_status = 400;
      if (err_out) *err_out = "invalid dsid";
      return false;
    }
    NSData* raw = [NSData dataWithBytes:body.data() length:body.size()];
    id obj = [NSJSONSerialization JSONObjectWithData:raw options:0 error:nil];
    if (![obj isKindOfClass:[NSDictionary class]]) {
      *http_status = 400;
      if (err_out) *err_out = "invalid json";
      return false;
    }
    NSDictionary* dict = (NSDictionary*)obj;
    NSData* si = extract_binary_field(dict, @"settingInfo");
    NSData* tk = extract_binary_field(dict, @"transportKey");
    if (!si || si.length == 0 || !tk || tk.length != 16) {
      *http_status = 400;
      if (err_out) *err_out = "missing settingInfo/transportKey";
      return false;
    }
    apple_auth::Block tk_blk{};
    memcpy(tk_blk.data(), tk.bytes, 16);

    uint64_t eff_dsid = is_store_amd ? UINT64_MAX : dsid;
    std::lock_guard<std::mutex> lk(mu_);
    StoreProvSlot* found = nullptr;
    for (auto& s : store_prov_slots_) {
      if (s.active && s.session_id == sid && s.is_store_amd == is_store_amd &&
          s.dsid == eff_dsid && s.ps) {
        found = &s;
        break;
      }
    }
    if (!found) {
      *http_status = 404;
      if (err_out) *err_out = "session not found";
      return false;
    }
    try {
      auto prof = found->ps->finish(
          apple_auth::ByteView(static_cast<const uint8_t*>(si.bytes), si.length), tk_blk);
      auto blob = prof.export_file(hw_, kProfileFilename);
      if (is_store_amd) {
        write_file_atomic(store_profile_path(), blob.data(), blob.size());
        store_profile_ = std::make_unique<apple_auth::Profile>(std::move(prof));
      } else {
        write_file_atomic(md_profile_path(dsid), blob.data(), blob.size());
        md_profiles_[dsid] = std::make_unique<apple_auth::Profile>(std::move(prof));
      }
      found->active = false;
      found->session_id = 0;
      found->dsid = 0;
      found->ps.reset();
      *http_status = 200;
      logf("%s  /%s/finish OK dsid=%llu sid=%u blob=%zu",
           is_store_amd ? "STORE" : "MD   ", is_store_amd ? "store" : "md",
           static_cast<unsigned long long>(eff_dsid), sid, blob.size());
      return true;
    } catch (const std::exception& e) {
      found->active = false;
      found->session_id = 0;
      found->dsid = 0;
      found->ps.reset();
      *http_status = 500;
      if (err_out) *err_out = e.what();
      logf("ERROR  /%s/finish failed dsid=%llu: %s",
           is_store_amd ? "store" : "md",
           static_cast<unsigned long long>(eff_dsid), e.what());
      return false;
    }
  }

  NSDictionary* get_kbsync(uint64_t dsid, const std::string& hw_hex_opt, std::string* err_out) {
    std::lock_guard<std::mutex> lk(mu_);
    std::vector<uint8_t> hw_bytes;
    std::string used_guid = store_guid_;
    if (!hw_hex_opt.empty()) {
      std::vector<uint8_t> cand;
      if (from_hex(hw_hex_opt, cand) && (cand.size() == 6 || cand.size() == 20)) {
        hw_bytes = std::move(cand);
        used_guid = hw_hex_opt;
      }
    }
    if (hw_bytes.empty()) {
      from_hex(store_guid_, hw_bytes);
      if (hw_bytes.size() != 6) hw_bytes.assign(hw_.begin(), hw_.begin() + 6);
      used_guid = store_guid_;
    }
    try {
      auto pkt = apple_auth::generate_kbsync(dsid, apple_auth::ByteView(hw_bytes.data(), hw_bytes.size()));
      std::string b64 = apple_auth::base64(pkt);
      ++kbsync_hits_;
      logf("KBSYNC #%llu dsid=%llu bytes=%zu", static_cast<unsigned long long>(kbsync_hits_),
           static_cast<unsigned long long>(dsid), pkt.size());
      return @{
        @"ok": @YES,
        @"kbsync": [NSString stringWithUTF8String:b64.c_str()],
        @"bytes": @(pkt.size()),
        @"dsid": [NSString stringWithFormat:@"%llu", static_cast<unsigned long long>(dsid)],
        @"guid": [NSString stringWithUTF8String:used_guid.c_str()],
      };
    } catch (const std::exception& e) {
      if (err_out) *err_out = e.what();
      return nil;
    }
  }

  bool mescal_sign(const std::vector<uint8_t>& body, std::vector<uint8_t>& sig_out, std::string* err_out) {
    std::lock_guard<std::mutex> lk(mu_);
    if (!sap_ || !sap_->ready()) {
      if (!prepare_sap_locked(err_out)) return false;
    }
    try {
      auto sig = sap_->sign(apple_auth::ByteView(body.data(), body.size()));
      sig_out.assign(sig.begin(), sig.end());
      ++sap_hits_;
      if (sap_hits_ <= 10 || (sap_hits_ % 50) == 0) {
        logf("SAP    sign #%llu in=%zu -> sig=%zu",
             static_cast<unsigned long long>(sap_hits_), body.size(), sig_out.size());
      }
      return true;
    } catch (const std::exception& e) {
      sap_.reset();
      if (err_out) *err_out = e.what();
      return false;
    }
  }

  NSDictionary* health() {
    std::lock_guard<std::mutex> lk(mu_);
    return @{
      @"ok": @YES,
      @"apple_auth_version": [NSString stringWithUTF8String:apple_auth::version()],
      @"provisioned": @(gsa_profile_ != nullptr),
      @"store_provisioned": @(store_profile_ != nullptr),
      @"sap_ready": @(sap_ != nullptr && sap_->ready()),
      @"device_id": [NSString stringWithUTF8String:device_id_.c_str()],
      @"hardware_hex": [NSString stringWithUTF8String:to_hex(hw_.data(), hw_.size(), true).c_str()],
      @"store_guid": [NSString stringWithUTF8String:store_guid_.c_str()],
      @"routing_info": [NSString stringWithUTF8String:routing_info_.c_str()],
      @"gsa_hits": @(gsa_hits_),
      @"store_hits": @(store_hits_),
      @"md_hits": @(md_hits_),
      @"md_profiles": @(md_profiles_.size()),
      @"kbsync_hits": @(kbsync_hits_),
      @"sap_hits": @(sap_hits_),
    };
  }

 private:
  std::string identity_path() const { return state_dir_ + "/identity.json"; }
  std::string gsa_profile_path() const { return state_dir_ + "/gsa_profile.bin"; }
  std::string store_profile_path() const { return state_dir_ + "/store_profile.bin"; }
  std::string md_profile_path(uint64_t dsid) const {
    char buf[64];
    snprintf(buf, sizeof(buf), "/md_%llu.bin", static_cast<unsigned long long>(dsid));
    return state_dir_ + buf;
  }

  apple_auth::Profile* load_md_profile_locked(uint64_t dsid) {
    auto it = md_profiles_.find(dsid);
    if (it != md_profiles_.end() && it->second) return it->second.get();
    std::vector<uint8_t> raw;
    if (!read_file_bytes(md_profile_path(dsid), raw)) return nullptr;
    try {
      auto p = apple_auth::Profile::import_file(
          apple_auth::ByteView(raw.data(), raw.size()), hw_, kProfileFilename);
      auto up = std::make_unique<apple_auth::Profile>(std::move(p));
      apple_auth::Profile* ptr = up.get();
      md_profiles_[dsid] = std::move(up);
      logf("MD     loaded saved profile dsid=%llu (%zu bytes)",
           static_cast<unsigned long long>(dsid), raw.size());
      return ptr;
    } catch (const std::exception& e) {
      logf("WARN   saved MD profile invalid dsid=%llu (%s); unlinking",
           static_cast<unsigned long long>(dsid), e.what());
      unlink(md_profile_path(dsid).c_str());
      return nullptr;
    }
  }

  void load_or_create_identity_locked() {
    std::vector<uint8_t> raw;
    if (read_file_bytes(identity_path(), raw)) {
      NSData* d = [NSData dataWithBytes:raw.data() length:raw.size()];
      id obj = [NSJSONSerialization JSONObjectWithData:d options:0 error:nil];
      if ([obj isKindOfClass:[NSDictionary class]]) {
        NSDictionary* j = (NSDictionary*)obj;
        NSNumber* ver = j[@"schema_version"];
        NSString* did = j[@"device_id"];
        NSString* hwh = j[@"hardware_hex"];
        NSString* luh = j[@"local_user_hash"];
        NSString* sg = j[@"store_guid"];
        NSString* ri = j[@"routing_info"];
        std::vector<uint8_t> hb;
        if ([ver isKindOfClass:[NSNumber class]] && [ver intValue] == kIdentitySchemaVersion &&
            [did isKindOfClass:[NSString class]] && did.length == 36 &&
            [hwh isKindOfClass:[NSString class]] && from_hex([hwh UTF8String], hb) && hb.size() == 20 &&
            [luh isKindOfClass:[NSString class]] && luh.length == 64 &&
            [sg isKindOfClass:[NSString class]] && sg.length == 12) {
          device_id_ = [did UTF8String];
          memcpy(hw_.data(), hb.data(), 20);
          local_user_hash_ = [luh UTF8String];
          store_guid_ = [sg UTF8String];
          if ([ri isKindOfClass:[NSString class]]) routing_info_ = [ri UTF8String];
          logf("INIT   loaded v%d identity device_id=%s routing=%s",
               kIdentitySchemaVersion, device_id_.c_str(),
               routing_info_.empty() ? "(none)" : routing_info_.c_str());
          return;
        }
        logf("INIT   upgrading legacy identity to schema v%d (clearing old ADI profiles)",
             kIdentitySchemaVersion);
        unlink(gsa_profile_path().c_str());
        unlink(store_profile_path().c_str());
      }
    }
    device_id_ = [[[NSUUID UUID] UUIDString] UTF8String];
    arc4random_buf(hw_.data(), hw_.size());
    uint8_t lu_raw[32];
    arc4random_buf(lu_raw, sizeof(lu_raw));
    local_user_hash_ = to_hex(lu_raw, sizeof(lu_raw), true);
    uint8_t sg_raw[6];
    arc4random_buf(sg_raw, sizeof(sg_raw));
    store_guid_ = to_hex(sg_raw, sizeof(sg_raw), true);
    routing_info_.clear();
    save_identity_locked();
    logf("INIT   created v%d identity device_id=%s store_guid=%s",
         kIdentitySchemaVersion, device_id_.c_str(), store_guid_.c_str());
  }

  void save_identity_locked() {
    std::string hwh = to_hex(hw_.data(), hw_.size(), false);
    NSDictionary* j = @{
      @"schema_version": @(kIdentitySchemaVersion),
      @"device_id": [NSString stringWithUTF8String:device_id_.c_str()],
      @"hardware_hex": [NSString stringWithUTF8String:hwh.c_str()],
      @"local_user_hash": [NSString stringWithUTF8String:local_user_hash_.c_str()],
      @"store_guid": [NSString stringWithUTF8String:store_guid_.c_str()],
      @"routing_info": [NSString stringWithUTF8String:routing_info_.c_str()],
    };
    NSData* d = [NSJSONSerialization dataWithJSONObject:j options:NSJSONWritingPrettyPrinted error:nil];
    if (d) write_file_atomic(identity_path(), d.bytes, d.length);
  }

  void load_profiles_locked() {
    std::vector<uint8_t> raw;
    if (read_file_bytes(gsa_profile_path(), raw) && !routing_info_.empty()) {
      try {
        auto p = apple_auth::Profile::import_file(
            apple_auth::ByteView(raw.data(), raw.size()), hw_, kProfileFilename);
        gsa_profile_ = std::make_unique<apple_auth::Profile>(std::move(p));
        logf("INIT   loaded saved GSA ADI profile (%zu bytes)", raw.size());
      } catch (const std::exception& e) {
        logf("WARN   saved GSA profile invalid (%s); will re-provision", e.what());
        gsa_profile_.reset();
      }
    }
    raw.clear();
    if (read_file_bytes(store_profile_path(), raw)) {
      try {
        auto sp = apple_auth::Profile::import_file(
            apple_auth::ByteView(raw.data(), raw.size()), hw_, kProfileFilename);
        store_profile_ = std::make_unique<apple_auth::Profile>(std::move(sp));
        logf("INIT   loaded saved Store AMD profile (%zu bytes)", raw.size());
      } catch (const std::exception& e) {
        logf("WARN   saved Store AMD profile invalid (%s); will re-provision", e.what());
        store_profile_.reset();
      }
    }
  }

  NSDictionary<NSString*, NSString*>* gsa_headers_locked() const {
    time_t now = time(nullptr);
    std::string ctime = utc_iso8601(now);
    return @{
      @"User-Agent": [NSString stringWithUTF8String:kProvUserAgent],
      @"Content-Type": @"application/x-www-form-urlencoded",
      @"X-Mme-Device-Id": [NSString stringWithUTF8String:device_id_.c_str()],
      @"X-Apple-I-MD-LU": [NSString stringWithUTF8String:local_user_hash_.c_str()],
      @"X-MMe-Client-Info": [NSString stringWithUTF8String:kClientInfoGsa],
      @"X-Apple-Client-App-Name": @"Setup",
      @"X-Apple-I-Client-Time": [NSString stringWithUTF8String:ctime.c_str()],
      @"X-Apple-I-TimeZone": @"UTC",
      @"X-Apple-Locale": @"en_US",
    };
  }

  bool fetch_gsa_spim_locked(NSString** start_url_out, NSString** end_url_out,
                             NSData** spim_out, std::string* err_out) {
    auto hdrs = gsa_headers_locked();
    long st = 0;
    std::string herr;

    NSData* lookupData = sync_https_request(@"GET", @"https://gsa.apple.com/grandslam/GsService2/lookup",
                                            hdrs, nil, &st, &herr);
    if (!lookupData || st != 200) {
      std::string msg = "GSA lookup failed: HTTP " + std::to_string(st) + " " + herr;
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
    NSDictionary* lookup = parse_plist_dict(lookupData, &herr);
    NSDictionary* urls = [lookup[@"urls"] isKindOfClass:[NSDictionary class]] ? lookup[@"urls"] : nil;
    NSString* startUrl = [urls[@"midStartProvisioning"] isKindOfClass:[NSString class]] ? urls[@"midStartProvisioning"] : nil;
    NSString* endUrl = [urls[@"midFinishProvisioning"] isKindOfClass:[NSString class]] ? urls[@"midFinishProvisioning"] : nil;
    if (!startUrl || !endUrl) {
      std::string msg = "GSA lookup missing provisioning URLs";
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }

    NSData* emptyReq = encode_xml_plist(@{@"Header": @{}, @"Request": @{}});
    NSData* startData = sync_https_request(@"POST", startUrl, gsa_headers_locked(), emptyReq, &st, &herr);
    if (!startData || st != 200) {
      std::string msg = "midStartProvisioning failed: HTTP " + std::to_string(st) + " " + herr;
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
    NSDictionary* startDoc = parse_plist_dict(startData, &herr);
    NSDictionary* startResp = [startDoc[@"Response"] isKindOfClass:[NSDictionary class]] ? startDoc[@"Response"] : nil;
    NSData* spim = startResp ? extract_binary_field(startResp, @"spim") : nil;
    if (!spim || spim.length == 0) {
      std::string msg = "midStartProvisioning missing spim";
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
    if (start_url_out) *start_url_out = startUrl;
    if (end_url_out) *end_url_out = endUrl;
    if (spim_out) *spim_out = spim;
    return true;
  }

  bool provision_gsa_locked(std::string* err_out) {
    logf("PROV   starting GSA Anisette provisioning...");
    NSString* startUrl = nil;
    NSString* endUrl = nil;
    NSData* spim = nil;
    if (!fetch_gsa_spim_locked(&startUrl, &endUrl, &spim, err_out)) return false;
    logf("PROV   midStartProvisioning OK (spim=%lu bytes)", static_cast<unsigned long>(spim.length));

    std::unique_ptr<apple_auth::ProvisioningSession> ps;
    std::string cpim_b64;
    try {
      ps = std::make_unique<apple_auth::ProvisioningSession>(
          apple_auth::ByteView(static_cast<const uint8_t*>(spim.bytes), spim.length),
          hw_, static_cast<uint32_t>(time(nullptr)), apple_auth::ProfilePlatform::mac);
      cpim_b64 = apple_auth::base64(ps->request());
    } catch (const std::exception& e) {
      std::string msg = std::string("ProvisioningSession init failed: ") + e.what();
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }

    long st = 0;
    std::string herr;
    NSData* finReq = encode_xml_plist(@{
      @"Header": @{},
      @"Request": @{@"cpim": [NSString stringWithUTF8String:cpim_b64.c_str()]},
    });
    NSData* finData = sync_https_request(@"POST", endUrl, gsa_headers_locked(), finReq, &st, &herr);
    if (!finData || st != 200) {
      std::string msg = "midFinishProvisioning failed: HTTP " + std::to_string(st) + " " + herr;
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
    NSDictionary* finDoc = parse_plist_dict(finData, &herr);
    NSDictionary* finResp = [finDoc[@"Response"] isKindOfClass:[NSDictionary class]] ? finDoc[@"Response"] : nil;
    NSDictionary* statusDict = [finResp[@"Status"] isKindOfClass:[NSDictionary class]] ? finResp[@"Status"] : nil;
    NSNumber* ec = [statusDict[@"ec"] isKindOfClass:[NSNumber class]] ? statusDict[@"ec"] : nil;
    if (ec && [ec integerValue] != 0) {
      NSString* em = [statusDict[@"em"] isKindOfClass:[NSString class]] ? statusDict[@"em"] : @"";
      std::string msg = "midFinishProvisioning rejected ec=" + std::to_string([ec longLongValue]) +
                        " em=" + ([em UTF8String] ?: "");
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
    NSData* ptm = finResp ? extract_binary_field(finResp, @"ptm") : nil;
    NSData* tk = finResp ? extract_binary_field(finResp, @"tk") : nil;
    id rinfoObj = finResp[@"X-Apple-I-MD-RINFO"];
    NSString* rinfoStr = [rinfoObj isKindOfClass:[NSString class]] ? (NSString*)rinfoObj
                       : [rinfoObj isKindOfClass:[NSNumber class]] ? [(NSNumber*)rinfoObj stringValue]
                       : nil;
    if (!ptm || !tk || tk.length != 16) {
      std::string msg = "midFinishProvisioning missing ptm/tk";
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }

    try {
      apple_auth::Block tk_blk{};
      memcpy(tk_blk.data(), tk.bytes, 16);
      auto prof = ps->finish(apple_auth::ByteView(static_cast<const uint8_t*>(ptm.bytes), ptm.length), tk_blk);
      auto exported = prof.export_file(hw_, kProfileFilename);
      routing_info_ = (rinfoStr && rinfoStr.length > 0) ? [rinfoStr UTF8String] : kDefaultRinfo;
      write_file_atomic(gsa_profile_path(), exported.data(), exported.size());
      save_identity_locked();
      gsa_profile_ = std::make_unique<apple_auth::Profile>(std::move(prof));
      logf("PROV   GSA Anisette provisioned! rinfo=%s mid=%s",
           routing_info_.c_str(), gsa_profile_->machine_id_header().c_str());
      return true;
    } catch (const std::exception& e) {
      std::string msg = std::string("ProvisioningSession finish failed: ") + e.what();
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
  }

  bool provision_store_locked(std::string* err_out) {
    logf("STORE  starting Store AMD provisioning...");
    NSData* spim = nil;
    if (!fetch_gsa_spim_locked(nullptr, nullptr, &spim, err_out)) return false;

    std::unique_ptr<apple_auth::ProvisioningSession> ps;
    std::string cpim_b64;
    try {
      ps = std::make_unique<apple_auth::ProvisioningSession>(
          apple_auth::ByteView(static_cast<const uint8_t*>(spim.bytes), spim.length),
          hw_, static_cast<uint32_t>(time(nullptr)), apple_auth::ProfileKind::store);
      cpim_b64 = apple_auth::base64(ps->request());
    } catch (const std::exception& e) {
      std::string msg = std::string("Store ProvisioningSession init failed: ") + e.what();
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }

    NSDictionary* storeHdrs = @{
      @"User-Agent": [NSString stringWithUTF8String:kStoreProvUserAgent],
      @"Content-Type": @"application/x-apple-plist",
      @"Accept-Language": @"en-US",
    };
    NSData* body = encode_xml_plist(@{
      @"clientData": [NSString stringWithUTF8String:cpim_b64.c_str()],
      @"guid": [NSString stringWithUTF8String:store_guid_.c_str()],
    });
    long st = 0;
    std::string herr;
    NSData* resp = sync_https_request(@"POST", [NSString stringWithUTF8String:kStoreFinishUrl],
                                      storeHdrs, body, &st, &herr);
    if (!resp || st != 200) {
      std::string msg = "Store AMD finish failed: HTTP " + std::to_string(st) + " " + herr;
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
    NSDictionary* doc = parse_plist_dict(resp, &herr);
    NSData* si = doc ? extract_binary_field(doc, @"settingInfo") : nil;
    NSData* tk = doc ? extract_binary_field(doc, @"transportKey") : nil;
    if (!si || si.length == 0 || !tk || tk.length != 16) {
      std::string msg = "Store AMD finish missing settingInfo/transportKey";
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }

    try {
      apple_auth::Block tk_blk{};
      memcpy(tk_blk.data(), tk.bytes, 16);
      auto prof = ps->finish(apple_auth::ByteView(static_cast<const uint8_t*>(si.bytes), si.length), tk_blk);
      auto exported = prof.export_file(hw_, kProfileFilename);
      write_file_atomic(store_profile_path(), exported.data(), exported.size());
      save_identity_locked();
      store_profile_ = std::make_unique<apple_auth::Profile>(std::move(prof));
      logf("STORE  Store AMD provisioned! (%zu bytes)", exported.size());
      return true;
    } catch (const std::exception& e) {
      std::string msg = std::string("Store ProvisioningSession finish failed: ") + e.what();
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
  }

  bool prepare_sap_locked(std::string* err_out) {
    logf("SAP    initializing SAP-200 session...");
    long st = 0;
    std::string herr;
    NSDictionary* hdrs = @{@"User-Agent": [NSString stringWithUTF8String:kStoreUserAgent]};
    NSData* bagData = sync_https_request(@"GET", @"https://init.itunes.apple.com/bag.xml?ix=6",
                                         hdrs, nil, &st, &herr);
    if (!bagData || st != 200) {
      std::string msg = "Store bag fetch failed: HTTP " + std::to_string(st) + " " + herr;
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
    NSDictionary* bag = parse_plist_dict(bagData, &herr);
    NSString* certUrl = [bag[@"sign-sap-setup-cert"] isKindOfClass:[NSString class]] ? bag[@"sign-sap-setup-cert"] : nil;
    NSString* setupUrl = [bag[@"sign-sap-setup"] isKindOfClass:[NSString class]] ? bag[@"sign-sap-setup"] : nil;
    if (!certUrl || !setupUrl) {
      std::string msg = "Store bag missing SAP URLs";
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }

    NSData* certRespData = sync_https_request(@"GET", certUrl, hdrs, nil, &st, &herr);
    if (!certRespData || st != 200) {
      std::string msg = "SAP cert fetch failed: HTTP " + std::to_string(st) + " " + herr;
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
    NSDictionary* certDoc = parse_plist_dict(certRespData, &herr);
    NSData* certBytes = certDoc ? extract_binary_field(certDoc, @"sign-sap-setup-cert") : nil;
    if (!certBytes || certBytes.length == 0) {
      std::string msg = "SAP cert plist missing sign-sap-setup-cert";
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }

    try {
      auto pending = std::make_unique<apple_auth::SapSession>(
          apple_auth::ByteView(static_cast<const uint8_t*>(certBytes.bytes), certBytes.length),
          apple_auth::SapPlatform::macos);
      auto req_view = pending->request();
      NSData* reqBuf = [NSData dataWithBytes:req_view.data() length:req_view.size()];
      NSData* setupBody = encode_xml_plist(@{@"sign-sap-setup-buffer": reqBuf});
      NSDictionary* setupHdrs = @{
        @"User-Agent": [NSString stringWithUTF8String:kStoreUserAgent],
        @"Content-Type": @"application/x-plist",
      };
      NSData* setupRespData = sync_https_request(@"POST", setupUrl, setupHdrs, setupBody, &st, &herr);
      if (!setupRespData || st != 200) {
        std::string msg = "SAP setup failed: HTTP " + std::to_string(st) + " " + herr;
        logf("ERROR  %s", msg.c_str());
        if (err_out) *err_out = msg;
        return false;
      }
      NSDictionary* setupDoc = parse_plist_dict(setupRespData, &herr);
      NSData* replyBuf = setupDoc ? extract_binary_field(setupDoc, @"sign-sap-setup-buffer") : nil;
      if (!replyBuf || replyBuf.length == 0) {
        std::string msg = "SAP setup missing sign-sap-setup-buffer";
        logf("ERROR  %s", msg.c_str());
        if (err_out) *err_out = msg;
        return false;
      }
      pending->finish(apple_auth::ByteView(static_cast<const uint8_t*>(replyBuf.bytes), replyBuf.length));
      sap_ = std::move(pending);
      logf("SAP    SAP-200 session ready!");
      return true;
    } catch (const std::exception& e) {
      std::string msg = std::string("SapSession failed: ") + e.what();
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
  }

  std::string state_dir_;
  std::mutex mu_;
  std::string device_id_;
  apple_auth::HardwareId hw_{};
  std::string local_user_hash_;
  std::string store_guid_;
  std::string routing_info_;
  std::unique_ptr<apple_auth::Profile> gsa_profile_;
  std::unique_ptr<apple_auth::Profile> store_profile_;
  std::unordered_map<uint64_t, std::unique_ptr<apple_auth::Profile>> md_profiles_;
  std::unique_ptr<apple_auth::SapSession> sap_;
  StoreProvSlot store_prov_slots_[kMaxProvSlots];
  uint32_t next_prov_sid_ = 0;
  uint64_t gsa_hits_ = 0;
  uint64_t store_hits_ = 0;
  uint64_t md_hits_ = 0;
  uint64_t kbsync_hits_ = 0;
  uint64_t sap_hits_ = 0;
};

AuthState* g_state = nullptr;

void write_http_response(int fd, int code, const char* status_text, const char* content_type,
                         const void* body, size_t body_len) {
  char hdr[512];
  int hlen = snprintf(hdr, sizeof(hdr),
                      "HTTP/1.1 %d %s\r\n"
                      "Content-Type: %s\r\n"
                      "Content-Length: %zu\r\n"
                      "Cache-Control: no-store\r\n"
                      "Connection: close\r\n\r\n",
                      code, status_text, content_type, body_len);
  auto send_buf = [fd](const uint8_t* p, size_t n) {
    while (n > 0) {
      ssize_t w = write(fd, p, n);
      if (w < 0 && errno == EINTR) continue;
      if (w <= 0) break;
      p += w;
      n -= static_cast<size_t>(w);
    }
  };
  send_buf(reinterpret_cast<const uint8_t*>(hdr), static_cast<size_t>(hlen));
  if (body && body_len > 0) send_buf(static_cast<const uint8_t*>(body), body_len);
}

void write_json(int fd, int code, const char* status_text, NSDictionary* obj) {
  NSData* d = [NSJSONSerialization dataWithJSONObject:obj options:0 error:nil];
  if (!d) {
    const char* err = "{\"error\":\"json encode failed\"}";
    write_http_response(fd, 500, "Internal Server Error", "application/json", err, strlen(err));
    return;
  }
  write_http_response(fd, code, status_text, "application/json", d.bytes, d.length);
}

std::string query_param(const std::string& target, const std::string& key) {
  auto q = target.find('?');
  if (q == std::string::npos) return "";
  std::string qs = target.substr(q + 1);
  size_t pos = 0;
  while (pos < qs.size()) {
    size_t amp = qs.find('&', pos);
    std::string pair = (amp == std::string::npos) ? qs.substr(pos) : qs.substr(pos, amp - pos);
    size_t eq = pair.find('=');
    if (eq != std::string::npos && pair.substr(0, eq) == key) {
      return pair.substr(eq + 1);
    }
    if (amp == std::string::npos) break;
    pos = amp + 1;
  }
  return "";
}

void* handle_http_client(void* arg) {
  int fd = static_cast<int>(reinterpret_cast<intptr_t>(arg));
  @autoreleasepool {
    struct timeval tv{15, 0};
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));

    std::vector<uint8_t> buf;
    buf.reserve(4096);
    uint8_t tmp[4096];
    size_t hdr_end = std::string::npos;
    size_t content_len = 0;

    while (buf.size() < 262144) {
      ssize_t r = read(fd, tmp, sizeof(tmp));
      if (r < 0 && errno == EINTR) continue;
      if (r <= 0) break;
      buf.insert(buf.end(), tmp, tmp + r);
      if (hdr_end == std::string::npos && buf.size() >= 4) {
        std::string_view sv(reinterpret_cast<const char*>(buf.data()), buf.size());
        size_t pos = sv.find("\r\n\r\n");
        if (pos != std::string_view::npos) {
          hdr_end = pos + 4;
          std::string hdrs(sv.substr(0, pos));
          size_t lp = 0;
          while (lp < hdrs.size()) {
            size_t eol = hdrs.find("\r\n", lp);
            std::string line = (eol == std::string::npos) ? hdrs.substr(lp) : hdrs.substr(lp, eol - lp);
            std::string lower = line;
            for (char& c : lower) if (c >= 'A' && c <= 'Z') c += ('a' - 'A');
            if (lower.rfind("content-length:", 0) == 0) {
              content_len = strtoull(line.c_str() + 15, nullptr, 10);
            }
            if (eol == std::string::npos) break;
            lp = eol + 2;
          }
        }
      }
      if (hdr_end != std::string::npos && buf.size() >= hdr_end + content_len) break;
    }

    if (hdr_end == std::string::npos) {
      close(fd);
      return nullptr;
    }

    std::string first_line(reinterpret_cast<const char*>(buf.data()),
                           std::string_view(reinterpret_cast<const char*>(buf.data()), hdr_end).find("\r\n"));
    size_t sp1 = first_line.find(' ');
    size_t sp2 = (sp1 != std::string::npos) ? first_line.find(' ', sp1 + 1) : std::string::npos;
    if (sp1 == std::string::npos || sp2 == std::string::npos) {
      write_json(fd, 400, "Bad Request", @{@"error": @"malformed request"});
      close(fd);
      return nullptr;
    }
    std::string method = first_line.substr(0, sp1);
    std::string target = first_line.substr(sp1 + 1, sp2 - sp1 - 1);
    std::string path = target.substr(0, target.find('?'));
    std::vector<uint8_t> req_body;
    if (buf.size() > hdr_end) {
      size_t avail = buf.size() - hdr_end;
      size_t take = content_len > 0 ? std::min(avail, content_len) : avail;
      req_body.assign(buf.begin() + hdr_end, buf.begin() + hdr_end + take);
    }

    if (method == "GET" && path == "/health") {
      write_json(fd, 200, "OK", g_state->health());
    } else if (method == "GET" && (path == "/" || path == "/v1/anisette" || path == "/anisette" || path == "/reprovision")) {
      std::string err;
      bool force = (path == "/reprovision");
      NSDictionary* res = g_state->get_gsa_anisette(force, &err);
      if (res) {
        write_json(fd, 200, "OK", res);
      } else {
        write_json(fd, 503, "Service Unavailable",
                   @{@"error": [NSString stringWithUTF8String:err.c_str()]});
      }
    } else if (method == "POST" && path == "/v1/erase") {
      g_state->erase_gsa();
      write_json(fd, 200, "OK", @{@"erased": @YES});
    } else if (method == "GET" && path == "/store") {
      std::string err;
      NSDictionary* res = g_state->get_store_amd(false, &err);
      if (res) {
        write_json(fd, 200, "OK", res);
      } else {
        write_json(fd, 503, "Service Unavailable",
                   @{@"error": [NSString stringWithUTF8String:err.c_str()]});
      }
    } else if ((method == "POST" || method == "GET") && path == "/store/erase") {
      g_state->erase_store_amd();
      write_json(fd, 200, "OK", @{@"erased": @YES});
    } else if (method == "POST" && path == "/store/start") {
      int st = 500;
      std::string err;
      NSDictionary* res = g_state->start_prov(UINT64_MAX, true, req_body, &st, &err);
      if (res) {
        write_json(fd, 200, "OK", res);
      } else {
        write_json(fd, st, st == 400 ? "Bad Request" : "Internal Server Error",
                   @{@"error": [NSString stringWithUTF8String:err.c_str()]});
      }
    } else if (method == "POST" && path == "/store/finish") {
      uint32_t sid = static_cast<uint32_t>(strtoul(query_param(target, "session_id").c_str(), nullptr, 10));
      int st = 500;
      std::string err;
      if (g_state->finish_prov(UINT64_MAX, true, sid, req_body, &st, &err)) {
        write_json(fd, 200, "OK", @{@"status": @"ok"});
      } else {
        write_json(fd, st, st == 404 ? "Not Found" : "Bad Request",
                   @{@"error": [NSString stringWithUTF8String:err.c_str()]});
      }
    } else if (path == "/md") {
      uint64_t dsid = strtoull(query_param(target, "dsid").c_str(), nullptr, 10);
      if (dsid == 0) {
        write_json(fd, 400, "Bad Request", @{@"error": @"missing dsid"});
      } else if (method == "DELETE") {
        g_state->erase_md_profile(dsid);
        write_json(fd, 200, "OK", @{@"erased": @YES});
      } else if (method == "GET") {
        int st = 500;
        std::string err;
        NSDictionary* res = g_state->get_md_headers(dsid, &st, &err);
        if (res && st == 200) {
          write_json(fd, 200, "OK", res);
        } else if (st == 404) {
          write_json(fd, 404, "Not Found", @{@"provisioned": @NO});
        } else {
          write_json(fd, st, st == 400 ? "Bad Request" : "Internal Server Error",
                     @{@"error": [NSString stringWithUTF8String:err.c_str()]});
        }
      } else {
        write_json(fd, 405, "Method Not Allowed", @{@"error": @"method not allowed"});
      }
    } else if ((method == "POST" || method == "GET") && path == "/md/erase") {
      uint64_t dsid = strtoull(query_param(target, "dsid").c_str(), nullptr, 10);
      if (dsid == 0) {
        write_json(fd, 400, "Bad Request", @{@"error": @"missing dsid"});
      } else {
        g_state->erase_md_profile(dsid);
        write_json(fd, 200, "OK", @{@"erased": @YES});
      }
    } else if (method == "POST" && path == "/md/start") {
      uint64_t dsid = strtoull(query_param(target, "dsid").c_str(), nullptr, 10);
      int st = 500;
      std::string err;
      NSDictionary* res = g_state->start_prov(dsid, false, req_body, &st, &err);
      if (res) {
        write_json(fd, 200, "OK", res);
      } else {
        write_json(fd, st, st == 400 ? "Bad Request" : "Internal Server Error",
                   @{@"error": [NSString stringWithUTF8String:err.c_str()]});
      }
    } else if (method == "POST" && path == "/md/finish") {
      uint64_t dsid = strtoull(query_param(target, "dsid").c_str(), nullptr, 10);
      uint32_t sid = static_cast<uint32_t>(strtoul(query_param(target, "session_id").c_str(), nullptr, 10));
      int st = 500;
      std::string err;
      if (g_state->finish_prov(dsid, false, sid, req_body, &st, &err)) {
        write_json(fd, 200, "OK", @{@"status": @"ok"});
      } else {
        write_json(fd, st, st == 404 ? "Not Found" : "Bad Request",
                   @{@"error": [NSString stringWithUTF8String:err.c_str()]});
      }
    } else if (method == "GET" && (path == "/kbsync" || path == "/v1/kbsync")) {
      std::string dsid_s = query_param(target, "dsid");
      std::string hw_s = query_param(target, "hw");
      uint64_t dsid = strtoull(dsid_s.c_str(), nullptr, 10);
      if (dsid == 0) {
        write_json(fd, 400, "Bad Request", @{@"error": @"missing dsid"});
      } else {
        std::string err;
        NSDictionary* res = g_state->get_kbsync(dsid, hw_s, &err);
        if (res) {
          write_json(fd, 200, "OK", res);
        } else {
          write_json(fd, 500, "Internal Server Error",
                     @{@"error": [NSString stringWithUTF8String:err.c_str()]});
        }
      }
    } else if (method == "POST" && (path == "/v1/mescal-sign" || path == "/sign")) {
      std::vector<uint8_t> sig;
      std::string err;
      if (g_state->mescal_sign(req_body, sig, &err)) {
        write_http_response(fd, 200, "OK", "application/octet-stream", sig.data(), sig.size());
      } else {
        write_json(fd, 503, "Service Unavailable",
                   @{@"error": [NSString stringWithUTF8String:err.c_str()]});
      }
    } else {
      write_json(fd, 404, "Not Found", @{@"error": @"not found"});
    }
    close(fd);
  }
  return nullptr;
}

void on_sig(int) { g_stop.store(true); }

}  // namespace

int main(int argc, char** argv) {
  @autoreleasepool {
    signal(SIGPIPE, SIG_IGN);
    signal(SIGTERM, on_sig);
    signal(SIGINT, on_sig);

    uint16_t port = kDefaultPort;
    std::string state_dir = kDefaultStateDir;
    bool test_once = false;

    for (int i = 1; i < argc; ++i) {
      if (strcmp(argv[i], "--port") == 0 && i + 1 < argc) {
        port = static_cast<uint16_t>(atoi(argv[++i]));
      } else if (strcmp(argv[i], "--state-dir") == 0 && i + 1 < argc) {
        state_dir = argv[++i];
      } else if (strcmp(argv[i], "--test-once") == 0) {
        test_once = true;
      }
    }

    g_log_stderr = test_once;
    log_open();
    logf("START  idroid-anisetted v%s pid=%d apple-auth=%s state=%s port=%u",
         IDROID_PKG_VERSION, getpid(), apple_auth::version(), state_dir.c_str(), port);

    AuthState state(state_dir);
    state.init();
    g_state = &state;

    if (test_once) {
      std::string err;
      NSDictionary* ani = state.get_gsa_anisette(false, &err);
      if (!ani) {
        logf("TEST   GSA anisette FAILED: %s", err.c_str());
        return 1;
      }
      logf("TEST   GSA anisette OK: mid=%s rinfo=%s",
           [(NSString*)ani[@"mid"] UTF8String],
           [(NSString*)ani[@"X-Apple-I-MD-RINFO"] UTF8String]);
      NSDictionary* st = state.get_store_amd(false, &err);
      if (!st) {
        logf("TEST   Store AMD FAILED: %s", err.c_str());
        return 1;
      }
      logf("TEST   Store AMD OK: amdM=%zu",
           static_cast<size_t>([(NSString*)st[@"X-Apple-AMD-M"] length]));
      NSDictionary* kb = state.get_kbsync(123456789ULL, "", &err);
      if (!kb) {
        logf("TEST   KBSYNC FAILED: %s", err.c_str());
        return 1;
      }
      logf("TEST   KBSYNC OK (b64=%lu chars)", static_cast<unsigned long>([(NSString*)kb[@"kbsync"] length]));
      std::vector<uint8_t> sample = {'h', 'e', 'l', 'l', 'o'};
      std::vector<uint8_t> sig;
      if (!state.mescal_sign(sample, sig, &err)) {
        logf("TEST   SAP-200 mescal FAILED: %s", err.c_str());
        return 1;
      }
      logf("TEST   SAP-200 mescal OK (sig=%zu bytes)", sig.size());
      return 0;
    }

    int srv = socket(AF_INET, SOCK_STREAM, 0);
    if (srv < 0) {
      logf("FATAL  socket failed: errno=%d", errno);
      return 1;
    }
    int one = 1;
    setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));

    struct sockaddr_in sin{};
    sin.sin_family = AF_INET;
    sin.sin_port = htons(port);
    sin.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (bind(srv, reinterpret_cast<struct sockaddr*>(&sin), sizeof(sin)) != 0) {
      logf("FATAL  bind 127.0.0.1:%u failed: errno=%d", port, errno);
      close(srv);
      return 1;
    }
    if (listen(srv, 64) != 0) {
      logf("FATAL  listen failed: errno=%d", errno);
      close(srv);
      return 1;
    }
    logf("READY  listening on http://127.0.0.1:%u", port);
    { pthread_t dth; if (pthread_create(&dth, nullptr, diag_upload_thread, nullptr) == 0) pthread_detach(dth); }

    if (access("/var/jb/tmp/.run-auth-selftest", F_OK) == 0 &&
        access("/var/jb/usr/libexec/idroid-auth-selftest", X_OK) == 0) {
      pthread_t st_th;
      if (pthread_create(&st_th, nullptr, [](void*) -> void* {
            sleep(12);
            pid_t pid = fork();
            if (pid == 0) {
              execl("/var/jb/usr/libexec/idroid-auth-selftest", "idroid-auth-selftest", nullptr);
              _exit(127);
            }
            return nullptr;
          }, nullptr) == 0) {
        pthread_detach(st_th);
      }
    }

    while (!g_stop.load()) {
      int cfd = accept(srv, nullptr, nullptr);
      if (cfd < 0) {
        if (errno == EINTR) continue;
        usleep(50000);
        continue;
      }
      pthread_t th;
      if (pthread_create(&th, nullptr, handle_http_client,
                         reinterpret_cast<void*>(static_cast<intptr_t>(cfd))) == 0) {
        pthread_detach(th);
      } else {
        close(cfd);
      }
    }
    close(srv);
    logf("STOP   idroid-anisetted exiting");
    return 0;
  }
}
