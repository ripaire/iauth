// SPDX-License-Identifier: GPL-3.0-or-later
//
// Standalone on-device Absinthe / NAC signing daemon for iDroid (127.0.0.1:19836).
// Runs macOS 27.0.1 (26A434) AppleAccount.framework's pure-software NAC C routines
// inside Unicorn 2.1.1 ARM64 (compiled as pure arm64 non-PAC with strict W^X mprotect),
// using MIT-licensed WindySha/iOSStore (core/emu/assets/sap) for on-demand HTTP Range
// extraction and arm64e Mach-O loading.
//
// Zero Apple binaries are shipped in this package: on first use (or startup prefetch),
// AppleAccount is extracted directly from Apple's official pinned restore archive
// (UniversalMac_27.0.1_26A434_Restore.ipsw) via authenticated AEA/APFS/dyld-cache
// HTTP Range requests (~55 MB), verified against its pinned SHA-256 digest, and cached
// under /var/jb/var/db/idroid-auth/AppleAccount_26A434.

#import <CommonCrypto/CommonDigest.h>
#import <Foundation/Foundation.h>

#include "assets/dyld_export.h"
#include "assets/sap_archive.h"
#include "assets/sap_remote.h"
#include "assets/sap_system_os.h"
#include "core/bytes.h"
#include "core/crypto.h"
#include "core/error.h"
#include "core/http.h"
#include "core/operation.h"
#include "emu/unicorn_engine.h"
#include "sap/machimage.h"
#include "sap/sap_machine.h"
#include "sap/sap_prelinked.h"
#include "sap/sap_shims.h"

#include <arpa/inet.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fcntl.h>
#include <functional>
#include <map>
#include <memory>
#include <netinet/in.h>
#include <pthread.h>
#include <set>
#include <signal.h>
#include <string>
#include <string_view>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <unistd.h>
#include <utility>
#include <vector>

namespace {

using namespace ipa;

#ifndef IDROID_PKG_VERSION
#define IDROID_PKG_VERSION "0.4.0"
#endif

constexpr uint16_t kDefaultPort = 19836;
constexpr const char* kDefaultStateDir = "/var/jb/var/db/idroid-auth";
constexpr const char* kLogPath = "/var/jb/tmp/nacd.log";
constexpr const char* kLogBackupPath = "/var/jb/tmp/nacd.log.1";
constexpr long kLogMaxBytes = 512 * 1024;
constexpr int64_t kSessionTtlMs = 540LL * 1000LL;  // 9 minutes

constexpr const char* kAppleAccountImagePath =
    "/System/Library/PrivateFrameworks/AppleAccount.framework/Versions/A/AppleAccount";
constexpr const char* kAppleAccountSha256 =
    "3ce4f8abcfadbd1728983b7f55b23098ef2ac14a3ea6f821d43e47dd79bbd145";

constexpr const char* kNacCertUrl = "https://setup.icloud.com/setup/qualify/cert?ver=P3.13.0";
constexpr const char* kNacSessionUrl = "https://setup.icloud.com/setup/qualify/session";

pthread_mutex_t g_log_mu = PTHREAD_MUTEX_INITIALIZER;
FILE* g_log_fp = nullptr;
bool g_log_stderr = false;
std::atomic<bool> g_stop{false};

int64_t monotonic_ms() {
  struct timespec ts{};
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return static_cast<int64_t>(time(nullptr)) * 1000LL;
  return static_cast<int64_t>(ts.tv_sec) * 1000LL + static_cast<int64_t>(ts.tv_nsec / 1000000L);
}

void log_open() {
  pthread_mutex_lock(&g_log_mu);
  if (!g_log_fp) {
    g_log_fp = fopen(kLogPath, "a");
    if (g_log_fp) chmod(kLogPath, 0644);
  }
  pthread_mutex_unlock(&g_log_mu);
}

void logf(const char* fmt, ...) {
  struct timeval tv{};
  gettimeofday(&tv, nullptr);
  struct tm tm_buf{};
  localtime_r(&tv.tv_sec, &tm_buf);

  char msg[1536];
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(msg, sizeof(msg), fmt, ap);
  va_end(ap);

  char line[1664];
  snprintf(line, sizeof(line), "[%02d:%02d:%02d.%03d] %s\n",
           tm_buf.tm_hour, tm_buf.tm_min, tm_buf.tm_sec,
           static_cast<int>(tv.tv_usec / 1000), msg);

  pthread_mutex_lock(&g_log_mu);
  if (g_log_fp) {
    if (ftell(g_log_fp) >= kLogMaxBytes) {
      fclose(g_log_fp);
      rename(kLogPath, kLogBackupPath);
      g_log_fp = fopen(kLogPath, "a");
      if (g_log_fp) chmod(kLogPath, 0644);
    }
    if (g_log_fp) {
      fputs(line, g_log_fp);
      fflush(g_log_fp);
    }
  }
  if (g_log_stderr || !g_log_fp) {
    fputs(line, stderr);
    fflush(stderr);
  }
  pthread_mutex_unlock(&g_log_mu);
}

bool read_file_bytes(const std::string& path, size_t max_bytes, Bytes& out) {
  out.clear();
  int fd = open(path.c_str(), O_RDONLY);
  if (fd < 0) return false;
  struct stat st{};
  if (fstat(fd, &st) != 0 || st.st_size <= 0 || static_cast<size_t>(st.st_size) > max_bytes) {
    close(fd);
    return false;
  }
  out.resize(static_cast<size_t>(st.st_size));
  size_t off = 0;
  while (off < out.size()) {
    ssize_t r = read(fd, out.data() + off, out.size() - off);
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) {
      close(fd);
      out.clear();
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

bool verify_sha256(const uint8_t* data, size_t len, const char* expected_hex, char got_hex[65]) {
  uint8_t digest[CC_SHA256_DIGEST_LENGTH];
  CC_SHA256(data, static_cast<CC_LONG>(len), digest);
  static const char kHex[] = "0123456789abcdef";
  for (int i = 0; i < CC_SHA256_DIGEST_LENGTH; ++i) {
    got_hex[i * 2] = kHex[digest[i] >> 4];
    got_hex[i * 2 + 1] = kHex[digest[i] & 0x0f];
  }
  got_hex[64] = '\0';
  return strcmp(got_hex, expected_hex) == 0;
}

// --- NSURLSession-backed ipa::http::Client for on-device iOS ---

class MemoryStreamResponse final : public http::StreamResponse {
 public:
  explicit MemoryStreamResponse(http::Response resp) : body_(std::move(resp.body)) {
    status = resp.status;
    url = std::move(resp.url);
    headers = std::move(resp.headers);
    content_length = resp.content_length;
  }

  size_t read(uint8_t* buffer, size_t size) override {
    if (cancelled_.load()) op::throw_cancelled();
    if (offset_ >= body_.size() || size == 0) return 0;
    size_t count = std::min(size, body_.size() - offset_);
    memcpy(buffer, body_.data() + offset_, count);
    offset_ += count;
    return count;
  }

  void cancel() override { cancelled_.store(true); }

 private:
  Bytes body_;
  size_t offset_ = 0;
  std::atomic<bool> cancelled_{false};
};

class IosUrlSessionHttpClient final : public http::Client {
 public:
  IosUrlSessionHttpClient() {
    NSURLSessionConfiguration* cfg = [NSURLSessionConfiguration ephemeralSessionConfiguration];
    cfg.timeoutIntervalForRequest = 30.0;
    cfg.timeoutIntervalForResource = 120.0;
    cfg.requestCachePolicy = NSURLRequestReloadIgnoringLocalCacheData;
    cfg.HTTPCookieAcceptPolicy = NSHTTPCookieAcceptPolicyNever;
    cfg.HTTPMaximumConnectionsPerHost = 4;
    session_ = [NSURLSession sessionWithConfiguration:cfg];
  }

  ~IosUrlSessionHttpClient() override { [session_ invalidateAndCancel]; }

  http::Response send(const http::Request& request, size_t max_body) override {
    op::check();
    @autoreleasepool {
      NSString* urlStr = [NSString stringWithUTF8String:request.url.c_str()];
      NSURL* url = urlStr ? [NSURL URLWithString:urlStr] : nil;
      if (!url) bail("invalid HTTPS URL");

      NSMutableURLRequest* req = [NSMutableURLRequest requestWithURL:url];
      req.HTTPMethod = [NSString stringWithUTF8String:request.method.c_str()] ?: @"GET";

      int timeout_sec = 60;
      if (request.timeout.count() > 0) {
        timeout_sec = static_cast<int>(std::max<int64_t>(5, (request.timeout.count() + 999) / 1000));
      } else if (request.read_timeout.count() > 0) {
        timeout_sec = static_cast<int>(std::max<int64_t>(5, (request.read_timeout.count() + 999) / 1000));
      }
      req.timeoutInterval = static_cast<NSTimeInterval>(timeout_sec);

      bool has_encoding = false;
      for (const auto& [name, value] : request.headers.items()) {
        if (strcasecmp(name.c_str(), "Accept-Encoding") == 0) {
          has_encoding = true;
          if (request.decompress) continue;
        }
        if (strcasecmp(name.c_str(), "Content-Length") == 0) continue;
        NSString* k = [NSString stringWithUTF8String:name.c_str()];
        NSString* v = [NSString stringWithUTF8String:value.c_str()];
        if (k && v) [req setValue:v forHTTPHeaderField:k];
      }
      if (!request.decompress && !has_encoding) {
        [req setValue:@"identity" forHTTPHeaderField:@"Accept-Encoding"];
      }
      if (request.body) {
        req.HTTPBody = [NSData dataWithBytes:request.body->data() length:request.body->size()];
      }

      __block NSData* respData = nil;
      __block NSHTTPURLResponse* httpResp = nil;
      __block NSError* reqErr = nil;
      dispatch_semaphore_t sem = dispatch_semaphore_create(0);
      NSURLSessionDataTask* task = [session_
          dataTaskWithRequest:req
            completionHandler:^(NSData* data, NSURLResponse* response, NSError* error) {
              if ([response isKindOfClass:[NSHTTPURLResponse class]]) {
                httpResp = static_cast<NSHTTPURLResponse*>(response);
              }
              respData = data;
              reqErr = error;
              dispatch_semaphore_signal(sem);
            }];
      [task resume];

      int64_t wait_ns = static_cast<int64_t>(timeout_sec + 10) * NSEC_PER_SEC;
      if (dispatch_semaphore_wait(sem, dispatch_time(DISPATCH_TIME_NOW, wait_ns)) != 0) {
        [task cancel];
        throw http::network_error("NSURLSession request timed out", "timeout");
      }

      if (reqErr) {
        const char* desc = reqErr.localizedDescription.UTF8String ?: "NSURLSession error";
        std::string flavor = "other";
        if ([reqErr.domain isEqualToString:NSURLErrorDomain]) {
          if (reqErr.code == NSURLErrorTimedOut) flavor = "timeout";
          else if (reqErr.code == NSURLErrorNetworkConnectionLost ||
                   reqErr.code == NSURLErrorCannotConnectToHost)
            flavor = "eof";
        }
        throw http::network_error(desc, flavor);
      }

      http::Response out;
      if (httpResp) {
        out.status = static_cast<int>(httpResp.statusCode);
        if (httpResp.URL.absoluteString.UTF8String) out.url = httpResp.URL.absoluteString.UTF8String;
        NSDictionary* hdrs = httpResp.allHeaderFields;
        for (id key in hdrs) {
          if (![key isKindOfClass:[NSString class]]) continue;
          id val = hdrs[key];
          NSString* valStr = [val isKindOfClass:[NSString class]] ? val : [val description];
          const char* ks = [(NSString*)key UTF8String];
          const char* vs = valStr.UTF8String;
          if (ks && vs) out.headers.add(ks, vs);
        }
        if (auto cl = out.headers.get("Content-Length")) {
          char* endp = nullptr;
          unsigned long long v = strtoull(cl->c_str(), &endp, 10);
          if (endp != cl->c_str() && v <= static_cast<unsigned long long>(INT64_MAX)) {
            out.content_length = static_cast<int64_t>(v);
          }
        }
      }
      if (respData && respData.length > 0) {
        if (respData.length > max_body) bail("HTTP response body exceeds limit");
        const uint8_t* p = static_cast<const uint8_t*>(respData.bytes);
        out.body.assign(p, p + respData.length);
        http::add_bytes_received(out.body.size());
      }
      return out;
    }
  }

  std::unique_ptr<http::StreamResponse> open(const http::Request& request) override {
    http::Response resp = send(request, 64ULL << 20);
    return std::make_unique<MemoryStreamResponse>(std::move(resp));
  }

 private:
  NSURLSession* session_ = nil;
};

// --- Synthetic per-device hardware identity for macOS 27 AppleAccount NAC ---

struct SyntheticIdentity {
  std::string os_version = "26A434";
  uint32_t os_revision = 199506u;
  std::string hw_model = "Mac14,2";
  std::string platform_uuid = "A1B2C3D4-E5F6-4789-ABCD-EF0123456789";
  std::string boot_uuid = "B2C3D4E5-F6A7-4890-BCDE-F0123456789A";
  std::string serial_number = "C02ZJ123MD";
  std::string mlb = "C0212340000123456";
  std::array<uint8_t, 4> board_id = {0x04, 0x00, 0x00, 0x00};
  std::array<uint8_t, 6> wifi_mac = {0x02, 0x11, 0x22, 0x33, 0x44, 0x55};
  std::array<uint8_t, 8> ecid_le = {0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11, 0x00};
  std::string unique_device_id = "00008112-0011223344556677";

  static std::string format_uuid_v4(const uint8_t b[16]) {
    uint8_t u[16];
    memcpy(u, b, 16);
    u[6] = static_cast<uint8_t>((u[6] & 0x0Fu) | 0x40u);
    u[8] = static_cast<uint8_t>((u[8] & 0x3Fu) | 0x80u);
    char buf[40];
    snprintf(buf, sizeof(buf),
             "%02X%02X%02X%02X-%02X%02X-%02X%02X-%02X%02X-%02X%02X%02X%02X%02X%02X",
             u[0], u[1], u[2], u[3], u[4], u[5], u[6], u[7],
             u[8], u[9], u[10], u[11], u[12], u[13], u[14], u[15]);
    return buf;
  }

  static SyntheticIdentity load_from_state_dir(const std::string& state_dir) {
    SyntheticIdentity id;
    Bytes raw;
    if (!read_file_bytes(state_dir + "/identity.json", 65536, raw)) return id;
    id_obj_parse(raw, id);
    return id;
  }

 private:
  static void id_obj_parse(const Bytes& raw, SyntheticIdentity& out_id) {
    @autoreleasepool {
      NSData* data = [NSData dataWithBytes:raw.data() length:raw.size()];
      id obj = [NSJSONSerialization JSONObjectWithData:data options:0 error:nil];
      if (![obj isKindOfClass:[NSDictionary class]]) return;
      NSDictionary* j = (NSDictionary*)obj;
      NSString* devId = [j[@"device_id"] isKindOfClass:[NSString class]] ? j[@"device_id"] : nil;
      NSString* hwHex = [j[@"hardware_hex"] isKindOfClass:[NSString class]] ? j[@"hardware_hex"] : nil;

      if (devId.length == 36 && devId.UTF8String) {
        out_id.platform_uuid = devId.UTF8String;
      }
      std::string seed;
      if (hwHex.length > 0 && hwHex.UTF8String) seed += hwHex.UTF8String;
      seed += ":";
      if (devId.length > 0 && devId.UTF8String) seed += devId.UTF8String;
      if (seed.size() <= 1) return;
      seed += ":nac-arm64-v1";

      uint8_t d1[CC_SHA256_DIGEST_LENGTH];
      CC_SHA256(seed.data(), static_cast<CC_LONG>(seed.size()), d1);
      std::string seed2 = seed + ":2";
      uint8_t d2[CC_SHA256_DIGEST_LENGTH];
      CC_SHA256(seed2.data(), static_cast<CC_LONG>(seed2.size()), d2);

      // Boot UUID
      out_id.boot_uuid = format_uuid_v4(d1);

      // 10-character Apple Silicon serial (uppercase alphanumeric without I/O/L/U)
      static const char kAlpha[] = "0123456789ABCDEFGHJKMNPQRSTVWXYZ";
      char ser[11];
      for (int i = 0; i < 10; ++i) ser[i] = kAlpha[d1[16 + i] & 31u];
      ser[10] = '\0';
      out_id.serial_number = ser;

      // 17-character MLB serial
      char mlb_buf[18];
      mlb_buf[0] = 'C';
      mlb_buf[1] = '0';
      mlb_buf[2] = '2';
      for (int i = 0; i < 14; ++i) mlb_buf[3 + i] = kAlpha[d2[i] & 31u];
      mlb_buf[17] = '\0';
      out_id.mlb = mlb_buf;

      // Wi-Fi MAC (locally administered unicast)
      out_id.wifi_mac = {0x02, d2[14], d2[15], d2[16], d2[17], d2[18]};

      // Consistent 56-bit ECID shared between IODeviceTree:/chosen unique-chip-id (LE)
      // and MGCopyAnswer("UniqueDeviceID") ("00008112-<16-hex-ECID>")
      uint64_t ecid = 0;
      for (int i = 0; i < 7; ++i) {
        ecid = (ecid << 8) | static_cast<uint64_t>(d2[19 + i]);
      }
      if (ecid == 0) ecid = 0x0011223344556677ULL;
      for (int i = 0; i < 8; ++i) {
        out_id.ecid_le[i] = static_cast<uint8_t>((ecid >> (i * 8)) & 0xFFu);
      }
      char udid[32];
      snprintf(udid, sizeof(udid), "00008112-%016llX", static_cast<unsigned long long>(ecid));
      out_id.unique_device_id = udid;
    }
  }
};

// --- Extra shims for macOS 27 AppleAccount.framework NAC inside Unicorn ARM64 ---

struct NacExtraShims {
  static constexpr uint64_t kBase = 0x0000'2100'0000'0000ULL;
  static constexpr uint64_t kSize = 0x10000ULL;
  static constexpr uint64_t kSlotSize = 16;

  using Fn = std::function<void(const emu::HookContext&)>;
  std::map<std::string, uint64_t> by_name;
  std::vector<std::pair<std::string, Fn>> slots;
  uint64_t malloc_addr = 0;

  static std::string read_cstr(const emu::HookContext& ctx, uint64_t addr, size_t max_len = 4096) {
    if (addr == 0) return {};
    std::string out;
    for (size_t off = 0; off < max_len;) {
      uint64_t p = addr + off;
      size_t chunk = std::min<size_t>(4096 - (p & 4095), max_len - off);
      Bytes b = ctx.mem_read(p, chunk);
      for (uint8_t c : b) {
        if (c == 0) return out;
        out.push_back(static_cast<char>(c));
      }
      off += chunk;
    }
    return out;
  }

  uint64_t add(const std::string& name, Fn fn) {
    auto it = by_name.find(name);
    if (it != by_name.end()) return it->second;
    uint64_t addr = kBase + slots.size() * kSlotSize;
    by_name.emplace(name, addr);
    slots.emplace_back(name, std::move(fn));
    return addr;
  }

  void install(emu::Engine& engine) {
    engine.mem_map(kBase, kSize);
    Bytes code(kSize, 0);
    for (size_t off = 0; off < kSize; off += kSlotSize) {
      store_le32(code.data() + off, 0xd65f'03c0u);  // RET
    }
    engine.mem_write(kBase, code);
    engine.add_code_hook(kBase, kBase + kSize - 1,
                         [this](const emu::HookContext& ctx, uint64_t addr, uint32_t) {
                           uint64_t idx = (addr - kBase) / kSlotSize;
                           if (idx >= slots.size()) bail("unknown extra shim slot");
                           slots[idx].second(ctx);
                         });
  }
};

class Arm64NacEngine {
 public:
  Arm64NacEngine(const Bytes& image_bytes, SyntheticIdentity identity)
      : identity_(std::move(identity)) {
    sap::Image image = sap::Image::open("AppleAccount", image_bytes);
    fn_init_ = image.export_address("_KxmB0CKvgWt", image.base());
    fn_keyest_ = image.export_address("_nDYmeMqvWb", image.base());
    fn_sign_ = image.export_address("_t1BoNctgaUu66", image.base());
    fn_dispose_ = image.export_address("_IW1PcFszqNK", image.base());
    fn_free_ = image.export_address("_Be81a395Bf0", image.base());

    shims_.install(machine_.engine());
    extra_.malloc_addr = shims_.resolve("_malloc");

    constexpr uint64_t kExtraDataBase = 0x0000'2101'0000'0000ULL;
    machine_.engine().mem_map(kExtraDataBase, 4096);
    {
      Bytes z(4096, 0);
      machine_.engine().mem_write(kExtraDataBase, z);
    }
    const uint64_t kIoMainPortValAddr = kExtraDataBase + 0x00;
    const uint64_t kCfAllocDefValAddr = kExtraDataBase + 0x10;
    const uint64_t kCfAllocNullValAddr = kExtraDataBase + 0x20;
    const uint64_t sha256_di_addr = kExtraDataBase + 0x100;

    extra_.add("_malloc_type_malloc", [this](const emu::HookContext& ctx) {
      ctx.reg_write(emu::REG_PC, extra_.malloc_addr);
    });
    extra_.add("___memcpy_chk", [](const emu::HookContext& ctx) {
      uint64_t dst = ctx.reg_read(emu::REG_X0);
      uint64_t src = ctx.reg_read(emu::REG_X0 + 1);
      uint64_t len = ctx.reg_read(emu::REG_X0 + 2);
      if (len > 0) ctx.mem_write(dst, ctx.mem_read(src, static_cast<size_t>(len)));
      ctx.reg_write(emu::REG_X0, dst);
    });
    extra_.add("___memset_chk", [](const emu::HookContext& ctx) {
      uint64_t dst = ctx.reg_read(emu::REG_X0);
      uint8_t val = static_cast<uint8_t>(ctx.reg_read(emu::REG_X0 + 1) & 0xffu);
      uint64_t len = ctx.reg_read(emu::REG_X0 + 2);
      if (len > 0) {
        Bytes tmp(static_cast<size_t>(len), val);
        ctx.mem_write(dst, tmp);
      }
      ctx.reg_write(emu::REG_X0, dst);
    });
    extra_.add("___strcpy_chk", [](const emu::HookContext& ctx) {
      uint64_t dst = ctx.reg_read(emu::REG_X0);
      std::string s = NacExtraShims::read_cstr(ctx, ctx.reg_read(emu::REG_X0 + 1));
      Bytes b(s.begin(), s.end());
      b.push_back(0);
      ctx.mem_write(dst, b);
      ctx.reg_write(emu::REG_X0, dst);
    });
    extra_.add("_strlen", [](const emu::HookContext& ctx) {
      ctx.reg_write(emu::REG_X0, NacExtraShims::read_cstr(ctx, ctx.reg_read(emu::REG_X0)).size());
    });
    extra_.add("__platform_strnlen", [](const emu::HookContext& ctx) {
      uint64_t maxlen = ctx.reg_read(emu::REG_X0 + 1);
      std::string s = NacExtraShims::read_cstr(
          ctx, ctx.reg_read(emu::REG_X0), static_cast<size_t>(std::min<uint64_t>(maxlen, 65536)));
      ctx.reg_write(emu::REG_X0, std::min<uint64_t>(s.size(), maxlen));
    });
    extra_.add("_time", [](const emu::HookContext& ctx) {
      uint64_t out = ctx.reg_read(emu::REG_X0);
      uint64_t now = static_cast<uint64_t>(std::time(nullptr));
      if (out != 0) {
        uint8_t b[8];
        store_le64(b, now);
        ctx.mem_write(out, BytesView(b, 8));
      }
      ctx.reg_write(emu::REG_X0, now);
    });
    extra_.add("_arc4random_uniform", [](const emu::HookContext& ctx) {
      uint32_t upper = static_cast<uint32_t>(ctx.reg_read(emu::REG_X0));
      ctx.reg_write(emu::REG_X0, upper ? arc4random_uniform(upper) : 0u);
    });
    extra_.add("_getpid", [](const emu::HookContext& ctx) { ctx.reg_write(emu::REG_X0, 1234); });
    extra_.add("_proc_pidpath", [](const emu::HookContext& ctx) {
      uint64_t buf = ctx.reg_read(emu::REG_X0 + 1);
      uint32_t bufsz = static_cast<uint32_t>(ctx.reg_read(emu::REG_X0 + 2));
      const std::string p = kAppleAccountImagePath;
      if (buf != 0 && bufsz > p.size()) {
        Bytes b(p.begin(), p.end());
        b.push_back(0);
        ctx.mem_write(buf, b);
        ctx.reg_write(emu::REG_X0, p.size());
      } else {
        ctx.reg_write(emu::REG_X0, 0);
      }
    });
    extra_.add("_sysctlbyname", [this](const emu::HookContext& ctx) {
      std::string name = NacExtraShims::read_cstr(ctx, ctx.reg_read(emu::REG_X0));
      uint64_t oldp = ctx.reg_read(emu::REG_X0 + 1);
      uint64_t oldlenp = ctx.reg_read(emu::REG_X0 + 2);
      uint64_t avail = oldlenp ? le64(ctx.mem_read(oldlenp, 8).data()) : 0;
      auto write_bytes = [&](BytesView b) -> bool {
        if (oldlenp == 0) return false;
        if (oldp != 0) {
          if (avail < b.size()) return false;
          ctx.mem_write(oldp, b);
        }
        uint8_t lbuf[8];
        store_le64(lbuf, b.size());
        ctx.mem_write(oldlenp, BytesView(lbuf, 8));
        return true;
      };
      if (name == "kern.osrevision") {
        uint8_t v[4];
        store_le32(v, identity_.os_revision);
        ctx.reg_write(emu::REG_X0, write_bytes(BytesView(v, 4)) ? 0 : UINT64_MAX);
        return;
      }
      if (name == "kern.hv_vmm_present") {
        uint8_t v[4] = {};
        ctx.reg_write(emu::REG_X0, write_bytes(BytesView(v, 4)) ? 0 : UINT64_MAX);
        return;
      }
      std::string answer;
      if (name == "kern.osversion") answer = identity_.os_version;
      else if (name == "hw.model") answer = identity_.hw_model;
      else if (name == "hw.machine") answer = "arm64";
      else if (name == "hw.targettype") answer = "J413";
      else if (name == "kern.osrelease") answer = "27.0.0";
      else if (name == "kern.osproductversion") answer = "27.0.1";
      else if (name == "kern.ostype") answer = "Darwin";
      if (!answer.empty()) {
        Bytes b(answer.begin(), answer.end());
        b.push_back(0);
        ctx.reg_write(emu::REG_X0, write_bytes(b) ? 0 : UINT64_MAX);
        return;
      }
      ctx.reg_write(emu::REG_X0, UINT64_MAX);
    });
    extra_.add("___snprintf_chk", [](const emu::HookContext& ctx) {
      uint64_t dst = ctx.reg_read(emu::REG_X0);
      uint64_t maxlen = ctx.reg_read(emu::REG_X0 + 1);
      std::string fmt = NacExtraShims::read_cstr(ctx, ctx.reg_read(emu::REG_X0 + 4));
      std::string result;
      if (fmt == "%s") {
        uint64_t arg0 = le64(ctx.mem_read(ctx.reg_read(emu::REG_SP), 8).data());
        result = NacExtraShims::read_cstr(ctx, arg0);
      }
      if (dst != 0 && maxlen > 0) {
        size_t n = std::min<size_t>(result.size(), static_cast<size_t>(maxlen - 1));
        Bytes b(result.begin(), result.begin() + static_cast<std::ptrdiff_t>(n));
        b.push_back(0);
        ctx.mem_write(dst, b);
      }
      ctx.reg_write(emu::REG_X0, result.size());
    });
    extra_.add("_sscanf", [](const emu::HookContext& ctx) {
      std::string str = NacExtraShims::read_cstr(ctx, ctx.reg_read(emu::REG_X0));
      std::string fmt = NacExtraShims::read_cstr(ctx, ctx.reg_read(emu::REG_X0 + 1));
      if (fmt == "%2x" || fmt == "%02x" || fmt == "%x") {
        uint64_t out_ptr = le64(ctx.mem_read(ctx.reg_read(emu::REG_SP), 8).data());
        unsigned int val = 0;
        int n = std::sscanf(str.c_str(), fmt.c_str(), &val);
        if (n == 1 && out_ptr != 0) {
          uint8_t b[4];
          store_le32(b, val);
          ctx.mem_write(out_ptr, BytesView(b, 4));
        }
        ctx.reg_write(emu::REG_X0, static_cast<uint64_t>(n));
        return;
      }
      ctx.reg_write(emu::REG_X0, 0);
    });
    extra_.add("_IOMasterPort", [](const emu::HookContext& ctx) {
      uint64_t out = ctx.reg_read(emu::REG_X0 + 1);
      if (out != 0) {
        uint8_t z[4] = {};
        ctx.mem_write(out, BytesView(z, 4));
      }
      ctx.reg_write(emu::REG_X0, 0);
    });
    extra_.add("_IOServiceMatching", [this](const emu::HookContext& ctx) {
      uint32_t h = next_io_id_++;
      io_objs_[h] = NacExtraShims::read_cstr(ctx, ctx.reg_read(emu::REG_X0));
      ctx.reg_write(emu::REG_X0, h);
    });
    extra_.add("_IOServiceGetMatchingServices", [](const emu::HookContext& ctx) {
      uint64_t out = ctx.reg_read(emu::REG_X0 + 2);
      if (out != 0) {
        uint8_t b[4];
        store_le32(b, 0x2001u);
        ctx.mem_write(out, BytesView(b, 4));
      }
      ctx.reg_write(emu::REG_X0, 0);
    });
    extra_.add("_IOIteratorNext", [](const emu::HookContext& ctx) { ctx.reg_write(emu::REG_X0, 0); });
    extra_.add("_IORegistryEntryFromPath", [this](const emu::HookContext& ctx) {
      uint32_t h = next_io_id_++;
      io_objs_[h] = NacExtraShims::read_cstr(ctx, ctx.reg_read(emu::REG_X0 + 1));
      ctx.reg_write(emu::REG_X0, h);
    });
    extra_.add("_IORegistryEntryCreateCFProperty", [this](const emu::HookContext& ctx) {
      uint64_t key_cf = ctx.reg_read(emu::REG_X0 + 1);
      std::string kname;
      if (auto it = cf_objs_.find(key_cf); it != cf_objs_.end()) {
        kname.assign(it->second.data.begin(), it->second.data.end());
      }
      if (kname == "IOPlatformUUID") {
        ctx.reg_write(emu::REG_X0, make_cf_string(identity_.platform_uuid));
      } else if (kname == "IOPlatformSerialNumber" || kname == "serial-number") {
        ctx.reg_write(emu::REG_X0, make_cf_string(identity_.serial_number));
      } else if (kname == "boot-uuid") {
        Bytes b(identity_.boot_uuid.begin(), identity_.boot_uuid.end());
        b.push_back(0);
        ctx.reg_write(emu::REG_X0, make_cf_data(std::move(b)));
      } else if (kname == "mac-address-wifi0") {
        ctx.reg_write(emu::REG_X0, make_cf_data(Bytes(identity_.wifi_mac.begin(), identity_.wifi_mac.end())));
      } else if (kname == "mlb-serial-number") {
        Bytes b(identity_.mlb.begin(), identity_.mlb.end());
        b.push_back(0);
        ctx.reg_write(emu::REG_X0, make_cf_data(std::move(b)));
      } else if (kname == "unique-chip-id") {
        ctx.reg_write(emu::REG_X0, make_cf_data(Bytes(identity_.ecid_le.begin(), identity_.ecid_le.end())));
      } else if (kname == "board-id") {
        ctx.reg_write(emu::REG_X0, make_cf_data(Bytes(identity_.board_id.begin(), identity_.board_id.end())));
      } else {
        // IOPower:/ kext-bound keys (Gq3489ugfi, Fyp98tpgj, kbjfrfpoJU, oycqAZloTNDm, abKPld1EcMni)
        // intentionally return NULL so AppleAccount emits bitmask 0x03 without kext-bound hashes.
        ctx.reg_write(emu::REG_X0, 0);
      }
    });
    extra_.add("_IOServiceOpen", [](const emu::HookContext& ctx) { ctx.reg_write(emu::REG_X0, 0xe00002c2ULL); });
    extra_.add("_IOConnectCallStructMethod",
               [](const emu::HookContext& ctx) { ctx.reg_write(emu::REG_X0, 0xe00002c2ULL); });
    extra_.add("_IOObjectRelease", [this](const emu::HookContext& ctx) {
      io_objs_.erase(static_cast<uint32_t>(ctx.reg_read(emu::REG_X0)));
      ctx.reg_write(emu::REG_X0, 0);
    });

    // CoreFoundation string / data shims
    extra_.add("_CFStringCreateWithCString", [this](const emu::HookContext& ctx) {
      ctx.reg_write(emu::REG_X0,
                    make_cf_string(NacExtraShims::read_cstr(ctx, ctx.reg_read(emu::REG_X0 + 1))));
    });
    extra_.add("_CFStringCreateWithCStringNoCopy", [this](const emu::HookContext& ctx) {
      ctx.reg_write(emu::REG_X0,
                    make_cf_string(NacExtraShims::read_cstr(ctx, ctx.reg_read(emu::REG_X0 + 1))));
    });
    extra_.add("_CFGetTypeID", [this](const emu::HookContext& ctx) {
      auto it = cf_objs_.find(ctx.reg_read(emu::REG_X0));
      ctx.reg_write(emu::REG_X0, it != cf_objs_.end() ? it->second.type_id : 0);
    });
    extra_.add("_CFStringGetTypeID", [](const emu::HookContext& ctx) { ctx.reg_write(emu::REG_X0, 7); });
    extra_.add("_CFDataGetTypeID", [](const emu::HookContext& ctx) { ctx.reg_write(emu::REG_X0, 19); });
    extra_.add("_CFStringGetLength", [this](const emu::HookContext& ctx) {
      auto it = cf_objs_.find(ctx.reg_read(emu::REG_X0));
      ctx.reg_write(emu::REG_X0, it != cf_objs_.end() ? it->second.data.size() : 0);
    });
    extra_.add("_CFStringGetMaximumSizeForEncoding", [](const emu::HookContext& ctx) {
      uint64_t len = ctx.reg_read(emu::REG_X0);
      uint32_t enc = static_cast<uint32_t>(ctx.reg_read(emu::REG_X0 + 1));
      // Single-byte encodings (MacRoman=0, ASCII=0x600, ISOLatin1=0x201) -> len * 1; UTF-8 -> len * 3.
      uint64_t mult = (enc == 0 || enc == 0x0600 || enc == 0x0201) ? 1 : 3;
      ctx.reg_write(emu::REG_X0, len * mult);
    });
    extra_.add("_CFStringGetCString", [this](const emu::HookContext& ctx) {
      auto it = cf_objs_.find(ctx.reg_read(emu::REG_X0));
      uint64_t dst = ctx.reg_read(emu::REG_X0 + 1);
      uint64_t bufsz = ctx.reg_read(emu::REG_X0 + 2);
      if (it == cf_objs_.end() || dst == 0 || bufsz <= it->second.data.size()) {
        ctx.reg_write(emu::REG_X0, 0);
        return;
      }
      Bytes b = it->second.data;
      b.push_back(0);
      ctx.mem_write(dst, b);
      ctx.reg_write(emu::REG_X0, 1);
    });
    extra_.add("_CFDataGetLength", [this](const emu::HookContext& ctx) {
      auto it = cf_objs_.find(ctx.reg_read(emu::REG_X0));
      ctx.reg_write(emu::REG_X0, it != cf_objs_.end() ? it->second.data.size() : 0);
    });
    extra_.add("_CFDataGetBytes", [this](const emu::HookContext& ctx) {
      auto it = cf_objs_.find(ctx.reg_read(emu::REG_X0));
      uint64_t loc = ctx.reg_read(emu::REG_X0 + 1);
      uint64_t len = ctx.reg_read(emu::REG_X0 + 2);
      uint64_t dst = ctx.reg_read(emu::REG_X0 + 3);
      if (it != cf_objs_.end() && dst != 0 && loc + len <= it->second.data.size() && len > 0) {
        ctx.mem_write(dst, BytesView(it->second.data.data() + loc, static_cast<size_t>(len)));
      }
    });
    extra_.add("_CFRelease", [this](const emu::HookContext& ctx) {
      cf_objs_.erase(ctx.reg_read(emu::REG_X0));
    });

    // corecrypto SHA-256 shims (ccsha256_di / ccdigest_init / ccdigest_update / di->final)
    uint64_t ccsha256_final_shim = extra_.add("_ccsha256_final", [this](const emu::HookContext& ctx) {
      uint64_t c = ctx.reg_read(emu::REG_X0 + 1);
      uint64_t out = ctx.reg_read(emu::REG_X0 + 2);
      auto digest = sha256_ctxs_[c].finish();
      ctx.mem_write(out, BytesView(digest.data(), digest.size()));
      sha256_ctxs_.erase(c);
    });
    {
      uint8_t di[96] = {};
      store_le64(di + 0, 32);
      store_le64(di + 8, 32);
      store_le64(di + 16, 64);
      store_le64(di + 24, 11);
      store_le64(di + 56, ccsha256_final_shim);
      machine_.engine().mem_write(sha256_di_addr, BytesView(di, sizeof(di)));
    }
    extra_.add("_ccsha256_di",
               [](const emu::HookContext& ctx) { ctx.reg_write(emu::REG_X0, sha256_di_addr); });
    extra_.add("_ccdigest_init", [this](const emu::HookContext& ctx) {
      sha256_ctxs_[ctx.reg_read(emu::REG_X0 + 1)] = crypto::Sha256();
    });
    extra_.add("_ccdigest_update", [this](const emu::HookContext& ctx) {
      uint64_t c = ctx.reg_read(emu::REG_X0 + 1);
      uint64_t len = ctx.reg_read(emu::REG_X0 + 2);
      uint64_t data = ctx.reg_read(emu::REG_X0 + 3);
      if (len > 0) sha256_ctxs_[c].update(ctx.mem_read(data, static_cast<size_t>(len)));
    });
    extra_.add("_MGCopyAnswer", [this](const emu::HookContext& ctx) {
      uint64_t key_cf = ctx.reg_read(emu::REG_X0);
      std::string kname;
      if (auto it = cf_objs_.find(key_cf); it != cf_objs_.end()) {
        kname.assign(it->second.data.begin(), it->second.data.end());
      } else if (key_cf != 0) {
        try {
          kname = NacExtraShims::read_cstr(ctx, le64(ctx.mem_read(key_cf + 16, 8).data()));
        } catch (...) {
        }
      }
      if (kname == "UniqueDeviceID") {
        ctx.reg_write(emu::REG_X0, make_cf_string(identity_.unique_device_id));
      } else if (kname == "HardwareUUID") {
        ctx.reg_write(emu::REG_X0, make_cf_string(identity_.platform_uuid));
      } else if (kname == "SerialNumber") {
        ctx.reg_write(emu::REG_X0, make_cf_string(identity_.serial_number));
      } else {
        ctx.reg_write(emu::REG_X0, 0);
      }
    });

    extra_.install(machine_.engine());

    sap::SymbolResolver resolve = [this](const std::string& name) -> uint64_t {
      if (auto it = extra_.by_name.find(name); it != extra_.by_name.end()) return it->second;
      return shims_.resolve(name);
    };
    sap::EngineMemory memory(machine_.engine());

    std::vector<std::pair<uint64_t, std::string>> all_funcs;
    for (const auto& [addr, name] : sap::prelinked::kFunctions) all_funcs.emplace_back(addr, name);
    const std::pair<uint64_t, const char*> aa_funcs[] = {
        {0x18069373c, "_malloc_type_malloc"},
        {0x18071a0a4, "___snprintf_chk"},
        {0x18071aca0, "___memcpy_chk"},
        {0x180721b44, "_time"},
        {0x180723148, "___strcpy_chk"},
        {0x1807257e8, "_sscanf"},
        {0x180727cd4, "_arc4random_uniform"},
        {0x180849164, "_getpid"},
        {0x18084a8fc, "_proc_pidpath"},
        {0x180894aa0, "__platform_strnlen"},
        {0x184d6cb74, "_IOServiceOpen"},
        {0x184d6ddb0, "_IOConnectCallStructMethod"},
        {0x184d91264, "_IOMasterPort"},
        // Direct branch-island stubs called via BL from AppleAccount 26A434 NAC code
        {0x1a0103810, "_CFGetTypeID"},
        {0x1a0103900, "_CFRelease"},
        {0x1a0103bf0, "_MGCopyAnswer"},
        {0x1a0104940, "___stack_chk_fail"},
        {0x1a0104e60, "_dispatch_once"},
        {0x1a0104fe0, "_free"},
        {0x1a0105380, "_malloc_type_malloc"},
        {0x1a0106540, "_free"},
        {0x1a0108050, "_CFDataGetBytes"},
        {0x1a0108060, "_CFDataGetLength"},
        {0x1a0108070, "_CFDataGetTypeID"},
        {0x1a010b480, "_CFStringGetTypeID"},
        {0x1a010b810, "_IOObjectRelease"},
        {0x1a010b850, "_IORegistryEntryCreateCFProperty"},
        {0x1a010b860, "_IORegistryEntryFromPath"},
        {0x1a010bed0, "_CFStringGetCString"},
        {0x1a010bee0, "_CFStringGetLength"},
        {0x1a010bef0, "_CFStringGetMaximumSizeForEncoding"},
        {0x1a010c070, "_ccdigest_init"},
        {0x1a010c080, "_ccdigest_update"},
        {0x1a010c170, "_ccsha256_di"},
        {0x1a0115f00, "_CFStringCreateWithCStringNoCopy"},
    };
    for (const auto& [addr, name] : aa_funcs) all_funcs.emplace_back(addr, name);

    const std::pair<uint64_t, uint64_t> extra_slots[] = {
        {0x1e01b0bf0, kCfAllocDefValAddr},
        {0x1e01b0c10, kCfAllocNullValAddr},
        {0x1e01bee30, kIoMainPortValAddr},
    };

    std::set<uint64_t> pages;
    for (const auto& [addr, _] : all_funcs) {
      pages.insert(addr & ~0xfffULL);
      pages.insert((addr + 15) & ~0xfffULL);
    }
    for (const auto& [addr, _] : sap::prelinked::kSlots) pages.insert(addr & ~0xfffULL);
    for (const auto& [addr, _] : extra_slots) pages.insert(addr & ~0xfffULL);
    for (uint64_t p : pages) memory.map(p, 4096);
    for (const auto& [addr, name] : all_funcs) {
      uint8_t tramp[16];
      store_le32(tramp, 0x5800'0050u);      // ldr x16, #8
      store_le32(tramp + 4, 0xd61f'0200u);  // br x16
      store_le64(tramp + 8, resolve(name));
      memory.write(addr, BytesView(tramp, 16));
    }
    for (const auto& [addr, name] : sap::prelinked::kSlots) {
      uint8_t b[8];
      store_le64(b, resolve(name));
      memory.write(addr, BytesView(b, 8));
    }
    for (const auto& [addr, val] : extra_slots) {
      uint8_t b[8];
      store_le64(b, val);
      memory.write(addr, BytesView(b, 8));
    }

    image.prepare_prelinked(all_funcs, resolve);
    image.load(memory);
  }

  int32_t init(BytesView cert, uint64_t& ctx_out, Bytes& req_out) {
    ctx_out = 0;
    req_out.clear();
    machine_.begin_call();
    uint64_t g_cert = machine_.scratch(cert, cert.size());
    uint64_t g_ctx = machine_.scratch({}, 8);
    uint64_t g_req = machine_.scratch({}, 8);
    uint64_t g_req_len = machine_.scratch({}, 4);
    int32_t rc = static_cast<int32_t>(
        machine_.invoke(fn_init_, {g_cert, static_cast<uint64_t>(cert.size()), g_ctx, g_req, g_req_len}));
    check_shim_fault();
    cf_objs_.clear();
    io_objs_.clear();
    sha256_ctxs_.clear();
    if (rc != 0) return rc;
    uint64_t c = sap::read_u64(machine_, g_ctx);
    uint64_t rp = sap::read_u64(machine_, g_req);
    uint32_t rl = sap::read_u32(machine_, g_req_len);
    if (c == 0 || rp == 0 || rl == 0 || rl > (1u << 20)) return -1;
    req_out = machine_.engine().mem_read(rp, rl);
    machine_.invoke(fn_free_, {rp});
    ctx_out = c;
    return 0;
  }

  int32_t key_establishment(uint64_t ctx, BytesView session_info) {
    machine_.begin_call();
    uint64_t g_s = machine_.scratch(session_info, session_info.size());
    int32_t rc = static_cast<int32_t>(
        machine_.invoke(fn_keyest_, {ctx, g_s, static_cast<uint64_t>(session_info.size())}));
    check_shim_fault();
    return rc;
  }

  int32_t sign(uint64_t ctx, BytesView data, Bytes& sig_out) {
    sig_out.clear();
    machine_.begin_call();
    uint64_t g_in = machine_.scratch(data, std::max<size_t>(data.size(), 1));
    uint64_t g_sig = machine_.scratch({}, 8);
    uint64_t g_len = machine_.scratch({}, 4);
    int32_t rc = static_cast<int32_t>(
        machine_.invoke(fn_sign_, {ctx, g_in, static_cast<uint64_t>(data.size()), g_sig, g_len}));
    check_shim_fault();
    if (rc != 0) return rc;
    uint64_t sp = sap::read_u64(machine_, g_sig);
    uint32_t sl = sap::read_u32(machine_, g_len);
    if (sp == 0 || sl == 0 || sl > (1u << 20)) return -1;
    sig_out = machine_.engine().mem_read(sp, sl);
    machine_.invoke(fn_free_, {sp});
    return 0;
  }

  void dispose(uint64_t ctx) {
    if (ctx == 0) return;
    try {
      machine_.begin_call();
      machine_.invoke(fn_dispose_, {ctx});
    } catch (...) {
    }
  }

  const SyntheticIdentity& identity() const { return identity_; }

 private:
  struct CfObj {
    uint64_t type_id;
    Bytes data;
  };

  uint64_t make_cf_string(const std::string& s) {
    uint64_t h = next_cf_id_++;
    cf_objs_[h] = {7, Bytes(s.begin(), s.end())};
    return h;
  }
  uint64_t make_cf_data(Bytes b) {
    uint64_t h = next_cf_id_++;
    cf_objs_[h] = {19, std::move(b)};
    return h;
  }
  void check_shim_fault() {
    if (auto fault = shims_.take_fault()) bail("NAC shim fault: " + *fault);
  }

  SyntheticIdentity identity_;
  sap::GuestMachine machine_;
  sap::SapShims shims_;
  NacExtraShims extra_;
  std::map<uint64_t, CfObj> cf_objs_;
  uint64_t next_cf_id_ = 0x70000001ULL;
  std::map<uint32_t, std::string> io_objs_;
  uint32_t next_io_id_ = 0x3001u;
  std::map<uint64_t, crypto::Sha256> sha256_ctxs_;
  uint64_t fn_init_ = 0;
  uint64_t fn_keyest_ = 0;
  uint64_t fn_sign_ = 0;
  uint64_t fn_dispose_ = 0;
  uint64_t fn_free_ = 0;
};

// --- Daemon state machine ---

class NacDaemon {
 public:
  explicit NacDaemon(std::string state_dir) : state_dir_(std::move(state_dir)) {}
  ~NacDaemon() {
    pthread_mutex_lock(&mu_);
    teardown_session_locked();
    engine_.reset();
    pthread_mutex_unlock(&mu_);
  }

  void init_dirs() {
    mkdir("/var/jb/var", 0755);
    mkdir("/var/jb/var/db", 0755);
    mkdir(state_dir_.c_str(), 0755);
    chmod(state_dir_.c_str(), 0755);
  }

  bool ensure_image_cached() {
    // Fetch under image_mu_ only: sign()/health() must not block
    // behind a ~55MB download (minutes on mobile data).
    pthread_mutex_lock(&image_mu_);
    Bytes buf;
    bool ok = load_or_fetch_image_locked(buf);
    pthread_mutex_unlock(&image_mu_);
    return ok;
  }

  bool sign(const uint8_t* data, size_t len, Bytes& sig_out, std::string* err_out) {
    if (!ensure_image_cached()) {
      if (err_out) *err_out = "AppleAccount_26A434 unavailable (fetch failed, will retry)";
      return false;
    }
    pthread_mutex_lock(&mu_);
    bool ok = sign_locked(data, len, sig_out, err_out);
    if (!ok && engine_) {
      logf("NAC    retrying sign with fresh session...");
      teardown_session_locked();
      ok = sign_locked(data, len, sig_out, err_out);
    }
    pthread_mutex_unlock(&mu_);
    return ok;
  }

  NSDictionary* health() {
    bool cached = (access(image_cache_path().c_str(), R_OK) == 0);
    bool busy = (pthread_mutex_trylock(&mu_) != 0);
    bool eng = false, sess = false;
    uint64_t hs = 0, sc = 0;
    if (!busy) {
      eng = (engine_ != nullptr);
      sess = (nac_ctx_ != 0 && (monotonic_ms() - nac_established_ms_) < kSessionTtlMs);
      hs = handshakes_; sc = signed_count_;
      pthread_mutex_unlock(&mu_);
    }
    return @{
      @"ok": @YES,
      @"busy": @(busy),
      @"version": @IDROID_PKG_VERSION,
      @"signer": @"idroid-nacd (Unicorn ARM64 + AppleAccount 26A434)",
      @"appleaccount_cached": @(cached),
      @"engine_ready": @(eng),
      @"session_ready": @(sess),
      @"handshakes": @(hs),
      @"signed_count": @(sc),
    };
  }

 private:
  std::string image_cache_path() const { return state_dir_ + "/AppleAccount_26A434"; }

  bool load_or_fetch_image_locked(Bytes& buf) {
    char sha_hex[65] = {0};
    if (read_file_bytes(image_cache_path(), 16 * 1024 * 1024, buf) &&
        verify_sha256(buf.data(), buf.size(), kAppleAccountSha256, sha_hex)) {
      return true;
    }

    int64_t t0 = monotonic_ms();
    uint64_t b0 = assets::detail::fetched_bytes();
    uint64_t r0 = assets::detail::range_requests();
    logf("FETCH  extracting macOS 27.0.1 (26A434) AppleAccount via HTTP Range...");
    try {
      auto restore = assets::detail::PinnedRestore::open();
      auto system_os = assets::detail::SystemOsCache::open(restore);
      Bytes exported = assets::detail::export_image(system_os, kAppleAccountImagePath);
      if (!verify_sha256(exported.data(), exported.size(), kAppleAccountSha256, sha_hex)) {
        logf("ERROR  AppleAccount SHA-256 mismatch: got %.16s", sha_hex);
        return false;
      }
      int64_t elapsed = monotonic_ms() - t0;
      double dl_mb = static_cast<double>(assets::detail::fetched_bytes() - b0) / 1e6;
      uint64_t reqs = assets::detail::range_requests() - r0;
      if (write_file_atomic(image_cache_path(), exported.data(), exported.size())) {
        logf("FETCH  cached verified AppleAccount_26A434 (%zu B sha256=%.16s dl=%.2fMB reqs=%llu in %lldms)",
             exported.size(), sha_hex, dl_mb, static_cast<unsigned long long>(reqs),
             static_cast<long long>(elapsed));
        // Clean up legacy x86 AOSKit cache if left over from v0.3.0
        unlink((state_dir_ + "/AOSKit_x86_64").c_str());
      } else {
        logf("WARN   verified AppleAccount_26A434 (%zu B) but failed to cache (errno=%d)",
             exported.size(), errno);
      }
      buf = std::move(exported);
      return true;
    } catch (const std::exception& e) {
      logf("ERROR  AppleAccount extraction failed: %s", e.what());
      return false;
    }
  }

  bool ensure_engine_locked(std::string* err_out) {
    if (engine_) return true;
    Bytes buf;
    if (!load_or_fetch_image_locked(buf)) {
      if (err_out) *err_out = "AppleAccount_26A434 unavailable";
      return false;
    }
    try {
      SyntheticIdentity ident = SyntheticIdentity::load_from_state_dir(state_dir_);
      engine_ = std::make_unique<Arm64NacEngine>(buf, std::move(ident));
      logf("ENGINE Unicorn ARM64 NAC ready (AppleAccount=%zu B model=%s os=%s)",
           buf.size(), engine_->identity().hw_model.c_str(),
           engine_->identity().os_version.c_str());
      return true;
    } catch (const std::exception& e) {
      engine_.reset();
      if (err_out) *err_out = std::string("Arm64NacEngine init failed: ") + e.what();
      logf("ERROR  Arm64NacEngine init failed: %s", e.what());
      return false;
    }
  }

  void teardown_session_locked() {
    if (nac_ctx_ != 0 && engine_) {
      engine_->dispose(nac_ctx_);
    }
    nac_ctx_ = 0;
    nac_established_ms_ = 0;
  }

  bool ensure_session_locked(std::string* err_out) {
    if (!ensure_engine_locked(err_out)) return false;
    int64_t now = monotonic_ms();
    if (nac_ctx_ != 0 && (now - nac_established_ms_) < kSessionTtlMs) return true;
    teardown_session_locked();

    int64_t t0 = monotonic_ms();
    try {
      if (cached_cert_.empty()) {
        auto resp = http::send(http::Request::get(kNacCertUrl), 1 << 20);
        if (resp.status != 200 || resp.body.size() < 100) {
          std::string msg = "qualify/cert failed HTTP " + std::to_string(resp.status);
          logf("ERROR  %s", msg.c_str());
          if (err_out) *err_out = msg;
          return false;
        }
        cached_cert_ = std::move(resp.body);
        logf("NAC    qualify/cert OK (%zu bytes)", cached_cert_.size());
      }

      uint64_t ctx = 0;
      Bytes req_bytes;
      int32_t rc = engine_->init(cached_cert_, ctx, req_bytes);
      if (rc != 0 || ctx == 0 || req_bytes.empty()) {
        cached_cert_.clear();
        std::string msg = "NACInit failed rc=" + std::to_string(rc);
        logf("ERROR  %s", msg.c_str());
        if (err_out) *err_out = msg;
        return false;
      }

      NSString* b64Req = [[NSData dataWithBytes:req_bytes.data() length:req_bytes.size()]
          base64EncodedStringWithOptions:0];
      http::Request sreq = http::Request::get(kNacSessionUrl);
      sreq.headers.set("X-MMe-Nas-Session", b64Req.UTF8String ?: "");
      auto sresp = http::send(sreq, 1 << 20);
      if (sresp.status != 200 || sresp.body.empty()) {
        engine_->dispose(ctx);
        std::string msg = "qualify/session failed HTTP " + std::to_string(sresp.status);
        logf("ERROR  %s", msg.c_str());
        if (err_out) *err_out = msg;
        return false;
      }

      Bytes sess_info;
      @autoreleasepool {
        NSData* raw = [NSData dataWithBytes:sresp.body.data() length:sresp.body.size()];
        id parsed = [NSJSONSerialization JSONObjectWithData:raw options:0 error:nil];
        NSString* b64Sess =
            [parsed isKindOfClass:[NSDictionary class]] ? ((NSDictionary*)parsed)[@"session-info"] : nil;
        NSData* dec = [b64Sess isKindOfClass:[NSString class]]
                          ? [[NSData alloc]
                                initWithBase64EncodedString:b64Sess
                                                    options:NSDataBase64DecodingIgnoreUnknownCharacters]
                          : nil;
        if (dec && dec.length > 0) {
          const uint8_t* p = static_cast<const uint8_t*>(dec.bytes);
          sess_info.assign(p, p + dec.length);
        }
      }
      if (sess_info.empty()) {
        engine_->dispose(ctx);
        std::string msg = "qualify/session missing session-info";
        logf("ERROR  %s", msg.c_str());
        if (err_out) *err_out = msg;
        return false;
      }

      rc = engine_->key_establishment(ctx, sess_info);
      if (rc != 0) {
        engine_->dispose(ctx);
        cached_cert_.clear();
        std::string msg = "NACKeyEstablishment failed rc=" + std::to_string(rc);
        logf("ERROR  %s", msg.c_str());
        if (err_out) *err_out = msg;
        return false;
      }

      nac_ctx_ = ctx;
      nac_established_ms_ = monotonic_ms();
      ++handshakes_;
      logf("NAC    session established #%llu in %lldms (cert=%zu req=%zu sess=%zu)",
           static_cast<unsigned long long>(handshakes_),
           static_cast<long long>(nac_established_ms_ - t0),
           cached_cert_.size(), req_bytes.size(), sess_info.size());
      return true;
    } catch (const std::exception& e) {
      std::string msg = std::string("NAC handshake exception: ") + e.what();
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
  }

  bool sign_locked(const uint8_t* data, size_t len, Bytes& sig_out, std::string* err_out) {
    sig_out.clear();
    if (!ensure_session_locked(err_out)) return false;
    try {
      int32_t rc = engine_->sign(nac_ctx_, BytesView(data, len), sig_out);
      if (rc != 0 || sig_out.empty()) {
        std::string msg = "NACSign failed rc=" + std::to_string(rc);
        logf("ERROR  %s", msg.c_str());
        if (err_out) *err_out = msg;
        return false;
      }
      ++signed_count_;
      logf("NAC    sign #%llu in=%zu -> sig=%zu B",
           static_cast<unsigned long long>(signed_count_), len, sig_out.size());
      return true;
    } catch (const std::exception& e) {
      std::string msg = std::string("NACSign exception: ") + e.what();
      logf("ERROR  %s", msg.c_str());
      if (err_out) *err_out = msg;
      return false;
    }
  }

  std::string state_dir_;
  pthread_mutex_t mu_ = PTHREAD_MUTEX_INITIALIZER;
  pthread_mutex_t image_mu_ = PTHREAD_MUTEX_INITIALIZER;
  std::unique_ptr<Arm64NacEngine> engine_;
  uint64_t nac_ctx_ = 0;
  int64_t nac_established_ms_ = 0;
  Bytes cached_cert_;
  uint64_t handshakes_ = 0;
  uint64_t signed_count_ = 0;
};

NacDaemon* g_daemon = nullptr;

void write_http(int fd, int code, const char* reason, const char* ctype,
                const void* body, size_t len) {
  char hdr[256];
  int hl = snprintf(hdr, sizeof(hdr),
                    "HTTP/1.1 %d %s\r\n"
                    "Content-Type: %s\r\n"
                    "Content-Length: %zu\r\n"
                    "Cache-Control: no-store\r\n"
                    "Connection: close\r\n\r\n",
                    code, reason, ctype, len);
  auto send_all = [fd](const uint8_t* p, size_t n) {
    while (n > 0) {
      ssize_t w = write(fd, p, n);
      if (w < 0 && errno == EINTR) continue;
      if (w <= 0) break;
      p += w;
      n -= static_cast<size_t>(w);
    }
  };
  if (hl > 0) send_all(reinterpret_cast<const uint8_t*>(hdr), static_cast<size_t>(hl));
  if (body && len > 0) send_all(static_cast<const uint8_t*>(body), len);
}

void write_json(int fd, int code, const char* reason, NSDictionary* obj) {
  NSData* d = [NSJSONSerialization dataWithJSONObject:obj options:0 error:nil];
  if (!d) {
    const char* e = "{\"ok\":false}";
    write_http(fd, 500, "Internal Server Error", "application/json", e, strlen(e));
    return;
  }
  write_http(fd, code, reason, "application/json", d.bytes, d.length);
}

void* handle_client(void* arg) {
  int fd = static_cast<int>(reinterpret_cast<intptr_t>(arg));
  @autoreleasepool {
    struct timeval tv{200, 0};  // cold sign >30s on mobile data; client waits 180s
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));

    std::vector<uint8_t> buf;
    buf.reserve(4096);
    uint8_t tmp[4096];
    size_t hdr_end = std::string::npos;
    size_t content_len = 0;

    while (buf.size() < 1024 * 1024) {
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
            for (char& c : lower) {
              if (c >= 'A' && c <= 'Z') c += ('a' - 'A');
            }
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

    std::string first_line(
        reinterpret_cast<const char*>(buf.data()),
        std::string_view(reinterpret_cast<const char*>(buf.data()), hdr_end).find("\r\n"));
    size_t sp1 = first_line.find(' ');
    size_t sp2 = (sp1 != std::string::npos) ? first_line.find(' ', sp1 + 1) : std::string::npos;
    if (sp1 == std::string::npos || sp2 == std::string::npos) {
      write_json(fd, 400, "Bad Request", @{@"error": @"malformed"});
      close(fd);
      return nullptr;
    }
    std::string method = first_line.substr(0, sp1);
    std::string target = first_line.substr(sp1 + 1, sp2 - sp1 - 1);
    std::string path = target.substr(0, target.find('?'));

    if (method == "GET" && (path == "/health" || path == "/absinthe-healthz")) {
      write_json(fd, 200, "OK", g_daemon->health());
    } else if (method == "POST" && (path == "/absinthe-sign" || path == "/absinthe")) {
      const uint8_t* bptr =
          (buf.size() > hdr_end) ? (buf.data() + hdr_end) : reinterpret_cast<const uint8_t*>("");
      size_t blen = (buf.size() > hdr_end) ? (buf.size() - hdr_end) : 0;
      if (content_len > 0 && blen > content_len) blen = content_len;
      Bytes sig;
      std::string err;
      if (g_daemon->sign(bptr, blen, sig, &err) && !sig.empty()) {
        write_http(fd, 200, "OK", "application/octet-stream", sig.data(), sig.size());
      } else {
        write_json(fd, 503, "Service Unavailable",
                   @{@"ok": @NO, @"error": [NSString stringWithUTF8String:err.c_str()]});
      }
    } else {
      write_json(fd, 404, "Not Found", @{@"error": @"not_found"});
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
    bool fetch_only = false;

    for (int i = 1; i < argc; ++i) {
      if (strcmp(argv[i], "--port") == 0 && i + 1 < argc) {
        port = static_cast<uint16_t>(atoi(argv[++i]));
      } else if (strcmp(argv[i], "--state-dir") == 0 && i + 1 < argc) {
        state_dir = argv[++i];
      } else if (strcmp(argv[i], "--test-once") == 0) {
        test_once = true;
      } else if (strcmp(argv[i], "--fetch-only") == 0) {
        fetch_only = true;
      }
    }

    g_log_stderr = (test_once || fetch_only);
    log_open();
    logf("START  idroid-nacd v%s pid=%d state=%s port=%u (Unicorn ARM64)",
         IDROID_PKG_VERSION, getpid(), state_dir.c_str(), port);

    http::set_client(std::make_shared<IosUrlSessionHttpClient>());

    NacDaemon daemon(state_dir);
    daemon.init_dirs();
    g_daemon = &daemon;

    if (fetch_only) {
      return daemon.ensure_image_cached() ? 0 : 1;
    }

    if (test_once) {
      const char* sample = "<plist><dict><key>test</key><true/></dict></plist>";
      Bytes sig;
      std::string err;
      if (!daemon.sign(reinterpret_cast<const uint8_t*>(sample), strlen(sample), sig, &err)) {
        logf("TEST   NAC sign FAILED: %s", err.c_str());
        return 1;
      }
      logf("TEST   NAC sign OK: in=%zu -> sig=%zu bytes", strlen(sample), sig.size());
      return 0;
    }

    int srv = socket(AF_INET, SOCK_STREAM, 0);
    if (srv < 0) {
      logf("FATAL  socket failed errno=%d", errno);
      return 1;
    }
    int one = 1;
    setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));

    struct sockaddr_in sin{};
    sin.sin_family = AF_INET;
    sin.sin_port = htons(port);
    sin.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (bind(srv, reinterpret_cast<struct sockaddr*>(&sin), sizeof(sin)) != 0) {
      logf("FATAL  bind 127.0.0.1:%u failed errno=%d", port, errno);
      close(srv);
      return 1;
    }
    if (listen(srv, 16) != 0) {
      logf("FATAL  listen failed errno=%d", errno);
      close(srv);
      return 1;
    }
    logf("READY  listening on http://127.0.0.1:%u", port);

    // Background prefetch of AppleAccount_26A434 after boot so first iCloud login is fast
    pthread_t pf_th;
    if (pthread_create(&pf_th, nullptr, [](void*) -> void* {
          @autoreleasepool {
            // Guest network may not be ready at boot+6s (mobile data
            // especially): retry with backoff until cached.
            const int delays[] = {6, 15, 30, 60, 120, 120, 120};
            for (int d : delays) {
              sleep(d);
              if (g_stop.load() || !g_daemon) return nullptr;
              if (g_daemon->ensure_image_cached()) {
                logf("FETCH  prefetch complete");
                return nullptr;
              }
              logf("FETCH  prefetch failed, retrying");
            }
          }
          return nullptr;
        }, nullptr) == 0) {
      pthread_detach(pf_th);
    }

    while (!g_stop.load()) {
      int cfd = accept(srv, nullptr, nullptr);
      if (cfd < 0) {
        if (errno == EINTR) continue;
        usleep(50000);
        continue;
      }
      pthread_t th;
      if (pthread_create(&th, nullptr, handle_client,
                         reinterpret_cast<void*>(static_cast<intptr_t>(cfd))) == 0) {
        pthread_detach(th);
      } else {
        close(cfd);
      }
    }
    close(srv);
    logf("STOP   idroid-nacd exiting");
    return 0;
  }
}
