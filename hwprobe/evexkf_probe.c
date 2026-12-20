/* hwprobe/evexkf_probe.c — D585 set CE: VCMPPS/PD into a mask at EVEX, plain and with {sae}. x86isa refuses every EVEX encoding
   (D481 §1), so a processor is the only referee. Set BX's probe (kcmp_probe.c: its features() and check_ops() verbatim) with
   three things it does not have: MXCSR in and out (set BC's offsets, 784 to 792; k0-k7 in at 800, out at 864), a memory
   operand seeded per row, and a handler, so that an #XM is a FAULTED row and never a dead run.
   Per row: ZMM1-3 and ZMM17-19, k0-k7, the six arithmetic flags and MXCSR are seeded; RBX points into a 4096-byte buffer whose
   byte k is ((k * 0x9E3779B97F4A7C15) mod 2^64) >> 56, `slen` bytes of it replaced by the row's operand; one function of
   evexkf_ops.S runs; and all eight k registers, MXCSR, the six ZMM registers, the flags and the whole buffer are compared.
   ⭐ D588 set CG: the same probe built with -DKF_ECX7, whose rows end in the CPUID 07H.0:ECX bits they need; a row without them is
   SKIPPED and counted. ⭐ D589 set CH: and with -DKF_ZOUT, whose rows carry the six ZMM registers expected after (without it they must be
   unchanged) and RBX's offset. Without the switches this file compiles to the code set CE was read with.
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. 3: refused by CPUID or XCR0. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <setjmp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct kzop { const char *name; const unsigned char *at; unsigned len; unsigned char bytes[12]; };
struct kfio { uint64_t z[6][8], o[6][8], f, fo; uint32_t mx, mxo, mxd, pad; uint64_t k[8], ko[8]; } __attribute__((aligned(64)));
typedef void (*kffn)(struct kfio *, unsigned char *);
struct kfrow { const char *name; kffn fn; unsigned f, d, mx, wmx; uint64_t z[48], k[8], kw[8]; int soff, slen; uint64_t sb[8];
#ifdef KF_ZOUT
  uint64_t wz[48];
  int off;
#endif
#ifdef KF_ECX7
  unsigned rq;
#endif
};
#ifdef KF_ECX7
static unsigned g_ecx7;
#endif
_Static_assert(offsetof(struct kfio, o) == 384 && offsetof(struct kfio, f) == 768 && offsetof(struct kfio, mx) == 784 &&
               offsetof(struct kfio, k) == 800 && offsetof(struct kfio, ko) == 864, "evexkf_ops.S's offsets");

#include "evexkf_rows.h"

#define ARITH 0x8d5u
static unsigned char buf[4096] __attribute__((aligned(64)));
static unsigned char ref[4096], want[4096];
static sigjmp_buf jb;
static void on(int sig) { siglongjmp(jb, sig); }

static int features(void) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  char brand[49] = {0};
  if (__get_cpuid_max(0x80000000u, 0) >= 0x80000004u) {
    for (unsigned i = 0; i < 3; i++) {
      __cpuid(0x80000002u + i, a, b, c, d);
      memcpy(brand + 16 * i, &a, 4); memcpy(brand + 16 * i + 4, &b, 4);
      memcpy(brand + 16 * i + 8, &c, 4); memcpy(brand + 16 * i + 12, &d, 4);
    }
  }
  printf("brand %s\n", brand);
  if (!__get_cpuid(1, &a, &b, &c, &d)) {
    printf("REFUSED: CPUID leaf 1 is not available\n");
    return 2;
  }
  int osxsave = (c >> 27) & 1;
  unsigned xlo = 0, xhi = 0;
  if (osxsave) __asm__ volatile("xgetbv" : "=a"(xlo), "=d"(xhi) : "c"(0));
  unsigned b7 = 0;
  int avx512f = 0, dq = 0, bw = 0, vl = 0, avx2 = 0;
  if (__get_cpuid_max(0, 0) >= 7) {
    __cpuid_count(7, 0, a, b, c, d);
    b7 = b;
#ifdef KF_ECX7
    g_ecx7 = c;
    printf("cpuid.07.ecx %08x  AVX512_BITALG=%u\n", c, (c >> 12) & 1u);
#endif
    avx512f = (b >> 16) & 1;
    dq = (b >> 17) & 1;
    bw = (b >> 30) & 1;
    vl = (b >> 31) & 1;
    avx2 = (b >> 5) & 1;
  }
  int state = (xlo & 0xe6u) == 0xe6u;
  printf("cpuid.07.ebx %08x xcr0 %08x  AVX512F=%d DQ=%d BW=%d VL=%d XCR0.SSE+AVX+K+ZMM=%d AVX2(control)=%d\n", b7, xlo,
         avx512f, dq, bw, vl, state, avx2);
  if (!(osxsave && avx512f && dq && bw && vl && state)) {
    printf("REFUSED: this processor or OS lacks AVX512F, DQ, BW or VL, or the AVX-512 register state\n");
    return 3;
  }
  return 0;
}

static int check_ops(void) {
  int bad = 0;
  for (size_t i = 0; i < sizeof KZOPS / sizeof KZOPS[0]; i++) {
    if (memcmp(KZOPS[i].at, KZOPS[i].bytes, KZOPS[i].len) != 0) {
      printf("REFUSED %s: the bytes at its _at label are not the declared instruction\n", KZOPS[i].name);
      bad = 1;
    }
  }
  return bad;
}

int main(int argc, char **argv) {
  size_t n = sizeof KFROWS / sizeof KFROWS[0], bad = 0;
#ifdef KF_ECX7
  size_t skipped = 0;
#endif
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops()) return 2;
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on;
  sa.sa_flags = SA_NODEFER;
  if (sigaction(SIGFPE, &sa, 0) != 0 || sigaction(SIGILL, &sa, 0) != 0 || sigaction(SIGSEGV, &sa, 0) != 0) return 2;
  for (size_t k = 0; k < sizeof buf; k++) ref[k] = (unsigned char)(((uint64_t)k * 0x9E3779B97F4A7C15ULL) >> 56);
  for (size_t i = 0; i < n; i++) {
    const struct kfrow *r = &KFROWS[i];
    static struct kfio io;
#ifdef KF_ECX7
    if ((g_ecx7 & r->rq) != r->rq) {
      skipped++;
      printf("SKIP %-34s needs 07H.0:ECX %08x (missing %08x)\n", r->name, r->rq, r->rq & ~g_ecx7);
      continue;
    }
#endif
    memset(&io, 0, sizeof io);
    memcpy(want, ref, sizeof want);
    if (r->slen) memcpy(want + r->soff, r->sb, (size_t)r->slen);
    memcpy(buf, want, sizeof buf);
    memcpy(io.z, r->z, sizeof io.z);
    memcpy(io.k, r->k, sizeof io.k);
    io.f = r->f;
    io.mx = r->mx;
    io.mxd = 0x1f80u;
    int sig = sigsetjmp(jb, 1);
#ifdef KF_ZOUT
    if (sig == 0) r->fn(&io, buf + 2048 + r->off);
#else
    if (sig == 0) r->fn(&io, buf + 2048);
#endif
    if (sig != 0) {
      uint32_t d = 0x1f80u;
      __asm__ volatile("ldmxcsr %0" : : "m"(d));
      bad++;
      printf("DIFF %-34s FAULTED, signal %d\n", r->name, sig);
      continue;
    }
#ifdef KF_ZOUT
    const uint64_t *wz = r->wz;
#else
    const uint64_t *wz = r->z;
#endif
    int kok = memcmp(io.ko, r->kw, sizeof io.ko) == 0, zok = memcmp(io.o, wz, sizeof io.o) == 0;
    int flg = (unsigned)(io.fo & ARITH) == (r->f & ARITH), memok = memcmp(buf, want, sizeof buf) == 0, mxok = io.mxo == r->wmx;
    int ok = kok && zok && flg && memok && mxok;
    if (!ok) bad++;
    printf("%s %-34s k%u %016llx want %016llx mxcsr %04x want %04x%s%s%s%s%s\n", ok ? "ok  " : "DIFF", r->name, r->d,
           (unsigned long long)io.ko[r->d], (unsigned long long)r->kw[r->d], io.mxo, r->wmx, kok ? "" : "  K REGISTERS DIFFER",
           zok ? "" : "  ZMM REGISTERS DIFFER", flg ? "" : "  FLAGS DIFFER", memok ? "" : "  MEMORY DIFFERS", mxok ? "" : "  MXCSR DIFFERS");
  }
#ifdef KF_ECX7
  printf("rows %zu disagreements %zu skipped %zu\n", n, bad, skipped);
#else
  printf("rows %zu disagreements %zu\n", n, bad);
#endif
  return bad ? 1 : 0;
}
