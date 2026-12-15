/* hwprobe/evexmov_probe.c — D483 set AT: the four EVEX integer moves (VMOVDQA32, VMOVDQA64, VMOVDQU32, VMOVDQU64) at
   EVEX.128, EVEX.256 and EVEX.512, at registers 0-15 and 16-31, register, load and store forms. x86isa refuses all of them
   (D483 P1), so a processor is their only referee. A NEW probe, because no earlier frame holds a ZMM register or a
   register 16-31.
   Per row it seeds ZMM1, ZMM2, ZMM3, ZMM17, ZMM18, ZMM19 (512 bits each) and the six arithmetic flags, sets RBX to an
   address in a 4096-byte buffer whose byte k is ((k * 0x9E3779B97F4A7C15) mod 2^64) >> 56, runs one function of
   `evexmov_ops.S`, and compares with the expectation hwprobe/mk_evexmov_rows.py derived. A RUN row: all 512 bits of the
   six registers (so an EVEX.128/256 write's zeroing of bits 511:len, and an untouched neighbour in each half, are read),
   the six flags unchanged, and the whole buffer (a store's bytes, and nothing else). A FAULT row (a `dqa` access at an
   address aligned to len/16 and not len/8): a signal at the instruction's own address and the buffer unchanged; on Linux
   it must be set AS's #GP signature, SIGSEGV with si_code SI_KERNEL and si_addr 0 (D461); macOS prints it, uncompared.
   It refuses (exit 2) unless each function's bytes at its `_at` label are the declared instruction, and (exit 3) unless
   CPUID 07H.0:EBX[16] (AVX512F), [17] (AVX512DQ), [30] (AVX512BW) and [31] (AVX512VL) are set and XCR0 enables the SSE,
   AVX, opmask, ZMM_Hi256 and Hi16_ZMM state (bits 1, 2, 5, 6, 7). D485 widened the guard from AVX512F alone for every set
   this probe runs: set AV's byte/word kinds need BW, its FP logic needs DQ, and every EVEX.128/256 row (sets AT, AU, AV)
   needs VL. D490: a rows header may require 07H.0:ECX bits too (`ZREQ_ECX7`; set AZ's VPCLMULQDQ, bit 10, D526's
   set BF's AVX512_VNNI, bit 11, and D527's set BG's AVX512_VBMI, bit 1), refused the same way, exit 3. `--cpuid` prints the processor line and the feature cells, then exits 0 or 3.
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. 3: refused by CPUID or XCR0.
   NOT READ: masked, broadcast or rounding spellings (Z2, Z4); any address but the three offsets; which exception on
   macOS (that leg refuses by CPUID: the i7-8700B has no AVX-512, D450 section 7). */
#define _GNU_SOURCE
#include <cpuid.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#ifdef __APPLE__
#include <sys/ucontext.h>
#else
#include <ucontext.h>
#endif

struct zio {
  uint64_t z[6][8];  /* the seeds: ZMM1 ZMM2 ZMM3 ZMM17 ZMM18 ZMM19 */
  uint64_t o[6][8];  /* the same six, read back */
  uint64_t f, fo;    /* RFLAGS in (the six arithmetic flags), RFLAGS out */
} __attribute__((aligned(64)));
typedef void (*zfn)(struct zio *, unsigned char *);

struct zrow {
  const char *name;
  zfn fn;
  const unsigned char *at;
  int off;           /* RBX = buf + 2048 + off */
  int fault;         /* 1: a #GP is expected at `at` */
  unsigned f;
  uint64_t z[48], w[48];  /* the six registers' seeds and expected values, 8 words each, frame order */
  int woff, wlen;    /* a store's bytes: buf[woff .. woff + wlen) := wb */
  uint64_t wb[8];
  /* D487 (set AW): a SEED, buf[soff .. soff + slen) := sb before the instruction, folded into the expected buffer. A row
     that leaves these out (sets AT, AU, AV: positional initializers) zero-fills them, so slen = 0 and nothing changes. */
  int soff, slen;
  uint64_t sb[8];
};

struct zop {
  const char *name;
  const unsigned char *at;
  unsigned len;
  unsigned char bytes[8];
};

#include "evexmov_rows.h"

/* D490 (set AZ): a rows header may require CPUID 07H.0:ECX bits beside the four EBX features (set AZ's VPCLMULQDQ is bit
   10). Every other set defines nothing, so its guard, its output and its exit codes are unchanged. */
#ifndef ZREQ_ECX7
#define ZREQ_ECX7 0u
#endif

/* D538 (set BN): a rows header may also require CPUID 07H.0:EBX bits beyond set AT's four (set BN's AVX512CD is bit 28).
   Every other set defines nothing, so its guard, its output and its exit codes are unchanged. */
#ifndef ZREQ_EBX7
#define ZREQ_EBX7 0u
#endif

#define ARITH 0x8d5u

static unsigned char buf[4096] __attribute__((aligned(64)));
static unsigned char ref[4096], want[4096];
static sigjmp_buf jb;
static volatile uint64_t got_rip, got_addr;
static volatile int got_code;

static void on_fault(int sig, siginfo_t *si, void *ctx) {
  ucontext_t *uc = (ucontext_t *)ctx;
  got_code = si->si_code;
  got_addr = (uint64_t)(uintptr_t)si->si_addr;
#ifdef __APPLE__
  got_rip = uc->uc_mcontext->__ss.__rip;
#else
  got_rip = (uint64_t)uc->uc_mcontext.gregs[REG_RIP];
#endif
  siglongjmp(jb, sig);
}

static int install(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_fault;
  sa.sa_flags = SA_SIGINFO;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGSEGV, &sa, 0) != 0 || sigaction(SIGBUS, &sa, 0) != 0 || sigaction(SIGILL, &sa, 0) != 0) {
    printf("REFUSED: cannot install the SIGSEGV/SIGBUS/SIGILL handler\n");
    return 2;
  }
  return 0;
}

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
  unsigned b7 = 0, c7 = 0;
  int avx512f = 0, dq = 0, bw = 0, vl = 0, avx2 = 0;
  if (__get_cpuid_max(0, 0) >= 7) {
    __cpuid_count(7, 0, a, b, c, d);
    b7 = b;
    c7 = c;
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
  /* D538: the line names EVERY further EBX bit a rows header here may require (set BN's bit 28), on a line of its own
     (`cpuid.07.ebx.req`, never the line above); mk_evexcd_rows.py's selftest reads this format. */
  if (ZREQ_EBX7 != 0u) printf("cpuid.07.ebx.req %08x  required %08x  AVX512CD=%u\n", b7, ZREQ_EBX7, (b7 >> 28) & 1u);
  if ((b7 & ZREQ_EBX7) != ZREQ_EBX7) {
    printf("REFUSED: this processor lacks a CPUID 07H.0:EBX feature this set requires (missing %08x)\n", ZREQ_EBX7 & ~b7);
    return 3;
  }
  /* D526: the line names EVERY ECX bit a rows header here may require (set AZ's bit 10, set BF's bit 11, set BG's bit 1, set BI's bit 6, set BM's bit 8), so a guard never
     prints one feature's name for another's bit; mk_evexvnni_rows.py's selftest reads this format. */
  if (ZREQ_ECX7 != 0u) printf("cpuid.07.ecx %08x  required %08x  VPCLMULQDQ=%u AVX512_VNNI=%u AVX512_VBMI=%u AVX512_VBMI2=%u GFNI=%u\n", c7, ZREQ_ECX7, (c7 >> 10) & 1u, (c7 >> 11) & 1u, (c7 >> 1) & 1u, (c7 >> 6) & 1u, (c7 >> 8) & 1u);
  if ((c7 & ZREQ_ECX7) != ZREQ_ECX7) {
    printf("REFUSED: this processor lacks a CPUID 07H.0:ECX feature this set requires (missing %08x)\n", ZREQ_ECX7 & ~c7);
    return 3;
  }
  return 0;
}

static int check_ops(void) {
  int bad = 0;
  for (size_t i = 0; i < sizeof ZOPS / sizeof ZOPS[0]; i++) {
    if (memcmp(ZOPS[i].at, ZOPS[i].bytes, ZOPS[i].len) != 0) {
      printf("REFUSED %s: the bytes at its _at label are not the declared instruction\n", ZOPS[i].name);
      bad = 1;
    }
  }
  return bad;
}

int main(int argc, char **argv) {
  size_t n = sizeof ZROWS / sizeof ZROWS[0], bad = 0, nfault = 0;
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops() || install()) return 2;
  for (size_t k = 0; k < sizeof buf; k++) ref[k] = (unsigned char)(((uint64_t)k * 0x9E3779B97F4A7C15ULL) >> 56);
  for (size_t i = 0; i < n; i++) {
    const struct zrow *r = &ZROWS[i];
    static struct zio io;
    memset(&io, 0, sizeof io);
    memcpy(buf, ref, sizeof buf);
    if (r->slen) memcpy(buf + r->soff, r->sb, (size_t)r->slen);
    memcpy(io.z, r->z, sizeof io.z);
    io.f = r->f;
    got_rip = 0; got_addr = 0; got_code = 0;
    int sig = sigsetjmp(jb, 1);
    if (sig == 0) r->fn(&io, buf + 2048 + r->off);
    int memok;
    if (r->fault) {
      nfault++;
      memcpy(want, ref, sizeof want);
      if (r->slen) memcpy(want + r->soff, r->sb, (size_t)r->slen);
      memok = memcmp(buf, want, sizeof buf) == 0;
      int at = sig != 0 && got_rip == (uint64_t)(uintptr_t)r->at;
#ifdef __APPLE__
      int gp = 1; /* printed, never compared (this leg refuses by CPUID before any row) */
#else
      int gp = sig == SIGSEGV && got_code == SI_KERNEL && got_addr == 0;
#endif
      int ok = sig != 0 && at && gp && memok;
      if (!ok) bad++;
      printf("%s %-26s FAULT want: signal %d si_code %d si_addr %llx rip %s%s%s\n", ok ? "ok  " : "DIFF", r->name, sig,
             got_code, (unsigned long long)got_addr, sig ? (at ? "at its instruction" : "ELSEWHERE") : "none (it RAN)",
             gp ? "" : "  NOT THE #GP SIGNATURE", memok ? "" : "  MEMORY WRITTEN");
      continue;
    }
    if (sig != 0) {
      bad++;
      printf("DIFF %-26s RUN want: FAULTED, signal %d si_code %d rip %s\n", r->name, sig, got_code,
             got_rip == (uint64_t)(uintptr_t)r->at ? "at its instruction" : "elsewhere");
      continue;
    }
    memcpy(want, ref, sizeof want);
    if (r->slen) memcpy(want + r->soff, r->sb, (size_t)r->slen);
    if (r->wlen) memcpy(want + r->woff, r->wb, (size_t)r->wlen);
    memok = memcmp(buf, want, sizeof buf) == 0;
    int regok = memcmp(io.o, r->w, sizeof io.o) == 0;
    int flg = (unsigned)(io.fo & ARITH) == (r->f & ARITH);
    int ok = regok && flg && memok;
    if (!ok) bad++;
    printf("%s %-26s zmm2 %016llx..%016llx zmm18 %016llx..%016llx%s%s%s\n", ok ? "ok  " : "DIFF", r->name,
           (unsigned long long)io.o[1][7], (unsigned long long)io.o[1][0], (unsigned long long)io.o[4][7],
           (unsigned long long)io.o[4][0], regok ? "" : "  REGISTERS DIFFER", flg ? "" : "  FLAGS DIFFER",
           memok ? "" : "  MEMORY DIFFERS");
    if (!regok)
      for (int k = 0; k < 6; k++)
        if (memcmp(io.o[k], r->w + 8 * k, 64) != 0) {
          printf("     reg %d got ", k);
          for (int j = 7; j >= 0; j--) printf("%016llx", (unsigned long long)io.o[k][j]);
          printf("\n     reg %d want", k);
          for (int j = 7; j >= 0; j--) printf("%016llx", (unsigned long long)r->w[8 * k + j]);
          printf("\n");
        }
  }
  printf("rows %zu (fault %zu, run %zu) disagreements %zu\n", n, nfault, n - nfault, bad);
  return bad ? 1 : 0;
}
