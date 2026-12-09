/* hwprobe/evexc4_probe.c — D522 set BD (Z3-C4): the EVEX.128 spellings of seven VEX.128-only moves (vmovd, vmovq,
   vmov{l,h}p{s,d}, vpextr{b,w,d,q}, vextractps, vpinsr{b,w,d,q}), at registers 0-15 (`{evex}`) and 16-31, register, GPR
   and memory forms. x86isa refuses all of them (D522 P1), so a processor is their only referee. Set AT's probe
   (`evexmov_probe.c`) and frame, with TWO GPRs added, because four of the seven arms read or write a general register and
   set AT's frame holds none: RAX and R9 IN (offsets 784, 792 of the frame), loaded by the function just before its
   instruction, and OUT (800, 808), stored just after it; each row carries both GPRs' seeds and expected values.
   Per row it seeds ZMM1, ZMM2, ZMM3, ZMM17, ZMM18, ZMM19 (512 bits each), RAX, R9 and the six arithmetic flags, sets RBX
   to an address in a 4096-byte buffer whose byte k is ((k * 0x9E3779B97F4A7C15) mod 2^64) >> 56, runs one function of
   `evexc4_ops.S`, and compares with the expectation hwprobe/mk_evexc4_rows.py derived: all 512 bits of the six
   registers (an EVEX.128 write's zeroing of bits 511:128, and every register the row does not write), all 64 bits of RAX
   and R9 (a 32-bit or narrower GPR write's zeroing of bits 63:32, and the GPR the row does not write), the six flags
   unchanged, and the whole buffer (a store's bytes, and nothing else). No row of set BD FAULTS (no form has an alignment
   rule); the FAULT path is set AT's and is kept so the two probes differ only where the GPRs are read.
   It refuses (exit 2) unless each function's bytes at its `_at` label are the declared instruction, and (exit 3) unless
   CPUID 07H.0:EBX[16] (AVX512F), [17] (AVX512DQ), [30] (AVX512BW) and [31] (AVX512VL) are set and XCR0 enables the SSE,
   AVX, opmask, ZMM_Hi256 and Hi16_ZMM state (bits 1, 2, 5, 6, 7): set AT's guard, unchanged (C4 needs F, BW for the
   b/w extracts and inserts, DQ for the d/q ones; VL is stricter than C4 needs, and every part read so far with BW has it).
   `--cpuid` prints the processor line and the feature cells, then exits 0 or 3.
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. 3: refused by CPUID or XCR0.
   NOT READ: vpextrw's EVEX 0F 3A 15 register encoding; any GPR but RAX and R9; any address but the row's offsets. */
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
  uint64_t g[2], go[2];  /* D522: RAX and R9 in (offsets 784, 792), RAX and R9 out (800, 808) */
} __attribute__((aligned(64)));
typedef void (*zfn)(struct zio *, unsigned char *);

struct zrow {
  const char *name;
  zfn fn;
  const unsigned char *at;
  int off;           /* RBX = buf + 2048 + off */
  int fault;         /* 1: a #GP is expected at `at` */
  unsigned f;
  uint64_t g[2], wg[2];  /* D522: RAX and R9 in, and their expected values */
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

#include "evexc4_rows.h"

/* D490 (set AZ): a rows header may require CPUID 07H.0:ECX bits beside the four EBX features (set AZ's VPCLMULQDQ is bit
   10). Every other set defines nothing, so its guard, its output and its exit codes are unchanged. */
#ifndef ZREQ_ECX7
#define ZREQ_ECX7 0u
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
  if (ZREQ_ECX7 != 0u) printf("cpuid.07.ecx %08x  required %08x  VPCLMULQDQ=%u\n", c7, ZREQ_ECX7, (c7 >> 10) & 1u);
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
    memcpy(io.g, r->g, sizeof io.g);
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
    int gok = memcmp(io.go, r->wg, sizeof io.go) == 0;
    int ok = regok && flg && memok && gok;
    if (!ok) bad++;
    printf("%s %-32s rax %016llx r9 %016llx zmm2 %016llx..%016llx zmm18 %016llx..%016llx%s%s%s%s\n",
           ok ? "ok  " : "DIFF", r->name, (unsigned long long)io.go[0], (unsigned long long)io.go[1],
           (unsigned long long)io.o[1][7], (unsigned long long)io.o[1][0], (unsigned long long)io.o[4][7],
           (unsigned long long)io.o[4][0], regok ? "" : "  REGISTERS DIFFER", flg ? "" : "  FLAGS DIFFER",
           memok ? "" : "  MEMORY DIFFERS", gok ? "" : "  GPRS DIFFER");
    if (!gok)
      printf("     gpr got  rax %016llx r9 %016llx\n     gpr want rax %016llx r9 %016llx\n",
             (unsigned long long)io.go[0], (unsigned long long)io.go[1], (unsigned long long)r->wg[0],
             (unsigned long long)r->wg[1]);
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
