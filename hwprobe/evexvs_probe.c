/* hwprobe/evexvs_probe.c — D581 set CC (Z2-7): the EVEX GATHERS and SCATTERS, a vector of addresses under an opmask. x86isa
   refuses every EVEX encoding (D481 §1), so a processor is the only referee. A NEW probe: set CA's takes faults and has a guard
   page, but compares opmasks that do not move and one run of bytes; here the opmask is cleared, a scatter writes up to
   sixteen places, and a fault can be REPAIRED and the instruction restarted.
   THE BUFFER is the 4096 bytes that end where a page with no access starts. Byte k is ((k * 0x9E3779B97F4A7C15) mod 2^64)
   >> 56, set AL's function, and the guard page's first VS_GUARD_LEN bytes continue it.
   Per row it seeds ZMM1-3 and ZMM17-19 (512 bits each), k0-k7 and the six arithmetic flags, sets RBX to buf + 2048, runs one
   function of `evexvs_ops.S`, and compares with the row hwprobe/mk_evexvs_rows.py derived:
     RUN   no signal; the six ZMM registers whole, the eight opmask registers at the row's `kw`, the six flags unchanged, the
           buffer and the guard page's seeded bytes whole.
     #UD   SIGILL at the instruction, memory unchanged.
     #PF   SIGSEGV at the instruction, si_code SEGV_ACCERR, si_addr inside the element the row names. What the instruction had
           already completed is not compared: no row claims it.
     RES   the same fault, once; the handler opens the page and returns, and the state at the end is compared as for RUN.
   It refuses (exit 2) unless each function's bytes at its `_at` label are the declared ones, and (exit 3) unless CPUID
   07H.0:EBX[16] (AVX512F), [30] (AVX512BW) and [31] (AVX512VL) are set and XCR0 enables the SSE, AVX, opmask, ZMM_Hi256 and
   Hi16_ZMM state. `--cpuid` prints the processor line and the feature cells, then exits 0 or 3.
   Set CY's second half is the same probe built with -DVS_BASE, whose rows carry `base`: RBX is buf + 2048 + base, mod 2^64, and may be
   any number at all, for an address is formed from it and it is never one itself. Without the switch this file compiles to the code set
   CC was read with.
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. 3: refused by CPUID or XCR0. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <setjmp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/ucontext.h>
#else
#include <ucontext.h>
#endif

#include "evexvs_rows.h"

/* evexvs_ops.S addresses the frame by these offsets (set BW's: set AT's 0-776, then k in 784 and out 848). */
_Static_assert(offsetof(struct kzio, o) == 384 && offsetof(struct kzio, f) == 768 && offsetof(struct kzio, fo) == 776,
               "set AT's offsets");
_Static_assert(offsetof(struct kzio, k) == 784 && offsetof(struct kzio, ko) == 848, "the k offsets");

#define ARITH 0x8d5u
#define BUF 4096
#define LEN (BUF + VS_GUARD_LEN)
enum { RUN = 0, UD = 2, PF = 3, RES = 4 };
static const char *const WANT[5] = {"RUN", "?", "#UD", "#PF", "RES"};
static const int REG[6] = {1, 2, 3, 17, 18, 19};

static unsigned char *buf, *guard;
static unsigned char ref[LEN], want[LEN];
static long pg;
static sigjmp_buf jb;
static volatile uint64_t got_rip, got_addr;
static volatile int got_code, reopen, faults;   /* reopen: this row repairs its first fault */

static void on_fault(int sig, siginfo_t *si, void *ctx) {
  ucontext_t *uc = (ucontext_t *)ctx;
  got_code = si->si_code;
  got_addr = (uint64_t)(uintptr_t)si->si_addr;
#ifdef __APPLE__
  got_rip = uc->uc_mcontext->__ss.__rip;
#else
  got_rip = (uint64_t)uc->uc_mcontext.gregs[REG_RIP];
#endif
  faults++;
  if (reopen && faults == 1 && sig == SIGSEGV && got_addr - (uint64_t)(uintptr_t)guard < (uint64_t)pg &&
      mprotect(guard, (size_t)pg, PROT_READ | PROT_WRITE) == 0)
    return;                                        /* the processor restarts the instruction */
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
  pg = sysconf(_SC_PAGESIZE);
  if (pg < BUF) {
    printf("REFUSED: page size %ld\n", pg);
    return 2;
  }
  unsigned char *m = mmap(0, (size_t)(2 * pg), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (m == MAP_FAILED || mprotect(m + pg, (size_t)pg, PROT_NONE) != 0) {
    printf("REFUSED: cannot map the buffer and its guard page\n");
    return 2;
  }
  guard = m + pg;
  buf = guard - BUF;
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
  unsigned b7 = 0;
  int avx512f = 0, bw = 0, vl = 0, avx2 = 0;
  if (__get_cpuid_max(0, 0) >= 7) {
    __cpuid_count(7, 0, a, b, c, d);
    b7 = b;
    avx512f = (b >> 16) & 1;
    bw = (b >> 30) & 1;
    vl = (b >> 31) & 1;
    avx2 = (b >> 5) & 1;
  }
  int state = (xlo & 0xe6u) == 0xe6u;
  printf("cpuid.07.ebx %08x xcr0 %08x  AVX512F=%d BW=%d VL=%d XCR0.SSE+AVX+K+ZMM=%d AVX2(control)=%d\n", b7, xlo, avx512f,
         bw, vl, state, avx2);
  if (!(osxsave && avx512f && bw && vl && state)) {
    printf("REFUSED: this processor or OS lacks AVX512F, BW or VL, or the AVX-512 register state\n");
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

/* the fault the row names; on macOS the code and address are printed, never compared (that leg refuses by CPUID). */
static int signature(const struct vsrow *r, int sig) {
#ifdef __APPLE__
  return r->want == UD ? sig == SIGILL : sig == SIGSEGV || sig == SIGBUS;
#else
  uint64_t g = (uint64_t)(uintptr_t)guard;
  if (r->want == UD) return sig == SIGILL;
  return sig == SIGSEGV && got_code == SEGV_ACCERR && got_addr >= g + (uint64_t)r->flo && got_addr < g + (uint64_t)r->fhi;
#endif
}

int main(int argc, char **argv) {
  size_t n = sizeof VSROWS / sizeof VSROWS[0], bad = 0, c[5] = {0, 0, 0, 0, 0};
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops() || install()) return 2;
  for (size_t k = 0; k < LEN; k++) ref[k] = (unsigned char)(((uint64_t)k * 0x9E3779B97F4A7C15ULL) >> 56);
  for (size_t i = 0; i < n; i++) {
    const struct vsrow *r = &VSROWS[i];
    static struct kzio io;
    memset(&io, 0, sizeof io);
    if (mprotect(guard, (size_t)pg, PROT_READ | PROT_WRITE) != 0) return 2;
    memcpy(buf, ref, LEN);
    if (mprotect(guard, (size_t)pg, PROT_NONE) != 0) return 2;
    memcpy(want, ref, LEN);
    for (int p = 0; p < r->np; p++) want[r->p[p].off] = r->p[p].b;
    memcpy(io.z, r->z, sizeof io.z);
    memcpy(io.k, r->k, sizeof io.k);
    io.f = r->f;
    got_rip = 0; got_addr = 0; got_code = 0; faults = 0;
    reopen = r->want == RES;
    c[r->want]++;
    int sig = sigsetjmp(jb, 1);
#ifdef VS_BASE
    if (sig == 0) r->fn(&io, (unsigned char *)((uint64_t)(uintptr_t)buf + 2048 + r->base));
#else
    if (sig == 0) r->fn(&io, buf + 2048);
#endif
    reopen = 0;
    int at = faults != 0 && got_rip == (uint64_t)(uintptr_t)r->at;
    if (mprotect(guard, (size_t)pg, PROT_READ | PROT_WRITE) != 0) return 2;
    int memok = memcmp(buf, want, LEN) == 0;
    long long ga = (long long)(got_addr - (uint64_t)(uintptr_t)guard);
    if (r->want == UD || r->want == PF) {
      int sg = sig != 0 && signature(r, sig);
      int ok = at && sg && faults == 1 && (memok || r->want == PF);
      if (!ok) bad++;
      printf("%s %-24s %s want: signal %d si_code %d rip %s", ok ? "ok  " : "DIFF", r->name, WANT[r->want], sig, got_code,
             sig ? (at ? "at its instruction" : "ELSEWHERE") : "none (it RAN)");
      if (r->want == PF) printf(" si_addr guard%+lld want [%d, %d)", ga, r->flo, r->fhi);
      printf("%s%s\n", sg ? "" : "  NOT ITS SIGNATURE", memok ? "" : "  MEMORY WRITTEN");
      continue;
    }
    if (sig != 0 || faults != (r->want == RES)) {
      bad++;
      printf("DIFF %-24s %s want: %d fault(s), signal %d si_code %d rip %s\n", r->name, WANT[r->want], faults, sig, got_code,
             at ? "at its instruction" : "elsewhere");
      continue;
    }
    int rok = r->want == RUN || at;
    int zok = memcmp(io.o, r->w, sizeof io.o) == 0;
    int kok = memcmp(io.ko, r->kw, sizeof io.ko) == 0;
    int flg = (unsigned)(io.fo & ARITH) == (r->f & ARITH);
    int ok = rok && zok && kok && flg && memok;
    if (!ok) bad++;
    uint64_t h = 0xcbf29ce484222325ULL;              /* FNV-1a over the registers, opmasks and memory read back */
    for (size_t b = 0; b < sizeof io.o; b++) h = (h ^ ((unsigned char *)io.o)[b]) * 0x100000001b3ULL;
    for (size_t b = 0; b < sizeof io.ko; b++) h = (h ^ ((unsigned char *)io.ko)[b]) * 0x100000001b3ULL;
    for (size_t b = 0; b < LEN; b++) h = (h ^ buf[b]) * 0x100000001b3ULL;
    printf("%s %-24s %s state %016llx%s%s%s%s%s\n", ok ? "ok  " : "DIFF", r->name, WANT[r->want], (unsigned long long)h,
           rok ? "" : "  FAULT ELSEWHERE", zok ? "" : "  ZMM REGISTERS DIFFER", kok ? "" : "  K REGISTERS DIFFER", flg ? "" : "  FLAGS DIFFER",
           memok ? "" : "  MEMORY DIFFERS");
    if (!memok)
      for (int b = 0; b < LEN; b++)
        if (buf[b] != want[b]) printf("     buf[%d] got %02x want %02x\n", b, buf[b], want[b]);
    if (!kok)
      for (int g = 0; g < 8; g++)
        if (io.ko[g] != r->kw[g])
          printf("     k%d got %016llx want %016llx\n", g, (unsigned long long)io.ko[g], (unsigned long long)r->kw[g]);
    if (!zok)
      for (int g = 0; g < 6; g++)
        for (int q = 0; q < 8; q++)
          if (io.o[g][q] != r->w[8 * g + q])
            printf("     zmm%d qword %d got %016llx want %016llx\n", REG[g], q, (unsigned long long)io.o[g][q],
                   (unsigned long long)r->w[8 * g + q]);
  }
  printf("rows %zu (run %zu, ud %zu, pf %zu, resumed %zu) disagreements %zu\n", n, c[RUN], c[UD], c[PF], c[RES], bad);
  return bad ? 1 : 0;
}
