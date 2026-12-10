/* hwprobe/evexbound_probe.c — D543 set BQ (Z3-C10b): VRCP14PD, VRCP14PS, VRSQRT14PD and VRSQRT14PS at EVEX.128, .256 and
   .512, registers 0-31, register sources, MEASURED on this processor. x86isa refuses every EVEX encoding (D543 P1), and the
   SDM BOUNDS these results ("relative error less than 2^-14") and defines no value, so this probe judges NOTHING (set AP's
   shape, `bound_probe.c`). Set BC's frame (`evexfp_probe.c`'s `struct zio`, `mk_evexfp_rows.PRE_POST` in the ops file):
   per row it seeds set AT's six registers (ZMM1, ZMM2, ZMM3, ZMM17, ZMM18, ZMM19, 512 bits each) and the six arithmetic
   flags, sets RBX into a 4096-byte buffer whose byte k is ((k * 0x9E3779B97F4A7C15) mod 2^64) >> 56, loads the row's
   MXCSR just before the instruction, runs one function of `evexbound_ops.S`, and prints the row whole:
       R <row> <MXCSR after> <the six flags after> <buffer unchanged: 1 or 0> <zmm1> <zmm2> <zmm3> <zmm17> <zmm18> <zmm19>
   each register as 128 hex digits, most significant first. A row that raises a signal prints `F <row> <signal>`, and
   the rows after it still run. hwprobe/mk_evexbound_rows.py --check REFEREES the output: the special cases exactly, every
   claimed lane by the strict 2^-14 predicate, the halted lanes READ, the frame, MXCSR and the flags exactly, and each
   source's result independent of MXCSR.RC.
   It refuses (exit 2) unless each function's bytes at its `_at` label are the declared instruction, and (exit 3) unless
   set AT's guard holds: CPUID 07H.0:EBX[16] (AVX512F), [17] (AVX512DQ), [30] (AVX512BW) and [31] (AVX512VL), and XCR0
   enabling the SSE, AVX, opmask, ZMM_Hi256 and Hi16_ZMM state (bits 1, 2, 5, 6, 7). `--cpuid` prints the processor line
   and the feature cells, then exits 0 or 3.
   Exit 0: every row was run and printed. 2: the harness is unusable. 3: refused by CPUID or XCR0.
   NOT READ: memory sources, masked or broadcast spellings (Z2), MXCSR.DAZ and FTZ (the model refuses both, D432). */
#define _GNU_SOURCE
#include <cpuid.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct zio {
  uint64_t z[6][8];  /* the seeds: ZMM1 ZMM2 ZMM3 ZMM17 ZMM18 ZMM19 */
  uint64_t o[6][8];  /* the same six, read back */
  uint64_t f, fo;    /* RFLAGS in (the six arithmetic flags), RFLAGS out */
  uint32_t mx, mxo, mxd, pad;  /* MXCSR in (offset 784), MXCSR out (788), MXCSR restored after (792): set BC's */
} __attribute__((aligned(64)));
typedef void (*zfn)(struct zio *, unsigned char *);

struct brow {
  const char *name;
  zfn fn;
  unsigned f, mx;    /* the six arithmetic flags in; MXCSR in */
  uint64_t z[48];    /* the six registers' seeds, 8 words each, frame order */
};

struct zop {
  const char *name;
  const unsigned char *at;
  unsigned len;
  unsigned char bytes[8];
};

#include "evexbound_rows.h"

#define ARITH 0x8d5u

static unsigned char buf[4096] __attribute__((aligned(64)));
static unsigned char ref[4096];
static sigjmp_buf jb;

static void on_fault(int sig) { siglongjmp(jb, sig); }

static int install(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_fault;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGSEGV, &sa, 0) != 0 || sigaction(SIGBUS, &sa, 0) != 0 || sigaction(SIGILL, &sa, 0) != 0 ||
      sigaction(SIGFPE, &sa, 0) != 0) {
    printf("REFUSED: cannot install the SIGSEGV/SIGBUS/SIGILL/SIGFPE handler\n");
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
  unsigned b7 = 0;
  int avx512f = 0, dq = 0, bw = 0, vl = 0, avx2 = 0;
  if (__get_cpuid_max(0, 0) >= 7) {
    __cpuid_count(7, 0, a, b, c, d);
    b7 = b;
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
  for (size_t i = 0; i < sizeof ZOPS / sizeof ZOPS[0]; i++) {
    if (memcmp(ZOPS[i].at, ZOPS[i].bytes, ZOPS[i].len) != 0) {
      printf("REFUSED %s: the bytes at its _at label are not the declared instruction\n", ZOPS[i].name);
      bad = 1;
    }
  }
  return bad;
}

int main(int argc, char **argv) {
  size_t n = sizeof BROWS / sizeof BROWS[0], nfault = 0;
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops() || install()) return 2;
  for (size_t k = 0; k < sizeof buf; k++) ref[k] = (unsigned char)(((uint64_t)k * 0x9E3779B97F4A7C15ULL) >> 56);
  for (size_t i = 0; i < n; i++) {
    const struct brow *r = &BROWS[i];
    static struct zio io;
    memset(&io, 0, sizeof io);
    memcpy(buf, ref, sizeof buf);
    memcpy(io.z, r->z, sizeof io.z);
    io.f = r->f;
    io.mx = r->mx;
    io.mxd = 0x1f80u;
    int sig = sigsetjmp(jb, 1);
    if (sig == 0) r->fn(&io, buf + 2048);
    if (sig != 0) {
      nfault++;
      printf("F %s %d\n", r->name, sig);
      continue;
    }
    printf("R %s %04x %03llx %d", r->name, io.mxo, (unsigned long long)(io.fo & ARITH), memcmp(buf, ref, sizeof buf) == 0);
    for (int k = 0; k < 6; k++) {
      printf(" ");
      for (int j = 7; j >= 0; j--) printf("%016llx", (unsigned long long)io.o[k][j]);
    }
    printf("\n");
  }
  printf("rows %zu forms %zu faulted %zu\n", n, sizeof ZOPS / sizeof ZOPS[0], nfault);
  return 0;
}
