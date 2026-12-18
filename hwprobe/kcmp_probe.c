/* hwprobe/kcmp_probe.c — D573 set BX (Z2-4a step 1b): integer results into a mask on silicon. x86isa refuses every EVEX
   encoding (D481 §1), so a processor is the only referee. Set BW's probe (evexk_probe.c), copied because its rows carry ONE
   k array (set BW writes no k register, so its seeds are its wants); a set BX row writes a k destination, so its rows
   carry the k SEEDS and the k WANTS apart, and the ZMM registers' want is their seeds (no row writes one).
   Per row it seeds ZMM1-3 and ZMM17-19 (512 bits each), k0-k7 (64 bits each) and the six arithmetic flags, sets RBX to
   the middle of a 4096-byte buffer whose byte k is ((k * 0x9E3779B97F4A7C15) mod 2^64) >> 56, runs one function of
   `kcmp_ops.S`, and compares with the expectation hwprobe/mk_kcmp_rows.py derived: all eight k registers (the
   destination's every bit, its bits at and above len/w included, and the seven others unchanged), all six ZMM registers
   whole and unchanged, the six flags unchanged, and the whole buffer unchanged (a memory row reads it, no row writes it).
   It refuses (exit 2) unless each function's bytes at its `_at` label are the declared instruction, and (exit 3) unless
   CPUID 07H.0:EBX[16] (AVX512F), [17] (AVX512DQ: VPMOVD2M and VPMOVQ2M), [30] (AVX512BW: the byte and word forms, and
   KMOVQ) and [31] (AVX512VL: EVEX.128 and .256) are set and XCR0 enables the SSE, AVX, opmask, ZMM_Hi256 and Hi16_ZMM
   state (bits 1, 2, 5, 6, 7). `--cpuid` prints the processor line and the feature cells, then exits 0 or 3.
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. 3: refused by CPUID or XCR0.
   NOT READ: a fault (no row takes one: `vpmov*2m` under a write mask is #UD and is not assembled). */
#define _GNU_SOURCE
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include <stddef.h>

#include "kcmp_rows.h"

/* kcmp_ops.S addresses the frame by these offsets (set BW's frame: set AT's 0-776, then K_IN 784 and K_OUT 848). */
_Static_assert(offsetof(struct kzio, o) == 384 && offsetof(struct kzio, f) == 768 && offsetof(struct kzio, fo) == 776,
               "set AT's offsets");
_Static_assert(offsetof(struct kzio, k) == 784 && offsetof(struct kzio, ko) == 848, "the k offsets");

#define ARITH 0x8d5u
static const int REG[6] = {1, 2, 3, 17, 18, 19};

static unsigned char buf[4096] __attribute__((aligned(64)));
static unsigned char ref[4096];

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
  for (size_t i = 0; i < sizeof KZOPS / sizeof KZOPS[0]; i++) {
    if (memcmp(KZOPS[i].at, KZOPS[i].bytes, KZOPS[i].len) != 0) {
      printf("REFUSED %s: the bytes at its _at label are not the declared instruction\n", KZOPS[i].name);
      bad = 1;
    }
  }
  return bad;
}

int main(int argc, char **argv) {
  size_t n = sizeof KCROWS / sizeof KCROWS[0], bad = 0;
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops()) return 2;
  for (size_t k = 0; k < sizeof buf; k++) ref[k] = (unsigned char)(((uint64_t)k * 0x9E3779B97F4A7C15ULL) >> 56);
  for (size_t i = 0; i < n; i++) {
    const struct kcrow *r = &KCROWS[i];
    static struct kzio io;
    memset(&io, 0, sizeof io);
    memcpy(buf, ref, sizeof buf);
    memcpy(io.z, r->z, sizeof io.z);
    memcpy(io.k, r->k, sizeof io.k);
    io.f = r->f;
    r->fn(&io, buf + 2048);
    int kok = memcmp(io.ko, r->kw, sizeof io.ko) == 0;
    int zok = memcmp(io.o, r->z, sizeof io.o) == 0;
    int flg = (unsigned)(io.fo & ARITH) == (r->f & ARITH);
    int memok = memcmp(buf, ref, sizeof buf) == 0;
    int ok = kok && zok && flg && memok;
    if (!ok) bad++;
    printf("%s %-36s k%u %016llx%s%s%s%s\n", ok ? "ok  " : "DIFF", r->name, r->d, (unsigned long long)io.ko[r->d],
           kok ? "" : "  K REGISTERS DIFFER", zok ? "" : "  ZMM REGISTERS DIFFER", flg ? "" : "  FLAGS DIFFER",
           memok ? "" : "  MEMORY DIFFERS");
    if (!kok)
      for (int k = 0; k < 8; k++)
        if (io.ko[k] != r->kw[k])
          printf("     k%d got %016llx want %016llx\n", k, (unsigned long long)io.ko[k], (unsigned long long)r->kw[k]);
    if (!zok)
      for (int g = 0; g < 6; g++)
        for (int q = 0; q < 8; q++)
          if (io.o[g][q] != r->z[8 * g + q])
            printf("     zmm%d qword %d got %016llx want %016llx\n", REG[g], q, (unsigned long long)io.o[g][q],
                   (unsigned long long)r->z[8 * g + q]);
    if (!flg) printf("     flags got %03x want %03x\n", (unsigned)(io.fo & ARITH), (unsigned)(r->f & ARITH));
  }
  printf("rows %zu disagreements %zu\n", n, bad);
  return bad ? 1 : 0;
}
