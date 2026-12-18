/* hwprobe/ksel_probe.c — D574 set BY (Z2-5a step 1b): a BLEND SELECTED BY A MASK (VPBLENDM{B,W,D,Q}, VBLENDMP{S,D}) and
   a MASK INTO A VECTOR (VPMOVM2{B,W,D,Q}, VPBROADCASTM{W2D,B2Q}) on silicon. x86isa refuses every EVEX encoding (D481 §1),
   so a processor is the only referee. It is set BW's probe (evexk_probe.c) with its rows from ksel_rows.h: set BY's rows,
   like set BW's, write one vector register and no k register, so the frame (mk_evexk_rows.frame()), the structs and the
   comparison are set BW's. Per row it seeds ZMM1-3 and ZMM17-19 (512 bits each), k0-k7 (64 bits each) and the six
   arithmetic flags, sets RBX to the middle of a 4096-byte buffer whose byte k is ((k * 0x9E3779B97F4A7C15) mod 2^64) >> 56,
   runs one function of `ksel_ops.S`, and compares with the expectation hwprobe/mk_ksel_rows.py derived: all six ZMM
   registers whole (DEST's every element and its bits 511:len, and every untouched register), all eight k registers (no
   row writes one), the six flags unchanged, and the whole buffer (a memory row reads it, no row writes it).
   It refuses (exit 2) unless each function's bytes at its `_at` label are the declared instruction, and (exit 3) unless
   CPUID 07H.0:EBX[16] (AVX512F), [17] (AVX512DQ: VPMOVM2D, VPMOVM2Q), [28] (AVX512CD: VPBROADCASTM*), [30] (AVX512BW:
   the byte and word forms, and KMOVQ) and [31] (AVX512VL: EVEX.128 and .256) are set and XCR0 enables the SSE, AVX,
   opmask, ZMM_Hi256 and Hi16_ZMM state (bits 1, 2, 5, 6, 7). `--cpuid` prints the processor line and the feature cells,
   then exits 0 or 3.
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. 3: refused by CPUID or XCR0.
   NOT READ: a fault (no row takes one: the model's two #UD cases, `{z}` with no write mask and a write mask on an F7 form,
   are forms clang will not assemble); a broadcast. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include <stddef.h>

#include "ksel_rows.h"

/* ksel_ops.S addresses the frame by these offsets (mk_evexk_rows.py: set AT's 0-776, then K_IN 784 and K_OUT 848). */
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
  int avx512f = 0, dq = 0, cd = 0, bw = 0, vl = 0, avx2 = 0;
  if (__get_cpuid_max(0, 0) >= 7) {
    __cpuid_count(7, 0, a, b, c, d);
    b7 = b;
    avx512f = (b >> 16) & 1;
    dq = (b >> 17) & 1;
    cd = (b >> 28) & 1;
    bw = (b >> 30) & 1;
    vl = (b >> 31) & 1;
    avx2 = (b >> 5) & 1;
  }
  int state = (xlo & 0xe6u) == 0xe6u;
  printf("cpuid.07.ebx %08x xcr0 %08x  AVX512F=%d DQ=%d CD=%d BW=%d VL=%d XCR0.SSE+AVX+K+ZMM=%d AVX2(control)=%d\n", b7,
         xlo, avx512f, dq, cd, bw, vl, state, avx2);
  if (!(osxsave && avx512f && dq && cd && bw && vl && state)) {
    printf("REFUSED: this processor or OS lacks AVX512F, DQ, CD, BW or VL, or the AVX-512 register state\n");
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
  size_t n = sizeof KZROWS / sizeof KZROWS[0], bad = 0;
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops()) return 2;
  for (size_t k = 0; k < sizeof buf; k++) ref[k] = (unsigned char)(((uint64_t)k * 0x9E3779B97F4A7C15ULL) >> 56);
  for (size_t i = 0; i < n; i++) {
    const struct kzrow *r = &KZROWS[i];
    static struct kzio io;
    memset(&io, 0, sizeof io);
    memcpy(buf, ref, sizeof buf);
    memcpy(io.z, r->z, sizeof io.z);
    memcpy(io.k, r->k, sizeof io.k);
    io.f = r->f;
    r->fn(&io, buf + 2048);
    int zok = memcmp(io.o, r->w, sizeof io.o) == 0;
    int kok = memcmp(io.ko, r->k, sizeof io.ko) == 0;
    int flg = (unsigned)(io.fo & ARITH) == (r->f & ARITH);
    int memok = memcmp(buf, ref, sizeof buf) == 0;
    int ok = zok && kok && flg && memok;
    if (!ok) bad++;
    printf("%s %-34s zmm18 %016llx%s%s%s%s\n", ok ? "ok  " : "DIFF", r->name, (unsigned long long)io.o[4][0],
           zok ? "" : "  ZMM REGISTERS DIFFER", kok ? "" : "  K REGISTERS DIFFER", flg ? "" : "  FLAGS DIFFER",
           memok ? "" : "  MEMORY DIFFERS");
    if (!zok)
      for (int g = 0; g < 6; g++)
        for (int q = 0; q < 8; q++)
          if (io.o[g][q] != r->w[8 * g + q])
            printf("     zmm%d qword %d got %016llx want %016llx\n", REG[g], q, (unsigned long long)io.o[g][q],
                   (unsigned long long)r->w[8 * g + q]);
    if (!kok)
      for (int k = 0; k < 8; k++)
        if (io.ko[k] != r->k[k])
          printf("     k%d got %016llx want %016llx\n", k, (unsigned long long)io.ko[k], (unsigned long long)r->k[k]);
    if (!flg) printf("     flags got %03x want %03x\n", (unsigned)(io.fo & ARITH), (unsigned)(r->f & ARITH));
  }
  printf("rows %zu disagreements %zu\n", n, bad);
  return bad ? 1 : 0;
}
