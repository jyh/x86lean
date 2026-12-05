/* hwprobe/fma_probe.c — D435 set AG (FMA3: VFMADD / VFMSUB / VFNMADD / VFNMSUB / VFMADDSUB / VFMSUBADD {132, 213, 231}
   {PS, PD} at VEX.128 and VEX.256 and VFMADD / VFMSUB / VFNMADD / VFNMSUB {132, 213, 231} {SS, SD}, register and memory
   sources). D434's probe (`vexfp_probe.c`) with TWO changes, both in `features`: it REFUSES (exit 3) without
   CPUID.01H:ECX.FMA[12], and it PRINTS CPUID.80000001H:ECX.FMA4[16] (D435 §5 prediction 7: FMA4 is predicted absent on
   every processor the hosted runners draw). FMA writes no arithmetic flag, so every row's `wf` is its `f`. It loads
   YMM1/YMM2/YMM3, MXCSR, RAX, the six arithmetic flags and the 64-byte buffer from each row, runs one function of
   `fma_ops.S` with RBX = &mem[off], and compares with the expectation hwprobe/mk_fma_rows.py derived (every lane twice,
   by SDM Vol. 1 Table 14-17 rounded by ref_mul and by an exact-rational textbook): all 256 bits of YMM3, RAX, all 32 bits
   of MXCSR (mx OR the sticky flags), the six flags, YMM1 and YMM2 unchanged, and the buffer unchanged. It refuses (exit 2)
   unless each function's bytes at its `_at` label are the declared instruction. */
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct xio {
  uint64_t y1[4], y2[4], y3[4], o1[4], o2[4], o3[4], f, fo, mx, mxo, rax, raxo, off, pad;
  unsigned char mem[64];
} __attribute__((aligned(32)));
typedef void (*xfn)(struct xio *);

struct xrow {
  const char *name;
  xfn fn;
  uint64_t y1[4], y2[4], y3[4];
  unsigned f;
  unsigned mx;             /* MXCSR in: 0x1F80 (all masked) with RC in bits 14:13 */
  uint64_t rax;
  uint64_t mem[8];         /* the 64-byte buffer, little-endian words */
  unsigned off;            /* RBX = &mem[off] */
  uint64_t w[4];           /* YMM3's expected 256 bits */
  uint64_t wrax;           /* RAX's expected 64 bits */
  unsigned wmx;            /* MXCSR's expected 32 bits: mx OR the sticky flags */
  unsigned wf;             /* the six arithmetic flags' expected value (D434: COMIS writes them; every other form: f) */
};

struct xop {
  const char *name;
  const unsigned char *at;
  unsigned len;
  unsigned char bytes[8];
};

#include "fma_rows.h"

#define ARITH 0x8d5u

static int features(void) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  if (!__get_cpuid(1, &a, &b, &c, &d)) {
    printf("REFUSED: CPUID leaf 1 is not available\n");
    return 2;
  }
  int avx = (c >> 28) & 1, osxsave = (c >> 27) & 1;
  unsigned c1 = c;
  unsigned xlo = 0, xhi = 0;
  if (osxsave) __asm__ volatile("xgetbv" : "=a"(xlo), "=d"(xhi) : "c"(0));
  int ymm_os = (xlo & 6u) == 6u;
  unsigned b7 = 0, c7 = 0;
  int avx2 = 0;
  if (__get_cpuid_max(0, 0) >= 7) {
    __cpuid_count(7, 0, a, b, c, d);
    b7 = b;
    c7 = c;
    avx2 = (b >> 5) & 1;
  }
  int fma = (c1 >> 12) & 1;
  unsigned e1c = 0, e1d = 0;
  if (__get_cpuid_max(0x80000000u, 0) >= 0x80000001u) {
    __cpuid(0x80000001u, a, b, c, d);
    e1c = c;
    e1d = d;
  }
  printf("cpuid.01.ecx %08x cpuid.07.ebx %08x xcr0 %08x  AVX=%d OSXSAVE=%d XCR0.SSE+AVX=%d AVX2=%d FMA=%d\n", c1, b7, xlo,
         avx, osxsave, ymm_os, avx2, fma);
  printf("cpuid.80000001.ecx %08x  FMA4=%d\n", e1c, (e1c >> 16) & 1);
  /* D443 (STATUS-paris row 140): D440 §1's two NOT-READ cells. Each is printed beside a CONTROL bit of the SAME call that
     every x86-64 processor sets, so a wrong leaf, a wrong register or a dropped call reads as a control failure, not as
     an absence: 80000001h.EDX bit 29 (LM, long mode) for 3DNow! (bit 31); 07h.0 EBX bit 5 (AVX2, required above) for
     VPCLMULQDQ (07h.0 ECX bit 10). */
  printf("cpuid.80000001.edx %08x  3DNOW=%d  CONTROL LM=%d\n", e1d, (e1d >> 31) & 1, (e1d >> 29) & 1);
  printf("cpuid.07.0.ecx %08x  VPCLMULQDQ=%d VAES=%d  CONTROL AVX2(ebx)=%d\n", c7, (c7 >> 10) & 1, (c7 >> 9) & 1, avx2);
  if (!(avx && osxsave && ymm_os && avx2 && fma)) {
    printf("REFUSED: this processor or OS lacks AVX, AVX2, FMA or the AVX register state\n");
    return 3;
  }
  return 0;
}

static int check_ops(void) {
  int bad = 0;
  for (size_t i = 0; i < sizeof XOPS / sizeof XOPS[0]; i++) {
    if (memcmp(XOPS[i].at, XOPS[i].bytes, XOPS[i].len) != 0) {
      printf("REFUSED %s: the bytes at its _at label are not the declared instruction\n", XOPS[i].name);
      bad = 1;
    }
  }
  return bad;
}

static int eq4(const uint64_t *x, const uint64_t *y) { return memcmp(x, y, 32) == 0; }

int main(int argc, char **argv) {
  size_t n = sizeof XROWS / sizeof XROWS[0], bad = 0;
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops()) return 2;
  for (size_t i = 0; i < n; i++) {
    const struct xrow *r = &XROWS[i];
    static struct xio io;
    memset(&io, 0, sizeof io);
    memcpy(io.y1, r->y1, 32); memcpy(io.y2, r->y2, 32); memcpy(io.y3, r->y3, 32);
    io.f = r->f;
    io.mx = r->mx;
    io.rax = r->rax;
    io.off = r->off;
    memcpy(io.mem, r->mem, 64);
    r->fn(&io);
    unsigned got_f = (unsigned)(io.fo & ARITH);
    unsigned got_mx = (unsigned)(io.mxo & 0xffffffffu);
    int dst = eq4(io.o3, r->w);
    int rax = io.raxo == r->wrax;
    int mx = got_mx == r->wmx;
    int srcs = eq4(io.o1, r->y1) && eq4(io.o2, r->y2);
    int flg = got_f == (r->wf & ARITH);
    int memok = memcmp(io.mem, r->mem, 64) == 0;
    int ok = dst && rax && mx && srcs && flg && memok;
    if (!ok) bad++;
    printf("%s %-26s ymm3 %016llx%016llx%016llx%016llx want %016llx%016llx%016llx%016llx  rax %016llx want %016llx  "
           "mxcsr %04x want %04x%s%s\n",
           ok ? "ok  " : "DIFF", r->name, (unsigned long long)io.o3[3], (unsigned long long)io.o3[2],
           (unsigned long long)io.o3[1], (unsigned long long)io.o3[0], (unsigned long long)r->w[3],
           (unsigned long long)r->w[2], (unsigned long long)r->w[1], (unsigned long long)r->w[0],
           (unsigned long long)io.raxo, (unsigned long long)r->wrax, got_mx, r->wmx, srcs ? "" : "  SOURCE WRITTEN",
           flg ? "" : "  FLAGS DIFFER");
    if (!flg) printf("     flags %03x want %03x %s\n", got_f, r->wf & ARITH, r->name);
    if (!memok) printf("     MEMORY WRITTEN %s\n", r->name);
  }
  printf("rows %zu disagreements %zu\n", n, bad);
  return bad ? 1 : 0;
}
