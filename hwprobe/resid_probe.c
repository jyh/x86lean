/* hwprobe/resid_probe.c — D437 set AK1 (the integer half of the cheap residue's part B: VZEROALL, MFENCE, VMOVHLPS/VMOVLHPS,
   EXTRACTPS/VEXTRACTPS, PTEST/VPTEST, VPERMPD, VPSRAVD/VPSRLVD/VPSLLVD). D361's probe (`vexsile_probe.c`), with EVERY
   output an expectation rather than "unchanged": VZEROALL writes YMM1 and YMM2, PTEST the six flags, EXTRACTPS the buffer
   or RAX. It loads YMM1/YMM2/YMM3, MXCSR, RAX, the six arithmetic flags and the 64-byte buffer from each row, runs one
   function of `resid_ops.S` with RBX = &mem[off], and compares all of them with the expectation hwprobe/mk_resid_rows.py
   derived from the SDM. It refuses (exit 2) unless each function's bytes at its `_at` label are the declared instruction,
   and (exit 3) without AVX, AVX2 and the AVX register state. */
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
  unsigned mx;             /* MXCSR in: 0x1F80 (all masked) */
  uint64_t rax;
  uint64_t mem[8];         /* the 64-byte buffer, little-endian words */
  unsigned off;            /* RBX = &mem[off] */
  uint64_t w1[4], w2[4], w3[4];   /* YMM1, YMM2, YMM3 expected */
  unsigned wf;             /* the six arithmetic flags expected */
  uint64_t wmem[8];        /* the buffer expected */
  uint64_t wrax;           /* RAX expected */
  unsigned wmx;            /* MXCSR expected */
};

struct xop {
  const char *name;
  const unsigned char *at;
  unsigned len;
  unsigned char bytes[8];
};

#include "resid_rows.h"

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
  unsigned b7 = 0;
  int avx2 = 0;
  if (__get_cpuid_max(0, 0) >= 7) {
    __cpuid_count(7, 0, a, b, c, d);
    b7 = b;
    avx2 = (b >> 5) & 1;
  }
  printf("cpuid.01.ecx %08x cpuid.07.ebx %08x xcr0 %08x  AVX=%d OSXSAVE=%d XCR0.SSE+AVX=%d AVX2=%d\n", c1, b7, xlo, avx,
         osxsave, ymm_os, avx2);
  if (!(avx && osxsave && ymm_os && avx2)) {
    printf("REFUSED: this processor or OS lacks AVX, AVX2 or the AVX register state\n");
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
    int dst = eq4(io.o3, r->w3);
    int rax = io.raxo == r->wrax;
    int mx = got_mx == r->wmx;
    int srcs = eq4(io.o1, r->w1) && eq4(io.o2, r->w2);
    int flg = got_f == (r->wf & ARITH);
    int memok = memcmp(io.mem, r->wmem, 64) == 0;
    int ok = dst && rax && mx && srcs && flg && memok;
    if (!ok) bad++;
    printf("%s %-26s ymm3 %016llx%016llx%016llx%016llx want %016llx%016llx%016llx%016llx  rax %016llx want %016llx  "
           "mxcsr %04x want %04x  flags %03x want %03x%s\n",
           ok ? "ok  " : "DIFF", r->name, (unsigned long long)io.o3[3], (unsigned long long)io.o3[2],
           (unsigned long long)io.o3[1], (unsigned long long)io.o3[0], (unsigned long long)r->w3[3],
           (unsigned long long)r->w3[2], (unsigned long long)r->w3[1], (unsigned long long)r->w3[0],
           (unsigned long long)io.raxo, (unsigned long long)r->wrax, got_mx, r->wmx, got_f, r->wf & ARITH,
           srcs ? "" : "  YMM1/YMM2 NOT AS EXPECTED");
    if (!memok) printf("     BUFFER NOT AS EXPECTED %s\n", r->name);
  }
  printf("rows %zu disagreements %zu\n", n, bad);
  return bad ? 1 : 0;
}
