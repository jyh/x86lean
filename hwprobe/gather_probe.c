/* hwprobe/gather_probe.c — D438 set AL: the AVX2 gathers the corpus reads (VPGATHERDD, VPGATHERDQ, VGATHERDPD, VGATHERQPD,
   VGATHERDPS at their demanded widths, scales and displacements). A NEW probe, because a gather's indices must reach a
   buffer: set AF's frame holds 64 bytes. It owns a 4096-byte buffer whose byte k is ((k * 0x9E3779B97F4A7C15) mod 2^64)
   >> 56 (the textbook's function of the OFFSET), sets RBX = &buf[2048], loads YMM0 (the destination), YMM1 (the index)
   and YMM2 (the mask) and the six arithmetic flags from each row, runs one function of `gather_ops.S`, and compares with
   the expectation hwprobe/mk_gather_rows.py derived: all 256 bits of YMM0, YMM1 unchanged, YMM2 ZERO (the mask is cleared
   at completion), the six flags unchanged, and the buffer unchanged. It refuses (exit 2) unless each function's bytes at
   its `_at` label are the declared instruction, and (exit 3) without AVX, AVX2 and the AVX register state.
   Two rows of set CY (mk_gatherhi_rows.py) are read by the same probe built with -DGA_BASE: a row then carries `base`, and RBX is
   &buf[2048] + base, mod 2^64. Without the switch this file compiles to the code set AL was read with. */
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct gio {
  uint64_t y0[4], y1[4], y2[4], o0[4], o1[4], o2[4], f, fo;
} __attribute__((aligned(32)));
typedef void (*gfn)(struct gio *, unsigned char *);

struct grow {
  const char *name;
  gfn fn;
  uint64_t y0[4], y1[4], y2[4];
  unsigned f;
  uint64_t w0[4];          /* YMM0's expected 256 bits */
#ifdef GA_BASE
  uint64_t base;           /* what is added to RBX = &buf[2048], mod 2^64 */
#endif
};

struct gop {
  const char *name;
  const unsigned char *at;
  unsigned len;
  unsigned char bytes[8];
};

#include "gather_rows.h"

#define ARITH 0x8d5u

static unsigned char buf[4096] __attribute__((aligned(64)));
static unsigned char ref[4096];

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
  for (size_t i = 0; i < sizeof GOPS / sizeof GOPS[0]; i++) {
    if (memcmp(GOPS[i].at, GOPS[i].bytes, GOPS[i].len) != 0) {
      printf("REFUSED %s: the bytes at its _at label are not the declared instruction\n", GOPS[i].name);
      bad = 1;
    }
  }
  return bad;
}

static int eq4(const uint64_t *x, const uint64_t *y) { return memcmp(x, y, 32) == 0; }

int main(int argc, char **argv) {
  size_t n = sizeof GROWS / sizeof GROWS[0], bad = 0;
  static const uint64_t zero[4] = {0, 0, 0, 0};
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops()) return 2;
  for (size_t k = 0; k < sizeof buf; k++) ref[k] = (unsigned char)(((uint64_t)k * 0x9E3779B97F4A7C15ULL) >> 56);
  for (size_t i = 0; i < n; i++) {
    const struct grow *r = &GROWS[i];
    static struct gio io;
    memset(&io, 0, sizeof io);
    memcpy(buf, ref, sizeof buf);
    memcpy(io.y0, r->y0, 32); memcpy(io.y1, r->y1, 32); memcpy(io.y2, r->y2, 32);
    io.f = r->f;
#ifdef GA_BASE
    r->fn(&io, (unsigned char *)((uint64_t)(uintptr_t)buf + 2048 + r->base));
#else
    r->fn(&io, buf + 2048);
#endif
    unsigned got_f = (unsigned)(io.fo & ARITH);
    int dst = eq4(io.o0, r->w0);
    int idx = eq4(io.o1, r->y1);
    int msk = eq4(io.o2, zero);
    int flg = got_f == (r->f & ARITH);
    int memok = memcmp(buf, ref, sizeof buf) == 0;
    int ok = dst && idx && msk && flg && memok;
    if (!ok) bad++;
    printf("%s %-28s ymm0 %016llx%016llx%016llx%016llx want %016llx%016llx%016llx%016llx%s%s%s%s\n",
           ok ? "ok  " : "DIFF", r->name, (unsigned long long)io.o0[3], (unsigned long long)io.o0[2],
           (unsigned long long)io.o0[1], (unsigned long long)io.o0[0], (unsigned long long)r->w0[3],
           (unsigned long long)r->w0[2], (unsigned long long)r->w0[1], (unsigned long long)r->w0[0],
           idx ? "" : "  INDEX WRITTEN", msk ? "" : "  MASK NOT CLEARED", flg ? "" : "  FLAGS DIFFER",
           memok ? "" : "  MEMORY WRITTEN");
  }
  printf("rows %zu disagreements %zu\n", n, bad);
  return bad ? 1 : 0;
}
