/* hwprobe/bound_probe.c — D449 step (c), set AP: RCPPS, RCPSS, RSQRTPS, VRCPPS and VRSQRTPS (VEX.128 and VEX.256),
   register forms, MEASURED on this processor. Every row (eight source lanes, the destination's pre-state, an MXCSR) runs
   through every form, and the probe prints the destination's whole 256 bits and MXCSR after, one line per (form, row):
       R <form> <row> <lane0> ... <lane7> <mxcsr>
   It judges NOTHING: these results are BOUNDED by the SDM, not defined, so the referee is hwprobe/mk_bound_rows.py
   --check, which applies D449 §2's predicates to each lane and checks the frame and MXCSR exactly.
   Exit 0: every row ran. Exit 2: the harness is unusable (no rows, a declared instruction byte not the one assembled).
   Exit 3: this processor or OS lacks AVX (CPUID.01H:ECX bit 28, OSXSAVE, XCR0 bits 1-2): the VEX forms cannot run.
   It prints the processor's brand string first. */
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct bio { uint32_t src[8], dst[8], out[8]; uint32_t mx_in, mx_out; } __attribute__((aligned(32)));
struct brow { const char *name; uint32_t src[8], dst[8]; unsigned mx; };
struct bop { const char *name; const unsigned char *at; unsigned len; unsigned char bytes[8]; };

#include "bound_rows.h"

static int features(void) {
  unsigned a = 0, b = 0, c = 0, d = 0, br[13] = {0};
  if (__get_cpuid_max(0x80000000u, 0) >= 0x80000004u)
    for (unsigned k = 0; k < 3; k++) __get_cpuid(0x80000002u + k, &br[4 * k], &br[4 * k + 1], &br[4 * k + 2], &br[4 * k + 3]);
  const char *brand = (const char *)br;
  while (*brand == ' ') brand++;
  printf("brand %s\n", brand);
  if (!__get_cpuid(1, &a, &b, &c, &d)) { printf("REFUSED: CPUID leaf 1 is not available\n"); return 2; }
  int avx = (c >> 28) & 1, osx = (c >> 27) & 1;
  unsigned xlo = 0, xhi = 0;
  if (osx) __asm__ volatile("xgetbv" : "=a"(xlo), "=d"(xhi) : "c"(0));
  printf("cpuid.01.ecx %08x xcr0 %08x  AVX=%d OSXSAVE=%d\n", c, xlo, avx, osx);
  if (!(avx && osx && (xlo & 6u) == 6u)) { printf("REFUSED: this processor or OS lacks AVX state\n"); return 3; }
  return 0;
}

int main(void) {
  int fe = features();
  if (fe) return fe;
  size_t nr = sizeof BROWS / sizeof BROWS[0], no = sizeof BOPS / sizeof BOPS[0], bad = 0;
  for (size_t i = 0; i < no; i++)
    if (memcmp(BOPS[i].at, BOPS[i].bytes, BOPS[i].len) != 0) {
      printf("REFUSED %s: the bytes at its _at label are not the declared instruction\n", BOPS[i].name);
      bad = 1;
    }
  if (nr == 0 || bad) return 2;
  for (size_t i = 0; i < no; i++)
    for (size_t j = 0; j < nr; j++) {
      static struct bio io;
      memset(&io, 0, sizeof io);
      memcpy(io.src, BROWS[j].src, 32);
      memcpy(io.dst, BROWS[j].dst, 32);
      io.mx_in = BROWS[j].mx;
      BFNS[i](&io);
      printf("R %s %s", BOPS[i].name, BROWS[j].name);
      for (int k = 0; k < 8; k++) printf(" %08x", io.out[k]);
      printf(" %04x\n", io.mx_out);
    }
  printf("rows %zu forms %zu\n", nr, no);
  return 0;
}
