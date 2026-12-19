/* hwprobe/evexlo_probe.c — D580 set CB: the EVEX forms at registers 0-15, refereed as RENAMINGS of forms refereed at 16-31.
   Per row (hwprobe/mk_evexlo_rows.py) it runs the SOURCE, a committed xmm or ymm function at registers 17-19, and then its
   TWIN at 1-3 (the same text renamed, encoded in EVEX) on the same seeds with the two halves swapped, in set BW's frame.
   The twin's six ZMM registers must equal the source's with the halves swapped back, whole, so its destination, its bits
   511:len and every untouched register are read; its six flags and the whole buffer must equal the source's; and k0-k7
   must be unchanged in both. The expectation is the processor's own run of a form its source set already referees, so no
   textbook is involved: the claim refereed is that a form does not depend on which half its registers are in.
   It refuses (exit 2) unless each function's bytes at its `_at` label are the declared instruction, and (exit 3) as
   evexk_probe.c does (AVX512F, BW, VL, XCR0). A row whose source set needs an extension this processor lacks is SKIPPED,
   printed and counted.
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. 3: refused by CPUID or XCR0. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include <stddef.h>

#include "evexlo_rows.h"

/* evexk_ops.S addresses the frame by these offsets (mk_evexk_rows.py: set AT's 0-776, then K_IN 784 and K_OUT 848). */
_Static_assert(offsetof(struct kzio, o) == 384 && offsetof(struct kzio, f) == 768 && offsetof(struct kzio, fo) == 776,
               "set AT's offsets");
_Static_assert(offsetof(struct kzio, k) == 784 && offsetof(struct kzio, ko) == 848, "the k offsets");

#define ARITH 0x8d5u
static const int REG[6] = {1, 2, 3, 17, 18, 19};

static unsigned char buf[4096] __attribute__((aligned(64)));
static unsigned char ref[4096];

static unsigned g_ebx7, g_ecx7; /* CPUID 07H.0:EBX and ECX, read once: a row whose source set needs more is SKIPPED */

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
  int avx512f = 0, bw = 0, vl = 0, avx2 = 0;
  if (__get_cpuid_max(0, 0) >= 7) {
    __cpuid_count(7, 0, a, b, c, d);
    b7 = b;
    c7 = c;
    avx512f = (b >> 16) & 1;
    bw = (b >> 30) & 1;
    vl = (b >> 31) & 1;
    avx2 = (b >> 5) & 1;
  }
  g_ebx7 = b7;
  g_ecx7 = c7;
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

static unsigned char bu[4096] __attribute__((aligned(64)));

int main(int argc, char **argv) {
  size_t n = sizeof LOROWS / sizeof LOROWS[0], bad = 0, skipped = 0;
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops()) return 2;
  for (size_t k = 0; k < sizeof buf; k++) ref[k] = (unsigned char)(((uint64_t)k * 0x9E3779B97F4A7C15ULL) >> 56);
  for (size_t i = 0; i < n; i++) {
    const struct lorow *r = &LOROWS[i];
    if ((g_ebx7 & r->rebx7) != r->rebx7 || (g_ecx7 & r->recx7) != r->recx7) {
      printf("SKIP %-34s needs 07H.0:EBX %08x ECX %08x (missing %08x %08x)\n", r->name, r->rebx7, r->recx7,
             r->rebx7 & ~g_ebx7, r->recx7 & ~g_ecx7);
      skipped++;
      continue;
    }
    static struct kzio h, l;
    memset(&h, 0, sizeof h);
    memcpy(buf, ref, sizeof buf);
    memcpy(h.z, r->zh, sizeof h.z);
    memcpy(h.k, r->k, sizeof h.k);
    h.f = r->f;
    r->fh(&h, buf + 2048);
    memcpy(bu, buf, sizeof bu);
    memset(&l, 0, sizeof l);
    memcpy(buf, ref, sizeof buf);
    memcpy(l.z, r->zl, sizeof l.z);
    memcpy(l.k, r->k, sizeof l.k);
    l.f = r->f;
    r->fl(&l, buf + 2048);
    /* frame slots 0-2 are ZMM1-3 and 3-5 are ZMM17-19: the twin's slot g is the source's slot (g + 3) % 6 */
    int zok = 1, moved = 0;
    for (int g = 0; g < 6; g++) {
      if (memcmp(l.o[g], h.o[(g + 3) % 6], 64) != 0) zok = 0;
      if (memcmp(h.o[g], r->zh + 8 * g, 64) != 0) moved = 1;
    }
    int kok = memcmp(l.ko, r->k, sizeof l.ko) == 0 && memcmp(h.ko, r->k, sizeof h.ko) == 0;
    int flg = (unsigned)(l.fo & ARITH) == (unsigned)(h.fo & ARITH);
    int memok = memcmp(buf, bu, sizeof buf) == 0;
    int ok = zok && moved && kok && flg && memok;
    if (!ok) bad++;
    printf("%s %-28s zmm2 %016llx%s%s%s%s%s\n", ok ? "ok  " : "DIFF", r->name, (unsigned long long)l.o[1][0],
           zok ? "" : "  ZMM REGISTERS DIFFER", moved ? "" : "  THE SOURCE WROTE NOTHING", kok ? "" : "  K REGISTERS DIFFER",
           flg ? "" : "  FLAGS DIFFER", memok ? "" : "  MEMORY DIFFERS");
    if (!zok)
      for (int g = 0; g < 6; g++)
        for (int q = 0; q < 8; q++)
          if (l.o[g][q] != h.o[(g + 3) % 6][q])
            printf("     zmm%d qword %d got %016llx want %016llx (zmm%d of the source)\n", REG[g], q, (unsigned long long)l.o[g][q],
                   (unsigned long long)h.o[(g + 3) % 6][q], REG[(g + 3) % 6]);
  }
  printf("rows %zu disagreements %zu skipped %zu\n", n, bad, skipped);
  return bad ? 1 : 0;
}
