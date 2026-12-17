/* hwprobe/evexkw_probe.c — D571 set BW, part BW-W (Z2-3a step 1b): the opmask's mask WIDTH, per mnemonic, on silicon.
   Every census-credited 3a mnemonic (hwprobe/mk_evexkw_rows.py's POP, derived from the model's element-width table) runs
   as a PAIR in set BW's frame (set AT's with k0-k7 seeded and read back): its unmasked form, then its masked form from the
   same seeds. The masked destination must equal select(old, unmasked, k, len, w, z) at the model's width w (element i <
   len/w is the unmasked one where bit i of k is set, else the old one, or zero under {z}; bits 511:len zero; mask bits at
   and above len/w unread), and every other ZMM register, the six flags and the whole buffer must equal the unmasked run's,
   with k0-k7 unchanged. The expectation is the processor's own unmasked result, so no textbook of the 179 instructions is
   involved: the claim refereed is the width column's.
   It refuses (exit 2) unless each function's bytes at its `_at` label are the declared instruction, and (exit 3) as
   evexk_probe.c does (AVX512F, BW, VL, XCR0). Some forms need an extension beyond those (VBMI, VBMI2, VNNI,
   GFNI, CD, VPCLMULQDQ), so each row carries its source set's requirement, read from that set's generator, and a row
   this processor lacks is SKIPPED, printed and counted (the last line), never run into a #UD.
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. 3: refused by CPUID or XCR0. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include <stddef.h>

#include "evexkw_rows.h"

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
  size_t n = sizeof KWROWS / sizeof KWROWS[0], bad = 0, skipped = 0;
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops()) return 2;
  for (size_t k = 0; k < sizeof buf; k++) ref[k] = (unsigned char)(((uint64_t)k * 0x9E3779B97F4A7C15ULL) >> 56);
  for (size_t i = 0; i < n; i++) {
    const struct kwrow *r = &KWROWS[i];
    if ((g_ebx7 & r->rebx7) != r->rebx7 || (g_ecx7 & r->recx7) != r->recx7) {
      printf("SKIP %-34s needs 07H.0:EBX %08x ECX %08x (missing %08x %08x)\n", r->name, r->rebx7, r->recx7,
             r->rebx7 & ~g_ebx7, r->recx7 & ~g_ecx7);
      skipped++;
      continue;
    }
    static struct kzio u, m;
    memset(&u, 0, sizeof u);
    memcpy(buf, ref, sizeof buf);
    memcpy(u.z, r->z, sizeof u.z);
    memcpy(u.k, r->k, sizeof u.k);
    u.f = r->f;
    r->fu(&u, buf + 2048);
    memcpy(bu, buf, sizeof bu);
    memset(&m, 0, sizeof m);
    memcpy(buf, ref, sizeof buf);
    memcpy(m.z, r->z, sizeof m.z);
    memcpy(m.k, r->k, sizeof m.k);
    m.f = r->f;
    r->fm(&m, buf + 2048);
    /* the select, on the destination's 64 bytes, from the seed (old) and the unmasked run (new) */
    unsigned char want[64], oldb[64], newb[64], got[64];
    memcpy(oldb, r->z + 8 * r->dst, 64);
    memcpy(newb, u.o[r->dst], 64);
    memcpy(got, m.o[r->dst], 64);
    uint64_t km = r->k[r->kreg];
    int eb = r->w / 8, ne = r->lenb / eb;
    memset(want, 0, sizeof want);
    for (int e = 0; e < ne; e++) {
      const unsigned char *from = ((km >> e) & 1) ? newb : (r->zero ? NULL : oldb);
      if (from) memcpy(want + e * eb, from + e * eb, (size_t)eb);
    }
    int dok = memcmp(got, want, 64) == 0;
    int others = 1;
    for (int g = 0; g < 6; g++)
      if (g != r->dst && memcmp(m.o[g], u.o[g], 64) != 0) others = 0;
    int kok = memcmp(m.ko, r->k, sizeof m.ko) == 0;
    int flg = (unsigned)(m.fo & ARITH) == (unsigned)(u.fo & ARITH);
    int memok = memcmp(buf, bu, sizeof buf) == 0;
    int ok = dok && others && kok && flg && memok;
    if (!ok) bad++;
    printf("%s %-34s w %2d len %3d k %016llx%s%s%s%s%s\n", ok ? "ok  " : "DIFF", r->name, r->w, 8 * r->lenb,
           (unsigned long long)km, dok ? "" : "  DESTINATION DIFFERS", others ? "" : "  OTHER ZMM DIFFER",
           kok ? "" : "  K REGISTERS DIFFER", flg ? "" : "  FLAGS DIFFER", memok ? "" : "  MEMORY DIFFERS");
    if (!dok)
      for (int q = 0; q < 8; q++) {
        uint64_t a, b;
        memcpy(&a, got + 8 * q, 8);
        memcpy(&b, want + 8 * q, 8);
        if (a != b)
          printf("     zmm%d qword %d got %016llx want %016llx\n", REG[r->dst], q, (unsigned long long)a,
                 (unsigned long long)b);
      }
  }
  printf("rows %zu disagreements %zu skipped %zu\n", n, bad, skipped);
  return bad ? 1 : 0;
}
