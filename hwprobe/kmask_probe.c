/* hwprobe/kmask_probe.c — D567 set BU: the opmask moves (KMOVB, KMOVW, KMOVD, KMOVQ; VEX 0F 90-93) between k registers,
   GPRs and memory. x86isa implements none of its K entries (D566 §2), so a processor is their only referee. A NEW probe,
   because no earlier frame holds k0-k7.
   Per row it seeds k0-k7 (64 bits each), RAX, RCX, RDX and the six arithmetic flags, sets RBX to an address in a
   4096-byte buffer whose byte k is ((k * 0x9E3779B97F4A7C15) mod 2^64) >> 56, runs one function of `kmask_ops.S`, and
   compares with the expectation hwprobe/mk_kmask_rows.py derived twice: all eight k registers (so a zero-extension above
   the width, and every untouched k register, are read), the three GPRs (so a 32-bit write's clearing of bits 63:32 is
   read), the six flags unchanged, and the whole buffer (a store's sz/8 bytes, and nothing else).
   It refuses (exit 2) unless each function's bytes at its `_at` label are the declared instruction, and (exit 3) unless
   CPUID 07H.0:EBX[16] (AVX512F), [17] (AVX512DQ: KMOVB) and [30] (AVX512BW: KMOVD, KMOVQ) are set and XCR0 enables the
   SSE, AVX, opmask, ZMM_Hi256 and Hi16_ZMM state (bits 1, 2, 5, 6, 7). `--cpuid` prints the processor line and the
   feature cells, then exits 0 or 3.
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. 3: refused by CPUID or XCR0.
   SET BV (D569, Z2-2) runs in this same frame: the opmask logic and flags (KAND/KANDN/KOR/KXOR/KXNOR/KADD, KNOT,
   KSHIFTL/KSHIFTR, KUNPCK, KORTEST, KTEST; hwprobe/mk_klogic_rows.py), built from this file with its own rows header.
   That header defines KROW_WF(r), the flags a row expects OUT (KORTEST and KTEST write ZF and CF and clear OF, SF, AF and
   PF); set BU's header does not, so its rows expect the flags unchanged, as before.
   NOT READ: a masked vector form (Z2-3); an address but the three offsets. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "kmask_rows.h"

#ifndef KROW_WF
#define KROW_WF(r) ((r)->f) /* set BU: the six arithmetic flags come out as they went in */
#endif
#define ARITH 0x8d5u

static unsigned char buf[4096] __attribute__((aligned(64)));
static unsigned char ref[4096], want[4096];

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
  int avx512f = 0, dq = 0, bw = 0, avx2 = 0;
  if (__get_cpuid_max(0, 0) >= 7) {
    __cpuid_count(7, 0, a, b, c, d);
    b7 = b;
    avx512f = (b >> 16) & 1;
    dq = (b >> 17) & 1;
    bw = (b >> 30) & 1;
    avx2 = (b >> 5) & 1;
  }
  int state = (xlo & 0xe6u) == 0xe6u;
  printf("cpuid.07.ebx %08x xcr0 %08x  AVX512F=%d DQ=%d BW=%d XCR0.SSE+AVX+K+ZMM=%d AVX2(control)=%d\n", b7, xlo, avx512f,
         dq, bw, state, avx2);
  if (!(osxsave && avx512f && dq && bw && state)) {
    printf("REFUSED: this processor or OS lacks AVX512F, DQ or BW, or the AVX-512 register state\n");
    return 3;
  }
  return 0;
}

static int check_ops(void) {
  int bad = 0;
  for (size_t i = 0; i < sizeof KDECLS / sizeof KDECLS[0]; i++) {
    if (memcmp(KDECLS[i].at, KDECLS[i].bytes, KDECLS[i].len) != 0) {
      printf("REFUSED %s: the bytes at its _at label are not the declared instruction\n", KDECLS[i].name);
      bad = 1;
    }
  }
  return bad;
}

int main(int argc, char **argv) {
  size_t n = sizeof KROWS / sizeof KROWS[0], bad = 0;
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops()) return 2;
  for (size_t k = 0; k < sizeof buf; k++) ref[k] = (unsigned char)(((uint64_t)k * 0x9E3779B97F4A7C15ULL) >> 56);
  for (size_t i = 0; i < n; i++) {
    const struct krow *r = &KROWS[i];
    static struct kio io;
    memset(&io, 0, sizeof io);
    memcpy(buf, ref, sizeof buf);
    memcpy(io.k, r->k, sizeof io.k);
    memcpy(io.g, r->g, sizeof io.g);
    io.f = r->f;
    r->fn(&io, buf + 2048 + r->off);
    memcpy(want, ref, sizeof want);
    if (r->wlen) memcpy(want + r->woff, r->wb, (size_t)r->wlen);
    int memok = memcmp(buf, want, sizeof buf) == 0;
    int kok = memcmp(io.ko, r->wk, sizeof io.ko) == 0;
    int gok = memcmp(io.go, r->wg, sizeof io.go) == 0;
    int flg = (unsigned)(io.fo & ARITH) == (KROW_WF(r) & ARITH);
    int ok = kok && gok && flg && memok;
    if (!ok) bad++;
    printf("%s %-22s k0 %016llx k7 %016llx rax %016llx%s%s%s%s\n", ok ? "ok  " : "DIFF", r->name,
           (unsigned long long)io.ko[0], (unsigned long long)io.ko[7], (unsigned long long)io.go[0],
           kok ? "" : "  K REGISTERS DIFFER", gok ? "" : "  GPRS DIFFER", flg ? "" : "  FLAGS DIFFER",
           memok ? "" : "  MEMORY DIFFERS");
    if (!kok)
      for (int k = 0; k < 8; k++)
        if (io.ko[k] != r->wk[k])
          printf("     k%d got %016llx want %016llx\n", k, (unsigned long long)io.ko[k], (unsigned long long)r->wk[k]);
    if (!gok)
      for (int k = 0; k < 3; k++)
        if (io.go[k] != r->wg[k])
          printf("     gpr %d got %016llx want %016llx\n", k, (unsigned long long)io.go[k], (unsigned long long)r->wg[k]);
    if (!flg)
      printf("     flags got %03x want %03x\n", (unsigned)(io.fo & ARITH), (unsigned)(KROW_WF(r) & ARITH));
  }
  printf("rows %zu disagreements %zu\n", n, bad);
  return bad ? 1 : 0;
}
