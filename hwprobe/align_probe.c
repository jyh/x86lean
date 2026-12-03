/* hwprobe/align_probe.c — D457, set AS: the 16-byte #GP of legacy SSE memory forms, on silicon.
   The question. x86lean halts eleven legacy SSE memory forms at an address that is not 16-byte aligned, each STATED by a
   theorem (D455: vparithm, vsqrtpsm, vcvtpd2psm, vcmpm packed, vcvtpkm non-widening, vshufpm, vabsm, vloadnt
   _unaligned_faults), and no run tests any of them: for SHUFPS/SHUFPD, the non-widening conversions but CVTPD2PS,
   PABS and MOVNTDQA the reference model cannot (D456: it executes SHUFPS unaligned and refuses CVTDQ2PS everywhere).
   A processor can. Per FAULT row this probe reads: (a) the unaligned form (`x_<name>_u`, at 0x8 past a 16-byte-aligned
   RBX) raises a signal; (b) the faulting RIP in the context is that instruction's own address; (c) the fourteen general
   registers, the six arithmetic flags and XMM0 loaded before it are unchanged in the context (a fault retires nothing);
   (d) the ALIGNED twin (`x_<name>_a`, at 0x10) completes, so (a) is about the address and not the form. Per RUN row: the
   unaligned form completes. The RUN rows are the side conditions of D455's two conditional theorems (CVTPS2PD widens,
   CMPSS is scalar) and MOVDQU, the unaligned load. The signal NUMBER is the OS's mapping of #GP, printed, never compared.
   D458 adds MOVDQA's own class, whose theorems predate D455: the aligned loads (MOVDQA, MOVAPS, MOVAPD) and stores (MOVDQA,
   MOVAPS; a faulting store must leave memory unchanged, which every FAULT row now checks), PADDB, PSHUFD, PSHUFB, PALIGNR,
   PSLLW with an m128 count, and SHA256MSG1, read only where CPUID reports SHA-NI (else printed SKIP, never counted).
   ⚠️ D459: the SHA-256 rows are VENDOR-SPLIT. Intel's SDM puts SHA256MSG1/MSG2/RNDS2 in Exception Type 4 (#GP on a
   misaligned m128); AMD's APM (26568 rev 3.22) lists no misalignment #GP for them (ADDPS's table, the control, does), and
   three AMD parts execute them unaligned (EPYC 9V45, 7763, 9V74). So on GenuineIntel each is a FAULT row, on AuthenticAMD a
   RUN row, and on any other vendor a MEASURE row (printed, never compared). x86lean models Intel's rule (declared). SHA256MSG2 and SHA256RNDS2 are MEASURE rows
   too (their destination is XMM1, since RNDS2 reads XMM0 implicitly; the XMM0 check is the loaded value either way).
   D460 adds the VEX aligned moves (`vexload`/`vexstore`[256]`_unaligned_faults`, the 16-byte rule at VEX.128 and the
   32-byte rule at VEX.256): VMOVDQA xmm load and VMOVAPS xmm store at 0x8; VMOVDQA ymm load and VMOVAPS ymm store at 0x20,
   which is 16-aligned and NOT 32-aligned, the case only the 32-byte rule faults; VMOVAPD ymm at 0x8; and three RUN rows,
   VMOVDQU ymm, a VMOVUPS xmm store and VPADDB (the model's VEX binary memory form has no alignment rule). AVX-gated.
   --plant runs every FAULT row's aligned twin in place of its unaligned form: nothing faults, so every FAULT row must red
   and every RUN row must not (exit 1; the DIFF count equals the "fault N" the summary line prints).
   PLANT_OP (a compile-time define) declares a wrong byte for addps: the run must refuse (exit 2).
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. `--cpuid` prints the processor line.
   D461: WHICH EXCEPTION is read on Linux: a #GP arrives as SIGSEGV with si_code SI_KERNEL and si_addr 0 (a #PF would carry
   the faulting address, a #AC SIGBUS/BUS_ADRALN), and every FAULT row must show that signature; macOS prints it, uncompared.
   NOT READ: which exception on macOS (RFLAGS.AC is clear in every row, so #AC cannot arise there by setup); any address
   but 0x8 past a 16-byte boundary; the VEX forms (no alignment rule but VMOVNTDQA's and the aligned moves'). */
#define _GNU_SOURCE
#include <cpuid.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#ifdef __APPLE__
#include <sys/ucontext.h>
#else
#include <ucontext.h>
#endif

struct aio {
  uint64_t r[14];  /* RAX RBX RCX RDX RSI RDI R8 R9 R10 R11 R12 R13 R14 R15 */
  uint64_t fl;     /* RFLAGS */
  uint8_t x0[16];  /* XMM0 */
};
typedef void fn_t(struct aio *);
#define DECL(n) extern fn_t x_##n##_u, x_##n##_a; extern const unsigned char x_##n##_u_at[], x_##n##_a_at[];
#define DECLR(n) extern fn_t x_##n##_u; extern const unsigned char x_##n##_u_at[];
DECL(addps) DECL(addpd) DECL(sqrtps) DECL(cvtpd2ps) DECL(cmpps) DECL(cvtdq2ps) DECL(cvttpd2dq) DECL(shufps) DECL(shufpd)
DECL(pabsb) DECL(movntdqa) DECLR(movdqu) DECLR(cvtps2pd) DECLR(cmpss)
/* D458: MOVDQA's own class, whose theorems predate D455 (vload, vstore, vbinm, vshufm, vshufbm, valignrm, vshiftm,
   vsham _unaligned_faults) */
DECL(movdqa_ld) DECL(movaps_ld) DECL(movapd_ld) DECL(movdqa_st) DECL(movaps_st) DECL(paddb) DECL(pshufd) DECL(pshufb)
DECL(palignr) DECL(psllw) DECL(sha256msg1) DECL(sha256msg2) DECL(sha256rnds2)
/* D460: the VEX aligned moves (vexload/vexstore[256]_unaligned_faults), AVX-gated */
DECL(vmovdqa_xl) DECL(vmovaps_xs) DECL(vmovdqa_yl) DECL(vmovaps_ys) DECL(vmovapd_yl) DECLR(vmovdqu_yl) DECLR(vmovups_xs) DECLR(vpaddb_x)

#ifdef PLANT_OP
#define ADDPS_BYTES "0f 59 43 08" /* the wrong declaration (mulps): the run must refuse */
#else
#define ADDPS_BYTES "0f 58 43 08"
#endif

struct row {
  const char *name, *bytes; /* the unaligned form's declared encoding */
  fn_t *fu; const unsigned char *at_u;
  fn_t *fa; const unsigned char *at_a; /* NULL for a RUN row */
  int need_sha;                        /* run only where CPUID.07H:EBX.SHA[29] is set; otherwise SKIPPED, printed */
  int measure;                         /* D459: VENDOR-SPLIT. GenuineIntel: a FAULT row (SDM Type 4); AuthenticAMD: a RUN
                                          row (APM 26568: no misalignment #GP for SHA); any other vendor: MEASURE, printed */
  int need_avx;                        /* D460: run only where CPUID reports AVX and XCR0 enables XMM and YMM state */
};
#define F(n, b) {#n, b, x_##n##_u, x_##n##_u_at, x_##n##_a, x_##n##_a_at, 0, 0, 0}
#define MS(n, b) {#n, b, x_##n##_u, x_##n##_u_at, x_##n##_a, x_##n##_a_at, 1, 1, 0}
#define R(n, b) {#n, b, x_##n##_u, x_##n##_u_at, 0, 0, 0, 0, 0}
#define FV(n, b) {#n, b, x_##n##_u, x_##n##_u_at, x_##n##_a, x_##n##_a_at, 0, 0, 1}
#define RV(n, b) {#n, b, x_##n##_u, x_##n##_u_at, 0, 0, 0, 0, 1}
static const struct row ROWS[] = {
  F(addps, ADDPS_BYTES),          F(addpd, "66 0f 58 43 08"),       F(sqrtps, "0f 51 43 08"),
  F(cvtpd2ps, "66 0f 5a 43 08"),  F(cmpps, "0f c2 43 08 00"),       F(cvtdq2ps, "0f 5b 43 08"),
  F(cvttpd2dq, "66 0f e6 43 08"), F(shufps, "0f c6 43 08 00"),      F(shufpd, "66 0f c6 43 08 00"),
  F(pabsb, "66 0f 38 1c 43 08"),  F(movntdqa, "66 0f 38 2a 43 08"),
  R(movdqu, "f3 0f 6f 43 08"),    R(cvtps2pd, "0f 5a 43 08"),       R(cmpss, "f3 0f c2 43 08 00"),
  F(movdqa_ld, "66 0f 6f 43 08"), F(movaps_ld, "0f 28 43 08"),      F(movapd_ld, "66 0f 28 43 08"),
  F(movdqa_st, "66 0f 7f 43 08"), F(movaps_st, "0f 29 43 08"),      F(paddb, "66 0f fc 43 08"),
  F(pshufd, "66 0f 70 43 08 1b"), F(pshufb, "66 0f 38 00 43 08"),   F(palignr, "66 0f 3a 0f 43 08 04"),
  F(psllw, "66 0f f1 43 08"),     MS(sha256msg1, "0f 38 cc 43 08"),
  MS(sha256msg2, "0f 38 cd 4b 08"), MS(sha256rnds2, "0f 38 cb 4b 08"), /* D459: MSG2, RNDS2 (XMM0 implicit), dest XMM1 */
  /* D460: VEX.128 at 0x8 (16-rule); VEX.256 at 0x20, 16-aligned but NOT 32 (the 32-rule's own case); VMOVAPD ymm at 0x8 */
  FV(vmovdqa_xl, "c5 f9 6f 43 08"), FV(vmovaps_xs, "c5 f8 29 43 08"), FV(vmovdqa_yl, "c5 fd 6f 43 20"),
  FV(vmovaps_ys, "c5 fc 29 43 20"), FV(vmovapd_yl, "c5 fd 28 43 08"),
  RV(vmovdqu_yl, "c5 fe 6f 43 08"), RV(vmovups_xs, "c5 f8 11 43 08"), RV(vpaddb_x, "c5 f1 fc 43 08"),
};
#define NROWS ((int)(sizeof ROWS / sizeof ROWS[0]))

static const char *NAMES[14] = {"rax", "rbx", "rcx", "rdx", "rsi", "rdi", "r8", "r9",
                                "r10", "r11", "r12", "r13", "r14", "r15"};
#define ARITH 0x8D5u /* CF PF AF ZF SF OF */

static sigjmp_buf jb;
static volatile uint64_t got_rip, got_r[14], got_fl, got_addr;
static volatile int got_code;
static volatile uint8_t got_x0[16];
static _Alignas(64) uint8_t buf[128]; /* RBX = buf + 16: 16-aligned, not 32 */
static void fill(void) { for (int i = 0; i < 128; i++) buf[i] = (uint8_t)(0x41 + i); } /* no zero byte: every lane normal */

static void on_fault(int sig, siginfo_t *si, void *ctx) {
  got_code = si->si_code;                       /* D461: which exception, as far as the OS says */
  got_addr = (uint64_t)(uintptr_t)si->si_addr;
  ucontext_t *uc = (ucontext_t *)ctx;
  const uint8_t *x;
#ifdef __APPLE__
  got_rip = uc->uc_mcontext->__ss.__rip;
  got_fl = uc->uc_mcontext->__ss.__rflags;
  got_r[0] = uc->uc_mcontext->__ss.__rax;  got_r[1] = uc->uc_mcontext->__ss.__rbx;
  got_r[2] = uc->uc_mcontext->__ss.__rcx;  got_r[3] = uc->uc_mcontext->__ss.__rdx;
  got_r[4] = uc->uc_mcontext->__ss.__rsi;  got_r[5] = uc->uc_mcontext->__ss.__rdi;
  got_r[6] = uc->uc_mcontext->__ss.__r8;   got_r[7] = uc->uc_mcontext->__ss.__r9;
  got_r[8] = uc->uc_mcontext->__ss.__r10;  got_r[9] = uc->uc_mcontext->__ss.__r11;
  got_r[10] = uc->uc_mcontext->__ss.__r12; got_r[11] = uc->uc_mcontext->__ss.__r13;
  got_r[12] = uc->uc_mcontext->__ss.__r14; got_r[13] = uc->uc_mcontext->__ss.__r15;
  x = (const uint8_t *)&uc->uc_mcontext->__fs.__fpu_xmm0;
#else
  greg_t *g = uc->uc_mcontext.gregs;
  got_rip = (uint64_t)g[REG_RIP];
  got_fl = (uint64_t)g[REG_EFL];
  got_r[0] = g[REG_RAX];  got_r[1] = g[REG_RBX];  got_r[2] = g[REG_RCX];  got_r[3] = g[REG_RDX];
  got_r[4] = g[REG_RSI];  got_r[5] = g[REG_RDI];  got_r[6] = g[REG_R8];   got_r[7] = g[REG_R9];
  got_r[8] = g[REG_R10];  got_r[9] = g[REG_R11];  got_r[10] = g[REG_R12]; got_r[11] = g[REG_R13];
  got_r[12] = g[REG_R14]; got_r[13] = g[REG_R15];
  x = (const uint8_t *)&uc->uc_mcontext.fpregs->_xmm[0];
#endif
  for (int i = 0; i < 16; i++) got_x0[i] = x[i];
  siglongjmp(jb, sig);
}

static int install(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_fault;
  sa.sa_flags = SA_SIGINFO;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGSEGV, &sa, 0) != 0 || sigaction(SIGBUS, &sa, 0) != 0 || sigaction(SIGILL, &sa, 0) != 0) {
    printf("REFUSED: cannot install the SIGSEGV/SIGBUS/SIGILL handler\n");
    return 2;
  }
  return 0;
}

static char vendor[13];

static void cpu_line(void) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  char brand[49] = {0};
  if (__get_cpuid_max(0x80000000u, 0) >= 0x80000004u) {
    for (unsigned i = 0; i < 3; i++) {
      __cpuid(0x80000002u + i, a, b, c, d);
      memcpy(brand + 16 * i, &a, 4); memcpy(brand + 16 * i + 4, &b, 4);
      memcpy(brand + 16 * i + 8, &c, 4); memcpy(brand + 16 * i + 12, &d, 4);
    }
  }
  unsigned c1 = 0;
  if (__get_cpuid_max(0, 0) >= 1) { __cpuid(1, a, b, c, d); c1 = c; }
  __cpuid(0, a, b, c, d);
  memcpy(vendor, &b, 4); memcpy(vendor + 4, &d, 4); memcpy(vendor + 8, &c, 4);
  printf("cpu \"%s\" vendor %s  cpuid.01.ecx %08x SSSE3=%d SSE4.1=%d\n", brand, vendor, c1, (c1 >> 9) & 1, (c1 >> 19) & 1);
}

/* Compare the bytes at `at` with a declared hex string; return the declared length, or -1 on a mismatch (printed). */
static int check_bytes(const char *name, const unsigned char *at, const char *decl) {
  unsigned v; int n = 0, off = 0, k;
  while (sscanf(decl + off, "%2x%n", &v, &k) == 1) {
    if (at[n] != (unsigned char)v) {
      printf("REFUSED %s: byte %d at its _at label is %02x, not the declared %02x (%s)\n", name, n, at[n], v, decl);
      return -1;
    }
    n++; off += k;
    while (decl[off] == ' ') off++;
  }
  return n;
}

/* Run fn on a fresh pattern. Return the signal number, or 0 if the instruction completed. */
static int run(fn_t *fn, struct aio *p, int row) {
  for (int i = 0; i < 14; i++) p->r[i] = 0x0101010101010101ull * (uint64_t)(0x10 * (row % 7 + 1) + i + 1) ^ (uint64_t)i << 56;
  p->r[1] = (uint64_t)(uintptr_t)(buf + 16); /* RBX: 16-byte aligned; 0x8(%rbx) is not, 0x10(%rbx) is */
  p->fl = (row & 1) ? 0x2u : (0x2u | ARITH);  /* RFLAGS.AC (bit 18) clear in every row: no #AC */
  for (int i = 0; i < 16; i++) p->x0[i] = (uint8_t)(0xa0 + 3 * row + i);
  fill(); /* every run starts from the same buffer: an aligned STORE twin writes it */
  got_rip = 0;
  int sig = sigsetjmp(jb, 1);
  if (sig == 0) { fn(p); return 0; }
  return sig;
}

int main(int argc, char **argv) {
  int plant = argc > 1 && strcmp(argv[1], "--plant") == 0;
  cpu_line();
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  unsigned a7 = 0, b7 = 0, c7 = 0, d7 = 0;
  if (__get_cpuid_max(0, 0) >= 7) __cpuid_count(7, 0, a7, b7, c7, d7);
  int has_sha = (b7 >> 29) & 1;
  printf("cpuid.07.0.ebx %08x SHA=%d\n", b7, has_sha);
  unsigned a1 = 0, b1 = 0, c1x = 0, d1 = 0, xlo = 0, xhi = 0;
  __cpuid(1, a1, b1, c1x, d1);
  int has_avx = ((c1x >> 28) & 1) && ((c1x >> 27) & 1);
  if (has_avx) { __asm__ volatile("xgetbv" : "=a"(xlo), "=d"(xhi) : "c"(0)); has_avx = (xlo & 6u) == 6u; }
  printf("AVX=%d (cpuid.01.ecx.AVX, OSXSAVE, XCR0[2:1] %x)\n", has_avx, (xlo >> 1) & 3u);
  for (int r = 0; r < NROWS; r++) {
    int len = check_bytes(ROWS[r].name, ROWS[r].at_u, ROWS[r].bytes);
    if (len < 0) return 2;
    if (ROWS[r].fa) { /* the twin is the same encoding with ONE byte changed: the displacement 0x08 -> 0x10 */
      int nd = 0, good = 0;
      for (int i = 0; i < len; i++)
        if (ROWS[r].at_a[i] != ROWS[r].at_u[i]) {
          nd++;
          good = (ROWS[r].at_u[i] == 0x08 && ROWS[r].at_a[i] == 0x10) || (ROWS[r].at_u[i] == 0x20 && ROWS[r].at_a[i] == 0x30);
        }
      if (nd != 1 || !good) {
        printf("REFUSED %s: its aligned twin differs from the unaligned form in %d byte(s), not exactly the 0x08 -> 0x10 "
               "(or 0x20 -> 0x30) displacement\n", ROWS[r].name, nd);
        return 2;
      }
    }
  }
  if (install()) return 2;
  int ndiff = 0, nfault = 0, nskip = 0, nmeas = 0, nrun_v = 0;
  for (int r = 0; r < NROWS; r++) {
    const struct row *w = &ROWS[r];
    struct aio p;
    int ok = 1;
    if (w->need_sha && !has_sha) { printf("SKIP %-9s SHA-NI absent by CPUID: not read on this processor\n", w->name); nskip++; continue; }
    if (w->need_avx && !has_avx) { printf("SKIP %-9s AVX absent or disabled: not read on this processor\n", w->name); nskip++; continue; }
    int is_intel = strcmp(vendor, "GenuineIntel") == 0, is_amd = strcmp(vendor, "AuthenticAMD") == 0;
    if (w->measure && is_amd) { /* D459: AMD documents no misalignment #GP for SHA: a RUN row here */
      int sig = run(w->fu, &p, r);
      if (sig) { printf("DIFF %-9s RUN row (AMD): signal %d at %016llx — the unaligned form FAULTED\n", w->name, sig,
                        (unsigned long long)got_rip); ndiff++; }
      else printf("ok   %-9s RUN row (AMD): the unaligned form completed\n", w->name);
      nrun_v++;
      continue;
    }
    if (w->measure && !is_intel) { /* D459: a vendor with no documented rule here: printed, never compared */
      nmeas++;
      int su = run(w->fu, &p, r);
      uint64_t rip = got_rip;
      int sa = run(w->fa, &p, r);
      printf("MEASURE %-9s unaligned: %s", w->name, su ? "FAULT" : "NO FAULT (completed)");
      if (su) printf(" signal %d %s", su, rip == (uint64_t)(uintptr_t)w->at_u ? "at its own address" : "ELSEWHERE");
      printf("; aligned twin: %s\n", sa ? "FAULT" : "completed");
      continue;
    }
    if (!w->fa) { /* a RUN row: the unaligned form completes */
      int sig = run(w->fu, &p, r);
      if (sig) { printf("DIFF %-9s RUN row: signal %d at %016llx — the unaligned form FAULTED\n", w->name, sig,
                        (unsigned long long)got_rip); ndiff++; }
      else printf("ok   %-9s RUN row: the unaligned form completed\n", w->name);
      continue;
    }
    nfault++;
    int sig = run(plant ? w->fa : w->fu, &p, r);
    if (sig == 0) {
      printf("DIFF %-9s FAULT row: NO FAULT — the instruction at %p completed\n", w->name, (const void *)w->at_u);
      ndiff++;
      continue;
    }
    if (got_rip != (uint64_t)(uintptr_t)w->at_u) {
      printf("DIFF %-9s faulting RIP %016llx, the instruction is at %016llx\n", w->name, (unsigned long long)got_rip,
             (unsigned long long)(uintptr_t)w->at_u);
      ok = 0;
    }
    for (int i = 0; i < 14; i++)
      if (got_r[i] != p.r[i]) {
        printf("DIFF %-9s %s %016llx in the context, %016llx loaded\n", w->name, NAMES[i], (unsigned long long)got_r[i],
               (unsigned long long)p.r[i]);
        ok = 0;
      }
    if ((got_fl & ARITH) != (p.fl & ARITH)) {
      printf("DIFF %-9s arithmetic flags %03llx in the context, %03llx loaded\n", w->name,
             (unsigned long long)(got_fl & ARITH), (unsigned long long)(p.fl & ARITH));
      ok = 0;
    }
    for (int i = 0; i < 16; i++)
      if (got_x0[i] != p.x0[i]) { printf("DIFF %-9s XMM0 byte %d is %02x in the context, %02x loaded\n", w->name, i,
                                         got_x0[i], p.x0[i]); ok = 0; break; }
#ifdef __linux__
    /* D461: Linux delivers #GP as SIGSEGV with si_code SI_KERNEL and si_addr 0; a #PF carries SEGV_MAPERR/ACCERR and the
       faulting address, and #AC is SIGBUS/BUS_ADRALN. So on Linux the signature IS the exception, and it is compared. */
    if (!(sig == SIGSEGV && got_code == SI_KERNEL && got_addr == 0)) {
      printf("DIFF %-9s not the #GP signature: signal %d si_code %d si_addr %016llx (want SIGSEGV, SI_KERNEL, 0)\n", w->name,
             sig, got_code, (unsigned long long)got_addr);
      ok = 0;
    }
#endif
    int code_f = got_code; uint64_t addr_f = got_addr;
    for (int i = 0; i < 128; i++) /* a faulting STORE wrote nothing */
      if (buf[i] != (uint8_t)(0x41 + i)) { printf("DIFF %-9s buffer byte %d is %02x after the fault, %02x before\n",
                                                  w->name, i, buf[i], (uint8_t)(0x41 + i)); ok = 0; break; }
    int sig_a = run(w->fa, &p, r);
    if (sig_a) { printf("DIFF %-9s the ALIGNED twin faulted too (signal %d): the fault is not about the address\n",
                        w->name, sig_a); ok = 0; }
    if (ok) printf("ok   %-9s FAULT row: signal %d (si_code %d, si_addr %llx) at its own address, 14 registers, 6 flags, XMM0 "
                   "and memory unchanged; the aligned twin completed\n", w->name, sig, code_f, (unsigned long long)addr_f);
    else ndiff++;
  }
  printf("rows %d (fault %d, run %d, measured %d, skipped %d) disagreements %d\n", NROWS - nskip - nmeas, nfault,
         NROWS - nskip - nmeas - nfault, nmeas, nskip, ndiff);
  (void)nrun_v;
  return ndiff ? 1 : 0;
}
