/* hwprobe/hlt_probe.c — D444 step (c), set AO: HLT at CPL 3 on silicon.
   The question. The model's HLT is #GP(0) at CPL 3 (SDM Vol. 2A HLT: "#GP(0) If the current privilege level is not 0"): a
   FAULT, so RIP stays at the HLT and no register or flag changes. ACL2 x86isa refuses HLT under both CR4 arms (D444 §1), so
   this probe is its only referee. It runs `x_hlt` (hlt_ops.S) under an SA_SIGINFO handler for SIGSEGV, SIGBUS and SIGILL
   and reads, per row: (a) a signal arrived; (b) the faulting RIP in the context is the HLT's own address; (c) the fourteen
   general registers loaded before it, and the six arithmetic flags, are unchanged in the context. The signal NUMBER is the
   OS's mapping of #GP, not the ISA's, so it is printed and never compared.
   --plant runs `x_nop` (a NOP where HLT is): nothing faults, so every row must red (exit 1).
   PLANT_OP (a compile-time define) declares the wrong byte at the HLT's label: the run must refuse (exit 2).
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. `--cpuid` prints the processor line. */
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

struct hio {
  uint64_t r[14];  /* RAX RBX RCX RDX RSI RDI R8 R9 R10 R11 R12 R13 R14 R15 */
  uint64_t fl;     /* RFLAGS */
};
extern void x_hlt(struct hio *);
extern void x_nop(struct hio *);
extern const unsigned char x_hlt_at[];
extern const unsigned char x_nop_at[];

#ifdef PLANT_OP
static const unsigned char HLT_BYTE = 0x90; /* the wrong declaration: the run must refuse */
#else
static const unsigned char HLT_BYTE = 0xf4; /* HLT */
#endif

static const char *NAMES[14] = {"rax", "rbx", "rcx", "rdx", "rsi", "rdi", "r8", "r9",
                                "r10", "r11", "r12", "r13", "r14", "r15"};
#define ARITH 0x8D5u /* CF PF AF ZF SF OF */

static sigjmp_buf jb;
static volatile uint64_t got_rip, got_r[14], got_fl;

static void on_fault(int sig, siginfo_t *si, void *ctx) {
  (void)si;
  ucontext_t *uc = (ucontext_t *)ctx;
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
#else
  greg_t *g = uc->uc_mcontext.gregs;
  got_rip = (uint64_t)g[REG_RIP];
  got_fl = (uint64_t)g[REG_EFL];
  got_r[0] = g[REG_RAX];  got_r[1] = g[REG_RBX];  got_r[2] = g[REG_RCX];  got_r[3] = g[REG_RDX];
  got_r[4] = g[REG_RSI];  got_r[5] = g[REG_RDI];  got_r[6] = g[REG_R8];   got_r[7] = g[REG_R9];
  got_r[8] = g[REG_R10];  got_r[9] = g[REG_R11];  got_r[10] = g[REG_R12]; got_r[11] = g[REG_R13];
  got_r[12] = g[REG_R14]; got_r[13] = g[REG_R15];
#endif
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
  unsigned e1d = 0, c7 = 0;
  if (__get_cpuid_max(0x80000000u, 0) >= 0x80000001u) { __cpuid(0x80000001u, a, b, c, d); e1d = d; }
  if (__get_cpuid_max(0, 0) >= 7) { __cpuid_count(7, 0, a, b, c, d); c7 = c; }
  printf("cpu \"%s\"  cpuid.80000001.edx %08x 3DNOW=%d LM=%d  cpuid.07.0.ecx %08x VPCLMULQDQ=%d\n", brand, e1d,
         (e1d >> 31) & 1, (e1d >> 29) & 1, c7, (c7 >> 10) & 1);
}

int main(int argc, char **argv) {
  int plant = argc > 1 && strcmp(argv[1], "--plant") == 0;
  cpu_line();
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (x_hlt_at[0] != HLT_BYTE) {
    printf("REFUSED x_hlt: the byte at its _at label is %02x, not the declared %02x\n", x_hlt_at[0], HLT_BYTE);
    return 2;
  }
  if (x_nop_at[0] != 0x90) {
    printf("REFUSED x_nop: the byte at its label is %02x, not a NOP\n", x_nop_at[0]);
    return 2;
  }
  if (install()) return 2;
  /* Three rows: distinct register patterns per row; the six arithmetic flags set in rows 0 and 2, clear in row 1. */
  int bad = 0, ndiff = 0;
  for (int row = 0; row < 3; row++) {
    struct hio p;
    for (int i = 0; i < 14; i++) p.r[i] = 0x0101010101010101ull * (uint64_t)(0x10 * (row + 1) + i + 1) ^ (uint64_t)i << 56;
    p.fl = (row == 1 ? 0x2u : (0x2u | ARITH));
    const unsigned char *at = plant ? x_nop_at : x_hlt_at;
    got_rip = 0;
    int sig = sigsetjmp(jb, 1);
    if (sig == 0) {
      if (plant) x_nop(&p); else x_hlt(&p);
      printf("DIFF row %d: NO FAULT — the instruction at %p completed\n", row, (const void *)at);
      bad = 1;
      ndiff++;
      continue;
    }
    int ok = 1;
    if (got_rip != (uint64_t)(uintptr_t)at) {
      printf("DIFF row %d: faulting RIP %016llx, the HLT is at %016llx\n", row, (unsigned long long)got_rip,
             (unsigned long long)(uintptr_t)at);
      ok = 0;
    }
    for (int i = 0; i < 14; i++)
      if (got_r[i] != p.r[i]) {
        printf("DIFF row %d: %s %016llx in the context, %016llx loaded\n", row, NAMES[i], (unsigned long long)got_r[i],
               (unsigned long long)p.r[i]);
        ok = 0;
      }
    if ((got_fl & ARITH) != (p.fl & ARITH)) {
      printf("DIFF row %d: arithmetic flags %03llx in the context, %03llx loaded\n", row,
             (unsigned long long)(got_fl & ARITH), (unsigned long long)(p.fl & ARITH));
      ok = 0;
    }
    if (ok) printf("ok   row %d: signal %d at the HLT's own address, 14 registers and 6 flags unchanged\n", row, sig);
    else printf("DIFF row %d: signal %d, with the disagreements above\n", row, sig);
    if (!ok) { bad = 1; ndiff++; }
  }
  printf("rows 3 disagreements %d\n", ndiff);
  return bad ? 1 : 0;
}
