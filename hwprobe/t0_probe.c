/* hwprobe/t0_probe.c — D635, T0 of system mode: INT3 and UD1 on silicon, at ring 3.
   The question. x86lean halts both (`step_int3`, `step_ud1`), and x86isa refuses both, but the differential compares
   nothing after a refusal (`bothRefused`), so it cannot see the one thing that tells them apart: INT3 is a TRAP, delivered
   with RIP PAST the instruction, and UD1 a FAULT, delivered with RIP AT it (SDM Vol. 3A 6.5). A processor shows it in the
   signal it raises and the RIP it saves. Per row this probe reads: (a) the signal (SIGTRAP for INT3, SIGILL for UD1);
   (b) the saved RIP minus the instruction's own address (1 for INT3, 0 for UD1); (c) for UD1's memory form, that an
   operand address no page maps still gives SIGILL and not SIGSEGV, because the operand is never read.
   --plant runs a NOP where each row's instruction is: nothing is raised, so every row must red (exit 1, DIFF on all four).
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. `--cpuid` prints the processor line.
   NOT READ: which exception vector the OS saw (the signal is the OS's mapping, compared as the mapping Linux and macOS
   document for #BP and #UD); ring 0; `int $3` (`cd 03`, a different instruction with the same vector). */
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

#ifdef __APPLE__
#define SYM(n) "_" #n
#else
#define SYM(n) #n
#endif

/* Each row is a function: its first instruction is the one under test, at the label `<name>_at`, then `ret`.
   RAX and RCX are set by the caller's inline asm before the call, so UD1's memory form addresses 0x20 (page 0). */
#define ROW(n, insn, plant)                                        \
  __asm__(".text\n.p2align 4\n.globl " SYM(n) "\n.globl " SYM(n##_at) "\n" \
          SYM(n) ":\n" SYM(n##_at) ":\n"                            \
          "  " insn "\n  ret\n");                                   \
  __asm__(".text\n.p2align 4\n.globl " SYM(n##_p) "\n" SYM(n##_p) ":\n  " plant "\n  ret\n");
ROW(t0_int3,   "int3",                         "nop")
ROW(t0_ud1_r,  ".byte 0x0f, 0xb9, 0xc8",       "nop")   /* ud1l %eax, %ecx */
ROW(t0_ud1_m,  ".byte 0x0f, 0xb9, 0x54, 0x88, 0x10", "nop")   /* ud1l 0x10(%rax,%rcx,4), %edx */
ROW(t0_ud1_mb, ".byte 0x0f, 0xb9, 0x0b",       "nop")   /* ud1l (%rbx), %ecx */
extern void t0_int3(void), t0_ud1_r(void), t0_ud1_m(void), t0_ud1_mb(void);
extern void t0_int3_p(void), t0_ud1_r_p(void), t0_ud1_m_p(void), t0_ud1_mb_p(void);
extern const unsigned char t0_int3_at[], t0_ud1_r_at[], t0_ud1_m_at[], t0_ud1_mb_at[];

static sigjmp_buf jb;
static volatile uint64_t got_rip;
static volatile int got_sig;

static void on_sig(int sig, siginfo_t *si, void *ctx) {
  (void)si;
  ucontext_t *uc = (ucontext_t *)ctx;
#ifdef __APPLE__
  got_rip = uc->uc_mcontext->__ss.__rip;
#else
  got_rip = (uint64_t)uc->uc_mcontext.gregs[REG_RIP];
#endif
  got_sig = sig;
  siglongjmp(jb, 1);
}

static int install(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_sig;
  sa.sa_flags = SA_SIGINFO;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGTRAP, &sa, 0) || sigaction(SIGILL, &sa, 0) || sigaction(SIGSEGV, &sa, 0) || sigaction(SIGBUS, &sa, 0)) {
    printf("REFUSED: cannot install the SIGTRAP/SIGILL/SIGSEGV/SIGBUS handler\n");
    return 2;
  }
  return 0;
}

static void cpu_line(void) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  char brand[49] = {0}, vendor[13] = {0};
  if (__get_cpuid_max(0x80000000u, 0) >= 0x80000004u)
    for (unsigned i = 0; i < 3; i++) {
      __cpuid(0x80000002u + i, a, b, c, d);
      memcpy(brand + 16 * i, &a, 4); memcpy(brand + 16 * i + 4, &b, 4);
      memcpy(brand + 16 * i + 8, &c, 4); memcpy(brand + 16 * i + 12, &d, 4);
    }
  __cpuid(0, a, b, c, d);
  memcpy(vendor, &b, 4); memcpy(vendor + 4, &d, 4); memcpy(vendor + 8, &c, 4);
  printf("cpu \"%s\" vendor %s\n", brand, vendor);
}

static const char *signame(int s) {
  return s == SIGTRAP ? "SIGTRAP" : s == SIGILL ? "SIGILL" : s == SIGSEGV ? "SIGSEGV" : s == SIGBUS ? "SIGBUS"
       : s == 0 ? "none" : "other";
}

/* Calls `f` with RAX = 0x10, RCX = 0x0, RBX = 0x40 (all in page 0, which no process maps), so a memory operand that
   WERE read would raise SIGSEGV. Returns after the signal (via siglongjmp) or after `f` returns. */
static void run(void (*f)(void)) {
  got_sig = 0; got_rip = 0;
  if (sigsetjmp(jb, 1) == 0) {
    /* the call pushes a return address, so step past the 128-byte red zone first and back after */
    __asm__ volatile("sub $128, %%rsp\n mov $0x10, %%rax\n mov $0x0, %%rcx\n mov $0x40, %%rbx\n call *%0\n add $128, %%rsp\n"
                     : : "r"(f) : "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "memory", "cc");
  }
}

int main(int argc, char **argv) {
  int plant = argc > 1 && !strcmp(argv[1], "--plant");
  if (argc > 1 && !strcmp(argv[1], "--cpuid")) { cpu_line(); return 0; }
  cpu_line();
  if (install()) return 2;
  struct { const char *name; void (*f)(void); void (*p)(void); const unsigned char *at; int sig; int off; } rows[] = {
    {"int3",          t0_int3,   t0_int3_p,   t0_int3_at,   SIGTRAP, 1},
    {"ud1_r",         t0_ud1_r,  t0_ud1_r_p,  t0_ud1_r_at,  SIGILL,  0},
    {"ud1_m_sib",     t0_ud1_m,  t0_ud1_m_p,  t0_ud1_m_at,  SIGILL,  0},
    {"ud1_m_page0",   t0_ud1_mb, t0_ud1_mb_p, t0_ud1_mb_at, SIGILL,  0},
  };
  int n = sizeof rows / sizeof rows[0], diff = 0;
  for (int i = 0; i < n; i++) {
    run(plant ? rows[i].p : rows[i].f);
    long off = got_sig ? (long)(got_rip - (uint64_t)rows[i].at) : -1;
    int ok = got_sig == rows[i].sig && off == rows[i].off;
    printf("%s %-12s signal %-7s rip-start %ld (want %s %d)\n", ok ? "OK  " : "DIFF", rows[i].name, signame(got_sig), off,
           signame(rows[i].sig), rows[i].off);
    diff += !ok;
  }
  printf("t0-probe: %d rows, %d agree, %d DIFF%s\n", n, n - diff, diff, plant ? " (plant: every row must DIFF)" : "");
  return diff ? 1 : 0;
}
