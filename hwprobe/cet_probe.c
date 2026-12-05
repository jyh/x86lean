/* hwprobe/cet_probe.c — D448 step (c), set AQ: RDSSPQ and INCSSPQ at CPL 3. Born a MEASUREMENT (47017983911); a REFEREE since
   the model (D448): each row is compared with the model's answer, RDSSPQ no fault with RAX unchanged, INCSSPQ a fault at its
   own address; `--plant` inverts every expectation, so all four rows must red (exit 1).
   The question (D447 §2): with CET shadow stacks as the OS leaves them for this process, is each a NOP (RAX unchanged), or
   does it fault? The SDM's RDSSP leaves its destination unchanged where shadow stacks are off (it is in the hint-NOP space,
   F3 REX.W 0F 1E /1); its INCSSP raises #UD where CR4.CET or IA32_U_CET.SH_STK_EN is 0, and on a processor without CET the
   encoding (F3 REX.W 0F AE /5) is read here, never assumed. Each row prints NO FAULT and RAX after, or the signal and
   whether the faulting RIP is the instruction's own address; the processor line names the brand and CPUID.(07H,0):ECX[7]
   (CET_SS). Exit 0: every row agrees. 1: a row disagrees. 2: the harness is unusable (a declared instruction byte that is not the one
   assembled, a handler that cannot be installed). `--cpuid` stops after the processor line. */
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

struct cio { uint64_t rax_in, rax_out; };
typedef void (*cfn)(struct cio *);
extern void x_rdsspq(struct cio *), x_incsspq(struct cio *);
extern const unsigned char x_rdsspq_at[], x_incsspq_at[];

static const struct { const char *name; cfn fn; const unsigned char *at; unsigned len; unsigned char bytes[5];
                      uint64_t rax_in; int want_fault; } ROWS[] = {
  {"rdsspq", x_rdsspq, x_rdsspq_at, 5, {0xf3, 0x48, 0x0f, 0x1e, 0xc8}, 0, 0},
  {"rdsspq", x_rdsspq, x_rdsspq_at, 5, {0xf3, 0x48, 0x0f, 0x1e, 0xc8}, 0x123456789abcdef0ull, 0},
  {"incsspq", x_incsspq, x_incsspq_at, 5, {0xf3, 0x48, 0x0f, 0xae, 0xe8}, 1, 1},
  {"incsspq", x_incsspq, x_incsspq_at, 5, {0xf3, 0x48, 0x0f, 0xae, 0xe8}, 0x55, 1},
};

static sigjmp_buf jb;
static volatile uint64_t got_rip;
static void on_fault(int sig, siginfo_t *si, void *ctx) {
  (void)si;
  ucontext_t *uc = (ucontext_t *)ctx;
#ifdef __APPLE__
  got_rip = uc->uc_mcontext->__ss.__rip;
#else
  got_rip = (uint64_t)uc->uc_mcontext.gregs[REG_RIP];
#endif
  siglongjmp(jb, sig);
}

int main(int argc, char **argv) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  char brand[49] = {0};
  if (__get_cpuid_max(0x80000000u, 0) >= 0x80000004u)
    for (unsigned i = 0; i < 3; i++) {
      __cpuid(0x80000002u + i, a, b, c, d);
      memcpy(brand + 16 * i, &a, 4); memcpy(brand + 16 * i + 4, &b, 4);
      memcpy(brand + 16 * i + 8, &c, 4); memcpy(brand + 16 * i + 12, &d, 4);
    }
  unsigned c7 = 0;
  if (__get_cpuid_max(0, 0) >= 7) { __cpuid_count(7, 0, a, b, c, d); c7 = c; }
  printf("cpu \"%s\"  cpuid.07.0.ecx %08x CET_SS=%d\n", brand, c7, (c7 >> 7) & 1);
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  for (size_t i = 0; i < sizeof ROWS / sizeof ROWS[0]; i++)
    if (memcmp(ROWS[i].at, ROWS[i].bytes, ROWS[i].len) != 0) {
      printf("REFUSED %s: the bytes at its _at label are not the declared instruction\n", ROWS[i].name);
      return 2;
    }
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_fault;
  sa.sa_flags = SA_SIGINFO;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGSEGV, &sa, 0) != 0 || sigaction(SIGBUS, &sa, 0) != 0 || sigaction(SIGILL, &sa, 0) != 0) {
    printf("REFUSED: cannot install the handler\n");
    return 2;
  }
  int plant = argc > 1 && strcmp(argv[1], "--plant") == 0, ndiff = 0;
  for (size_t i = 0; i < sizeof ROWS / sizeof ROWS[0]; i++) {
    int want = plant ? !ROWS[i].want_fault : ROWS[i].want_fault, ok;
    struct cio p = {ROWS[i].rax_in, 0xdeadbeefdeadbeefull};
    got_rip = 0;
    int sig = sigsetjmp(jb, 1);
    if (sig == 0) {
      ROWS[i].fn(&p);
      printf("row %-8s rax_in %016llx: NO FAULT  rax_out %016llx  (%s)\n", ROWS[i].name,
             (unsigned long long)p.rax_in, (unsigned long long)p.rax_out,
             p.rax_out == p.rax_in ? "RAX unchanged" : "RAX CHANGED");
      ok = !want && p.rax_out == p.rax_in;
    } else {
      printf("row %-8s rax_in %016llx: SIGNAL %d at %s\n", ROWS[i].name, (unsigned long long)p.rax_in, sig,
             got_rip == (uint64_t)(uintptr_t)ROWS[i].at ? "the instruction's own address" : "ANOTHER address");
      ok = want && got_rip == (uint64_t)(uintptr_t)ROWS[i].at;
    }
    if (!ok) { printf("DIFF row %zu (%s): the model says %s\n", i, ROWS[i].name, want ? "a fault at its own address" : "NO FAULT, RAX unchanged"); ndiff++; }
  }
  printf("rows %zu disagreements %d\n", sizeof ROWS / sizeof ROWS[0], ndiff);
  return ndiff ? 1 : 0;
}
