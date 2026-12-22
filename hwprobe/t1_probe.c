/* hwprobe/t1_probe.c — D636, T1 of system mode: PUSHFQ, POPFQ, CLI and STI on silicon, at ring 3 with IOPL 0.
   The question. x86isa answers these four as ring 0 does and never reads the CPL (D636 §2), so the model's ring-3 rules have
   this probe as their only referee: (a) PUSHFQ's image: bit 1 and IF set, the seven flags, NT and ID as loaded, IOPL, RF, VM, AC,
   VIF, VIP and the reserved bits 0 (no pushfq row loads NT; a popfq row does); (b) POPFQ loads the seven flags, NT and ID, KEEPS IF and IOPL without an
   exception, and loads none of RF, VM, VIF, VIP or a reserved bit, bits 63:32 included; (c) CLI and STI are a FAULT: a signal
   with RIP at the instruction and the flags unchanged. The signal NUMBER is the OS's mapping of #GP: printed, never compared.
   Every row's expected value differs from the state it starts in, so --plant reds every row: PUSHFQ becomes `push $0`, POPFQ
   an LEA that drops the quadword, CLI and STI a NOP.
   PLANT_OP (a compile-time define) declares a wrong byte for CLI: the run must refuse (exit 2).
   Exit 0: every row agrees. 1: a row disagrees (printed). 2: the harness is unusable. `--cpuid` prints the processor line.
   NOT READ: ring 0; IOPL 3 (no process has it: iopl(2) is emulated since Linux 5.5); TF and AC, which the model refuses;
   CR4.PVI, which would turn CLI's fault into a write of VIF: a CLI that raises nothing is a DIFF here, and that is the reading.
   RF is masked out of the signal's context, because a processor saves it set for a fault. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#ifdef __APPLE__
#include <sys/ucontext.h>
#define SYM(n) "_" #n
#else
#include <ucontext.h>
#define SYM(n) #n
#endif

#define FUN(n, body) __asm__(".text\n.p2align 4\n.globl " SYM(n) "\n" SYM(n) ":\n" body)
#define AT(n) ".globl " SYM(n) "\n" SYM(n) ":\n"
/* uint64_t img(uint64_t a, uint64_t b, uint64_t init): the image after `addb b, a`, from the flags `init`. R8 keeps the
   caller's flags, which come back before the return (DF, NT and ID must not leak into C). LEA and MOV change no flag. */
#define IMG(n, at, op) FUN(n, "  pushfq\n  popq %r8\n  movl %edi, %eax\n  pushq %rdx\n  popfq\n  addb %sil, %al\n" AT(at) "  " op "\n  popq %rax\n  pushq %r8\n  popfq\n  ret\n")
IMG(t1_img, t1_img_at, "pushfq");
IMG(t1_img_p, t1_img_p_at, "pushq $0");
/* the same, with STD in the place of the ADD: DF */
FUN(t1_imgd,   "  pushfq\n  popq %r8\n  pushq %rdx\n  popfq\n  std\n  pushfq\n  popq %rax\n  pushq %r8\n  popfq\n  ret\n");
FUN(t1_imgd_p, "  pushfq\n  popq %r8\n  pushq %rdx\n  popfq\n  std\n  pushq $0\n  popq %rax\n  pushq %r8\n  popfq\n  ret\n");
/* uint64_t pop(uint64_t v, uint64_t init): the image after POPFQ of `v`, from the flags `init` */
#define POP(n, at, op) FUN(n, "  pushfq\n  popq %r8\n  pushq %rsi\n  popfq\n  pushq %rdi\n" AT(at) "  " op "\n  pushfq\n  popq %rax\n  pushq %r8\n  popfq\n  ret\n")
POP(t1_pop, t1_pop_at, "popfq");
POP(t1_pop_p, t1_pop_p_at, "leaq 8(%rsp), %rsp");
/* void sig(uint64_t init): the instruction under test, from the flags `init` */
#define SIG(n, at, op) FUN(n, "  pushfq\n  popq %r8\n  pushq %rdi\n  popfq\n" AT(at) "  " op "\n  pushq %r8\n  popfq\n  ret\n")
SIG(t1_cli, t1_cli_at, "cli");
SIG(t1_sti, t1_sti_at, "sti");
SIG(t1_nop, t1_nop_at, "nop");
extern uint64_t t1_img(uint64_t, uint64_t, uint64_t), t1_img_p(uint64_t, uint64_t, uint64_t);
extern uint64_t t1_imgd(uint64_t, uint64_t, uint64_t), t1_imgd_p(uint64_t, uint64_t, uint64_t);
extern uint64_t t1_pop(uint64_t, uint64_t), t1_pop_p(uint64_t, uint64_t);
extern void t1_cli(uint64_t), t1_sti(uint64_t), t1_nop(uint64_t);
extern const unsigned char t1_img_at[], t1_pop_at[], t1_cli_at[], t1_sti_at[], t1_nop_at[];

#define SEVEN 0xCD5ull /* CF PF AF ZF SF DF OF */
#define IF_ 0x200ull
#define IOPL 0x3000ull
#define NT 0x4000ull
#define ID 0x200000ull
#define ONE 0x2ull
#define VIRT 0x1B0000ull /* RF 16, VM 17, VIF 19, VIP 20 */
#define RSVD 0xFFFFFFFFFFC08028ull /* bits 3, 5, 15 and 22 to 63 */
#ifdef PLANT_OP
#define CLI_BYTE 0x90
#else
#define CLI_BYTE 0xfa
#endif

/* The two rules under test, written from the manual and not from a run. */
static uint64_t add8(uint64_t a, uint64_t b, uint64_t init) { /* ADD r8 (Vol. 2A): the six flags; DF, NT, ID as they were */
  unsigned x = a & 255, y = b & 255, r = (x + y) & 255;
  uint64_t f = 0;
  if (x + y > 255) f |= 1;
  if (!(__builtin_popcount(r) & 1)) f |= 4;
  if (((x & 15) + (y & 15)) > 15) f |= 0x10;
  if (!r) f |= 0x40;
  if (r & 128) f |= 0x80;
  if (~(x ^ y) & (x ^ r) & 128) f |= 0x800;
  return ONE | IF_ | f | (init & (0x400 | NT | ID));
}
static uint64_t popped(uint64_t v) { return ONE | IF_ | (v & (SEVEN | NT | ID)); } /* POPFQ at CPL 3 > IOPL (093US, Vol. 2B, Table 1-12) */

static sigjmp_buf jb;
static volatile uint64_t got_rip, got_fl;

static void on_sig(int sig, siginfo_t *si, void *ctx) {
  (void)si;
  ucontext_t *uc = (ucontext_t *)ctx;
#ifdef __APPLE__
  got_rip = uc->uc_mcontext->__ss.__rip;
  got_fl = uc->uc_mcontext->__ss.__rflags;
#else
  got_rip = (uint64_t)uc->uc_mcontext.gregs[REG_RIP];
  got_fl = (uint64_t)uc->uc_mcontext.gregs[REG_EFL];
#endif
  siglongjmp(jb, sig);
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

static int n, diff;
static void row(const char *name, uint64_t init, uint64_t got, uint64_t want) {
  int ok = got == want;
  if (want == init) { printf("REFUSED %s: the expected value is the starting one, so no plant could red it\n", name); diff += 1000; }
  printf("%s %-16s from %016llx: %016llx (want %016llx)\n", ok ? "OK  " : "DIFF", name, (unsigned long long)init,
         (unsigned long long)got, (unsigned long long)want);
  n++; diff += !ok;
}

int main(int argc, char **argv) {
  int plant = argc > 1 && !strcmp(argv[1], "--plant");
  cpu_line();
  if (argc > 1 && !strcmp(argv[1], "--cpuid")) return 0;
  const struct { const char *name; const unsigned char *at; unsigned char want; } ops[] = {
    {"pushfq", t1_img_at, 0x9c}, {"popfq", t1_pop_at, 0x9d}, {"cli", t1_cli_at, CLI_BYTE}, {"sti", t1_sti_at, 0xfb}, {"nop", t1_nop_at, 0x90}};
  for (unsigned i = 0; i < sizeof ops / sizeof ops[0]; i++)
    if (ops[i].at[0] != ops[i].want) { printf("REFUSED %s: the byte at its label is %02x, not the declared %02x\n", ops[i].name, ops[i].at[0], ops[i].want); return 2; }
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_sig; sa.sa_flags = SA_SIGINFO; sigemptyset(&sa.sa_mask);
  if (sigaction(SIGSEGV, &sa, 0) || sigaction(SIGBUS, &sa, 0) || sigaction(SIGILL, &sa, 0) || sigaction(SIGTRAP, &sa, 0)) {
    printf("REFUSED: cannot install the handlers\n"); return 2; }

  const uint64_t clear = ONE | IF_, full = ONE | IF_ | SEVEN | NT | ID;
  int sig = sigsetjmp(jb, 1);
  if (sig) { printf("DIFF pushfq/popfq raised signal %d at %016llx: neither raises one at CPL 3\n", sig, (unsigned long long)got_rip); return 1; }
  uint64_t (*img)(uint64_t, uint64_t, uint64_t) = plant ? t1_img_p : t1_img, (*imgd)(uint64_t, uint64_t, uint64_t) = plant ? t1_imgd_p : t1_imgd;
  uint64_t (*pop)(uint64_t, uint64_t) = plant ? t1_pop_p : t1_pop;
  row("pushfq_7f+01", clear, img(0x7f, 0x01, clear), add8(0x7f, 0x01, clear));      /* OF SF AF */
  row("pushfq_ff+01", clear, img(0xff, 0x01, clear), add8(0xff, 0x01, clear));      /* CF PF AF ZF */
  row("pushfq_80+80_id", clear | ID, img(0x80, 0x80, clear | ID), add8(0x80, 0x80, clear | ID)); /* CF PF ZF OF, ID kept */
  row("pushfq_std", clear, imgd(0, 0, clear), clear | 0x400);
  row("popfq_all", clear, pop(SEVEN | IOPL | NT | ID, clear), popped(SEVEN | NT | ID));   /* asks IF = 0 and IOPL = 3 */
  row("popfq_none", full, pop(0, full), clear);                                    /* bit 1 and IF stay */
  row("popfq_reserved", clear, pop(RSVD | VIRT | ID, clear), clear | ID);
  row("popfq_iopl_cf", clear, pop(IOPL | IF_ | 1, clear), clear | 1);
  row("popfq_if0_zf", clear, pop(0x40, clear), clear | 0x40);
  row("popfq_nt", clear, pop(NT | IF_, clear), clear | NT);
  row("popfq_id", clear, pop(ID | IF_, clear), clear | ID);

  const struct { const char *name; void (*f)(uint64_t); const unsigned char *at; uint64_t init; } S[] = {
    {"cli_clear", t1_cli, t1_cli_at, ONE | IF_}, {"cli_set", t1_cli, t1_cli_at, ONE | IF_ | SEVEN | ID},
    {"sti_clear", t1_sti, t1_sti_at, ONE | IF_}, {"sti_set", t1_sti, t1_sti_at, ONE | IF_ | SEVEN | ID}};
  for (volatile unsigned i = 0; i < sizeof S / sizeof S[0]; i++) {
    got_rip = got_fl = 0;
    int s = sigsetjmp(jb, 1);
    if (!s) { (plant ? t1_nop : S[i].f)(S[i].init); printf("DIFF %-16s NO FAULT\n", S[i].name); n++; diff++; continue; }
    uint64_t fl = got_fl & ~0x10000ull; /* RF: set by the fault itself */
    int ok = got_rip == (uint64_t)(uintptr_t)S[i].at && fl == S[i].init;
    printf("%s %-16s signal %d, rip-at %lld (want 0), flags %06llx (want %06llx)\n", ok ? "OK  " : "DIFF", S[i].name, s,
           (long long)(got_rip - (uint64_t)(uintptr_t)S[i].at), (unsigned long long)fl, (unsigned long long)S[i].init);
    n++; diff += !ok;
  }
  printf("t1-probe: %d rows, %d agree, %d DIFF%s\n", n, n - diff, diff, plant ? " (plant: every row must DIFF)" : "");
  return diff >= 1000 ? 2 : diff ? 1 : 0;
}
