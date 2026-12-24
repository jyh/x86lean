/* hwprobe/zall_probe.c — D718, set CV: what two theorems of Tests/Numbers.lean say of registers that no other row reads.
   (1) VZEROALL (VEX.256.0F.WIG 77) with EVERY vector register loaded and read back. Set AK1 (resid_probe.c) reads three of them, to 256 bits; the model
   clears registers 0 to 15 to the top and keeps 16 to 31 (`vzeroall_clears`, `vzeroall_keeps_the_upper_sixteen`). Row `y`: the sixteen YMM registers, on
   any processor with AVX. Row `z`: the 32 ZMM registers, where AVX-512F and its state are on. Without them it prints SKIP, and the leg has not read the set.
   (2) XGETBV with ECX above 1 (`xgetbv_above_one_stops`): #GP(0) at the instruction, nothing written. ECX = 80000000H is the one that a model which reads
   31 bits of ECX takes for XCR0; RCX's upper half is ones in one row of two, and is no part of the index. t2_probe.c has ECX = 0, which runs.
   THE CONTROLS, in each run: (a) after a row of (1) agrees, each 128-bit part of each register is spoilt by itself, the seed put back where a zero is wanted
   and a zero where the seed is, and the judge must say 1 part each time: a register that the judge passes over would say 0. (b) --plant: VZEROUPPER where
   VZEROALL is and a NOP where XGETBV is, so every row must DIFF. (c) the bytes at each label are the declared ones, or the run refuses.
   (d) D728: before a row of (1), the same loads and stores around a NOP, and each register must come back as it was seeded, or the run refuses. The wanted
   value of registers 0 to 15 is zero, so a load that is missing or too narrow agrees with it, and neither (a) nor (b) can tell.
   Exit 0: every row agrees. 1: a row disagrees. 2: the harness is unusable. `--cpuid` prints the processor line.
   NOT READ: RSP at a fault; the general registers and the flags around VZEROALL (set AK1 has them), the opmask registers, XGETBV of ECX = 1, ring 0. The signal's number is
   the OS's: an invalid opcode's is refused, any other is printed only. */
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

struct vio { unsigned char in[32][64], out[32][64]; };            /* RDI; `out` stands 2048 bytes on */
#define SIXTEEN "0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15"
#define UPPER "16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31"
#define HEAD(n) ".text\n.p2align 4\n.globl " SYM(n) "\n.globl " SYM(n) "_at\n" SYM(n) ":\n"
#define EACH(list, line) "  .irp r," list "\n  " line "\n  .endr\n"
#define ALLY(n, op) __asm__(HEAD(n) EACH(SIXTEEN, "vmovdqu 64*\\r(%rdi), %ymm\\r") SYM(n) "_at:\n  " op "\n" \
  EACH(SIXTEEN, "vmovdqu %ymm\\r, 2048+64*\\r(%rdi)") "  vzeroupper\n  ret\n"); \
  extern void n(void *); extern const unsigned char n##_at[]
#define ALLZ(n, op) __asm__(HEAD(n) EACH(SIXTEEN "," UPPER, "vmovdqu64 64*\\r(%rdi), %zmm\\r") SYM(n) "_at:\n  " op "\n" \
  EACH(SIXTEEN "," UPPER, "vmovdqu64 %zmm\\r, 2048+64*\\r(%rdi)") "  vzeroupper\n  ret\n"); \
  extern void n(void *); extern const unsigned char n##_at[]
/* The general registers but RSP from in[16] at RDI, the flags from in[4], RSP's place. It returns only if the instruction runs. */
#define GPRS(n, op) __asm__(HEAD(n) "  pushq %rbx\n  pushq %rbp\n  pushq %r12\n  pushq %r13\n  pushq %r14\n  pushq %r15\n  pushq 32(%rdi)\n  popfq\n" \
  "  movq 0(%rdi), %rax\n  movq 8(%rdi), %rcx\n  movq 16(%rdi), %rdx\n  movq 24(%rdi), %rbx\n  movq 40(%rdi), %rbp\n  movq 48(%rdi), %rsi\n" \
  "  movq 64(%rdi), %r8\n  movq 72(%rdi), %r9\n  movq 80(%rdi), %r10\n  movq 88(%rdi), %r11\n  movq 96(%rdi), %r12\n  movq 104(%rdi), %r13\n" \
  "  movq 112(%rdi), %r14\n  movq 120(%rdi), %r15\n  movq 56(%rdi), %rdi\n" SYM(n) "_at:\n  " op "\n" \
  "  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbp\n  popq %rbx\n  ret\n"); \
  extern void n(void *); extern const unsigned char n##_at[]
#define ROW(n, op, how) how(n, op)
ROW(zl_vzeroall_y, "vzeroall", ALLY);
ROW(zl_vzeroall_z, "vzeroall", ALLZ);
ROW(zl_xgetbv, "xgetbv", GPRS);
ROW(zl_vzeroall_y_p, "vzeroupper", ALLY);
ROW(zl_vzeroall_z_p, "vzeroupper", ALLZ);
ROW(zl_xgetbv_p, "nop", GPRS);
ROW(zl_vzeroall_y_n, "nop", ALLY);
ROW(zl_vzeroall_z_n, "nop", ALLZ);

static const char *NM[16] = {"rax","rcx","rdx","rbx","flags","rbp","rsi","rdi","r8","r9","r10","r11","r12","r13","r14","r15"};
#define ARITH 0x8D5ull /* CF PF AF ZF SF OF */
static sigjmp_buf jb;
static volatile uint64_t got[16], got_rip;

static void on_fault(int sig, siginfo_t *si, void *ctx) {
  (void)si;
  ucontext_t *uc = (ucontext_t *)ctx;
#ifdef __APPLE__
#define G(l, U) uc->uc_mcontext->__ss.__##l
#else
#define G(l, U) (uint64_t)uc->uc_mcontext.gregs[REG_##U]
#endif
  got_rip = G(rip, RIP); got[4] =
#ifdef __APPLE__
      uc->uc_mcontext->__ss.__rflags;
#else
      (uint64_t)uc->uc_mcontext.gregs[REG_EFL];
#endif
  got[0] = G(rax, RAX); got[1] = G(rcx, RCX); got[2] = G(rdx, RDX); got[3] = G(rbx, RBX);
  got[5] = G(rbp, RBP); got[6] = G(rsi, RSI); got[7] = G(rdi, RDI); got[8] = G(r8, R8); got[9] = G(r9, R9);
  got[10] = G(r10, R10); got[11] = G(r11, R11); got[12] = G(r12, R12); got[13] = G(r13, R13); got[14] = G(r14, R14); got[15] = G(r15, R15);
  siglongjmp(jb, sig);
}

static void cpu_line(int avx, int zmm) {
  unsigned a, b, c, d;
  char brand[49] = {0};
  if (__get_cpuid_max(0x80000000u, 0) >= 0x80000004u)
    for (unsigned i = 0; i < 3; i++) {
      __cpuid(0x80000002u + i, a, b, c, d);
      memcpy(brand + 16 * i, &a, 4); memcpy(brand + 16 * i + 4, &b, 4); memcpy(brand + 16 * i + 8, &c, 4); memcpy(brand + 16 * i + 12, &d, 4);
    }
  printf("cpu \"%s\" AVX with its state %d, AVX512F with its state %d\n", brand, avx, zmm);
}

/* How many 128-bit parts are not as wanted: registers 0 to 15 zero, 16 to 31 the seed. A YMM row has 16 registers of 2 parts, a ZMM row 32 of 4. */
static int judge(const struct vio *v, int z, int print) {
  static const unsigned char zero[16];
  int bad = 0;
  for (int r = 0; r < (z ? 32 : 16); r++)
    for (int p = 0; p < (z ? 4 : 2); p++)
      if (memcmp(v->out[r] + 16 * p, r < 16 ? zero : v->in[r] + 16 * p, 16)) {
        bad++;
        if (print) printf("  register %d, bits %d to %d: %s\n", r, 128 * p, 128 * p + 127, r < 16 ? "not zero" : "not as it was");
      }
  return bad;
}

static int vector_row(int z, int s, void (*f)(void *)) {
  static struct vio v;
  uint64_t x = 0x9E3779B97F4A7C15ull * (uint64_t)(718 + 2 * s + z);
  for (int i = 0; i < 32 * 64; i++) {                             /* xorshift64; no byte of a seed is 0, so no part is zero before the instruction. Bit 0 of each
                                                                     byte is 1 in seed 0 and 0 in seed 1, so that a fault which sets it is seen in one of them */
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    v.in[i / 64][i % 64] = (unsigned char)(s ? ((x >> 56) & 0xFE) | 2 : (x >> 56) | 1);
  }
  memset(v.out, 0xA5, sizeof v.out);
  (z ? zl_vzeroall_z_n : zl_vzeroall_y_n)(&v);
  int loaded = 0, all = z ? 128 : 32;
  for (int r = 0; r < (z ? 32 : 16); r++)
    for (int p = 0; p < (z ? 4 : 2); p++) {
      int same = !memcmp(v.out[r] + 16 * p, v.in[r] + 16 * p, 16);
      loaded += same;
      if (!same) printf("  register %d, bits %d to %d: not loaded\n", r, 128 * p, 128 * p + 127);
    }
  if (loaded != all) { printf("REFUSED: around a NOP, %d of %d parts come back as they were seeded\n", loaded, all); return 2; }
  memset(v.out, 0xA5, sizeof v.out);
  f(&v);
  int bad = judge(&v, z, 1), seen = 0, n = 0;
  for (int r = 0; !bad && r < (z ? 32 : 16); r++)
    for (int p = 0; p < (z ? 4 : 2); p++, n++) {
      unsigned char keep[16], *o = v.out[r] + 16 * p;
      memcpy(keep, o, 16);
      if (r < 16) memcpy(o, v.in[r] + 16 * p, 16); else memset(o, 0, 16);
      seen += judge(&v, z, 0) == 1;
      memcpy(o, keep, 16);
    }
  printf("%s vzeroall_%c_%d: %d parts not as wanted", bad ? "DIFF" : "OK  ", z ? 'z' : 'y', s, bad);
  if (!bad) printf("; the judge saw %d of %d spoilt parts, and %d of %d were loaded", seen, n, loaded, all);
  printf("\n");
  if (!bad && (seen != n || n != (z ? 128 : 32))) { printf("REFUSED: the judge passes over a part\n"); return 2; }
  return !!bad;
}

static int fault_row(uint64_t rcx, void (*f)(void *), const unsigned char *at) {
  uint64_t in[16];
  for (int i = 0; i < 16; i++) in[i] = 0x0123456789ABCDEFull * (uint64_t)(2 * i + 3) ^ rcx;
  in[1] = rcx;
  in[4] = 0x202 | (rcx >> 63 ? ARITH : 0);
  int bad = 0, sig = sigsetjmp(jb, 1);
  if (!sig) { f(in); printf("DIFF xgetbv RCX=%016llx: no fault\n", (unsigned long long)rcx); return 1; }
  if (sig == SIGILL) { bad = 1; printf("  the signal is an invalid opcode's, and #GP is wanted\n"); }
  if (got_rip != (uint64_t)(uintptr_t)at) { bad = 1; printf("  the fault is not at the instruction\n"); }
  for (int i = 0; i < 16; i++) {
    uint64_t m = i == 4 ? ARITH : ~0ull;
    if ((got[i] ^ in[i]) & m) { bad = 1; printf("  %s is %016llx, want %016llx\n", NM[i], (unsigned long long)got[i], (unsigned long long)in[i]); }
  }
  printf("%s xgetbv RCX=%016llx: signal %d%s\n", bad ? "DIFF" : "OK  ", (unsigned long long)rcx, sig, bad ? "" : " at the instruction, 15 registers and 6 flags unchanged");
  return bad;
}

int main(int argc, char **argv) {
  int plant = argc > 1 && !strcmp(argv[1], "--plant"), n = 0, diff = 0;
  unsigned a, b, c, d, lo = 0, hi = 0, avx = 0, zmm = 0;
  if (__get_cpuid(1, &a, &b, &c, &d) && c >> 27 & 1) {
    __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
    avx = (c >> 28 & 1) && (lo & 6) == 6;
    if (avx && __get_cpuid_count(7, 0, &a, &b, &c, &d)) zmm = (b >> 16 & 1) && (lo & 0xE6) == 0xE6;
  } else {
    printf("REFUSED: no OSXSAVE, so XGETBV is #UD and AVX is off\n");
    return 2;
  }
  cpu_line((int)avx, (int)zmm);
  if (argc > 1 && !strcmp(argv[1], "--cpuid")) return 0;
  if (memcmp(zl_vzeroall_y_at, "\xc5\xfc\x77", 3) || memcmp(zl_vzeroall_z_at, "\xc5\xfc\x77", 3) || memcmp(zl_xgetbv_at, "\x0f\x01\xd0", 3)) {
    printf("REFUSED: the bytes at a label are not the declared instruction\n");
    return 2;
  }
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_fault;
  sa.sa_flags = SA_SIGINFO;
  sigemptyset(&sa.sa_mask);
  if (!avx || sigaction(SIGSEGV, &sa, 0) || sigaction(SIGBUS, &sa, 0) || sigaction(SIGILL, &sa, 0)) {
    printf("REFUSED: no AVX, or no handler\n");
    return 2;
  }
  for (int z = 0; z < 2; z++) {
    if (z && !zmm) { printf("SKIP vzeroall_z: this processor or OS has no AVX-512 state, so registers 16 to 31 and bits 511:256 are not read here\n"); break; }
    for (int s = 0; s < 2; s++, n++) {
      int r = vector_row(z, s, z ? (plant ? zl_vzeroall_z_p : zl_vzeroall_z) : (plant ? zl_vzeroall_y_p : zl_vzeroall_y));
      if (r == 2) return 2;
      diff += r;
    }
  }
  static const uint64_t RCX[] = {0x80000000ull, 0xFFFFFFFF80000000ull, 2, 0xFFFFFFFF00000002ull, 0x40000000ull, 0xFFFFFFFFFFFFFFFFull};
  for (unsigned i = 0; i < sizeof RCX / sizeof RCX[0]; i++, n++) diff += fault_row(RCX[i], plant ? zl_xgetbv_p : zl_xgetbv, plant ? zl_xgetbv_p_at : zl_xgetbv_at);
  printf("rows %d disagreements %d%s\n", n, diff, plant ? " (plant: every row must DIFF)" : "");
  return diff ? 1 : 0;
}
