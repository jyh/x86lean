/* hwprobe/t2_probe.c — D637, T2 of system mode: RDTSC, RDTSCP, CPUID, RDRAND, RDSEED and XGETBV on silicon, at ring 3.
   The question is the FRAME, never the value: which registers change and at what width, that a 32-bit result zeroes bits 63:32,
   what happens to the flags, and for RDRAND and RDSEED that CF = 0 comes with a destination of 0. x86isa refuses RDTSCP, RDSEED
   and XGETBV, and its RDRAND writes RSI whatever the operand is, so for those this probe is the referee.
   Every register but RSP is loaded with ones above bit 32 and every status flag is set, so a NOP in an instruction's place
   (--plant) reds every row. XGETBV takes RCX = FFFFFFFF00000000H: ECX is 0, and the upper half must be ignored.
   ⛔ No drawn value is compared or printed. A processor without a feature prints UNREAD for its rows, which the workflow reds.
   Exit 0: every row agrees. 1: a row disagrees. 2: the harness is unusable. `--cpuid` prints the processor line.
   NOT READ: CF = 0 unless a run draws it (the last line says how often it was seen); CR4.TSD = 1, CPUID faulting, XGETBV of
   ECX = 1; ring 0. */
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#ifdef __APPLE__
#define SYM(n) "_" #n
#else
#define SYM(n) #n
#endif

enum { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15, FL, N };
static const char *nm[N] = {"rax","rcx","rdx","rbx","rsp","rbp","rsi","rdi","r8","r9","r10","r11","r12","r13","r14","r15","flags"};
#define SEVEN 0xCD5ull /* CF PF AF ZF SF DF OF */

/* void f(const uint64_t in[16], uint64_t out[17]): every register but RSP from `in`, the seven flags set, the instruction, then
   everything into `out`. The stack holds the out pointer; PUSHFQ comes first, so no store can move a flag before it is read. */
#define ROW(n, op) __asm__(".text\n.p2align 4\n.globl " SYM(n) "\n" SYM(n) ":\n" \
  "  pushq %rbx\n  pushq %rbp\n  pushq %r12\n  pushq %r13\n  pushq %r14\n  pushq %r15\n  pushq %rsi\n  pushq $0xED7\n  popfq\n" \
  "  movq 0(%rdi), %rax\n  movq 8(%rdi), %rcx\n  movq 16(%rdi), %rdx\n  movq 24(%rdi), %rbx\n  movq 40(%rdi), %rbp\n" \
  "  movq 48(%rdi), %rsi\n  movq 64(%rdi), %r8\n  movq 72(%rdi), %r9\n  movq 80(%rdi), %r10\n  movq 88(%rdi), %r11\n" \
  "  movq 96(%rdi), %r12\n  movq 104(%rdi), %r13\n  movq 112(%rdi), %r14\n  movq 120(%rdi), %r15\n  movq 56(%rdi), %rdi\n" \
  "  " op "\n  pushfq\n  pushq %rax\n  movq 16(%rsp), %rax\n" \
  "  movq %rcx, 8(%rax)\n  movq %rdx, 16(%rax)\n  movq %rbx, 24(%rax)\n  movq %rbp, 40(%rax)\n  movq %rsi, 48(%rax)\n" \
  "  movq %rdi, 56(%rax)\n  movq %r8, 64(%rax)\n  movq %r9, 72(%rax)\n  movq %r10, 80(%rax)\n  movq %r11, 88(%rax)\n" \
  "  movq %r12, 96(%rax)\n  movq %r13, 104(%rax)\n  movq %r14, 112(%rax)\n  movq %r15, 120(%rax)\n" \
  "  popq %rcx\n  movq %rcx, 0(%rax)\n  popq %rcx\n  movq %rcx, 128(%rax)\n  addq $8, %rsp\n  cld\n" \
  "  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbp\n  popq %rbx\n  ret\n"); \
  extern void n(const uint64_t *, uint64_t *)
ROW(t2_rdtsc, "rdtsc");
ROW(t2_rdtscp, "rdtscp");
ROW(t2_cpuid, "cpuid");
ROW(t2_xgetbv, ".byte 0x0f, 0x01, 0xd0");
ROW(t2_rdrand_w, ".byte 0x66, 0x0f, 0xc7, 0xf0");       /* rdrandw %ax */
ROW(t2_rdrand_d, ".byte 0x41, 0x0f, 0xc7, 0xf1");       /* rdrandl %r9d */
ROW(t2_rdrand_q, ".byte 0x48, 0x0f, 0xc7, 0xf3");       /* rdrandq %rbx */
ROW(t2_rdseed_w, ".byte 0x66, 0x0f, 0xc7, 0xf8");       /* rdseedw %ax */
ROW(t2_rdseed_d, ".byte 0x41, 0x0f, 0xc7, 0xf9");       /* rdseedl %r9d */
ROW(t2_rdseed_q, ".byte 0x48, 0x0f, 0xc7, 0xfb");       /* rdseedq %rbx */
ROW(t2_nop, "nop");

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

/* a drawn part: register, width in bits; `rnd` = the RDRAND family, whose flags and CF rule are its own */
struct row { const char *name; void (*f)(const uint64_t *, uint64_t *); int feat; uint64_t rax, rcx; int reg[4], w, rnd; };
#define ONES 0xFFFFFFFFFFFFFFFFull
#define HI 0xFFFFFFFF00000000ull

static int seen_cf0, seen_cf1;
static int check(const struct row *r, void (*f)(const uint64_t *, uint64_t *), int print) {
  uint64_t in[16], out[N], want_kept;
  int bad = 0;
  for (int i = 0; i < 16; i++) in[i] = ONES ^ ((uint64_t)i << 4);
  in[RAX] = r->rax; in[RCX] = r->rcx;
  memset(out, 0, sizeof out);
  f(in, out);
  for (int i = 0; i < 16; i++) {
    if (i == RSP) continue;
    int drawn = 0;
    for (int k = 0; k < 4; k++) if (r->reg[k] == i) drawn = 1;
    uint64_t mask = !drawn ? ONES : r->w == 16 ? ~0xFFFFull : r->w == 32 ? HI : 0; /* the bits that are not drawn */
    want_kept = !drawn || r->w == 16 ? in[i] & mask : 0;                          /* a 32-bit write zeroes the rest */
    if ((out[i] & mask) != want_kept) { bad++; if (print) printf("  %s: bits outside the draw are %016llx, want %016llx\n", nm[i], (unsigned long long)(out[i] & mask), (unsigned long long)want_kept); }
  }
  uint64_t fl = out[FL] & SEVEN, want = r->rnd ? 0x400 | (out[FL] & 1) : SEVEN;
  if (fl != want) { bad++; if (print) printf("  flags %03llx, want %03llx\n", (unsigned long long)fl, (unsigned long long)want); }
  if (r->rnd && f != t2_nop) {
    uint64_t v = out[r->reg[0]] & (r->w == 16 ? 0xFFFF : r->w == 32 ? 0xFFFFFFFFull : ONES);
    if (out[FL] & 1) seen_cf1++; else { seen_cf0++; if (v) { bad++; if (print) printf("  CF = 0 beside a value that is not 0\n"); } }
  }
  return bad;
}

int main(int argc, char **argv) {
  int plant = argc > 1 && !strcmp(argv[1], "--plant"), n = 0, diff = 0, unread = 0;
  unsigned a, b, c, d, c1 = 0, b7 = 0, d81 = 0;
  cpu_line();
  if (argc > 1 && !strcmp(argv[1], "--cpuid")) return 0;
  if (__get_cpuid(1, &a, &b, &c, &d)) c1 = c;
  if (__get_cpuid_count(7, 0, &a, &b, &c, &d)) b7 = b;
  if (__get_cpuid(0x80000001u, &a, &b, &c, &d)) d81 = d;
  int rdr = c1 >> 30 & 1, xsv = c1 >> 27 & 1, rds = b7 >> 18 & 1, tscp = d81 >> 27 & 1;
  const struct row T[] = {
    {"rdtsc", t2_rdtsc, 1, ONES, ONES, {RAX, RDX, -1, -1}, 32, 0},
    {"rdtscp", t2_rdtscp, tscp, ONES, ONES, {RAX, RDX, RCX, -1}, 32, 0},
    {"cpuid_leaf0", t2_cpuid, 1, HI | 0, ONES, {RAX, RBX, RCX, RDX}, 32, 0},
    {"cpuid_leaf7", t2_cpuid, 1, HI | 7, HI | 0, {RAX, RBX, RCX, RDX}, 32, 0},
    {"cpuid_unknown", t2_cpuid, 1, ONES, ONES, {RAX, RBX, RCX, RDX}, 32, 0},
    {"xgetbv_ecx0", t2_xgetbv, xsv, ONES, HI, {RAX, RDX, -1, -1}, 32, 0},
    {"rdrand_w", t2_rdrand_w, rdr, ONES, ONES, {RAX, -1, -1, -1}, 16, 1},
    {"rdrand_d", t2_rdrand_d, rdr, ONES, ONES, {R9, -1, -1, -1}, 32, 1},
    {"rdrand_q", t2_rdrand_q, rdr, ONES, ONES, {RBX, -1, -1, -1}, 64, 1},
    {"rdseed_w", t2_rdseed_w, rds, ONES, ONES, {RAX, -1, -1, -1}, 16, 1},
    {"rdseed_d", t2_rdseed_d, rds, ONES, ONES, {R9, -1, -1, -1}, 32, 1},
    {"rdseed_q", t2_rdseed_q, rds, ONES, ONES, {RBX, -1, -1, -1}, 64, 1}};
  for (unsigned i = 0; i < sizeof T / sizeof T[0]; i++) {
    if (!T[i].feat) { printf("UNREAD %-14s the processor does not have it\n", T[i].name); unread++; continue; }
    int bad = check(&T[i], plant ? t2_nop : T[i].f, 1);
    printf("%s %s\n", bad ? "DIFF" : "OK  ", T[i].name);
    n++; diff += !!bad;
  }
  /* RDSEED in a tight loop, to draw CF = 0 if the part ever says it: every pass is checked, none is a row */
  int loops = 0, badl = 0;
  if (!plant && rds) for (; loops < 200000; loops++) badl += !!check(&T[11], T[11].f, 0);
  printf("t2-probe: %d rows, %d agree, %d DIFF, %d UNREAD; %d more rdseedq, %d wrong; over the rdrand and rdseed rows and those: CF = 0 %d times, CF = 1 %d%s\n",
         n, n - diff, diff, unread, loops, badl, seen_cf0, seen_cf1, plant ? " (plant: every row must DIFF)" : "");
  return diff || badl ? 1 : unread ? 2 : 0;
}
