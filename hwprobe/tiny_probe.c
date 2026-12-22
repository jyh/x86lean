/* hwprobe/tiny_probe.c -- set CT (row 394, D628): does a processor trap on a TINY result with MXCSR.UM clear, exact or not? The rows, their expected
   answers and seven wrong rules are mk_tiny_rows.py's (28 rows, sealed before any was run). x86isa does not trap on an unmasked exception, so a processor
   is the only referee of these.
   Each row is run ONCE; the rule and every wrong rule are then judged on that one reading. A wrong rule must disagree on exactly the rows that the
   generator computed for it, and a NOP in the instruction's place must disagree on every row but the two that it can not touch.
   A trap agrees if the signal is SIGFPE, it arrived AT the instruction, and XMM0 in the signal's context is what it was. MXCSR and si_code at the trap
   are printed and NOT compared: they are a reading. A row that runs agrees on all 512 (tier 2) or 128 (tier 1) bits of register 0 and on MXCSR.
   Tier 1 wants FMA3. Tier 2 wants AVX512F, AVX512DQ and their state; without them its six rows print UNREAD and no control counts them.
   Exit 0: every row read agrees and every control is exact. 1: a row disagrees. 2: unusable. 3: refused by CPUID. 4: a control is not exact. */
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

struct io { uint8_t a[64], b[64], c[64]; uint64_t k1; uint32_t mx, mxo; uint8_t out[64]; }; /* 0 64 128 192 200 204 208 */
typedef void (*fn)(struct io *);
#define FUN(n, load, op, store) \
  extern void n(struct io *); extern const uint8_t n##_at[]; \
  __asm__(".text\n.p2align 4\n.globl " SYM(n) "\n" SYM(n) ":\n  subq $8, %rsp\n  stmxcsr (%rsp)\n" load "  ldmxcsr 200(%rdi)\n" \
          ".globl " SYM(n##_at) "\n" SYM(n##_at) ":\n  " op "\n  stmxcsr 204(%rdi)\n" store "  ldmxcsr (%rsp)\n  addq $8, %rsp\n  ret\n")
#define FN1(n, op) FUN(n, "  movups (%rdi), %xmm0\n  movups 64(%rdi), %xmm1\n  movups 128(%rdi), %xmm2\n", op, "  movups %xmm0, 208(%rdi)\n")
#define FN2(n, op) FUN(n, "  kmovw 192(%rdi), %k1\n  vmovups (%rdi), %zmm0\n  vmovups 64(%rdi), %zmm1\n  vmovups 128(%rdi), %zmm2\n", op, \
                       "  vmovups %zmm0, 208(%rdi)\n  vzeroupper\n")
struct op { const char *name; fn f; const uint8_t *at; int tier; unsigned len; uint8_t bytes[8]; };
struct want { int trap; uint64_t res; uint32_t mx; };
struct row { const char *name; int op; uint64_t a, b, c; int k; uint32_t mx; struct want w; int blind; unsigned red; struct want p[7]; };
#include "tiny_rows.h"
#define NROWS (sizeof ROWS / sizeof ROWS[0])
#define NPLANTS (sizeof PLANTS / sizeof PLANTS[0])

struct got { int read, trap, sig, code, at; uint8_t out[64]; uint32_t mx; };
static sigjmp_buf jb;
static struct got here;
static const uint8_t *volatile want_ip;

static void on_trap(int sig, siginfo_t *si, void *ctx) {
  ucontext_t *uc = (ucontext_t *)ctx;
  here.sig = sig; here.code = si->si_code;
#ifdef __APPLE__
  here.at = (const uint8_t *)uc->uc_mcontext->__ss.__rip == want_ip;
  memcpy(here.out, &uc->uc_mcontext->__fs.__fpu_xmm0, 16); here.mx = uc->uc_mcontext->__fs.__fpu_mxcsr;
#else
  here.at = (const uint8_t *)uc->uc_mcontext.gregs[REG_RIP] == want_ip;
  memcpy(here.out, &uc->uc_mcontext.fpregs->_xmm[0], 16); here.mx = uc->uc_mcontext.fpregs->mxcsr;
#endif
  siglongjmp(jb, 1);
}

static int tier2;

static void read_row(const struct row *r, fn f, const uint8_t *at, struct got *g) {
  static struct io io;
  uint32_t mx0;
  __asm__ volatile("stmxcsr %0" : "=m"(mx0));
  memset(&io, 0, sizeof io); memset(&here, 0, sizeof here);
  memcpy(io.a, &r->a, 8); memcpy(io.b, &r->b, 8); memcpy(io.c, &r->c, 8);
  io.k1 = (uint64_t)r->k; io.mx = r->mx; want_ip = at;
  if (sigsetjmp(jb, 1) == 0) { f(&io); memcpy(here.out, io.out, 64); here.mx = io.mxo; }
  else { here.trap = 1; __asm__ volatile("ldmxcsr %0" : : "m"(mx0)); }
  here.read = 1; *g = here;
}

static int agrees(const struct row *r, const struct want *w, const struct got *g) {
  uint8_t x[64] = {0};
  memcpy(x, w->trap ? &r->a : &w->res, 8);
  if (w->trap != g->trap) return 0;
  if (w->trap) return g->sig == SIGFPE && g->at && memcmp(x, g->out, 16) == 0; /* the context holds XMM0, not the rest of ZMM0 */
  return g->mx == w->mx && memcmp(x, g->out, OPS[r->op].tier == 2 ? 64 : 16) == 0;
}

static int features(void) {
  unsigned a, b, c, d, b7 = 0, xlo = 0, xhi;
  char brand[49] = {0};
  if (!__get_cpuid(1, &a, &b, &c, &d)) { printf("REFUSED: no CPUID leaf 1\n"); return 2; }
  int fma = c >> 12 & 1, os = c >> 27 & 1;
  if (os) __asm__ volatile("xgetbv" : "=a"(xlo), "=d"(xhi) : "c"(0));
  if (__get_cpuid_max(0, 0) >= 7) { __cpuid_count(7, 0, a, b, c, d); b7 = b; }
  for (unsigned i = 0; i < 3; i++) if (__get_cpuid(0x80000002u + i, &a, &b, &c, &d)) { unsigned v[4] = {a, b, c, d}; memcpy(brand + 16 * i, v, 16); }
  tier2 = (b7 >> 16 & 1) && (b7 >> 17 & 1) && (xlo & 0xe6u) == 0xe6u;
  printf("processor: %s  FMA3=%d AVX512F=%d AVX512DQ=%d xcr0 %x\n", brand, fma, b7 >> 16 & 1, b7 >> 17 & 1, xlo);
  if (!fma || (xlo & 6u) != 6u) { printf("REFUSED: this processor lacks FMA3 or its state\n"); return 3; }
  return 0;
}

int main(int argc, char **argv) {
  int fe = features();
  if (fe || (argc > 1 && strcmp(argv[1], "--cpuid") == 0)) return fe;
  struct sigaction sa;
  memset(&sa, 0, sizeof sa); sa.sa_sigaction = on_trap; sa.sa_flags = SA_SIGINFO; sigemptyset(&sa.sa_mask);
  if (sigaction(SIGFPE, &sa, 0) || sigaction(SIGILL, &sa, 0)) { printf("REFUSED: no signal handler\n"); return 2; }
  for (size_t i = 0; i < sizeof OPS / sizeof OPS[0]; i++)
    if (memcmp(OPS[i].at, OPS[i].bytes, OPS[i].len) != 0) { printf("REFUSED %s: not the declared bytes\n", OPS[i].name); return 2; }
  static struct got g[NROWS], n[NROWS];
  size_t nread = 0, bad = 0, wrong = 0;
  for (size_t i = 0; i < NROWS; i++) {
    const struct row *r = &ROWS[i]; const struct op *o = &OPS[r->op];
    if (o->tier == 2 && !tier2) { printf("UNREAD %s\n", r->name); continue; }
    read_row(r, o->f, o->at, &g[i]);
    read_row(r, o->tier == 2 ? ct_nop2 : ct_nop1, o->tier == 2 ? ct_nop2_at : ct_nop1_at, &n[i]);
    nread++;
    int ok = agrees(r, &r->w, &g[i]); bad += !ok;
    uint64_t v; memcpy(&v, g[i].out, 8);
    printf("%s %-28s mxcsr in %04x  ", ok ? "OK  " : "DIFF", r->name, r->mx);
    if (g[i].trap) printf("TRAPPED signal %d code %d %s, register 0 %llx, mxcsr there %04x", g[i].sig, g[i].code, g[i].at ? "at the instruction" : "ELSEWHERE", (unsigned long long)v, g[i].mx);
    else printf("ran: %llx, mxcsr %04x", (unsigned long long)v, g[i].mx);
    if (r->w.trap) printf("  (want a trap)\n"); else printf("  (want %llx, %04x)\n", (unsigned long long)r->w.res, r->w.mx);
  }
  for (size_t p = 0; p <= NPLANTS; p++) { /* the last one is the NOP */
    size_t red = 0, off = 0, due = 0;
    for (size_t i = 0; i < NROWS; i++) if (g[i].read) {
      const struct row *r = &ROWS[i];
      int is = p < NPLANTS ? !agrees(r, &r->p[p], &g[i]) : !agrees(r, &r->w, &n[i]), must = p < NPLANTS ? (int)(r->red >> p & 1) : !r->blind;
      red += is; due += must; off += is != must;
    }
    wrong += off != 0;
    printf("%s control %-22s reds %zu, must red %zu, of them wrong %zu\n", off ? "FAIL" : "ok  ", p < NPLANTS ? PLANTS[p] : "a NOP", red, due, off);
  }
  printf("rows %zu read %zu disagreements %zu; controls %zu not exact %zu\n", NROWS, nread, bad, NPLANTS + 1, wrong);
  return bad ? 1 : wrong ? 4 : 0;
}
