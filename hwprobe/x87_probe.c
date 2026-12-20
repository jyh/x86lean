/* hwprobe/x87_probe.c — D640 (row 309, O4): the x86-64 hardware referee for x87 X1 and X2
   (moves, constants, exchanges and control words) plus Q1-Q9 probes.

   Each row seeds a 16-byte-aligned 512-byte FXSAVE64 image from a clean `fninit; fxsave64`
   (preserving MXCSR = 0x1F80 and MXCSR_MASK), loads FCW, FSW (with TOP), abridged FTW (physical
   order) and ST(0)..ST(7) (stack order) via `fxrstor64`, loads RAX, arithmetic RFLAGS and the
   64-byte memory buffer, executes the function in `x87_ops.S`, captures the post-state via
   `fxsave64` and `fnstenv` (plus two `fstpt` reads for Q7), and cleans up with `fninit`.

   Every row runs under a SIGFPE/SIGSEGV/SIGBUS handler (`sigaction` + `sigsetjmp`/`siglongjmp`)
   that cleans up (`fninit` + restore MXCSR) on fault.

   Exits: 0 on 0 disagreements; 1 on any disagreement; 2 on refusal (bad op bytes, missing CPUID
   feature, handler install failure, or 0 rows); 4 off x86-64. */
#include <setjmp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if !defined(__x86_64__)
int main(void) {
  puts("REFUSED: not x86-64");
  return 4;
}
#else
#include <cpuid.h>

struct x87io {
  unsigned char in_fx[512];   /* offset    0 */
  unsigned char out_fx[512];  /* offset  512 */
  unsigned char env[28];      /* offset 1024 */
  unsigned char pad0[4];      /* offset 1052 */
  unsigned char q7_st[2][10]; /* offset 1056 */
  unsigned char pad1[4];      /* offset 1076 */
  uint64_t f_in;              /* offset 1080 */
  uint64_t f_out;             /* offset 1088 */
  uint64_t rax_in;            /* offset 1096 */
  uint64_t rax_out;           /* offset 1104 */
  uint64_t off;               /* offset 1112 */
  unsigned char mem[64];      /* offset 1120 */
} __attribute__((aligned(64)));

_Static_assert(offsetof(struct x87io, in_fx) == 0, "in_fx offset");
_Static_assert(offsetof(struct x87io, out_fx) == 512, "out_fx offset");
_Static_assert(offsetof(struct x87io, env) == 1024, "env offset");
_Static_assert(offsetof(struct x87io, q7_st) == 1056, "q7_st offset");
_Static_assert(offsetof(struct x87io, f_in) == 1080, "f_in offset");
_Static_assert(offsetof(struct x87io, f_out) == 1088, "f_out offset");
_Static_assert(offsetof(struct x87io, rax_in) == 1096, "rax_in offset");
_Static_assert(offsetof(struct x87io, rax_out) == 1104, "rax_out offset");
_Static_assert(offsetof(struct x87io, off) == 1112, "off offset");
_Static_assert(offsetof(struct x87io, mem) == 1120, "mem offset");

typedef void (*x87fn)(struct x87io *);

struct x87row {
  const char *name;
  x87fn fn;
  uint16_t fcw;
  uint16_t fsw;
  uint8_t ftw_byte;
  uint64_t st_sig[8];
  uint16_t st_exp[8];
  unsigned flags;
  uint64_t rax;
  unsigned char mem[64];
  unsigned off;
  uint16_t wfcw;
  uint16_t wfsw;
  uint16_t fsw_mask;
  uint8_t wftw;
  uint64_t wst_sig[8];
  uint16_t wst_exp[8];
  uint64_t wrax;
  unsigned char wmem[64];
  uint64_t mem_mask;
  unsigned char wenv12[12];
  int check_env;
  uint64_t wq7_sig[2];
  uint16_t wq7_exp[2];
  int check_q7;
  int want_fault;
  const char *note;
};

struct x87op {
  const char *name;
  const unsigned char *at;
  unsigned len;
  unsigned char bytes[8];
};

#include "x87_rows.h"

#define ARITH 0x8d5u

static sigjmp_buf jb;
static void on_fault(int sig) { siglongjmp(jb, sig); }

static int install_handlers(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_fault;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGFPE, &sa, 0) != 0 || sigaction(SIGSEGV, &sa, 0) != 0 || sigaction(SIGBUS, &sa, 0) != 0) {
    printf("REFUSED: cannot install SIGFPE/SIGSEGV/SIGBUS handlers\n");
    return 2;
  }
  return 0;
}

static int features(void) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  if (!__get_cpuid(1, &a, &b, &c, &d)) {
    printf("REFUSED: CPUID leaf 1 unavailable\n");
    return 2;
  }
  int fpu = (d >> 0) & 1, cmov = (d >> 15) & 1, mmx = (d >> 23) & 1, fxsr = (d >> 24) & 1;
  printf("cpuid.01.edx %08x  FPU=%d CMOV=%d MMX=%d FXSR=%d\n", d, fpu, cmov, mmx, fxsr);
  if (!(fpu && cmov && mmx && fxsr)) {
    printf("REFUSED: processor lacks FPU, CMOV, MMX or FXSR\n");
    return 2;
  }
  return 0;
}

static int check_ops(void) {
  int bad = 0;
  for (size_t i = 0; i < sizeof X87OPS / sizeof X87OPS[0]; i++) {
    if (memcmp(X87OPS[i].at, X87OPS[i].bytes, X87OPS[i].len) != 0) {
      printf("REFUSED %s: the bytes at its _at label are not the declared instruction\n", X87OPS[i].name);
      bad = 1;
    }
  }
  return bad;
}

static uint16_t rd16(const unsigned char *p) { uint16_t v; memcpy(&v, p, 2); return v; }
static uint32_t rd32(const unsigned char *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static uint64_t rd64(const unsigned char *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static void wr16(unsigned char *p, uint16_t v) { memcpy(p, &v, 2); }
static void wr64(unsigned char *p, uint64_t v) { memcpy(p, &v, 8); }

static const char *signame(int s) {
  if (s == SIGFPE) return "SIGFPE";
  if (s == SIGSEGV) return "SIGSEGV";
  if (s == SIGBUS) return "SIGBUS";
  return "SIG?";
}

static unsigned cc_bits(uint16_t fsw) {
  return (((fsw >> 14) & 1u) << 3) | (((fsw >> 10) & 1u) << 2) | (((fsw >> 9) & 1u) << 1) | ((fsw >> 8) & 1u);
}

int main(int argc, char **argv) {
  size_t n = sizeof X87ROWS / sizeof X87ROWS[0], bad = 0, nfault = 0;
  int fe = features();
  if (fe) return fe;
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) return 0;
  if (n == 0 || check_ops() || install_handlers()) return 2;

  unsigned mx0 = 0;
  __attribute__((aligned(16))) unsigned char base_fx[512];
  memset(base_fx, 0, sizeof base_fx);
  __asm__ volatile("stmxcsr %0\n\tfninit\n\tfxsave64 %1" : "=m"(mx0), "=m"(base_fx) : : "memory");
  /* Force MXCSR inside base_fx to 0x1F80 so every row starts with all SSE exceptions masked. */
  uint32_t mx_clean = 0x1F80u;
  memcpy(base_fx + 24, &mx_clean, 4);

  for (size_t i = 0; i < n; i++) {
    const struct x87row *r = &X87ROWS[i];
    static struct x87io io;
    memset(&io, 0, sizeof io);
    memcpy(io.in_fx, base_fx, 512);
    wr16(io.in_fx + 0, r->fcw);
    wr16(io.in_fx + 2, r->fsw);
    io.in_fx[4] = r->ftw_byte;
    io.in_fx[5] = 0;
    for (int s = 0; s < 8; s++) {
      wr64(io.in_fx + 32 + 16 * s, r->st_sig[s]);
      wr16(io.in_fx + 32 + 16 * s + 8, r->st_exp[s]);
      memset(io.in_fx + 32 + 16 * s + 10, 0, 6);
    }
    memset(io.env, 0xA5, sizeof io.env);
    io.f_in = r->flags;
    io.rax_in = r->rax;
    io.off = r->off;
    memcpy(io.mem, r->mem, 64);

    volatile int sig = sigsetjmp(jb, 1);
    if (sig == 0) {
      r->fn(&io);
    } else {
      __asm__ volatile("fninit\n\tldmxcsr %0" : : "m"(mx0) : "memory");
    }

    int faulted = sig != 0;
    if (faulted) nfault++;
    int ok = 0;

    if (r->want_fault) {
      int mem_ok = memcmp(io.mem, r->mem, 64) == 0;
      ok = (sig == SIGFPE) && mem_ok;
      printf("%s %-26s [%s] %s%s (want SIGFPE)\n", ok ? "ok  " : "DIFF", r->name, r->note,
             faulted ? signame(sig) : "RAN", mem_ok ? "" : " MEMORY-MODIFIED");
    } else if (faulted) {
      ok = 0;
      printf("DIFF %-26s [%s] FAULTED %s (want run)\n", r->name, r->note, signame(sig));
    } else {
      uint16_t g_fcw = rd16(io.out_fx + 0);
      uint16_t g_fsw = rd16(io.out_fx + 2);
      uint8_t g_ftw = io.out_fx[4];
      uint16_t g_fop = rd16(io.out_fx + 6);
      uint64_t g_fip = rd64(io.out_fx + 8);
      uint64_t g_fdp = rd64(io.out_fx + 16);
      uint32_t g_mx = rd32(io.out_fx + 24);

      int fcw_ok = (g_fcw == r->wfcw);
      int fsw_ok = ((g_fsw & r->fsw_mask) == (r->wfsw & r->fsw_mask));
      int ftw_ok = (g_ftw == r->wftw);
      int mx_ok = (g_mx == 0x1F80u);
      int rax_ok = (io.rax_out == r->wrax);
      int flg_ok = ((io.f_out & ARITH) == (r->flags & ARITH));

      int st_ok = 1;
      int bad_st = -1;
      for (int s = 0; s < 8; s++) {
        uint64_t gs = rd64(io.out_fx + 32 + 16 * s);
        uint16_t ge = rd16(io.out_fx + 32 + 16 * s + 8);
        if (gs != r->wst_sig[s] || ge != r->wst_exp[s]) {
          st_ok = 0;
          if (bad_st < 0) bad_st = s;
        }
      }

      int mem_ok = 1;
      int bad_mem = -1;
      for (int b = 0; b < 64; b++) {
        if (((r->mem_mask >> b) & 1ULL) && io.mem[b] != r->wmem[b]) {
          mem_ok = 0;
          if (bad_mem < 0) bad_mem = b;
        }
      }

      int env_ok = 1;
      if (r->check_env) {
        uint16_t e_cw = rd16(io.env + 0), w_ecw = rd16(r->wenv12 + 0);
        uint16_t e_cw_hi = rd16(io.env + 2), w_ecw_hi = rd16(r->wenv12 + 2);
        uint16_t e_sw = rd16(io.env + 4), w_esw = rd16(r->wenv12 + 4);
        uint16_t e_sw_hi = rd16(io.env + 6), w_esw_hi = rd16(r->wenv12 + 6);
        uint16_t e_tw = rd16(io.env + 8), w_etw = rd16(r->wenv12 + 8);
        uint16_t e_tw_hi = rd16(io.env + 10), w_etw_hi = rd16(r->wenv12 + 10);
        env_ok = (e_cw == w_ecw) && (e_cw_hi == w_ecw_hi) &&
                 ((e_sw & r->fsw_mask) == (w_esw & r->fsw_mask)) && (e_sw_hi == w_esw_hi) &&
                 (e_tw == w_etw) && (e_tw_hi == w_etw_hi);
      }

      int q7_ok = 1;
      if (r->check_q7) {
        for (int k = 0; k < 2; k++) {
          uint64_t qs = rd64(io.q7_st[k]);
          uint16_t qe = rd16(io.q7_st[k] + 8);
          if (qs != r->wq7_sig[k] || qe != r->wq7_exp[k]) q7_ok = 0;
        }
      }

      ok = fcw_ok && fsw_ok && ftw_ok && st_ok && mx_ok && rax_ok && flg_ok && mem_ok && env_ok && q7_ok;
      uint64_t st0_s = rd64(io.out_fx + 32);
      uint16_t st0_e = rd16(io.out_fx + 40);
      printf("%s %-26s [%s] fcw=%04x fsw=%04x(cc=%x) ftw=%02x st0=%04x:%016llx fop=%04x fip=%016llx fdp=%016llx",
             ok ? "ok  " : "DIFF", r->name, r->note, g_fcw, g_fsw, cc_bits(g_fsw), g_ftw,
             st0_e, (unsigned long long)st0_s, g_fop, (unsigned long long)g_fip, (unsigned long long)g_fdp);
      if (!fcw_ok) printf("  FCW want %04x", r->wfcw);
      if (!fsw_ok) printf("  FSW want %04x(m=%04x)", r->wfsw, r->fsw_mask);
      if (!ftw_ok) printf("  FTW want %02x", r->wftw);
      if (!st_ok) {
        printf("  ST(%d)=%04x:%016llx want %04x:%016llx", bad_st,
               rd16(io.out_fx + 32 + 16 * bad_st + 8),
               (unsigned long long)rd64(io.out_fx + 32 + 16 * bad_st),
               r->wst_exp[bad_st], (unsigned long long)r->wst_sig[bad_st]);
      }
      if (!mx_ok) printf("  MXCSR=%08x", g_mx);
      if (!rax_ok) printf("  RAX=%016llx want %016llx", (unsigned long long)io.rax_out, (unsigned long long)r->wrax);
      if (!flg_ok) printf("  FLG=%03x want %03x", (unsigned)(io.f_out & ARITH), r->flags & ARITH);
      if (!mem_ok) printf("  MEM[%d]=%02x want %02x", bad_mem, io.mem[bad_mem], r->wmem[bad_mem]);
      if (r->check_env) {
        printf("  ENV=%04x:%04x/%04x:%04x/%04x:%04x",
               rd16(io.env + 0), rd16(io.env + 2), rd16(io.env + 4), rd16(io.env + 6),
               rd16(io.env + 8), rd16(io.env + 10));
        if (!env_ok) {
          printf("(want %04x:%04x/%04x:%04x/%04x:%04x)",
                 rd16(r->wenv12 + 0), rd16(r->wenv12 + 2), rd16(r->wenv12 + 4), rd16(r->wenv12 + 6),
                 rd16(r->wenv12 + 8), rd16(r->wenv12 + 10));
        }
      }
      if (r->mem_mask != ~0ULL) {
        /* fnstenv: print bytes 0..11 and Fork-3 pointers bytes 12..27 */
        printf("  STENV0_11=%04x:%04x/%04x:%04x/%04x:%04x PTR12_27=",
               rd16(io.mem + r->off + 0), rd16(io.mem + r->off + 2),
               rd16(io.mem + r->off + 4), rd16(io.mem + r->off + 6),
               rd16(io.mem + r->off + 8), rd16(io.mem + r->off + 10));
        for (int b = 12; b < 28; b++) printf("%02x", io.mem[r->off + b]);
      }
      if (r->check_q7) {
        printf("  Q7_FSTPT st0=%04x:%016llx st1=%04x:%016llx",
               rd16(io.q7_st[0] + 8), (unsigned long long)rd64(io.q7_st[0]),
               rd16(io.q7_st[1] + 8), (unsigned long long)rd64(io.q7_st[1]));
        if (!q7_ok) {
          printf("(want %04x:%016llx %04x:%016llx)",
                 r->wq7_exp[0], (unsigned long long)r->wq7_sig[0],
                 r->wq7_exp[1], (unsigned long long)r->wq7_sig[1]);
        }
      }
      putchar('\n');
    }
    if (!ok) bad++;
  }
  printf("faulted %zu\n", nfault);
  printf("rows %zu disagreements %zu\n", n, bad);
  return bad ? 1 : 0;
}
#endif
