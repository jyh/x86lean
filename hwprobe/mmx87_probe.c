/* hwprobe/mmx87_probe.c — D402 §2.2: what an MMX STORE does to the x87 tag word and TOP, on silicon.
 *
 * The question. Vendored ACL2 x86isa (at the pin) applies `mmx-instruction-updates` (tag word := 0,
 * TOP := 0) on its two to-MMX moves and NOT on its two from-MMX moves (0F 7E, 0F 7F), while that
 * function's own documentation says it covers "all MMX instructions except EMMS". The model follows the
 * documented rule. The differential disagrees in exactly 564 places (D402 §4). This probe asks the
 * processor, which is the third source.
 *
 * Each row runs one instruction from a KNOWN x87 state and reads the tag word (FTW, full 16 bits) and
 * TOP (FSW bits 13:11) back with FNSTENV:
 *   P0  after FNINIT           FTW = 0xFFFF, TOP = 0
 *   P7  after FNINIT; FLD1      FTW = 0x3FFF, TOP = 7   (TOP and the tag word both differ from 0)
 * ⛔ FNSTENV DOES NOT REPORT THE INTERNAL TAG: it RECOMPUTES a full tag per register from its contents
 * (00 valid, 01 zero, 10 special, 11 empty). The first run of this probe judged `ftw == 0` and every
 * load control refused: a load read 0x5556 (mm0 "special", since `!mmx` sets its exponent to all ones;
 * the others "zero"). What the MMX rule fixes is EMPTY vs NOT EMPTY (the abridged tag), so every
 * judgement here is on the EMPTY MASK (bit i set when register i's field is 11) and on TOP.
 * A store reading is RULE when it reads (empty mask 0x00, TOP 0) and X86ISA when it reads the pre-state's
 * empty mask and TOP unchanged.
 *
 * CONTROLS, which must hold or the probe REFUSES (exit 2) and says nothing about the stores:
 *   a load (movd r32 -> mm) and movq mm -> mm, where both models agree: (0x0000, 0) from either state;
 *   a non-MMX add, which must leave the state unchanged;
 *   EMMS, whose tag word must read 0xFFFF (its TOP is not judged here; D410's `emms_j7` line judges it).
 * PLANT (-DPLANT): the load control's instruction becomes a NOP, so its control must fail and the run
 * must refuse. That is what shows the controls can fail.
 *
 * Exit: 0 with "VERDICT rule" or "VERDICT x86isa" when all eight store readings agree with one
 * hypothesis; 3 ("VERDICT mixed") otherwise; 2 when a control fails; 4 off x86-64.
 */
#include <stdio.h>
#include <stdint.h>
#include <string.h>

#if !defined(__x86_64__)
int main(void) { puts("REFUSED: not x86-64"); return 4; }
#else

typedef struct { uint16_t ftw, top; } X87;

static unsigned empty_mask(uint16_t ftw) {
  unsigned m = 0;
  for (int i = 0; i < 8; i++) if (((ftw >> (2 * i)) & 3) == 3) m |= 1u << i;
  return m;
}

static X87 decode(const unsigned char *env) {
  uint16_t fsw, ftw;
  memcpy(&fsw, env + 4, 2);
  memcpy(&ftw, env + 8, 2);
  X87 r = { ftw, (uint16_t)((fsw >> 11) & 7) };
  return r;
}

static uint64_t mem64 = 0x0123456789abcdefULL;

/* One row: set the pre-state, run INSN, read the environment, then EMMS so the next row starts clean. */
#define ROW(NAME, PRE, INSN)                                                       \
  static X87 NAME(void) {                                                          \
    unsigned char env[28];                                                         \
    uint64_t scratch = 0;                                                          \
    __asm__ volatile(PRE "\n\t" INSN "\n\tfnstenv %0\n\temms"                    \
                     : "=m"(env), "+m"(scratch), "+m"(mem64)                       \
                     : "r"((uint64_t)0x1122334455667788ULL)                        \
                     : "rax", "rcx", "mm0", "mm1", "mm3", "xmm0", "xmm1", "memory"); \
    return decode(env);                                                            \
  }

#define P0 "fninit"
#define P7 "fninit\n\tfld1"

/* The four store forms (the question). */
ROW(st_movd_r_p0, P0, "movd %%mm0, %%ecx")
ROW(st_movd_r_p7, P7, "movd %%mm0, %%ecx")
ROW(st_movq_r_p0, P0, "movq %%mm0, %%rax")
ROW(st_movq_r_p7, P7, "movq %%mm0, %%rax")
ROW(st_movd_m_p0, P0, "movd %%mm0, %1")
ROW(st_movd_m_p7, P7, "movd %%mm0, %1")
ROW(st_movq_m_p0, P0, "movq %%mm3, %2")
ROW(st_movq_m_p7, P7, "movq %%mm3, %2")

/* The controls. */
#ifdef PLANT
ROW(ld_movd_p0, P0, "nop")
ROW(ld_movd_p7, P7, "nop")
#else
ROW(ld_movd_p0, P0, "movd %%ecx, %%mm0")
ROW(ld_movd_p7, P7, "movd %%ecx, %%mm0")
#endif
ROW(mm_movq_p0, P0, "movq %%mm1, %%mm0")
ROW(mm_movq_p7, P7, "movq %%mm1, %%mm0")
ROW(nonmmx_p0, P0, "add %%ecx, %%eax")
ROW(nonmmx_p7, P7, "add %%ecx, %%eax")
ROW(emms_p0, P0, "emms")
ROW(emms_p7, P7, "emms")

/* D410: EMMS JUDGED, TOP included (the controls above judge only the tag word). From P7 (TOP 7, one register valid) the rule
   is: every tag empty AND TOP 0. (D410 §1 first predicted TOP KEPT, x86isa's rule; run 46404610508 read TOP 0 on both vendors.)
   Two plants: EMMS run as a touching MMX move (tags valid, TOP 0), and as FFREE ST(0), which empties every tag and KEEPS TOP 7,
   so only the TOP judgement can catch it. */
#if defined(PLANT_EMMS_TOUCH)
ROW(emms_j7, P7, "movq %%mm1, %%mm0")
#elif defined(PLANT_EMMS_TOPKEPT)
ROW(emms_j7, P7, "ffree %%st(0)")
#else
ROW(emms_j7, P7, "emms")
#endif
/* D411 prediction 3: two MMX instructions that write NO MMX register, PMOVMSKB (to a GPR) and MOVNTQ (to memory), each from P7.
   The model applies the touch to both (`mmovmskb_touches_x87`, `mmovntq_is_mmovqst`): every tag valid AND TOP 0. Reported
   beside the store verdict, like emms_j7. The plant runs a non-MMX add in both places, so both must read DIFF: the judgement
   can fail. */
#if defined(PLANT_D411_NOTOUCH)
ROW(pmovmskb_j7, P7, "add %%ecx, %%eax")
ROW(movntq_j7, P7, "add %%ecx, %%eax")
#else
ROW(pmovmskb_j7, P7, "pmovmskb %%mm1, %%ecx")
ROW(movntq_j7, P7, "movntq %%mm3, %2\n\tsfence")
#endif
/* D415 prediction 3 (f): PINSRW (writes %mm0, from a GPR) and PEXTRW (writes a GPR, like PMOVMSKB), each from P7. The model
   applies the touch to both (`mmpinsrw` through setMm, `mmpextrw` by `mmxTouch`): every tag valid AND TOP 0. The plant runs a
   non-MMX add in both places, so both must read DIFF. */
#if defined(PLANT_D415_NOTOUCH)
ROW(pinsrw_j7, P7, "add %%ecx, %%eax")
ROW(pextrw_j7, P7, "add %%ecx, %%eax")
#else
ROW(pinsrw_j7, P7, "pinsrw $1, %%ecx, %%mm0")
ROW(pextrw_j7, P7, "pextrw $1, %%mm1, %%ecx")
#endif
/* D436 §5 (o)/(p): MOVQ2DQ (READS %mm1, writes %xmm0) and MOVDQ2Q (writes %mm0 from %xmm1), each from P7. The model applies
   the touch to both (`mmovx`: `mmxTouch` for the read, `setMm` for the write): every tag valid AND TOP 0. The plant runs a
   non-MMX add in both places, so both must read DIFF. `xmm0` and `xmm1` are clobbers of every row for these two. */
#if defined(PLANT_D436_NOTOUCH)
ROW(movq2dq_j7, P7, "add %%ecx, %%eax")
ROW(movdq2q_j7, P7, "add %%ecx, %%eax")
#else
ROW(movq2dq_j7, P7, "movq2dq %%mm1, %%xmm0")
ROW(movdq2q_j7, P7, "movdq2q %%xmm1, %%mm0")
#endif

static const X87 PRE0 = { 0xFFFF, 0 }, PRE7 = { 0x3FFF, 7 }, ZERO = { 0x0000, 0 };

/* Equal in what the rule fixes: which registers are empty, and TOP. */
static int eq(X87 a, X87 b) { return empty_mask(a.ftw) == empty_mask(b.ftw) && a.top == b.top; }

static int control(const char *name, X87 got, X87 want, int judge_top) {
  int ok = empty_mask(got.ftw) == empty_mask(want.ftw) && (!judge_top || got.top == want.top);
  printf("%s %-12s ftw=%04x empty=%02x top=%u   want empty=%02x%s\n", ok ? "ok  " : "DIFF", name, got.ftw,
         empty_mask(got.ftw), got.top, empty_mask(want.ftw),
         judge_top ? (want.top ? " top=7" : " top=0") : " (top not judged)");
  return ok;
}

int main(int argc, char **argv) {
  if (argc > 1 && strcmp(argv[1], "--cpuid") == 0) {
    unsigned a, b, c, d;
    __asm__("cpuid" : "=a"(a), "=b"(b), "=c"(c), "=d"(d) : "a"(1), "c"(0));
    printf("cpuid.01h edx bit 23 (MMX) = %u\n", (d >> 23) & 1);
    return ((d >> 23) & 1) ? 0 : 2;
  }
  int ok = 1;
  ok &= control("ld_movd_p0", ld_movd_p0(), ZERO, 1);
  ok &= control("ld_movd_p7", ld_movd_p7(), ZERO, 1);
  ok &= control("mm_movq_p0", mm_movq_p0(), ZERO, 1);
  ok &= control("mm_movq_p7", mm_movq_p7(), ZERO, 1);
  ok &= control("nonmmx_p0", nonmmx_p0(), PRE0, 1);
  ok &= control("nonmmx_p7", nonmmx_p7(), PRE7, 1);
  ok &= control("emms_p0", emms_p0(), PRE0, 0);
  ok &= control("emms_p7", emms_p7(), PRE0, 0);
  if (!ok) { puts("REFUSED: a control failed, so no store reading is evidence"); return 2; }

  /* D410: reported beside the store verdict, never folded into it (the exit code stays the stores'). */
  static const X87 EMMS7 = { 0xFFFF, 0 };
  X87 e = emms_j7();
  printf("%s emms_j7 ftw=%04x empty=%02x top=%u   want empty=ff top=0 (D410)\n", eq(e, EMMS7) ? "RULE" : "DIFF", e.ftw,
         empty_mask(e.ftw), e.top);
  /* D411: reported the same way, judged against the touch (no register empty, TOP 0). */
  X87 pm = pmovmskb_j7(), nt = movntq_j7();
  printf("%s pmovmskb_j7 ftw=%04x empty=%02x top=%u   want empty=00 top=0 (D411)\n", eq(pm, ZERO) ? "RULE" : "DIFF",
         pm.ftw, empty_mask(pm.ftw), pm.top);
  printf("%s movntq_j7 ftw=%04x empty=%02x top=%u   want empty=00 top=0 (D411)\n", eq(nt, ZERO) ? "RULE" : "DIFF",
         nt.ftw, empty_mask(nt.ftw), nt.top);
  /* D415: the same judgement for PINSRW and PEXTRW at %mm. */
  X87 pi = pinsrw_j7(), px = pextrw_j7();
  printf("%s pinsrw_j7 ftw=%04x empty=%02x top=%u   want empty=00 top=0 (D415)\n", eq(pi, ZERO) ? "RULE" : "DIFF",
         pi.ftw, empty_mask(pi.ftw), pi.top);
  printf("%s pextrw_j7 ftw=%04x empty=%02x top=%u   want empty=00 top=0 (D415)\n", eq(px, ZERO) ? "RULE" : "DIFF",
         px.ftw, empty_mask(px.ftw), px.top);
  /* D436: the same judgement for MOVQ2DQ and MOVDQ2Q. */
  X87 q2 = movq2dq_j7(), d2 = movdq2q_j7();
  printf("%s movq2dq_j7 ftw=%04x empty=%02x top=%u   want empty=00 top=0 (D436)\n", eq(q2, ZERO) ? "RULE" : "DIFF",
         q2.ftw, empty_mask(q2.ftw), q2.top);
  printf("%s movdq2q_j7 ftw=%04x empty=%02x top=%u   want empty=00 top=0 (D436)\n", eq(d2, ZERO) ? "RULE" : "DIFF",
         d2.ftw, empty_mask(d2.ftw), d2.top);

  struct { const char *name; X87 (*f)(void); X87 pre; } st[] = {
    { "st_movd_r_p0", st_movd_r_p0, PRE0 }, { "st_movd_r_p7", st_movd_r_p7, PRE7 },
    { "st_movq_r_p0", st_movq_r_p0, PRE0 }, { "st_movq_r_p7", st_movq_r_p7, PRE7 },
    { "st_movd_m_p0", st_movd_m_p0, PRE0 }, { "st_movd_m_p7", st_movd_m_p7, PRE7 },
    { "st_movq_m_p0", st_movq_m_p0, PRE0 }, { "st_movq_m_p7", st_movq_m_p7, PRE7 },
  };
  int rule = 0, x86isa = 0, n = (int)(sizeof st / sizeof st[0]);
  for (int i = 0; i < n; i++) {
    X87 g = st[i].f();
    const char *cls = eq(g, ZERO) ? "RULE" : eq(g, st[i].pre) ? "X86ISA" : "NEITHER";
    rule += eq(g, ZERO); x86isa += eq(g, st[i].pre);
    printf("STORE %-12s ftw=%04x empty=%02x top=%u   pre empty=%02x top=%u   %s\n", st[i].name, g.ftw,
           empty_mask(g.ftw), g.top, empty_mask(st[i].pre.ftw), st[i].pre.top, cls);
  }
  if (rule == n) { printf("VERDICT rule (%d of %d store readings: no register empty, TOP 0)\n", rule, n); return 0; }
  if (x86isa == n) { printf("VERDICT x86isa (%d of %d store readings: x87 state unchanged)\n", x86isa, n); return 0; }
  printf("VERDICT mixed (rule %d, x86isa %d, of %d)\n", rule, x86isa, n);
  return 3;
}
#endif
