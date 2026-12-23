#!/usr/bin/env python3
"""hwprobe/mk_x87_rows.py — D640 (row 309, O4): x87 X1 and X2 (moves, constants, exchanges and control words)
plus Q1-Q9 hardware probes, with expectations DERIVED HERE by two independent derivations.

THE FORMS (Intel SDM 325462-093US, September 2026, sha256/16 a4a62e6a7ba11a76):
  X1: fld st(0..7), flds m32fp, fldl m64fp, fldt m80fp, filds m16int, fildl m32int, fildll m64int,
      fld1, fldz, fldl2t, fldl2e, fldpi, fldlg2, fldln2,
      fstp st(0..7), fstpt m80fp, fxch st(0..7), fabs, fchs,
      fcmov{b,e,be,u,nb,ne,nbe,nu} st(0..7)
  X2: fldcw m2byte, fnstcw m2byte, fnstsw %ax, fnstsw m2byte, fxam,
      fnstenv m28byte, fldenv m28byte, fwait, fnclex, fninit
  Composites for Q2, Q7, Q9 and unmasked exception delivery:
      x87_q2_fstp_fxam, x87_q2_fninit_fxam,
      x87_q7_movq_ld_mm0, x87_q7_movd_ld_mm0, x87_q7_movq_st_mm0, x87_q7_emms,
      x87_q9_fldl_wait, x87_q9_flds_wait, x87_fldcw_wait, x87_fldenv_wait

THE TWO DERIVATIONS:
  - `rule`: physical-register state machine (R[0..7], nonempty[0..7], TOP), integer bit-shift
    conversions, and 280-bit integer fixed-point series (Machin for pi, artanh(1/3) and artanh(1/9)
    for ln 2 and ln 10).
  - `textbook`: stack-order state machine (ST[0..7] rotated on push/pop), exact Fraction / frexp
    float conversions, repeated halving/doubling integer conversions, and independent 120-digit
    Decimal series (Stormer for pi, artanh(1/7)+artanh(1/5) for ln 2, plus artanh(1/9) for ln 10).
  `build()` refuses any row where the two derivations disagree on any field.

Usage: mk_x87_rows.py [--plant | --plant-op | --plant-mem | --plant-fault | --summary | --reach | --asm | --anchors-state | --check-anchors-state | --selftest]"""
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import os
import random
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402

ARITH = 0x8D5
CF_BIT, PF_BIT, ZF_BIT = 0x001, 0x004, 0x040
FCW_DEFAULT = 0x037F
QNAN_INDEF = (0xFFFF, 0xC000000000000000)

# FSW masks:
#   FSW_ALL   = 0xFFFF (fxam, fldenv, fninit)
#   FSW_C1    = 0xBAFF (C0, C2, C3 masked; C1, TOP, B, ES, SF, PE..IE compared)
#   FSW_NO_CC = 0xB8FF (C0, C1, C2, C3 masked; TOP, B, ES, SF, PE..IE compared)
FSW_ALL = 0xFFFF
FSW_C1 = 0xBAFF
FSW_NO_CC = 0xB8FF

# Signal marker for fault rows (1 = SIGFPE)
FAULT_NONE = 0
FAULT_FPE = 1

PLANT_ROW = "fldpi_rn"
PLANT_MEM = "fstpt_norm"
PLANT_FAULT = "fwait_unmasked"

# ============================================================================
# Constant computation by TWO independent >=200-bit series (zero typed digits)
# ============================================================================

def _series_rule_constants():
    """280-bit integer fixed-point: Machin for pi, artanh(1/3) for ln 2, artanh(1/9) for ln(5/4)."""
    bits = 280
    S = 1 << bits

    def atan_inv(n):
        term = S // n
        total = term
        k = 1
        while term:
            term //= n * n
            k += 2
            if (k // 2) % 2:
                total -= term // k
            else:
                total += term // k
        return total

    def artanh_frac(num, den):
        term = (S * num) // den
        total = term
        k = 1
        while term:
            term = (term * num * num) // (den * den)
            k += 2
            total += term // k
        return total

    pi = 4 * (4 * atan_inv(5) - atan_inv(239))
    ln2 = 2 * artanh_frac(1, 3)
    ln10 = 3 * ln2 + 2 * artanh_frac(1, 9)
    raw = {
        "fldl2t": (ln10 * S) // ln2,
        "fldl2e": (S * S) // ln2,
        "fldpi":  pi,
        "fldlg2": (ln2 * S) // ln10,
        "fldln2": ln2,
    }
    out = {}
    for name, val in raw.items():
        e = 0
        v = val
        while v >= 2 * S:
            v >>= 1
            e += 1
        while v < S:
            v <<= 1
            e -= 1
        # Top 64 bits + remaining bits (transcendental => tail is strictly non-zero)
        m64 = v >> (bits - 63)
        rem = v & ((1 << (bits - 63)) - 1)
        half = 1 << (bits - 64)
        exp80 = 16383 + e
        # Exact rounding (= 64 + guard + sticky = 66-bit rounding) for all 4 RC modes:
        #   00 RN (nearest-even), 01 RD (-inf), 10 RU (+inf), 11 RZ (toward 0)
        # All 5 constants are positive and irrational, so rem > 0 always.
        rn = m64 + (1 if (rem > half or (rem == half and (m64 & 1))) else 0)
        rd = m64
        ru = m64 + 1
        rz = m64
        out[name] = {0: (exp80, rn), 1: (exp80, rd), 2: (exp80, ru), 3: (exp80, rz)}
    return out


def _series_textbook_constants():
    """120-digit Decimal (~398 bits): Stormer for pi, artanh(1/7)+artanh(1/5) for ln 2."""
    getcontext().prec = 130

    def atan_inv_d(n):
        n2 = Decimal(n * n)
        term = Decimal(1) / Decimal(n)
        total = term
        k = 1
        while term > Decimal(10) ** (-115):
            term /= n2
            k += 2
            if (k // 2) % 2:
                total -= term / Decimal(k)
            else:
                total += term / Decimal(k)
        return total

    def artanh_inv_d(n):
        n2 = Decimal(n * n)
        term = Decimal(1) / Decimal(n)
        total = term
        k = 1
        while term > Decimal(10) ** (-115):
            term /= n2
            k += 2
            total += term / Decimal(k)
        return total

    # Stormer: pi/4 = 6*atan(1/8) + 2*atan(1/57) + atan(1/239)
    pi = Decimal(4) * (Decimal(6) * atan_inv_d(8) + Decimal(2) * atan_inv_d(57) + atan_inv_d(239))
    # 2 = (4/3)*(3/2), artanh((4-3)/(4+3))=artanh(1/7), artanh((3-2)/(3+2))=artanh(1/5)
    ln2 = Decimal(2) * (artanh_inv_d(7) + artanh_inv_d(5))
    ln10 = Decimal(3) * ln2 + Decimal(2) * artanh_inv_d(9)
    raw = {
        "fldl2t": ln10 / ln2,
        "fldl2e": Decimal(1) / ln2,
        "fldpi":  pi,
        "fldlg2": ln2 / ln10,
        "fldln2": ln2,
    }
    two63 = Decimal(1 << 63)
    out = {}
    for name, val in raw.items():
        e = 0
        v = val
        while v >= 2:
            v /= 2
            e += 1
        while v < 1:
            v *= 2
            e -= 1
        scaled = v * two63
        m64 = int(scaled)
        frac = scaled - m64
        exp80 = 16383 + e
        rn = m64 + (1 if (frac > Decimal("0.5") or (frac == Decimal("0.5") and (m64 & 1))) else 0)
        rd = m64
        ru = m64 + (1 if frac > 0 else 0)
        rz = m64
        out[name] = {0: (exp80, rn), 1: (exp80, rd), 2: (exp80, ru), 3: (exp80, rz)}
    return out


CONST_RULE = _series_rule_constants()
CONST_TEXTBOOK = _series_textbook_constants()


# ============================================================================
# Operations table: (fn_name, kind, arg, att_asm, declared_hex, post_macro)
# ============================================================================

FCMOV_CCS = [
    ("b",   0xDA, 0xC0),
    ("e",   0xDA, 0xC8),
    ("be",  0xDA, 0xD0),
    ("u",   0xDA, 0xD8),
    ("nb",  0xDB, 0xC0),
    ("ne",  0xDB, 0xC8),
    ("nbe", 0xDB, 0xD0),
    ("nu",  0xDB, 0xD8),
]


def _build_ops():
    ops = []
    for i in range(8):
        ops.append(("x87_fld_st%d" % i, "fld_st", i, "fld %%st(%d)" % i, "d9%02x" % (0xC0 + i), "POST"))
    for i in range(8):
        ops.append(("x87_fstp_st%d" % i, "fstp_st", i, "fstp %%st(%d)" % i, "dd%02x" % (0xD8 + i), "POST"))
    for i in range(8):
        ops.append(("x87_fxch_st%d" % i, "fxch_st", i, "fxch %%st(%d)" % i, "d9%02x" % (0xC8 + i), "POST"))
    for cc, b0, b1 in FCMOV_CCS:
        for i in range(8):
            ops.append(("x87_fcmov%s_st%d" % (cc, i), "fcmov", (cc, i),
                        "fcmov%s %%st(%d), %%st(0)" % (cc, i), "%02x%02x" % (b0, b1 + i), "POST"))
    # X1 memory & no-operand forms
    ops.extend([
        ("x87_flds",   "flds",   None, "flds (%rbx)",   "d903", "POST"),
        ("x87_fldl",   "fldl",   None, "fldl (%rbx)",   "dd03", "POST"),
        ("x87_fldt",   "fldt",   None, "fldt (%rbx)",   "db2b", "POST"),
        ("x87_fstpt",  "fstpt",  None, "fstpt (%rbx)",  "db3b", "POST"),
        ("x87_filds",  "filds",  None, "filds (%rbx)",  "df03", "POST"),
        ("x87_fildl",  "fildl",  None, "fildl (%rbx)",  "db03", "POST"),
        ("x87_fildll", "fildll", None, "fildll (%rbx)", "df2b", "POST"),
        ("x87_fabs",   "fabs",   None, "fabs",          "d9e1", "POST"),
        ("x87_fchs",   "fchs",   None, "fchs",          "d9e0", "POST"),
        ("x87_fld1",   "fld1",   None, "fld1",          "d9e8", "POST"),
        ("x87_fldl2t", "fldl2t", None, "fldl2t",        "d9e9", "POST"),
        ("x87_fldl2e", "fldl2e", None, "fldl2e",        "d9ea", "POST"),
        ("x87_fldpi",  "fldpi",  None, "fldpi",         "d9eb", "POST"),
        ("x87_fldlg2", "fldlg2", None, "fldlg2",        "d9ec", "POST"),
        ("x87_fldln2", "fldln2", None, "fldln2",        "d9ed", "POST"),
        ("x87_fldz",   "fldz",   None, "fldz",          "d9ee", "POST"),
        # X2 forms
        ("x87_fldcw",     "fldcw",     None, "fldcw (%rbx)",   "d92b", "POST"),
        ("x87_fnstcw",    "fnstcw",    None, "fnstcw (%rbx)",  "d93b", "POST"),
        ("x87_fnstsw_ax", "fnstsw_ax", None, "fnstsw %ax",     "dfe0", "POST"),
        ("x87_fnstsw_m",  "fnstsw_m",  None, "fnstsw (%rbx)",  "dd3b", "POST"),
        ("x87_fxam",      "fxam",      None, "fxam",           "d9e5", "POST"),
        ("x87_fnstenv",   "fnstenv",   None, "fnstenv (%rbx)", "d933", "POST"),
        ("x87_fldenv",    "fldenv",    None, "fldenv (%rbx)",  "d923", "POST"),
        ("x87_fwait",     "fwait",     None, "fwait",          "9b",   "POST"),
        ("x87_fnclex",    "fnclex",    None, "fnclex",         "dbe2", "POST"),
        ("x87_fninit",    "fninit",    None, "fninit",         "dbe3", "POST"),
        # Two-instruction probes (Q2, Q9, unmasked wait) & Q7 MMX alias
        ("x87_q2_fstp_fxam",   "q2_fstp_fxam",   None, "fstp %st(0); fxam",      "ddd8d9e5", "POST"),
        ("x87_q2_fninit_fxam", "q2_fninit_fxam", None, "fninit; fxam",           "dbe3d9e5", "POST"),
        ("x87_q7_movq_ld_mm0", "q7_movq_ld_mm0", None, "movq (%rbx), %mm0",      "0f6f03",   "POST_Q7"),
        ("x87_q7_movd_ld_mm0", "q7_movd_ld_mm0", None, "movd %eax, %mm0",        "0f6ec0",   "POST_Q7"),
        ("x87_q7_movq_st_mm0", "q7_movq_st_mm0", None, "movq %mm0, (%rbx)",      "0f7f03",   "POST_Q7"),
        ("x87_q7_emms",        "q7_emms",        None, "emms",                   "0f77",     "POST"),
        ("x87_q9_fldl_wait",   "q9_fldl_wait",   None, "fldl (%rbx); fwait",     "dd039b",   "POST"),
        ("x87_q9_flds_wait",   "q9_flds_wait",   None, "flds (%rbx); fwait",     "d9039b",   "POST"),
        ("x87_fldcw_wait",     "fldcw_wait",     None, "fldcw (%rbx); fwait",    "d92b9b",   "POST"),
        ("x87_fldenv_wait",    "fldenv_wait",    None, "fldenv (%rbx); fwait",   "d9239b",   "POST"),
    ])
    return ops


OPS = _build_ops()
OP_BY_FN = {o[0]: o for o in OPS}


# ============================================================================
# Helper encodings (physical <-> stack order, 2-bit tag word Table 1-41)
# ============================================================================

def _recompute_tag2_rule(exp80, sig80, is_nonempty):
    """Vol. 2A FXSAVE Table 1-41 / Vol. 1 s8.1.7: 00 valid, 01 zero, 10 special, 11 empty."""
    if not is_nonempty:
        return 3
    e = exp80 & 0x7FFF
    j = (sig80 >> 63) & 1
    frac = sig80 & ((1 << 63) - 1)
    if e == 0 and j == 0 and frac == 0:
        return 1
    if 0 < e < 0x7FFF and j == 1:
        return 0
    return 2


def _full_ftw_rule(phys_regs, phys_ne):
    ftw = 0
    for p in range(8):
        ftw |= _recompute_tag2_rule(phys_regs[p][0], phys_regs[p][1], phys_ne[p]) << (2 * p)
    return ftw


def _update_es_b(fcw, fsw):
    unmasked = (fsw & 0x3F) & (~fcw & 0x3F)
    if unmasked:
        return fsw | 0x8080
    return fsw & ~0x8080


def _set_cc(fsw, c3, c2, c1, c0):
    fsw &= ~0x4700
    fsw |= ((c3 & 1) << 14) | ((c2 & 1) << 10) | ((c1 & 1) << 9) | ((c0 & 1) << 8)
    return fsw


def _set_c1(fsw, c1):
    return (fsw & ~0x0200) | ((c1 & 1) << 9)


def _set_top(fsw, top):
    return (fsw & ~0x3800) | ((top & 7) << 11)


def _fcmov_cond(cc, flags):
    cf = bool(flags & CF_BIT)
    pf = bool(flags & PF_BIT)
    zf = bool(flags & ZF_BIT)
    return {
        "b":   cf,
        "e":   zf,
        "be":  cf or zf,
        "u":   pf,
        "nb":  not cf,
        "ne":  not zf,
        "nbe": (not cf) and (not zf),
        "nu":  not pf,
    }[cc]


def _f32_to_f80_rule(u32, defect=None):
    """Returns ((exp80, sig80), exc_bits) where exc_bits has bit0=IE, bit1=DE."""
    sign = (u32 >> 31) & 1
    exp = (u32 >> 23) & 0xFF
    frac = u32 & 0x7FFFFF
    if exp == 0:
        if frac == 0:
            return (sign << 15, 0), 0
        k = frac.bit_length()
        exp80 = (sign << 15) | (16233 + k)
        sig80 = frac << (64 - k)
        return (exp80, sig80), (0 if defect == "no-denorm-flag" else 0x02)
    if exp == 0xFF:
        if frac == 0:
            return ((sign << 15) | 0x7FFF, 1 << 63), 0
        is_snan = ((frac >> 22) & 1) == 0
        if is_snan and defect != "no-snan-quiet":
            return ((sign << 15) | 0x7FFF, (1 << 63) | (1 << 62) | (frac << 40)), 0x01
        return ((sign << 15) | 0x7FFF, (1 << 63) | (frac << 40)), 0
    return ((sign << 15) | (exp - 127 + 16383), (1 << 63) | (frac << 40)), 0


def _f64_to_f80_rule(u64, defect=None):
    sign = (u64 >> 63) & 1
    exp = (u64 >> 52) & 0x7FF
    frac = u64 & ((1 << 52) - 1)
    if exp == 0:
        if frac == 0:
            return (sign << 15, 0), 0
        k = frac.bit_length()
        exp80 = (sign << 15) | (15308 + k)
        sig80 = frac << (64 - k)
        return (exp80, sig80), (0 if defect == "no-denorm-flag" else 0x02)
    if exp == 0x7FF:
        if frac == 0:
            return ((sign << 15) | 0x7FFF, 1 << 63), 0
        is_snan = ((frac >> 51) & 1) == 0
        if is_snan and defect != "no-snan-quiet":
            return ((sign << 15) | 0x7FFF, (1 << 63) | (1 << 62) | (frac << 11)), 0x01
        return ((sign << 15) | 0x7FFF, (1 << 63) | (frac << 11)), 0
    return ((sign << 15) | (exp - 1023 + 16383), (1 << 63) | (frac << 11)), 0


def _int_to_f80_rule(val_u, width, defect=None):
    if defect == "fild-unsigned":
        v = val_u
    else:
        sign_bit = 1 << (width - 1)
        v = val_u - (1 << width) if (val_u & sign_bit) else val_u
    if v == 0:
        return (0, 0)
    sign = 1 if v < 0 else 0
    mag = -v if v < 0 else v
    k = mag.bit_length()
    return ((sign << 15) | (16383 + k - 1), mag << (64 - k))


def _fxam_rule(exp80, sig80, is_nonempty, defect=None):
    c1 = (exp80 >> 15) & 1
    if defect == "wrong-c1":
        c1 ^= 1
    if not is_nonempty:
        return (1, 0, c1, 1)  # Empty
    e = exp80 & 0x7FFF
    j = (sig80 >> 63) & 1
    frac = sig80 & ((1 << 63) - 1)
    if e == 0:
        if j == 0 and frac == 0:
            return (1, 0, c1, 0)  # Zero
        return (1, 1, c1, 0)      # Denormal or pseudo-denormal (Q8)
    if e < 0x7FFF:
        if j == 1:
            return (0, 1, c1, 0)  # Normal
        return (0, 0, c1, 0)      # Unnormal (Unsupported)
    if j == 1:
        if frac == 0:
            return (0, 1, c1, 1)  # Infinity
        return (0, 0, c1, 1)      # NaN
    return (0, 0, c1, 0)          # Pseudo-inf / Pseudo-NaN (Unsupported)


def _fcw_readback_rule(w, defect=None):
    if defect == "fldcw-raw":
        return w & 0xFFFF
    # Sealed Q5 prediction: bit 6 forced 1, bit 7 & bits 15:13 forced 0
    return (w & 0x1F3F) | 0x0040


# ============================================================================
# DERIVATION 1: `rule` (physical-register state machine)
# ============================================================================

def rule(kind, arg, fcw, fsw, ftw_byte, st_regs, flags, rax, mem, off, defect=None):
    """Inputs: st_regs is list of 8 (exp80, sig80) in STACK order ST(0)..ST(7), ftw_byte in PHYSICAL order.
    Returns dict: fcw, fsw, fsw_mask, ftw_byte, st_regs, rax, mem, mem_mask, env12, q7_st, fault."""
    top = (fsw >> 11) & 7
    phys_regs = [None] * 8
    for s in range(8):
        phys_regs[(top + s) & 7] = st_regs[s]
    phys_ne = [(ftw_byte >> p) & 1 for p in range(8)]
    mem_out = bytearray(mem)
    mem_mask = (1 << 64) - 1
    fsw_mask = FSW_C1
    fault = FAULT_NONE
    q7_st = None
    env_ftw_override = None

    def pending_unmasked(cw, sw):
        return ((sw & 0x3F) & (~cw & 0x3F)) != 0

    def step_push(val, exc=0):
        nonlocal top, fsw
        step_dir = 1 if defect == "top-wrong-dir" else -1
        ntop = (top + step_dir) & 7
        if phys_ne[ntop] and defect != "no-stack-fault":
            top = ntop
            phys_regs[top] = QNAN_INDEF
            phys_ne[top] = 1
            fsw |= 0x41  # IE, SF
            fsw = _set_c1(fsw, 0 if defect == "wrong-c1" else 1)
        else:
            top = ntop
            phys_regs[top] = val
            phys_ne[top] = 1
            fsw |= exc
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        fsw = _set_top(fsw, top)
        fsw = _update_es_b(fcw, fsw)

    if kind == "fld_st":
        i = arg
        src_p = (top + i) & 7
        src_val = phys_regs[src_p]
        src_ne = phys_ne[src_p]
        step_dir = 1 if defect == "top-wrong-dir" else -1
        ntop = (top + step_dir) & 7
        # Q3 silicon (Intel i7-8700B + AMD EPYC 7763): underflow (empty source) takes
        # precedence over overflow (full target ST(7)), setting C1 := 0.
        if defect == "fld-of-over-uf" and phys_ne[ntop]:
            top = ntop
            phys_regs[top] = QNAN_INDEF
            phys_ne[top] = 1
            fsw |= 0x41
            fsw = _set_c1(fsw, 1)
        elif (not src_ne) and defect != "no-stack-fault":
            top = ntop
            phys_regs[top] = QNAN_INDEF
            phys_ne[top] = 1
            fsw |= 0x41
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        elif phys_ne[ntop] and defect != "no-stack-fault":
            top = ntop
            phys_regs[top] = QNAN_INDEF
            phys_ne[top] = 1
            fsw |= 0x41
            fsw = _set_c1(fsw, 0 if defect == "wrong-c1" else 1)
        else:
            top = ntop
            phys_regs[top] = src_val
            phys_ne[top] = 1
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        fsw = _set_top(fsw, top)
        fsw = _update_es_b(fcw, fsw)

    elif kind == "flds":
        u32 = int.from_bytes(mem_out[off:off + 4], "little")
        val, exc = _f32_to_f80_rule(u32, defect)
        step_push(val, exc)

    elif kind == "fldl":
        u64 = int.from_bytes(mem_out[off:off + 8], "little")
        val, exc = _f64_to_f80_rule(u64, defect)
        step_push(val, exc)

    elif kind == "fldt":
        sig = int.from_bytes(mem_out[off:off + 8], "little")
        exp = int.from_bytes(mem_out[off + 8:off + 10], "little")
        step_push((exp, sig), 0)

    elif kind in ("filds", "fildl", "fildll"):
        w = {"filds": 16, "fildl": 32, "fildll": 64}[kind]
        u = int.from_bytes(mem_out[off:off + w // 8], "little")
        step_push(_int_to_f80_rule(u, w, defect), 0)

    elif kind == "fld1":
        step_push((0x3FFF, 1 << 63), 0)

    elif kind == "fldz":
        step_push((0x0000, 0), 0)

    elif kind in CONST_RULE:
        rc = 3 if defect == "const-trunc" else ((fcw >> 10) & 3)
        step_push(CONST_RULE[kind][rc], 0)

    elif kind == "fstpt":
        step_dir = -1 if defect == "top-wrong-dir" else 1
        if (not phys_ne[top]) and defect != "no-stack-fault":
            val = QNAN_INDEF
            fsw |= 0x41
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        else:
            val = phys_regs[top]
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        mem_out[off:off + 8] = val[1].to_bytes(8, "little")
        mem_out[off + 8:off + 10] = val[0].to_bytes(2, "little")
        phys_ne[top] = 0
        top = (top + step_dir) & 7
        fsw = _set_top(fsw, top)
        fsw = _update_es_b(fcw, fsw)

    elif kind == "fstp_st":
        i = arg
        dst_p = (top + i) & 7
        step_dir = -1 if defect == "top-wrong-dir" else 1
        if (not phys_ne[top]) and defect != "no-stack-fault":
            phys_regs[dst_p] = QNAN_INDEF
            phys_ne[dst_p] = 1
            fsw |= 0x41
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        else:
            phys_regs[dst_p] = phys_regs[top]
            phys_ne[dst_p] = 1
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        phys_ne[top] = 0
        top = (top + step_dir) & 7
        fsw = _set_top(fsw, top)
        fsw = _update_es_b(fcw, fsw)

    elif kind == "fxch_st":
        i = arg
        p0, pi = top, (top + i) & 7
        if ((not phys_ne[p0]) or (not phys_ne[pi])) and defect != "no-stack-fault":
            if not phys_ne[p0]:
                phys_regs[p0] = QNAN_INDEF
                phys_ne[p0] = 1
            if not phys_ne[pi]:
                phys_regs[pi] = QNAN_INDEF
                phys_ne[pi] = 1
            fsw |= 0x41
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        else:
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        if defect != "fxch-noop":
            phys_regs[p0], phys_regs[pi] = phys_regs[pi], phys_regs[p0]
        fsw = _update_es_b(fcw, fsw)

    elif kind in ("fabs", "fchs"):
        if (not phys_ne[top]) and defect != "no-stack-fault":
            phys_regs[top] = QNAN_INDEF
            phys_ne[top] = 1
            fsw |= 0x41
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        else:
            e, s = phys_regs[top]
            if defect != "fabs-fchs-noop":
                e = (e & 0x7FFF) if kind == "fabs" else (e ^ 0x8000)
            phys_regs[top] = (e, s)
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        fsw = _update_es_b(fcw, fsw)

    elif kind == "fcmov":
        cc, i = arg
        cond = _fcmov_cond(cc, flags)
        if defect == "fcmov-inverted":
            cond = not cond
        pi = (top + i) & 7
        has_empty = (not phys_ne[top]) or (not phys_ne[pi])
        # Q1 silicon (Intel i7-8700B + AMD EPYC 7763): stack underflow is checked
        # unconditionally even when condition is FALSE, and C1 is cleared to 0 ONLY on
        # underflow (preserved from pre-state otherwise).
        if has_empty and defect != "no-stack-fault" and not (defect == "fcmov-false-no-fault" and not cond):
            phys_regs[top] = QNAN_INDEF
            phys_ne[top] = 1
            fsw |= 0x41
            fsw = _set_c1(fsw, 1 if defect == "wrong-c1" else 0)
        else:
            if cond:
                phys_regs[top] = phys_regs[pi]
            if defect == "fcmov-clears-c1":
                fsw = _set_c1(fsw, 0)
            elif defect == "wrong-c1":
                fsw ^= 0x0200
        fsw = _update_es_b(fcw, fsw)

    elif kind == "fldcw":
        w = int.from_bytes(mem_out[off:off + 2], "little")
        fcw = _fcw_readback_rule(w, defect)
        fsw = _update_es_b(fcw, fsw)
        fsw_mask = FSW_NO_CC

    elif kind == "fnstcw":
        mem_out[off:off + 2] = fcw.to_bytes(2, "little")
        fsw_mask = FSW_NO_CC

    elif kind == "fnstsw_ax":
        rax = (rax & ~0xFFFF) | (fsw & 0xFFFF)
        fsw_mask = FSW_NO_CC

    elif kind == "fnstsw_m":
        mem_out[off:off + 2] = fsw.to_bytes(2, "little")
        fsw_mask = FSW_NO_CC

    elif kind == "fxam":
        c3, c2, c1, c0 = _fxam_rule(phys_regs[top][0], phys_regs[top][1], phys_ne[top], defect)
        fsw = _set_cc(fsw, c3, c2, c1, c0)
        fsw_mask = FSW_ALL

    elif kind == "fnstenv":
        full_ftw = _full_ftw_rule(phys_regs, phys_ne)
        mem_out[off:off + 2] = fcw.to_bytes(2, "little")
        mem_out[off + 2:off + 4] = b"\xff\xff"
        mem_out[off + 4:off + 6] = fsw.to_bytes(2, "little")
        mem_out[off + 6:off + 8] = b"\xff\xff"
        mem_out[off + 8:off + 10] = full_ftw.to_bytes(2, "little")
        mem_out[off + 10:off + 12] = b"\xff\xff"
        # Fork 3: bytes 12..27 of the 28-byte image are pointers, printed and not compared
        for b in range(off + 12, off + 28):
            mem_mask &= ~(1 << b)
        if defect != "fnstenv-no-mask":
            fcw |= 0x003F
            fsw = _update_es_b(fcw, fsw)
        fsw_mask = FSW_NO_CC

    elif kind == "fldenv":
        w_cw = int.from_bytes(mem_out[off:off + 2], "little")
        w_sw = int.from_bytes(mem_out[off + 4:off + 6], "little")
        w_tw = int.from_bytes(mem_out[off + 8:off + 10], "little")
        fcw = _fcw_readback_rule(w_cw, defect)
        fsw = _update_es_b(fcw, w_sw)
        top = (fsw >> 11) & 7
        phys_ne = [0 if ((w_tw >> (2 * p)) & 3) == 3 else 1 for p in range(8)]
        if defect == "fldenv-no-retag":
            env_ftw_override = w_tw
        fsw_mask = FSW_ALL

    elif kind == "fwait":
        if pending_unmasked(fcw, fsw) and defect != "fwait-no-fault":
            fault = FAULT_FPE
        fsw_mask = FSW_NO_CC

    elif kind == "fnclex":
        if defect != "fnclex-no-clear":
            fsw &= 0x7F00
        fsw_mask = FSW_NO_CC

    elif kind == "fninit":
        fcw = FCW_DEFAULT
        fsw = 0
        top = 0
        phys_ne = [0] * 8
        if defect == "fninit-clears-regs":
            phys_regs = [(0, 0)] * 8
        fsw_mask = FSW_ALL

    elif kind == "q2_fstp_fxam":
        # fstp %st(0) then fxam
        if (not phys_ne[top]) and defect != "no-stack-fault":
            phys_regs[top] = QNAN_INDEF
            fsw |= 0x41
        phys_ne[top] = 0
        top = (top + (-1 if defect == "top-wrong-dir" else 1)) & 7
        fsw = _set_top(fsw, top)
        fsw = _update_es_b(fcw, fsw)
        c3, c2, c1, c0 = _fxam_rule(phys_regs[top][0], phys_regs[top][1], phys_ne[top], defect)
        fsw = _set_cc(fsw, c3, c2, c1, c0)
        fsw_mask = FSW_ALL

    elif kind == "q2_fninit_fxam":
        fcw = FCW_DEFAULT
        fsw = 0
        top = 0
        phys_ne = [0] * 8
        if defect == "fninit-clears-regs":
            phys_regs = [(0, 0)] * 8
        c3, c2, c1, c0 = _fxam_rule(phys_regs[top][0], phys_regs[top][1], phys_ne[top], defect)
        fsw = _set_cc(fsw, c3, c2, c1, c0)
        fsw_mask = FSW_ALL

    elif kind == "q7_movq_ld_mm0":
        u64 = int.from_bytes(mem_out[off:off + 8], "little")
        top = 0
        fsw = _set_top(fsw, 0)
        phys_ne = [1] * 8
        hi = phys_regs[0][0] if defect == "mmx-no-hi-ones" else 0xFFFF
        phys_regs[0] = (hi, u64)
        q7_st = [phys_regs[0], phys_regs[1]]
        fsw_mask = FSW_NO_CC

    elif kind == "q7_movd_ld_mm0":
        u64 = rax & 0xFFFFFFFF
        top = 0
        fsw = _set_top(fsw, 0)
        phys_ne = [1] * 8
        hi = phys_regs[0][0] if defect == "mmx-no-hi-ones" else 0xFFFF
        phys_regs[0] = (hi, u64)
        q7_st = [phys_regs[0], phys_regs[1]]
        fsw_mask = FSW_NO_CC

    elif kind == "q7_movq_st_mm0":
        mem_out[off:off + 8] = phys_regs[0][1].to_bytes(8, "little")
        top = 0
        fsw = _set_top(fsw, 0)
        phys_ne = [1] * 8
        q7_st = [phys_regs[0], phys_regs[1]]
        fsw_mask = FSW_NO_CC

    elif kind == "q7_emms":
        top = 0
        fsw = _set_top(fsw, 0)
        phys_ne = [0] * 8
        fsw_mask = FSW_NO_CC

    elif kind in ("q9_fldl_wait", "q9_flds_wait"):
        if kind == "q9_fldl_wait":
            u64 = int.from_bytes(mem_out[off:off + 8], "little")
            val, exc = _f64_to_f80_rule(u64, defect)
        else:
            u32 = int.from_bytes(mem_out[off:off + 4], "little")
            val, exc = _f32_to_f80_rule(u32, defect)
        step_push(val, exc)
        if pending_unmasked(fcw, fsw) and defect != "fwait-no-fault":
            fault = FAULT_FPE

    elif kind == "fldcw_wait":
        w = int.from_bytes(mem_out[off:off + 2], "little")
        fcw = _fcw_readback_rule(w, defect)
        fsw = _update_es_b(fcw, fsw)
        if pending_unmasked(fcw, fsw) and defect != "fwait-no-fault":
            fault = FAULT_FPE
        fsw_mask = FSW_NO_CC

    elif kind == "fldenv_wait":
        w_cw = int.from_bytes(mem_out[off:off + 2], "little")
        w_sw = int.from_bytes(mem_out[off + 4:off + 6], "little")
        w_tw = int.from_bytes(mem_out[off + 8:off + 10], "little")
        fcw = _fcw_readback_rule(w_cw, defect)
        fsw = _update_es_b(fcw, w_sw)
        top = (fsw >> 11) & 7
        phys_ne = [0 if ((w_tw >> (2 * p)) & 3) == 3 else 1 for p in range(8)]
        if pending_unmasked(fcw, fsw) and defect != "fwait-no-fault":
            fault = FAULT_FPE
        fsw_mask = FSW_ALL

    else:
        raise ValueError("unknown kind: %r" % (kind,))

    out_st = [phys_regs[(top + s) & 7] for s in range(8)]
    out_ftw_byte = sum((phys_ne[p] & 1) << p for p in range(8))
    full_ftw = _full_ftw_rule(phys_regs, phys_ne) if env_ftw_override is None else env_ftw_override
    env12 = (fcw.to_bytes(2, "little") + b"\xff\xff" +
             fsw.to_bytes(2, "little") + b"\xff\xff" +
             full_ftw.to_bytes(2, "little") + b"\xff\xff")
    return {
        "fcw": fcw, "fsw": fsw, "fsw_mask": fsw_mask, "ftw_byte": out_ftw_byte,
        "st_regs": out_st, "rax": rax, "mem": bytes(mem_out), "mem_mask": mem_mask,
        "env12": env12, "q7_st": q7_st, "fault": fault,
    }


# ============================================================================
# DERIVATION 2: `textbook` (stack-order list rotation, Fraction/frexp, Decimal)
# ============================================================================

def _tb_float_to_f80(raw_bytes, is_double):
    """Independent float32/float64 -> f80 conversion via struct + math.frexp for finite values."""
    if is_double:
        val_u = int.from_bytes(raw_bytes, "little")
        sign = val_u >> 63
        exp = (val_u >> 52) & 0x7FF
        frac = val_u & ((1 << 52) - 1)
        max_e, qbit, shift = 0x7FF, 1 << 51, 11
        fmt = "<d"
    else:
        val_u = int.from_bytes(raw_bytes, "little")
        sign = val_u >> 31
        exp = (val_u >> 23) & 0xFF
        frac = val_u & ((1 << 23) - 1)
        max_e, qbit, shift = 0xFF, 1 << 22, 40
        fmt = "<f"
    if exp == max_e:
        if frac == 0:
            return ((sign << 15) | 0x7FFF, 1 << 63), 0
        if (frac & qbit) == 0:
            return ((sign << 15) | 0x7FFF, (1 << 63) | (1 << 62) | (frac << shift)), 1  # IE
        return ((sign << 15) | 0x7FFF, (1 << 63) | (frac << shift)), 0
    if exp == 0 and frac == 0:
        return (sign << 15, 0), 0
    # Finite non-zero (normal or denormal): use exact Fraction / math.frexp
    x = abs(struct.unpack(fmt, raw_bytes)[0])
    m, e = math.frexp(x)  # x = m * 2^e, 0.5 <= m < 1
    # Convert m * 2^64 (exact integer because m has <= 53 bits)
    sig80 = int(Fraction(m) * (1 << 64))
    exp80 = (sign << 15) | (16383 + e - 1)
    exc = 2 if exp == 0 else 0  # DE if denormal
    return (exp80, sig80), exc


def _tb_int_to_f80(raw_bytes):
    """Independent signed integer -> f80 via Fraction scaling into [1, 2)."""
    v = int.from_bytes(raw_bytes, "little", signed=True)
    if v == 0:
        return (0, 0)
    sign = 1 if v < 0 else 0
    f = Fraction(abs(v))
    e = 0
    while f >= 2:
        f /= 2
        e += 1
    sig80 = int(f * (1 << 63))
    return ((sign << 15) | (16383 + e), sig80)


def _tb_tag2(exp80, sig80, empty):
    if empty:
        return 3
    bits_exp = exp80 & 0x7FFF
    jbit = (sig80 >> 63) & 1
    frac = sig80 & ((1 << 63) - 1)
    if bits_exp == 0:
        return 1 if (jbit == 0 and frac == 0) else 2
    if bits_exp == 0x7FFF:
        return 2
    return 0 if jbit == 1 else 2


def textbook(kind, arg, fcw, fsw, ftw_byte, st_regs, flags, rax, mem, off):
    """Stack-order derivation: keeps ST[0..7] and empty[0..7] in STACK order, rotating on push/pop."""
    top = (fsw >> 11) & 7
    st = list(st_regs)
    # empty[s] is True iff physical register (top + s) mod 8 has abridged bit 0
    empty = [((ftw_byte >> ((top + s) & 7)) & 1) == 0 for s in range(8)]
    mbuf = list(mem)
    mmask = (1 << 64) - 1
    fsw_mask = FSW_C1
    fault = FAULT_NONE
    q7_st = None

    def sync_es(cw, sw):
        if (sw & 0x3F) & (~cw & 0x3F):
            return sw | 0x8080
        return sw & ~0x8080

    def tb_push(val, exc=0):
        nonlocal top, st, empty, fsw
        # Decrement TOP = rotate right by 1 so old ST(7) becomes new ST(0)
        top = (top - 1) & 7
        st = [st[7]] + st[:7]
        empty = [empty[7]] + empty[:7]
        if not empty[0]:
            st[0] = QNAN_INDEF
            empty[0] = False
            fsw = (fsw | 0x41 | 0x0200)  # IE, SF, C1=1
        else:
            st[0] = val
            empty[0] = False
            fsw = (fsw | exc) & ~0x0200  # C1=0
        fsw = (fsw & ~0x3800) | (top << 11)
        fsw = sync_es(fcw, fsw)

    def tb_pop():
        nonlocal top, st, empty, fsw
        empty[0] = True
        top = (top + 1) & 7
        st = st[1:] + [st[0]]
        empty = empty[1:] + [empty[0]]
        fsw = (fsw & ~0x3800) | (top << 11)

    def tb_fxam():
        nonlocal fsw
        e, s = st[0]
        c1 = (e >> 15) & 1
        if empty[0]:
            c3, c2, c0 = 1, 0, 1
        else:
            be = e & 0x7FFF
            j = (s >> 63) & 1
            fr = s & ((1 << 63) - 1)
            if be == 0 and j == 0 and fr == 0:
                c3, c2, c0 = 1, 0, 0
            elif be == 0:
                c3, c2, c0 = 1, 1, 0
            elif be == 0x7FFF and j == 1 and fr == 0:
                c3, c2, c0 = 0, 1, 1
            elif be == 0x7FFF and j == 1:
                c3, c2, c0 = 0, 0, 1
            elif j == 1:
                c3, c2, c0 = 0, 1, 0
            else:
                c3, c2, c0 = 0, 0, 0
        fsw = (fsw & ~0x4700) | (c3 << 14) | (c2 << 10) | (c1 << 9) | (c0 << 8)

    def tb_rotate_to_top(new_top):
        nonlocal top, st, empty
        diff = (new_top - top) & 7
        st = st[diff:] + st[:diff]
        empty = empty[diff:] + empty[:diff]
        top = new_top

    if kind == "fld_st":
        i = arg
        val, src_empty = st[i], empty[i]
        # Q3 silicon: underflow (empty source) takes precedence over overflow (full ST(7))
        if src_empty:
            top = (top - 1) & 7
            st = [QNAN_INDEF] + st[:7]
            empty = [False] + empty[:7]
            fsw = ((fsw | 0x41) & ~0x0200 & ~0x3800) | (top << 11)
            fsw = sync_es(fcw, fsw)
        else:
            tb_push(val, 0)

    elif kind == "flds":
        val, exc = _tb_float_to_f80(bytes(mbuf[off:off + 4]), False)
        tb_push(val, exc)

    elif kind == "fldl":
        val, exc = _tb_float_to_f80(bytes(mbuf[off:off + 8]), True)
        tb_push(val, exc)

    elif kind == "fldt":
        sig = int.from_bytes(bytes(mbuf[off:off + 8]), "little")
        exp = int.from_bytes(bytes(mbuf[off + 8:off + 10]), "little")
        tb_push((exp, sig), 0)

    elif kind in ("filds", "fildl", "fildll"):
        nb = {"filds": 2, "fildl": 4, "fildll": 8}[kind]
        tb_push(_tb_int_to_f80(bytes(mbuf[off:off + nb])), 0)

    elif kind == "fld1":
        tb_push((0x3FFF, 1 << 63), 0)

    elif kind == "fldz":
        tb_push((0, 0), 0)

    elif kind in CONST_TEXTBOOK:
        rc = (fcw >> 10) & 3
        tb_push(CONST_TEXTBOOK[kind][rc], 0)

    elif kind == "fstpt":
        if empty[0]:
            val = QNAN_INDEF
            fsw = (fsw | 0x41) & ~0x0200
        else:
            val = st[0]
            fsw &= ~0x0200
        b10 = val[1].to_bytes(8, "little") + val[0].to_bytes(2, "little")
        mbuf[off:off + 10] = list(b10)
        tb_pop()
        fsw = sync_es(fcw, fsw)

    elif kind == "fstp_st":
        i = arg
        if empty[0]:
            st[i] = QNAN_INDEF
            empty[i] = False
            fsw = (fsw | 0x41) & ~0x0200
        else:
            st[i] = st[0]
            empty[i] = False
            fsw &= ~0x0200
        tb_pop()
        fsw = sync_es(fcw, fsw)

    elif kind == "fxch_st":
        i = arg
        if empty[0] or empty[i]:
            if empty[0]:
                st[0] = QNAN_INDEF
                empty[0] = False
            if empty[i]:
                st[i] = QNAN_INDEF
                empty[i] = False
            fsw = (fsw | 0x41) & ~0x0200
        else:
            fsw &= ~0x0200
        st[0], st[i] = st[i], st[0]
        fsw = sync_es(fcw, fsw)

    elif kind in ("fabs", "fchs"):
        if empty[0]:
            st[0] = QNAN_INDEF
            empty[0] = False
            fsw = (fsw | 0x41) & ~0x0200
        else:
            e, s = st[0]
            st[0] = ((e & 0x7FFF) if kind == "fabs" else (e ^ 0x8000), s)
            fsw &= ~0x0200
        fsw = sync_es(fcw, fsw)

    elif kind == "fcmov":
        cc, i = arg
        if empty[0] or empty[i]:
            st[0] = QNAN_INDEF
            empty[0] = False
            fsw = (fsw | 0x41) & ~0x0200
        elif _fcmov_cond(cc, flags):
            st[0] = st[i]
        fsw = sync_es(fcw, fsw)

    elif kind == "fldcw":
        w = mbuf[off] | (mbuf[off + 1] << 8)
        fcw = (w & 0x1F3F) | 0x0040
        fsw = sync_es(fcw, fsw)
        fsw_mask = FSW_NO_CC

    elif kind == "fnstcw":
        mbuf[off] = fcw & 0xFF
        mbuf[off + 1] = (fcw >> 8) & 0xFF
        fsw_mask = FSW_NO_CC

    elif kind == "fnstsw_ax":
        rax = (rax & 0xFFFFFFFFFFFF0000) | (fsw & 0xFFFF)
        fsw_mask = FSW_NO_CC

    elif kind == "fnstsw_m":
        mbuf[off] = fsw & 0xFF
        mbuf[off + 1] = (fsw >> 8) & 0xFF
        fsw_mask = FSW_NO_CC

    elif kind == "fxam":
        tb_fxam()
        fsw_mask = FSW_ALL

    elif kind == "fnstenv":
        ftw16 = 0
        for s in range(8):
            p = (top + s) & 7
            ftw16 |= _tb_tag2(st[s][0], st[s][1], empty[s]) << (2 * p)
        hdr = (fcw.to_bytes(2, "little") + b"\xff\xff" +
               fsw.to_bytes(2, "little") + b"\xff\xff" +
               ftw16.to_bytes(2, "little") + b"\xff\xff")
        mbuf[off:off + 12] = list(hdr)
        for b in range(off + 12, off + 28):
            mmask &= ~(1 << b)
        fcw |= 0x003F
        fsw = sync_es(fcw, fsw)
        fsw_mask = FSW_NO_CC

    elif kind == "fldenv":
        w_cw = mbuf[off] | (mbuf[off + 1] << 8)
        w_sw = mbuf[off + 4] | (mbuf[off + 5] << 8)
        w_tw = mbuf[off + 8] | (mbuf[off + 9] << 8)
        fcw = (w_cw & 0x1F3F) | 0x0040
        fsw = sync_es(fcw, w_sw)
        tb_rotate_to_top((fsw >> 11) & 7)
        empty = [(((w_tw >> (2 * ((top + s) & 7))) & 3) == 3) for s in range(8)]
        fsw_mask = FSW_ALL

    elif kind == "fwait":
        if (fsw & 0x3F) & (~fcw & 0x3F):
            fault = FAULT_FPE
        fsw_mask = FSW_NO_CC

    elif kind == "fnclex":
        fsw &= 0x7F00
        fsw_mask = FSW_NO_CC

    elif kind == "fninit":
        fcw = FCW_DEFAULT
        fsw = 0
        tb_rotate_to_top(0)
        empty = [True] * 8
        fsw_mask = FSW_ALL

    elif kind == "q2_fstp_fxam":
        if empty[0]:
            st[0] = QNAN_INDEF
            fsw |= 0x41
        tb_pop()
        fsw = sync_es(fcw, fsw)
        tb_fxam()
        fsw_mask = FSW_ALL

    elif kind == "q2_fninit_fxam":
        fcw = FCW_DEFAULT
        fsw = 0
        tb_rotate_to_top(0)
        empty = [True] * 8
        tb_fxam()
        fsw_mask = FSW_ALL

    elif kind == "q7_movq_ld_mm0":
        u64 = int.from_bytes(bytes(mbuf[off:off + 8]), "little")
        tb_rotate_to_top(0)
        fsw &= ~0x3800
        empty = [False] * 8
        st[0] = (0xFFFF, u64)
        q7_st = [st[0], st[1]]
        fsw_mask = FSW_NO_CC

    elif kind == "q7_movd_ld_mm0":
        tb_rotate_to_top(0)
        fsw &= ~0x3800
        empty = [False] * 8
        st[0] = (0xFFFF, rax & 0xFFFFFFFF)
        q7_st = [st[0], st[1]]
        fsw_mask = FSW_NO_CC

    elif kind == "q7_movq_st_mm0":
        tb_rotate_to_top(0)
        fsw &= ~0x3800
        empty = [False] * 8
        mbuf[off:off + 8] = list(st[0][1].to_bytes(8, "little"))
        q7_st = [st[0], st[1]]
        fsw_mask = FSW_NO_CC

    elif kind == "q7_emms":
        tb_rotate_to_top(0)
        fsw &= ~0x3800
        empty = [True] * 8
        fsw_mask = FSW_NO_CC

    elif kind in ("q9_fldl_wait", "q9_flds_wait"):
        is_d = (kind == "q9_fldl_wait")
        val, exc = _tb_float_to_f80(bytes(mbuf[off:off + (8 if is_d else 4)]), is_d)
        tb_push(val, exc)
        if (fsw & 0x3F) & (~fcw & 0x3F):
            fault = FAULT_FPE

    elif kind == "fldcw_wait":
        w = mbuf[off] | (mbuf[off + 1] << 8)
        fcw = (w & 0x1F3F) | 0x0040
        fsw = sync_es(fcw, fsw)
        if (fsw & 0x3F) & (~fcw & 0x3F):
            fault = FAULT_FPE
        fsw_mask = FSW_NO_CC

    elif kind == "fldenv_wait":
        w_cw = mbuf[off] | (mbuf[off + 1] << 8)
        w_sw = mbuf[off + 4] | (mbuf[off + 5] << 8)
        w_tw = mbuf[off + 8] | (mbuf[off + 9] << 8)
        fcw = (w_cw & 0x1F3F) | 0x0040
        fsw = sync_es(fcw, w_sw)
        tb_rotate_to_top((fsw >> 11) & 7)
        empty = [(((w_tw >> (2 * ((top + s) & 7))) & 3) == 3) for s in range(8)]
        if (fsw & 0x3F) & (~fcw & 0x3F):
            fault = FAULT_FPE
        fsw_mask = FSW_ALL

    else:
        raise ValueError(kind)

    out_ftw_byte = 0
    ftw16 = 0
    for s in range(8):
        p = (top + s) & 7
        if not empty[s]:
            out_ftw_byte |= 1 << p
        ftw16 |= _tb_tag2(st[s][0], st[s][1], empty[s]) << (2 * p)
    env12 = (fcw.to_bytes(2, "little") + b"\xff\xff" +
             fsw.to_bytes(2, "little") + b"\xff\xff" +
             ftw16.to_bytes(2, "little") + b"\xff\xff")
    return {
        "fcw": fcw, "fsw": fsw, "fsw_mask": fsw_mask, "ftw_byte": out_ftw_byte,
        "st_regs": st, "rax": rax, "mem": bytes(mbuf), "mem_mask": mmask,
        "env12": env12, "q7_st": q7_st, "fault": fault,
    }


# ============================================================================
# Wrong rules for `--reach` and `--selftest`
# ============================================================================

WRONG = [
    ("top-wrong-dir",     "push increments TOP and pop decrements TOP"),
    ("no-stack-fault",    "stack overflow/underflow ignored (no QNaN indef, no IE/SF)"),
    ("wrong-c1",          "C1 inverted on forms that define it"),
    ("no-snan-quiet",     "flds/fldl does not quiet SNaN or set IE"),
    ("no-denorm-flag",    "flds/fldl does not set DE on denormal"),
    ("fild-unsigned",     "filds/fildl/fildll reads memory unsigned"),
    ("const-trunc",       "rounded constants ignore RC and always truncate"),
    ("fcmov-inverted",     "fcmovCC moves when condition is FALSE instead of TRUE"),
    ("fcmov-false-no-fault", "fcmovCC skips #IS underflow check when condition is FALSE"),
    ("fcmov-clears-c1",    "fcmovCC clears C1 to 0 when no underflow occurs"),
    ("fld-of-over-uf",     "fld st(i) gives overflow C1=1 precedence over underflow"),
    ("fxch-noop",          "fxch does not swap ST(0) and ST(i)"),
    ("fabs-fchs-noop",    "fabs/fchs leaves sign bit unchanged"),
    ("fnstenv-no-mask",   "fnstenv does not mask FCW[5:0] after storing"),
    ("fldenv-no-retag",   "fldenv keeps loaded 2-bit tags instead of recomputing"),
    ("mmx-no-hi-ones",    "MMX write leaves bits 79:64 unchanged instead of 0xFFFF"),
    ("fldcw-raw",         "fldcw stores reserved bits verbatim"),
    ("fnclex-no-clear",   "fnclex leaves exception flags set"),
    ("fninit-clears-regs", "fninit zeroes data registers"),
    ("fwait-no-fault",    "fwait does not fault on unmasked pending exception"),
]


def applies(fn, kind, arg, defect):
    if defect == "top-wrong-dir":
        return kind in ("fld_st", "flds", "fldl", "fldt", "filds", "fildl", "fildll",
                        "fld1", "fldz", "fldl2t", "fldl2e", "fldpi", "fldlg2", "fldln2",
                        "fstpt", "fstp_st", "q2_fstp_fxam")
    if defect == "no-stack-fault":
        return kind in ("fld_st", "flds", "fldl", "fldt", "filds", "fildl", "fildll",
                        "fld1", "fldz", "fldl2t", "fldl2e", "fldpi", "fldlg2", "fldln2",
                        "fstpt", "fstp_st", "fxch_st", "fabs", "fchs") or (kind == "fcmov" and arg[1] in (1, 2))
    if defect == "wrong-c1":
        return kind in ("fld_st", "flds", "fldl", "fldt", "filds", "fildl", "fildll",
                        "fld1", "fldz", "fldl2t", "fldl2e", "fldpi", "fldlg2", "fldln2",
                        "fstpt", "fstp_st", "fxch_st", "fabs", "fchs", "fcmov", "fxam",
                        "q2_fstp_fxam", "q2_fninit_fxam")
    if defect in ("no-snan-quiet", "no-denorm-flag"):
        return kind in ("flds", "fldl")
    if defect == "fild-unsigned":
        return kind in ("filds", "fildl", "fildll")
    if defect == "const-trunc":
        return kind in CONST_RULE
    if defect == "fcmov-inverted":
        return kind == "fcmov" and arg[1] != 0
    if defect == "fcmov-false-no-fault":
        return kind == "fcmov" and arg[1] in (1, 2)
    if defect == "fcmov-clears-c1":
        return kind == "fcmov" and (arg[1] % 2 == 1)
    if defect == "fld-of-over-uf":
        return kind == "fld_st" and arg in (0, 2, 5)
    if defect == "fxch-noop":
        return kind == "fxch_st" and arg != 0
    if defect == "fabs-fchs-noop":
        return kind in ("fabs", "fchs")
    if defect == "fnstenv-no-mask":
        return kind == "fnstenv"
    if defect == "fldenv-no-retag":
        return kind == "fldenv"
    if defect == "mmx-no-hi-ones":
        return kind in ("q7_movq_ld_mm0", "q7_movd_ld_mm0")
    if defect == "fldcw-raw":
        return kind == "fldcw"
    if defect == "fnclex-no-clear":
        return kind == "fnclex"
    if defect == "fninit-clears-regs":
        return kind in ("fninit", "q2_fninit_fxam")
    if defect == "fwait-no-fault":
        return kind in ("fwait", "q9_fldl_wait", "q9_flds_wait", "fldcw_wait", "fldenv_wait")
    return False


# ============================================================================
# Row builder
# ============================================================================

# Representative 80-bit values (exp80, sig80)
V_POS_NORM   = (0x4001, 0xB400000012345678)  # arbitrary positive normal
V_NEG_NORM   = (0xC002, 0xA5A5A5A55A5A5A5A)  # negative normal
V_POS_ZERO   = (0x0000, 0x0000000000000000)  # +0.0
V_NEG_ZERO   = (0x8000, 0x0000000000000000)  # -0.0
V_POS_DENORM = (0x0000, 0x0000000000000007)  # +denormal
V_NEG_DENORM = (0x8000, 0x7FFFFFFFFFFFFFFF)  # -denormal (max)
V_POS_PDEN0  = (0x0000, 0x8000000000000000)  # +pseudo-denormal (frac=0)
V_NEG_PDEN   = (0x8000, 0x80000123456789AB)  # -pseudo-denormal (frac!=0)
V_POS_INF    = (0x7FFF, 0x8000000000000000)  # +inf
V_NEG_INF    = (0xFFFF, 0x8000000000000000)  # -inf
V_POS_QNAN   = (0x7FFF, 0xC123456789ABCDEF)  # +QNaN
V_NEG_SNAN   = (0xFFFF, 0x8123456789ABCDEF)  # -SNaN
V_POS_PNAN_Q = (0x7FFF, 0x4123456789ABCDEF)  # +pseudo-QNaN (unsupported)
V_NEG_PNAN_S = (0xFFFF, 0x0123456789ABCDEF)  # -pseudo-SNaN (unsupported)
V_POS_PINF   = (0x7FFF, 0x0000000000000000)  # +pseudo-inf (unsupported)
V_NEG_PINF   = (0xFFFF, 0x0000000000000000)  # -pseudo-inf (unsupported)
V_POS_UNNORM = (0x3FFF, 0x4000000000000001)  # +unnormal (unsupported)
V_NEG_UNNORM = (0xBFFF, 0x0000000000000000)  # -unnormal (unsupported)

ROWS = []


def _seeded_stack(seed_name, overrides=None):
    """8 distinct normal 80-bit values in stack order ST(0)..ST(7)."""
    rnd = random.Random("stk_" + seed_name)
    st = []
    for k in range(8):
        sign = k & 1
        exp = (sign << 15) | (0x3FF0 + rnd.randrange(0, 0x40))
        sig = (1 << 63) | rnd.getrandbits(63)
        st.append((exp, sig))
    if overrides:
        for idx, val in overrides.items():
            st[idx] = val
    return st


def _ftw_from_st_nonempty(top, st_ne):
    """Convert 8 stack-order non-empty booleans to physical-order abridged FTW byte."""
    b = 0
    for s in range(8):
        if st_ne[s]:
            b |= 1 << ((top + s) & 7)
    return b


def _make_mem(seed_name, off=0, payload=b"", fill=None):
    if fill is not None:
        buf = bytearray([fill] * 64)
    else:
        rnd = random.Random("mem_" + seed_name)
        buf = bytearray(rnd.getrandbits(8) for _ in range(64))
    buf[off:off + len(payload)] = payload
    return bytes(buf)


def _add(name, fn, fcw=FCW_DEFAULT, top=3, fsw_low=0, st_ne=None, st_over=None,
         flags=0, rax=None, mem=None, off=0, payload=b"", fill=None,
         check_env=0, check_q7=0, note=""):
    _, kind, arg, _att, _hex, _post = OP_BY_FN[fn]
    if st_ne is None:
        st_ne = [True, True, True, True, False, False, False, False]
    st_regs = _seeded_stack(name, st_over)
    ftw_byte = _ftw_from_st_nonempty(top, st_ne)
    fsw = (fsw_low & ~0x3800) | ((top & 7) << 11)
    if rax is None:
        rax = random.Random("rax_" + name).getrandbits(64)
    if mem is None:
        mem = _make_mem(name, off=off, payload=payload, fill=fill)
    got = rule(kind, arg, fcw, fsw, ftw_byte, st_regs, flags, rax, mem, off)
    tb = textbook(kind, arg, fcw, fsw, ftw_byte, st_regs, flags, rax, mem, off)
    if got != tb:
        diffs = [k for k in got if got[k] != tb[k]]
        raise SystemExit("⛔ rule and textbook disagree on %s in %s:\n  rule=%r\n  tb  =%r" % (name, diffs, got, tb))
    ROWS.append({
        "name": name, "fn": fn, "kind": kind, "arg": arg,
        "fcw": fcw, "fsw": fsw, "ftw_byte": ftw_byte, "st_regs": st_regs,
        "flags": flags & ARITH, "rax": rax, "mem": mem, "off": off,
        "check_env": check_env, "check_q7": check_q7, "note": note,
        "want": got,
    })


def build():
    ROWS.clear()
    # ------------------------------------------------------------------
    # 1. FLD ST(0..7): normal, special classes, TOP in {0, 3, 7}, overflow, underflow, both
    # ------------------------------------------------------------------
    for i in range(8):
        top = (0, 7, 3, 5, 0, 7, 2, 4)[i]
        # Stack has ST(0..6) full (or just ST(i) full and ST(7) empty) so push succeeds
        st_ne = [True] * 7 + [False]
        if i == 7:
            # For fld st(7) without overflow, ST(7) is target AND source, so it's empty -> underflow!
            # We still test non-overflow on ST(0..6) and test overflow + underflow on all 8.
            _add("fld_st7_uf", "x87_fld_st7", top=top, st_ne=[True] * 7 + [False], flags=ARITH)
        else:
            over = {i: (V_POS_NORM, V_NEG_ZERO, V_POS_DENORM, V_NEG_PDEN, V_POS_INF, V_NEG_SNAN, V_POS_UNNORM)[i]}
            _add("fld_st%d_ok" % i, "x87_fld_st%d" % i, top=top, st_ne=st_ne, st_over=over, fsw_low=0x4700 if i % 2 else 0)
        # Overflow (all 8 full, ST(7) non-empty)
        _add("fld_st%d_of" % i, "x87_fld_st%d" % i, top=(7 if i == 0 else 0), st_ne=[True] * 8)
        # Underflow (ST(i) empty, target ST(7) empty)
        if i < 7:
            ne_uf = [True] * 7 + [False]
            ne_uf[i] = False
            _add("fld_st%d_uf" % i, "x87_fld_st%d" % i, top=3, st_ne=ne_uf)
    # Q3 extra: fld st(2) when BOTH target ST(7) is full AND source ST(2) is empty (overflow precedence)
    ne_both = [True, True, False, True, True, True, True, True]
    _add("fld_st2_of_and_uf", "x87_fld_st2", top=0, st_ne=ne_both, note="Q3")

    # ------------------------------------------------------------------
    # 2. FSTP ST(0..7): normal, TOP in {0, 7, mid}, underflow
    # ------------------------------------------------------------------
    for i in range(8):
        top = (0, 7, 4, 1, 6, 2, 5, 3)[i]
        over = {0: (V_POS_NORM, V_NEG_NORM, V_NEG_ZERO, V_POS_DENORM, V_NEG_PDEN, V_NEG_INF, V_NEG_SNAN, V_NEG_UNNORM)[i]}
        _add("fstp_st%d_ok" % i, "x87_fstp_st%d" % i, top=top, st_ne=[True, True, False, True, False, True, False, True],
             st_over=over, fsw_low=0x0200 if i % 2 else 0)
        _add("fstp_st%d_uf" % i, "x87_fstp_st%d" % i, top=(7 if i % 2 else 0), st_ne=[False, True, True, False, False, False, False, False],
             note="Q3")

    # ------------------------------------------------------------------
    # 3. FXCH ST(0..7): both full, ST(0) empty, ST(i) empty, both empty (Q3)
    # ------------------------------------------------------------------
    for i in range(8):
        top = (0, 7, 3, 5, 1, 6, 2, 4)[i]
        _add("fxch_st%d_ok" % i, "x87_fxch_st%d" % i, top=top, st_ne=[True] * 8,
             st_over={0: V_POS_NORM, i: V_NEG_SNAN} if i else {0: V_NEG_UNNORM}, fsw_low=0x4700 if i % 2 else 0)
        if i > 0:
            ne0 = [True] * 8
            ne0[0] = False
            nei = [True] * 8
            nei[i] = False
            neb = [True] * 8
            neb[0] = False
            neb[i] = False
            _add("fxch_st%d_uf0" % i, "x87_fxch_st%d" % i, top=top, st_ne=ne0, note="Q3")
            _add("fxch_st%d_ufi" % i, "x87_fxch_st%d" % i, top=top, st_ne=nei, note="Q3")
            _add("fxch_st%d_ufboth" % i, "x87_fxch_st%d" % i, top=top, st_ne=neb, note="Q3")
        else:
            _add("fxch_st0_uf", "x87_fxch_st0", top=0, st_ne=[False] + [True] * 7, note="Q3")

    # ------------------------------------------------------------------
    # 4. FCMOVcc ST(0..7): all 8 conditions x all 8 registers (both TRUE and FALSE), plus Q1 empty cases
    # ------------------------------------------------------------------
    # Choose flags for each condition: (flags_true, flags_false)
    cc_flags = {
        "b":   (CF_BIT, 0),
        "e":   (ZF_BIT, CF_BIT | PF_BIT),
        "be":  (CF_BIT, PF_BIT),
        "u":   (PF_BIT, CF_BIT | ZF_BIT),
        "nb":  (ZF_BIT | PF_BIT, CF_BIT),
        "ne":  (CF_BIT | PF_BIT, ZF_BIT),
        "nbe": (PF_BIT, ZF_BIT),
        "nu":  (CF_BIT | ZF_BIT, PF_BIT),
    }
    for cc, _b0, _b1 in FCMOV_CCS:
        ft, ff = cc_flags[cc]
        for i in range(8):
            fn = "x87_fcmov%s_st%d" % (cc, i)
            top = (0, 7, 3, 5, 1, 6, 2, 4)[i]
            # TRUE, both full (with C1=1 in pre-state on odd i to test Q1 C1 clearing)
            _add("fcmov%s_st%d_t" % (cc, i), fn, top=top, st_ne=[True] * 8,
                 st_over={0: V_POS_NORM, i: V_NEG_SNAN} if i else {0: V_NEG_UNNORM},
                 flags=ft, fsw_low=(0x0200 if i % 2 else 0))
            # FALSE, both full
            _add("fcmov%s_st%d_f" % (cc, i), fn, top=top, st_ne=[True] * 8,
                 flags=ff, fsw_low=(0x0200 if i % 2 else 0))
        # Q1: condition FALSE and TRUE with ST(i) empty, ST(0) empty, both empty (on st(1) and st(2))
        for i in (1, 2):
            fn = "x87_fcmov%s_st%d" % (cc, i)
            ne_src_e = [True] * 8; ne_src_e[i] = False
            ne_dst_e = [True] * 8; ne_dst_e[0] = False
            ne_both_e = [True] * 8; ne_both_e[0] = False; ne_both_e[i] = False
            _add("q1_fcmov%s_st%d_f_srce" % (cc, i), fn, top=3, st_ne=ne_src_e, flags=ff, note="Q1")
            _add("q1_fcmov%s_st%d_f_dste" % (cc, i), fn, top=3, st_ne=ne_dst_e, flags=ff, note="Q1")
            _add("q1_fcmov%s_st%d_t_srce" % (cc, i), fn, top=3, st_ne=ne_src_e, flags=ft, note="Q1")
            _add("q1_fcmov%s_st%d_t_dste" % (cc, i), fn, top=3, st_ne=ne_dst_e, flags=ft, note="Q1")
            if i == 1:
                _add("q1_fcmov%s_st1_f_bothe" % cc, fn, top=0, st_ne=ne_both_e, flags=ff, note="Q1")
                _add("q1_fcmov%s_st1_t_bothe" % cc, fn, top=7, st_ne=ne_both_e, flags=ft, note="Q1")
    # Extra fcmovbe/fcmovnbe second branch of OR/AND (ZF=1,CF=0 for be; CF=1,ZF=0 for nbe)
    _add("fcmovbe_st1_zf_t", "x87_fcmovbe_st1", top=2, st_ne=[True] * 8, flags=ZF_BIT)
    _add("fcmovnbe_st1_cf_f", "x87_fcmovnbe_st1", top=2, st_ne=[True] * 8, flags=CF_BIT)
    # Q1: fcmove st(0) with ST(0) empty (TRUE vs FALSE)
    _add("q1_fcmove_st0_t_e", "x87_fcmove_st0", top=3, st_ne=[False] + [True] * 7, flags=ZF_BIT, note="Q1")
    _add("q1_fcmove_st0_f_e", "x87_fcmove_st0", top=3, st_ne=[False] + [True] * 7, flags=0, note="Q1")

    # ------------------------------------------------------------------
    # 5. FLDS (m32fp), FLDL (m64fp), FLDT (m80fp), FSTPT (m80fp)
    # ------------------------------------------------------------------
    f32_cases = [
        ("norm",    0x3FC00000, 0, 0),  # +1.5
        ("neg",     0xC2280000, 7, 3),  # -42.0
        ("pzero",   0x00000000, 3, 5),
        ("nzero",   0x80000000, 0, 1),
        ("denmin",  0x00000001, 4, 7),  # smallest +denormal
        ("denmax",  0x807FFFFF, 7, 2),  # largest -denormal
        ("pinf",    0x7F800000, 2, 0),
        ("ninf",    0xFF800000, 5, 4),
        ("qnan",    0x7FC12345, 0, 9),
        ("snan",    0xFFA12345, 3, 1),  # SNaN -> quieted + IE
    ]
    for tag, u32, top, off in f32_cases:
        # Also test SF stickiness on snan (pre-set SF=1, IE=0 -> IE=1, SF stays 1)
        fsw_l = 0x0040 if tag == "snan" else (0x4700 if top == 0 else 0)
        _add("flds_%s" % tag, "x87_flds", top=top, fsw_low=fsw_l,
             st_ne=[True] * 4 + [False] * 4, off=off, payload=u32.to_bytes(4, "little"))
    _add("flds_of", "x87_flds", top=0, st_ne=[True] * 8, off=0, payload=(0x3F800000).to_bytes(4, "little"), note="Q3")

    f64_cases = [
        ("norm",    0x400921FB54442D18, 0, 0),
        ("neg",     0xC05EC00000000000, 7, 5),
        ("pzero",   0x0000000000000000, 3, 3),
        ("nzero",   0x8000000000000000, 0, 7),
        ("denmin",  0x0000000000000001, 4, 1),
        ("denmax",  0x800FFFFFFFFFFFFF, 7, 2),
        ("pinf",    0x7FF0000000000000, 2, 0),
        ("ninf",    0xFFF0000000000000, 6, 4),
        ("qnan",    0x7FF8123456789ABC, 1, 9),
        ("snan",    0xFFF123456789ABCD, 3, 3),
    ]
    for tag, u64, top, off in f64_cases:
        fsw_l = 0x0040 if tag == "snan" else 0
        _add("fldl_%s" % tag, "x87_fldl", top=top, fsw_low=fsw_l,
             st_ne=[True] * 4 + [False] * 4, off=off, payload=u64.to_bytes(8, "little"))
    _add("fldl_of", "x87_fldl", top=7, st_ne=[True] * 8, off=0, payload=(0x3FF0000000000000).to_bytes(8, "little"), note="Q3")

    f80_cases = [
        ("norm",   V_POS_NORM,   0, 0),
        ("pzero",  V_POS_ZERO,   7, 3),
        ("nzero",  V_NEG_ZERO,   3, 1),
        ("denorm", V_POS_DENORM, 4, 5),
        ("pden",   V_NEG_PDEN,   2, 7),
        ("inf",    V_NEG_INF,    0, 2),
        ("qnan",   V_POS_QNAN,   7, 9),
        ("snan",   V_NEG_SNAN,   3, 0),  # fldt does NOT quiet SNaN or set IE!
        ("pnan",   V_POS_PNAN_Q, 5, 4),  # unsupported pattern copied verbatim
        ("pinf",   V_NEG_PINF,   1, 6),
        ("unnorm", V_POS_UNNORM, 6, 3),
    ]
    for tag, (e, s), top, off in f80_cases:
        p10 = s.to_bytes(8, "little") + e.to_bytes(2, "little")
        _add("fldt_%s" % tag, "x87_fldt", top=top, st_ne=[True] * 4 + [False] * 4, off=off, payload=p10)
        _add("fstpt_%s" % tag, "x87_fstpt", top=top, st_ne=[True] * 4 + [False] * 4, st_over={0: (e, s)}, off=off)
    _add("fldt_of", "x87_fldt", top=0, st_ne=[True] * 8, off=0,
         payload=V_POS_NORM[1].to_bytes(8, "little") + V_POS_NORM[0].to_bytes(2, "little"), note="Q3")
    _add("fstpt_uf", "x87_fstpt", top=7, st_ne=[False] + [True] * 7, off=3, note="Q3")

    # ------------------------------------------------------------------
    # 6. FILD (16, 32, 64-bit signed integers)
    # ------------------------------------------------------------------
    for tag, v, top, off in [("zero", 0, 0, 0), ("pos1", 1, 7, 1), ("neg1", 0xFFFF, 3, 3),
                             ("max", 0x7FFF, 5, 2), ("min", 0x8000, 2, 5)]:
        _add("filds_%s" % tag, "x87_filds", top=top, st_ne=[True] * 4 + [False] * 4, off=off, payload=v.to_bytes(2, "little"))
    _add("filds_of", "x87_filds", top=0, st_ne=[True] * 8, off=0, payload=(42).to_bytes(2, "little"), note="Q3")

    for tag, v, top, off in [("zero", 0, 0, 0), ("pos", 0x12345678, 7, 1), ("neg1", 0xFFFFFFFF, 3, 3),
                             ("max", 0x7FFFFFFF, 4, 2), ("min", 0x80000000, 6, 5)]:
        _add("fildl_%s" % tag, "x87_fildl", top=top, st_ne=[True] * 4 + [False] * 4, off=off, payload=v.to_bytes(4, "little"))
    _add("fildl_of", "x87_fildl", top=7, st_ne=[True] * 8, off=0, payload=(42).to_bytes(4, "little"), note="Q3")

    for tag, v, top, off in [("zero", 0, 0, 0), ("pos", 0x0123456789ABCDEF, 7, 1), ("neg1", 0xFFFFFFFFFFFFFFFF, 3, 3),
                             ("max", 0x7FFFFFFFFFFFFFFF, 4, 2), ("min", 0x8000000000000000, 5, 5)]:
        _add("fildll_%s" % tag, "x87_fildll", top=top, st_ne=[True] * 4 + [False] * 4, off=off, payload=v.to_bytes(8, "little"))
    _add("fildll_of", "x87_fildll", top=3, st_ne=[True] * 8, off=0, payload=(42).to_bytes(8, "little"), note="Q3")

    # ------------------------------------------------------------------
    # 7. FABS and FCHS (all classes including NaN/SNaN/denormal/pseudo-denormal/unsupported + underflow)
    # ------------------------------------------------------------------
    for fn, pfx in (("x87_fabs", "fabs"), ("x87_fchs", "fchs")):
        for tag, val, top in [
            ("pnorm", V_POS_NORM, 0), ("nnorm", V_NEG_NORM, 7),
            ("pzero", V_POS_ZERO, 3), ("nzero", V_NEG_ZERO, 4),
            ("nden",  V_NEG_DENORM, 2), ("npden", V_NEG_PDEN, 5),
            ("ninf",  V_NEG_INF, 1), ("nsnan", V_NEG_SNAN, 6), ("nunnorm", V_NEG_UNNORM, 0),
        ]:
            _add("%s_%s" % (pfx, tag), fn, top=top, st_ne=[True] * 4 + [False] * 4,
                 st_over={0: val}, fsw_low=0x4700 if top == 0 else 0)
        _add("%s_uf" % pfx, fn, top=3, st_ne=[False] + [True] * 7, note="Q3")

    # ------------------------------------------------------------------
    # 8. Constants (Q4): fld1, fldz, and 5 rounded constants x 4 RC modes + overflow
    # ------------------------------------------------------------------
    for fn, pfx in (("x87_fld1", "fld1"), ("x87_fldz", "fldz")):
        for rc_name, rc in (("rn", 0), ("rd", 1), ("ru", 2), ("rz", 3)):
            cw = (FCW_DEFAULT & ~0x0C00) | (rc << 10)
            _add("%s_%s" % (pfx, rc_name), fn, fcw=cw, top=(0, 7, 3, 5)[rc], st_ne=[True] * 4 + [False] * 4)
        _add("%s_of" % pfx, fn, top=0, st_ne=[True] * 8, note="Q3")

    for cname in ("fldl2t", "fldl2e", "fldpi", "fldlg2", "fldln2"):
        fn = "x87_" + cname
        for rc_name, rc in (("rn", 0), ("rd", 1), ("ru", 2), ("rz", 3)):
            cw = (FCW_DEFAULT & ~0x0C00) | (rc << 10)
            _add("%s_%s" % (cname, rc_name), fn, fcw=cw, top=(0, 7, 3, 5)[rc],
                 st_ne=[True] * 4 + [False] * 4, fsw_low=0x0200, note="Q4")
        _add("%s_of" % cname, fn, top=7, st_ne=[True] * 8, note="Q3")

    # ------------------------------------------------------------------
    # 9. X2: FLDCW (Q5 reserved bits + unmasking), FNSTCW, FNSTSW (%ax and mem), FNCLEX, FNINIT
    # ------------------------------------------------------------------
    q5_words = [
        ("default", 0x037F),
        ("all0",    0x0000),
        ("all1",    0xFFFF),
        ("bit6_0",  0x033F),
        ("bit7_1",  0x03FF),
        ("bit12_1", 0x137F),
        ("bit13_1", 0x237F),
        ("bit14_1", 0x437F),
        ("bit15_1", 0x837F),
        ("pc01",    0x017F),
        ("rc_all",  0x0F7F),
    ]
    for tag, w in q5_words:
        _add("q5_fldcw_%s" % tag, "x87_fldcw", top=3, st_ne=[True] * 4 + [False] * 4,
             off=2, payload=w.to_bytes(2, "little"), note="Q5")
    # FLDCW unmasking a pre-flagged IE=1 (must NOT fault on fldcw itself; updates ES=1, B=1)
    _add("fldcw_unmask_ie", "x87_fldcw", fcw=0x037F, top=3, fsw_low=0x0001,
         off=0, payload=(0x037E).to_bytes(2, "little"), note="Q9")
    # FLDCW + FWAIT unmasking IE=1 -> MUST fault SIGFPE
    _add("fldcw_unmask_wait", "x87_fldcw_wait", fcw=0x037F, top=3, fsw_low=0x0001,
         off=0, payload=(0x037E).to_bytes(2, "little"), note="Q9")

    _add("fnstcw_def", "x87_fnstcw", fcw=0x037F, top=0, off=0, fill=0xA5)
    _add("fnstcw_rc",  "x87_fnstcw", fcw=0x1E7E, top=7, off=5, fill=0xA5)
    _add("fnstsw_ax_0", "x87_fnstsw_ax", top=0, fsw_low=0x453F, rax=0x1122334455667788)
    _add("fnstsw_ax_7", "x87_fnstsw_ax", top=7, fsw_low=0x0241, rax=0xAABBCCDDEEFF0011)
    _add("fnstsw_m_0",  "x87_fnstsw_m",  top=3, fsw_low=0x4755, off=3, fill=0xA5)

    _add("fnclex_all",  "x87_fnclex", fcw=0x037F, top=5, fsw_low=0x80FF)
    _add("fnclex_unm",  "x87_fnclex", fcw=0x037E, top=2, fsw_low=0x8081)  # no-wait even with unmasked pending!
    _add("fninit_p5",   "x87_fninit", fcw=0x0F7E, top=5, fsw_low=0xC7FF, st_ne=[True] * 8)

    # ------------------------------------------------------------------
    # 10. FXAM (Q8: every class, both signs, pseudo-denormal, all unsupported) & Q2 (stale sign)
    # ------------------------------------------------------------------
    fxam_cases = [
        ("pos_norm",   V_POS_NORM,   True,  0),
        ("neg_norm",   V_NEG_NORM,   True,  7),
        ("pos_zero",   V_POS_ZERO,   True,  3),
        ("neg_zero",   V_NEG_ZERO,   True,  4),
        ("pos_denorm", V_POS_DENORM, True,  2),
        ("neg_denorm", V_NEG_DENORM, True,  5),
        ("pos_pden0",  V_POS_PDEN0,  True,  0),  # Q8: pseudo-denormal frac=0
        ("neg_pden",   V_NEG_PDEN,   True,  7),  # Q8: pseudo-denormal frac!=0
        ("pos_inf",    V_POS_INF,    True,  1),
        ("neg_inf",    V_NEG_INF,    True,  6),
        ("pos_qnan",   V_POS_QNAN,   True,  3),
        ("neg_snan",   V_NEG_SNAN,   True,  0),
        ("pos_pnan_q", V_POS_PNAN_Q, True,  7),  # Q8: unsupported pseudo-QNaN
        ("neg_pnan_s", V_NEG_PNAN_S, True,  2),  # Q8: unsupported pseudo-SNaN
        ("pos_pinf",   V_POS_PINF,   True,  4),  # Q8: unsupported pseudo-inf
        ("neg_pinf",   V_NEG_PINF,   True,  5),  # Q8: unsupported pseudo-inf
        ("pos_unnorm", V_POS_UNNORM, True,  1),  # Q8: unsupported unnormal
        ("neg_unnorm", V_NEG_UNNORM, True,  6),  # Q8: unsupported unnormal
        ("empty_pos",  V_POS_NORM,   False, 0),  # Empty with + sign bit
        ("empty_neg",  V_NEG_NORM,   False, 7),  # Empty with - sign bit
    ]
    for tag, val, ne, top in fxam_cases:
        _add("q8_fxam_%s" % tag, "x87_fxam", top=top, st_ne=[ne, True, False, True, False, True, False, True],
             st_over={0: val}, fsw_low=0x4700, note="Q8")

    # Q2: two-instruction sequences (fstp then fxam, fninit then fxam) with stale + and - signs
    _add("q2_fstp_fxam_neg", "x87_q2_fstp_fxam", top=3,
         st_ne=[True, False, True, False, False, False, False, False],
         st_over={0: V_POS_NORM, 1: V_NEG_NORM}, note="Q2")
    _add("q2_fstp_fxam_pos", "x87_q2_fstp_fxam", top=7,
         st_ne=[True, False, True, False, False, False, False, False],
         st_over={0: V_NEG_NORM, 1: V_POS_NORM}, note="Q2")
    # fninit sets TOP=0 and empties all tags; R0 is ST((0 - top) & 7) before fninit!
    # At top=3, ST(5) is physical R0!
    _add("q2_fninit_fxam_neg", "x87_q2_fninit_fxam", top=3,
         st_ne=[True] * 8, st_over={5: V_NEG_NORM, 0: V_POS_NORM}, note="Q2")
    _add("q2_fninit_fxam_pos", "x87_q2_fninit_fxam", top=3,
         st_ne=[True] * 8, st_over={5: V_POS_NORM, 0: V_NEG_NORM}, note="Q2")

    # ------------------------------------------------------------------
    # 11. FNSTENV and FLDENV (Q6: tag recomputation + upper 16 bits + masking)
    # ------------------------------------------------------------------
    # FNSTENV with mixed register classes and unmasked FCW (stores pre-masking FCW, then masks FCW[5:0])
    mixed_st = {
        0: V_POS_NORM,    # valid 00
        1: V_POS_ZERO,    # zero 01
        2: V_NEG_INF,     # special 10
        3: V_POS_QNAN,    # special 10
        4: V_POS_DENORM,  # special 10
        5: V_NEG_PDEN,    # special 10
        6: V_POS_UNNORM,  # special 10
        7: V_NEG_NORM,    # empty 11
    }
    _add("q6_fnstenv_unmasked", "x87_fnstenv", fcw=0x0360, top=0, fsw_low=0x4200,
         st_ne=[True, True, True, True, True, True, True, False], st_over=mixed_st,
         off=4, fill=0xA5, check_env=1, note="Q6")
    _add("q6_fnstenv_top3", "x87_fnstenv", fcw=0x0B7D, top=3, fsw_low=0x8082,  # unmasked DE pending: no-wait!
         st_ne=[True, False, True, True, False, True, True, True], st_over=mixed_st,
         off=0, fill=0xA5, check_env=1, note="Q6")

    # FLDENV (Q6): load disagreeing 2-bit tags (00 over zeros/specials, 01 over normals, 11 over normal)
    # and check POST's fnstenv recomputed 16-bit FTW!
    # Put 0x0000 (all valid 00) in FTW except R7=11 (0xC000) -> hardware must recompute R1=01, R2..6=10, R7=11!
    env_disagree = (
        (0x037F).to_bytes(2, "little") + b"\x00\x00" +
        (0x4200).to_bytes(2, "little") + b"\x00\x00" +  # TOP=0, C3=1, C1=1
        (0xC000).to_bytes(2, "little") + b"\x00\x00" +  # R0..6=00 (all claim valid!), R7=11 (empty)
        bytes(16)
    )
    _add("q6_fldenv_retag_all00", "x87_fldenv", fcw=0x037F, top=0,
         st_ne=[False] * 8, st_over=mixed_st, off=4, payload=env_disagree, fill=0xA5, check_env=1, note="Q6")

    # Load 0x5555 (all claim ZERO 01B!) over mixed_st -> R0,R7 must become 00 (valid), R1=01, R2..6=10!
    env_all01 = (
        (0x0F7F).to_bytes(2, "little") + b"\xff\xff" +
        (0x1800).to_bytes(2, "little") + b"\xff\xff" +  # TOP=3
        (0x5555).to_bytes(2, "little") + b"\xff\xff" +
        bytes(16)
    )
    _add("q6_fldenv_retag_all01", "x87_fldenv", fcw=0x037F, top=0,
         st_ne=[False] * 8, st_over=mixed_st, off=0, payload=env_all01, fill=0xA5, check_env=1, note="Q6")

    # FLDENV loading unmasked pending exception (no fault on fldenv itself; fldenv+fwait faults!)
    env_unm = (
        (0x037D).to_bytes(2, "little") + b"\xff\xff" +  # DM=0
        (0x8082).to_bytes(2, "little") + b"\xff\xff" +  # DE=1, ES=1, B=1, TOP=0
        (0xFFFF).to_bytes(2, "little") + b"\xff\xff" +
        bytes(16)
    )
    _add("fldenv_unmask_nofault", "x87_fldenv", top=3, off=0, payload=env_unm, check_env=1, note="Q9")
    _add("fldenv_unmask_wait",    "x87_fldenv_wait", top=3, off=0, payload=env_unm, note="Q9")

    # ------------------------------------------------------------------
    # 12. FWAIT (clean, masked pending, unmasked pending -> SIGFPE)
    # ------------------------------------------------------------------
    _add("fwait_clean",    "x87_fwait", fcw=0x037F, top=3, fsw_low=0x0000)
    _add("fwait_masked",   "x87_fwait", fcw=0x037F, top=3, fsw_low=0x003F)  # all flagged, all masked -> NO fault
    _add("fwait_unmasked", "x87_fwait", fcw=0x037D, top=3, fsw_low=0x8082, note="Q9")  # DE unmasked -> SIGFPE!

    # ------------------------------------------------------------------
    # 13. Q7: MMX writes, MMX store, EMMS -> bits 79:64 via fxsave64 AND fstpt
    # ------------------------------------------------------------------
    # At top=3, physical R0 is ST(5) and physical R1 is ST(6) before MMX sets TOP=0!
    q7_over = {5: (0x3FFF, 0x1122334455667788), 6: (0x4005, 0xAABBCCDDEEFF0011)}
    _add("q7_movq_ld", "x87_q7_movq_ld_mm0", top=3, st_ne=[False] * 8, st_over=q7_over,
         off=8, payload=(0xDEADBEEFCAFEBABE).to_bytes(8, "little"), check_q7=1, note="Q7")
    _add("q7_movd_ld", "x87_q7_movd_ld_mm0", top=5, st_ne=[True, False, True, False, False, False, False, False],
         st_over={3: (0x4001, 0x9988776655443322), 4: (0x4002, 0x123456789ABCDEF0)},
         rax=0x5555555513572468, check_q7=1, note="Q7")
    _add("q7_movq_st", "x87_q7_movq_st_mm0", top=3, st_ne=[False] * 8, st_over=q7_over,
         off=8, fill=0xA5, check_q7=1, note="Q7")
    _add("q7_emms", "x87_q7_emms", top=5, st_ne=[True] * 8,
         st_over={3: (0x4001, 0x9988776655443322)}, note="Q7")

    # ------------------------------------------------------------------
    # 14. Q9: FLDL and FLDS of a denormal with DM=0 (unmasked):
    #     - alone (fxsave64 reads whether TOP decremented & normalized value pushed!)
    #     - followed by fwait (must deliver SIGFPE!)
    #     - negative control: FLDL of a normal with DM=0 + fwait (must NOT fault!)
    # ------------------------------------------------------------------
    _add("q9_fldl_den_dm0", "x87_fldl", fcw=0x037D, top=4, st_ne=[True, True, False, False, False, False, False, False],
         off=0, payload=(0x0000000000000001).to_bytes(8, "little"), note="Q9")
    _add("q9_flds_den_dm0", "x87_flds", fcw=0x037D, top=4, st_ne=[True, True, False, False, False, False, False, False],
         off=0, payload=(0x00000001).to_bytes(4, "little"), note="Q9")
    _add("q9_fldl_den_dm0_wait", "x87_q9_fldl_wait", fcw=0x037D, top=4,
         st_ne=[True, True, False, False, False, False, False, False],
         off=0, payload=(0x0000000000000001).to_bytes(8, "little"), note="Q9")
    _add("q9_flds_den_dm0_wait", "x87_q9_flds_wait", fcw=0x037D, top=4,
         st_ne=[True, True, False, False, False, False, False, False],
         off=0, payload=(0x00000001).to_bytes(4, "little"), note="Q9")
    _add("q9_fldl_norm_dm0_wait_ok", "x87_q9_fldl_wait", fcw=0x037D, top=4,
         st_ne=[True, True, False, False, False, False, False, False],
         off=0, payload=(0x3FF0000000000000).to_bytes(8, "little"), note="Q9")

    # ------------------------------------------------------------------
    # 15. Second-form confirmation rows for MISSED Q1 & Q3 predictions, plus Q8 CC completeness
    #     (appended after original 464 rows so no existing row is perturbed)
    # ------------------------------------------------------------------
    # Q1: confirm underflow clears pre-seeded C1=1 -> 0 even when condition is FALSE, and
    # non-faulting fcmovCC preserves C1=1 alongside printed C3/C2/C0 across extra registers/opcodes.
    ne_st3_e = [True] * 8; ne_st3_e[3] = False
    ne_st0_e = [False] + [True] * 7
    ne_st5_e = [True] * 8; ne_st5_e[5] = False
    _add("q1_fcmovne_st3_f_srce_c1", "x87_fcmovne_st3", top=5, fsw_low=0x4700, st_ne=ne_st3_e, flags=ZF_BIT, note="Q1")
    _add("q1_fcmovb_st4_f_dste_c1",  "x87_fcmovb_st4",  top=2, fsw_low=0x4700, st_ne=ne_st0_e, flags=0, note="Q1")
    _add("q1_fcmovu_st5_t_srce_c1",  "x87_fcmovu_st5",  top=6, fsw_low=0x4700, st_ne=ne_st5_e, flags=PF_BIT, note="Q1")
    _add("q1_fcmovnb_st6_f_full_c1", "x87_fcmovnb_st6", top=1, fsw_low=0x4700, st_ne=[True] * 8, flags=CF_BIT, note="Q1")
    _add("q1_fcmovnbe_st7_t_full_c1", "x87_fcmovnbe_st7", top=4, fsw_low=0x4700, st_ne=[True] * 8, flags=PF_BIT, note="Q1")

    # Q3: second and third distinct opcodes (D9 C5, D9 C0) at TOP=3 and TOP=7 with pre-seeded C1=1,
    # confirming simultaneous target-full + source-empty actively clears C1 -> 0 (underflow precedence).
    ne_st5_both = [True, True, True, True, True, False, True, True]
    ne_st0_both = [False, True, True, True, True, True, True, True]
    _add("q3_fld_st5_of_and_uf", "x87_fld_st5", top=3, fsw_low=0x4700, st_ne=ne_st5_both, note="Q3")
    _add("q3_fld_st0_of_and_uf", "x87_fld_st0", top=7, fsw_low=0x0200, st_ne=ne_st0_both, note="Q3")

    # Q8: print undefined C0/C2/C3 (and defined C1=1->0 or preserved C1) from fsw_low=0x4700 across remaining families
    _add("q8_cc_fld_st1",  "x87_fld_st1",  top=3, fsw_low=0x4700, st_ne=[True] * 7 + [False], note="Q8")
    _add("q8_cc_fstp_st1", "x87_fstp_st1", top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4, note="Q8")
    _add("q8_cc_fldl",     "x87_fldl",     top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4,
         off=0, payload=(0x3FF0000000000000).to_bytes(8, "little"), note="Q8")
    _add("q8_cc_fldt",     "x87_fldt",     top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4,
         off=0, payload=V_POS_NORM[1].to_bytes(8, "little") + V_POS_NORM[0].to_bytes(2, "little"), note="Q8")
    _add("q8_cc_fstpt",    "x87_fstpt",    top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4, off=0, note="Q8")
    _add("q8_cc_filds",    "x87_filds",    top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4,
         off=0, payload=(7).to_bytes(2, "little"), note="Q8")
    _add("q8_cc_fildl",    "x87_fildl",    top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4,
         off=0, payload=(7).to_bytes(4, "little"), note="Q8")
    _add("q8_cc_fildll",   "x87_fildll",   top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4,
         off=0, payload=(7).to_bytes(8, "little"), note="Q8")
    _add("q8_cc_fld1",     "x87_fld1",     top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4, note="Q8")
    _add("q8_cc_fldz",     "x87_fldz",     top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4, note="Q8")
    _add("q8_cc_fldcw",    "x87_fldcw",    top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4,
         off=0, payload=(0x037F).to_bytes(2, "little"), note="Q8")
    _add("q8_cc_fnstcw",   "x87_fnstcw",   top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4, off=0, note="Q8")
    _add("q8_cc_fnclex",   "x87_fnclex",   top=3, fsw_low=0xC7FF, st_ne=[True] * 4 + [False] * 4, note="Q8")
    _add("q8_cc_fwait",    "x87_fwait",    top=3, fsw_low=0x4700, st_ne=[True] * 4 + [False] * 4, note="Q8")


def _row_eq(a, b, check_env, check_q7):
    if a["fault"] != b["fault"]:
        return False
    if a["fault"] != FAULT_NONE:
        return a["mem"] == b["mem"]
    if a["fcw"] != b["fcw"] or a["ftw_byte"] != b["ftw_byte"] or a["rax"] != b["rax"]:
        return False
    if (a["fsw"] & a["fsw_mask"]) != (b["fsw"] & a["fsw_mask"]):
        return False
    if a["st_regs"] != b["st_regs"]:
        return False
    for idx in range(64):
        if (a["mem_mask"] >> idx) & 1 and a["mem"][idx] != b["mem"][idx]:
            return False
    if check_env and a["env12"] != b["env12"]:
        return False
    if check_q7 and a["q7_st"] != b["q7_st"]:
        return False
    return True


def disagreements(defect):
    out = []
    for r in ROWS:
        bad_res = rule(r["kind"], r["arg"], r["fcw"], r["fsw"], r["ftw_byte"],
                       r["st_regs"], r["flags"], r["rax"], r["mem"], r["off"], defect=defect)
        if not _row_eq(r["want"], bad_res, r["check_env"], r["check_q7"]):
            out.append(r["name"])
    return out


# ============================================================================
# Assembly generator (`--asm`)
# ============================================================================

ASM_HEADER = """/* hwprobe/x87_ops.S — D640 (row 309, O4): x87 X1 and X2 forms plus Q2/Q7/Q9 probes.
   GENERATED by `mk_x87_rows.py --asm`; its selftest refuses a committed copy that differs,
   and `x87_probe.c` refuses the run unless each function's bytes at `_at` are the declared ones. */

#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif

        .text

#define PRE                          \\
        pushq %rbx;                  \\
        movq %rdi, %r11;             \\
        leaq 1120(%r11), %rbx;       \\
        addq 1112(%r11), %rbx;       \\
        subq $8, %rsp;               \\
        stmxcsr (%rsp);              \\
        fxrstor64 0(%r11);           \\
        movq 1096(%r11), %rax;       \\
        pushfq;                      \\
        popq %r10;                   \\
        andq $-0x8d6, %r10;          \\
        movq 1080(%r11), %rsi;       \\
        andq $0x8d5, %rsi;           \\
        orq %rsi, %r10;              \\
        pushq %r10;                  \\
        popfq

#define POST                         \\
        pushfq;                      \\
        popq %r10;                   \\
        movq %r10, 1088(%r11);       \\
        movq %rax, 1104(%r11);       \\
        fxsave64 512(%r11);          \\
        fnstenv 1024(%r11);          \\
        fninit;                      \\
        ldmxcsr (%rsp);              \\
        addq $8, %rsp;               \\
        popq %rbx;                   \\
        ret

#define POST_Q7                      \\
        pushfq;                      \\
        popq %r10;                   \\
        movq %r10, 1088(%r11);       \\
        movq %rax, 1104(%r11);       \\
        fxsave64 512(%r11);          \\
        fnstenv 1024(%r11);          \\
        fstpt 1056(%r11);            \\
        fstpt 1066(%r11);            \\
        fninit;                      \\
        ldmxcsr (%rsp);              \\
        addq $8, %rsp;               \\
        popq %rbx;                   \\
        ret

#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):
#define UDAT(name) AT(name)
"""


def asm():
    out = [ASM_HEADER]
    for fn, _kind, _arg, att, bs, post in OPS:
        spaced = " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))
        lbl = "UDAT" if ";" in att else "AT"
        out.append("\nFN(%s)\n        PRE\n%s(%s_at)\n        %-36s/* %s */\n        %s\n" % (fn, lbl, fn, att, spaced, post))
    return "".join(out)


# ============================================================================
# Stage 2 Lean state-pin generator (`--anchors-state`, `--check-anchors-state`)
# ============================================================================

ANCHORS_STATE_PATH = os.path.join(os.path.dirname(HERE), "Tests", "AnchorsX87State.lean")
ANCHORS_STATE_BEGIN = "-- ⟦D641 X87 STATE PINS BEGIN — GENERATED by hwprobe/mk_x87_rows.py --anchors-state; change mk_x87_rows.py and regenerate⟧"
ANCHORS_STATE_END = "-- ⟦D641 X87 STATE PINS END⟧"

# (row_name, theorem_name, lean_instr, expected_op_bytes)
Q7_STATE_PINS = [
    ("q7_movq_ld", "d641_q7_movq_ld_pin", "⟨.mmovqld .m0 { base := some .rbx }, 3⟩", "0f6f03"),
    ("q7_movd_ld", "d641_q7_movd_ld_pin", "⟨.mmovg true .d .m0 .rax, 3⟩",            "0f6ec0"),
    ("q7_movq_st", "d641_q7_movq_st_pin", "⟨.mmovqst { base := some .rbx } .m0, 3⟩", "0f7f03"),
    ("q7_emms",    "d641_q7_emms_pin",    "⟨.emms, 2⟩",                              "0f77"),
]


def _ftw_byte_to_fptag(ftw_byte):
    """Map FXSAVE 8-bit abridged FTW (bit p = 1 iff R[p] non-empty) to 16-bit fpTag (00 valid, 11 empty)."""
    tag = 0
    for p in range(8):
        if not ((ftw_byte >> p) & 1):
            tag |= 3 << (2 * p)
    return tag


def _st_to_phys(st_regs, top):
    """Convert stack-order ST(0..7) list of (hi16, lo64) to physical-order R0..R7."""
    return [st_regs[(p - top) % 8] for p in range(8)]


def anchors_state():
    """Emit Tests/AnchorsX87State.lean whole from the four Q7 silicon-refereed rows in ROWS."""
    by_name = {r["name"]: r for r in ROWS}
    op_bytes = {o[0]: o[4] for o in OPS}
    lines = [
        "/-",
        "# Tests.AnchorsX87State — D641 (row 309, Stage 2): x87 upper state (`Cpu.x87`) pinned against Q7 silicon rows",
        "",
        "GENERATED WHOLE by `hwprobe/mk_x87_rows.py --anchors-state` (`--check-anchors-state` gates it byte for byte).",
        "No value below is typed by hand: the four Q7 rows (`q7_movq_ld`, `q7_movd_ld`, `q7_movq_st`, `q7_emms`) are the",
        "exact rows derived twice in `mk_x87_rows.py` and confirmed bit-for-bit on Intel Core i7-8700B and AMD EPYC 7763",
        "(D640 run 50660656423, 485 rows, 0 disagreements). Each pin compares all eight physical registers' 80 bits",
        "(`mm0..mm7` and `x87.hi0..hi7`), the tag word (`fpTag`, where FXSAVE supplies the 8-bit abridged tag byte —",
        "empty vs non-empty — and the generator expands each bit to 2-bit `00` non-empty / `11` empty), TOP (`fpTop`),",
        "`fcw`, `fsw` (and `fswFull` with derived TOP, ES, and B), RAX, the memory quadword, `ms.isNone`, and `rip`.",
        "Beside them stand `setMm_x87_hi`, `setMm_x87_fields` (field-named per register), and `fswFull_top_es_b`.",
        "",
        "LANE. Personal lane, public sources only.",
        "-/",
        "import X86",
        "",
        "namespace X86.Tests.X87State",
        "open X86",
        "",
        "/-- Base address for Q7 memory operands in the model's total memory. -/",
        "private def q7Base : BitVec 64 := 0x2000",
        "",
        "/-- Construct the pre-state of a Q7 row at RIP 0x400000 with physical registers R0..R7 (80 bits each),",
        "tag word (expanded from FXSAVE's 8-bit abridged tag byte by the generator: `00` non-empty, `11` empty),",
        "TOP, FCW, FSW (bits 15, 13:11, and 7 zero), RAX, and memory quadword at `q7Base + off`. -/",
        "private def q7Pre",
        "    (m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64)",
        "    (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16)",
        "    (fpTag : BitVec 16) (fpTop : BitVec 3) (fcw fsw : BitVec 16)",
        "    (rax off memQ : BitVec 64) : Cpu :=",
        "  let addr := q7Base + off",
        "  let c : Cpu := {",
        "    regs := (({} : Regs).set .rbx addr).set .rax rax,",
        "    rip := 0x400000,",
        "    mmx := { mm0 := m0, mm1 := m1, mm2 := m2, mm3 := m3,",
        "             mm4 := m4, mm5 := m5, mm6 := m6, mm7 := m7,",
        "             fpTag := fpTag, fpTop := fpTop },",
        "    x87 := { hi0 := h0, hi1 := h1, hi2 := h2, hi3 := h3,",
        "             hi4 := h4, hi5 := h5, hi6 := h6, hi7 := h7,",
        "             fcw := fcw, fsw := fsw },",
        "    oracle := Oracle.zero",
        "  }",
        "  c.writeMem .q addr memQ",
        "",
        "/-- A Q7 row agrees when the step did not halt, RIP moved by `len`, all eight physical registers match on",
        "all 80 bits (bits 79:64 in `x87.hi*` and bits 63:0 in `mmx.mm*`), `fpTag` (generator-expanded `00`/`11`",
        "from FXSAVE's 8-bit abridged tag byte), `fpTop`, `fcw`, `fsw`, `fswFull`, RAX, and the memory quadword at",
        "`q7Base + off` all equal the silicon row's post-state. -/",
        "private def q7Agrees (t : Cpu) (len : Nat)",
        "    (wm0 wm1 wm2 wm3 wm4 wm5 wm6 wm7 : BitVec 64)",
        "    (wh0 wh1 wh2 wh3 wh4 wh5 wh6 wh7 : BitVec 16)",
        "    (wTag : BitVec 16) (wTop : BitVec 3) (wFcw wFsw wFswFull : BitVec 16)",
        "    (wRax off wMemQ : BitVec 64) : Bool :=",
        "  t.ms.isNone && t.rip == 0x400000 + BitVec.ofNat 64 len",
        "    && (t.x87.hi0 ++ t.mmx.mm0) == (wh0 ++ wm0)",
        "    && (t.x87.hi1 ++ t.mmx.mm1) == (wh1 ++ wm1)",
        "    && (t.x87.hi2 ++ t.mmx.mm2) == (wh2 ++ wm2)",
        "    && (t.x87.hi3 ++ t.mmx.mm3) == (wh3 ++ wm3)",
        "    && (t.x87.hi4 ++ t.mmx.mm4) == (wh4 ++ wm4)",
        "    && (t.x87.hi5 ++ t.mmx.mm5) == (wh5 ++ wm5)",
        "    && (t.x87.hi6 ++ t.mmx.mm6) == (wh6 ++ wm6)",
        "    && (t.x87.hi7 ++ t.mmx.mm7) == (wh7 ++ wm7)",
        "    && t.mmx.fpTag == wTag && t.mmx.fpTop == wTop",
        "    && t.x87.fcw == wFcw && t.x87.fsw == wFsw && t.fswFull == wFswFull",
        "    && t.getReg .q .rax == wRax && t.readMem .q (q7Base + off) == wMemQ",
        "",
        ANCHORS_STATE_BEGIN,
    ]
    for rname, thm, instr, want_bs in Q7_STATE_PINS:
        r = by_name[rname]
        got_bs = op_bytes[r["fn"]]
        if got_bs != want_bs:
            raise SystemExit("anchors_state: %s op bytes %s != %s" % (rname, got_bs, want_bs))
        ins_len = len(bytearray.fromhex(want_bs))
        w = r["want"]
        in_top = (r["fsw"] >> 11) & 7
        w_top = (w["fsw"] >> 11) & 7
        in_phys = _st_to_phys(r["st_regs"], in_top)
        w_phys = _st_to_phys(w["st_regs"], w_top)
        in_tag = _ftw_byte_to_fptag(r["ftw_byte"])
        w_tag = _ftw_byte_to_fptag(w["ftw_byte"])
        in_fsw = r["fsw"] & 0x477F
        w_fsw = w["fsw"] & 0x477F
        off = r["off"]
        in_memq = int.from_bytes(r["mem"][off:off + 8], "little")
        w_memq = int.from_bytes(w["mem"][off:off + 8], "little")
        in_mm = " ".join("0x%016x" % lo for (_hi, lo) in in_phys)
        in_hi = " ".join("0x%04x" % hi for (hi, _lo) in in_phys)
        w_mm = " ".join("0x%016x" % lo for (_hi, lo) in w_phys)
        w_hi = " ".join("0x%04x" % hi for (hi, _lo) in w_phys)
        lines += [
            "",
            "/-- D641 Q7 silicon pin: `%s` (`%s`, %d bytes, D640 run 50660656423). -/" % (rname, want_bs, ins_len),
            "theorem %s :" % thm,
            "    q7Agrees (step %s (q7Pre" % instr,
            "      %s" % in_mm,
            "      %s" % in_hi,
            "      0x%04x %d 0x%04x 0x%04x 0x%016x 0x%x 0x%016x))" % (
                in_tag, in_top, r["fcw"], in_fsw, r["rax"], off, in_memq),
            "      %d" % ins_len,
            "      %s" % w_mm,
            "      %s" % w_hi,
            "      0x%04x %d 0x%04x 0x%04x 0x%04x 0x%016x 0x%x 0x%016x = true := by" % (
                w_tag, w_top, w["fcw"], w_fsw, w["fsw"], w["rax"], off, w_memq),
            "  decide",
        ]
    lines += [
        "",
        ANCHORS_STATE_END,
        "",
        "/-- D641 (Q7 universal): `Cpu.setMm m v` sets bits 79:64 of physical register `m` to `0xFFFF`",
        "and leaves every other physical register's bits 79:64 unchanged, for every machine state `s`. -/",
        "theorem setMm_x87_hi (s : Cpu) (m : MmReg) (v : BitVec 64) :",
        "    (s.setMm m v).x87.getHi m = 0xFFFF ∧",
        "    ∀ m' : MmReg, m' ≠ m → (s.setMm m v).x87.getHi m' = s.x87.getHi m' := by",
        "  constructor",
        "  · simp [Cpu.setMm]",
        "  · intro m' hne",
        "    simp [Cpu.setMm, hne.symm]",
        "",
        "/-- D641 N1 repair: name the physical `X87` field updated by each `Cpu.setMm` register, closing",
        "the register-exchange blind spot where swapping two registers in both `getHi` and `setHi`",
        "would pass `setMm_x87_hi` and the four `m0`-only pins. -/",
        "theorem setMm_x87_fields (s : Cpu) (v : BitVec 64) :",
        "    (s.setMm .m0 v).x87 = { s.x87 with hi0 := 0xFFFF } ∧",
        "    (s.setMm .m1 v).x87 = { s.x87 with hi1 := 0xFFFF } ∧",
        "    (s.setMm .m2 v).x87 = { s.x87 with hi2 := 0xFFFF } ∧",
        "    (s.setMm .m3 v).x87 = { s.x87 with hi3 := 0xFFFF } ∧",
        "    (s.setMm .m4 v).x87 = { s.x87 with hi4 := 0xFFFF } ∧",
        "    (s.setMm .m5 v).x87 = { s.x87 with hi5 := 0xFFFF } ∧",
        "    (s.setMm .m6 v).x87 = { s.x87 with hi6 := 0xFFFF } ∧",
        "    (s.setMm .m7 v).x87 = { s.x87 with hi7 := 0xFFFF } :=",
        "  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩",
        "",
        "/-- D641 N2 repair & derived ES/B: `X87.fswFull` inserts nonzero TOP (`3`) at bits 13:11 and",
        "derives ES (bit 7) and B (bit 15) from unmasked exceptions (`fsw = 0002H` DE flagged with",
        "`fcw = 037DH` DM=0 gives `9882H`; with `fcw = 037FH` DM=1 gives `1802H`). -/",
        "theorem fswFull_top_es_b :",
        "    ({ fsw := 0x0002#16, fcw := 0x037D#16 } : X87).fswFull 3 = 0x9882#16 ∧",
        "    ({ fsw := 0x0002#16, fcw := 0x037F#16 } : X87).fswFull 3 = 0x1802#16 := by",
        "  decide",
        "",
        "end X86.Tests.X87State",
        "",
    ]
    return "\n".join(lines)


def check_anchors_state(text, want):
    if ANCHORS_STATE_BEGIN not in text or ANCHORS_STATE_END not in text:
        return ["missing D641 anchor markers in Tests/AnchorsX87State.lean"]
    if text == want:
        return []
    gl, wl = text.splitlines(), want.splitlines()
    bad = [k for k in range(max(len(gl), len(wl))) if k >= len(gl) or k >= len(wl) or gl[k] != wl[k]]
    return ["%d line(s) differ from mk_x87_rows.py --anchors-state, first at line %d" % (len(bad), bad[0] + 1)]


# ============================================================================
# Stage 3a (D642): X87 constants table + X1 silicon pins (`Tests/AnchorsX87X1*.lean`)
# ============================================================================

X87OP_PATH = os.path.join(os.path.dirname(HERE), "X86", "X87Op.lean")
ANCHORS_X1_PATH = os.path.join(os.path.dirname(HERE), "Tests", "AnchorsX87X1.lean")
ANCHORS_X1_CMOV_PATH = os.path.join(os.path.dirname(HERE), "Tests", "AnchorsX87X1Cmov.lean")
ANCHORS_X2_PATH = os.path.join(os.path.dirname(HERE), "Tests", "AnchorsX87X2.lean")

X87_CONSTS_BEGIN = "-- ⟦D642 X87 CONSTANTS BEGIN — GENERATED by hwprobe/mk_x87_rows.py --x87-consts; do not edit⟧"
X87_CONSTS_END = "-- ⟦D642 X87 CONSTANTS END⟧"
ANCHORS_X1_BEGIN = "-- ⟦D642 X87 X1 PINS BEGIN — GENERATED by hwprobe/mk_x87_rows.py --anchors-x1; do not edit⟧"
ANCHORS_X1_END = "-- ⟦D642 X87 X1 PINS END⟧"
ANCHORS_X1_CMOV_BEGIN = "-- ⟦D642 X87 X1 CMOV PINS BEGIN — GENERATED by hwprobe/mk_x87_rows.py --anchors-x1-cmov; do not edit⟧"
ANCHORS_X1_CMOV_END = "-- ⟦D642 X87 X1 CMOV PINS END⟧"
ANCHORS_X2_BEGIN = "-- ⟦D643 X87 X2 PINS BEGIN — GENERATED by hwprobe/mk_x87_rows.py --anchors-x2; do not edit⟧"
ANCHORS_X2_END = "-- ⟦D643 X87 X2 PINS END⟧"

X1_KINDS = {
    "fld_st", "flds", "fldl", "fldt", "fstp_st", "fstpt",
    "filds", "fildl", "fildll",
    "fld1", "fldz", "fldpi", "fldl2t", "fldl2e", "fldlg2", "fldln2",
    "fxch_st", "fcmov", "fabs", "fchs",
}
X1_MEM_KINDS = {"flds", "fldl", "fldt", "fstpt", "filds", "fildl", "fildll"}
X2_KINDS = {
    "fldcw", "fnstcw", "fnstsw_ax", "fnstsw_m", "fxam", "fnstenv", "fldenv",
    "fwait", "fnclex", "fninit",
    "q2_fstp_fxam", "q2_fninit_fxam",
    "fldcw_wait", "fldenv_wait", "q9_fldl_wait", "q9_flds_wait",
}
X2_MEM_KINDS = {
    "fldcw", "fnstcw", "fnstsw_m", "fnstenv", "fldenv",
    "fldcw_wait", "fldenv_wait", "q9_fldl_wait", "q9_flds_wait",
}


def _extract_block(text, begin_marker, end_marker):
    if begin_marker not in text or end_marker not in text:
        return None
    i = text.index(begin_marker)
    j = text.index(end_marker) + len(end_marker)
    if j <= i:
        return None
    return text[i:j]


def x87_consts():
    """Generate the `constVal` table for `X86/X87Op.lean` from CONST_RULE (zero typed digits)."""
    lines = [
        X87_CONSTS_BEGIN,
        "/-- Exact (`fld1`, `fldz`) and RC-rounded (`fldpi`, `fldl2t`, `fldl2e`, `fldlg2`, `fldln2`)",
        "x87 constants, generated by `hwprobe/mk_x87_rows.py --x87-consts` from the 200-bit",
        "double-series derivation confirmed on Intel and AMD silicon (D640 Q4). `rc` is `FCW[11:10]`",
        "(`0` = RN, `1` = RD, `2` = RU, `3` = RZ); `FCW.PC` does not affect these constants. -/",
        "def constVal (c : X87Const) (rc : BitVec 2) : BitVec 16 × BitVec 64 :=",
        "  match c, rc with",
        "  | .one,  _ => (0x3FFF#16, 0x8000000000000000#64)",
        "  | .zero, _ => (0x0000#16, 0x0000000000000000#64)",
    ]
    for cname, key in [
        (".pi", "fldpi"),
        (".l2t", "fldl2t"),
        (".l2e", "fldl2e"),
        (".lg2", "fldlg2"),
        (".ln2", "fldln2"),
    ]:
        for rc in range(4):
            e, s = CONST_RULE[key][rc]
            lines.append("  | %-5s, %d#2 => (0x%04x#16, 0x%016x#64)" % (cname, rc, e, s))
    lines.append(X87_CONSTS_END)
    return "\n".join(lines)


def check_x87_consts(text, want):
    got = _extract_block(text, X87_CONSTS_BEGIN, X87_CONSTS_END)
    if got is None:
        return ["missing D642 X87 CONSTANTS markers in X86/X87Op.lean"]
    if got == want:
        return []
    gl, wl = got.splitlines(), want.splitlines()
    bad = [k for k in range(max(len(gl), len(wl))) if k >= len(gl) or k >= len(wl) or gl[k] != wl[k]]
    return ["%d line(s) differ from mk_x87_rows.py --x87-consts, first at block line %d" % (len(bad), bad[0] + 1)]


def _x1_row_to_op(r):
    op = OP_BY_FN[r["fn"]]
    kind, arg, bs = op[1], op[2], op[4]
    ins_len = len(bytearray.fromhex(bs))
    ea = "{ base := some .rbx }"
    if kind == "fld_st":
        expr = ".x87 (.fldSt %d)" % arg
    elif kind == "flds":
        expr = ".x87 (.fldMem .f32 %s)" % ea
    elif kind == "fldl":
        expr = ".x87 (.fldMem .f64 %s)" % ea
    elif kind == "fldt":
        expr = ".x87 (.fldMem .f80 %s)" % ea
    elif kind == "fstp_st":
        expr = ".x87 (.fstpSt %d)" % arg
    elif kind == "fstpt":
        expr = ".x87 (.fstpMem80 %s)" % ea
    elif kind == "filds":
        expr = ".x87 (.fild .i16 %s)" % ea
    elif kind == "fildl":
        expr = ".x87 (.fild .i32 %s)" % ea
    elif kind == "fildll":
        expr = ".x87 (.fild .i64 %s)" % ea
    elif kind in ("fld1", "fldz", "fldpi", "fldl2t", "fldl2e", "fldlg2", "fldln2"):
        cmap = {
            "fld1": ".one", "fldz": ".zero", "fldpi": ".pi",
            "fldl2t": ".l2t", "fldl2e": ".l2e", "fldlg2": ".lg2", "fldln2": ".ln2",
        }
        expr = ".x87 (.fldConst %s)" % cmap[kind]
    elif kind == "fxch_st":
        expr = ".x87 (.fxch %d)" % arg
    elif kind == "fcmov":
        cc, i = arg
        expr = ".x87 (.fcmov .%s %d)" % (cc, i)
    elif kind == "fabs":
        expr = ".x87 .fabs"
    elif kind == "fchs":
        expr = ".x87 .fchs"
    else:
        raise ValueError("not an X1 kind: %s" % kind)
    return expr, ins_len, kind, bs


def _x1_row_halts(r):
    w = r["want"]
    if (r["fsw"] & 0x3F) & (~r["fcw"] & 0x3F):
        return "pending"
    if (w["fsw"] & 0x3F) & (~w["fcw"] & 0x3F):
        return "raised"
    return None


def _emit_x1_helpers(include_mem=True):
    lines = [
        "private def x1Base : BitVec 64 := 0x2000",
        "private def x1XmmSeed : BitVec 128 := 0x112233445566778899aabbccddeeff00",
        "",
        "private def x1Flags (f : BitVec 16) : Flags :=",
        "  ⟨f.getLsbD 0, f.getLsbD 2, f.getLsbD 4, f.getLsbD 6, f.getLsbD 7, f.getLsbD 11, false⟩",
        "",
        "private def x1Pre",
        "    (m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64)",
        "    (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16)",
        "    (fpTag : BitVec 16) (fpTop : BitVec 3) (fcw fsw flags : BitVec 16) (rax : BitVec 64) : Cpu :=",
        "  { regs := (({} : Regs).set .rbx x1Base).set .rax rax,",
        "    flags := x1Flags flags,",
        "    rip := 0x400000,",
        "    xmm := { xmm0 := x1XmmSeed },",
        "    mmx := { mm0 := m0, mm1 := m1, mm2 := m2, mm3 := m3,",
        "             mm4 := m4, mm5 := m5, mm6 := m6, mm7 := m7,",
        "             fpTag := fpTag, fpTop := fpTop },",
        "    x87 := { hi0 := h0, hi1 := h1, hi2 := h2, hi3 := h3,",
        "             hi4 := h4, hi5 := h5, hi6 := h6, hi7 := h7,",
        "             fcw := fcw, fsw := fsw },",
        "    oracle := Oracle.zero }",
    ]
    if include_mem:
        lines += [
            "",
            "private def x1PreMem",
            "    (m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64)",
            "    (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16)",
            "    (fpTag : BitVec 16) (fpTop : BitVec 3) (fcw fsw flags : BitVec 16)",
            "    (rax off mLo : BitVec 64) (mHi mGuard : BitVec 16) : Cpu :=",
            "  let addr := x1Base + off",
            "  let c : Cpu := {",
            "    regs := (({} : Regs).set .rbx addr).set .rax rax,",
            "    flags := x1Flags flags,",
            "    rip := 0x400000,",
            "    xmm := { xmm0 := x1XmmSeed },",
            "    mmx := { mm0 := m0, mm1 := m1, mm2 := m2, mm3 := m3,",
            "             mm4 := m4, mm5 := m5, mm6 := m6, mm7 := m7,",
            "             fpTag := fpTag, fpTop := fpTop },",
            "    x87 := { hi0 := h0, hi1 := h1, hi2 := h2, hi3 := h3,",
            "             hi4 := h4, hi5 := h5, hi6 := h6, hi7 := h7,",
            "             fcw := fcw, fsw := fsw },",
            "    oracle := Oracle.zero",
            "  }",
            "  ((c.writeMem .q addr mLo).writeMem .w (addr + 8) (mHi.setWidth 64)).writeMem .w (addr + 10) (mGuard.setWidth 64)",
        ]
    lines += [
        "",
        "private def x1Agrees (t : Cpu) (len : Nat)",
        "    (wm0 wm1 wm2 wm3 wm4 wm5 wm6 wm7 : BitVec 64)",
        "    (wh0 wh1 wh2 wh3 wh4 wh5 wh6 wh7 : BitVec 16)",
        "    (wFtw : BitVec 8) (wTop : BitVec 3) (wFcw wFsw : BitVec 16) : Bool :=",
        "  t.ms.isNone && t.rip == 0x400000 + BitVec.ofNat 64 len",
        "    && t.mmx.mm0 == wm0 && t.x87.hi0 == wh0",
        "    && t.mmx.mm1 == wm1 && t.x87.hi1 == wh1",
        "    && t.mmx.mm2 == wm2 && t.x87.hi2 == wh2",
        "    && t.mmx.mm3 == wm3 && t.x87.hi3 == wh3",
        "    && t.mmx.mm4 == wm4 && t.x87.hi4 == wh4",
        "    && t.mmx.mm5 == wm5 && t.x87.hi5 == wh5",
        "    && t.mmx.mm6 == wm6 && t.x87.hi6 == wh6",
        "    && t.mmx.mm7 == wm7 && t.x87.hi7 == wh7",
        "    && X87Op.ftwByte t.mmx.fpTag == wFtw && t.mmx.fpTop == wTop",
        "    && t.x87.fcw == wFcw && (t.x87.fsw &&& 0xB880#16) == 0#16",
        "    && (t.fswFull &&& 0xBAFF#16) == (wFsw &&& 0xBAFF#16)",
    ]
    if include_mem:
        lines += [
            "",
            "private def x1AgreesSt (t : Cpu) (len : Nat)",
            "    (wm0 wm1 wm2 wm3 wm4 wm5 wm6 wm7 : BitVec 64)",
            "    (wh0 wh1 wh2 wh3 wh4 wh5 wh6 wh7 : BitVec 16)",
            "    (wFtw : BitVec 8) (wTop : BitVec 3) (wFcw wFsw : BitVec 16)",
            "    (off wMemLo : BitVec 64) (wMemHi wGuard : BitVec 16) : Bool :=",
            "  let addr := x1Base + off",
            "  x1Agrees t len wm0 wm1 wm2 wm3 wm4 wm5 wm6 wm7 wh0 wh1 wh2 wh3 wh4 wh5 wh6 wh7 wFtw wTop wFcw wFsw",
            "    && t.readMem .q addr == wMemLo",
            "    && (t.readMem .w (addr + 8)).setWidth 16 == wMemHi",
            "    && (t.readMem .w (addr + 10)).setWidth 16 == wGuard",
            "",
            "private def x1Halts (t pre : Cpu) (want : MsErr) : Bool :=",
            "  t.ms == some want && t.rip == pre.rip && t.x87 == pre.x87 && t.mmx == pre.mmx",
        ]
    return lines


def _emit_x1_pin(r):
    expr, ins_len, kind, bs = _x1_row_to_op(r)
    w = r["want"]
    in_top = (r["fsw"] >> 11) & 7
    w_top = (w["fsw"] >> 11) & 7
    in_phys = _st_to_phys(r["st_regs"], in_top)
    w_phys = _st_to_phys(w["st_regs"], w_top)
    in_tag = _ftw_byte_to_fptag(r["ftw_byte"])
    in_fsw = r["fsw"] & 0x477F
    off = r["off"]
    in_mm = " ".join("0x%016x" % lo for (_hi, lo) in in_phys)
    in_hi = " ".join("0x%04x" % hi for (hi, _lo) in in_phys)
    w_mm = " ".join("0x%016x" % lo for (_hi, lo) in w_phys)
    w_hi = " ".join("0x%04x" % hi for (hi, _lo) in w_phys)
    thm = "d642_%s" % r["name"]
    halt_kind = _x1_row_halts(r)
    is_mem = kind in X1_MEM_KINDS
    is_store = (kind == "fstpt")
    if is_mem:
        in_mlo = int.from_bytes(r["mem"][off:off + 8], "little")
        in_mhi = int.from_bytes(r["mem"][off + 8:off + 10], "little")
        in_mgd = int.from_bytes(r["mem"][off + 10:off + 12], "little")
        pre_call = (
            "(x1PreMem %s %s 0x%04x %d 0x%04x 0x%04x 0x%03x 0x%016x 0x%x 0x%016x 0x%04x 0x%04x)"
            % (in_mm, in_hi, in_tag, in_top, r["fcw"], in_fsw, r["flags"], r["rax"], off, in_mlo, in_mhi, in_mgd)
        )
    else:
        pre_call = (
            "(x1Pre %s %s 0x%04x %d 0x%04x 0x%04x 0x%03x 0x%016x)"
            % (in_mm, in_hi, in_tag, in_top, r["fcw"], in_fsw, r["flags"], r["rax"])
        )
    if halt_kind is not None:
        err_name = "X87Op.errPending" if halt_kind == "pending" else "X87Op.errRaised"
        return [
            "",
            "/-- D642 X1 halting pin (`%s`, `%s`, %d bytes, Fork 2 / D640 Q9). -/" % (r["name"], bs, ins_len),
            "theorem %s :" % thm,
            "    let pre := %s" % pre_call,
            "    let t := step ⟨%s, %d⟩ pre" % (expr, ins_len),
            "    x1Halts t pre %s = true ∧ t.regs = pre.regs ∧ t.flags = pre.flags ∧ t.xmm = pre.xmm ∧ t.mem = pre.mem :=" % err_name,
            "  ⟨by decide, rfl, rfl, rfl, rfl⟩",
        ]
    if is_store:
        w_mlo = int.from_bytes(w["mem"][off:off + 8], "little")
        w_mhi = int.from_bytes(w["mem"][off + 8:off + 10], "little")
        w_mgd = int.from_bytes(w["mem"][off + 10:off + 12], "little")
        return [
            "",
            "/-- D642 X1 store pin (`%s`, `%s`, %d bytes, D640 run 50660656423). -/" % (r["name"], bs, ins_len),
            "theorem %s :" % thm,
            "    let pre := %s" % pre_call,
            "    let t := step ⟨%s, %d⟩ pre" % (expr, ins_len),
            "    x1AgreesSt t %d" % ins_len,
            "      %s" % w_mm,
            "      %s" % w_hi,
            "      0x%02x %d 0x%04x 0x%04x 0x%x 0x%016x 0x%04x 0x%04x = true" % (
                w["ftw_byte"], w_top, w["fcw"], w["fsw"], off, w_mlo, w_mhi, w_mgd),
            "    ∧ t.regs = pre.regs ∧ t.flags = pre.flags ∧ t.xmm = pre.xmm := ⟨by decide, rfl, rfl, rfl⟩",
        ]
    return [
        "",
        "/-- D642 X1 silicon pin (`%s`, `%s`, %d bytes, D640 run 50660656423). -/" % (r["name"], bs, ins_len),
        "theorem %s :" % thm,
        "    let pre := %s" % pre_call,
        "    let t := step ⟨%s, %d⟩ pre" % (expr, ins_len),
        "    x1Agrees t %d" % ins_len,
        "      %s" % w_mm,
        "      %s" % w_hi,
        "      0x%02x %d 0x%04x 0x%04x = true" % (w["ftw_byte"], w_top, w["fcw"], w["fsw"]),
        "    ∧ t.regs = pre.regs ∧ t.flags = pre.flags ∧ t.xmm = pre.xmm ∧ t.mem = pre.mem := ⟨by decide, rfl, rfl, rfl, rfl⟩",
    ]


def anchors_x1_block():
    """Generate the 203 non-fcmov X1 silicon pins block for `Tests/AnchorsX87X1.lean`."""
    rows = [r for r in ROWS if OP_BY_FN[r["fn"]][1] in X1_KINDS and OP_BY_FN[r["fn"]][1] != "fcmov"]
    lines = [ANCHORS_X1_BEGIN]
    for r in rows:
        lines += _emit_x1_pin(r)
    lines += ["", ANCHORS_X1_END]
    return "\n".join(lines), len(rows)


def check_anchors_x1(text, want_block):
    got = _extract_block(text, ANCHORS_X1_BEGIN, ANCHORS_X1_END)
    if got is None:
        return ["missing D642 X87 X1 PINS markers in Tests/AnchorsX87X1.lean"]
    if got == want_block:
        return []
    gl, wl = got.splitlines(), want_block.splitlines()
    bad = [k for k in range(max(len(gl), len(wl))) if k >= len(gl) or k >= len(wl) or gl[k] != wl[k]]
    return ["%d line(s) differ from mk_x87_rows.py --anchors-x1, first at block line %d" % (len(bad), bad[0] + 1)]


def anchors_x1_cmov():
    """Generate `Tests/AnchorsX87X1Cmov.lean` whole (all 217 `fcmovCC` silicon pins)."""
    rows = [r for r in ROWS if OP_BY_FN[r["fn"]][1] == "fcmov"]
    lines = [
        "/-",
        "# Tests.AnchorsX87X1Cmov — D642 (row 309, Stage 3a): x87 `fcmovCC` silicon pins",
        "",
        "GENERATED WHOLE by `hwprobe/mk_x87_rows.py --anchors-x1-cmov` (`--check-anchors-x1-cmov` gates it byte for byte).",
        "All 217 `fcmovCC` rows confirmed bit-for-bit on Intel Core i7-8700B, AMD EPYC 7763, and Intel Xeon 6975P-C",
        "(D640 runs 50660656423 and 50957120693). Each pin checks all eight 80-bit registers, FXSAVE 8-bit emptiness",
        "(`X87Op.ftwByte`), TOP, `fcw`, `fswFull` outside masked C0/C2/C3 (`0xBAFF`), `rip`, `ms.isNone`, and unchanged",
        "`regs`, `flags`, `xmm`, and `mem`.",
        "",
        "LANE. Personal lane, public sources only.",
        "-/",
        "import X86",
        "",
        "namespace X86.Tests.X87X1Cmov",
        "open X86",
        "",
    ] + _emit_x1_helpers(include_mem=False) + [
        "",
        ANCHORS_X1_CMOV_BEGIN,
    ]
    for r in rows:
        lines += _emit_x1_pin(r)
    lines += [
        "",
        ANCHORS_X1_CMOV_END,
        "",
        "end X86.Tests.X87X1Cmov",
        "",
    ]
    return "\n".join(lines), len(rows)


def check_anchors_x1_cmov(text, want):
    if ANCHORS_X1_CMOV_BEGIN not in text or ANCHORS_X1_CMOV_END not in text:
        return ["missing D642 X87 X1 CMOV PINS markers in Tests/AnchorsX87X1Cmov.lean"]
    if text == want:
        return []
    gl, wl = text.splitlines(), want.splitlines()
    bad = [k for k in range(max(len(gl), len(wl))) if k >= len(gl) or k >= len(wl) or gl[k] != wl[k]]
    return ["%d line(s) differ from mk_x87_rows.py --anchors-x1-cmov, first at line %d" % (len(bad), bad[0] + 1)]


# ============================================================================
# Stage 3b (D643): X2 + sequence silicon pins (`Tests/AnchorsX87X2.lean`)
# ============================================================================

def _x2_row_to_ops(r):
    """Return list of `(op_expr, ins_len)` pairs, `kind`, and hex bytes string `bs`."""
    op = OP_BY_FN[r["fn"]]
    kind, bs = op[1], op[4]
    total_len = len(bytearray.fromhex(bs))
    ea = "{ base := some .rbx }"
    if kind == "fldcw":
        return [(".x87 (.fldcw %s)" % ea, total_len)], kind, bs
    if kind == "fnstcw":
        return [(".x87 (.fnstcw %s)" % ea, total_len)], kind, bs
    if kind == "fnstsw_ax":
        return [(".x87 .fnstswAx", total_len)], kind, bs
    if kind == "fnstsw_m":
        return [(".x87 (.fnstswMem %s)" % ea, total_len)], kind, bs
    if kind == "fxam":
        return [(".x87 .fxam", total_len)], kind, bs
    if kind == "fnstenv":
        return [(".x87 (.fnstenv %s)" % ea, total_len)], kind, bs
    if kind == "fldenv":
        return [(".x87 (.fldenv %s)" % ea, total_len)], kind, bs
    if kind == "fwait":
        return [(".x87 .fwait", total_len)], kind, bs
    if kind == "fnclex":
        return [(".x87 .fnclex", total_len)], kind, bs
    if kind == "fninit":
        return [(".x87 .fninit", total_len)], kind, bs
    if kind == "q2_fstp_fxam":
        return [(".x87 (.fstpSt 0)", 2), (".x87 .fxam", total_len - 2)], kind, bs
    if kind == "q2_fninit_fxam":
        return [(".x87 .fninit", 2), (".x87 .fxam", total_len - 2)], kind, bs
    if kind == "fldcw_wait":
        return [(".x87 (.fldcw %s)" % ea, total_len - 1), (".x87 .fwait", 1)], kind, bs
    if kind == "fldenv_wait":
        return [(".x87 (.fldenv %s)" % ea, total_len - 1), (".x87 .fwait", 1)], kind, bs
    if kind == "q9_fldl_wait":
        return [(".x87 (.fldMem .f64 %s)" % ea, total_len - 1), (".x87 .fwait", 1)], kind, bs
    if kind == "q9_flds_wait":
        return [(".x87 (.fldMem .f32 %s)" % ea, total_len - 1), (".x87 .fwait", 1)], kind, bs
    raise ValueError("not an X2 kind: %s" % kind)


def _emit_x2_pin(r):
    ops, kind, bs = _x2_row_to_ops(r)
    w = r["want"]
    in_top = (r["fsw"] >> 11) & 7
    w_top = (w["fsw"] >> 11) & 7
    in_phys = _st_to_phys(r["st_regs"], in_top)
    w_phys = _st_to_phys(w["st_regs"], w_top)
    in_tag = _ftw_byte_to_fptag(r["ftw_byte"])
    in_fsw = r["fsw"] & 0x477F
    off = r["off"]
    in_mm = " ".join("0x%016x" % lo for (_hi, lo) in in_phys)
    in_hi = " ".join("0x%04x" % hi for (hi, _lo) in in_phys)
    w_mm = " ".join("0x%016x" % lo for (_hi, lo) in w_phys)
    w_hi = " ".join("0x%04x" % hi for (hi, _lo) in w_phys)
    thm = "d643_%s" % r["name"]
    total_len = sum(l for _, l in ops)
    is_mem = kind in X2_MEM_KINDS
    if is_mem:
        q0 = int.from_bytes(r["mem"][off:off + 8], "little")
        q1 = int.from_bytes(r["mem"][off + 8:off + 16], "little")
        q2 = int.from_bytes(r["mem"][off + 16:off + 24], "little")
        q3 = int.from_bytes(r["mem"][off + 24:off + 32], "little")
        pre_call = (
            "(x2PreMem %s %s 0x%04x %d 0x%04x 0x%04x 0x%03x 0x%016x 0x%x 0x%016x 0x%016x 0x%016x 0x%016x)"
            % (in_mm, in_hi, in_tag, in_top, r["fcw"], in_fsw, r["flags"], r["rax"], off, q0, q1, q2, q3)
        )
    else:
        pre_call = (
            "(x2Pre %s %s 0x%04x %d 0x%04x 0x%04x 0x%03x 0x%016x)"
            % (in_mm, in_hi, in_tag, in_top, r["fcw"], in_fsw, r["flags"], r["rax"])
        )

    # Faulting rows (5 unmasked waiting rows: 1 single-step fwait + 4 two-step sequences)
    if w["fault"] != FAULT_NONE:
        if len(ops) == 1:
            expr, ins_len = ops[0]
            return [
                "",
                "/-- D643 X2 halting pin (`%s`, `%s`, %d bytes, D640 run 50660656423 SIGFPE). -/" % (r["name"], bs, ins_len),
                "theorem %s :" % thm,
                "    let pre := %s" % pre_call,
                "    let t := step ⟨%s, %d⟩ pre" % (expr, ins_len),
                "    x2Halts t pre X87Op.errPending = true ∧ t.regs = pre.regs ∧ t.flags = pre.flags ∧ t.xmm = pre.xmm ∧ t.mem = pre.mem :=",
                "  ⟨by decide, rfl, rfl, rfl, rfl⟩",
            ]
        (e1, l1), (e2, l2) = ops
        if kind in ("fldcw_wait", "fldenv_wait"):
            # Step 1 unmasks without faulting; step 2 (`fwait`) halts with `errPending`.
            return [
                "",
                "/-- D643 X2 sequence halting pin (`%s`, `%s`, %d+%d bytes, D640 Q9 SIGFPE on wait). -/" % (r["name"], bs, l1, l2),
                "theorem %s :" % thm,
                "    let pre := %s" % pre_call,
                "    let s1 := step ⟨%s, %d⟩ pre" % (e1, l1),
                "    let t := step ⟨%s, %d⟩ s1" % (e2, l2),
                "    (s1.ms.isNone && x2Halts t s1 X87Op.errPending) = true ∧ t.regs = pre.regs ∧ t.flags = pre.flags ∧ t.xmm = pre.xmm ∧ t.mem = pre.mem :=",
                "  ⟨by decide, rfl, rfl, rfl, rfl⟩",
            ]
        # q9_fldl_den_dm0_wait / q9_flds_den_dm0_wait: step 1 halts `errRaised` (Fork 2), step 2 stays halted.
        return [
            "",
            "/-- D643 Q9 sequence halting pin (`%s`, `%s`, %d+%d bytes, Fork 2 / D640 Q9 SIGFPE). -/" % (r["name"], bs, l1, l2),
            "theorem %s :" % thm,
            "    let pre := %s" % pre_call,
            "    let s1 := step ⟨%s, %d⟩ pre" % (e1, l1),
            "    let t := step ⟨%s, %d⟩ s1" % (e2, l2),
            "    (x2Halts s1 pre X87Op.errRaised && x2Halts t pre X87Op.errRaised) = true ∧ t.regs = pre.regs ∧ t.flags = pre.flags ∧ t.xmm = pre.xmm ∧ t.mem = pre.mem :=",
            "  ⟨by decide, rfl, rfl, rfl, rfl⟩",
        ]

    # Non-halting rows
    if len(ops) == 1:
        expr, ins_len = ops[0]
        step_lines = ["    let t := step ⟨%s, %d⟩ pre" % (expr, ins_len)]
    else:
        (e1, l1), (e2, l2) = ops
        step_lines = [
            "    let s1 := step ⟨%s, %d⟩ pre" % (e1, l1),
            "    let t := step ⟨%s, %d⟩ s1" % (e2, l2),
        ]

    fsw_mask = w["fsw_mask"]
    if kind in ("fnstcw", "fnstsw_m"):
        w_word = int.from_bytes(w["mem"][off:off + 2], "little")
        w_guard = int.from_bytes(w["mem"][off + 2:off + 4], "little")
        return [
            "",
            "/-- D643 X2 store-word pin (`%s`, `%s`, %d bytes, D640 run 50660656423). -/" % (r["name"], bs, total_len),
            "theorem %s :" % thm,
            "    let pre := %s" % pre_call,
        ] + step_lines + [
            "    x2AgreesW t %d" % total_len,
            "      %s" % w_mm,
            "      %s" % w_hi,
            "      0x%02x %d 0x%04x 0x%04x 0x%04x 0x%016x 0x%x 0x%04x 0x%04x = true" % (
                w["ftw_byte"], w_top, w["fcw"], w["fsw"], fsw_mask, w["rax"], off, w_word, w_guard),
            "    ∧ t.regs = pre.regs ∧ t.flags = pre.flags ∧ t.xmm = pre.xmm := ⟨by decide, rfl, rfl, rfl⟩",
        ]
    if kind == "fnstenv":
        w_d0 = int.from_bytes(w["mem"][off:off + 4], "little")
        w_d1 = int.from_bytes(w["mem"][off + 4:off + 8], "little")
        w_d2 = int.from_bytes(w["mem"][off + 8:off + 12], "little")
        w_guard = int.from_bytes(w["mem"][off + 28:off + 32], "little")
        w_ftw16 = int.from_bytes(w["env12"][8:10], "little")
        return [
            "",
            "/-- D643 X2 `fnstenv` pin (`%s`, `%s`, %d bytes, D640 Q6 / Fork 3). -/" % (r["name"], bs, total_len),
            "theorem %s :" % thm,
            "    let pre := %s" % pre_call,
        ] + step_lines + [
            "    x2AgreesEnv t %d" % total_len,
            "      %s" % w_mm,
            "      %s" % w_hi,
            "      0x%02x %d 0x%04x 0x%04x 0x%04x 0x%016x 0x%04x 0x%x 0x%08x 0x%08x 0x%08x 0x%08x = true" % (
                w["ftw_byte"], w_top, w["fcw"], w["fsw"], fsw_mask, w["rax"], w_ftw16, off, w_d0, w_d1, w_d2, w_guard),
            "    ∧ t.regs = pre.regs ∧ t.flags = pre.flags ∧ t.xmm = pre.xmm := ⟨by decide, rfl, rfl, rfl⟩",
        ]
    if kind == "fldenv":
        w_ftw16 = int.from_bytes(w["env12"][8:10], "little")
        return [
            "",
            "/-- D643 X2 `fldenv` pin (`%s`, `%s`, %d bytes, D640 Q6 / Q9). -/" % (r["name"], bs, total_len),
            "theorem %s :" % thm,
            "    let pre := %s" % pre_call,
        ] + step_lines + [
            "    (x2Agrees t %d" % total_len,
            "      %s" % w_mm,
            "      %s" % w_hi,
            "      0x%02x %d 0x%04x 0x%04x 0x%04x 0x%016x && X87Op.fullFtw t == 0x%04x) = true" % (
                w["ftw_byte"], w_top, w["fcw"], w["fsw"], fsw_mask, w["rax"], w_ftw16),
            "    ∧ t.regs = pre.regs ∧ t.flags = pre.flags ∧ t.xmm = pre.xmm ∧ t.mem = pre.mem := ⟨by decide, rfl, rfl, rfl, rfl⟩",
        ]
    if kind == "fnstsw_ax":
        return [
            "",
            "/-- D643 X2 `fnstsw %%ax` pin (`%s`, `%s`, %d bytes, D640 run 50660656423). -/" % (r["name"], bs, total_len),
            "theorem %s :" % thm,
            "    let pre := %s" % pre_call,
        ] + step_lines + [
            "    x2Agrees t %d" % total_len,
            "      %s" % w_mm,
            "      %s" % w_hi,
            "      0x%02x %d 0x%04x 0x%04x 0x%04x 0x%016x = true" % (
                w["ftw_byte"], w_top, w["fcw"], w["fsw"], fsw_mask, w["rax"]),
            "    ∧ t.regs.set .rax (pre.getReg .q .rax) = pre.regs ∧ t.flags = pre.flags ∧ t.xmm = pre.xmm ∧ t.mem = pre.mem := ⟨by decide, rfl, rfl, rfl, rfl⟩",
        ]
    return [
        "",
        "/-- D643 X2 silicon pin (`%s`, `%s`, %d bytes, D640 run 50660656423). -/" % (r["name"], bs, total_len),
        "theorem %s :" % thm,
        "    let pre := %s" % pre_call,
    ] + step_lines + [
        "    x2Agrees t %d" % total_len,
        "      %s" % w_mm,
        "      %s" % w_hi,
        "      0x%02x %d 0x%04x 0x%04x 0x%04x 0x%016x = true" % (
            w["ftw_byte"], w_top, w["fcw"], w["fsw"], fsw_mask, w["rax"]),
        "    ∧ t.regs = pre.regs ∧ t.flags = pre.flags ∧ t.xmm = pre.xmm ∧ t.mem = pre.mem := ⟨by decide, rfl, rfl, rfl, rfl⟩",
    ]


def anchors_x2_block():
    """Generate the 61 X2 + two-instruction sequence silicon pins block for `Tests/AnchorsX87X2.lean`."""
    rows = [r for r in ROWS if OP_BY_FN[r["fn"]][1] in X2_KINDS]
    lines = [ANCHORS_X2_BEGIN]
    for r in rows:
        lines += _emit_x2_pin(r)
    lines += ["", ANCHORS_X2_END]
    return "\n".join(lines), len(rows)


def check_anchors_x2(text, want_block):
    got = _extract_block(text, ANCHORS_X2_BEGIN, ANCHORS_X2_END)
    if got is None:
        return ["missing D643 X87 X2 PINS markers in Tests/AnchorsX87X2.lean"]
    if got == want_block:
        return []
    gl, wl = got.splitlines(), want_block.splitlines()
    bad = [k for k in range(max(len(gl), len(wl))) if k >= len(gl) or k >= len(wl) or gl[k] != wl[k]]
    return ["%d line(s) differ from mk_x87_rows.py --anchors-x2, first at block line %d" % (len(bad), bad[0] + 1)]


# ============================================================================
# Header emitter (C structs for `x87_probe.c`)
# ============================================================================

def _c_bytes(bs):
    return ", ".join("0x%02x" % b for b in bs)


def emit_header(argv):
    print("/* GENERATED by hwprobe/mk_x87_rows.py %s. Do not edit. */" % " ".join(argv))
    for fn, *_ in OPS:
        print("void %s(struct x87io *);\nextern const unsigned char %s_at[];" % (fn, fn))
    print("static const struct x87row X87ROWS[] = {")
    for r in ROWS:
        w = dict(r["want"])
        w_st = list(w["st_regs"])
        w_mem = bytearray(w["mem"])
        w_fault = w["fault"]
        if "--plant" in argv and r["name"] == PLANT_ROW:
            e, s = w_st[0]
            w_st[0] = (e, s ^ 1)
        if "--plant-mem" in argv and r["name"] == PLANT_MEM:
            w_mem[r["off"]] ^= 1
        if "--plant-fault" in argv and r["name"] == PLANT_FAULT:
            w_fault = FAULT_NONE
        in_sig = ", ".join("0x%016xULL" % x[1] for x in r["st_regs"])
        in_exp = ", ".join("0x%04x" % x[0] for x in r["st_regs"])
        wt_sig = ", ".join("0x%016xULL" % x[1] for x in w_st)
        wt_exp = ", ".join("0x%04x" % x[0] for x in w_st)
        q7 = w["q7_st"] or [(0, 0), (0, 0)]
        q7_sig = ", ".join("0x%016xULL" % x[1] for x in q7)
        q7_exp = ", ".join("0x%04x" % x[0] for x in q7)
        print('  {"%s", %s, 0x%04x, 0x%04x, 0x%02x, {%s}, {%s}, 0x%03x, 0x%016xULL, {%s}, %d, '
              '0x%04x, 0x%04x, 0x%04x, 0x%02x, {%s}, {%s}, 0x%016xULL, {%s}, 0x%016xULL, '
              '{%s}, %d, {%s}, {%s}, %d, %d, "%s"},' % (
                  r["name"], r["fn"], r["fcw"], r["fsw"], r["ftw_byte"], in_sig, in_exp,
                  r["flags"], r["rax"], _c_bytes(r["mem"]), r["off"],
                  w["fcw"], w["fsw"], w["fsw_mask"], w["ftw_byte"], wt_sig, wt_exp,
                  w["rax"], _c_bytes(w_mem), w["mem_mask"],
                  _c_bytes(w["env12"]), r["check_env"], q7_sig, q7_exp, r["check_q7"], w_fault, r["note"]))
    print("};\nstatic const struct x87op X87OPS[] = {")
    for i, (fn, _k, _a, _att, bs, _post) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in argv and i == 0:
            bb[-1] ^= 1
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), _c_bytes(bb)))
    print("};")


# ============================================================================
# Selftest
# ============================================================================

def selftest():
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)

    say(CONST_RULE == CONST_TEXTBOOK,
        "Q4 constants: two independent >=200-bit series agree on all 20 (5 constants x 4 RC)")
    # Verify exact rounding vs literal 66-bit non-sticky rounding differs on fldlg2 RN alone (zero typed digits)
    say(all(CONST_RULE[c][0][1] in (CONST_RULE[c][1][1], CONST_RULE[c][2][1]) for c in CONST_RULE),
        "Q4 constants: every RN value is either RD or RU (all five positive irrational)")

    build()
    say(len({o[0] for o in OPS}) == len(OPS) and len({r["name"] for r in ROWS}) == len(ROWS),
        "%d functions, %d rows, every name unique; rule == textbook on every row" % (len(OPS), len(ROWS)))

    # Check every function has at least one row
    used_fns = {r["fn"] for r in ROWS}
    missing_fns = [o[0] for o in OPS if o[0] not in used_fns]
    say(not missing_fns, "every function has at least one row%s" % (": missing %s" % missing_fns if missing_fns else ""))

    # Verify declared bytes against clang
    got_enc = OA.encode_forms([o[3] for o in OPS])
    bad_enc = [(o[0], o[4], got_enc[o[3]]) for o in OPS if got_enc[o[3]] != o[4]]
    say(not bad_enc, "SDM encodings equal clang bytes for all %d functions%s" % (
        len(OPS), (": %s" % bad_enc[:3]) if bad_enc else ""))

    # Verify every WRONG model reds on a row of EVERY function it applies to
    for name, what in WRONG:
        mine = [o for o in OPS if applies(o[0], o[1], o[2], name)]
        d = set(disagreements(name))
        blind = [o[0] for o in mine if not any(r["name"] in d for r in ROWS if r["fn"] == o[0])]
        say(bool(mine) and not blind, "%s (%s) reds on a row of every function it applies to (%d)%s" % (
            name, what, len(mine), (", blind: %s" % blind[:3]) if blind else ""))

    # Verify plant rows exist
    row_names = {r["name"] for r in ROWS}
    say({PLANT_ROW, PLANT_MEM, PLANT_FAULT} <= row_names,
        "all three row plants exist (%s, %s, %s)" % (PLANT_ROW, PLANT_MEM, PLANT_FAULT))

    # Verify committed x87_ops.S matches --asm
    try:
        committed = open(os.path.join(HERE, "x87_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "committed hwprobe/x87_ops.S equals `--asm`")

    yml = open(os.path.join(os.path.dirname(HERE), ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    say(("DIFF %s " % PLANT_ROW in yml and "DIFF %s " % PLANT_MEM in yml and
         "DIFF %s " % PLANT_FAULT in yml and "REFUSED %s:" % OPS[0][0] in yml and
         "mk_x87_rows.py --reach" in yml),
        "hwprobe.yml runs D640 x87 set: all four plants named and --reach checked")

    # Verify committed Tests/AnchorsX87State.lean matches --anchors-state, and check refuses plants
    want_lean = anchors_state()
    try:
        got_lean = open(ANCHORS_STATE_PATH, encoding="utf-8").read()
    except OSError:
        got_lean = None
    say(got_lean is not None and not check_anchors_state(got_lean, want_lean),
        "committed Tests/AnchorsX87State.lean equals `--anchors-state` (%d Q7 pins)" % len(Q7_STATE_PINS))
    if got_lean is not None:
        planted_hi = got_lean.replace("0xffff 0x4005", "0xfffe 0x4005", 1)
        say(planted_hi != got_lean and bool(check_anchors_state(planted_hi, want_lean)),
            "--check-anchors-state refuses a planted 1-bit flip in expected hi0")
        dropped_pin = got_lean.replace("theorem d641_q7_emms_pin :", "theorem d641_q7_emms_pin_dropped :", 1)
        say(dropped_pin != got_lean and bool(check_anchors_state(dropped_pin, want_lean)),
            "--check-anchors-state refuses a renamed/dropped Q7 pin")
        lost_marker = got_lean.replace(ANCHORS_STATE_END, "-- lost")
        say(bool(check_anchors_state(lost_marker, want_lean)),
            "--check-anchors-state refuses a missing END marker")

    # Verify committed X86/X87Op.lean constants table matches --x87-consts, and refuses plants
    want_consts = x87_consts()
    try:
        got_x87op = open(X87OP_PATH, encoding="utf-8").read()
    except OSError:
        got_x87op = None
    say(got_x87op is not None and not check_x87_consts(got_x87op, want_consts),
        "committed X86/X87Op.lean constants table equals `--x87-consts` (20 RC-rounded entries)")
    if got_x87op is not None:
        bad_const = got_x87op.replace("0x9a209a84fbcff799#64", "0x9a209a84fbcff798#64", 1)
        say(bad_const != got_x87op and bool(check_x87_consts(bad_const, want_consts)),
            "--check-x87-consts refuses a planted 1-bit flip in fldlg2 RN")
        lost_cm = got_x87op.replace(X87_CONSTS_END, "-- lost")
        say(bool(check_x87_consts(lost_cm, want_consts)),
            "--check-x87-consts refuses a missing END marker")

    # Verify committed Tests/AnchorsX87X1.lean matches --anchors-x1, and refuses plants
    want_x1, n_x1 = anchors_x1_block()
    try:
        got_x1 = open(ANCHORS_X1_PATH, encoding="utf-8").read()
    except OSError:
        got_x1 = None
    say(got_x1 is not None and not check_anchors_x1(got_x1, want_x1),
        "committed Tests/AnchorsX87X1.lean matches `--anchors-x1` (%d pins)" % n_x1)
    if got_x1 is not None:
        bad_x1 = got_x1.replace("theorem d642_fld_st0_ok :", "theorem d642_fld_st0_ok_dropped :", 1)
        say(bad_x1 != got_x1 and bool(check_anchors_x1(bad_x1, want_x1)),
            "--check-anchors-x1 refuses a renamed/dropped X1 pin")
        lost_x1 = got_x1.replace(ANCHORS_X1_END, "-- lost")
        say(bool(check_anchors_x1(lost_x1, want_x1)),
            "--check-anchors-x1 refuses a missing END marker")

    # Verify committed Tests/AnchorsX87X1Cmov.lean matches --anchors-x1-cmov, and refuses plants
    want_cmov, n_cmov = anchors_x1_cmov()
    try:
        got_cmov = open(ANCHORS_X1_CMOV_PATH, encoding="utf-8").read()
    except OSError:
        got_cmov = None
    say(got_cmov is not None and not check_anchors_x1_cmov(got_cmov, want_cmov),
        "committed Tests/AnchorsX87X1Cmov.lean matches `--anchors-x1-cmov` (%d pins)" % n_cmov)
    if got_cmov is not None:
        bad_cmov = got_cmov.replace("theorem d642_fcmovb_st0_t :", "theorem d642_fcmovb_st0_t_dropped :", 1)
        say(bad_cmov != got_cmov and bool(check_anchors_x1_cmov(bad_cmov, want_cmov)),
            "--check-anchors-x1-cmov refuses a renamed/dropped fcmovCC pin")
        lost_cmov = got_cmov.replace(ANCHORS_X1_CMOV_END, "-- lost")
        say(bool(check_anchors_x1_cmov(lost_cmov, want_cmov)),
            "--check-anchors-x1-cmov refuses a missing END marker")

    # Verify committed Tests/AnchorsX87X2.lean matches --anchors-x2, and refuses plants
    want_x2, n_x2 = anchors_x2_block()
    try:
        got_x2 = open(ANCHORS_X2_PATH, encoding="utf-8").read()
    except OSError:
        got_x2 = None
    say(got_x2 is not None and not check_anchors_x2(got_x2, want_x2),
        "committed Tests/AnchorsX87X2.lean matches `--anchors-x2` (%d pins)" % n_x2)
    if got_x2 is not None:
        bad_x2 = got_x2.replace("theorem d643_q5_fldcw_default :", "theorem d643_q5_fldcw_default_dropped :", 1)
        say(bad_x2 != got_x2 and bool(check_anchors_x2(bad_x2, want_x2)),
            "--check-anchors-x2 refuses a renamed/dropped X2 pin")
        lost_x2 = got_x2.replace(ANCHORS_X2_END, "-- lost")
        say(bool(check_anchors_x2(lost_x2, want_x2)),
            "--check-anchors-x2 refuses a missing END marker")

    print("✅ mk_x87_rows selftest" if ok else "⛔ mk_x87_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--asm" in argv:
        sys.stdout.write(asm())
        return 0
    if "--x87-consts" in argv:
        sys.stdout.write(x87_consts() + "\n")
        return 0
    if "--check-x87-consts" in argv:
        want = x87_consts()
        try:
            got = open(X87OP_PATH, encoding="utf-8").read()
        except OSError as e:
            print("⛔ cannot read %s: %s" % (X87OP_PATH, e))
            return 1
        bad = check_x87_consts(got, want)
        for b in bad:
            print("⛔ " + b)
        if not bad:
            print("✅ X86/X87Op.lean constants table equals mk_x87_rows.py --x87-consts (20 entries)")
        return 1 if bad else 0
    build()
    if "--anchors-state" in argv:
        sys.stdout.write(anchors_state())
        return 0
    if "--check-anchors-state" in argv:
        want = anchors_state()
        try:
            got = open(ANCHORS_STATE_PATH, encoding="utf-8").read()
        except OSError as e:
            print("⛔ cannot read %s: %s" % (ANCHORS_STATE_PATH, e))
            return 1
        bad = check_anchors_state(got, want)
        for b in bad:
            print("⛔ " + b)
        if not bad:
            print("✅ Tests/AnchorsX87State.lean equals mk_x87_rows.py --anchors-state (%d lines)" % len(want.splitlines()))
        return 1 if bad else 0
    if "--anchors-x1" in argv:
        blk, _ = anchors_x1_block()
        sys.stdout.write(blk + "\n")
        return 0
    if "--check-anchors-x1" in argv:
        want, n = anchors_x1_block()
        try:
            got = open(ANCHORS_X1_PATH, encoding="utf-8").read()
        except OSError as e:
            print("⛔ cannot read %s: %s" % (ANCHORS_X1_PATH, e))
            return 1
        bad = check_anchors_x1(got, want)
        for b in bad:
            print("⛔ " + b)
        if not bad:
            print("✅ Tests/AnchorsX87X1.lean pin block equals mk_x87_rows.py --anchors-x1 (%d pins)" % n)
        return 1 if bad else 0
    if "--anchors-x1-cmov" in argv:
        txt, _ = anchors_x1_cmov()
        sys.stdout.write(txt)
        return 0
    if "--check-anchors-x1-cmov" in argv:
        want, n = anchors_x1_cmov()
        try:
            got = open(ANCHORS_X1_CMOV_PATH, encoding="utf-8").read()
        except OSError as e:
            print("⛔ cannot read %s: %s" % (ANCHORS_X1_CMOV_PATH, e))
            return 1
        bad = check_anchors_x1_cmov(got, want)
        for b in bad:
            print("⛔ " + b)
        if not bad:
            print("✅ Tests/AnchorsX87X1Cmov.lean equals mk_x87_rows.py --anchors-x1-cmov (%d pins)" % n)
        return 1 if bad else 0
    if "--anchors-x2" in argv:
        blk, _ = anchors_x2_block()
        sys.stdout.write(blk + "\n")
        return 0
    if "--check-anchors-x2" in argv:
        want, n = anchors_x2_block()
        try:
            got = open(ANCHORS_X2_PATH, encoding="utf-8").read()
        except OSError as e:
            print("⛔ cannot read %s: %s" % (ANCHORS_X2_PATH, e))
            return 1
        bad = check_anchors_x2(got, want)
        for b in bad:
            print("⛔ " + b)
        if not bad:
            print("✅ Tests/AnchorsX87X2.lean pin block equals mk_x87_rows.py --anchors-x2 (%d pins)" % n)
        return 1 if bad else 0
    if "--summary" in argv:
        nfault = sum(1 for r in ROWS if r["want"]["fault"] != FAULT_NONE)
        print("rows %d functions %d fault_rows %d" % (len(ROWS), len(OPS), nfault))
        return 0
    if "--reach" in argv:
        bad = 0
        for name, what in WRONG:
            n = len(disagreements(name))
            print("%-18s %-58s disagrees on %3d of %d rows" % (name, what, n, len(ROWS)))
            bad += n == 0
        return 1 if bad else 0
    emit_header(argv)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
