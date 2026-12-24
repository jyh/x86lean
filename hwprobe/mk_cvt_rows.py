#!/usr/bin/env python3
"""hwprobe/mk_cvt_rows.py — D436 step (c), set AI: the CONVERSIONS, the rows the x86-64 referee runs, with expectations
DERIVED HERE (never from x86isa, never from x86lean).

THE FORMS (D436 §5: every combination D436 F3 (A) and F4 (A) express):
  packed  CVTDQ2PS · CVTPS2DQ · CVTTPS2DQ · CVTDQ2PD · CVTTPD2DQ · CVTPS2PD · CVTPD2PS, each at the legacy encoding
          (register, memory), VEX.128 (register, memory) and VEX.256 (register, memory): 7 x 6 = 42 functions
  scalar  VCVTSI2SD / VCVTSI2SS at VEX.W0 (int32) and W1 (int64) from RAX · VCVTSD2SS (register, m64) · VCVTSS2SD ·
          VCVTTSD2SI / VCVTTSS2SI at W0 (EAX) and W1 (RAX): 4 + 2 + 1 + 4 = 11 functions
  GEOMETRY (D436 §2): same-width (dq2ps, ps2dq, tps2dq) 128 -> 128, VEX.256 256 -> 256; widening (dq2pd, ps2pd) the low
  64 bits (m64) -> 128, VEX.256 128 (m128) -> 256; narrowing (tpd2dq, pd2ps) 128 -> 63:0 with 127:64 ZEROED, VEX.256 256
  (m256) -> 127:0 with 255:128 ZEROED. Legacy KEEPS YMM 255:128; VEX.128 zeroes it. A legacy 16-byte memory source is
  ALIGNED (rows use offsets 0 and 16); an 8-byte one, and every VEX source, is not (offsets 0 and 5).
  The VEX scalar forms write the low lane, take 127:w from SRC1 (YMM1, VEX.vvvv) and zero 255:128; VCVTT?S?2SI writes
  RAX (W0: EAX, zero-extended).
THE FRAME is D361's (copied unchanged from `vexsiln_ops.S`): YMM3 = DEST, YMM1 = SRC1 (VEX.vvvv, the scalar forms only),
YMM2 (a register form) or RBX = &mem[off] (a memory form) = the source; RAX the GPR operand. The probe is `cvt_probe.c`.

THE RULE (`lane_rule`) is mk_rows.py's scalar references, each the rule its legacy scalar twin was refereed by on silicon
(cvtsi2f, cvt2si, cvtss2sd, cvtsd2ss), applied lane by lane. THE TEXTBOOK (`lane_textbook`) calls nothing in mk_rows or
ref_mul: an int -> float value is D434's `exact_round` (exact rationals, IEEE 754 §4.3) with PE iff the value moved; a
float -> int is Python's IEEE arithmetic on the unpacked value (round half-even, floor, ceil, trunc) with the range read
AFTER rounding; a widening is the unpacked value repacked (this box's FPU, exact); a narrowing is `exact_round` with OE,
UE (tiny at an UNBOUNDED exponent, and inexact) and PE re-derived. NaN lanes are the rule's alone (an FPU's NaN rules are
not SSE's, D262 §1): stated, not hidden. `build` REFUSES a row on which the two differ in any lane's value or flags.

Usage: mk_cvt_rows.py [--plant | --plant-op | --summary | --reach | --asm | --measure | --selftest]
"""
import math
import os
import random
import struct
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_rows as B  # noqa: E402
from mk_vexfp_rows import exact_round, decode  # noqa: E402

ARITH = 0x8d5
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
MX = 0x1f80
IE, DE, OE, UE, PE = B.IE, B.DE, B.OE, B.UE, B.PE
FMT = {32: B.F32, 64: B.F64}
PLANT_ROW = "vcvtps2dq256_r_s3"
RAX_IN = 0xdeadbeefcafef00d

# kind -> (legacy prefix, opcode, VEX pp, source lane bits, destination lane bits, geometry, reads RC)
KINDS = {
    "dq2ps":  ("",   0x5b, 0, 32, 32, "same", True),
    "ps2dq":  ("66", 0x5b, 1, 32, 32, "same", True),
    "tps2dq": ("f3", 0x5b, 2, 32, 32, "same", False),
    "dq2pd":  ("f3", 0xe6, 2, 32, 64, "widen", False),
    "tpd2dq": ("66", 0xe6, 1, 64, 32, "narrow", False),
    "ps2pd":  ("",   0x5a, 0, 32, 64, "widen", False),
    "pd2ps":  ("66", 0x5a, 1, 64, 32, "narrow", True),
}
MNEMONIC = {"dq2ps": "cvtdq2ps", "ps2dq": "cvtps2dq", "tps2dq": "cvttps2dq", "dq2pd": "cvtdq2pd",
            "tpd2dq": "cvttpd2dq", "ps2pd": "cvtps2pd", "pd2ps": "cvtpd2ps"}
# scalar function -> (mnemonic, kind, lane bits of the result, VEX pp, opcode, W, writes RAX)
SCALARS = {
    "vcvtsi2sd_w0": ("vcvtsi2sd", "si2sd", 64, 3, 0x2a, 0, False), "vcvtsi2sd_w1": ("vcvtsi2sd", "si2sd", 64, 3, 0x2a, 1, False),
    "vcvtsi2ss_w0": ("vcvtsi2ss", "si2ss", 32, 2, 0x2a, 0, False), "vcvtsi2ss_w1": ("vcvtsi2ss", "si2ss", 32, 2, 0x2a, 1, False),
    "vcvtsd2ss_r": ("vcvtsd2ss", "sd2ss", 32, 3, 0x5a, 0, False), "vcvtsd2ss_m": ("vcvtsd2ss", "sd2ss", 32, 3, 0x5a, 0, False),
    "vcvtss2sd_r": ("vcvtss2sd", "ss2sd", 64, 2, 0x5a, 0, False),
    "vcvttsd2si_w0": ("vcvttsd2si", "tsd2si", 64, 3, 0x2c, 0, True), "vcvttsd2si_w1": ("vcvttsd2si", "tsd2si", 64, 3, 0x2c, 1, True),
    "vcvttss2si_w0": ("vcvttss2si", "tss2si", 32, 2, 0x2c, 0, True), "vcvttss2si_w1": ("vcvttss2si", "tss2si", 32, 2, 0x2c, 1, True),
}


def vex(pp, L, W, vvvv, op, modrm):
    """C5 (R̄ vvvv̄ L pp) when W = 0, else C4 (R̄X̄B̄ 00001, W vvvv̄ L pp); vvvv stored inverted (0 = unused = 1111b)."""
    b = ((~vvvv & 0xf) << 3) | (L << 2) | pp
    if W == 0:
        return "c5%02x%02x%02x" % (0x80 | b, op, modrm)
    return "c4e1%02x%02x%02x" % (0x80 | b, op, modrm)


OPS = []   # (function, mnemonic, kind, encoding, shape, declared bytes)
for _k, (_pre, _op, _pp, _sw, _dw, _g, _rc) in KINDS.items():
    _mn = MNEMONIC[_k]
    for _e in ("leg", "vex128", "vex256"):
        for _s in ("r", "m"):
            _mod = 0xda if _s == "r" else 0x1b
            if _e == "leg":
                _bs = "%s0f%02x%02x" % (_pre, _op, _mod)
            else:
                _bs = vex(_pp, 1 if _e == "vex256" else 0, 0, 0, _op, _mod)
            _name = (_mn if _e == "leg" else "v" + _mn) + ("" if _e == "leg" else _e[3:])
            OPS.append(("x_%s_%s" % (_name, _s), ("v" if _e != "leg" else "") + _mn, _k, _e, _s, _bs))
for _f, (_mn, _k, _w, _pp, _op, _W, _rax) in SCALARS.items():
    _s = "m" if _f.endswith("_m") else "r"
    if _k in ("si2sd", "si2ss"):
        _bs = vex(_pp, 0, _W, 1, _op, 0xd8)                       # reg 3 (xmm3), rm 0 (rax / eax)
    elif _k in ("tsd2si", "tss2si"):
        _bs = vex(_pp, 0, _W, 0, _op, 0xc2)                       # reg 0 (rax / eax), rm 2 (xmm2)
    else:
        _bs = vex(_pp, 0, 0, 1, _op, 0xda if _s == "r" else 0x1b)
    OPS.append(("x_%s" % _f, _mn, _k, "vexs", _s, _bs))


def lanes(v, w, n):
    return [(v >> (w * i)) & ((1 << w) - 1) for i in range(n)]


def pack(xs, w):
    return sum(x << (w * i) for i, x in enumerate(xs))


def nsrc(kind, e):
    """(source lane bits, number of lanes) for a packed form."""
    _pre, _op, _pp, sw, dw, g, _rc = KINDS[kind]
    if g == "same":
        return sw, (256 if e == "vex256" else 128) // sw
    if g == "widen":
        return sw, (4 if e == "vex256" else 2)
    return sw, (4 if e == "vex256" else 2)


# ── ONE LANE: THE RULE (mk_rows.py's silicon-refereed scalar references) ─────────────────────────────────────────────
def lane_rule(kind, rc, x, wide=False, width=32):
    if kind == "dq2ps":
        return B.cvtsi2f(B.F32, False, rc, x)
    if kind == "dq2pd":
        return B.cvtsi2f(B.F64, False, rc, x)
    if kind in ("ps2dq", "tps2dq"):
        return B.cvt2si(B.F32, 32, rc if kind == "ps2dq" else 3, x)
    if kind == "tpd2dq":
        return B.cvt2si(B.F64, 32, 3, x)
    if kind in ("ps2pd", "ss2sd"):
        return B.cvtss2sd(x)
    if kind in ("pd2ps", "sd2ss"):
        return B.cvtsd2ss(rc, x)
    if kind == "si2sd":
        return B.cvtsi2f(B.F64, wide, rc, x)
    if kind == "si2ss":
        return B.cvtsi2f(B.F32, wide, rc, x)
    if kind == "tsd2si":
        return B.cvt2si(B.F64, width, 3, x)
    if kind == "tss2si":
        return B.cvt2si(B.F32, width, 3, x)
    raise KeyError(kind)


# ── ONE LANE: THE TEXTBOOK (nothing from mk_rows or ref_mul) ──────────────────────────────────────────────────────
def _isnan(w, x):
    ew, mw = (8, 23) if w == 32 else (11, 52)
    return (x >> mw) & ((1 << ew) - 1) == (1 << ew) - 1 and x & ((1 << mw) - 1)


def _isden(w, x):
    ew, mw = (8, 23) if w == 32 else (11, 52)
    return (x >> mw) & ((1 << ew) - 1) == 0 and x & ((1 << mw) - 1)


def _float(w, x):
    return struct.unpack("<f" if w == 32 else "<d", struct.pack("<I" if w == 32 else "<Q", x))[0]


def _signed(x, w):
    x &= (1 << w) - 1
    return x - (1 << w) if x >> (w - 1) else x


def _int_to_float(w, rc, v):
    if v == 0:
        return 0, 0
    bits = exact_round(w, rc, Fraction(v))
    return bits, 0 if decode(w, bits) == v else PE


def _float_to_int(w, width, rc, x):
    ind = 1 << (width - 1)
    f = _float(w, x)
    if f != f or math.isinf(f):
        return ind, IE
    t = {0: round, 1: math.floor, 2: math.ceil, 3: math.trunc}[rc](f)
    if not (-ind <= t < ind):
        return ind, IE
    return t & ((1 << width) - 1), 0 if t == f else PE


def _narrow(rc, x):
    """binary64 -> binary32: exact_round's value; OE/PE on overflow, UE iff tiny at an UNBOUNDED exponent and inexact."""
    if _isnan(64, x):
        return None
    f = _float(64, x)
    sg = (x >> 63) << 31
    if math.isinf(f):
        return sg | 0x7f800000, 0
    if f == 0:
        return sg, 0
    de = DE if _isden(64, x) else 0
    v = decode(64, x)
    bits = exact_round(32, rc, v)
    # ⚠️ OVERFLOW AND TININESS ARE BOTH READ AFTER ROUNDING AT AN UNBOUNDED EXPONENT (IEEE 754 §7.4, §7.5). This
    # textbook's first draft tested overflow on the EXACT value (|v| > the largest finite), and the rule refused it at
    # round-down on max + half an ulp, which rounds to the largest finite with PE alone.
    mag = abs(v)
    k = mag.numerator.bit_length() - mag.denominator.bit_length()
    if Fraction(2) ** k > mag:
        k -= 1
    q = k - 23                                          # 24 significant bits at an unbounded exponent
    n = mag / Fraction(2) ** q
    fl, frac = n.numerator // n.denominator, n - n.numerator // n.denominator
    neg = v < 0
    up = (frac > Fraction(1, 2) or (frac == Fraction(1, 2) and fl % 2)) if rc == 0 else \
        (False if rc == 3 or frac == 0 else (neg if rc == 1 else not neg))
    r = (fl + (1 if up else 0)) * Fraction(2) ** q
    if r > Fraction(2) ** 128 - Fraction(2) ** 104:
        return bits, OE | PE | de
    if decode(32, bits) == v:
        return bits, de
    return bits, PE | de | (UE if r < Fraction(2) ** -126 else 0)


def _widen(x):
    if _isnan(32, x):
        return None
    return struct.unpack("<Q", struct.pack("<d", _float(32, x)))[0], DE if _isden(32, x) else 0


def lane_textbook(kind, rc, x, wide=False, width=32):
    """A lane's (value, flags) by the textbook, or None where it has no say (a NaN lane of a float -> float)."""
    if kind in ("dq2ps", "dq2pd"):
        return _int_to_float(32 if kind == "dq2ps" else 64, rc, _signed(x, 32))
    if kind in ("si2sd", "si2ss"):
        return _int_to_float(64 if kind == "si2sd" else 32, rc, _signed(x, 64 if wide else 32))
    if kind in ("ps2dq", "tps2dq"):
        return _float_to_int(32, 32, rc if kind == "ps2dq" else 3, x)
    if kind == "tpd2dq":
        return _float_to_int(64, 32, 3, x)
    if kind in ("tsd2si", "tss2si"):
        return _float_to_int(64 if kind == "tsd2si" else 32, width, 3, x)
    if kind in ("ps2pd", "ss2sd"):
        return _widen(x)
    if kind in ("pd2ps", "sd2ss"):
        return _narrow(rc, x)
    raise KeyError(kind)


# ── THE FORM ───────────────────────────────────────────────────────────────────────────────────────────────────────
def src_bits(e, shape, y2, mem, off, nbits):
    return (y2 if shape == "r" else mem >> (8 * off)) & ((1 << nbits) - 1)


def rule(fn, kind, e, shape, y1, y2, y3, rax, f, mx, mem, off, lane=lane_rule, tweak=None):
    """(YMM3, RAX, MXCSR, flags) after the form; `tweak` names one wrong rule (the arms)."""
    rc = (mx >> 13) & 3
    tw = tweak or ""
    if e == "vexs":
        mn, _k, w, _pp, _op, W, wrax = SCALARS[fn[2:]]
        if kind in ("si2sd", "si2ss"):
            wide = W == 1 and tw != "w1-as-int32"
            r, fl = lane(kind, rc, rax & (M64 if wide else 0xffffffff), wide=wide)
        else:
            sw = 64 if kind in ("tsd2si", "sd2ss") else 32
            r, fl = lane(kind, rc, src_bits(e, shape, y2, mem, off, sw), width=64 if W else 32)
            if tw in TRUNC_MOVED and kind in ("tsd2si", "tss2si"):
                r, fl = moved_truncation(sw, 64 if W else 32, src_bits(e, shape, y2, mem, off, sw), tw, r, fl)
        if wrax:
            if tw == "w0-as-64" and W == 0:
                r2, _f2 = lane(kind, rc, src_bits(e, shape, y2, mem, off, 64 if kind == "tsd2si" else 32), width=64)
                return y3, r2 & M64, mx | fl, f
            return y3, r & (M64 if W else 0xffffffff), mx | fl, f
        lo = (1 << w) - 1
        keep = (y3 if tw == "upper-from-dest" else y1) & M128 & ~lo
        return keep | r, rax, mx | fl, f
    _pre, _op, _pp, sw, dw, g, _rcf = KINDS[kind]
    k2 = kind
    if tw == "ps2dq-truncates" and kind == "ps2dq":
        k2 = "tps2dq"
    if tw == "tps2dq-rounds" and kind == "tps2dq":
        k2 = "ps2dq"
    sw, n = nsrc(kind, e)
    s = src_bits(e, shape, y2, mem, off, sw * n)
    if tw == "dq2pd-high" and kind == "dq2pd" and e != "vex256" and shape == "r":
        s = (y2 >> 64) & ((1 << 64) - 1)
    res = [lane(k2, rc, x) for x in lanes(s, sw, n)]
    if tw in TRUNC_MOVED and kind in ("tps2dq", "tpd2dq"):                 # the same function of the model, lane by lane (D710)
        res = [moved_truncation(sw, 32, x, tw, r, x2) for x, (r, x2) in zip(lanes(s, sw, n), res)]
    if tw == "saturates" and kind in ("ps2dq", "tps2dq", "tpd2dq"):
        res = [(_saturate(k2, rc, x, r), fl) for x, (r, fl) in zip(lanes(s, sw, n), res)]
    vals = pack([r & ((1 << dw) - 1) for r, _ in res], dw)
    fl = 0
    for i, (_r, x) in enumerate(res):
        if tw == "lane0-flags" and i:
            continue
        fl |= x
    if tw == "de-on-int-den" and kind in ("ps2dq", "tps2dq"):
        fl |= DE if any(_isden(32, x) for x in lanes(s, sw, n)) else 0
    if tw == "dq2ps-exact" and kind == "dq2ps":
        fl &= ~PE
    if tw == "ps2pd-no-de" and kind == "ps2pd":
        fl &= ~DE
    nbits = dw * n
    if e == "leg":
        old = y3 & ~M128 & M256
        if g == "narrow" and tw == "tpd2dq-keeps" and kind == "tpd2dq":
            old |= y3 & M128 & ~((1 << nbits) - 1)
        w3 = old | vals
    elif e == "vex128":
        w3 = vals
    else:
        w3 = vals | ((y3 & ~M128 & M256) if (g == "narrow" and tw == "narrow256-keeps") else 0)
    return w3 & M256, rax, mx | fl, f


# D707: the two limits of a truncation that shifts the significand in a 64-bit word. The rule above rounds an exact number and has neither, so a move of the rule shows
# nothing of them (gemini, line 225): these two are a model's own function with one of its limits off by one.
TRUNC_MOVED = ("shift-wraps", "shift-late")


def moved_truncation(sw, width, x, tw, r, fl):
    """The truncation of `x` by such a function: right (`r`, `fl`) but where its moved limit is asked."""
    ew, mw = (11, 52) if sw == 64 else (8, 23)
    k = ((x >> mw) & ((1 << ew) - 1)) - ((1 << (ew - 1)) - 1)              # the exponent
    sig = (x & ((1 << mw) - 1)) | 1 << mw
    if tw == "shift-wraps" and width == 64 and k == 64:                    # taken as in range: the 64-bit word has lost the top bit
        n = (sig << (k - mw)) & M64
        if n >= 1 << 63:                                                   # and what is left is out of range by its own size
            return r, fl
    elif tw == "shift-late" and k == mw - 1:                               # one bit of a fraction taken for no fraction: not shifted out, and no PE
        n = sig
    else:
        return r, fl
    return (-n if x >> (sw - 1) else n) & ((1 << width) - 1), 0


def _saturate(kind, rc, x, r):
    w = 64 if kind == "tpd2dq" else 32
    fv = _float(w, x)
    if fv != fv:
        return 0
    if fv >= 2 ** 31:
        return 0x7fffffff
    return r


WRONG = [("(a) cvtps2dq truncating (RC ignored)", "ps2dq-truncates"),
         ("(b) cvttps2dq rounding under RC", "tps2dq-rounds"),
         ("(c) the integer indefinite saturated (0x7FFFFFFF, NaN -> 0)", "saturates"),
         ("(d) DE on a denormal source of ps2dq / tps2dq", "de-on-int-den"),
         ("(e) cvtdq2ps never inexact (no PE)", "dq2ps-exact"),
         ("(f) cvtdq2pd reading the high quadword", "dq2pd-high"),
         ("(g) cvttpd2dq keeping 127:64", "tpd2dq-keeps"),
         ("(h) cvtps2pd raising no DE", "ps2pd-no-de"),
         ("(i) a VEX.256 narrowing keeping 255:128", "narrow256-keeps"),
         ("(j) a VEX scalar's 127:w from DEST, not SRC1", "upper-from-dest"),
         ("(k) VEX.W1 cvtsi2s* read as int32", "w1-as-int32"),
         ("(l) VEX.W0 cvtt*2si written as 64 bits", "w0-as-64"),
         ("(m) only lane 0's flags reach MXCSR", "lane0-flags"),
         ("(n) a truncation to 64 bits that takes 2^64 as in range", "shift-wraps"),
         ("(o) a truncation that keeps a fraction of one bit as an integer's", "shift-late")]


# ── THE ROWS ───────────────────────────────────────────────────────────────────────────────────────────────────────
def fb(w, v):
    return struct.unpack("<I" if w == 32 else "<Q", struct.pack("<f" if w == 32 else "<d", v))[0]


def designed(kind):
    """D436 §5's designed lane values for the SOURCE of `kind`."""
    if kind in ("dq2ps", "dq2pd", "si2sd", "si2ss"):
        vs = [0, 1, -1, 7, (1 << 24) + 1, -((1 << 24) + 3), (1 << 31) - 1, -(1 << 31), 0x01234567, 16777219,
              -16777217, 0x7ffffff3, 123456789, -987654321]
        return [v & 0xffffffff for v in vs]
    if kind in ("ps2dq", "tps2dq", "tss2si"):
        vs = [0.0, -0.0, 0.5, 1.5, 2.5, -0.5, -1.5, -2.5, 1.25, -1.75, 2147483520.0, 2147483648.0, -2147483648.0,
              -2147483904.0, 1e10, -1e10, 3.0e9]
        out = [fb(32, v) for v in vs]
        return out + [0x7fc00123, 0xffc00000, 0x7f800567, 0x7f800000, 0xff800000, 0x00000001, 0x807fffff, 0x00400000]
    if kind in ("tpd2dq", "tsd2si"):
        vs = [0.0, -0.0, 0.5, 1.5, -1.5, 2147483647.5, 2147483647.0, -2147483648.5, -2147483648.0, -2147483649.0,
              2147483648.0, 1e300, -1e300, 9.2233720368547748e18, -9.2233720368547758e18, 4503599627370497.5]
        out = [fb(64, v) for v in vs]
        return out + [0x7ff8000000000123, 0xfff8000000000000, 0x7ff0000000000567, 0x7ff0000000000000,
                      0x0000000000000001, 0x800fffffffffffff]
    if kind in ("ps2pd", "ss2sd"):
        vs = [1.0, -1.5, 0.1, 3.4028234663852886e38, 1.1754943508222875e-38]
        out = [fb(32, v) for v in vs]
        return out + [0, 0x80000000, 0x00000001, 0x807fffff, 0x00400000, 0x7f800000, 0xff800000, 0x7fc00123,
                      0x7f800567, 0xffa00001]
    if kind in ("pd2ps", "sd2ss"):
        vs = [1.0, -1.5, 0.1, 1e300, -1e300, 3.4028235677973366e38, 3.4028234663852886e38, 1e-40, -1e-45, 1e-50,
              1.1754942807573643e-38, 2.0 ** -149 * 1.5, 1.0000000596046448, 1.0000001788139343]
        out = [fb(64, v) for v in vs]
        return out + [0, 0x8000000000000000, 0x0000000000000001, 0x7ff0000000000000, 0x7ff8000000000123,
                      0x7ff0000000000567, 0xfff4000000000001]
    raise KeyError(kind)


ROWS = []   # (name, fn, kind, e, shape, y1, y2, y3, rax, f, mx, mem, off, w3, wrax, wmx, wf)


def textbook_check(fn, kind, e, shape, y1, y2, y3, rax, f, mx, mem, off):
    """Every lane the textbook has a say on, against the rule: [(lane, rule, textbook)] where they differ."""
    rc = (mx >> 13) & 3
    bad = []
    if e == "vexs":
        _mn, _k, _w, _pp, _op, W, _r = SCALARS[fn[2:]]
        if kind in ("si2sd", "si2ss"):
            xs = [rax & (M64 if W else 0xffffffff)]
        else:
            xs = [src_bits(e, shape, y2, mem, off, 64 if kind in ("tsd2si", "sd2ss") else 32)]
        for x in xs:
            t = lane_textbook(kind, rc, x, wide=W == 1, width=64 if W else 32)
            r = lane_rule(kind, rc, x, wide=W == 1, width=64 if W else 32)
            if t is not None and (t[0], t[1]) != (r[0], r[1]):
                bad.append((x, r, t))
        return bad
    sw, n = nsrc(kind, e)
    for x in lanes(src_bits(e, shape, y2, mem, off, sw * n), sw, n):
        t, r = lane_textbook(kind, rc, x), lane_rule(kind, rc, x)
        if t is not None and (t[0], t[1]) != (r[0], r[1]):
            bad.append((x, r, t))
    return bad


def near():
    """D707: the sources at which a truncation's own limits are asked, at VEX.W1, register form. In order: 2^64; an exponent one below the significand's length, the last
    bit set (a fraction of one bit); the greatest below 2^63; -2^63; the next below it. The first two were in no row, no theorem and no case (gemini, line 225)."""
    return [("x_vcvttsd2si_w1", (0x43f0000000000000, 0x4320000000000001, 0x43dfffffffffffff, 0xc3e0000000000000, 0xc3e0000000000001)),
            ("x_vcvttss2si_w1", (0x5f800000, 0x4a800001, 0x5effffff, 0xdf000000, 0xdf000001))]


def build():
    ROWS.clear()
    for k, (fn, _mn, kind, e, shape, _bs) in enumerate(OPS):
        rng = random.Random(436100 + k)
        if e == "vexs":
            srck = {"si2sd": "si2sd", "si2ss": "si2ss", "sd2ss": "sd2ss", "ss2sd": "ss2sd", "tsd2si": "tsd2si",
                    "tss2si": "tss2si"}[kind]
            D = designed(srck)
            n, sw = 1, (64 if kind in ("tsd2si", "sd2ss") else 32)
            nrows = 16
        else:
            D = designed(kind)
            sw, n = nsrc(kind, e)
            nrows = 8
        for i in range(nrows):
            if i < nrows - 2:
                xs = [D[(i * n + j + 3 * k) % len(D)] for j in range(n)]
            else:
                xs = [rng.getrandbits(sw) for _j in range(n)]
            if kind in ("si2sd", "si2ss") and fn.endswith("_w1"):
                xs = [((x | (rng.getrandbits(32) << 32)) if i % 3 else _signed(x, 32) & M64) for x in xs]
            S = pack(xs, sw)
            L = sw * n
            y3 = rng.getrandbits(256) | (1 << 255)
            y1 = rng.getrandbits(256) | (1 << 254)
            y2 = rng.getrandbits(256)
            rax = RAX_IN
            if kind in ("si2sd", "si2ss"):
                rax = xs[0] if fn.endswith("_w1") else (rng.getrandbits(32) << 32) | xs[0]
            else:
                y2 = (y2 & ~((1 << L) - 1)) | S
            mem = rng.getrandbits(512)
            aligned = e == "leg" and KINDS.get(kind, (None,) * 6)[5] in ("same", "narrow")
            off = (0 if i % 2 == 0 else 16) if aligned else (0 if i % 2 == 0 else 5)
            if shape == "m":
                mem = (mem & ~(((1 << L) - 1) << (8 * off))) | (S << (8 * off))
            f = ARITH if i % 2 else rng.getrandbits(12) & ARITH
            mx = MX | ((i % 4) << 13)
            name = "%s_s%d" % (fn[2:], i)
            bad = textbook_check(fn, kind, e, shape, y1, y2, y3, rax, f, mx, mem, off)
            if bad:
                x, r, t = bad[0]
                raise SystemExit("mk_cvt_rows: ⛔ row %s lane %x: the rule gives %s, the textbook %s" % (
                    name, x, tuple("%x" % v for v in r), tuple("%x" % v for v in t)))
            ROWS.append((name, fn, kind, e, shape, y1, y2, y3, rax, f, mx, mem, off)
                        + rule(fn, kind, e, shape, y1, y2, y3, rax, f, mx, mem, off))
    for fn, xs in near():                                                  # after every older row, from streams of their own
        kind, e, shape = next((o[2], o[3], o[4]) for o in OPS if o[0] == fn)
        sw, rng = 64 if kind == "tsd2si" else 32, random.Random("near_" + fn)
        for i, x in enumerate(xs):
            y1, y2, y3, mem = (rng.getrandbits(256) for _ in range(4))
            a = (kind, e, shape, y1, y2 >> sw << sw | x, y3, RAX_IN, ARITH if i % 2 else 0, MX | (i % 4) << 13, mem, 0)
            if textbook_check(fn, *a):
                raise SystemExit("mk_cvt_rows: ⛔ row %s_near%d: the rule and the textbook disagree" % (fn[2:], i))
            ROWS.append(("%s_near%d" % (fn[2:], i), fn) + a + rule(fn, *a))


def disagreements(tweak):
    return [r[0] for r in ROWS if rule(*r[1:13], tweak=tweak) != tuple(r[13:17])]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


CLANG = {   # MEASURED by oracle_availability.encode_forms at generation, written by script, never typed
    'x_cvtdq2ps_r': '0f5bda',
    'x_cvtdq2ps_m': '0f5b1b',
    'x_vcvtdq2ps128_r': 'c5f85bda',
    'x_vcvtdq2ps128_m': 'c5f85b1b',
    'x_vcvtdq2ps256_r': 'c5fc5bda',
    'x_vcvtdq2ps256_m': 'c5fc5b1b',
    'x_cvtps2dq_r': '660f5bda',
    'x_cvtps2dq_m': '660f5b1b',
    'x_vcvtps2dq128_r': 'c5f95bda',
    'x_vcvtps2dq128_m': 'c5f95b1b',
    'x_vcvtps2dq256_r': 'c5fd5bda',
    'x_vcvtps2dq256_m': 'c5fd5b1b',
    'x_cvttps2dq_r': 'f30f5bda',
    'x_cvttps2dq_m': 'f30f5b1b',
    'x_vcvttps2dq128_r': 'c5fa5bda',
    'x_vcvttps2dq128_m': 'c5fa5b1b',
    'x_vcvttps2dq256_r': 'c5fe5bda',
    'x_vcvttps2dq256_m': 'c5fe5b1b',
    'x_cvtdq2pd_r': 'f30fe6da',
    'x_cvtdq2pd_m': 'f30fe61b',
    'x_vcvtdq2pd128_r': 'c5fae6da',
    'x_vcvtdq2pd128_m': 'c5fae61b',
    'x_vcvtdq2pd256_r': 'c5fee6da',
    'x_vcvtdq2pd256_m': 'c5fee61b',
    'x_cvttpd2dq_r': '660fe6da',
    'x_cvttpd2dq_m': '660fe61b',
    'x_vcvttpd2dq128_r': 'c5f9e6da',
    'x_vcvttpd2dq128_m': 'c5f9e61b',
    'x_vcvttpd2dq256_r': 'c5fde6da',
    'x_vcvttpd2dq256_m': 'c5fde61b',
    'x_cvtps2pd_r': '0f5ada',
    'x_cvtps2pd_m': '0f5a1b',
    'x_vcvtps2pd128_r': 'c5f85ada',
    'x_vcvtps2pd128_m': 'c5f85a1b',
    'x_vcvtps2pd256_r': 'c5fc5ada',
    'x_vcvtps2pd256_m': 'c5fc5a1b',
    'x_cvtpd2ps_r': '660f5ada',
    'x_cvtpd2ps_m': '660f5a1b',
    'x_vcvtpd2ps128_r': 'c5f95ada',
    'x_vcvtpd2ps128_m': 'c5f95a1b',
    'x_vcvtpd2ps256_r': 'c5fd5ada',
    'x_vcvtpd2ps256_m': 'c5fd5a1b',
    'x_vcvtsi2sd_w0': 'c5f32ad8',
    'x_vcvtsi2sd_w1': 'c4e1f32ad8',
    'x_vcvtsi2ss_w0': 'c5f22ad8',
    'x_vcvtsi2ss_w1': 'c4e1f22ad8',
    'x_vcvtsd2ss_r': 'c5f35ada',
    'x_vcvtsd2ss_m': 'c5f35a1b',
    'x_vcvtss2sd_r': 'c5f25ada',
    'x_vcvttsd2si_w0': 'c5fb2cc2',
    'x_vcvttsd2si_w1': 'c4e1fb2cc2',
    'x_vcvttss2si_w0': 'c5fa2cc2',
    'x_vcvttss2si_w1': 'c4e1fa2cc2',
}


def asm_line(fn, mn, kind, e, shape):
    if e == "vexs":
        _m, _k, w, _pp, _op, W, wrax = SCALARS[fn[2:]]
        gpr = "%rax" if W else "%eax"
        if kind in ("si2sd", "si2ss"):
            return "%s %s, %%xmm1, %%xmm3" % (mn, gpr)
        if wrax:
            return "%s %%xmm2, %s" % (mn, gpr)
        return "%s %s, %%xmm1, %%xmm3" % (mn, "%xmm2" if shape == "r" else "(%rbx)")
    g = KINDS[kind][5]
    sreg = "%ymm2" if (e == "vex256" and g != "widen") else "%xmm2"
    dreg = "%ymm3" if (e == "vex256" and g != "narrow") else "%xmm3"
    if shape == "m":
        suffix = ("y" if e == "vex256" else "x") if (g == "narrow" and e != "leg") else ""
        return "%s%s (%%rbx), %s" % (mn, suffix, dreg)
    return "%s %s, %s" % (mn, sreg, dreg)


def measure():
    import oracle_availability as OA
    enc = OA.encode_forms([asm_line(fn, mn, k, e, s) for fn, mn, k, e, s, _b in OPS])
    print("CLANG = {")
    for fn, mn, k, e, s, _b in OPS:
        print("    %r: %r," % (fn, enc[asm_line(fn, mn, k, e, s)]))
    print("}")
    return 0


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    bad = [fn for fn, *_r, bs in OPS if CLANG.get(fn) != bs]
    say(len(CLANG) == len(OPS) == 53 and not bad,
        "the SDM derivation gives clang's bytes for all %d functions%s" % (len(OPS), (": %s" % bad[:5]) if bad else ""))
    build()
    say(len(ROWS) == sum(16 if o[3] == "vexs" else 8 for o in OPS) + 10, "%d rows over %d functions, 10 of them near rows" % (len(ROWS), len(OPS)))
    for tw, i in (("shift-wraps", 0), ("shift-late", 1)):
        say(sorted(disagreements(tw)) == ["vcvttsd2si_w1_near%d" % i, "vcvttss2si_w1_near%d" % i], "%s is refused by its two near rows and by no other (D707)" % tw)
    nchk = 0
    for r in ROWS:
        rc = (r[10] >> 13) & 3
        if r[3] != "vexs":
            sw, n = nsrc(r[2], r[3])
            nchk += sum(1 for x in lanes(src_bits(r[3], r[4], r[6], r[11], r[12], sw * n), sw, n)
                        if lane_textbook(r[2], rc, x) is not None)
    say(nchk > 1000, "the textbook re-derived %d packed lanes, every one equal to the rule" % nchk)
    for label, tw in WRONG:
        n = len(disagreements(tw))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    try:
        committed = open(os.path.join(HERE, "cvt_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed cvt_ops.S equals `--asm`")
    print("✅ mk_cvt_rows selftest" if ok else "⛔ mk_cvt_rows selftest FAILED")
    return 0 if ok else 1


ASM_HEAD = r"""/* hwprobe/cvt_ops.S — D436 set AI: the packed conversions (CVTDQ2PS, CVTPS2DQ, CVTTPS2DQ, CVTDQ2PD, CVTTPD2DQ,
   CVTPS2PD, CVTPD2PS at the legacy encoding, VEX.128 and VEX.256, register and memory) and the VEX scalar conversions
   (VCVTSI2SD/SS at W0 and W1, VCVTSD2SS, VCVTSS2SD, VCVTTSD2SI/SS at W0 and W1), in D361's frame (copied below unchanged
   from `vexsiln_ops.S`), so `cvt_probe.c` runs them against `cvt_rows.h`: YMM3 = DEST, YMM1 = SRC1 (the scalar forms),
   YMM2 or RBX = &mem[off] = the source, RAX the GPR operand. GENERATED by `mk_cvt_rows.py --asm`; its selftest refuses a
   committed copy that differs, and the probe refuses the run unless each function's bytes are the declared ones. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, kind, e, shape, bs in OPS:
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, asm_line(fn, mn, kind, e, shape), " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
    return "".join(out)


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    if "--measure" in sys.argv:
        return measure()
    build()
    if "--summary" in sys.argv:
        for fn, *_ in OPS:
            print("%-28s %3d" % (fn, sum(1 for r in ROWS if r[1] == fn)))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv:
        bad = 0
        for label, tw in WRONG:
            n = len(disagreements(tw))
            print("%-62s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            bad += n == 0
        return 1 if bad else 0
    plant = "--plant" in sys.argv
    print("/* GENERATED by hwprobe/mk_cvt_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _k, _e, _s, y1, y2, y3, rax, f, mx, mem, off, w3, wrax, wmx, wf in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x, 0x%03x},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, mx, rax, q(mem, 8), off, q(w3, 4), wrax, wmx, wf & ARITH))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, (fn, *_r, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
