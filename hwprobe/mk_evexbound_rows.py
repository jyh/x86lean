#!/usr/bin/env python3
"""hwprobe/mk_evexbound_rows.py — D543 set BQ (Z3-C10b): VRCP14PD, VRCP14PS, VRSQRT14PD and VRSQRT14PS at EVEX.128, .256
and .512, registers 0-15 and 16-31, register sources, refereed by a RANGE on silicon alone (x86isa implements no EVEX
encoding, D543 P1). The arm D543 adds: `EvexOp.pbound14`.

The SDM BOUNDS these results ("the maximum relative error for this approximation is less than 2^-14") and defines no value,
which is D449's T-bound tier, so a processor's lane is checked against a PREDICATE: set AP's method (`mk_bound_rows.py`)
at the strict 2^-14 and at both formats. Each lane of a source falls in one of three regions (D543 §2):
  EXACT    §1's special cases, bit for bit. Both operations: an SNaN quieted, a QNaN returned. RCP14: ±0 and the "very
           small denormal" row (|x| ≤ 2^-128 binary32, 2^-1024 binary64) give ∞ of its sign; ±∞ gives ±0 (not stated by
           the SDM: the model's PREDICTION, §1). RSQRT14: −0 gives −∞, +0 +∞, a negative value (−∞ and a negative
           denormal included) the QNaN indefinite, +∞ gives +0.
  CLAIMED  a normal source whose exact result is normal (RCP14 |x| ≤ 2^126 or 2^1022, RSQRT14 every positive normal): the
           lane must satisfy the strict integer predicate `X86.Bound14` states and proves the canonical value satisfies
           (`rcp14Within32/64`, `rsqrt14Within32/64`), mirrored here as `within`.
  HALTED   where the model stops (a denormal above the very-small row; every positive denormal for RSQRT14; VRCP14's
           underflow region): the lane is READ and printed, never judged (D543 §2; §3 P3 reads it).
THE FRAME is set AT's six registers with set BC's MXCSR fields (`mk_evexfp_rows.PRE_POST`, so `evexbound_ops.S` is
`--asm`'s), in a probe of its own, `evexbound_probe.c`, which MEASURES and prints every row whole (the six registers' 512
bits, MXCSR, the flags, whether the buffer is unchanged) and judges nothing. `--check` REFEREES: each destination lane as
above and the destination's bits 511:len zero; the other five registers equal to their seeds; MXCSR equal to its input (no
flag moves, §1); the six arithmetic flags unchanged; the buffer unchanged; and each source's destination identical at
MXCSR.RC 00, 01 and 11. VRCP14/VRSQRT14 need AVX512F (and VL below 512), inside set AT's four EBX features: no CPUID guard
of its own, so set AT's line in `legs-ran` covers the set.

EVERY LANE'S REGION AND EXACT VALUE ARE DERIVED TWICE, and `build` refuses a lane the two disagree on:
  THE TABLE      `lane`: over the bit fields, as `X86.Bound14.lane14` defines it.
  THE TEXTBOOK   `textbook`: the SDM's tables read as inequalities on the source's EXACT RATIONAL value, decoded by the
                 platform's IEEE float (`struct`), never by this file's fields, its results encoded by the platform too
                 (±∞, ±0, the indefinite as −NaN). Only a NaN's quieting is a bit (the SDM's: the top fraction bit).
and every CLAIMED lane's canonical value satisfies BOTH the integer predicate and the exact-rational bound; the canonical
values themselves are checked against a second construction (`canon_generic`, D543 step (a)'s, generic in the format).

Usage: mk_evexbound_rows.py [--plant-op | --summary | --refuse-wrong | --asm | --bytes | --check FILE [--exact | --plant]
                             | --selftest]
  (none)          the rows header for `evexbound_probe.c`
  --plant-op      declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --check F       referee the probe's output F: exit 1 on any OUT, 2 when F is not this generator's rows
  --exact         with --check: compare every CLAIMED lane with the CANONICAL value instead (§3 P3: a vendor is not the
                  canonical function, so on silicon this must report differences and exit 1)
  --plant         with --check: one CLAIMED lane's reading moved out of its bound (its top fraction bit flipped) before the
                  check: exactly that lane must be reported OUT (bound)
  --refuse-wrong  each wrong rule of D543 §3 P2 as a simulated processor (for (a), a wrong REFEREE), refused on named rows
  --bytes         prints the BYTES block from clang (one assembly unit per form), for pasting
NOT READ: memory sources, `{1toN}` and masking (Z2), {sae}, MXCSR.DAZ and FTZ (the model refuses a SIMD floating-point step
under either, D432).
"""
import contextlib
import io
import math
import os
import random
import re
import struct
import sys
from fractions import Fraction as Fr
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexmov_rows as A  # noqa: E402  set AT: the registers, the buffer, the C literal helper
import mk_evexfp_rows as FP  # noqa: E402  set BC: the MXCSR frame (PRE/POST)
import mk_bound_rows as AP  # noqa: E402  set AP: binary32's canonical values (X86.Bound's rcpCanon, rsqrtCanon)

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
MNS = ("vrcp14pd", "vrcp14ps", "vrsqrt14pd", "vrsqrt14ps")
KIND = {"vrcp14pd": (False, True), "vrcp14ps": (False, False), "vrsqrt14pd": (True, True), "vrsqrt14ps": (True, False)}
MX = (0x1F80, 0x3F80, 0x7F80)            # MXCSR.RC 00, 01, 11; every exception masked; DAZ and FTZ clear
PAIRS = ((2, 1), (18, 17), (2, 17), (18, 1))
ARITH = 0x8D5
FMT = {False: dict(w=32, p=24, ew=8, bias=127), True: dict(w=64, p=53, ew=11, bias=1023)}
# X86.Bound14's constants, typed from its text and checked against the format by the selftest: the largest normal biased
# exponent, and the bases of k in the RCP and RSQRT predicates (2·(bias + p − 1) and 3·(bias + p − 1)).
LIM = {False: (254, 300, 450), True: (2046, 2150, 3225)}
# The very-small row's largest fraction: 2^-128 (binary32) and 2^-1024 (binary64) as denormals.
VSMALL = {False: 2097152, True: 1125899906842624}
COUNT = {False: 80, True: 48}           # source values per format: whole rows at every length (16 and 8 lanes at 512)


def fields(dbl, x):
    f = FMT[dbl]
    return x >> (f["w"] - 1), (x >> (f["p"] - 1)) & ((1 << f["ew"]) - 1), x & ((1 << (f["p"] - 1)) - 1)


def top(dbl):
    return (1 << FMT[dbl]["ew"]) - 1


def mant(dbl, x):
    return (1 << (FMT[dbl]["p"] - 1)) | fields(dbl, x)[2]


def mask(dbl):
    return (1 << FMT[dbl]["w"]) - 1


def quiet(dbl):
    return 1 << (FMT[dbl]["p"] - 2)


def inf(dbl, s):
    return (s << (FMT[dbl]["w"] - 1)) | (top(dbl) << (FMT[dbl]["p"] - 1))


def indef(dbl):
    return 0xFFF8000000000000 if dbl else 0xFFC00000


# ── the predicates, as X86/Bound14.lean states them (integers over the bit patterns) ─────────────────────────────────
def within(rsq, dbl, x, r):
    emx, kr, ks = LIM[dbl]
    sx, ex, _ = fields(dbl, x)
    sr, er, _ = fields(dbl, r)
    if not 1 <= er <= emx:
        return False
    if not rsq:
        if sr != sx or er + ex > kr:
            return False
        t, pp = 1 << (kr - er - ex), mant(dbl, r) * mant(dbl, x)
        return 16383 * t < 16384 * pp < 16385 * t
    if sr != 0 or 2 * er + ex > ks:
        return False
    t, pp = 1 << (ks - 2 * er - ex), mant(dbl, r) * mant(dbl, r) * mant(dbl, x)
    return 268402689 * t < 268435456 * pp < 268468225 * t


def within_legacy(rsq, dbl, x, r):
    """D449's legacy bound, relative error at most 1.5 · 2^-12 (NON-strict), at this format: wrong rule (a)'s referee."""
    emx, kr, ks = LIM[dbl]
    sx, ex, _ = fields(dbl, x)
    sr, er, _ = fields(dbl, r)
    if not 1 <= er <= emx:
        return False
    if not rsq:
        if sr != sx or er + ex > kr:
            return False
        t, pp = 1 << (kr - er - ex), mant(dbl, r) * mant(dbl, x)
        return 8189 * t <= 8192 * pp <= 8195 * t
    if sr != 0 or 2 * er + ex > ks:
        return False
    t, pp = 1 << (ks - 2 * er - ex), mant(dbl, r) * mant(dbl, r) * mant(dbl, x)
    return 67059721 * t <= 67108864 * pp <= 67158025 * t


# ── the canonical values (D543 §2 (A)): binary32 X86.Bound's, binary64 X86.Bound14's ─────────────────────────────────
def canon(rsq, dbl, x, parity32=False):
    """`parity32` is wrong rule (e): binary64's significand doubled at an ODD biased exponent, binary32's rule."""
    if not dbl:
        return AP.rsqrt_canon(x) if rsq else AP.rcp_canon(x)
    s, e, f = fields(True, x)
    m = mant(True, x)
    if not rsq:
        if f == 0:
            return (s << 63) + ((2046 - e) << 52)
        return (s << 63) + ((2045 - e) << 52) + ((1 << 105) // m - (1 << 52))
    m2 = 2 * m if (e % 2 == 1 if parity32 else e % 2 == 0) else m
    q0 = isqrt((1 << 158) // m2)
    if q0 < (1 << 53):
        return (((1534 - (e + 1) // 2) << 52) + (q0 - (1 << 52))) & ((1 << 64) - 1)
    return (((1535 - (e + 1) // 2) << 52) + (q0 // 2 - (1 << 52))) & ((1 << 64) - 1)


def canon_generic(rsq, dbl, x):
    """A SECOND construction, D543 step (a)'s, generic in the format (p, bias): RCP the truncated quotient ⌊2^(2p−1)/m⌋,
    exact at a power of two; RSQRT ⌊√⌊2^c/m2⌋⌋ with c = 3p − 1 rounded up to even and m doubled when the UNBIASED exponent
    E − (bias + p − 1) is odd. No constant of this function is typed from X86.Bound14's text."""
    f = FMT[dbl]
    p, bias = f["p"], f["bias"]
    s, e, fr = fields(dbl, x)
    m = mant(dbl, x)

    def enc(sb, be, frac):
        return (sb << (f["w"] - 1)) | (be << (p - 1)) | frac
    if not rsq:
        if fr == 0:
            return enc(s, 2 * bias - e, 0)
        return enc(s, 2 * bias - 1 - e, (1 << (2 * p - 1)) // m - (1 << (p - 1)))
    b = bias + p - 1
    odd = (e - b) % 2 != 0
    m2, e2 = (2 * m, e - b - 1) if odd else (m, e - b)
    c = 3 * p - 1 + ((3 * p - 1) % 2)
    q0 = isqrt((1 << c) // m2)
    sc = -(c // 2) - e2 // 2
    q = q0
    if q0 >= (1 << p):
        q, sc = q0 // 2, sc + 1
    return enc(0, sc + p - 1 + bias, q - (1 << (p - 1)))


# ── THE TABLE: one lane, as X86.Bound14.lane14 defines it ───────────────────────────────────────────────────────────
def lane(rsq, dbl, x):
    """('exact', r) | ('claim', the canonical value) | ('halt', None)."""
    s, e, f = fields(dbl, x)
    if e == 0:
        if not rsq:
            return ("exact", inf(dbl, s)) if f <= VSMALL[dbl] else ("halt", None)
        if f == 0:
            return ("exact", inf(dbl, s))
        return ("exact", indef(dbl)) if s else ("halt", None)
    if e == top(dbl):
        if f:
            return ("exact", x | quiet(dbl))
        if not rsq:
            return ("exact", s << (FMT[dbl]["w"] - 1))
        return ("exact", 0 if s == 0 else indef(dbl))
    if rsq:
        return ("exact", indef(dbl)) if s else ("claim", canon(True, dbl, x))
    lim = 2044 if dbl else 252
    if e <= lim or (e == lim + 1 and f == 0):
        return ("claim", canon(False, dbl, x))
    return ("halt", None)


# ── THE TEXTBOOK: the SDM's tables on the exact rational value ─────────────────────────────────────────────────────
def as_float(dbl, x):
    return struct.unpack("<d", struct.pack("<Q", x))[0] if dbl else struct.unpack("<f", struct.pack("<I", x))[0]


def encode(dbl, v):
    return struct.unpack("<Q", struct.pack("<d", v))[0] if dbl else struct.unpack("<I", struct.pack("<f", v))[0]


def textbook(rsq, dbl, x):
    bias = FMT[dbl]["bias"]
    v = as_float(dbl, x)
    neg = math.copysign(1.0, v) < 0
    if math.isnan(v):
        return ("exact", x | quiet(dbl))                       # an SNaN quieted (its top fraction bit), a QNaN returned
    if rsq:
        if v == 0:
            return ("exact", encode(dbl, -math.inf if neg else math.inf))
        if neg:
            return ("exact", encode(dbl, -math.nan))           # the QNaN floating-point indefinite
        if math.isinf(v):
            return ("exact", encode(dbl, 0.0))
        return ("halt", None) if Fr(v) < Fr(2) ** (1 - bias) else ("claim", None)
    if math.isinf(v):
        return ("exact", encode(dbl, -0.0 if neg else 0.0))
    a = abs(Fr(v))
    if a <= Fr(2) ** (-(bias + 1)):                              # 0 and the very-small row: 2^-128, 2^-1024
        return ("exact", encode(dbl, -math.inf if neg else math.inf))
    if a < Fr(2) ** (1 - bias):                                   # a denormal above it
        return ("halt", None)
    if a <= Fr(2) ** (bias - 1):                                  # the claimed region: 2^126, 2^1022
        return ("claim", None)
    return ("halt", None)                                         # the underflow region


def exact_bound(rsq, dbl, x, r):
    """The SDM's bound in exact rationals, |r·x − 1| < 2^-14 or (1 − 2^-14)² < r²·x < (1 + 2^-14)², r a normal."""
    vr = as_float(dbl, r)
    if not (math.isfinite(vr) and abs(Fr(vr)) >= Fr(2) ** (1 - FMT[dbl]["bias"])):
        return False
    X, R, eps = Fr(as_float(dbl, x)), Fr(vr), Fr(1, 1 << 14)
    return abs(R * X - 1) < eps if not rsq else (1 - eps) ** 2 < R * R * X < (1 + eps) ** 2


# ── the functions, the sources and the rows ─────────────────────────────────────────────────────────────────────────
def ops():
    """(function, mnemonic, len, dst, src, asm): each mnemonic and length at four register pairs, all in 0-15, all in
    16-31, and each operand ALONE in 16-31 (so EVEX.R′ and EVEX.X are each read)."""
    out = []
    for mn in MNS:
        for ln in (128, 256, 512):
            r = W[ln][1]
            for d, s in PAIRS:
                out.append(("b_%s_%s_%d_%d" % (mn, W[ln][0], d, s), mn, ln, d, s, "%s %%%s%d, %%%s%d" % (mn, r, s, r, d)))
    return out


OPS = ops()
BYTES = {}
try:
    from evexbound_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def values(dbl):
    """The format's sources (D543 §2): every special case, the very-small row and the next ulp above it, denormals, the
    VRCP14 underflow boundary and the next ulp on each side, powers of two and four, both exponent extremes, then seeded
    random normals to COUNT. ⭐ D543 §11: the HALT-PRONE sources come FIRST (every one that halts either operation: the
    positive denormals, VRCP14's denormals above the very-small row and its underflow region), so a halted lane confines to
    the fewest rows and every function keeps rows the model runs whole (the pins' rows); and the random normals are drawn
    from the region both operations claim, the extremes being the fixed sources' job."""
    f = FMT[dbl]
    p, bias, w = f["p"], f["bias"], f["w"]
    ones, t, q, vs = (1 << (p - 1)) - 1, top(dbl), quiet(dbl), VSMALL[dbl]

    def E(e, fr=0, s=0):
        return (s << (w - 1)) | (e << (p - 1)) | fr
    v = [E(0, 1), E(0, vs), E(0, vs + 1), E(0, ones), E(0, vs + 1, 1), E(0, ones, 1),
         E(2 * bias - 1, 1), E(2 * bias - 1, 1, 1), E(2 * bias), E(t - 1, ones), E(t - 1, ones, 1),
         E(0), E(0, s=1), E(t), E(t, s=1), E(t, q | 0x123), E(t, q | 0x45, 1), E(t, 0x789), E(t, 0x456, 1),
         E(0, 1, 1), E(0, vs, 1), E(1), E(1, s=1), E(1, 1),
         E(2 * bias - 1), E(2 * bias - 2, ones), E(2 * bias - 1, s=1),
         E(bias), E(bias + 1), E(bias - 1), E(bias + 2), E(bias - 2), E(bias + 4)]
    rng = random.Random(543000 + int(dbl))
    while len(v) < COUNT[dbl]:
        v.append(E(rng.randint(1, 2 * bias - 2), rng.getrandbits(p - 1), rng.getrandbits(1)))
    return v


ROWS = []   # (name, op, chunk, seeds{reg: 64 bytes}, flags, mxcsr)


def build():
    """Each (mnemonic, length) reads every source of its format once: the sources in whole rows, the rows dealt to the
    four register pairs in turn, each row at the three RC settings. Refuses a lane the two derivations disagree on, and a
    claimed lane whose canonical value fails either the integer predicate or the exact-rational bound."""
    ROWS.clear()
    for mn in MNS:
        rsq, dbl = KIND[mn]
        w = FMT[dbl]["w"]
        vs = values(dbl)
        for x in vs:
            a, b = lane(rsq, dbl, x), textbook(rsq, dbl, x)
            if a[0] != b[0] or (a[0] == "exact" and a[1] != b[1]):
                raise SystemExit("⛔ %s: the two derivations disagree on 0x%x: table %s, textbook %s" % (mn, x, a, b))
            if a[0] == "claim" and not (within(rsq, dbl, x, a[1]) and exact_bound(rsq, dbl, x, a[1])):
                raise SystemExit("⛔ %s: the canonical value 0x%x of 0x%x is outside the bound" % (mn, a[1], x))
        for ln in (128, 256, 512):
            n = ln // w
            fns = [op for op in OPS if op[1] == mn and op[2] == ln]
            for ci in range(len(vs) // n):
                op = fns[ci % len(fns)]
                rnd = random.Random("bq_%s_%d" % (op[0], ci))
                seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
                bits = sum(x << (w * j) for j, x in enumerate(vs[ci * n:(ci + 1) * n]))
                hi = int.from_bytes(seeds[op[4]], "little") & ~((1 << ln) - 1)
                seeds[op[4]] = (hi | bits).to_bytes(64, "little")
                f = ARITH if rnd.getrandbits(1) else 0
                for mx in MX:
                    ROWS.append(("%s_c%d_rc%d" % (op[0], ci, (mx >> 13) & 3), op, ci, seeds, f, mx))


def asm():
    out = ["/* hwprobe/evexbound_ops.S — D543 set BQ (Z3-C10b): VRCP14PD/PS and VRSQRT14PD/PS in set BC's frame: set AT's",
           "   registers (ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's buffer),",
           "   with MXCSR loaded from the frame just before the instruction, stored just after it, and restored to 0x1F80.",
           "   GENERATED by `mk_evexbound_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe",
           "   refuses the run unless each function's bytes are the declared ones. */", "", FP.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[5], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexbound_rows.py%s. Do not edit. */" % (" --plant-op" if plant_op else ""),
           "/* D543: no CPUID guard of its own -- set BQ needs only set AT's four EBX features (AVX512F + VL) */"]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct brow BROWS[] = {")
    for name, op, _ci, seeds, f, mx in ROWS:
        out.append('  {"%s", %s, 0x%03x, 0x%04x, {%s}},' % (name, op[0], f, mx, A.q(b"".join(seeds[r] for r in REGS))))
    out.append("};")
    out.append("static const struct zop ZOPS[] = {")
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(BYTES[op[0]])
        if plant_op and i == 0:
            bb[-1] ^= 0x01
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    out.append("};")
    return "\n".join(out) + "\n"


def bytes_module():
    import oracle_availability as OA
    got = OA.encode_forms([op[5] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[5]])]
    if bad:
        raise SystemExit("⛔ the assembler refused %d forms (first: %s)" % (len(bad), bad[0]))
    return ('"""hwprobe/evexbound_bytes.py — GENERATED by `mk_evexbound_rows.py --bytes` (clang, one assembly unit '
            'per form).\nDo not edit: the selftest re-derives every entry from clang and refuses a difference."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op[0], got[op[5]]) for op in OPS) + "}\n")


# ── the referee ─────────────────────────────────────────────────────────────────────────────────────────────────────
def parse(text):
    """{row: (mxcsr, flags, buffer unchanged, [the six registers as ints]) or None for a row that faulted}, the brand."""
    got, brand = {}, "?"
    for line in text.splitlines():
        t = line.split()
        if t[:1] == ["brand"]:
            brand = line[6:].strip()
        elif len(t) == 11 and t[0] == "R":
            got[t[1]] = (int(t[2], 16), int(t[3], 16), t[4] == "1", [int(h, 16) for h in t[5:11]])
        elif len(t) == 3 and t[0] == "F":
            got[t[1]] = None
    return got, brand


def halts(op, seeds):
    """True when some lane of the row's source is in a region the model HALTS on (D543 §2): the step then halts."""
    rsq, dbl = KIND[op[1]]
    return any(lane(rsq, dbl, x)[0] == "halt" for _j, x, _r in lanes_of(op, seeds, 0))


def model_dst(op, seeds):
    """The destination the MODEL writes for a row no lane of which halts: each lane its table value (the canonical value
    for a claimed lane), bits 511:len zero. The pins (`mk_evexbound_anchors.py`) state it of `step`."""
    rsq, dbl = KIND[op[1]]
    w = FMT[dbl]["w"]
    return sum(lane(rsq, dbl, x)[1] << (w * j) for j, x, _r in lanes_of(op, seeds, 0))


def lanes_of(op, seeds, dv):
    """[(j, x, r)]: each lane of the row's source and of the destination value read."""
    rsq, dbl = KIND[op[1]]
    w, m = FMT[dbl]["w"], mask(dbl)
    src = int.from_bytes(seeds[op[4]], "little")
    return [(j, (src >> (w * j)) & m, (dv >> (w * j)) & m) for j in range(op[2] // w)]


def judge(got, exact=False, legacy=False):
    """(OUT lines, READ lines, counts): every row against its frame, MXCSR, flags, buffer and lanes."""
    outs, reads = [], []
    c = dict(lanes=0, exact=0, claim=0, halt=0, diffs=0)
    base = {}
    for name, op, ci, seeds, f, mx in ROWS:
        g = got[name]
        if g is None:
            outs.append((name, "OUT %s FAULTED (a register form must run)" % name))
            continue
        mxo, fo, mem, regs = g
        rsq, dbl = KIND[op[1]]
        if mxo != mx:
            outs.append((name, "OUT %s MXCSR %04x after, %04x before (no flag moves, D543 §1)" % (name, mxo, mx)))
        if (fo & ARITH) != (f & ARITH):
            outs.append((name, "OUT %s FLAGS %03x after, %03x before" % (name, fo & ARITH, f & ARITH)))
        if not mem:
            outs.append((name, "OUT %s MEMORY written by a register form" % name))
        for k, r in enumerate(REGS):
            if r != op[3] and regs[k] != int.from_bytes(seeds[r], "little"):
                outs.append((name, "OUT %s FRAME zmm%d changed (not the destination)" % (name, r)))
        dv = regs[REGS.index(op[3])]
        if dv >> op[2]:
            outs.append((name, "OUT %s FRAME zmm%d bits 511:%d not zero" % (name, op[3], op[2])))
        for j, x, r in lanes_of(op, seeds, dv):
            c["lanes"] += 1
            cls, v = lane(rsq, dbl, x)
            c[cls] += 1
            if cls == "exact" and r != v:
                outs.append((name, "OUT %s lane %d x %x r %x want %x (special)" % (name, j, x, r, v)))
            elif cls == "claim":
                if exact:
                    c["diffs"] += r != v
                elif not (within_legacy if legacy else within)(rsq, dbl, x, r):
                    outs.append((name, "OUT %s lane %d x %x r %x (bound)" % (name, j, x, r)))
            elif cls == "halt" and name.endswith("_rc0"):
                s, e, fr = fields(dbl, r)
                reads.append("READ %s lane %d x %x r %x %s" % (name, j, x, r, "nan" if e == top(dbl) and fr else
                             "inf" if e == top(dbl) else "zero" if e == 0 and fr == 0 else
                             "denormal" if e == 0 else "normal"))
        key = (op[0], ci)
        if key in base and base[key] != dv:
            outs.append((name, "OUT %s differs from its RC=00 row (MXCSR.RC must not matter)" % name))
        base.setdefault(key, dv)
    return outs, reads, c


def check(text, exact=False, plant=False, legacy=False):
    got, brand = parse(text)
    want = {r[0] for r in ROWS}
    if set(got) != want:
        print("⛔ REFUSED: %d rows read, %d expected, %d of them absent (the output is not this generator's rows)"
              % (len(got), len(want), len(want - set(got))))
        return 2
    planted = None
    if plant:
        for name, op, _ci, seeds, _f, _mx in ROWS:
            if name.endswith("_rc0") and got[name] is not None:
                rsq, dbl = KIND[op[1]]
                j, x, r = lanes_of(op, seeds, got[name][3][REGS.index(op[3])])[0]
                if lane(rsq, dbl, x)[0] == "claim":
                    k = REGS.index(op[3])
                    regs = list(got[name][3])
                    regs[k] ^= quiet(dbl)
                    got[name] = got[name][:3] + (regs,)
                    planted = (name, j)
                    break
    outs, reads, c = judge(got, exact, legacy)
    print("brand %s" % brand)
    if exact:
        print("exact mode: %d claimed lanes read, %d differ from the canonical value" % (c["claim"], c["diffs"]))
        return 1 if c["diffs"] else 0
    for _n, line in outs:
        print(line)
    for line in reads:
        print(line)
    if planted:
        print("plant: %s lane %d (its top fraction bit flipped)" % planted)
    print("lanes %d (exact %d, claimed %d, halted %d READ on %d rc0 lines) out %d%s"
          % (c["lanes"], c["exact"], c["claim"], c["halt"], len(reads), len(outs), " (legacy referee)" if legacy else ""))
    return 1 if outs else 0


def walk_edge(rsq, dbl, x, r0):
    """The first value above r0 the strict predicate refuses (binary search: at binary64 the edge is ~2^38 ulps away)."""
    lo, hi = 0, 1
    while within(rsq, dbl, x, r0 + hi):
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if within(rsq, dbl, x, r0 + mid):
            lo = mid
        else:
            hi = mid
    return r0 + lo, r0 + hi


def simulate(defect=None, off=0):
    """A simulated processor's output for every row: the canonical lanes (moved `off` ulps toward zero, in bound for a
    small `off`), §1's special cases, a halted lane written as the format's smallest denormal; with `defect`, one wrong
    rule of D543 §3 P2."""
    lines = ["brand simulated"]
    for name, op, _ci, seeds, f, mx in ROWS:
        rsq, dbl = KIND[op[1]]
        regs = {r: int.from_bytes(seeds[r], "little") for r in REGS}
        d, s, ln = op[3], op[4], op[2]
        if defect == "alias-x" and s >= 16:
            s -= 16
        ldbl = False if (defect == "ps-at-pd" and dbl) else dbl
        w, m = FMT[ldbl]["w"], mask(ldbl)
        src, out, first, claimed = regs[s], 0, True, False
        for j in range(ln // w):
            x = (src >> (w * j)) & m
            cls, v = lane(rsq, ldbl, x)
            if cls == "halt":
                v = 1
            elif cls == "claim":
                if defect == "parity32" and rsq and ldbl:
                    v = canon(True, True, x, parity32=True)
                elif defect == "edge" and first:
                    v = walk_edge(rsq, ldbl, x, v)[1]
                elif defect == "rc-dep" and (mx >> 13) & 3 and fields(ldbl, v)[2] >= 1:
                    v -= 1
                elif off and fields(ldbl, v)[2] >= off:
                    v -= off
                first = False
                claimed = True
            elif defect == "rcp-inf" and not rsq and fields(ldbl, x)[1] == top(ldbl) and not fields(ldbl, x)[2]:
                v = x
            elif defect == "rsq-neg0" and rsq and x == 1 << (w - 1):
                v = inf(ldbl, 0)
            out |= v << (w * j)
        if defect == "keep-high":
            out |= regs[d] & ~((1 << ln) - 1)
        if defect == "alias-r" and d >= 16:
            d -= 16
        regs[d] = out
        if defect == "neighbour":
            regs[d + 1] = out
        mxo = mx | 0x20 if defect == "pe-raised" and claimed else mx
        fo = f ^ 0x001 if defect == "cf-written" else f
        lines.append("R %s %04x %03x %d %s" % (name, mxo, fo, defect != "mem-written",
                                               " ".join("%0128x" % regs[r] for r in REGS)))
    return "\n".join(lines)


WRONG = [
    ("(a) D449's legacy bound, 1.5·2^-12 non-strict, as the referee: it ACCEPTS a lane the strict 2^-14 refuses", "edge"),
    ("(b) RCP14(±∞) as ±∞", "rcp-inf"),
    ("(c) RSQRT14(−0) as +∞", "rsq-neg0"),
    ("(d) binary32 lanes at a PD spelling", "ps-at-pd"),
    ("(e) binary64's RSQRT parity taken from binary32 (m doubled at an ODD biased exponent)", "parity32"),
    ("(f1) a destination in 16-31 written to 0-15 (EVEX.R' dropped)", "alias-r"),
    ("(f2) the r/m register in 16-31 read from 0-15 (EVEX.X dropped)", "alias-x"),
    ("(g) bits 511:len KEPT (no EVEX zeroing)", "keep-high"),
    # Beyond D543 §3 P2's list, one wrong rule for each arm no rule above reaches alone:
    ("(h) the result depends on MXCSR.RC (each claimed lane one ulp lower, inside the bound, at RC 01 and 11)", "rc-dep"),
    ("(i) PE raised on an approximation (the SDM: SIMD floating-point exceptions None, MXCSR unchanged)", "pe-raised"),
    ("(j) an arithmetic flag written (CF toggled)", "cf-written"),
    ("(k) the result also written to the next register (zmm3 or zmm19)", "neighbour"),
    ("(l) the buffer written by a register form", "mem-written"),
]


def refused(defect):
    """(rows the strict referee refuses on the simulated wrong rule, rows the legacy referee refuses on it)."""
    got = parse(simulate(defect))[0]
    strict = sorted({n for n, _l in judge(dict(got))[0]}, key=[r[0] for r in ROWS].index)
    legacy = sorted({n for n, _l in judge(dict(got), legacy=True)[0]}) if defect == "edge" else None
    return strict, legacy


def model_spellings():
    """The spellings the MODEL implements, read from X86/Syntax.lean: `EvexOp.mnemonic`'s four pbound14 lines."""
    src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    return set(re.findall(r'\| \.pbound14 (?:true|false) (?:true|false) \.\. => "([a-z0-9]+)"', src))


def selftest():
    ok = True

    def say(cnd, what):
        nonlocal ok
        print(("  ✔ " if cnd else "  ⛔ ") + what)
        ok = ok and bool(cnd)
    import oracle_availability as OA
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[5] for op in OPS])
    bad = [op[0] for op in OPS if got[op[5]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    bs = {op[0]: bytes.fromhex(BYTES[op[0]]) for op in OPS if op[0] in BYTES}
    say(all(len(b) <= 8 for b in bs.values()), "every encoding fits the probe's 8-byte op slot")
    ll = {128: 0, 256: 1, 512: 2}
    say(bs and all(bs[op[0]][0] == 0x62 and (bs[op[0]][3] >> 5) & 3 == ll[op[2]] for op in OPS if op[0] in bs),
        "every encoding is EVEX (62) with L'L its function's length (00, 01, 10; %d)" % len(bs))
    # EVEX.{128,256,512}.66.0F38.W1 (PD) / W0 (PS) 4C (RCP14) / 4E (RSQRT14) /r; EVEX.vvvv reserved 1111b, V' 1
    wrong_op = [op[0] for op in OPS if op[0] in bs and (
        bs[op[0]][1] & 7 != 2 or bs[op[0]][2] & 3 != 1 or (bs[op[0]][2] >> 7) != int(KIND[op[1]][1])
        or (bs[op[0]][2] >> 3) & 0xF != 0xF or not (bs[op[0]][3] >> 3) & 1
        or bs[op[0]][4] != (0x4E if KIND[op[1]][0] else 0x4C) or len(bs[op[0]]) != 6)]
    say(bs and not wrong_op, "every encoding is map 0F38, pp 66, EVEX.W1 for PD and W0 for PS, opcode 4C (RCP14) or 4E "
        "(RSQRT14), vvvv 1111 and V' 1 (reserved), a register ModRM, no immediate (%d%s)"
        % (len(bs), (": %s" % wrong_op[:4]) if wrong_op else ""))
    model = model_spellings()
    say({o[1] for o in OPS} == set(MNS) == model, "every mnemonic has functions, and they are the model's four spellings "
        "read from X86/Syntax.lean (%s)" % sorted(model))
    for mn in MNS:
        banks = {o[2]: set() for o in OPS if o[1] == mn}
        for o in OPS:
            if o[1] == mn:
                banks[o[2]].add((o[3] >= 16, o[4] >= 16))
        say(all(v == {(False, False), (True, True), (False, True), (True, False)} for v in banks.values()),
            "%s at every length: all registers in 0-15, all in 16-31, and each operand ALONE in 16-31" % mn)
    # the constants typed from X86.Bound14's text, against the format
    for dbl in (False, True):
        f = FMT[dbl]
        b = f["bias"] + f["p"] - 1
        say(LIM[dbl] == (top(dbl) - 1, 2 * b, 3 * b) and VSMALL[dbl] == 1 << (f["p"] - 3)
            and as_float(dbl, VSMALL[dbl]) == 2.0 ** (-(f["bias"] + 1)),
            "binary%d: X86.Bound14's constants (%d, %d, %d) are the largest normal exponent and 2B, 3B with B = bias + p "
            "- 1 = %d; the very-small row's fraction %d is 2^-%d" % (f["w"], *LIM[dbl], b, VSMALL[dbl], f["bias"] + 1))
    # the canonical values against a second construction, on every claimed source and 4,000 random normals a format
    rng, n_c, bad_c = random.Random(5431), 0, []
    for dbl in (False, True):
        xs = values(dbl) + [(rng.getrandbits(1) << (FMT[dbl]["w"] - 1)) | (rng.randint(1, top(dbl) - 1)
                            << (FMT[dbl]["p"] - 1)) | rng.getrandbits(FMT[dbl]["p"] - 1) for _ in range(4000)]
        for rsq in (False, True):
            for x in xs:
                if lane(rsq, dbl, x)[0] == "claim":
                    n_c += 1
                    if canon(rsq, dbl, x) != canon_generic(rsq, dbl, x) or not within(rsq, dbl, x, canon(rsq, dbl, x)) \
                            or not exact_bound(rsq, dbl, x, canon(rsq, dbl, x)):
                        bad_c.append((rsq, dbl, hex(x)))
    say(not bad_c, "the canonical values equal step (a)'s generic construction and satisfy both the integer predicate and "
        "the exact-rational bound on all %d claimed sources%s" % (n_c, (": %s" % bad_c[:3]) if bad_c else ""))
    # edge walks: from the canonical value, the last accepted and the first refused flip exactly at 2^-14 in rationals
    rng, nw, okw = random.Random(5432), 0, 0
    for dbl in (False, True):
        for _ in range(40):
            x = (rng.randint(2, top(dbl) - 3) << (FMT[dbl]["p"] - 1)) | rng.getrandbits(FMT[dbl]["p"] - 1)
            for rsq in (False, True):
                if lane(rsq, dbl, x)[0] != "claim":
                    continue
                r0 = canon(rsq, dbl, x)
                last, first = walk_edge(rsq, dbl, x, r0)
                if fields(dbl, first)[1] != fields(dbl, r0)[1]:
                    continue
                nw += 1
                okw += exact_bound(rsq, dbl, x, last) and not exact_bound(rsq, dbl, x, first) \
                    and within_legacy(rsq, dbl, x, first)
    say(nw >= 120 and okw == nw, "the strict predicate flips exactly at 2^-14 in exact rationals on %d of %d walked edges, "
        "and D449's legacy bound accepts every first refused value (wrong rule (a) is reachable)" % (okw, nw))
    build()
    say(True, "every lane's two derivations agree (the table over the fields; the SDM's tables over the exact rational "
        "value), and every claimed canonical value is inside both bounds: %d rows" % len(ROWS))
    for mn in MNS:
        rsq, dbl = KIND[mn]
        cls = {}
        for x in values(dbl):
            v = as_float(dbl, x)
            key = ("nan" if math.isnan(v) else "inf" if math.isinf(v) else "zero" if v == 0 else
                   "denormal" if abs(Fr(v)) < Fr(2) ** (1 - FMT[dbl]["bias"]) else "normal")
            cls.setdefault(lane(rsq, dbl, x)[0], set()).add(key)
        say(set(cls) == {"exact", "claim", "halt"} and {"nan", "inf", "zero", "denormal"} <= cls["exact"]
            and "normal" in cls["claim"] and "denormal" in cls["halt"] and ("normal" in cls["halt"]) == (not rsq),
            "%s reads every region: EXACT %s, CLAIMED %s, HALTED %s" % (mn, sorted(cls.get("exact", ())),
                                                                       sorted(cls.get("claim", ())),
                                                                       sorted(cls.get("halt", ()))))
    vb = {}
    for dbl in (False, True):
        vs, bias, vsm = values(dbl), FMT[dbl]["bias"], VSMALL[dbl]
        e2 = (2 * bias - 1) << (FMT[dbl]["p"] - 1)
        vb[dbl] = all(z in vs for z in (vsm, vsm + 1, e2, e2 - 1, e2 + 1))
    say(vb[False] and vb[True], "both formats read the very-small row and the next ulp above it, and the VRCP14 underflow "
        "boundary and the next ulp on each side")
    say(len({r[0] for r in ROWS}) == len(ROWS) and all(any(r[1] is op for r in ROWS) for op in OPS),
        "%d rows, names distinct, every function run" % len(ROWS))
    whole = {op[0] for (_n, op, _ci, sd, _f, _mx) in ROWS if not halts(op, sd)}
    say(whole == {op[0] for op in OPS}, "every function has a row the model runs whole, no lane halting (the pins' rows): "
        "%d of %d functions; %d of %d rows" % (len(whole), len(OPS), sum(1 for r in ROWS if not halts(r[1], r[3])),
                                               len(ROWS)))
    wr = [r for r in ROWS if r[1][2] < 512]
    say(wr and all(int.from_bytes(r[3][r[1][3]], "little") >> r[1][2] for r in wr),
        "every write below 512 bits has a destination seed non-zero above its length (%d rows)" % len(wr))

    def run(text, **kw):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = check(text, **kw)
        return rc, buf.getvalue()
    say(run(simulate())[0] == 0, "control: a simulated canonical processor passes the check")
    say(run(simulate(), exact=True)[0] == 0, "control: ... and reads 0 differences in exact mode")
    say(run(simulate(off=37))[0] == 0 and run(simulate(off=37), exact=True)[0] == 1,
        "a simulated vendor 37 ulps off the canonical value passes the RANGE check and reds in exact mode")
    rc_p, out_p = run(simulate(), plant=True)
    bl = [ln for ln in out_p.splitlines() if ln.startswith("OUT ") and ln.endswith("(bound)")]
    pl = [ln for ln in out_p.splitlines() if ln.startswith("plant: ")]
    say(rc_p == 1 and len(bl) == 1 and len(pl) == 1 and bl[0].split()[1:4] == pl[0].split()[1:2] + ["lane"]
        + pl[0].split()[3:4], "the plant: exactly one lane OUT of its bound, the planted one (%s)" % (pl[0] if pl else "-"))
    say(run(simulate().replace("R b_vrcp14ps_z_2_1_c0_rc1 ", "R b_vrcp14ps_z_2_1_c0_rc9 "))[0] == 2,
        "an output missing one row is REFUSED (rc 2), never judged")
    for label, d in WRONG:
        s_, l_ = refused(d)
        if d == "edge":
            say(s_ and l_ == [], "%s: the strict referee refuses %d rows (first: %s), the legacy one %d"
                % (label, len(s_), s_[0] if s_ else "-", len(l_ or [])))
        else:
            say(s_, "%s refused on %d rows (first: %s)" % (label, len(s_), s_[0] if s_ else "-"))
    hd = header()
    say("ZREQ_ECX7" not in hd and "ZREQ_EBX7" not in hd,
        "the rows header requires no CPUID bit of its own (set AT's four EBX features only)")
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    r_ = re.findall(r"grep -q '\^REFUSED (b_\w+):' evexbound_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    arms = [a for a in ("--check evexbound.out >", "--check evexbound.out --exact", "--check evexbound.out --plant")
            if a in wf]
    say(len(arms) == 3, "hwprobe.yml runs the range check, the exact arm and the plant arm (%d of 3)" % len(arms))
    try:
        committed = open(os.path.join(HERE, "evexbound_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexbound_ops.S equals `--asm`")
    print("✅ mk_evexbound_rows selftest" if ok else "⛔ mk_evexbound_rows selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--bytes" in sys.argv:
        sys.stdout.write(bytes_module())
        return 0
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for op in OPS:
            print("%-28s %s" % (op[0], op[5]))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            s_, l_ = refused(d)
            hit = s_ and (d != "edge" or l_ == [])
            print("%-100s refused on %3d of %d rows%s%s" % (label, len(s_), len(ROWS), ("; first %s" % s_[0]) if s_ else "",
                                                          "" if hit else "  ⛔ NOT REFUSED"))
            zero += not hit
        return 1 if zero else 0
    if "--check" in sys.argv:
        f = sys.argv[sys.argv.index("--check") + 1]
        return check(open(f, encoding="utf-8", errors="replace").read(), exact="--exact" in sys.argv,
                     plant="--plant" in sys.argv)
    sys.stdout.write(header("--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
