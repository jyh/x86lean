#!/usr/bin/env python3
"""hwprobe/mk_tail_rows.py — D441 set AN: D440's class (5), the last userland class with a referee on BOTH runners, at
the shapes the corpus reads (every one a register form): ROUNDSD/SS at imm8 0x4 and 0x8-0xC, ROUNDPD, VROUNDPD/PS at
VEX.256, VROUNDSD/SS; MPSADBW and VMPSADBW (VEX.128, VEX.256); PHMINPOSUW and VPHMINPOSUW; PHADDSW and VPHADDSW (VEX.128,
VEX.256); VPCMPGTQ and VPMAXSB at VEX.256; PBLENDVB and BLENDVPS (XMM0 the implicit mask); VPERMILPD imm8 at VEX.128; XLATB.
x86isa refuses every one under both CR4 arms (D441 §1), so this set is their only referee. Set AF's probe (`vexfp_probe.c`,
its rows header renamed) runs `tail_ops.S` in this frame:

  YMM3 = the destination (compared in all 256 bits), YMM1 = SRC1 (VEX) and, copied into XMM0, the blend mask, YMM2 = the
  source, MXCSR in and out (ROUND* reads RC at imm8[2] = 1 and raises IE and PE), RAX in and out (XLATB), RBX = &mem[off]
  (XLATB's table), the six arithmetic flags in and out (none of these writes one).

Every ROUND* lane is derived by step (a)'s textbook (exact rationals, D441 §6); every other output by D441 §2's rule. The
arms are wrong rules; each must disagree with the right one on at least one row (`--reach`).

THE NEAR ROWS (D689). The 24 drawn rows of a function never put two quadwords one apart, nor SRC2's signed byte one above
SRC1's, and no 128-bit MPSADBW had imm8 bit 0 set. One more row each for VPCMPGTQ and VPMAXSB, and two functions of four rows
(MPSADBW at 3, VMPSADBW at 5), stand after every older row on streams of their own, so no older row moves. D709: one more row
each for PHMINPOSUW and VPHMINPOSUW, whose least word is one below the least word before it. D718: six functions of four rows, MPSADBW and
VMPSADBW with a selector of 7 and with the reserved bits of imm8 set, and one row each for five ROUND* whose SNaN has its HIGHEST payload
bit set, the bit under the quiet bit.

Usage: mk_tail_rows.py [--plant | --plant-op | --summary | --reach | --asm | --selftest]"""
import math
import os
import random
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
import portable as P  # noqa: E402

ARITH = 0x8d5
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
MX0 = 0x1F80
PLANT_ROW = "x_roundsd09_s3"

# (function, the instruction, bytes from clang via oracle_availability.encode_forms; the selftest re-checks them)
OPS = [
    ("x_roundsd04", "roundsd $0x4, %xmm2, %xmm3", "660f3a0bda04"),
    ("x_roundsd08", "roundsd $0x8, %xmm2, %xmm3", "660f3a0bda08"),
    ("x_roundsd09", "roundsd $0x9, %xmm2, %xmm3", "660f3a0bda09"),
    ("x_roundsd0a", "roundsd $0xa, %xmm2, %xmm3", "660f3a0bda0a"),
    ("x_roundsd0b", "roundsd $0xb, %xmm2, %xmm3", "660f3a0bda0b"),
    ("x_roundsd0c", "roundsd $0xc, %xmm2, %xmm3", "660f3a0bda0c"),
    ("x_roundss04", "roundss $0x4, %xmm2, %xmm3", "660f3a0ada04"),
    ("x_roundss08", "roundss $0x8, %xmm2, %xmm3", "660f3a0ada08"),
    ("x_roundss09", "roundss $0x9, %xmm2, %xmm3", "660f3a0ada09"),
    ("x_roundss0a", "roundss $0xa, %xmm2, %xmm3", "660f3a0ada0a"),
    ("x_roundss0b", "roundss $0xb, %xmm2, %xmm3", "660f3a0ada0b"),
    ("x_roundss0c", "roundss $0xc, %xmm2, %xmm3", "660f3a0ada0c"),
    ("x_roundpd00", "roundpd $0x0, %xmm2, %xmm3", "660f3a09da00"),
    ("x_vroundpd256_00", "vroundpd $0x0, %ymm2, %ymm3", "c4e37d09da00"),
    ("x_vroundps256_00", "vroundps $0x0, %ymm2, %ymm3", "c4e37d08da00"),
    ("x_vroundsd09", "vroundsd $0x9, %xmm2, %xmm1, %xmm3", "c4e3710bda09"),
    ("x_vroundsd0b", "vroundsd $0xb, %xmm2, %xmm1, %xmm3", "c4e3710bda0b"),
    ("x_vroundss0b", "vroundss $0xb, %xmm2, %xmm1, %xmm3", "c4e3710ada0b"),
    ("x_mpsadbw00", "mpsadbw $0x0, %xmm2, %xmm3", "660f3a42da00"),
    ("x_mpsadbw04", "mpsadbw $0x4, %xmm2, %xmm3", "660f3a42da04"),
    ("x_vmpsadbw128_00", "vmpsadbw $0x0, %xmm2, %xmm1, %xmm3", "c4e37142da00"),
    ("x_vmpsadbw128_04", "vmpsadbw $0x4, %xmm2, %xmm1, %xmm3", "c4e37142da04"),
    ("x_vmpsadbw256_00", "vmpsadbw $0x0, %ymm2, %ymm1, %ymm3", "c4e37542da00"),
    ("x_vmpsadbw256_24", "vmpsadbw $0x24, %ymm2, %ymm1, %ymm3", "c4e37542da24"),
    # ⚠️ NOT a corpus shape: at 0x0 and 0x24 both lanes' selectors are equal, so no corpus imm8 can tell imm8[5:3] from
    # imm8[2:0] (the selftest's arm read 0 rows). 0x1d (low 5, high 3) reads the field split on silicon.
    ("x_vmpsadbw256_1d", "vmpsadbw $0x1d, %ymm2, %ymm1, %ymm3", "c4e37542da1d"),
    ("x_phminposuw", "phminposuw %xmm2, %xmm3", "660f3841da"),
    ("x_vphminposuw", "vphminposuw %xmm2, %xmm3", "c4e27941da"),
    ("x_phaddsw", "phaddsw %xmm2, %xmm3", "660f3803da"),
    ("x_vphaddsw128", "vphaddsw %xmm2, %xmm1, %xmm3", "c4e27103da"),
    ("x_vphaddsw256", "vphaddsw %ymm2, %ymm1, %ymm3", "c4e27503da"),
    ("x_vpcmpgtq256", "vpcmpgtq %ymm2, %ymm1, %ymm3", "c4e27537da"),
    ("x_vpmaxsb256", "vpmaxsb %ymm2, %ymm1, %ymm3", "c4e2753cda"),
    ("x_pblendvb", "pblendvb %xmm0, %xmm2, %xmm3", "660f3810da"),
    ("x_blendvps", "blendvps %xmm0, %xmm2, %xmm3", "660f3814da"),
    ("x_vpermilpd128_03", "vpermilpd $0x3, %xmm2, %xmm3", "c4e37905da03"),
    # ⚠️ NOT a corpus shape: 0x3 reads the same with its bits reversed (the arm read 0 rows); 0x1 reads the order.
    ("x_vpermilpd128_01", "vpermilpd $0x1, %xmm2, %xmm3", "c4e37905da01"),
    ("x_xlatb", "xlatb", "d7"),
    # D689: imm8 bit 0 of the 128-bit forms, NOT corpus shapes (the module docstring's THE NEAR ROWS)
    ("x_mpsadbw03", "mpsadbw $0x3, %xmm2, %xmm3", "660f3a42da03"),
    ("x_vmpsadbw128_05", "vmpsadbw $0x5, %xmm2, %xmm1, %xmm3", "c4e37142da05"),
    # D718: a selector of 7, and the reserved bits of imm8 (7:3; 7:6 at VEX.256) set, NOT corpus shapes
    ("x_mpsadbw07", "mpsadbw $0x7, %xmm2, %xmm3", "660f3a42da07"),
    ("x_mpsadbwfa", "mpsadbw $0xfa, %xmm2, %xmm3", "660f3a42dafa"),
    ("x_vmpsadbw128_07", "vmpsadbw $0x7, %xmm2, %xmm1, %xmm3", "c4e37142da07"),
    ("x_vmpsadbw128_fd", "vmpsadbw $0xfd, %xmm2, %xmm1, %xmm3", "c4e37142dafd"),
    ("x_vmpsadbw256_3f", "vmpsadbw $0x3f, %ymm2, %ymm1, %ymm3", "c4e37542da3f"),
    ("x_vmpsadbw256_d6", "vmpsadbw $0xd6, %ymm2, %ymm1, %ymm3", "c4e37542dad6"),
]
NEAR_OPS = OPS[-8:]
SNAN_FNS = ("x_roundsd09", "x_roundpd00", "x_vroundpd256_00", "x_vroundps256_00", "x_vroundss0b")      # D718


def imm_of(op):
    """imm8, read from the instruction's own text (`$0x..`), or 0 for a form that has none."""
    a = op[1]
    return int(a.split("$")[1].split(",")[0], 16) if "$" in a else 0


# ── ROUND*: step (a)'s textbook (D441 §6), exact rationals ─────────────────────────────────────────────────────────────
def fmt(dbl):
    return (64, 52, 11, 1023) if dbl else (32, 23, 8, 127)


def r_decode(dbl, v):
    w, m, eb, bias = fmt(dbl)
    s, e, f = v >> (w - 1), (v >> m) & ((1 << eb) - 1), v & ((1 << m) - 1)
    if e == (1 << eb) - 1:
        return s, ("nan" if f else "inf"), f
    val = F(f, 1 << m) * F(2) ** (1 - bias) if e == 0 else (1 + F(f, 1 << m)) * F(2) ** (e - bias)
    return s, val, f


def r_encode(dbl, s, q):
    w, m, eb, bias = fmt(dbl)
    if q == 0:
        return s << (w - 1)
    n = int(q)
    e = n.bit_length() - 1
    frac = (n - (1 << e)) << (m - e) if e <= m else (n - (1 << e)) >> (e - m)
    return (s << (w - 1)) | ((e + bias) << m) | frac


def round_lane(dbl, mode, v, defect=None):
    """(lane, flags): IE 0x01 for an SNaN source (its QNaN the result), PE 0x20 when the result differs from the source."""
    w, m, eb, bias = fmt(dbl)
    v &= (1 << w) - 1
    s, val, f = r_decode(dbl, v)
    if val == "nan":
        if not (f >> (m - 1)) & 1 and defect != "snan-kept" and not (defect == "quiet-bit-low" and f >> (m - 2) & 1):
            return v | (1 << (m - 1)), 0x01
        return v, 0
    if val == "inf":
        return v, 0
    x = -val if s else val
    if mode == 0:
        fl = math.floor(x)
        r = x - fl
        if defect == "ties-away":
            y = (fl + 1 if r >= F(1, 2) else fl) if x >= 0 else (fl if r <= F(1, 2) else fl + 1)
        else:
            y = fl + 1 if (r > F(1, 2) or (r == F(1, 2) and fl % 2 == 1)) else fl
    elif mode == 1:
        y = math.floor(x)
    elif mode == 2:
        y = math.ceil(x)
    else:
        y = math.trunc(x)
    return r_encode(dbl, s, abs(F(y))), (0 if F(y) == x else 0x20)


def round_op(fn, imm, y1, y2, y3, mx, defect=None):
    """(YMM3, MXCSR) for one ROUND* function."""
    rc = (mx >> 13) & 3
    mode = (imm & 3) if (defect == "rc-ignored" or not imm & 4) else rc
    dbl = "sd" in fn or "pd" in fn
    w = 64 if dbl else 32
    lanes = {"x_roundpd00": 2, "x_vroundpd256_00": 4, "x_vroundps256_00": 8}.get(fn.rsplit("_s", 1)[0], 1)
    fl = 0
    out = 0
    for j in range(lanes):
        lane, f = round_lane(dbl, mode, (y2 >> (w * j)) & ((1 << w) - 1), defect)
        out |= lane << (w * j)
        fl |= f
    if imm & 8 and defect != "pe-not-suppressed":
        fl &= ~0x20
    vex = fn.startswith("x_v")
    if lanes == 1:
        keep = (y1 if vex and defect != "vex-upper-from-src2" else y3) & ~((1 << w) - 1) & M128
        low = keep | out
        hi = 0 if vex else (y3 >> 128)
    elif fn.startswith("x_roundpd"):
        low, hi = out, y3 >> 128
    else:
        low, hi = out & M128, out >> 128
    if not vex and defect == "legacy-zeroes-upper":
        hi = 0
    return (hi << 128) | low, mx | fl


# ── D441 §2's integer rules ────────────────────────────────────────────────────────────────────────────────────────────
def bytes_(x, n=16):
    return [(x >> (8 * i)) & 0xFF for i in range(n)]


def s16(v):
    return v - 0x10000 if v & 0x8000 else v


def mpsadbw(sel, a, b, defect=None):
    A, B = bytes_(a), bytes_(b)
    o = 0 if defect == "mps-o-ignored" else 4 * ((sel >> 2) & 1)
    blk = 4 * (sel & 3)
    return sum((sum(abs(A[o + i + k] - B[blk + k]) for k in range(4))) << (16 * i) for i in range(8))


def phminposuw(x, defect=None):
    W = [(x >> (16 * i)) & 0xFFFF for i in range(8)]
    if defect == "phmin-one-lower":                                       # a scan that takes a word only when it is two below the least so far
        idx = 0
        for i in range(1, 8):
            idx = i if W[i] + 1 < W[idx] else idx
        return W[idx] | (idx << 16)
    m = min(W)
    idx = max(i for i, w in enumerate(W) if w == m) if defect == "phmin-highest" else W.index(m)
    return m | (idx << 16)


def phaddsw(d, s, defect=None):
    out = 0
    for i in range(8):
        W = [((d if i < 4 else s) >> (16 * k)) & 0xFFFF for k in range(8)]
        j = i % 4
        v = s16(W[2 * j]) + s16(W[2 * j + 1])
        v = v if defect == "phaddsw-wraps" else max(-32768, min(32767, v))
        out |= (v & 0xFFFF) << (16 * i)
    return out


def lo(x):
    return x & M128


def hi(x):
    return x >> 128


def outputs(op, y1, y2, y3, mx, rax, mem, off, defect=None):
    """(YMM3, MXCSR, RAX): the expected outputs of one row."""
    fn = op[0]
    imm = imm_of(op)
    if fn.startswith(("x_round", "x_vround")):
        w3, mxo = round_op(fn, imm, y1, y2, y3, mx, defect)
        return w3, mxo, rax
    sel = imm % 9 if defect == "mps-mod9" else imm % 7 if defect == "mps-mod7" else imm & (6 if defect == "mps-bit0-ignored" else 7)
    if fn.startswith("x_mpsadbw"):
        return (hi(y3) << 128) | mpsadbw(sel, lo(y3), lo(y2), defect), mx, rax
    if fn.startswith("x_vmpsadbw128"):
        return mpsadbw(sel, lo(y1), lo(y2), defect), mx, rax
    if fn.startswith("x_vmpsadbw256"):
        hs = {"vmps-hi-low-imm": imm & 7, "vmps256-div9": imm // 9 % 8, "vmps256-mod9": imm // 8 % 9, "vmps256-mod7": imm // 8 % 7}.get(defect, (imm >> 3) & 7)
        return (mpsadbw(hs, hi(y1), hi(y2), defect) << 128) | mpsadbw(imm & 7, lo(y1), lo(y2), defect), mx, rax
    if fn == "x_phminposuw":
        return (hi(y3) << 128) | phminposuw(lo(y2), defect), mx, rax
    if fn == "x_vphminposuw":
        return phminposuw(lo(y2), defect), mx, rax
    if fn == "x_phaddsw":
        return (hi(y3) << 128) | phaddsw(lo(y3), lo(y2), defect), mx, rax
    if fn == "x_vphaddsw128":
        return phaddsw(lo(y1), lo(y2), defect), mx, rax
    if fn == "x_vphaddsw256":
        return (phaddsw(hi(y1), hi(y2), defect) << 128) | phaddsw(lo(y1), lo(y2), defect), mx, rax
    if fn == "x_vpcmpgtq256":
        out = 0
        for i in range(4):
            a, b = (y1 >> (64 * i)) & M64, (y2 >> (64 * i)) & M64
            if defect != "pcmpgtq-unsigned":
                a, b = a - (1 << 64) * (a >> 63), b - (1 << 64) * (b >> 63)
            out |= (M64 if a > b + (defect == "pcmpgtq-one-higher") else 0) << (64 * i)
        return out, mx, rax
    if fn == "x_vpmaxsb256":
        out = 0
        for i in range(32):
            a, b = (y1 >> (8 * i)) & 0xFF, (y2 >> (8 * i)) & 0xFF
            sa, sb = (a, b) if defect == "pmaxsb-unsigned" else (a - 256 * (a >> 7), b - 256 * (b >> 7))
            out |= (a if sa >= sb - (defect == "pmaxsb-one-lower") else b) << (8 * i)
        return out, mx, rax
    if fn in ("x_pblendvb", "x_blendvps"):
        width = 8 if fn == "x_pblendvb" else 32
        bit = 0 if defect == "blendv-low-bit" else width - 1
        out = hi(y3) << 128
        for i in range(128 // width):
            take = (y1 >> (width * i + bit)) & 1
            out |= ((y2 if take else y3) >> (width * i) & ((1 << width) - 1)) << (width * i)
        return out, mx, rax
    if fn.startswith("x_vpermilpd128"):
        out = 0
        for i in range(2):
            sel = (imm >> (1 - i)) & 1 if defect == "permil-reversed" else (imm >> i) & 1
            out |= ((y2 >> (64 * sel)) & M64) << (64 * i)
        return out, mx, rax
    if fn == "x_xlatb":
        b = (mem >> (8 * (off + (rax & 0xFF)))) & 0xFF
        return y3, mx, (b if defect == "xlat-zeroes-rax" else (rax & ~0xFF)) | b
    raise SystemExit("mk_tail_rows: no rule for %s" % fn)


WRONG = [
    ("ROUND*: ties away from zero, not to even", "ties-away"),
    ("ROUND*: imm8[2] ignored (the mode from imm8[1:0] when MXCSR.RC is selected)", "rc-ignored"),
    ("ROUND*: PE raised although imm8[3] suppresses it", "pe-not-suppressed"),
    ("ROUND*: an SNaN kept, no IE", "snan-kept"),
    ("legacy ROUND*: YMM bits 255:128 zeroed (the VEX rule)", "legacy-zeroes-upper"),
    ("VROUNDSD/SS: bits 127:w taken from SRC2, not SRC1", "vex-upper-from-src2"),
    ("MPSADBW: the SRC1 offset imm8[2] ignored", "mps-o-ignored"),
    ("VMPSADBW (VEX.256): the high lane reuses imm8[2:0], not imm8[5:3]", "vmps-hi-low-imm"),
    ("PHMINPOSUW: the HIGHEST index on a tie", "phmin-highest"),
    ("PHADDSW: wrapping, not saturating", "phaddsw-wraps"),
    ("VPCMPGTQ: an unsigned compare", "pcmpgtq-unsigned"),
    ("VPMAXSB: an unsigned maximum", "pmaxsb-unsigned"),
    ("PBLENDVB/BLENDVPS: the mask's LOW bit, not its sign bit", "blendv-low-bit"),
    ("VPERMILPD: imm8's bits read in reverse", "permil-reversed"),
    ("XLATB: RAX bits 63:8 cleared", "xlat-zeroes-rax"),
]
LIMITS = [       # D689: each limit moved by one. Only the near rows can tell.
    ("MPSADBW, VMPSADBW (VEX.128): imm8 bit 0 ignored", "mps-bit0-ignored"),
    ("VPCMPGTQ: greater by more than one", "pcmpgtq-one-higher"),
    ("VPMAXSB: SRC1 kept when it is one below", "pmaxsb-one-lower"),
    ("PHMINPOSUW: a word one below the least so far not taken (D709)", "phmin-one-lower"),
    ("MPSADBW, VMPSADBW (VEX.128): imm8 modulo 9, not 8 (D718)", "mps-mod9"),
    ("MPSADBW, VMPSADBW (VEX.128): imm8 modulo 7, not 8 (D718)", "mps-mod7"),
    ("VMPSADBW (VEX.256), the high lane: imm8 divided by 9, not 8 (D718)", "vmps256-div9"),
    ("VMPSADBW (VEX.256), the high lane: modulo 9, not 8 (D718)", "vmps256-mod9"),
    ("VMPSADBW (VEX.256), the high lane: modulo 7, not 8 (D718)", "vmps256-mod7"),
    ("ROUND*: a NaN quiet by the bit UNDER the quiet bit too (D718)", "quiet-bit-low"),
]
WRONG += LIMITS

ROWS = []


def specials(dbl, rnd):
    w, m, eb, bias = fmt(dbl)
    emax = (1 << eb) - 1

    def b(s, e, f):
        return (s << (w - 1)) | (e << m) | f
    out = []
    for s in (0, 1):
        out += [b(s, 0, 0), b(s, 0, 1), b(s, emax, 0), b(s, emax, 1 << (m - 1)), b(s, emax, 1),
                b(s, bias - 1, 0), b(s, bias - 1, 1), b(s, bias, 1 << (m - 1)), b(s, bias + 1, 1 << (m - 2)),
                b(s, bias + 1, (1 << (m - 2)) * 3), b(s, bias + m - 1, 1), b(s, bias + m, 1), b(s, bias - 1, (1 << m) - 1)]
        for _ in range(4):
            out.append(b(s, rnd.randrange(bias - 2, bias + m), rnd.getrandbits(m)))
    return out


def near():
    """D689's and D709's rows (the module docstring's THE NEAR ROWS): (name, op, y1, y2, y3, rax, mem)."""
    by = {op[0]: op for op in OPS}
    out = []
    for fn in ("x_vpcmpgtq256", "x_vpmaxsb256"):
        rnd = random.Random("near_" + fn)
        w = 64 if fn == "x_vpcmpgtq256" else 8
        top, full = 1 << (w - 1), (1 << w) - 1
        y1 = y2 = 0
        for j in range(256 // w):
            b = rnd.choice((0, top)) + rnd.randrange(2, top - 2)          # b - 1, b and b + 1 have one sign
            a, b = [(b + 1, b), (b - 1, b), (b, b), (0, full)][j % 4]      # the last: 0 beside -1, one apart in the signed order
            y1, y2 = y1 | a << (w * j), y2 | b << (w * j)
        out.append((fn + "_near", by[fn], y1, y2, rnd.getrandbits(256), rnd.getrandbits(64), rnd.getrandbits(512)))
    for fn in ("x_phminposuw", "x_vphminposuw"):                          # D709: the least word one below the least before it (D708, site 233)
        rnd = random.Random("near_" + fn)
        m, (i, j) = rnd.randrange(0x100, 0x7000), sorted(rnd.sample(range(1, 8), 2))
        W = [rnd.randrange(m + 2, 0x10000) for _ in range(8)]
        W[i], W[j] = m + 1, m
        y2 = rnd.getrandbits(128) << 128 | sum(w << (16 * k) for k, w in enumerate(W))
        out.append((fn + "_near", by[fn], rnd.getrandbits(256), y2, rnd.getrandbits(256), rnd.getrandbits(64), rnd.getrandbits(512)))
    for op in NEAR_OPS:
        rnd = random.Random("near_" + op[0])
        for s in range(4):
            out.append(("%s_s%d" % (op[0], s), op, *(rnd.getrandbits(256) for _ in range(3)), rnd.getrandbits(64), rnd.getrandbits(512)))
    for fn in SNAN_FNS:                                                   # D718: the sign alternates; the element that a scalar form reads is an SNaN
        rnd, dbl = random.Random("near_" + fn), "sd" in fn or "pd" in fn
        w, m, eb, bias = fmt(dbl)
        y2 = sum(((j >> 1 & 1) << (w - 1) | ((1 << eb) - 1) << m | 1 << (m - 2) | (rnd.getrandbits(m - 2) if j else 0) if j % 2 == 0 else (bias + m) << m | rnd.getrandbits(m)) << (w * j)
                 for j in range(256 // w))
        out.append((fn + "_near", by[fn], rnd.getrandbits(256), y2, rnd.getrandbits(256), rnd.getrandbits(64), rnd.getrandbits(512)))
    return out


def build():
    ROWS.clear()
    rnd = random.Random(4413)
    sp64, sp32 = specials(True, rnd), specials(False, rnd)
    for op in OPS:
        if op in NEAR_OPS:
            continue
        fn = op[0]
        for s in range(24):
            y1, y2, y3 = rnd.getrandbits(256), rnd.getrandbits(256), rnd.getrandbits(256)
            mx = MX0 | ((s % 4) << 13)
            rax, off = rnd.getrandbits(64), 0
            mem = rnd.getrandbits(512)
            if fn.startswith(("x_round", "x_vround")):
                dbl = "sd" in fn or "pd" in fn
                sp, w = (sp64, 64) if dbl else (sp32, 32)
                y2 = sum((sp[(s * 7 + j * 5) % len(sp)] if (s + j) % 3 else rnd.choice(sp)) << (w * j)
                         for j in range(256 // w))
            elif fn.startswith(("x_mpsadbw", "x_vmpsadbw")) and s % 3 == 0:
                y1, y2, y3 = (sum(rnd.choice([0, 1, 0x7f, 0x80, 0xff]) << (8 * i) for i in range(32)) for _ in range(3))
            elif "phminposuw" in fn and s % 2:
                W = [rnd.getrandbits(16) for _ in range(8)]
                m = rnd.choice([0, 0xFFFF, rnd.getrandbits(16)])
                for k in rnd.sample(range(8), rnd.randint(2, 8)):
                    W[k] = m
                y2 = (y2 >> 128 << 128) | sum(w << (16 * i) for i, w in enumerate(W))
            elif "phaddsw" in fn:
                y1, y2, y3 = (sum(rnd.choice([0x7fff, 0x8000, 0x4000, 0xc000, 1, 0xffff, rnd.getrandbits(16)]) << (16 * i)
                                  for i in range(16)) for _ in range(3))
            elif fn == "x_vpcmpgtq256" and s % 3 == 0:
                y2 = y1 ^ (1 << (64 * (s % 4) + 63))                               # equal but for one sign bit
            elif fn == "x_vpmaxsb256" and s % 3 == 0:
                y2 = y1 ^ sum(0x80 << (8 * i) for i in range(0, 32, 3))
            elif fn == "x_xlatb":
                off = s % 16
                rax = (rax & ~0xFF) | rnd.randrange(0, 64 - off)
            f = ARITH if s % 2 else 0
            w3, mxo, wrax = outputs(op, y1, y2, y3, mx, rax, mem, off)
            ROWS.append(("%s_s%d" % (fn, s), op, y1, y2, y3, f, mx, rax, mem, off, w3, wrax, mxo))
    for i, (name, op, y1, y2, y3, rax, mem) in enumerate(near()):
        f = ARITH if i % 2 else 0
        w3, mxo, wrax = outputs(op, y1, y2, y3, MX0, rax, mem, 0)
        ROWS.append((name, op, y1, y2, y3, f, MX0, rax, mem, 0, w3, wrax, mxo))


def disagreements(defect):
    return [r[0] for r in ROWS
            if outputs(r[1], r[2], r[3], r[4], r[6], r[7], r[8], r[9], defect) != (r[10], r[12], r[11])]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


PRE_POST = r"""#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif

        .text

#define PRE                       \
        pushq %rbx;               \
        movq %rdi, %r11;          \
        leaq 256(%r11), %rbx;     \
        addq 240(%r11), %rbx;     \
        subq $8, %rsp;            \
        stmxcsr (%rsp);           \
        vmovdqu 0(%r11), %ymm1;   \
        vmovdqu 0(%r11), %ymm0;   \
        vmovdqu 32(%r11), %ymm2;  \
        vmovdqu 64(%r11), %ymm3;  \
        ldmxcsr 208(%r11);        \
        movq 224(%r11), %rax;     \
        pushfq;                   \
        popq %r10;                \
        andq $-0x8d6, %r10;       \
        movq 192(%r11), %rsi;     \
        andq $0x8d5, %rsi;        \
        orq %rsi, %r10;           \
        pushq %r10;               \
        popfq

#define POST                      \
        pushfq;                   \
        popq %r10;                \
        movq %r10, 200(%r11);     \
        stmxcsr 216(%r11);        \
        movq %rax, 232(%r11);     \
        vmovdqu %ymm1, 96(%r11);  \
        vmovdqu %ymm2, 128(%r11); \
        vmovdqu %ymm3, 160(%r11); \
        ldmxcsr (%rsp);           \
        addq $8, %rsp;            \
        vzeroupper;               \
        popq %rbx;                \
        ret

#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):
"""


def asm():
    out = ["/* hwprobe/tail_ops.S — D441 set AN: D440's class (5), the corpus's register forms, in set AN's frame (see",
           "   mk_tail_rows.py): YMM3 = the destination, YMM1 = SRC1 (and, copied into XMM0, the blend mask), YMM2 = the",
           "   source, MXCSR and RAX in and out, RBX = &mem[off]. GENERATED by `mk_tail_rows.py --asm`; its selftest refuses a",
           "   committed copy that differs, and the probe refuses the run unless each function's bytes are the ones the",
           "   generator declares. */", "", PRE_POST]
    for fn, a, bs in OPS:
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-38s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    got = OA.encode_forms([op[1] for op in OPS])
    bad = [op[0] for op in OPS if got[op[1]] != op[2]]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad) if bad else ""))
    build()
    old = 24 * (len(OPS) - len(NEAR_OPS))
    say(len(ROWS) == len({r[0] for r in ROWS}) == old + len(near()), "%d rows over %d functions, %d of them near rows, names distinct" % (len(ROWS), len(OPS), len(near())))
    # a D718 rule is asked of D718's rows alone: no row of D689 or D709 may refuse it, or that row could have told
    before = tuple(op[0] + "_s" for op in NEAR_OPS[:2]) + ("x_vpcmpgtq256_near", "x_vpmaxsb256_near", "x_phminposuw_near", "x_vphminposuw_near")
    early = {r[0] for r in ROWS[old:] if r[0].startswith(before)}
    say(len(early) == 12, "12 near rows are older than D718's %d" % (len(ROWS) - old - len(early)))
    for label, d in LIMITS:
        got, may = set(disagreements(d)), {r[0] for r in ROWS[old:]} - (early if "(D718)" in label else set())
        say(got and got <= may, "%s: %s near rows alone refuse it (%s)" % (label, "D718's" if "(D718)" in label else "the", " ".join(sorted(got))))
    for label, d in WRONG:
        n = len(disagreements(d))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    rnd_rows = [r for r in ROWS if r[0].startswith(("x_round", "x_vround"))]
    ie = sum(1 for r in rnd_rows if r[12] & 0x01)
    pe = sum(1 for r in rnd_rows if r[12] & 0x20)
    quiet = sum(1 for r in rnd_rows if not r[12] & 0x21)
    say(ie > 0 and pe > 0 and quiet > 0, "the ROUND* rows reach IE (%d), PE (%d) and neither (%d)" % (ie, pe, quiet))
    say(all(r[9] + (r[7] & 0xFF) < 64 for r in ROWS if r[1][0] == "x_xlatb"),
        "every XLATB row's table byte lies inside the 64-byte buffer")
    reach = {}
    for r in ROWS:
        reach.setdefault(r[1][0], set()).add((r[10], r[11], r[12]))
    say(all(len(v) > 3 for v in reach.values()), "every function reaches more than three distinct results")
    try:
        committed = open(os.path.join(HERE, "tail_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed tail_ops.S equals `--asm`")
    print("✅ mk_tail_rows selftest" if ok else "⛔ mk_tail_rows selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for op in OPS:
            print("%-20s %3d" % (op[0], sum(1 for r in ROWS if r[1][0] == op[0])))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv:
        zero = 0
        for label, d in WRONG:
            n = len(disagreements(d))
            print("%-72s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            zero += n == 0
        return 1 if zero else 0
    plant = "--plant" in sys.argv
    print("/* GENERATED by hwprobe/mk_tail_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for op in OPS:
        print("void %s(struct xio *);" % op[0])
        print("extern const unsigned char %s_at[];" % op[0])
    print("static const struct xrow XROWS[] = {")
    for name, op, y1, y2, y3, f, mx, rax, mem, off, w3, wrax, mxo in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x, 0x%03x},' % (
            name, op[0], q(y1, 4), q(y2, 4), q(y3, 4), f, mx, rax, q(mem, 8), off, q(w3, 4), wrax, mxo, f))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(op[2])
        if "--plant-op" in sys.argv and i == 0:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
