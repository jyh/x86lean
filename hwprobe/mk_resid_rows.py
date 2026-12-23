#!/usr/bin/env python3
"""hwprobe/mk_resid_rows.py — D437 set AK1: the integer half of the cheap residue's part B, the rows the x86-64 referee
runs, with expectations DERIVED HERE. x86isa refuses every form below under both CR4 arms (D437 §1), so this set is their
only referee. The FP half (VEX min/max/div, HADDPS) is set AK2.

The forms, at the shapes the corpus reads (D437 §0) and the register forms of the same instructions:
  vzeroall           VEX.256.0F.WIG 77                    every YMM register zeroed, all 256 bits
  mfence             NP 0F AE F0                          no architectural state changes
  vmovhlps/vmovlhps  VEX.128.0F.WIG 12 / 16 /r            DEST[63:0] := SRC2[127:64] / SRC1[63:0];
                                                          DEST[127:64] := SRC1[127:64] / SRC2[63:0]; DEST[255:128] := 0
  extractps          66 0F 3A 17 /r ib                    r/m32 := SRC.d[imm8 & 3] (imm8 7:2 ignored); r32 zero-extended
  vextractps         VEX.128.66.0F3A.WIG 17 /r ib         the same (VEX.vvvv 1111b)
  ptest / vptest     66 0F 38 17 /r · VEX.{128,256} 17    ZF := (SRC AND DEST) = 0, CF := (SRC AND NOT DEST) = 0,
                                                          AF OF PF SF := 0; no register written
  vpermpd            VEX.256.66.0F3A.W1 01 /r ib          DEST.q[i] := SRC.q[imm8 bits 2i+1:2i]
  vpsravd/vpsrlvd/   VEX.{128,256}.66.0F38.W0 46/45/47    DEST.d[i] := SRC1.d[i] shifted by COUNT.d[i]; a count above
  vpsllvd                                                 31 gives 0 (logical) or the sign fill (arithmetic)
The frame is D361's (`vexsiln_ops.S`'s PRE/POST, copied unchanged): YMM1 = SRC1 (VEX.vvvv), YMM2 = SRC2 (ModRM.rm), RBX
= &mem[off] (a memory form), YMM3 = DEST; MXCSR, RAX, the six arithmetic flags and the 64-byte buffer loaded from the row
and read back. `resid_probe.c` is `vexsile_probe.c` with EVERY output an expectation (YMM1, YMM2, YMM3, the flags, the
buffer, RAX, MXCSR), because VZEROALL writes YMM1/YMM2, PTEST the flags and EXTRACTPS the buffer.

THE SECOND DERIVATION (`textbook`) re-derives every row from byte lists, calling no rule above: a lane index by division,
a shift by multiplication or floor division by a power of two, a test by a loop over bytes. Every row must agree with the
rule or the build refuses.

THE BYTES are derived from the SDM's encoding here (`enc`) and must equal clang's (`--selftest`); the probe refuses the
run unless the assembled bytes are these.

Usage: mk_resid_rows.py [--plant | --plant-op | --summary | --reach | --asm | --selftest]
  --plant      flips bit 128 of one VEX.256 row's YMM3 expectation: exactly that row must disagree (exit 1)
  --plant-op   declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --reach      per named wrong rule, how many rows it disagrees on (every count must be non-zero)
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402

ARITH = 0x8d5
CF, PF, AF, ZF, SF, OF = 0x1, 0x4, 0x10, 0x40, 0x80, 0x800
M32 = (1 << 32) - 1
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
M512 = (1 << 512) - 1
MX = 0x1f80
PLANT_ROW = "vpermpd256_1b_s0"        # --plant: bit 128 of its YMM3 expectation
OFFS = [0, 0, 3, 13, 60, 31]          # m32 destinations: no alignment rule; 60 is the buffer's last dword

# (function, mnemonic, L, shape, imm, asm line in this frame)
OPS = [("x_vzeroall", "vzeroall", 256, "-", 0, "vzeroall"),
       ("x_mfence", "mfence", 0, "-", 0, "mfence"),
       ("x_vmovhlps128_r", "vmovhlps", 128, "r", 0, "vmovhlps %xmm2, %xmm1, %xmm3"),
       ("x_vmovlhps128_r", "vmovlhps", 128, "r", 0, "vmovlhps %xmm2, %xmm1, %xmm3")]
for _v in ("", "v"):
    for _imm in ((1, 0xfe) if _v == "" else (2, 0xfd)):
        OPS.append(("x_%sextractps_m_%02x" % (_v, _imm), _v + "extractps", 128, "m", _imm,
                    "%sextractps $0x%x, %%xmm3, (%%rbx)" % (_v, _imm)))
    _imm = 3 if _v == "" else 0x40
    OPS.append(("x_%sextractps_r_%02x" % (_v, _imm), _v + "extractps", 128, "r", _imm,
                "%sextractps $0x%x, %%xmm3, %%eax" % (_v, _imm)))
OPS.append(("x_ptest128_r", "ptest", 128, "r", 0, "ptest %xmm2, %xmm3"))
for _L in (128, 256):
    _r = "%xmm" if _L == 128 else "%ymm"
    OPS.append(("x_vptest%d_r" % _L, "vptest", _L, "r", 0, "vptest %s2, %s3" % (_r, _r)))
for _imm in (0x1b, 0x4e, 0xd8):
    OPS.append(("x_vpermpd256_%02x" % _imm, "vpermpd", 256, "r", _imm, "vpermpd $0x%x, %%ymm2, %%ymm3" % _imm))
for _mn in ("vpsravd", "vpsrlvd", "vpsllvd"):
    for _L in (128, 256):
        _r = "%xmm" if _L == 128 else "%ymm"
        OPS.append(("x_%s%d_r" % (_mn, _L), _mn, _L, "r", 0, "%s %s2, %s1, %s3" % (_mn, _r, _r, _r)))

SHIFT_OPC = {"vpsravd": "46", "vpsrlvd": "45", "vpsllvd": "47"}


def enc(mn, L, shape, imm):
    """The SDM's encoding of each form, with this probe's registers (YMM3 = reg, YMM2 = rm, YMM1 = vvvv, [RBX] = rm)."""
    ib = "%02x" % imm
    if mn == "vzeroall":
        return "c5fc77"                                  # C5, R̄ 1 · vvvv 1111 · L 1 · pp 00
    if mn == "mfence":
        return "0faef0"
    if mn in ("vmovhlps", "vmovlhps"):
        return "c5f0" + ("12" if mn == "vmovhlps" else "16") + "da"   # vvvv = 1 (inverted 1110), L 0, pp 00
    if mn == "extractps":
        return "660f3a17" + ("1b" if shape == "m" else "d8") + ib
    if mn == "vextractps":
        return "c4e37917" + ("1b" if shape == "m" else "d8") + ib  # map 0F3A, W0 vvvv 1111 L0 pp 01
    if mn == "ptest":
        return "660f3817da"
    if mn == "vptest":
        return "c4e2" + ("79" if L == 128 else "7d") + "17da"
    if mn == "vpermpd":
        return "c4e3fd01da" + ib                          # map 0F3A, W1 vvvv 1111 L1 pp 01
    return "c4e2" + ("71" if L == 128 else "75") + SHIFT_OPC[mn] + "da"  # W0, vvvv = 1, pp 01


def dw(v, i):
    return (v >> (32 * i)) & M32


def place(mem, off, value, n):
    mask = ((1 << (8 * n)) - 1) << (8 * off)
    return (mem & ~mask & M512) | ((value & ((1 << (8 * n)) - 1)) << (8 * off))


def rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):
    """(YMM1, YMM2, YMM3, flags, buffer, RAX) after the instruction."""
    if mn == "vzeroall":
        return 0, 0, 0, f, mem, rax
    if mn == "mfence":
        return y1, y2, y3, f, mem, rax
    if mn == "vmovhlps":
        return y1, y2, (((y1 >> 64) & M64) << 64) | ((y2 >> 64) & M64), f, mem, rax
    if mn == "vmovlhps":
        return y1, y2, ((y2 & M64) << 64) | (y1 & M64), f, mem, rax
    if mn in ("extractps", "vextractps"):
        d = dw(y3, imm & 3)
        return (y1, y2, y3, f, place(mem, off, d, 4), rax) if shape == "m" else (y1, y2, y3, f, mem, d)
    if mn in ("ptest", "vptest"):
        m = M128 if L == 128 else M256
        zf = ZF if (y2 & y3 & m) == 0 else 0
        cf = CF if (y2 & ~y3 & m) == 0 else 0
        return y1, y2, y3, zf | cf, mem, rax
    if mn == "vpermpd":
        return y1, y2, sum(((y2 >> (64 * ((imm >> (2 * i)) & 3))) & M64) << (64 * i) for i in range(4)), f, mem, rax
    out = 0
    for i in range(L // 32):
        v, c = dw(y1, i), dw(y2, i)
        if mn == "vpsrlvd":
            r = v >> c if c < 32 else 0
        elif mn == "vpsllvd":
            r = (v << c) & M32 if c < 32 else 0
        else:
            s = v - (1 << 32) if v >> 31 else v
            r = (s >> min(c, 31)) & M32
        out |= r << (32 * i)
    return y1, y2, out, f, mem, rax


def le(v, n):
    return [(v >> (8 * i)) & 0xff for i in range(n)]


def un(bs):
    return sum(x << (8 * i) for i, x in enumerate(bs))


def textbook(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):
    """The same from byte lists, calling no rule above."""
    a, b, d, mb = le(y1, 32), le(y2, 32), le(y3, 32), le(mem, 64)
    if mn == "vzeroall":
        return 0, 0, 0, f, mem, rax
    if mn == "mfence":
        return y1, y2, y3, f, mem, rax
    if mn == "vmovhlps":
        return y1, y2, un(b[8:16] + a[8:16] + [0] * 16), f, mem, rax
    if mn == "vmovlhps":
        return y1, y2, un(a[0:8] + b[0:8] + [0] * 16), f, mem, rax
    if mn in ("extractps", "vextractps"):
        k = imm - 4 * (imm // 4)
        four = d[4 * k:4 * k + 4]
        if shape == "m":
            return y1, y2, y3, f, un(mb[:off] + four + mb[off + 4:]), rax
        return y1, y2, y3, f, mem, un(four + [0] * 4)
    if mn in ("ptest", "vptest"):
        n = L // 8
        both = any(b[i] & d[i] for i in range(n))
        srconly = any(b[i] & (255 - d[i]) for i in range(n))
        return y1, y2, y3, (0 if both else 64) + (0 if srconly else 1), mem, rax
    if mn == "vpermpd":
        out, sel = [], imm
        for _ in range(4):
            j = sel - 4 * (sel // 4)
            sel //= 4
            out += b[8 * j:8 * j + 8]
        return y1, y2, un(out), f, mem, rax
    out = []
    for i in range(L // 32):
        v, c = un(a[4 * i:4 * i + 4]), un(b[4 * i:4 * i + 4])
        if mn == "vpsrlvd":
            r = 0 if c > 31 else v // 2 ** c
        elif mn == "vpsllvd":
            r = 0 if c > 31 else (v * 2 ** c) % 2 ** 32
        else:
            s = v - 2 ** 32 if v >= 2 ** 31 else v
            r = (s // 2 ** (31 if c > 31 else c)) % 2 ** 32
        out += le(r, 4)
    return y1, y2, un(out + [0] * (32 - len(out))), f, mem, rax


def _with(res, **kw):
    y1, y2, y3, f, mem, rax = res
    d = dict(y1=y1, y2=y2, y3=y3, f=f, mem=mem, rax=rax)
    d.update(kw)
    return d["y1"], d["y2"], d["y3"], d["f"], d["mem"], d["rax"]


def w_vex128_keeps(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):      # (a) VEX.128 keeps YMM3[255:128]
    r = rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)
    if L == 128 and mn in ("vmovhlps", "vmovlhps", "vpsravd", "vpsrlvd", "vpsllvd"):
        return _with(r, y3=r[2] | (y3 >> 128 << 128))
    return r


def w_vzeroall_upper(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):    # (b) VZEROALL keeps bits 127:0 (VZEROUPPER)
    r = rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)
    return _with(r, y1=y1 & M128, y2=y2 & M128, y3=y3 & M128) if mn == "vzeroall" else r


def w_movhl_swapped(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):     # (c) VMOVHLPS/VMOVLHPS with SRC1 and SRC2 exchanged
    r = rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)
    if mn in ("vmovhlps", "vmovlhps"):
        return _with(r, y3=rule(mn, L, shape, imm, y2, y1, y3, f, rax, mem, off)[2])
    return r


def w_extract_imm3(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):      # (d) EXTRACTPS selecting by imm8 2:0
    if mn in ("extractps", "vextractps"):
        return rule(mn, 256, shape, 0, y1, y2, y3 >> (32 * (imm & 7)), f, rax, mem, off)
    return rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)


def w_extract_wide(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):      # (e) EXTRACTPS writing eight bytes
    r = rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)
    if mn in ("extractps", "vextractps") and shape == "m" and off <= 56:
        return _with(r, mem=place(mem, off, dw(y3, imm & 3), 8))
    return r


def w_ptest_cf_swapped(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):  # (f) CF from DEST AND NOT SRC
    r = rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)
    if mn in ("ptest", "vptest"):
        swapped = rule(mn, L, shape, imm, y1, y3, y2, f, rax, mem, off)[3]
        return _with(r, f=(r[3] & ZF) | (swapped & CF))
    return r


def w_ptest_keeps(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):       # (g) PTEST leaving AF, OF, PF, SF unchanged
    r = rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)
    return _with(r, f=r[3] | (f & (AF | OF | PF | SF))) if mn in ("ptest", "vptest") else r


def w_vptest_low(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):        # (h) VPTEST at VEX.256 reading 128 bits
    return rule(mn, 128 if mn == "vptest" else L, shape, imm, y1, y2, y3, f, rax, mem, off)


def w_permpd_in_lane(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):    # (i) VPERMPD selecting within each lane
    r = rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)
    if mn == "vpermpd":
        out = sum(((y2 >> (64 * (2 * (i // 2) + ((imm >> (2 * i)) & 1)))) & M64) << (64 * i) for i in range(4))
        return _with(r, y3=out)
    return r


def w_count_masked(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):      # (j) a shift count masked to 5 bits
    if mn in SHIFT_OPC:
        y2m = sum((dw(y2, i) & 31) << (32 * i) for i in range(8))
        return _with(rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off),
                     y3=rule(mn, L, shape, imm, y1, y2m, y3, f, rax, mem, off)[2])
    return rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)


def w_sra_logical(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):       # (k) VPSRAVD shifting logically
    if mn == "vpsravd":
        return _with(rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off),
                     y3=rule("vpsrlvd", L, shape, imm, y1, y2, y3, f, rax, mem, off)[2])
    return rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)


def _sra_sign(limit):                                                     # (l) (m) D689: VPSRAVD's sign from the wrong value on
    def rl(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off):
        if mn != "vpsravd":
            return rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)
        cnt = y2 if shape == "r" else mem >> (8 * off)
        r = 0
        for i in range(L // 32):
            v, c = (y1 >> (32 * i)) & M32, (cnt >> (32 * i)) & M32
            r |= ((v - (1 << 32) if v >= limit else v) >> min(c, 31) & M32) << (32 * i)
        return y1, y2, r, f, mem, rax
    return rl


W_SRA_MIN, W_SRA_MAX = _sra_sign((1 << 31) + 1), _sra_sign((1 << 31) - 1)
WRONG = [("(a) VEX.128 keeps YMM3[255:128]", w_vex128_keeps), ("(b) VZEROALL keeps bits 127:0", w_vzeroall_upper),
         ("(c) VMOVHLPS/VMOVLHPS SRC1 and SRC2 exchanged", w_movhl_swapped),
         ("(d) EXTRACTPS selecting by imm8 2:0", w_extract_imm3), ("(e) EXTRACTPS writing eight bytes", w_extract_wide),
         ("(f) PTEST's CF from DEST AND NOT SRC", w_ptest_cf_swapped),
         ("(g) PTEST leaving AF/OF/PF/SF", w_ptest_keeps), ("(h) VPTEST.256 reading 128 bits", w_vptest_low),
         ("(i) VPERMPD within each lane", w_permpd_in_lane), ("(j) a shift count masked to 5 bits", w_count_masked),
         ("(k) VPSRAVD shifting logically", w_sra_logical),
         ("(l) VPSRAVD reading the most negative doubleword as positive", W_SRA_MIN),
         ("(m) VPSRAVD reading the greatest doubleword as negative", W_SRA_MAX)]

ROWS = []   # (name, fn, mn, L, shape, imm, y1, y2, y3, f, rax, mem, off, expected (y1, y2, y3, f, mem, rax))
SHIFT_EDGES = [0, 31, 32, 33, 0xffffffff, 0x80000000, 1, 16]


def dws(ds):
    return sum((d & M32) << (32 * i) for i, d in enumerate(ds))


def near():
    """D689: one row for each register form of VPSRAVD, its elements the two extremes, which no drawn row held. After every older row,
    on streams of their own."""
    lo, hi = 1 << 31, (1 << 31) - 1
    for op in OPS:
        if op[1] == "vpsravd" and op[3] == "r":
            rng = random.Random("near_" + op[0])
            yield (op, dws([lo, hi, lo, hi, lo, hi, lo + 1, hi - 1]), dws([1, 1, 31, 30, 0, 0, 40, 4]), rng.getrandbits(256), rng.getrandbits(64), rng.getrandbits(512))


def build():
    ROWS.clear()
    for k, (fn, mn, L, shape, imm, _line) in enumerate(OPS):
        rng = random.Random(437100 + k)
        for i in range(6):
            y1 = rng.getrandbits(256) | 1 | (1 << 128)
            y2 = rng.getrandbits(256) | 1 | (1 << 128)
            y3 = rng.getrandbits(256) | 1 | (1 << 128)
            rax = rng.getrandbits(64) | (1 << 63)
            mem = rng.getrandbits(512)
            off = OFFS[i] if shape == "m" else 0
            f = ARITH if i % 2 else 0
            if mn in ("ptest", "vptest"):
                m = M128 if L == 128 else M256
                if i == 0:
                    y2 = y2 & ~m                                   # SRC = 0 in the tested width: ZF = CF = 1
                elif i == 1:
                    y2 = (y2 & ~y3 & m) | (y2 & ~m)                # disjoint, non-zero: ZF = 1, CF = 0
                elif i == 2:
                    y2 = (y2 & y3 & m) | (y2 & ~m)                 # SRC within DEST: ZF = 0, CF = 1
                elif i == 3:
                    y2 = (y2 & ~y3 & M128) | (y3 >> 128 << 128)    # low halves disjoint, high halves overlapping: ZF
                elif i == 4:                                       # differs between a 128- and a 256-bit reading; here
                    y2 = (y2 & y3 & M128) | ((~y3 & M256) >> 128 << 128)  # SRC within DEST below, outside it above: CF
            elif mn in SHIFT_OPC:
                if i == 1:
                    y2 = dws(SHIFT_EDGES)
                elif i == 2:
                    y2 = dws([32 + rng.getrandbits(31) for _ in range(8)])
                elif i in (3, 4):
                    y2 = dws([rng.randrange(32) for _ in range(8)])
                y1 = dws([dw(y1, j) | ((j % 2) << 31) for j in range(8)])     # sign bits in alternate lanes
            name = "%s_s%d" % (fn[2:], i)
            got = rule(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)
            tb = textbook(mn, L, shape, imm, y1, y2, y3, f, rax, mem, off)
            if got != tb:
                raise SystemExit("mk_resid_rows: ⛔ row %s: the rule and the textbook disagree" % name)
            ROWS.append((name, fn, mn, L, shape, imm, y1, y2, y3, f, rax, mem, off, got))
    for (fn, mn, L, shape, imm, _line), y1, y2, y3, rax, mem in near():
        got = rule(mn, L, shape, imm, y1, y2, y3, 0, rax, mem, 0)
        if got != textbook(mn, L, shape, imm, y1, y2, y3, 0, rax, mem, 0):
            raise SystemExit("mk_resid_rows: ⛔ row %s_near: the rule and the textbook disagree" % fn)
        ROWS.append((fn[2:] + "_near", fn, mn, L, shape, imm, y1, y2, y3, 0, rax, mem, 0, got))


def disagreements(rl):
    return [r[0] for r in ROWS if rl(r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[9], r[10], r[11], r[12]) != r[13]]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


ASM_HEAD = r"""/* hwprobe/resid_ops.S — D437 set AK1: vzeroall, mfence, vmovhlps/vmovlhps, extractps/vextractps (m32 and r32), ptest
   and vptest, vpermpd, vpsravd/vpsrlvd/vpsllvd, one function per (form, width, shape, imm8), in D361's frame
   (`vexsiln_ops.S`'s PRE/POST, copied below unchanged), so `resid_probe.c` runs them against `resid_rows.h`: YMM1 = SRC1
   (VEX.vvvv), YMM2 = SRC2, RBX = &mem[off], YMM3 = DEST. GENERATED by `mk_resid_rows.py --asm`; its selftest refuses a
   committed copy that differs, and the probe refuses the run unless each function's bytes are the declared ones. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, L, shape, imm, line in OPS:
        bs = enc(mn, L, shape, imm)
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, line, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
    return "".join(out)


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c

    import oracle_availability as OA
    got = OA.encode_forms([line for *_x, line in OPS])
    bad = [(fn, enc(mn, L, s, imm), got[line]) for fn, mn, L, s, imm, line in OPS if enc(mn, L, s, imm) != got[line]]
    say(not bad, "the SDM-derived bytes equal clang's for all %d functions%s" % (len(OPS), "" if not bad else ": %r" % bad))
    build()
    say(len(ROWS) == len({r[0] for r in ROWS}) == 6 * len(OPS) + 2 and all(
        sorted(disagreements(w)) == sorted(r[0] for r in ROWS[-2:]) for w in (W_SRA_MIN, W_SRA_MAX)),
        "two near rows after the older ones; each refuses (l) and (m), and no other row does")
    say(len(ROWS) == 6 * len(OPS) + 2, "%d rows, each the rule and the textbook agreeing (the build refuses otherwise)" % len(ROWS))
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    fl = {r[13][3] & (ZF | CF) for r in ROWS if r[2] in ("ptest", "vptest")}
    say(fl == {0, ZF, CF, ZF | CF}, "the tests reach all four ZF/CF combinations: %s" % sorted(fl))
    say(any(r[13][2] != r[8] for r in ROWS if r[2] == "vzeroall") and all(r[13][:3] == (0, 0, 0) for r in ROWS
        if r[2] == "vzeroall"), "VZEROALL's rows start non-zero and expect all three registers zero")
    try:
        committed = open(os.path.join(HERE, "resid_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed resid_ops.S equals `--asm`")
    print("✅ mk_resid_rows selftest" if ok else "⛔ mk_resid_rows selftest FAILED")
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
        for fn, *_ in OPS:
            print("%-24s %3d" % (fn, sum(1 for r in ROWS if r[1] == fn)))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv:
        zero = 0
        for label, rl in WRONG:
            n = len(disagreements(rl))
            print("%-52s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            zero += n == 0
        return 1 if zero else 0
    plant = "--plant" in sys.argv
    print("/* GENERATED by hwprobe/mk_resid_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _mn, _L, _s, _imm, y1, y2, y3, f, rax, mem, off, (w1, w2, w3, wf, wmem, wrax) in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, {%s}, {%s}, 0x%03x, {%s}, '
              '0x%016xULL, 0x%04x},' % (name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, MX, rax, q(mem, 8), off,
                                         q(w1, 4), q(w2, 4), q(w3, 4), wf, q(wmem, 8), wrax, MX))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, (fn, mn, L, s, imm, _line) in enumerate(OPS):
        bb = bytearray.fromhex(enc(mn, L, s, imm))
        if "--plant-op" in sys.argv and i == 2:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
