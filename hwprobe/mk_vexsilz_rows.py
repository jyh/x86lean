#!/usr/bin/env python3
"""hwprobe/mk_vexsilz_rows.py — D428: the cheap remainder, the rows the x86-64 referee runs, with expectations DERIVED HERE.
D423's `mk_vexsilu_rows.py` (D414's shape) with five families in place of its two; its frame, probe, row struct and plants
are that file's, and the legacy forms run in the same 256-bit frame (D427 §7), so a legacy form's KEPT upper half is read.

The forms (x86isa's listing has a NIL semantic field for every one, and D428 §6 asked all 34 by execution: all refuse):
  vshufpd                 VEX.{128,256}.66.0F C6 /r ib      register, one function per imm8
  vunpck{l,h}p{s,d}       VEX.{128,256}.[66].0F 14/15 /r    register and memory
  vmovshdup / vmovsldup   VEX.{128,256}.F3.0F 16/12 /r      register and memory
  movshdup / movsldup     F3 0F 16/12 /r                    register and ALIGNED memory (offsets 0 and 16)
  lddqu / vlddqu          F2 0F F0 /r, VEX.{128,256}        memory only, unaligned
  vpalignr                VEX.256.66.0F3A 0F /r ib          register, one function per imm8
The probe is D361's (`vexsile_probe.c`, compiled against `vexsilz_rows.h`) and `vexsilz_ops.S` uses its frame: YMM1 =
SRC1 (VEX.vvvv), YMM2 = SRC2 / SRC (ModRM.rm) or RBX = &mem[off], YMM3 = DEST; MXCSR, RAX, the six arithmetic flags and
the 64-byte buffer (32-aligned in `struct xio`) loaded from the row and read back.

THE RULES, per 128-bit lane (SDM Vol. 2B SHUFPD, UNPCKLPS/UNPCKHPS/UNPCKLPD/UNPCKHPD, MOVSHDUP, MOVSLDUP, LDDQU, PALIGNR):
  SHUFPD     q0 := SRC1.q[imm8 bit 0], q1 := SRC2.q[imm8 bit 1]; the high lane reads imm8 bits 2 and 3.
  UNPCK      l: SRC1 and SRC2 elements interleaved from each lane's low half; h: from its high half (ps dwords, pd quads).
  MOVSHDUP   dwords (1, 1, 3, 3) of SRC; MOVSLDUP dwords (0, 0, 2, 2).
  LDDQU      the 16 (32) bytes at mem[off]; no alignment check.
  PALIGNR    ((SRC1 lane << 128) | SRC2 lane) >> 8·imm8, low 128 bits; 0 at imm8 ≥ 32; the same imm8 for both lanes.
  VEX.128 zeroes DEST[255:128]; legacy keeps it; VEX.256 applies the lane rule to both lanes.
THE SECOND DERIVATION (`textbook`) re-derives every row from byte lists, calling no rule above.

THE BYTES are derived from the SDM and equal clang's for every (form, length, shape) pair (the selftest embeds clang's).

Usage: mk_vexsilz_rows.py [--plant | --plant-op | --plant-hi | --summary | --reach | --asm | --selftest]
  --plant      flips bit 128 (the HIGH lane) of one VEX.256 row's expectation: exactly that row must disagree (exit 1)
  --plant-op   declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --plant-hi   one VEX.128 row's expectation keeps YMM3's upper half: exactly that row must disagree
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402

ARITH = 0x8d5
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
MX = 0x1f80
UP = M256 ^ M128

IMM_SHUFPD = [0x0, 0x5, 0xa, 0xf, 0x3, 0x6, 0x9, 0xc]
IMM_ALIGNR = [0, 1, 5, 8, 15, 16, 17, 24, 31, 32, 255]
PLANT_ROW = "vunpcklps256_r_s0"
PLANT_HI = "vunpcklps128_r_s0"

# (mnemonic, family, opcode bytes after the VEX prefix or the legacy prefix, pp bits, map)
UNPCK = {"vunpcklps": ("14", "00"), "vunpckhps": ("15", "00"), "vunpcklpd": ("14", "01"), "vunpckhpd": ("15", "01")}


def vex2(L, pp, vvvv_used):
    """The two-byte VEX's second byte: R̄=1, vvvv̄ (1110 for YMM1, 1111 when unused), L, pp."""
    return "%02x" % int("1" + ("1110" if vvvv_used else "1111") + ("1" if L == 256 else "0") + pp, 2)


def enc(mn, L, shape, imm=None):
    rm = "da" if shape == "r" else "1b"
    if mn == "vshufpd":
        return "c5" + vex2(L, "01", True) + "c6" + rm + "%02x" % imm
    if mn in UNPCK:
        op, pp = UNPCK[mn]
        return "c5" + vex2(L, pp, True) + op + rm
    if mn in ("vmovshdup", "vmovsldup"):
        return "c5" + vex2(L, "10", False) + ("16" if mn == "vmovshdup" else "12") + rm
    if mn in ("movshdup", "movsldup"):
        return "f30f" + ("16" if mn == "movshdup" else "12") + rm
    if mn == "lddqu":
        return "f20ff0" + rm
    if mn == "vlddqu":
        return "c5" + vex2(L, "11", False) + "f0" + rm
    if mn == "vpalignr":
        return "c4e3" + ("75" if L == 256 else "71") + "0f" + rm + "%02x" % imm
    raise SystemExit("mk_vexsilz_rows: no encoding for %s" % mn)


OPS = []   # (function, mnemonic, L, shape, imm, declared bytes)
for _L in (128, 256):
    for _i in IMM_SHUFPD:
        OPS.append(("x_vshufpd%d_i%x" % (_L, _i), "vshufpd", _L, "r", _i, enc("vshufpd", _L, "r", _i)))
for _m in UNPCK:
    for _L in (128, 256):
        for _s in ("r", "m"):
            OPS.append(("x_%s%d_%s" % (_m, _L, _s), _m, _L, _s, None, enc(_m, _L, _s)))
for _m in ("vmovshdup", "vmovsldup"):
    for _L in (128, 256):
        for _s in ("r", "m"):
            OPS.append(("x_%s%d_%s" % (_m, _L, _s), _m, _L, _s, None, enc(_m, _L, _s)))
for _m in ("movshdup", "movsldup"):
    for _s in ("r", "m"):
        OPS.append(("x_%s128_%s" % (_m, _s), _m, 128, _s, None, enc(_m, 128, _s)))
OPS.append(("x_lddqu128_m", "lddqu", 128, "m", None, enc("lddqu", 128, "m")))
for _L in (128, 256):
    OPS.append(("x_vlddqu%d_m" % _L, "vlddqu", _L, "m", None, enc("vlddqu", _L, "m")))
for _i in IMM_ALIGNR:
    OPS.append(("x_vpalignr256_i%02x" % _i, "vpalignr", 256, "r", _i, enc("vpalignr", 256, "r", _i)))

LEGACY = ("movshdup", "movsldup", "lddqu")
UNARY = ("vmovshdup", "vmovsldup", "movshdup", "movsldup", "lddqu", "vlddqu")


def elems(v, w, n):
    return [(v >> (w * i)) & ((1 << w) - 1) for i in range(n)]


def pack(es, w):
    return sum(e << (w * i) for i, e in enumerate(es))


def lane_fn(mn, a, b, imm, lane):
    """The 128-bit function on one lane: a = SRC1 lane, b = SRC2 (or SRC) lane."""
    if mn == "vshufpd":
        s = imm >> (2 * lane)
        return pack([elems(a, 64, 2)[s & 1], elems(b, 64, 2)[(s >> 1) & 1]], 64)
    if mn in UNPCK:
        w = 32 if mn.endswith("ps") else 64
        n = 128 // w
        half = 0 if "unpckl" in mn else n // 2
        ea, eb = elems(a, w, n), elems(b, w, n)
        return pack([x for i in range(n // 2) for x in (ea[half + i], eb[half + i])], w)
    if mn.endswith("shdup"):
        d = elems(b, 32, 4)
        return pack([d[1], d[1], d[3], d[3]], 32)
    if mn.endswith("sldup"):
        d = elems(b, 32, 4)
        return pack([d[0], d[0], d[2], d[2]], 32)
    if mn.endswith("lddqu"):
        return b
    if mn == "vpalignr":
        return 0 if imm >= 32 else (((a << 128) | b) >> (8 * imm)) & M128
    raise SystemExit(mn)


def src2(L, shape, y2, mem, off):
    return y2 & M256 if shape == "r" else (mem >> (8 * off)) & (M128 if L == 128 else M256)


def rule(mn, L, shape, imm, y1, y2, y3, mem, off):
    """YMM3 after the instruction."""
    b = src2(L, shape, y2, mem, off)
    lo = lane_fn(mn, y1 & M128, b & M128, imm, 0)
    if mn in LEGACY:
        return lo | (y3 & UP)
    return lo if L == 128 else lo | (lane_fn(mn, y1 >> 128, b >> 128, imm, 1) << 128)


def le(v, n):
    return [(v >> (8 * i)) & 0xff for i in range(n)]


def un(bs):
    return sum(x << (8 * i) for i, x in enumerate(bs))


def textbook(mn, L, shape, imm, y1, y2, y3, mem, off):
    """The same from byte lists, calling no rule above."""
    A = le(y1, 32)
    B = le(y2, 32) if shape == "r" else le(mem, 64)[off:off + L // 8] + [0] * (32 - L // 8)
    out = []
    for ln in range(1 if L == 128 else 2):
        a, b = A[16 * ln:16 * ln + 16], B[16 * ln:16 * ln + 16]
        if mn == "vshufpd":
            out += a[8 * (imm >> (2 * ln) & 1):][:8] + b[8 * (imm >> (2 * ln + 1) & 1):][:8]
        elif mn in UNPCK:
            w = 4 if mn.endswith("ps") else 8
            h = 0 if "unpckl" in mn else 8
            for i in range(8 // w):
                out += a[h + w * i:h + w * i + w] + b[h + w * i:h + w * i + w]
        elif mn.endswith("shdup") or mn.endswith("sldup"):
            j = 4 if mn.endswith("shdup") else 0
            out += b[j:j + 4] * 2 + b[8 + j:12 + j] * 2
        elif mn.endswith("lddqu"):
            out += b
        else:   # vpalignr
            cat = b + a
            out += [cat[imm + i] if imm + i < 32 else 0 for i in range(16)]
    if L == 128:
        out += le(y3, 32)[16:] if mn in LEGACY else [0] * 16
    return un(out)


# --reach: the wrong rules D428 §4.3 names. Each must disagree with the rule on at least one row.
def w_vex_keeps(mn, L, shape, imm, y1, y2, y3, mem, off):          # (a) VEX.128 keeps DEST[255:128]
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r | (y3 & UP) if L == 128 and mn not in LEGACY else r


def w_legacy_zeroes(mn, L, shape, imm, y1, y2, y3, mem, off):      # (b) legacy zeroes DEST[255:128]
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r & M128 if mn in LEGACY else r


def w_low_lane_only(mn, L, shape, imm, y1, y2, y3, mem, off):      # (c) VEX.256 writes the low lane only
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r & M128 if L == 256 else r


def w_shufpd_as_ps(mn, L, shape, imm, y1, y2, y3, mem, off):       # (d) vshufpd read as vshufps
    if mn != "vshufpd":
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    b = src2(L, shape, y2, mem, off)
    def ps(a, bb):
        da, db = elems(a, 32, 4), elems(bb, 32, 4)
        return pack([da[imm & 3], da[(imm >> 2) & 3], db[(imm >> 4) & 3], db[(imm >> 6) & 3]], 32)
    lo = ps(y1 & M128, b & M128)
    return lo if L == 128 else lo | (ps(y1 >> 128, b >> 128) << 128)


def w_unpck_swapped(mn, L, shape, imm, y1, y2, y3, mem, off):      # (e) unpckl as unpckh
    if mn not in UNPCK:
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    other = mn.replace("unpckl", "unpckX").replace("unpckh", "unpckl").replace("unpckX", "unpckh")
    return rule(other, L, shape, imm, y1, y2, y3, mem, off)


def w_dup_swapped(mn, L, shape, imm, y1, y2, y3, mem, off):        # (f) movshdup and movsldup swapped
    if not (mn.endswith("shdup") or mn.endswith("sldup")):
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return rule(mn.replace("shdup", "XX").replace("sldup", "shdup").replace("XX", "sldup"), L, shape, imm, y1, y2, y3,
                mem, off)


def w_alignr_across(mn, L, shape, imm, y1, y2, y3, mem, off):      # (g) vpalignr ymm as one 512-bit concatenation
    if mn != "vpalignr":
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return 0 if imm >= 64 else (((y1 & M256) << 256 | (y2 & M256)) >> (8 * imm)) & M256


def w_lddqu16(mn, L, shape, imm, y1, y2, y3, mem, off):            # (h) vlddqu ymm reading 16 bytes
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r & M128 if mn == "vlddqu" and L == 256 else r


def w_aligned_read(mn, L, shape, imm, y1, y2, y3, mem, off):       # (i) the memory operand read from mem[off & ~15]
    return rule(mn, L, shape, imm, y1, y2, y3, mem, off & ~15)


WRONG = [("(a) VEX.128 keeps DEST[255:128]", w_vex_keeps), ("(b) legacy zeroes DEST[255:128]", w_legacy_zeroes),
         ("(c) VEX.256 low lane only", w_low_lane_only), ("(d) vshufpd read as vshufps", w_shufpd_as_ps),
         ("(e) an unpack's halves swapped", w_unpck_swapped), ("(f) movshdup and movsldup swapped", w_dup_swapped),
         ("(g) vpalignr ymm across lanes", w_alignr_across), ("(h) vlddqu ymm reading 16 bytes", w_lddqu16),
         ("(i) the operand read from the aligned address", w_aligned_read)]

ROWS = []   # (name, fn, mn, L, shape, imm, y1, y2, y3, f, rax, mem, off, w3)


def build():
    ROWS.clear()
    for k, (fn, mn, L, shape, imm, _bs) in enumerate(OPS):
        rng = random.Random(428100 + k)
        offs = ([0, 16] if mn in ("movshdup", "movsldup") else [0, 5]) if shape == "m" else [0, 0]
        for i, off in enumerate(offs):
            y3 = rng.getrandbits(256) | (1 << 128) | 1
            rax = rng.getrandbits(64) | (1 << 63)
            y1 = rng.getrandbits(256) | 1 | (1 << 128)
            y2 = rng.getrandbits(256) | 1 | (1 << 128)
            mem = rng.getrandbits(512)
            f = ARITH if i % 2 else 0
            name = "%s_s%d" % (fn[2:], i)
            got = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
            tb = textbook(mn, L, shape, imm, y1, y2, y3, mem, off)
            if got != tb:
                raise SystemExit("mk_vexsilz_rows: ⛔ row %s: the rule gives %064x, the textbook %064x" % (name, got, tb))
            ROWS.append((name, fn, mn, L, shape, imm, y1, y2, y3, f, rax, mem, off, got))


def disagreements(rl):
    return [r[0] for r in ROWS if rl(r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[11], r[12]) != r[13]]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


CLANG = {   # clang's bytes for every function (`clang -target x86_64-unknown-linux-gnu`, `objdump -d`, 2026-12-01)
    ('vshufpd', 128, 'r', 0): 'c5f1c6da00',
    ('vshufpd', 128, 'r', 5): 'c5f1c6da05',
    ('vshufpd', 128, 'r', 10): 'c5f1c6da0a',
    ('vshufpd', 128, 'r', 15): 'c5f1c6da0f',
    ('vshufpd', 128, 'r', 3): 'c5f1c6da03',
    ('vshufpd', 128, 'r', 6): 'c5f1c6da06',
    ('vshufpd', 128, 'r', 9): 'c5f1c6da09',
    ('vshufpd', 128, 'r', 12): 'c5f1c6da0c',
    ('vshufpd', 256, 'r', 0): 'c5f5c6da00',
    ('vshufpd', 256, 'r', 5): 'c5f5c6da05',
    ('vshufpd', 256, 'r', 10): 'c5f5c6da0a',
    ('vshufpd', 256, 'r', 15): 'c5f5c6da0f',
    ('vshufpd', 256, 'r', 3): 'c5f5c6da03',
    ('vshufpd', 256, 'r', 6): 'c5f5c6da06',
    ('vshufpd', 256, 'r', 9): 'c5f5c6da09',
    ('vshufpd', 256, 'r', 12): 'c5f5c6da0c',
    ('vunpcklps', 128, 'r', None): 'c5f014da',
    ('vunpcklps', 128, 'm', None): 'c5f0141b',
    ('vunpcklps', 256, 'r', None): 'c5f414da',
    ('vunpcklps', 256, 'm', None): 'c5f4141b',
    ('vunpckhps', 128, 'r', None): 'c5f015da',
    ('vunpckhps', 128, 'm', None): 'c5f0151b',
    ('vunpckhps', 256, 'r', None): 'c5f415da',
    ('vunpckhps', 256, 'm', None): 'c5f4151b',
    ('vunpcklpd', 128, 'r', None): 'c5f114da',
    ('vunpcklpd', 128, 'm', None): 'c5f1141b',
    ('vunpcklpd', 256, 'r', None): 'c5f514da',
    ('vunpcklpd', 256, 'm', None): 'c5f5141b',
    ('vunpckhpd', 128, 'r', None): 'c5f115da',
    ('vunpckhpd', 128, 'm', None): 'c5f1151b',
    ('vunpckhpd', 256, 'r', None): 'c5f515da',
    ('vunpckhpd', 256, 'm', None): 'c5f5151b',
    ('vmovshdup', 128, 'r', None): 'c5fa16da',
    ('vmovshdup', 128, 'm', None): 'c5fa161b',
    ('vmovshdup', 256, 'r', None): 'c5fe16da',
    ('vmovshdup', 256, 'm', None): 'c5fe161b',
    ('vmovsldup', 128, 'r', None): 'c5fa12da',
    ('vmovsldup', 128, 'm', None): 'c5fa121b',
    ('vmovsldup', 256, 'r', None): 'c5fe12da',
    ('vmovsldup', 256, 'm', None): 'c5fe121b',
    ('movshdup', 128, 'r', None): 'f30f16da',
    ('movshdup', 128, 'm', None): 'f30f161b',
    ('movsldup', 128, 'r', None): 'f30f12da',
    ('movsldup', 128, 'm', None): 'f30f121b',
    ('lddqu', 128, 'm', None): 'f20ff01b',
    ('vlddqu', 128, 'm', None): 'c5fbf01b',
    ('vlddqu', 256, 'm', None): 'c5fff01b',
    ('vpalignr', 256, 'r', 0): 'c4e3750fda00',
    ('vpalignr', 256, 'r', 1): 'c4e3750fda01',
    ('vpalignr', 256, 'r', 5): 'c4e3750fda05',
    ('vpalignr', 256, 'r', 8): 'c4e3750fda08',
    ('vpalignr', 256, 'r', 15): 'c4e3750fda0f',
    ('vpalignr', 256, 'r', 16): 'c4e3750fda10',
    ('vpalignr', 256, 'r', 17): 'c4e3750fda11',
    ('vpalignr', 256, 'r', 24): 'c4e3750fda18',
    ('vpalignr', 256, 'r', 31): 'c4e3750fda1f',
    ('vpalignr', 256, 'r', 32): 'c4e3750fda20',
    ('vpalignr', 256, 'r', 255): 'c4e3750fdaff',
}


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    bad = [k for k, want in CLANG.items() if enc(*k) != want]
    say(len(CLANG) == len(OPS) and not bad, "the SDM derivation gives clang's bytes for all %d functions%s"
        % (len(CLANG), (": " + str(bad[:3])) if bad else ""))
    say(len({o[0] for o in OPS}) == len(OPS), "%d distinct functions" % len(OPS))
    build()
    say(len(ROWS) == 2 * len(OPS), "%d rows = 2 × %d" % (len(ROWS), len(OPS)))
    say(all(r[12] % 16 == 0 for r in ROWS if r[2] in ("movshdup", "movsldup")), "every legacy dup memory row is 16-aligned")
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW and r[3] == 256 for r in ROWS), "--plant's row %s exists and is VEX.256" % PLANT_ROW)
    say(any(r[0] == PLANT_HI and r[3] == 128 for r in ROWS), "--plant-hi's row %s exists and is VEX.128" % PLANT_HI)
    try:
        committed = open(os.path.join(HERE, "vexsilz_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexsilz_ops.S equals `--asm`")
    print("✅ mk_vexsilz_rows selftest" if ok else "⛔ mk_vexsilz_rows selftest FAILED")
    return 0 if ok else 1


def att(mn, L, shape, imm):
    r = "%xmm" if L == 128 else "%ymm"
    s = "%s2" % r if shape == "r" else "(%rbx)"
    if mn in ("vshufpd", "vpalignr"):
        return "%s $0x%x, %s, %s1, %s3" % (mn, imm, s, r, r)
    if mn in UNPCK:
        return "%s %s, %s1, %s3" % (mn, s, r, r)
    return "%s %s, %s3" % (mn, s, r)


ASM_HEAD = r"""/* hwprobe/vexsilz_ops.S — D428: the cheap remainder (vshufpd, the FP unpacks, vmovshdup/vmovsldup and their legacy forms,
   lddqu/vlddqu, vpalignr ymm), one function per form, length and imm8, in D361's frame (`vexsile_ops.S`, copied below
   unchanged from `vexsiln_ops.S`), so `vexsile_probe.c` runs them against `vexsilz_rows.h`. GENERATED by
   `mk_vexsilz_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run unless
   each function's bytes are the ones `mk_vexsilz_rows.py` declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, L, shape, imm, bs in OPS:
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, att(mn, L, shape, imm), " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
    return "".join(out)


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
        bad = 0
        for label, rl in WRONG:
            n = len(disagreements(rl))
            print("%-52s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            bad += n == 0
        return 1 if bad else 0
    plant, plant_hi = "--plant" in sys.argv, "--plant-hi" in sys.argv
    print("/* GENERATED by hwprobe/mk_vexsilz_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _mn, L, _s, _imm, y1, y2, y3, f, rax, mem, off, w3 in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
        if plant_hi and name == PLANT_HI:
            w3 |= y3 >> 128 << 128
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, MX, rax, q(mem, 8), off, q(w3, 4), rax, MX))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, (fn, _mn, _L, _s, _imm, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-2] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
