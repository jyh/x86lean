#!/usr/bin/env python3
"""hwprobe/mk_vexsilac_rows.py — D431 (D430's part B): VPERMD/VPERMPS, VPERMILPS (variable), VPACKUSDW and the legacy
PACKUSDW, the rows the x86-64 referee runs, with expectations DERIVED HERE. D430's `mk_vexsilab_rows.py` (D424's set-V
frame and row layout) with these three families in place of its four, and set Z's ALIGNED rows for the legacy m128.

The forms (x86isa's listing has a NIL semantic field for every one, and D431 §5 asked each by execution: all refuse),
the shapes D431 §2's forks take and no others:
  vpermd / vpermps   VEX.256.66.0F38.W0 36 / 16 /r          SRC1 = indices (VEX.vvvv), SRC2 = data: register or m256
  vpermilps          VEX.{128,256}.66.0F38.W0 0C /r         SRC1 = data (VEX.vvvv), SRC2 = control: register or memory
  vpackusdw          VEX.{128,256}.66.0F38.WIG 2B /r        register SRC2 (F3 (A): no VEX memory twin)
  packusdw           66 0F 38 2B /r (legacy SSE4.1)         register SRC, or m128 ALIGNED (taken with `xmmTaken`, F3 (A))
The probe is D361's (`vexsile_probe.c`, compiled against `vexsilac_rows.h`) and `vexsilac_ops.S` uses its frame: YMM1 =
SRC1 (VEX.vvvv), YMM2 = SRC2 (ModRM.rm) or RBX = &mem[off] (the memory source), YMM3 = DEST; MXCSR, RAX, the six
arithmetic flags and the 64-byte buffer (32-aligned in `struct xio`) loaded from the row and read back.

THE RULES (SDM Vol. 2C VPERMD/VPERMPS, VPERMILPS; Vol. 2B PACKUSDW):
  PERMD        DEST.d[i] := SRC2.d[SRC1.d[i] & 7], i = 0..7: any output dword from either lane.
  PERMILPS     in each 128-bit lane, DEST.d[i] := SRC1.d[lane·4 + (SRC2.d[i] & 3)]: no dword crosses a lane.
  PACKUSDW     per 128-bit lane: words 0-3 := SRC1's four dwords, words 4-7 := SRC2's, each SIGNED dword saturated to an
               UNSIGNED word (negative ⇒ 0, above FFFFh ⇒ FFFFh). The legacy form's SRC1 is DEST.
  VEX.128      DEST[255:128] := 0
  LEGACY       DEST[255:128] UNCHANGED; the m128 is 16-byte aligned (else #GP(0)), so its rows sit at offsets 0 and 16.
  MEMORY       the VEX forms check no alignment: any byte offset.
  NO-OTHERS    flags, MXCSR, RAX, YMM1, YMM2 and the buffer unchanged.
THE SECOND DERIVATION (`textbook`) re-derives every row from byte lists, the indices read out of the bytes by division
and the saturation by comparison, calling no rule above; every row must agree with the rule or the build refuses.

THE BYTES are derived from the SDM's VEX rule, not copied from an assembler: C4, R̄X̄B̄ m-mmmm = E2 (map 0F38), then
W vvvv̄ L pp = 71 (W0, vvvv = 1 so vvvv̄ = 1110, L0, pp 01) or 75 (L1); the opcode (36, 16, 0C, 2B); ModRM DA (reg 3,
rm 2) or 1B (reg 3, [RBX]). The legacy form is 66 0F 38 2B with the same ModRM. `vexsile_probe.c` refuses the run unless
the assembled bytes match.

THE ROWS. vpermd/vpermps register: six index vectors (random; the identity; the reversal; every index in the high lane
with garbage above bit 2; every index in the low lane, likewise; one index everywhere). vpermilps register: four control
vectors (random; 3 2 1 0; random with garbage above bit 1; a constant per lane). The VEX memory forms: four rows each,
at offsets 0, 0 and two odd offsets. The packs: four rows each whose dwords are drawn from every saturation class
(negative, in range, above FFFFh, and the edges 0, FFFFh, 10000h, 7FFFFFFFh, 80000000h, FFFFFFFFh). The legacy m128 at
offsets 0, 0, 16 and 16. YMM3, YMM1 and the buffer are random and nonzero everywhere.

Usage: mk_vexsilac_rows.py [--plant | --plant-op | --plant-hi | --summary | --reach | --asm | --selftest]
  --plant      flips bit 128 (the HIGH lane) of one VEX.256 row's expectation: exactly that row must disagree (exit 1)
  --plant-op   declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --plant-hi   one VEX.128 row's expectation keeps YMM3's upper half: exactly that row must disagree
  --summary    per-function row counts, not C
  --reach      per named wrong rule, how many rows it disagrees on (every count must be non-zero)
  --selftest   the bytes against the SDM rule's derivation and clang, every row's two derivations, the wrong rules'
               reach, the plants
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402

ARITH = 0x8d5
M32 = (1 << 32) - 1
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
MX = 0x1f80

OPC = {"vpermd": "36", "vpermps": "16", "vpermilps": "0c", "vpackusdw": "2b"}
OFFS = [0, 0, 3, 13]
OFFS_ALIGNED = [0, 0, 16, 16]
EDGES = [0, 0xffff, 0x10000, 0x7fffffff, 0x80000000, 0xffffffff, 0x8000, 1]
PLANT_ROW = "vpermd256_r_s0"          # --plant: bit 128 of its expectation
PLANT_HI = "vpermilps128_r_s0"        # --plant-hi: its expectation keeps YMM3's upper half
VPERM = ("vpermd", "vpermps")


def enc(mn, L, shape):
    """The SDM's encoding of each form, with this probe's registers."""
    if mn == "packusdw":
        if L != 128:
            raise SystemExit("mk_vexsilac_rows: packusdw is legacy SSE4.1, an xmm form")
        return "660f382b" + ("da" if shape == "r" else "1b")
    if mn in VPERM and L != 256:
        raise SystemExit("mk_vexsilac_rows: %s has no VEX.128 form" % mn)
    if mn == "vpackusdw" and shape != "r":
        raise SystemExit("mk_vexsilac_rows: vpackusdw is probed register only (D431 F3 (A))")
    return "c4e2" + ("71" if L == 128 else "75") + OPC[mn] + ("da" if shape == "r" else "1b")


OPS = []   # (function, mnemonic, L, shape, imm (always 0: no form here has one), declared bytes)
for _mn in VPERM:
    for _s in ("r", "m"):
        OPS.append(("x_%s256_%s" % (_mn, _s), _mn, 256, _s, 0, enc(_mn, 256, _s)))
for _L in (128, 256):
    for _s in ("r", "m"):
        OPS.append(("x_vpermilps%d_%s" % (_L, _s), "vpermilps", _L, _s, 0, enc("vpermilps", _L, _s)))
for _L in (128, 256):
    OPS.append(("x_vpackusdw%d_r" % _L, "vpackusdw", _L, "r", 0, enc("vpackusdw", _L, "r")))
for _s in ("r", "m"):
    OPS.append(("x_packusdw128_%s" % _s, "packusdw", 128, _s, 0, enc("packusdw", 128, _s)))


def dw(v, i):
    return (v >> (32 * i)) & M32


def dws(ds):
    return sum((d & M32) << (32 * i) for i, d in enumerate(ds))


def permd(idx, data):
    return sum(dw(data, dw(idx, i) & 7) << (32 * i) for i in range(8))


def permilps(a, ctl, L):
    return sum(dw(a, 4 * (i // 4) + (dw(ctl, i) & 3)) << (32 * i) for i in range(L // 32))


def usat(d):
    s = d - (1 << 32) if d >> 31 else d
    return 0 if s < 0 else min(s, 0xffff)


def pack_lane(a, b, sat=usat):
    """One 128-bit lane: words 0-3 from a's dwords, 4-7 from b's."""
    return sum(sat(dw(a if j < 4 else b, j % 4)) << (16 * j) for j in range(8))


def src2(L, shape, y2, mem, off):
    n = L // 8
    return y2 & ((1 << (8 * n)) - 1) if shape == "r" else (mem >> (8 * off)) & ((1 << (8 * n)) - 1)


def rule(mn, L, shape, imm, y1, y2, y3, mem, off):
    """YMM3 after the instruction."""
    b = src2(L, shape, y2, mem, off)
    if mn in VPERM:
        return permd(y1, b)
    if mn == "vpermilps":
        return permilps(y1, b, L)
    if mn == "packusdw":
        return (y3 >> 128 << 128) | pack_lane(y3 & M128, b)
    lo = pack_lane(y1 & M128, b & M128)
    return lo if L == 128 else lo | (pack_lane(y1 >> 128, b >> 128) << 128)


def le(v, n):
    return [(v >> (8 * i)) & 0xff for i in range(n)]


def un(bs):
    return sum(x << (8 * i) for i, x in enumerate(bs))


def textbook(mn, L, shape, imm, y1, y2, y3, mem, off):
    """The same, from byte lists, calling no rule above: an index is a dword's value mod 8 (or mod 4), read by division;
    a saturation is a comparison on the dword read as a signed number."""
    a, d = le(y1, 32), le(y3, 32)
    n = L // 8
    b = le(y2, 32)[:n] if shape == "r" else le(mem, 64)[off:off + n]

    def num(bs, k):
        return bs[4 * k] + 256 * bs[4 * k + 1] + 65536 * bs[4 * k + 2] + 16777216 * bs[4 * k + 3]
    if mn in VPERM:
        out = []
        for i in range(8):
            j = num(a, i) % 8
            out += b[4 * j:4 * j + 4]
        return un(out)
    if mn == "vpermilps":
        out = []
        for i in range(L // 32):
            j = 4 * (i // 4) + num(b, i) % 4
            out += a[4 * j:4 * j + 4]
        return un(out + [0] * (32 - len(out)))

    def word(bs, k):
        v = num(bs, k)
        v = v - 4294967296 if v >= 2147483648 else v
        v = 0 if v < 0 else (65535 if v > 65535 else v)
        return [v % 256, v // 256]
    if mn == "packusdw":
        out = []
        for k in range(4):
            out += word(d, k)
        for k in range(4):
            out += word(b, k)
        return un(out + d[16:32])
    out = []
    for lane in range(L // 128):
        aa, bb = a[16 * lane:16 * lane + 16], b[16 * lane:16 * lane + 16]
        for k in range(4):
            out += word(aa, k)
        for k in range(4):
            out += word(bb, k)
    return un(out + [0] * (32 - len(out)))


# --reach: the wrong rules D431 §3.3 names. Each must disagree with the rule on at least one row.
def w_keep_upper(mn, L, shape, imm, y1, y2, y3, mem, off):            # (a) VEX.128 keeps YMM3[255:128]
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r | (y3 >> 128 << 128) if L == 128 and mn != "packusdw" else r


def w_low_lane_only(mn, L, shape, imm, y1, y2, y3, mem, off):         # (b) VEX.256 writes the low lane only
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r & M128 if L == 256 else r


def w_permd_in_lane(mn, L, shape, imm, y1, y2, y3, mem, off):         # (c) VPERMD selecting within each lane
    if mn not in VPERM:
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    b = src2(L, shape, y2, mem, off)
    return sum(dw(b, 4 * (i // 4) + (dw(y1, i) & 3)) << (32 * i) for i in range(8))


def w_permd_swapped(mn, L, shape, imm, y1, y2, y3, mem, off):         # (d) VPERMD with the data as the indices
    if mn not in VPERM:
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return permd(src2(L, shape, y2, mem, off), y1)


def w_permilps_cross(mn, L, shape, imm, y1, y2, y3, mem, off):        # (e) VPERMILPS selecting across lanes
    if mn != "vpermilps" or L != 256:
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    b = src2(L, shape, y2, mem, off)
    return sum(dw(y1, dw(b, i) & 7) << (32 * i) for i in range(8))


def ssat(d):
    s = d - (1 << 32) if d >> 31 else d
    return max(-32768, min(32767, s)) & 0xffff


def w_signed_sat(mn, L, shape, imm, y1, y2, y3, mem, off):            # (f) the packs with SIGNED saturation
    if mn not in ("vpackusdw", "packusdw"):
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    b = src2(L, shape, y2, mem, off)
    if mn == "packusdw":
        return (y3 >> 128 << 128) | pack_lane(y3 & M128, b, ssat)
    lo = pack_lane(y1 & M128, b & M128, ssat)
    return lo if L == 128 else lo | (pack_lane(y1 >> 128, b >> 128, ssat) << 128)


def w_pack_cross(mn, L, shape, imm, y1, y2, y3, mem, off):            # (g) VPACKUSDW at VEX.256 packing across lanes
    if mn != "vpackusdw" or L != 256:
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    b = src2(L, shape, y2, mem, off)
    return sum(usat(dw(y1 if j < 8 else b, j % 8)) << (16 * j) for j in range(16))


def w_legacy_zeroes(mn, L, shape, imm, y1, y2, y3, mem, off):         # (h) legacy PACKUSDW zeroing YMM3[255:128]
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r & M128 if mn == "packusdw" else r


def w_aligned_read(mn, L, shape, imm, y1, y2, y3, mem, off):          # (i) the memory operand read from mem[off & ~15]
    return rule(mn, L, shape, imm, y1, y2, y3, mem, off & ~15)


WRONG = [("(a) VEX.128 keeps YMM3[255:128]", w_keep_upper), ("(b) VEX.256 low lane only", w_low_lane_only),
         ("(c) VPERMD/VPERMPS selecting within each lane", w_permd_in_lane),
         ("(d) VPERMD/VPERMPS with the data as the indices", w_permd_swapped),
         ("(e) VPERMILPS selecting across lanes", w_permilps_cross),
         ("(f) the packs with SIGNED saturation", w_signed_sat),
         ("(g) VPACKUSDW at VEX.256 packing across lanes", w_pack_cross),
         ("(h) legacy PACKUSDW zeroing YMM3[255:128]", w_legacy_zeroes),
         ("(i) the operand read from the aligned address", w_aligned_read)]

ROWS = []   # (name, fn, mn, L, shape, imm, y1, y2, y3, f, rax, mem, off, w3) — D424's layout


def mixed(rng, n):
    """n dwords, each from a saturation class drawn at random: negative, in range, above FFFFh, or an edge."""
    out = []
    for _ in range(n):
        c = rng.randrange(4)
        out.append([0x80000000 | rng.getrandbits(31), rng.getrandbits(16), 0x10000 + rng.randrange(0x7fff0000),
                    rng.choice(EDGES)][c])
    return dws(out)


def place(mem, off, value, n):
    mask = ((1 << (8 * n)) - 1) << (8 * off)
    return (mem & ~mask & ((1 << 512) - 1)) | ((value & ((1 << (8 * n)) - 1)) << (8 * off))


def vperm_idx(rng, i):
    if i == 1:
        return dws(range(8))
    if i == 2:
        return dws(range(7, -1, -1))
    if i == 3:
        return dws([4 + (k % 4) | (rng.getrandbits(29) << 3) for k in range(8)])
    if i == 4:
        return dws([(k % 4) | (rng.getrandbits(29) << 3) for k in range(8)])
    if i == 5:
        return dws([5] * 8)
    return rng.getrandbits(256)


def permil_ctl(rng, i):
    if i == 1:
        return dws([3, 2, 1, 0, 3, 2, 1, 0])
    if i == 2:
        return dws([rng.randrange(4) | (rng.getrandbits(30) << 2) for _ in range(8)])
    if i == 3:
        return dws([2] * 4 + [1] * 4)
    return rng.getrandbits(256)


def build():
    ROWS.clear()
    for k, (fn, mn, L, shape, imm, _bs) in enumerate(OPS):
        rng = random.Random(431100 + k)
        if shape == "m":
            offs = OFFS_ALIGNED if mn == "packusdw" else OFFS
        else:
            offs = [0] * 6 if mn in VPERM else [0, 0, 0, 0]
        for i, off in enumerate(offs):
            y3 = rng.getrandbits(256) | (1 << 128) | 1
            rax = rng.getrandbits(64) | (1 << 63)
            y1 = rng.getrandbits(256) | 1 | (1 << 128)
            y2 = rng.getrandbits(256) | 1 | (1 << 128)
            mem = rng.getrandbits(512)
            n = L // 8
            if mn in VPERM:
                y1 = vperm_idx(rng, i if shape == "r" else 0)
                if shape == "m":
                    mem = place(mem, off, rng.getrandbits(256), n)
            elif mn == "vpermilps":
                ctl = permil_ctl(rng, i)
                if shape == "r":
                    y2 = ctl
                else:
                    mem = place(mem, off, ctl, n)
            else:
                y1, y2 = mixed(rng, 8) | 0, mixed(rng, 8)
                if mn == "packusdw":
                    y3 = (y3 >> 128 << 128) | mixed(rng, 4)
                if shape == "m":
                    mem = place(mem, off, mixed(rng, 4), n)
            f = ARITH if i % 2 else 0
            name = "%s_s%d" % (fn[2:], i)
            got = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
            tb = textbook(mn, L, shape, imm, y1, y2, y3, mem, off)
            if got != tb:
                raise SystemExit("mk_vexsilac_rows: ⛔ row %s: the rule gives %064x, the textbook %064x" % (name, got, tb))
            ROWS.append((name, fn, mn, L, shape, imm, y1, y2, y3, f, rax, mem, off, got))


def disagreements(rl):
    return [r[0] for r in ROWS if rl(r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[11], r[12]) != r[13]]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    clang = {   # clang's bytes (through `oracle_availability.encode_forms`, D431 §5, 2026-12-01), one per shape
        ("vpermd", 256, "r"): "c4e27536da", ("vpermd", 256, "m"): "c4e275361b",
        ("vpermps", 256, "r"): "c4e27516da", ("vpermps", 256, "m"): "c4e275161b",
        ("vpermilps", 128, "r"): "c4e2710cda", ("vpermilps", 128, "m"): "c4e2710c1b",
        ("vpermilps", 256, "r"): "c4e2750cda", ("vpermilps", 256, "m"): "c4e2750c1b",
        ("vpackusdw", 128, "r"): "c4e2712bda", ("vpackusdw", 256, "r"): "c4e2752bda",
        ("packusdw", 128, "r"): "660f382bda", ("packusdw", 128, "m"): "660f382b1b"}
    for (v, L, s), want in clang.items():
        say(enc(v, L, s) == want, "%s %d %s: the SDM derivation gives clang's %s" % (v, L, s, want))
    say(len({o[0] for o in OPS}) == len(OPS) == len(clang), "%d distinct functions, one per shape" % len(OPS))
    build()
    want = 2 * (6 + 4) + 4 * 4 + 2 * 4 + 2 * 4
    say(len(ROWS) == want, "%d rows = 2 × (6 + 4) + 4 × 4 + 2 × 4 + 2 × 4" % len(ROWS))
    say(all(r[12] == 0 or r[12] % 2 for r in ROWS if r[2] != "packusdw") and any(r[12] % 2 for r in ROWS),
        "every VEX memory row is at offset 0 or an odd offset, and some are odd")
    say(all(r[12] % 16 == 0 for r in ROWS if r[2] == "packusdw") and any(r[12] == 16 for r in ROWS),
        "every legacy m128 row is 16-byte aligned, and some sit at 16")
    say(all(r[13] >> 128 == 0 for r in ROWS if r[3] == 128 and r[2] != "packusdw"),
        "every VEX.128 row expects YMM3[255:128] = 0")
    say(all(r[13] >> 128 == r[8] >> 128 for r in ROWS if r[2] == "packusdw"),
        "every packusdw row expects YMM3[255:128] unchanged")
    packs = [r for r in ROWS if r[2] in ("vpackusdw", "packusdw")]
    words = [(r[13] >> (16 * j)) & 0xffff for r in packs for j in range(8 * (r[3] // 128))]
    say(0 in words and 0xffff in words and any(0 < w < 0xffff for w in words),
        "the packs' expected words include 0, FFFFh and an unsaturated value")
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW and r[3] == 256 for r in ROWS), "--plant's row %s exists and is VEX.256" % PLANT_ROW)
    say(any(r[0] == PLANT_HI and r[3] == 128 and r[2] != "packusdw" for r in ROWS),
        "--plant-hi's row %s exists and is VEX.128" % PLANT_HI)
    # the rule's own anchors, each a fact the SDM states
    data = dws(range(100, 108))
    say(permd(dws(range(7, -1, -1)), data) == dws(range(107, 99, -1)) and permd(dws([9] * 8), data) == dws([101] * 8)
        and permilps(data, dws([3] * 8), 256) == dws([103] * 4 + [107] * 4),
        "the rule: VPERMD crosses lanes and masks to 3 bits; VPERMILPS selects inside each lane")
    say(usat(0xffffffff) == 0 and usat(0x10000) == 0xffff and usat(0x1234) == 0x1234 and usat(0x80000000) == 0,
        "the rule: a negative dword saturates to 0, one above FFFFh to FFFFh")
    for label, mut in (("VPERMD within each lane", w_permd_in_lane), ("VPERMILPS across lanes", w_permilps_cross),
                       ("signed saturation", w_signed_sat), ("legacy zeroing", w_legacy_zeroes)):
        bad = sum(1 for r in ROWS if mut(r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[11], r[12])
                  != textbook(r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[11], r[12]))
        say(bad > 0, "the textbook refuses %s on %d rows" % (label, bad))
    try:
        committed = open(os.path.join(HERE, "vexsilac_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexsilac_ops.S equals `--asm`")
    print("✅ mk_vexsilac_rows selftest" if ok else "⛔ mk_vexsilac_rows selftest FAILED")
    return 0 if ok else 1


ASM_HEAD = r"""/* hwprobe/vexsilac_ops.S — D431: vpermd/vpermps (VEX.256, register and m256), vpermilps variable (VEX.128/256, register
   and memory), vpackusdw (VEX.128/256, register) and legacy packusdw (register and aligned m128), one function per shape,
   in D361's frame (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`), so `vexsile_probe.c` runs them against
   `vexsilac_rows.h`: YMM1 = SRC1 (VEX.vvvv), YMM2 = SRC2 (a register form), RBX = &mem[off] (a memory form), YMM3 =
   DEST. GENERATED by `mk_vexsilac_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe
   refuses the run unless each function's bytes are the ones `mk_vexsilac_rows.py` declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, L, shape, _imm, bs in OPS:
        r = "%xmm" if L == 128 else "%ymm"
        s2 = "(%rbx)" if shape == "m" else r + "2"
        if mn == "packusdw":
            line = "packusdw %s, %%xmm3" % s2
        else:
            line = "%s %s, %s1, %s3" % (mn, s2, r, r)
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, line, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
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
    print("/* GENERATED by hwprobe/mk_vexsilac_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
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
