#!/usr/bin/env python3
"""hwprobe/mk_vexsily_rows.py — D427: the extension moves PMOVZX/PMOVSX at legacy xmm, VEX.128 and VEX.256, the rows the
x86-64 referee runs, with expectations DERIVED HERE. D423's `mk_vexsilu_rows.py` (D414's shape) with this family in place
of its two; its frame, probe, row struct and plants are that file's.

The forms (x86isa's listing has a NIL semantic field for every one, legacy included, and D427 §6 asked all 72 by
execution: all refuse): twelve kinds (zx and sx × bw bd bq wd wq dq), each at
  legacy      66 0F 38 2x/3x /r              xmm or m(n·f) source, DEST[255:128] KEPT
  VEX.128     VEX.128.66.0F38.WIG 2x/3x /r   xmm or m(n·f) source, DEST[255:128] ZEROED
  VEX.256     VEX.256.66.0F38.WIG 2x/3x /r   xmm or m(2·n·f) source
with a register and a memory source. The probe is D361's (`vexsile_probe.c`, compiled against `vexsily_rows.h`) and
`vexsily_ops.S` uses its frame: YMM2 = SRC (ModRM.rm) or RBX = &mem[off], YMM3 = DEST; YMM1, MXCSR, RAX, the six
arithmetic flags and the 64-byte buffer loaded from the row and read back. The legacy forms run in the same frame, which
reads all 256 bits of YMM3, so the legacy rule that bits 255:128 are KEPT is read, not assumed.

THE RULE (SDM Vol. 2B PMOVZX, PMOVSX; Vol. 2C VPMOVZX, VPMOVSX): for a kind from f bits to t bits, n = 128/t elements
(legacy, VEX.128) or 256/t (VEX.256): DEST element i := the source's element i (f bits), zero- or sign-extended to t bits.
The source is the low n·f bits of the xmm register, or the n·f/8 bytes at mem[off] with NO alignment check. VEX.256 is
NOT per-lane: its high lane is made from source elements n/2 … n-1.
THE SECOND DERIVATION (`textbook`) re-derives every row from byte lists — each element's bytes copied and padded with
00 or FF bytes by its top bit — calling no rule above; every row must agree with the rule or the build refuses.

THE BYTES are derived from the SDM, not copied from an assembler: legacy 66 0F 38 then the opcode (sx 20-25, zx 30-35 in
the order bw bd bq wd wq dq); VEX C4, R̄X̄B̄ m-mmmm = E2, W vvvv̄ L pp = 79 (L0) or 7D (L1), the opcode. ModRM DA (reg 3,
rm 2) or 1B (reg 3, [RBX]). `vexsile_probe.c` refuses the run unless the assembled bytes match.

THE ROWS. Two per function: a register row, or a memory row at offset 0 and one at an odd offset. Every source is
random, so element top bits are set and clear across the set.

Usage: mk_vexsily_rows.py [--plant | --plant-op | --plant-hi | --summary | --reach | --asm | --selftest]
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
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
MX = 0x1f80

KINDS = [("bw", 8, 16), ("bd", 8, 32), ("bq", 8, 64), ("wd", 16, 32), ("wq", 16, 64), ("dq", 32, 64)]
ENCS = ["legacy", "vex128", "vex256"]
OFFS = [0, 5]
PLANT_ROW = "vpmovzxbw256_r_s0"     # --plant: bit 128 of its expectation
PLANT_HI = "vpmovzxbw128_r_s0"      # --plant-hi: its expectation keeps YMM3's upper half


def opcode(sx, k):
    return (0x20 if sx else 0x30) + [kk for kk, _, _ in KINDS].index(k)


def enc(sx, k, e, shape):
    modrm = "da" if shape == "r" else "1b"
    if e == "legacy":
        return "660f38%02x" % opcode(sx, k) + modrm
    return "c4e2" + ("79" if e == "vex128" else "7d") + "%02x" % opcode(sx, k) + modrm


def mnem(sx, k, e):
    return ("" if e == "legacy" else "v") + "pmov" + ("sx" if sx else "zx") + k


OPS = []   # (function, mnemonic, sx, kind, encoding, shape, declared bytes)
for _sx in (False, True):
    for _k, _f, _t in KINDS:
        for _e in ENCS:
            for _s in ("r", "m"):
                L = 256 if _e == "vex256" else 128
                OPS.append(("x_%s%d_%s" % (mnem(_sx, _k, _e), L, _s), mnem(_sx, _k, _e), _sx, _k, _e, _s,
                            enc(_sx, _k, _e, _s)))


def widths(k):
    return next((f, t) for kk, f, t in KINDS if kk == k)


def nelems(k, e):
    f, t = widths(k)
    return (256 if e == "vex256" else 128) // t


def source(k, e, shape, y2, mem, off):
    """The source bits the instruction reads: the xmm's low n·f bits, or n·f/8 bytes at mem[off]."""
    f, _t = widths(k)
    nb = nelems(k, e) * f
    return (y2 if shape == "r" else mem >> (8 * off)) & ((1 << nb) - 1)


def extend(sx, f, t, v):
    if sx and v >> (f - 1) & 1:
        v -= 1 << f
    return v & ((1 << t) - 1)


def rule(sx, k, e, shape, y2, y3, mem, off):
    """YMM3 after the instruction."""
    f, t = widths(k)
    src = source(k, e, shape, y2, mem, off)
    out = sum(extend(sx, f, t, (src >> (f * i)) & ((1 << f) - 1)) << (t * i) for i in range(nelems(k, e)))
    return out | (y3 & (M256 ^ M128)) if e == "legacy" else out


def le(v, n):
    return [(v >> (8 * i)) & 0xff for i in range(n)]


def un(bs):
    return sum(x << (8 * i) for i, x in enumerate(bs))


def textbook(sx, k, e, shape, y2, y3, mem, off):
    """The same from byte lists, calling no rule above: each element's bytes, padded with 00 or FF by its top bit."""
    f, t = widths(k)
    fb, tb = f // 8, t // 8
    n = (32 if e == "vex256" else 16) // tb
    src = le(y2, 32) if shape == "r" else le(mem, 64)[off:off + n * fb]
    out = []
    for i in range(n):
        el = src[i * fb:(i + 1) * fb]
        pad = 0xff if sx and el[-1] >= 0x80 else 0x00
        out += el + [pad] * (tb - fb)
    upper = le(y3, 32)[16:] if e == "legacy" else [0] * 16
    return un(out + (upper if e != "vex256" else []))


# --reach: the wrong rules D427 §4.3 names that can fire (§7 says why (f) cannot). Each must disagree on some row.
def w_vex_keeps(sx, k, e, shape, y2, y3, mem, off):              # (a) VEX.128 keeps DEST[255:128]
    r = rule(sx, k, e, shape, y2, y3, mem, off)
    return r | (y3 & (M256 ^ M128)) if e == "vex128" else r


def w_legacy_zeroes(sx, k, e, shape, y2, y3, mem, off):          # (b) legacy zeroing DEST[255:128]
    r = rule(sx, k, e, shape, y2, y3, mem, off)
    return r & M128 if e == "legacy" else r


def w_per_lane(sx, k, e, shape, y2, y3, mem, off):               # (c) VEX.256 per lane: both halves from elements 0..
    if e != "vex256":
        return rule(sx, k, e, shape, y2, y3, mem, off)
    lo = rule(sx, k, "vex128", shape, y2, y3, mem, off)
    return lo | (lo << 128)


def w_sign_swapped(sx, k, e, shape, y2, y3, mem, off):           # (d) signedness swapped
    return rule(not sx, k, e, shape, y2, y3, mem, off)


def w_no_extend(sx, k, e, shape, y2, y3, mem, off):              # (e) the source read at the destination width
    _f, t = widths(k)
    nb = nelems(k, e) * t
    v = (y2 if shape == "r" else mem >> (8 * off)) & ((1 << nb) - 1)
    return v | (y3 & (M256 ^ M128)) if e == "legacy" else v


def w_aligned_read(sx, k, e, shape, y2, y3, mem, off):           # (g) the memory operand read from mem[off & ~15]
    return rule(sx, k, e, shape, y2, y3, mem, off & ~15)


def w_min_positive(sx, k, e, shape, y2, y3, mem, off):           # (h) D689: the most negative element read as positive
    if not sx:
        return rule(sx, k, e, shape, y2, y3, mem, off)
    f, t = widths(k)
    src = source(k, e, shape, y2, mem, off)
    out = 0
    for i in range(nelems(k, e)):
        v = (src >> (f * i)) & ((1 << f) - 1)
        out |= extend(v != 1 << (f - 1), f, t, v) << (t * i)
    return out | (y3 & (M256 ^ M128)) if e == "legacy" else out


WRONG = [("(a) VEX.128 keeps DEST[255:128]", w_vex_keeps), ("(b) legacy zeroes DEST[255:128]", w_legacy_zeroes),
         ("(c) VEX.256 per lane", w_per_lane), ("(d) signedness swapped", w_sign_swapped),
         ("(e) the source read at the destination width", w_no_extend),
         ("(g) the operand read from the aligned address", w_aligned_read),
         ("(h) the most negative element extended as a positive one", w_min_positive)]

ROWS = []   # (name, fn, sx, kind, enc, shape, y1, y2, y3, f, rax, mem, off, w3)


def near():
    """D689: one row for each sign-extending register form, whose elements are the most negative one (which no drawn row held), the
    greatest, and those beside them. After every older row, on streams of their own."""
    for fn, _mn, sx, k, e, shape, _bs in OPS:
        if not sx or shape != "r":
            continue
        rng = random.Random("near_" + fn)
        f, _t = widths(k)
        top = 1 << (f - 1)
        edge = (top, top - 1, top + 1, 2 * top - 1, 0, 1)
        y2 = rng.getrandbits(256)
        for i in range(nelems(k, e)):
            y2 = y2 & ~(((1 << f) - 1) << (f * i)) | edge[i % 6] << (f * i)
        yield fn[2:] + "_near", fn, sx, k, e, shape, rng.getrandbits(256), y2, rng.getrandbits(256), rng.getrandbits(64), rng.getrandbits(512)


def build():
    ROWS.clear()
    for k, (fn, _mn, sx, kind, e, shape, _bs) in enumerate(OPS):
        rng = random.Random(427100 + k)
        offs = OFFS if shape == "m" else [0, 0]
        for i, off in enumerate(offs):
            y3 = rng.getrandbits(256) | (1 << 128) | 1
            rax = rng.getrandbits(64) | (1 << 63)
            y1 = rng.getrandbits(256) | 1 | (1 << 128)
            y2 = rng.getrandbits(256) | 1 | (1 << 128)
            mem = rng.getrandbits(512)
            f = ARITH if i % 2 else 0
            name = "%s_s%d" % (fn[2:], i)
            got = rule(sx, kind, e, shape, y2, y3, mem, off)
            tb = textbook(sx, kind, e, shape, y2, y3, mem, off)
            if got != tb:
                raise SystemExit("mk_vexsily_rows: ⛔ row %s: the rule gives %064x, the textbook %064x" % (name, got, tb))
            ROWS.append((name, fn, sx, kind, e, shape, y1, y2, y3, f, rax, mem, off, got))
    for i, (name, fn, sx, kind, e, shape, y1, y2, y3, rax, mem) in enumerate(near()):
        got = rule(sx, kind, e, shape, y2, y3, mem, 0)
        if got != textbook(sx, kind, e, shape, y2, y3, mem, 0):
            raise SystemExit("mk_vexsily_rows: ⛔ row %s: the rule and the textbook disagree" % name)
        ROWS.append((name, fn, sx, kind, e, shape, y1, y2, y3, ARITH if i % 2 else 0, rax, mem, 0, got))


def disagreements(rl):
    return [r[0] for r in ROWS if rl(r[2], r[3], r[4], r[5], r[7], r[8], r[11], r[12]) != r[13]]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    clang = {   # clang's bytes for all 72 forms (`clang -target x86_64-unknown-linux-gnu`, `objdump -d`, 2026-12-01)
        (False, 'bw', 'legacy', 'r'): '660f3830da',
        (False, 'bw', 'legacy', 'm'): '660f38301b',
        (False, 'bw', 'vex128', 'r'): 'c4e27930da',
        (False, 'bw', 'vex128', 'm'): 'c4e279301b',
        (False, 'bw', 'vex256', 'r'): 'c4e27d30da',
        (False, 'bw', 'vex256', 'm'): 'c4e27d301b',
        (False, 'bd', 'legacy', 'r'): '660f3831da',
        (False, 'bd', 'legacy', 'm'): '660f38311b',
        (False, 'bd', 'vex128', 'r'): 'c4e27931da',
        (False, 'bd', 'vex128', 'm'): 'c4e279311b',
        (False, 'bd', 'vex256', 'r'): 'c4e27d31da',
        (False, 'bd', 'vex256', 'm'): 'c4e27d311b',
        (False, 'bq', 'legacy', 'r'): '660f3832da',
        (False, 'bq', 'legacy', 'm'): '660f38321b',
        (False, 'bq', 'vex128', 'r'): 'c4e27932da',
        (False, 'bq', 'vex128', 'm'): 'c4e279321b',
        (False, 'bq', 'vex256', 'r'): 'c4e27d32da',
        (False, 'bq', 'vex256', 'm'): 'c4e27d321b',
        (False, 'wd', 'legacy', 'r'): '660f3833da',
        (False, 'wd', 'legacy', 'm'): '660f38331b',
        (False, 'wd', 'vex128', 'r'): 'c4e27933da',
        (False, 'wd', 'vex128', 'm'): 'c4e279331b',
        (False, 'wd', 'vex256', 'r'): 'c4e27d33da',
        (False, 'wd', 'vex256', 'm'): 'c4e27d331b',
        (False, 'wq', 'legacy', 'r'): '660f3834da',
        (False, 'wq', 'legacy', 'm'): '660f38341b',
        (False, 'wq', 'vex128', 'r'): 'c4e27934da',
        (False, 'wq', 'vex128', 'm'): 'c4e279341b',
        (False, 'wq', 'vex256', 'r'): 'c4e27d34da',
        (False, 'wq', 'vex256', 'm'): 'c4e27d341b',
        (False, 'dq', 'legacy', 'r'): '660f3835da',
        (False, 'dq', 'legacy', 'm'): '660f38351b',
        (False, 'dq', 'vex128', 'r'): 'c4e27935da',
        (False, 'dq', 'vex128', 'm'): 'c4e279351b',
        (False, 'dq', 'vex256', 'r'): 'c4e27d35da',
        (False, 'dq', 'vex256', 'm'): 'c4e27d351b',
        (True, 'bw', 'legacy', 'r'): '660f3820da',
        (True, 'bw', 'legacy', 'm'): '660f38201b',
        (True, 'bw', 'vex128', 'r'): 'c4e27920da',
        (True, 'bw', 'vex128', 'm'): 'c4e279201b',
        (True, 'bw', 'vex256', 'r'): 'c4e27d20da',
        (True, 'bw', 'vex256', 'm'): 'c4e27d201b',
        (True, 'bd', 'legacy', 'r'): '660f3821da',
        (True, 'bd', 'legacy', 'm'): '660f38211b',
        (True, 'bd', 'vex128', 'r'): 'c4e27921da',
        (True, 'bd', 'vex128', 'm'): 'c4e279211b',
        (True, 'bd', 'vex256', 'r'): 'c4e27d21da',
        (True, 'bd', 'vex256', 'm'): 'c4e27d211b',
        (True, 'bq', 'legacy', 'r'): '660f3822da',
        (True, 'bq', 'legacy', 'm'): '660f38221b',
        (True, 'bq', 'vex128', 'r'): 'c4e27922da',
        (True, 'bq', 'vex128', 'm'): 'c4e279221b',
        (True, 'bq', 'vex256', 'r'): 'c4e27d22da',
        (True, 'bq', 'vex256', 'm'): 'c4e27d221b',
        (True, 'wd', 'legacy', 'r'): '660f3823da',
        (True, 'wd', 'legacy', 'm'): '660f38231b',
        (True, 'wd', 'vex128', 'r'): 'c4e27923da',
        (True, 'wd', 'vex128', 'm'): 'c4e279231b',
        (True, 'wd', 'vex256', 'r'): 'c4e27d23da',
        (True, 'wd', 'vex256', 'm'): 'c4e27d231b',
        (True, 'wq', 'legacy', 'r'): '660f3824da',
        (True, 'wq', 'legacy', 'm'): '660f38241b',
        (True, 'wq', 'vex128', 'r'): 'c4e27924da',
        (True, 'wq', 'vex128', 'm'): 'c4e279241b',
        (True, 'wq', 'vex256', 'r'): 'c4e27d24da',
        (True, 'wq', 'vex256', 'm'): 'c4e27d241b',
        (True, 'dq', 'legacy', 'r'): '660f3825da',
        (True, 'dq', 'legacy', 'm'): '660f38251b',
        (True, 'dq', 'vex128', 'r'): 'c4e27925da',
        (True, 'dq', 'vex128', 'm'): 'c4e279251b',
        (True, 'dq', 'vex256', 'r'): 'c4e27d25da',
        (True, 'dq', 'vex256', 'm'): 'c4e27d251b'}
    bad = [(sx, k, e, s) for (sx, k, e, s), want in clang.items() if enc(sx, k, e, s) != want]
    say(len(clang) == 72 and not bad, "the SDM derivation gives clang's bytes for all %d forms%s" % (len(clang), (": " + str(bad)) if bad else ""))
    say(len({o[0] for o in OPS}) == len(OPS) == 2 * 6 * 3 * 2, "%d distinct functions = 2 × 6 × 3 × 2" % len(OPS))
    build()
    say(len(ROWS) == len({r[0] for r in ROWS}) == 2 * len(OPS) + 18, "%d rows = 2 × %d and 18 near rows, names distinct" % (len(ROWS), len(OPS)))
    say(sorted(disagreements(w_min_positive)) == sorted(r[0] for r in ROWS[2 * len(OPS):]),
        "(h) is refused by each of the near rows and by no other")
    say(all(r[12] == 0 or r[12] % 2 for r in ROWS) and any(r[12] for r in ROWS),
        "every memory row is at offset 0 or an odd offset, and some are odd")
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW and r[4] == "vex256" for r in ROWS), "--plant's row %s exists and is VEX.256" % PLANT_ROW)
    say(any(r[0] == PLANT_HI and r[4] == "vex128" for r in ROWS), "--plant-hi's row %s exists and is VEX.128" % PLANT_HI)
    say(rule(True, "bw", "vex128", "r", 0x80ff7f00, 0, 0, 0) == 0xff80ffff007f0000
        and rule(False, "bw", "vex128", "r", 0x80ff7f00, 0, 0, 0) == 0x008000ff007f0000
        and rule(False, "dq", "vex256", "r", 0x00000004000000030000000200000001, 0, 0, 0)
        == 1 | 2 << 64 | 3 << 128 | 4 << 192,
        "the rule: PMOVSXBW sign-extends 80H and FFH, PMOVZXBW zero-extends them; VPMOVZXDQ ymm takes all four dwords")
    try:
        committed = open(os.path.join(HERE, "vexsily_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexsily_ops.S equals `--asm`")
    print("✅ mk_vexsily_rows selftest" if ok else "⛔ mk_vexsily_rows selftest FAILED")
    return 0 if ok else 1


ASM_HEAD = r"""/* hwprobe/vexsily_ops.S — D427: PMOVZX/PMOVSX (twelve kinds) at legacy xmm, VEX.128 and VEX.256, register and memory, in
   D361's frame (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`), so `vexsile_probe.c` runs them against
   `vexsily_rows.h`: YMM2 = SRC (a register form), RBX = &mem[off] (a memory form), YMM3 = DEST. GENERATED by
   `mk_vexsily_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run unless
   each function's bytes are the ones `mk_vexsily_rows.py` declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, _sx, _k, e, shape, bs in OPS:
        line = "%s %s, %s3" % (mn, "%xmm2" if shape == "r" else "(%rbx)", "%ymm" if e == "vex256" else "%xmm")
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
    print("/* GENERATED by hwprobe/mk_vexsily_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _sx, _k, _e, _s, y1, y2, y3, f, rax, mem, off, w3 in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
        if plant_hi and name == PLANT_HI:
            w3 |= y3 >> 128 << 128
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, MX, rax, q(mem, 8), off, q(w3, 4), rax, MX))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, (fn, _mn, _sx, _k, _e, _s, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
