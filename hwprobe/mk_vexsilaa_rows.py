#!/usr/bin/env python3
"""hwprobe/mk_vexsilaa_rows.py — D429: the VEX variable blends VPBLENDVB, VBLENDVPS and VBLENDVPD (register forms), the rows
the x86-64 referee runs, with expectations DERIVED HERE. D423's `mk_vexsilu_rows.py` (D414's shape) with this family in
place of its two; its frame, probe, row struct and plants are that file's. (Set AA: the single letters ran out at z.)

The forms (x86isa's listing has a NIL semantic field for every one, and D429 §6 asked each by execution: all refuse):
  vpblendvb / vblendvps / vblendvpd   VEX.{128,256}.66.0F3A.W0 4C / 4A / 4B /r /is4
one function per (form, length, MASK register). The probe is D361's (`vexsile_probe.c`, compiled against
`vexsilaa_rows.h`) and `vexsilaa_ops.S` uses its frame: YMM1 = SRC1 (VEX.vvvv), YMM2 = SRC2 (ModRM.rm), YMM3 = DEST, and
the frame loads no fourth register, so the MASK (imm8[7:4]) is YMM1, YMM2 or YMM3. With YMM3 the instruction reads its
destination's old value as the mask.

THE RULE (SDM Vol. 2C VPBLENDVB, VBLENDVPS, VBLENDVPD): element i of DEST := SRC2's if the MASK's element i has its TOP
bit set, else SRC1's; the element is a byte, a dword or a qword; VEX.128 zeroes DEST[255:128]; VEX.256 is element-wise
over 256 bits (no lane crosses).
THE SECOND DERIVATION (`textbook`) re-derives every row from byte lists — each element's top bit read from its LAST byte —
calling no rule above; every row must agree with the rule or the build refuses.

THE BYTES are derived from the SDM: C4, R̄X̄B̄ m-mmmm = E3 (map 0F3A), W vvvv̄ L pp = 71 (L0) or 75 (L1), the opcode, ModRM
DA (reg 3, rm 2), and is4 = the mask register << 4. They equal clang's for all eighteen functions.

THE ROWS. Three per function, every register random, so each element's top bit is set and clear across the set.

Usage: mk_vexsilaa_rows.py [--plant | --plant-op | --plant-hi | --summary | --reach | --asm | --selftest]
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

KIND = {"vpblendvb": ("4c", 8), "vblendvps": ("4a", 32), "vblendvpd": ("4b", 64)}
PLANT_ROW = "vpblendvb256_k3_s0"
PLANT_HI = "vpblendvb128_k3_s0"


def enc(mn, L, k):
    return "c4e3" + ("71" if L == 128 else "75") + KIND[mn][0] + "da" + "%02x" % (k << 4)


OPS = []   # (function, mnemonic, L, mask register, declared bytes)
for _m in KIND:
    for _L in (128, 256):
        for _k in (1, 2, 3):
            OPS.append(("x_%s%d_k%d" % (_m, _L, _k), _m, _L, _k, enc(_m, _L, _k)))


def mask_of(k, y1, y2, y3):
    return (y1, y2, y3)[k - 1]


def blendv(w, a, b, m, nbits, top=True):
    out = 0
    for i in range(nbits // w):
        bit = (m >> (w * i + (w - 1 if top else 0))) & 1
        out |= ((b if bit else a) >> (w * i) & ((1 << w) - 1)) << (w * i)
    return out


def rule(mn, L, k, y1, y2, y3):
    """YMM3 after the instruction."""
    return blendv(KIND[mn][1], y1, y2, mask_of(k, y1, y2, y3), L)


def le(v, n):
    return [(v >> (8 * i)) & 0xff for i in range(n)]


def un(bs):
    return sum(x << (8 * i) for i, x in enumerate(bs))


def textbook(mn, L, k, y1, y2, y3):
    """The same from byte lists, calling no rule above."""
    n = KIND[mn][1] // 8
    a, b, m = le(y1, 32), le(y2, 32), le(mask_of(k, y1, y2, y3), 32)
    out = []
    for e in range(L // 8 // n):
        out += (b if m[n * e + n - 1] >= 0x80 else a)[n * e:n * e + n]
    return un(out + [0] * (32 - len(out)))


# --reach: the wrong rules D429 §4.3 names. Each must disagree with the rule on at least one row.
def w_keep_upper(mn, L, k, y1, y2, y3):            # (a) VEX.128 keeps DEST[255:128]
    r = rule(mn, L, k, y1, y2, y3)
    return r | (y3 >> 128 << 128) if L == 128 else r


def w_low_lane_only(mn, L, k, y1, y2, y3):         # (b) VEX.256 writes the low lane only
    r = rule(mn, L, k, y1, y2, y3)
    return r & M128 if L == 256 else r


def w_low_bit(mn, L, k, y1, y2, y3):               # (c) the mask's LOW bit read in place of its top bit
    return blendv(KIND[mn][1], y1, y2, mask_of(k, y1, y2, y3), L, top=False)


def w_inverted(mn, L, k, y1, y2, y3):              # (d) the select inverted
    return blendv(KIND[mn][1], y2, y1, mask_of(k, y1, y2, y3), L)


def w_bytewise(mn, L, k, y1, y2, y3):              # (e) the FP blends at byte granularity
    return blendv(8, y1, y2, mask_of(k, y1, y2, y3), L)


def w_mask_src1(mn, L, k, y1, y2, y3):             # (f) the mask always taken from SRC1 (YMM1)
    return blendv(KIND[mn][1], y1, y2, y1, L)


WRONG = [("(a) VEX.128 keeps DEST[255:128]", w_keep_upper), ("(b) VEX.256 low lane only", w_low_lane_only),
         ("(c) the mask's low bit", w_low_bit), ("(d) the select inverted", w_inverted),
         ("(e) the FP blends at byte granularity", w_bytewise), ("(f) the mask always from SRC1", w_mask_src1)]

ROWS = []   # (name, fn, mn, L, k, y1, y2, y3, f, rax, mem, w3)


def build():
    ROWS.clear()
    for j, (fn, mn, L, k, _bs) in enumerate(OPS):
        rng = random.Random(429100 + j)
        for i in range(3):
            y1, y2, y3 = (rng.getrandbits(256) | 1 | (1 << 128) for _ in range(3))
            rax = rng.getrandbits(64) | (1 << 63)
            mem = rng.getrandbits(512)
            f = ARITH if i % 2 else 0
            name = "%s_s%d" % (fn[2:], i)
            got = rule(mn, L, k, y1, y2, y3)
            tb = textbook(mn, L, k, y1, y2, y3)
            if got != tb:
                raise SystemExit("mk_vexsilaa_rows: ⛔ row %s: the rule gives %064x, the textbook %064x" % (name, got, tb))
            ROWS.append((name, fn, mn, L, k, y1, y2, y3, f, rax, mem, got))


def disagreements(rl):
    return [r[0] for r in ROWS if rl(r[2], r[3], r[4], r[5], r[6], r[7]) != r[11]]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


CLANG = {   # clang's bytes for every function (`clang -target x86_64-unknown-linux-gnu`, `objdump -d`, 2026-12-01)
    ('vpblendvb', 128, 1): 'c4e3714cda10',
    ('vpblendvb', 128, 2): 'c4e3714cda20',
    ('vpblendvb', 128, 3): 'c4e3714cda30',
    ('vpblendvb', 256, 1): 'c4e3754cda10',
    ('vpblendvb', 256, 2): 'c4e3754cda20',
    ('vpblendvb', 256, 3): 'c4e3754cda30',
    ('vblendvps', 128, 1): 'c4e3714ada10',
    ('vblendvps', 128, 2): 'c4e3714ada20',
    ('vblendvps', 128, 3): 'c4e3714ada30',
    ('vblendvps', 256, 1): 'c4e3754ada10',
    ('vblendvps', 256, 2): 'c4e3754ada20',
    ('vblendvps', 256, 3): 'c4e3754ada30',
    ('vblendvpd', 128, 1): 'c4e3714bda10',
    ('vblendvpd', 128, 2): 'c4e3714bda20',
    ('vblendvpd', 128, 3): 'c4e3714bda30',
    ('vblendvpd', 256, 1): 'c4e3754bda10',
    ('vblendvpd', 256, 2): 'c4e3754bda20',
    ('vblendvpd', 256, 3): 'c4e3754bda30',
}


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    bad = [key for key, want in CLANG.items() if enc(*key) != want]
    say(len(CLANG) == len(OPS) and not bad, "the SDM derivation gives clang's bytes for all %d functions%s"
        % (len(CLANG), (": " + str(bad[:3])) if bad else ""))
    build()
    say(len(ROWS) == 3 * len(OPS), "%d rows = 3 × %d" % (len(ROWS), len(OPS)))
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW and r[3] == 256 for r in ROWS), "--plant's row %s exists and is VEX.256" % PLANT_ROW)
    say(any(r[0] == PLANT_HI and r[3] == 128 for r in ROWS), "--plant-hi's row %s exists and is VEX.128" % PLANT_HI)
    say(blendv(8, 0, M128, 0x80, 128) == 0xff and blendv(32, 0, M128, 0x80000000, 128) == 0xffffffff
        and blendv(32, 0, M128, 0x80, 128) == 0, "the rule: a dword blends on bit 31, not bit 7; a byte on bit 7")
    try:
        committed = open(os.path.join(HERE, "vexsilaa_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexsilaa_ops.S equals `--asm`")
    print("✅ mk_vexsilaa_rows selftest" if ok else "⛔ mk_vexsilaa_rows selftest FAILED")
    return 0 if ok else 1


def att(mn, L, k):
    r = "%xmm" if L == 128 else "%ymm"
    return "%s %s%d, %s2, %s1, %s3" % (mn, r, k, r, r, r)


ASM_HEAD = r"""/* hwprobe/vexsilaa_ops.S — D429: vpblendvb, vblendvps and vblendvpd (VEX.128 and VEX.256, register), one function per mask
   register, in D361's frame (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`), so `vexsile_probe.c` runs them
   against `vexsilaa_rows.h`: YMM1 = SRC1, YMM2 = SRC2, YMM3 = DEST, the mask YMM1, YMM2 or YMM3. GENERATED by
   `mk_vexsilaa_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run unless
   each function's bytes are the ones `mk_vexsilaa_rows.py` declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, L, k, bs in OPS:
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, att(mn, L, k), " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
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
    print("/* GENERATED by hwprobe/mk_vexsilaa_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _mn, L, _k, y1, y2, y3, f, rax, mem, w3 in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
        if plant_hi and name == PLANT_HI:
            w3 |= y3 >> 128 << 128
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, MX, rax, q(mem, 8), 0, q(w3, 4), rax, MX))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, (fn, _mn, _L, _k, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-2] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
