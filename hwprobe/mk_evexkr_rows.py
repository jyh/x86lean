#!/usr/bin/env python3
"""hwprobe/mk_evexkr_rows.py — D608 §6 set CS (row 325): the seven rows of sets BX and BY whose write mask selects EVERY element, run again under masks that do not. Refereed by SILICON alone
(x86isa refuses every EVEX encoding, D481 §1).

WHY. Set BW's HIGH mask has ones in its low four bits, so at two or four elements it selects them all, and then a merge, a zero, a kept destination and no mask at all are one answer (D608 §3). Set BX
has one such row, `vpcmpequd` at .128, and set BY six: `vpblendmd` and `vblendmps` at .128, `vpblendmq` and `vblendmpd` at .128 and .256. Their texts, registers and bytes are READ FROM those sets.

THE ROWS, two for each: MIX, set CP's mask (both kinds of bit below len/w and above it), and its complement below len/w, so that every element is once selected and once not.
The compare's sources are equal at elements 1 and 2 of its four, so that a mask bit for two elements shows. The probe is set CE's with -DKF_ZOUT; the writers are set CJ's.

EVERY ROW IS DERIVED TWICE and `build` refuses a row the two disagree on: THE TEXTBOOK below, the SDM's loop over integers; and the sealed set's own textbook, which silicon has read at wider lengths.

Usage: mk_evexkr_rows.py [--plant | --plant-op | --asm | --summary | --refuse-wrong | --selftest]"""
import os
import random
import sys
from collections import namedtuple

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexkb_rows as CJ  # noqa: E402  the writers, and set CE's frame
import mk_evexkv_rows as CP  # noqa: E402  MIX, and what a blind mask is
import mk_kcmp_rows as BX  # noqa: E402
import mk_ksel_rows as BY  # noqa: E402

REGS, M64 = CJ.REGS, CJ.M64
Op = namedtuple("Op", "fn fam mn w ln d a b k asm old")       # fam set BX's or BY's; old the sealed set's tuple


def ops():
    """Every write-masked register row of the two sets whose committed mask selects all its elements: found, never listed."""
    out = []
    BX.build()
    for name, op, _s, kseed, _f, _w in BX.ROWS:
        _fn, fam, pred, u, w, ln, d, a, b, k, text = op
        if k and b is not None and CP.selects_all(kseed[k], ln // w):
            out.append(Op("kr_" + name[2:], fam, BX.mnemonic(fam, pred, u, w), w, ln, d, a, b, k, text, op))
    BY.build()
    for r in BY.ROWS:
        fn, fam, mn, w, ln, d, a, b, _ks, k, _z, text = r[1]
        if fam == "blend" and k and b is not None and CP.selects_all(r[3][k], ln // w):
            out.append(Op("kr_" + fn[2:], fam, mn, w, ln, d, a, b, k, text, r[1]))
    return out


OPS = ops()
BYTES = {op.fn: (BY if op.fam == "blend" else BX).BYTES[op.old[0]] for op in OPS}
PLANT_ROW = OPS[0].fn + "_mix"
ROWS = []       # set CJ's row


def textbook(op, seeds, kseed, defect=None):
    """The SDM's loop: (registers, k registers). `defect` names a wrong model."""
    w, n = op.w, op.ln // op.w
    a, b, old = (int.from_bytes(seeds[r], "little") if op.fam == "blend" or r != op.d else 0 for r in (op.a, op.b, op.d))
    m, e = M64 if defect == "no-mask" else kseed[op.k], (1 << w) - 1
    if defect == "complement":
        m ^= M64
    if defect == "double-width":
        m = sum(3 << 2 * i for i in range(32) if m >> i & 1)
    regs, ks, res = dict(seeds), list(kseed), 0
    if op.fam != "blend":
        for i in range(n):
            if m >> i & 1:
                res |= int(a >> w * i & e == b >> w * i & e) << i
            elif defect == "kept":
                res |= kseed[op.d] & 1 << i
        ks[op.d] = res
        return regs, ks
    for i in range(n):
        res |= ((b if m >> i & 1 else 0 if defect == "zeroed" else old if defect == "kept" else a) >> w * i & e) << w * i
    regs[op.d] = (res | (old >> op.ln << op.ln if defect == "keep-upper" else 0)).to_bytes(64, "little")
    return regs, ks


def rule(op, seeds, kseed):
    """The sealed set's own textbook."""
    regs, ks = dict(seeds), list(kseed)
    if op.fam == "blend":
        regs[op.d] = bytes(BY.textbook(op.old, seeds, kseed))
    else:
        ks[op.d] = BX.textbook(op.old, seeds, kseed)
    return regs, ks


WRONG = [("no-mask", "the write mask ignored"), ("complement", "the mask's complement"), ("double-width", "a mask bit for two elements"),
         ("kept", "a masked-off element kept from the destination"), ("zeroed", "a blend's masked-off element zeroed"), ("keep-upper", "a blend's bits 511:len kept")]


def applies(op, defect):
    return op.fam == "blend" or defect not in ("zeroed", "keep-upper")


def build():
    ROWS.clear()
    for op in OPS:
        n = op.ln // op.w
        mix = CP.masks(op.ln, op.w)[1][1]
        for tag, m in (("mix", mix), ("not", mix ^ ((1 << n) - 1))):
            rnd = random.Random("row_%s_%s" % (op.fn, tag))
            seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
            kseed = [rnd.getrandbits(64) for _ in range(8)]
            kseed[op.k] = m
            if op.fam != "blend":
                kseed[op.d] = M64
                w = op.w // 8
                seeds[op.a] = b"".join((seeds[op.b] if j % 4 in (1, 2) else seeds[op.a])[w * j:w * j + w] for j in range(64 // w))
            want = textbook(op, seeds, kseed)
            if want != rule(op, seeds, kseed):
                raise SystemExit("⛔ the two derivations disagree on %s_%s" % (op.fn, tag))
            ROWS.append(("%s_%s" % (op.fn, tag), op, 0, seeds, kseed, 0x8d5 if rnd.getrandbits(1) else 0, bytes(64), want))


def disagreements(defect):
    return [r[0] for r in ROWS if textbook(r[1], r[3], r[4], defect) != r[7]]


def asm():
    return CJ.asm_of("evexkr", "D608 set CS: the rows of sets BX and BY whose write mask selected every element, under masks that do not", OPS, BYTES)


def selftest():
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)
    build()
    say(sorted((o.mn, o.ln) for o in OPS) == [("vblendmpd", 128), ("vblendmpd", 256), ("vblendmps", 128), ("vpblendmd", 128), ("vpblendmq", 128), ("vpblendmq", 256), ("vpcmpequd", 128)],
        "the rows found are D608 §3's seven")
    say(len({r[0] for r in ROWS}) == len(ROWS) == 14, "14 rows, every name its own; every row derived twice, equal")
    say(all({r[4][o.k] >> i & 1 for r in ROWS if r[1] is o} == {0, 1} for o in OPS for i in range(o.ln // o.w)) and not any(CP.selects_all(r[4][r[1].k], r[1].ln // r[1].w) for r in ROWS),
        "over a form's two rows every element is once selected and once not, and no mask selects all")
    for name, what in WRONG:
        mine, d = [r for r in ROWS if applies(r[1], name)], set(disagreements(name))
        blind = sorted({r[1].fn for r in mine} - {r[1].fn for r in mine if r[0] in d})
        say(mine and not blind, "%s (%s) is red on a row of every function it applies to (%d)%s" % (name, what, len({r[1].fn for r in mine}), ", blind: %s" % blind if blind else ""))
    got = OA.encode_forms([op.asm for op in OPS])
    say(all(got[op.asm] == BYTES[op.fn] for op in OPS), "the sealed sets' bytes equal clang's for all %d" % len(OPS))
    try:
        committed = open(os.path.join(HERE, "evexkr_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = ""
    say(committed == asm() + "\n", "the committed evexkr_ops.S equals `--asm`")
    yml = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    say("DIFF %s " % PLANT_ROW in yml and "mk_evexkr_rows.py --refuse-wrong" in yml and "^REFUSED %s:" % OPS[0].fn in yml and "evexkr_build" in yml, "hwprobe.yml runs set CS: the plant named, the wrong models refused, the op plant named")
    print("✅ mk_evexkr_rows selftest" if ok else "⛔ mk_evexkr_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--asm" in argv:
        print(asm())
        return 0
    build()
    if "--summary" in argv:
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--refuse-wrong" in argv:
        bad = 0
        for name, what in WRONG:
            d = disagreements(name)
            print("%-14s %-50s refused on %2d of %d rows" % (name, what, len(d), len(ROWS)))
            bad += not d
        return 1 if bad else 0
    sys.stdout.write(CJ.header_of("evexkr", "CS", OPS, BYTES, ROWS, PLANT_ROW, "--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
