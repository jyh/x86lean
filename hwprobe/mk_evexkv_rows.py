#!/usr/bin/env python3
"""hwprobe/mk_evexkv_rows.py — D608 set CP (row 320): the 62 corpus forms with a write mask and a VECTOR destination that no probe of their mnemonic had run in
that operand shape, refereed by SILICON alone (x86isa refuses every EVEX encoding, D481 §1). The other 57 of the list write a mask: set CQ (`mk_evexkd_rows.py`). ⭐ And
102 mnemonics' zeroing, which set BW-W had run under a mask that selects every element.

WHY. The census credits a mnemonic under a write mask from set BW-W, which ran each one masked in the shapes its first committed text happened to have: from a register, mostly
at .512 and .128. `vpbroadcastq (%rbx), %ymm1 {%k1}` is credited by `vpbroadcastq %xmm1, %zmm2 {%k6}`. That is a reuse of the mask layer, and these rows read it (D608).

THE METHOD AND THE PROBE are set BW-W's (`evexkw_probe.c`): each row is a PAIR, the form without its mask and the form. From the same seeds the masked destination must be
the select of the processor's OWN unmasked result at the model's mask width (`mk_evexkw_rows.POP`; set CH's for the three embedded roundings), and nothing else may differ. So no
textbook of the instructions is needed. What that leaves to others is the unmasked result itself: every one of the 62 unmasked shapes is run by another set, or by a vector (D608 §1).

THE ROWS, two for each form, on two register banks: ALT (0x5555...) and MIX (bits of both kinds below len/w, and above it). ⛔ MIX is not set BW's HIGH, whose low bits are all
ones at four elements or fewer: there it selects every element, so merge, zero and no mask at all are one answer (this generator's own selftest said so).
⛔ THE 102 (D608 §3). Set BW-W's one `{z}` row of a mnemonic is at its smallest length under HIGH, so for the 102 of its 181 mnemonics with at most four elements there it showed no zeroing and no
width. Those pairs are run again here under MIX, their texts and bytes set BW-W's. Its merge rows, under ALT, show the select, and set BW-L zeroing on four mnemonics.
NOT READ: MXCSR (the three roundings suppress every exception; set CH reads it); the fault a masked-off element does not take (set CA's guard rows).

Usage: mk_evexkv_rows.py [--plant | --plant-op | --asm | --bytes | --summary | --refuse-wrong | --selftest]"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexk_rows as BWL  # noqa: E402  the masks, the select, the P2 edit
import mk_evexkw_rows as KW  # noqa: E402  the population's widths, the CPUID requirement, the writers
from evexk_forms import FORMS, shape_of, to_mask  # noqa: E402

REGS = KW.REGS
MINE = [f for f in FORMS if not to_mask(f[1])]
ROUNDED = {"vmulpd": 64, "vsubpd": 64, "vsubps": 32}        # `{rn-sae}`: their arms enter MXCSR, so they are not in POP; the width is the element's
IMM = {"vinserti64x2": 2, "vinserti32x4": 2, "vpalignr": 5, "vpsraw": 3, "vpshufd": 0x1b, "vpternlogd": 0xca, "vshufps": 0x4e}
# dst, the first source (EVEX.vvvv), the second (ModRM.rm). Below 512 bits a text names a register of 16-31: an unmasked EVEX form at 0-15 alone is set CB's bucket ("no new state"), whose
# population is what no other function runs, and these pairs are not to shrink it.
BANKS = ((18, 17, 19), (2, 1, 3), (2, 17, 19), (3, 18, 1), (17, 19, 2), (18, 1, 19))
HIGH = ((18, 17, 19), (17, 2, 18), (19, 1, 17), (2, 18, 19), (3, 19, 17), (18, 3, 1))
LEN = {"x": ("xmm", 128), "y": ("ymm", 256), "z": ("zmm", 512)}


def text(mn, shape, regs, k):
    """(the unmasked text, the masked one, the destination's length) of one form on three registers."""
    d, a, b = regs
    toks = shape.split(",")
    dst, deco = toks[-1][0], toks[-1][1:]
    vec = [t for t in toks[:-1] if t in LEN]
    two, out = iter([b, a] if len(vec) == 2 else [a] if "m" in toks[:-1] else [b]), []
    for t in toks[:-1]:
        out.append("$%d" % IMM[mn] if t == "i" else "(%rbx)" if t == "m" else {"r32": "%esi", "r64": "%rsi"}[t] if t in ("r32", "r64")
                   else "%%%s%d" % (LEN[t][0], next(two)) if t in LEN else t)
    un = "%s %s, %%%s%d" % (mn, ", ".join(out), LEN[dst][0], d)
    return un, un + deco.replace("{%k}", " {%%k%d}" % k).replace("{z}", " {z}"), LEN[dst][1]


def masks(ln, w):
    """(tag, value): ALT, and MIX: an irregular pattern with both kinds of bit below n = len/w, and above it."""
    n, mix = ln // w, 0xC3A5_96E1_4B78_D26F
    return (("alt", 0x5555_5555_5555_5555), ("mix", mix >> n << n | {2: 0b10, 4: 0b0110}.get(n, mix & ((1 << n) - 1))))


def selects_all(m, n):
    return m & ((1 << n) - 1) == (1 << n) - 1


def width(mn):
    return KW.POP.get(mn) or ROUNDED[mn]


def ops():
    """Set BW-W's tuples: (row name, mnemonic, w, z, k, tag, mask, dst reg, len, unmasked text, masked text, unmasked bytes, the source set that names the CPUID bits)."""
    src, out = KW.sources(), []
    for i, (mn, shape, _n) in enumerate(MINE):
        ch = KW.choose(src[mn])
        f = (ch[0][0] if ch else src[mn][0])[0]
        for j in (0, 1):
            k = 1 + (2 * i + i // 7 + j) % 7
            small = "z" not in shape.split(",")[-1][0]
            regs = (HIGH if small else BANKS)[(i + 3 * j) % 6]
            if small and shape.split(",")[0] == "m" and shape.count(",") == 1:
                regs = ((18, 17, 19), (17, 2, 18))[j]                   # the destination is the one register
            un, ms, ln = text(mn, shape, regs, k)
            tag, m = masks(ln, width(mn))[j]
            z = "{z}" in shape
            name = "kv_%s_%s_%d_k%d_%s_%s" % (mn, re.sub(r"\W+", "_", re.sub(r"\{%k\}|\{z\}", "", shape)).strip("_"), regs[0], k, "z" if z else "m", tag)
            out.append((name, mn, width(mn), z, k, tag, m, regs[0], ln, un, ms, BYTES.get(name + "_u", ""), f + ":" + mn))
    for op in KW.OPS:
        if op[3] and selects_all(op[6], op[8] // op[2]):
            tag, m = masks(op[8], op[2])[1]
            out.append(("kvz" + re.sub("_high$|_z$", "", op[0][1:]) + "_mix",) + op[1:5] + (tag, m) + op[7:])
    return out


try:
    from evexkv_bytes import BYTES  # noqa: E402  GENERATED by `--bytes` (clang); the selftest re-assembles every text
except ImportError:
    BYTES = {}
OPS = ops()
MASKED = {op[0]: BYTES.get(op[0] + "_m", "") for op in OPS}
PLANT_ROW = OPS[0][0]           # the head of the list, derived: its width doubled
PLANT_OP = OPS[0][0] + "_u"
ROWS = []


def build():
    """(op, seeds, kseed, flags)."""
    ROWS.clear()
    for op in OPS:
        rnd = random.Random("row_%s" % op[0])
        seeds = {r: bytes(rnd.getrandbits(8) | (1 if j == 0 else 0) for j in range(64)) for r in REGS}
        kseed = [rnd.getrandbits(64) for _ in range(8)]
        kseed[op[4]] = op[6]
        ROWS.append((op, seeds, kseed, 0x8d5 if rnd.getrandbits(1) else 0))


WRONG = [("w1-width", "the select at twice the width (32 for a quadword)"), ("w2-zero-as-merge", "{z} read as merge"), ("merge-as-zero", "merge read as {z}"),
         ("w3-high-bits", "the mask's bits at and above len/w read, bits 511:len kept"), ("w4-no-select", "the mask ignored"), ("complement", "the mask's complement")]


def applies(op, defect):
    """Under `{z}` a bit above the length selects a zero or leaves one, so reading those bits is no wrong answer there."""
    return op[3] if defect == "w2-zero-as-merge" else not op[3] if defect == "merge-as-zero" else op[8] < 512 and not op[3] if defect == "w3-high-bits" else True


def missed(defect):
    """The rows on which a wrong select would give the right answer, for an unmasked result that differs from the old value in every byte."""
    out = []
    for op, seeds, _k, _f in ROWS:
        old = seeds[op[7]]
        new = bytes(b ^ 0x5a for b in old[:op[8] // 8]) + bytes(64 - op[8] // 8)
        w, z, m, ln = op[2], op[3], op[6], op[8]
        right = BWL.select(old, new, m, ln, w, z)
        wrong = (BWL.select(old, new, m, ln, w, True) if defect == "merge-as-zero" else BWL.select(old, new, ~m & ((1 << 64) - 1), ln, w, z) if defect == "complement"
                 else BWL.select(old, new, m, ln, w, z, defect))
        if applies(op, defect) and wrong == right:
            out.append(op[0])
    return out


def asm():
    return KW.asm_of(["/* hwprobe/evexkv_ops.S — D608 set CP: the corpus's masked forms with a vector destination that no probe had run in their shape, each unmasked",
                      "   and masked, in set BW's frame (evexkw_probe.c). GENERATED by `mk_evexkv_rows.py --asm`; its selftest refuses a committed copy that differs,",
                      "   and the probe refuses the run unless each function's bytes are the declared ones. */"], OPS, MASKED)


def bytes_module():
    import oracle_availability as OA
    want = [(op[0] + s, t) for op in OPS for s, t in (("_u", op[9]), ("_m", op[10]))]
    got = OA.encode_forms([t for _n, t in want])
    bad = [(n, got[t]) for n, t in want if not re.fullmatch("[0-9a-f]+", got[t])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    return ('"""hwprobe/evexkv_bytes.py — GENERATED by `mk_evexkv_rows.py --bytes` (clang, one unit per text). Do not edit."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (n, got[t]) for n, t in want) + "}\n")


def selftest():
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)
    build()
    new, again = OPS[:2 * len(MINE)], OPS[2 * len(MINE):]
    say(len(MINE) == 62 and len(FORMS) == 119 and len({op[0] for op in OPS}) == len(ROWS) == len(OPS), "two rows for each of the list's %d forms with a vector destination, and %d read again, every name its own" % (
        len(MINE), len(again)))
    blind = {op[1] for op in KW.OPS if op[3] and selects_all(op[6], op[8] // op[2])}
    say(len(again) == 102 and {op[1] for op in again} == blind and all(op[3] for op in again) and all((op[9], op[10], op[11], MASKED[op[0]]) in {(x[9], x[10], x[11], KW.BYTES[x[0]]) for x in KW.OPS} for op in again),
        "the %d are set BW-W's `{z}` rows whose mask selects every element, their texts and bytes its own" % len(again))
    say(not any(selects_all(op[6], op[8] // op[2]) or op[6] & ((1 << op[8] // op[2]) - 1) == 0 for op in OPS), "no row's mask selects every element, or none")
    low = [op[0] for op in new if op[8] < 512 and all(int(r) < 16 for r in re.findall(r"mm(\d+)", op[9]))]
    say(not low, "below 512 bits every text of the list names a register of 16-31, so set CB's bucket is as it was%s" % (", not: %s" % low[:3] if low else ""))
    say([shape_of(op[10]) for op in new] == [(mn, sh) for mn, sh, _n in MINE for _j in (0, 1)], "each masked text has its form's mnemonic and shape")
    say([shape_of(op[9])[1] for op in new] == [re.sub(r"\{%k\}|\{z\}", "", sh) for _m, sh, _n in MINE for _j in (0, 1)], "and its unmasked one the same shape without the mask")
    say({op[4] for op in OPS} == set(range(1, 8)) and all(r[2][r[0][4]] == r[0][6] for r in ROWS), "k1-k7 are each a write mask, seeded with the row's")
    say({op[7] >= 16 for op in OPS} == {False, True} and all(new[i][7] != new[i + 1][7] and new[i][5] != new[i + 1][5] for i in range(0, len(new), 2)),
        "a form's two rows have different masks and different destinations, and both register halves are written")
    for name, what in WRONG:
        n = sum(applies(op, name) for op in OPS)
        bad = missed(name)
        say(n and not bad, "%s (%s) would be red on each of the %d rows it applies to%s" % (name, what, n, ", blind: %s" % bad[:3] if bad else ""))
    say(BYTES and all(BWL.evex_masked(op[11], op[4], op[3]) == MASKED[op[0]] for op in OPS), "the masked bytes are the unmasked ones with EVEX P2's z and aaa set, on all %d" % len(OPS))
    p2 = {op[0]: bytes.fromhex(op[11])[3] >> 4 & 7 for op in new if op[11]}       # L'L and b; an extract of the rows read again has its source's length there
    say(len(p2) == len(new) and all(p2[op[0]] == (1 if "{rn-sae}" in op[9] else 2 * {128: 0, 256: 1, 512: 2}[op[8]]) for op in new),
        "EVEX.L'L is the destination's length and EVEX.b clear; on the three roundings L'L is RC 00 beside EVEX.b")
    got = OA.encode_forms([t for op in OPS for t in (op[9], op[10])])
    say(BYTES and all(got[op[9]] == op[11] and got[op[10]] == MASKED[op[0]] for op in OPS), "the declared bytes equal clang's for all %d texts" % (2 * len(OPS)))
    rq = {op[1]: KW.requires(op[12].split(":")[0]) for op in OPS}
    say(all(rq[m][1] & 2 for m in ("vpermb", "vpmultishiftqb")) and all(rb & KW.AT_EBX7 == KW.AT_EBX7 for rb, _rc in rq.values()) and rq["vpbroadcastq"][1] == 0,
        "VBMI's CPUID bit is asked for VPERMB and VPMULTISHIFTQB, and none beyond set AT's four for VPBROADCASTQ")
    h0, hp, ho = (header(*x).split("\n")[1:] for x in ((), (True,), (False, True)))
    say([sum(a != b for a, b in zip(h0, x)) for x in (hp, ho)] == [1, 1] and '"%s"' % PLANT_ROW in next(b for a, b in zip(h0, hp) if a != b), "each plant changes one line: %s's width, %s's bytes" % (PLANT_ROW, PLANT_OP))
    try:
        committed = open(os.path.join(HERE, "evexkv_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = ""
    say(committed == asm() + "\n", "the committed evexkv_ops.S equals `--asm`")
    yml = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    say("DIFF %s " % PLANT_ROW in yml and "mk_evexkv_rows.py --refuse-wrong" in yml and "^REFUSED %s:" % PLANT_OP in yml and "evexkv_build" in yml,
        "hwprobe.yml runs set CP: the plant named, the wrong models refused, the op plant named")
    print("✅ mk_evexkv_rows selftest" if ok else "⛔ mk_evexkv_rows selftest FAILED")
    return 0 if ok else 1


def header(plant=False, plant_op=False):
    return KW.header_of("evexkv", OPS, ROWS, MASKED, PLANT_ROW, plant, plant_op)


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--bytes" in argv:
        sys.stdout.write(bytes_module())
        return 0
    if "--asm" in argv:
        print(asm())
        return 0
    build()
    if "--summary" in argv:
        print("rows %d functions %d" % (len(ROWS), 2 * len(OPS)))
        return 0
    if "--refuse-wrong" in argv:
        bad = 0
        for name, what in WRONG:
            n, m = sum(applies(op, name) for op in OPS), missed(name)
            print("%-18s %-62s refused on %3d of the %d rows it applies to" % (name, what, n - len(m), n))
            bad += bool(m) or not n
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
