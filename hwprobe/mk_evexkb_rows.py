#!/usr/bin/env python3
"""hwprobe/mk_evexkb_rows.py — D592 set CJ (row 301): an EMBEDDED BROADCAST `{1toN}` in an integer COMPARE INTO A MASK and in a BLEND SELECTED BY
ONE, refereed by SILICON alone (x86isa refuses every EVEX encoding, D481 §1). The probe is set CE's (`evexkf_probe.c` with -DKF_ZOUT): k0-k7,
MXCSR and the six ZMM registers in and out, RBX at the row's offset, the operand's bytes seeded per row.

THE FUNCTIONS: every mnemonic the census credits from `kcmpTable` at a doubleword or quadword element (VPCMP[U]D/Q's eight predicates, the named eq
and gt, VPTESTM and VPTESTNM) and `kselTable`'s four such blends (VPBLENDMD/Q, VBLENDMPS/PD), each at the three lengths, with and without a write mask.

THE ROWS, three for each function: the element at the address with its top bit clear (`lo`, offset 0), set (`hi`, offset 72, no vector's alignment)
and random across a cache line (`x`, offset 62). 64 bytes are seeded there; those after the element are random, so a full-width read differs. SRC1's
elements are built against the ONE element by set BX's rotating cases (`mk_kcmp_rows.against`).

EVERY ROW IS DERIVED TWICE and `build` refuses a row the two disagree on. THE TEXTBOOK (below) is the SDM's loop with `SRC2[31:0]` or `SRC2[63:0]` in place
of `SRC2[i+w-1:i]` (VPCMPD/VPCMPUD, VPCMPQ/VPCMPUQ, VPTESTMD/Q, VPBLENDMD/Q: `IF (EVEX.b = 1) AND (SRC2 *is memory*)`). THE RULE is sets BX's and BY's own
textbook on the REGISTER form, the element replicated over a register the function does not name; silicon has read both of those.

NOT READ: a byte or word form with EVEX.b (#UD; clang assembles none); `vcmpp[sd]` and `vfpclassp[sd]` with a broadcast (no demand; the model halts, named).

Usage: mk_evexkb_rows.py [--plant | --plant-op | --asm | --bytes | --summary | --refuse-wrong | --selftest]"""
import os
import random
import sys
from collections import namedtuple

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexkf_rows as CE  # noqa: E402  the frame and its offsets
import mk_kcmp_rows as BX  # noqa: E402
import mk_ksel_rows as BY  # noqa: E402

MID, REGS, q = CE.MID, CE.REGS, CE.q
M64 = (1 << 64) - 1
DEMAND = {"vptestmd": 5, "vpcmpnleud": 2, "vpcmpnled": 1, "vpblendmd": 1}
L = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
OFFS = (("lo", 0), ("hi", 72), ("x", 62))
PAIRS = ((17, 18), (1, 2), (18, 3), (2, 19), (19, 1), (3, 17))      # (src1 = EVEX.vvvv, a blend's dst = ModRM.reg), rotating

# fam pcmp, named, ptestm, ptestnm or blend; d a k register (a compare) or a ZMM register (a blend); a the first source; k the write mask, 0 none
Op = namedtuple("Op", "fn fam mn pred u w ln d a k z asm")


def forms():
    """(fam, mnemonic, predicate, unsigned, width): the mnemonics of the credit, spelled by set BX's and BY's own functions."""
    out = [("pcmp", BX.mnemonic("pcmp", p, u, w), p, u, w) for w in (32, 64) for u in (False, True) for p in range(8)]
    out += [("named", BX.mnemonic("named", p, False, w), p, False, w) for w in (32, 64) for p in ("eq", "gt")]
    out += [(f, BX.mnemonic(f, None, False, w), None, False, w) for w in (32, 64) for f in ("ptestm", "ptestnm")]
    return out + [("blend", mn, None, False, w) for mn, w, _k in BY.BLENDS if w >= 32]


def ops():
    out = []

    def add(fam, mn, pred, u, w, ln, masked, z, alias=False):
        i = len(out)
        c, reg = L[ln]
        a, d = PAIRS[(i + i // 6) % 6]
        k = 1 + (i + i // 7) % 7 if masked else 0
        if fam != "blend":
            d = k if alias else next(x for x in (1 + (i + j) % 7 for j in range(3, 7)) if x != k)
        elif alias:
            d = a
        src = "(%%rbx){1to%d}, %%%s%d" % (ln // w, reg, a)
        dst = "%%k%d" % d if fam != "blend" else "%%%s%d" % (reg, d)
        mask = (" {%%k%d}" % k if k else "") + (" {z}" if z else "")
        spell = "vpcmp%s%s $%d, " % ("u" if u else "", BX.SZ[w], pred) if fam == "pcmp" else mn + " "
        fn = "kb_%s%s_%s_%d_%d_%s%s" % ("i_" if fam == "pcmp" else "", mn, c, d, a, "k%d" % k if k else "n", "z" if z else "")
        out.append(Op(fn, fam, mn, pred, u, w, ln, d, a, k, z, "%s%s, %s%s" % (spell, src, dst, mask)))
    for j, f in enumerate(forms()):
        if f[0] == "blend":
            for ln, m, z in ((512, 1, 0), (512, 1, 1), (512, 0, 0), (256, 1, 0), (256, 1, 1), (128, 1, 0), (128, 1, 1), (128, 0, 0)):
                add(*f, ln, m, z)
        else:
            for n, ln in enumerate((512, 256, 128)):
                add(*f, ln, (j + n) % 2, 0)
    add("pcmp", "vpcmpnleud", 6, True, 32, 512, 1, 0, alias=True)       # the write mask is the destination
    add("ptestm", "vptestmd", None, False, 32, 256, 1, 0, alias=True)
    add("blend", "vpblendmd", None, False, 32, 128, 1, 0, alias=True)   # the destination is the first source
    return out


OPS = ops()
PLANT_ROW = next(o.fn for o in OPS if o.mn == "vptestmd" and o.ln == 256) + "_hi"       # derived, never typed
try:
    from evexkb_bytes import BYTES  # noqa: E402  GENERATED by `--bytes` (clang); the selftest re-assembles every form
except ImportError:
    BYTES = {}
ROWS = []       # (name, op, off, seeds, kseed, f, mem, want = (the six registers', the eight k registers'))


def kdst(op):
    return op.fam in ("pcmp", "named", "ptestm", "ptestnm")


# ── THE TEXTBOOK AND THE RULE ────────────────────────────────────────────────────────────────────────────────────────
def textbook(op, seeds, kseed, mem, off, defect=None):
    """The SDM's loop with the one element of `mem` at every i. `defect` names a wrong model."""
    w, n = op.w, op.ln // op.w
    v = int.from_bytes(mem, "little")
    e = (1 << w) - 1
    b = [v & e] * n
    if defect == "no-bcast":
        b = [v >> (w * i) & e for i in range(n)]
    if defect == "half-element":
        h = v & ((1 << w // 2) - 1)
        b = [h << w // 2 | h] * n
    if defect == "double-element":
        b = [v >> (w * (i % 2)) & e for i in range(n)]
    if defect == "aligned":         # the bytes before RBX's element are the buffer's, not the row's: any other element will do
        back = off % (op.ln // 8)
        b = [int.from_bytes(CE.REF[MID + off - back:MID + off - back + w // 8], "little")] * n if back else b
    src1 = int.from_bytes(seeds[op.a], "little")
    a = [src1 >> (w * i) & e for i in range(n)]
    if defect == "swapped":
        a, b = b, a
    m = M64 if op.k == 0 or defect == "no-mask" else kseed[op.k]
    out, ks = dict(seeds), list(kseed)
    if op.fam == "blend":
        old = int.from_bytes(seeds[op.d], "little")
        res = 0
        for i in range(n):
            on = (m >> i & 1) ^ (defect == "reversed")
            keep = old >> (w * i) & e if defect == "old-is-dest" else 0 if op.z and defect != "zero-as-merge" else a[i]
            res |= (b[i] if on else keep) << (w * i)
        if defect == "keep-upper":
            res |= old >> op.ln << op.ln
        out[op.d] = res.to_bytes(64, "little")
        return out, ks
    u = op.u ^ (defect == "sign")
    sgn = (lambda x: x) if u else (lambda x: x - (1 << w) if x >> (w - 1) else x)
    p = op.pred
    if defect == "imm-off" and op.fam == "pcmp":
        p = (p + 1) % 8
    res = kseed[op.d] >> n << n if defect == "high-kept" else 0
    for i in range(n):
        x, y = sgn(a[i]), sgn(b[i])
        if op.fam == "named":
            bit = x > y if p == "gt" else x == y
        elif op.fam == "pcmp":
            bit = (x == y, x < y, x <= y, False, x != y, x >= y, x > y, True)[p]
        else:
            bit = (a[i] & b[i] != 0) != (op.fam == "ptestnm" and defect != "testnm-as-testm")
        if m >> i & 1:
            res |= int(bit) << i
        elif defect == "masked-kept":
            res |= kseed[op.d] & 1 << i
    ks[op.d] = res
    return out, ks


def rule(op, seeds, kseed, mem):
    """Set BX's or BY's textbook on the REGISTER form: the element replicated over 512 bits in a register the function does not name."""
    r = next(x for x in REGS if x not in (op.a, op.d if op.fam == "blend" else None))
    regs = dict(seeds)
    regs[r] = (mem[:op.w // 8] * 64)[:64]
    out, ks = dict(seeds), list(kseed)
    if op.fam == "blend":
        out[op.d] = BY.textbook((op.fn, "blend", op.mn, op.w, op.ln, op.d, op.a, r, None, op.k, op.z, ""), regs, kseed)
    else:
        ks[op.d] = BX.textbook((op.fn, op.fam, op.pred, op.u, op.w, op.ln, op.d, op.a, r, op.k, ""), regs, kseed)
    return out, ks


WRONG = [("no-bcast", "no broadcast: a full vector read"), ("half-element", "the element at half its width, twice"),
         ("double-element", "the element at double its width"), ("aligned", "the address rounded down to the vector length"),
         ("sign", "signed and unsigned swapped"), ("swapped", "the two sources swapped"), ("no-mask", "the write mask ignored"),
         ("masked-kept", "a masked-off bit of the destination kept"), ("high-kept", "the destination's bits at and above len/w kept"),
         ("imm-off", "the predicate read one off"), ("testnm-as-testm", "VPTESTNM read as VPTESTM"), ("reversed", "a blend's select reversed"),
         ("zero-as-merge", "{z} read as merge"), ("old-is-dest", "a blend's kept element taken from the destination"),
         ("keep-upper", "a blend's bits 511:len kept")]


def build():
    ROWS.clear()
    for i, op in enumerate(OPS):
        n = op.ln // op.w
        full = (1 << n) - 1
        for j, (tag, off) in enumerate(OFFS):
            rnd = random.Random("row_%s_%s" % (op.fn, tag))
            mem = bytearray(rnd.getrandbits(8) for _ in range(64))
            top = op.w // 8 - 1
            if tag != "x":
                mem[top] = mem[top] & 0x7f | (0x80 if tag == "hi" else 0)
            seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
            b = int.from_bytes(mem[:op.w // 8], "little")
            for e in range(n):
                got = BX.against(b, op.w, (e + i + j) % 6, rnd)
                if got is not None:
                    seeds[op.a] = BX.put(seeds[op.a], op.w, e, got)
            kseed = [rnd.getrandbits(64) for _ in range(8)]
            if op.fam != "blend":
                kseed[op.d] = M64
            if op.k:
                m = rnd.getrandbits(64)
                while m & full in (0, full) or m >> n in (0, (1 << (64 - n)) - 1):
                    m = rnd.getrandbits(64)
                kseed[op.k] = m
            f = 0x8d5 if rnd.getrandbits(1) else 0
            want = textbook(op, seeds, kseed, bytes(mem), off)
            if want != rule(op, seeds, kseed, bytes(mem)):
                raise SystemExit("⛔ the two derivations disagree on %s_%s" % (op.fn, tag))
            ROWS.append(("%s_%s" % (op.fn, tag), op, off, seeds, kseed, f, bytes(mem), want))


def disagreements(defect):
    return [r[0] for r in ROWS if textbook(r[1], r[3], r[4], r[6], r[2], defect) != r[7]]


def asm_of(stem, what, ops_, bytes_):
    """The `.S` text of a set in this frame (set CK's generator calls it too): `what` is the header's first words."""
    out = ["/* hwprobe/%s_ops.S — %s, in set CE's frame" % (stem, what),
           "   (evexkf_probe.c, built with -DKF_ZOUT). GENERATED by `mk_%s_rows.py --asm`; its selftest refuses a committed copy that differs," % stem,
           "   and the probe refuses the run unless each function's bytes are the declared ones. */", "", CE.frame()]
    for op in ops_:
        bs = bytes_.get(op.fn, "")
        out += ["FN(%s)" % op.fn, "        PRE", "AT(%s_at)" % op.fn,
                "        %-56s/* %s */" % (op.asm, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def asm():
    return asm_of("evexkb", "D592 set CJ: an embedded broadcast in a compare into a mask and in a blend selected by one", OPS, BYTES)


def header_of(stem, letters, ops_, bytes_, rows, plant_row, plant, plant_op):
    """The rows header of a set in this frame. An op whose destination is a k register has `kdst` true; the plant flips bit 0 of its
    destination. `want` is (registers, k registers), and (MXCSR before, MXCSR after) too in a set that moves it (set CL)."""
    out = ["/* GENERATED by hwprobe/mk_%s_rows.py%s. Do not edit. */" % (stem, "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on)),
        "#if defined KF_ECX7 || !defined KF_ZOUT", '#error "set %s rows expect registers and name no CPUID bit: -DKF_ZOUT alone"' % letters, "#endif"]
    for op in ops_:
        out += ["void %s(struct kfio *, unsigned char *);" % op.fn, "extern const unsigned char %s_at[];" % op.fn]
    ks = lambda v: ", ".join("0x%016xULL" % x for x in v)  # noqa: E731
    out.append("static const struct kfrow KFROWS[] = {")
    for name, op, off, seeds, kseed, f, mem, want in rows:
        kw, wz = list(want[1]), {r: bytearray(want[0][r]) for r in REGS}
        mx = want[2] if len(want) > 2 else (0x1f80, 0x1f80)
        d = op.d if kdst(op) else op.k
        if plant and name == plant_row:
            if kdst(op):
                kw[op.d] ^= 1
            else:
                wz[op.d][0] ^= 1
        out.append('  {"%s", %s, 0x%03x, %d, 0x%04x, 0x%04x, {%s}, {%s}, {%s}, %d, 64, {%s}, {%s}, %d},' % (
            name, op.fn, f, d, *mx, q(b"".join(seeds[r] for r in REGS)), ks(kseed), ks(kw), MID + off, q(mem), q(b"".join(bytes(wz[r]) for r in REGS)), off))
    out += ["};", "static const struct kzop KZOPS[] = {"]
    for i, op in enumerate(ops_):
        bb = bytearray.fromhex(bytes_[op.fn])
        if plant_op and i == 0:
            bb[-1] ^= 1
        out.append('  {"%s", %s_at, %d, {%s}},' % (op.fn, op.fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    return "\n".join(out + ["};"]) + "\n"


def header(plant=False, plant_op=False):
    return header_of("evexkb", "CJ", OPS, BYTES, ROWS, PLANT_ROW, plant, plant_op)


def bytes_module():
    import oracle_availability as OA
    got = OA.encode_forms([op.asm for op in OPS])
    bad = [op.fn for op in OPS if not all(c in "0123456789abcdef" for c in got[op.asm])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    return ('"""hwprobe/evexkb_bytes.py — GENERATED by `mk_evexkb_rows.py --bytes` (clang, one unit per form). Do not edit."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op.fn, got[op.asm]) for op in OPS) + "}\n")


def encoding_ok(op, b):
    """Read off the bytes against the row, the second origin: EVEX.b, z, L'L, aaa and W, the opcode (sets BX's and BY's SDM tables) and the imm8."""
    if b[0] != 0x62:
        return False
    p1, p2, opc = b[2], b[3], b[4]
    want = {"pcmp": lambda: BX.OPC[op.w, op.u], "named": lambda: {("eq", 32): 0x76, ("gt", 32): 0x66, ("eq", 64): 0x29, ("gt", 64): 0x37}[op.pred, op.w],
            "ptestm": lambda: 0x27, "ptestnm": lambda: 0x27, "blend": lambda: BY.OPC[op.mn][0]}[op.fam]()
    return (p2 >> 4 & 1 == 1 and p2 >> 7 == int(op.z) and p2 >> 5 & 3 == {128: 0, 256: 1, 512: 2}[op.ln] and p2 & 7 == op.k
            and p1 >> 7 == (op.w == 64) and p1 & 3 == (2 if op.fam == "ptestnm" else 1) and opc == want
            and (op.fam != "pcmp" or b[-1] == op.pred))


def selftest():
    import demand_census as DC
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)
    build()
    cmp_, bl = [o for o in OPS if o.fam != "blend"], [o for o in OPS if o.fam == "blend"]
    say(len({r[0] for r in ROWS}) == len(ROWS) and len({o.fn for o in OPS}) == len(OPS), "%d rows, %d functions (%d compares and tests, %d blends), "
        "every name its own; every row derived twice, equal" % (len(ROWS), len(OPS), len(cmp_), len(bl)))
    table = {m for m in DC.evex_attr_mnemonics("kcmpTable", "D573") if m[-1] in "dq" and not m.startswith("vpmov")}
    sel = {m for m in DC.ksel_mnemonics() if "blendm" in m and m[-1] not in "bw"}
    say({o.mn for o in cmp_} == table and {o.mn for o in bl} == sel, "every doubleword and quadword row of kcmpTable (%d) and every such blend of "
        "kselTable (%d), and no other" % (len(table), len(sel)))
    say(sum(DEMAND.values()) == 9 and set(DEMAND) <= table | sel, "the demand is D592's 9, each mnemonic read")
    say(all({o.ln for o in OPS if o.mn == m} == {128, 256, 512} and {bool(o.k) for o in OPS if o.mn == m} == {False, True} for m in table | sel),
        "every mnemonic at the three lengths, with and without a write mask")
    say(all({(o.ln, o.z) for o in bl if o.mn == m and o.k} >= {(n, z) for n in (128, 256, 512) for z in (0, 1)} for m in sel),
        "every blend merges and zeroes at the three lengths")
    say({o.k for o in OPS} == set(range(8)) and {o.d for o in cmp_} == set(range(1, 8)) and {o.a for o in OPS} == set(REGS),
        "k1-k7 each a write mask and a destination; each of the six registers a first source")
    say(any(o.k and o.k == o.d for o in cmp_) and any(o.a == o.d for o in bl), "a compare whose write mask is its destination; a blend whose destination is its source")
    tops = {m: {r[6][r[1].w // 8 - 1] >> 7 for r in ROWS if r[1].mn == m} for m in table | sel}
    say(all(v == {0, 1} for v in tops.values()), "every mnemonic reads an element with its top bit clear and one with it set")
    say(all(r[3][x] == r[7][0][x] for r in ROWS for x in REGS if r[1].fam != "blend" or x != r[1].d)
        and all(r[4][x] == r[7][1][x] for r in ROWS for x in range(8) if r[1].fam == "blend" or x != r[1].d), "no row writes a register but its destination")
    for name, what in WRONG:
        d = disagreements(name)
        say(d, "%s (%s) disagrees on %d of %d rows, first %s" % (name, what, len(d), len(ROWS), d[0] if d else "-"))
    const = {m for m in table if "false" in m or "true" in m}
    for name in ("no-bcast", "double-element", "half-element", "aligned"):
        d = set(disagreements(name))
        blind = sorted(m for m in (table | sel) - const if not any(r[0] in d for r in ROWS if r[1].mn == m))
        say(not blind, "%s is red on a row of EVERY mnemonic that reads its sources (%d; false and true read none)%s" % (
            name, len((table | sel) - const), ", blind: %s" % blind if blind else ""))
    say(PLANT_ROW in {r[0] for r in ROWS}, "the plant row exists")
    got = OA.encode_forms([op.asm for op in OPS])
    say(len(BYTES) == len(OPS) and all(got[op.asm] == BYTES.get(op.fn) for op in OPS), "the declared bytes equal clang's for all %d functions" % len(OPS))
    say(BYTES and all(encoding_ok(op, bytes.fromhex(BYTES[op.fn])) for op in OPS), "EVEX.b, z, L'L, aaa, W, pp, the opcode and the imm8 read off the bytes are the row's")
    try:
        committed = open(os.path.join(HERE, "evexkb_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = ""
    say(committed == asm() + "\n", "the committed evexkb_ops.S equals `--asm`")
    yml = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    say("DIFF %s " % PLANT_ROW in yml and "mk_evexkb_rows.py --refuse-wrong" in yml and "^REFUSED %s:" % OPS[0].fn in yml and "evexkb_build" in yml,
        "hwprobe.yml runs set CJ: the plant named, the wrong models refused, the op plant named")
    print("✅ mk_evexkb_rows selftest" if ok else "⛔ mk_evexkb_rows selftest FAILED")
    return 0 if ok else 1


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
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--refuse-wrong" in argv:
        bad = 0
        for name, what in WRONG:
            d = disagreements(name)
            print("%-16s %-52s refused on %3d of %d rows; first %s" % (name, what, len(d), len(ROWS), d[0] if d else "-"))
            bad += not d
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
