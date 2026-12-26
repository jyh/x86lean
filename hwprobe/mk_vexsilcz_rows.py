#!/usr/bin/env python3
"""hwprobe/mk_vexsilcz_rows.py — set CZ, second half (row 603): sharper rows for each VEX and legacy form of PACKSSWB, PACKUSWB,
PACKSSDW, PACKUSDW and PMULHRSW whose older rows let a wrong rule through, in D361's frame (`vexsile_probe.c`, YMM1 = SRC1, YMM2 or
[RBX] = SRC2, YMM3 = DEST; at legacy the first source is DEST). No new form. The model has 28 such forms (VPACKUSDW has no VEX memory
form in it); the older rows of the four in `HELD` refuse every wrong rule of the list together, so those have no row here.

WHY. The first half's reason (`mk_evexkq_rows.py`), asked here too: PACKSSWB wrong at exactly +127 passed all its rows at xmm and ymm,
and so did a rounding constant one too high in PMULHRSW. The operands, the wrong rules and the first derivation are the first half's;
YMM.256 takes the lane and the lane turned by one place. The wrong rules of the FRAME are here (`FRAME`): what becomes of the upper half
of YMM3, and which address the memory operand is read from. A VEX memory operand stands at an odd offset, a legacy one at 16.

EVERY ROW IS DERIVED TWICE and `build()` refuses a disagreement: by the first half's `rule` (SDM Vol. 2B) and by set AV's own textbook,
which knows only registers of 64 bytes and gives the low 16 or 32. THE BYTES are written from the SDM's prefix rule and asked of clang.

Usage: mk_vexsilcz_rows.py [--plant | --plant-op | --plant-hi | --asm | --summary | --refuse-wrong | --open | --anchors | --check | --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexkq_rows as KQ  # noqa: E402  the first half: the lanes, the wrong rules, derivation 1
import mk_evexky_rows as CY  # noqa: E402  set AV's textbook as `sealed`

M64, M128 = (1 << 64) - 1, (1 << 128) - 1
MX = 0x1f80
OPC = {"packsswb": ("", "63"), "packuswb": ("", "67"), "packssdw": ("", "6b"), "packusdw": ("38", "2b"), "pmulhrsw": ("38", "0b")}   # (the map after 0F, the opcode)
OFF = {"vex": 13, "legacy": 16}
HELD = {(False, m, 256, s) for m in ("packuswb", "packssdw") for s in "rm"}
FRAME = {"vex": ("upper-half-kept",), "legacy": ("upper-half-zeroed",)}   # asked of the forms of 128 bits
ROWS = []


def enc(leg, mn, ln, sh):
    """The instruction's bytes: 66 0F [38] op at legacy; VEX.66.0F as C5 and VEX.66.0F38.W0 as C4 E2, vvvv̄ = 1110, L in bit 2; ModRM
    reg 3 with rm 2 or [RBX]."""
    mp, opc = OPC[mn]
    rm = "da" if sh == "r" else "1b"
    if leg:
        return "660f" + mp + opc + rm
    lo = 0x71 | (4 if ln == 256 else 0)
    return ("c4e2%02x" % lo if mp else "c5%02x" % (0x80 | lo)) + opc + rm


FORMS = [(leg, mn, ln, sh) for leg in (False, True) for mn in OPC for ln in ((128,) if leg else (128, 256)) for sh in "rm"
         if leg or (mn, sh) != ("packusdw", "m")]                 # the model's


def ops():
    """(function, legacy, mnemonic without its v, length, shape, bytes, asm text)."""
    res = []
    for leg, mn, ln, sh in FORMS:
        if (leg, mn, ln, sh) not in HELD:
            v, r = "" if leg else "v", "%xmm" if ln == 128 else "%ymm"
            b = "(%rbx)" if sh == "m" else r + "2"
            asm = "%s %s, %%xmm3" % (mn, b) if leg else "v%s %s, %s1, %s3" % (mn, b, r, r)
            res.append(("cz_%s%s%d_%s" % (v, mn, ln, sh), leg, mn, ln, sh, enc(leg, mn, ln, sh), asm))
    return res


OPS = ops()
PLANT_ROW = "vpacksswb256_r_cz0"      # --plant: bit 128 of its expectation
PLANT_HI = "vpacksswb128_r_cz0"       # --plant-hi: its expectation keeps YMM3's upper half


def num(b):
    return int.from_bytes(b, "little")


def want(leg, mn, ln, a, b, y3, fault=None):
    """YMM3 after the instruction, by derivation 1; `fault` is a wrong rule of the first half or of FRAME."""
    lo = num(KQ.rule("v" + mn, a, b, fault))
    keep = leg
    if fault in ("upper-half-kept", "upper-half-zeroed"):
        keep = fault == "upper-half-kept"
    return lo | (y3 >> 128 << 128) if keep and ln == 128 else lo


def textbook(leg, mn, ln, a, b, y3):
    """The same from set AV's textbook of the EVEX twin, its operands in the low bytes of registers that are otherwise ones."""
    op = next(o for o in KQ.OPS if (o.mn, o.ln, o.sh) == ("v" + mn, ln, "r"))
    seeds = {r: b"\xff" * 64 for r in CY.REGS}
    seeds[op.a], seeds[op.b] = a + b"\xff" * (64 - len(a)), b + b"\xff" * (64 - len(b))
    got = CY.sealed(op, seeds, b"\xff" * 64)[:ln // 8]
    return num(got + (y3.to_bytes(32, "little")[16:] if leg else bytes(32 - len(got))))


def build():
    """(name, function, op, y1, y2, y3, flags, RAX, the buffer, the offset, YMM3 after, the first source's bytes, the second's)."""
    ROWS.clear()
    for op, k in ((op, k) for op in OPS for k in range(len(KQ.LANES["v" + op[2]]))):
        fn, leg, mn, ln, sh = op[:5]
        name = "%s_cz%d" % (fn[3:], k)
        rnd = random.Random("set CZ x_" + name)
        y1, y2, y3 = (rnd.getrandbits(256) | 1 | 1 << 128 for _ in range(3))
        rax, mem = rnd.getrandbits(64) | 1 << 63, rnd.getrandbits(512)
        nb = ln // 8
        a, b = (s[:nb] for s in KQ.sources("v" + mn, k))
        if leg:
            y3 = (y3 >> 128 << 128) | num(a)
        else:
            y1 = num(a) | (y1 >> 8 * nb << 8 * nb)
        off = 0
        if sh == "m":
            off = OFF["legacy" if leg else "vex"]
            mem = (mem & ~(((1 << 8 * nb) - 1) << 8 * off)) | num(b) << 8 * off
        else:
            y2 = num(b) | (y2 >> 8 * nb << 8 * nb)
        w3 = want(leg, mn, ln, a, b, y3)
        if w3 != textbook(leg, mn, ln, a, b, y3):
            raise SystemExit("⛔ mk_vexsilcz_rows: the two derivations disagree on %s" % name)
        ROWS.append((name, fn, op, y1, y2, y3, 0x8d5 if len(ROWS) % 2 else 0, rax, mem, off, w3, a, b))


def refuse_wrong(without=None):
    """(questions asked, those that no row of the form answers): the first half's list, in each lane of 16 bytes by itself, and the wrong rules
    of the frame; `without` one row."""
    n, bad = 0, []
    for op in OPS:
        fn, leg, mn, ln, sh = op[:5]
        rows = [r for r in ROWS if r[2] is op and r[0] != without]
        k, left = KQ.let_through("v" + mn, [r[11:13] for r in rows])
        ask = [(f, [want(leg, mn, ln, r[11], r[12], r[5], f) for r in rows]) for f in (FRAME["legacy" if leg else "vex"] if ln == 128 else ())]
        off = OFF["legacy" if leg else "vex"]
        for o in sorted({off & ~15, off & ~31} - {off}) if sh == "m" else ():   # the operand read from the start of its line of 16 or of 32 bytes
            ask.append(("read at %d" % o, [want(leg, mn, ln, r[11], (r[8] >> 8 * o & (1 << ln) - 1).to_bytes(ln // 8, "little"), r[5]) for r in rows]))
        n, bad = n + k + len(ask), bad + [(fn,) + x for x in left] + [(fn, f) for f, got in ask if got == [r[10] for r in rows]]
    return n, bad


def older_rows():
    """((legacy, mnemonic, length, shape), the first source's bytes, the second's) of each older silicon row of these forms."""
    import mk_simda_rows as SA
    import mk_vexsil_rows as V
    import mk_vexsilac_rows as VAC
    import mk_vexsilb_rows as VB
    import mk_vexsilc_rows as VC
    import mk_vexsile_rows as VE
    import mk_vexsilt_rows as VT
    res = []

    def add(leg, mn, ln, sh, a, b):
        if mn in OPC:
            res.append(((leg, mn, ln, sh), (a & (1 << ln) - 1).to_bytes(ln // 8, "little"), (b & (1 << ln) - 1).to_bytes(ln // 8, "little")))
    for m in (V, VB):                                             # registers alone
        got = m.build() or m.ROWS
        for r in got:
            add(False, r[2][1:], r[3], "r", r[4], r[5])
    for m, k in ((VC, 10), (VE, 11)):                             # memory alone, the buffer in column k and the offset after it
        got = m.build() or m.ROWS
        for r in got:
            add(False, r[2][1:-2], r[3], "m", r[4], m.mem_operand(r[k], r[k + 1], r[3] // 8))
    VT.build()
    for r in VT.ROWS:
        add(False, r[2], r[3], r[4], r[5], VT.src2(r[3], r[4], r[6], r[10], r[11]))
    VAC.build()
    for r in VAC.ROWS:
        leg = r[2] == "packusdw"
        add(leg, r[2] if leg else r[2][1:], r[3], r[4], r[8] if leg else r[6], VAC.src2(r[3], r[4], r[7], r[11], r[12]))
    for st in "ae":
        SA.select(st)
        SA.build()
        for r in SA.ROWS:
            add(True, r[2], 128, "r" if r[1].endswith("_xx") else "m", r[3], r[4])
    return res


def open_pairs():
    """{(legacy, mnemonic, length, shape): (its older rows, the wrong rules that none of them refuses)}."""
    by = {k: [] for k in FORMS}
    for key, a, b in older_rows():
        if key in by:
            by[key].append((a, b))
    return {k: (len(v), [f for _i, f in KQ.let_through("v" + k[1], v, True)[1]]) for k, v in by.items()}


def q(v, n):
    return ", ".join("0x%016xULL" % (v >> 64 * i & M64) for i in range(n))


ASM_HEAD = r"""/* hwprobe/vexsilcz_ops.S — set CZ, second half: PACKSSWB, PACKUSWB, PACKSSDW, PACKUSDW and PMULHRSW at VEX.128, VEX.256 and
   legacy, one function per form of the model, in D361's frame (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`), so
   `vexsile_probe.c` runs them against `vexsilcz_rows.h`. GENERATED by `mk_vexsilcz_rows.py --asm`; its selftest refuses a committed
   copy that differs, and the probe refuses the run unless each function's bytes are the ones the generator declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    res = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, _leg, _mn, _ln, _sh, bs, text in OPS:
        res.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (fn, fn, text, bytes.fromhex(bs).hex(" ")))
    return "".join(res)


def header(plant=False, plant_op=False, plant_hi=False):
    res = ["/* GENERATED by hwprobe/mk_vexsilcz_rows.py%s. Do not edit. */" % (" --plant" * plant + " --plant-op" * plant_op + " --plant-hi" * plant_hi)]
    for op in OPS:
        res += ["void %s(struct xio *);" % op[0], "extern const unsigned char %s_at[];" % op[0]]
    res.append("static const struct xrow XROWS[] = {")
    for name, fn, _op, y1, y2, y3, f, rax, mem, off, w3, _a, _b in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
        if plant_hi and name == PLANT_HI:
            w3 |= y3 >> 128 << 128
        res.append('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, MX, rax, q(mem, 8), off, q(w3, 4), rax, MX))
    res += ["};", "static const struct xop XOPS[] = {"]
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(op[5])
        if plant_op and i == 0:
            bb[-2] ^= 0x01
        res.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    return "\n".join(res + ["};"]) + "\n"


# ── THE PINS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
BEGIN = "-- ⟦SET-CZ PINS, SECOND HALF, BEGIN — GENERATED by hwprobe/mk_vexsilcz_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-CZ PINS, SECOND HALF, END⟧"


def lean_term(op, vk):
    _fn, leg, mn, ln, sh, _bs, _t = op
    k, rm = vk["v" + mn], ".x2" if sh == "r" else "{ base := some .rbx }"
    if leg:
        return ".vbin%s .%s .x3 %s" % ("m" if sh == "m" else "", k, rm)
    return ".vex (.vexbin%s%s .%s .x3 .x1 %s)" % ("m" if sh == "m" else "", "256" if ln == 256 else "", k, rm)


def anchors_block():
    import mk_evexa_anchors as AA
    vk = AA.vbin_kinds()                                          # {mnemonic with its v: the model's kind}, read from X86/Syntax.lean
    ty = " × ".join(["BitVec 256"] * 3 + ["BitVec 64", "BitVec 64", "List (Nat × BitVec 64)", "BitVec 64", "BitVec 256"])
    lines = [BEGIN]
    for name, fn, op, y1, y2, y3, f, rax, mem, off, w3, _a, _b in ROWS:
        n, nb = len(op[5]) // 2, op[3] // 8
        span = range(off // 8, (off + nb - 1) // 8 + 1) if op[4] == "m" else ()   # the operand's qwords: all that the form reads
        qs = "[%s]" % ", ".join("(%d, 0x%016x)" % (j, mem >> 64 * j & M64) for j in span)
        lines += ["", "set_option maxRecDepth 8000 in", "theorem cz_%s_pin :" % name, "  ([  -- %s · %s" % (name, op[6]),
                  "    (0x%064x, 0x%064x, 0x%064x, 0x%03x, 0x%016x, %s, 0x%02x, 0x%064x)" % (y1, y2, y3, f, rax, qs, off, w3),
                  "  ] : List (%s)).all" % ty,
                  "    (fun (y1, y2, y3, f, rax, mem, off, w3) =>",
                  "      let s := czPre y1 y2 y3 f rax mem off",
                  "      czAgrees (step ⟨%s, %d⟩ s) s %d w3) = true := by decide" % (lean_term(op, vk), n, n)]
    return lines + ["", END]


def anchors_check():
    return CY.block_check(KQ.ANCHORS, BEGIN, END, anchors_block(), len(ROWS))


def selftest():
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)

    build()
    say(len({op[0] for op in OPS}) == len(OPS) and len({r[0] for r in ROWS}) == len(ROWS) == sum(len(KQ.LANES["v" + op[2]]) for op in OPS),
        "%d functions and %d rows, every name its own" % (len(OPS), len(ROWS)))
    n, bad = refuse_wrong()
    say(not bad, "the rows of each form refuse each wrong rule of its instruction, in each lane by itself, and those of its frame (%d asked, not refused: %s)" % (n, bad or "none"))
    idle = [r[0] for r in ROWS if not refuse_wrong(r[0])[1]]
    say(not idle, "no row is idle: without any one of them a wrong rule passes (idle: %s)" % (idle or "none"))
    was = open_pairs()
    say({k for k, (_n, left) in was.items() if not left} == HELD and {op[1:5] for op in OPS} == set(FORMS) - HELD,
        "of the model's %d forms, exactly the %d of HELD had no wrong rule that all their older rows let through, and each other has its rows (%d pairs in all; forms with no older row: %s)" % (
        len(was), len(HELD), sum(len(left) for _n, left in was.values()), [("" if k[0] else "v") + "%s%d_%s" % k[1:] for k, (m, _l) in was.items() if not m] or "none"))
    say(all(r[10] != r[5] and r[10] & M128 for r in ROWS), "an instruction that does nothing passes in no row")
    say(all((r[10] >> 128 == r[5] >> 128) if r[2][1] else (r[2][3] == 256) == bool(r[10] >> 128) for r in ROWS),
        "YMM3's upper half: kept at legacy, zero at VEX.128, a result at VEX.256")
    say(all(r[9] % 16 == 0 if r[2][1] else r[9] % 2 for r in ROWS if r[2][4] == "m") and all(r[9] + r[2][3] // 8 <= 64 for r in ROWS),
        "a legacy memory operand is aligned and a VEX one is not, each within the buffer")
    got = OA.encode_forms([op[6] for op in OPS])
    diffs = [(op[0], op[5], got.get(op[6])) for op in OPS if got.get(op[6]) != op[5]]
    say(not diffs, "clang gives the declared bytes for all %d functions (%s)" % (len(OPS), diffs or "no difference"))
    h0 = header().split("\n")[1:]
    for kw, who in (("plant", PLANT_ROW), ("plant_op", OPS[0][0]), ("plant_hi", PLANT_HI)):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and '"%s"' % who in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), who))
    sp = os.path.join(HERE, "vexsilcz_ops.S")
    say(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm(), "the committed vexsilcz_ops.S is `--asm`'s output")
    say(*anchors_check())
    print("✅ mk_vexsilcz_rows selftest" if ok else "⛔ mk_vexsilcz_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--asm" in argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--anchors" in argv:
        print("\n".join(anchors_block()))
        return 0
    if "--check" in argv:
        ok, msg = anchors_check()
        print("mk_vexsilcz_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-op %s plant-hi %s" % (len(ROWS), len(OPS), PLANT_ROW, OPS[0][0], PLANT_HI))
        return 0
    if "--open" in argv:
        for (leg, mn, ln, sh), (n, left) in open_pairs().items():
            print("%s%s %d %s: %d older rows; no row refuses %d of %d: %s" % ("" if leg else "v", mn, ln, sh, n, len(left), len(KQ.faults_of("v" + mn)), " ".join(sorted(left))))
        return 0
    if "--refuse-wrong" in argv:
        n, bad = refuse_wrong()
        print("refuse-wrong: %d questions of a form and a wrong rule, not refused: %s" % (n, bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv, "--plant-hi" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
