#!/usr/bin/env python3
"""hwprobe/mk_gatherhi_rows.py — set CY, a third part (row 599): AVX2's two VGATHERQPD functions of set AL with a base register far from the
buffer. No new form and no new function: set AL's `gather_ops.S` and its probe, `gather_probe.c`, built with `-DGA_BASE`. Refereed by SILICON
alone (D438 §1).

WHY. Set AL's base register points into the buffer, so every index that hits it is a small number, and a model that reads the low 32 bits of a
64-bit index, with their sign, passes all of its 36 rows for these two functions. So here RBX is moved DOWN by K x scale (mod 2^64) and every
index is K + i: the address is the old one, base + i x scale. K is 0 in its low half and mixed in its high half, and its two highest bits that
the scale does not shift out are 1 and 0. So an index read at ANY width from 32 bits to one below those that count, with its sign or without,
misses the buffer. (mk_evexkz_rows.py does the same for the EVEX forms.)

EVERY ROW IS DERIVED TWICE: by `rule` below, from the SDM's Operation section, with the moved base; and by set AL's own textbook at the OLD base
with the index i, for the two are one instruction on one memory. `build()` refuses a disagreement.

Usage: mk_gatherhi_rows.py [--plant | --plant-base | --plant-op | --summary | --refuse-wrong | --anchors | --check | --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_gather_rows as AL  # noqa: E402  set AL: the functions, the buffer, the older textbook

M64, MID, BUF = AL.M64, AL.MID, 4096
MEM = bytes(AL.byte(k) for k in range(BUF))
HIGH = 0x2D9365A7                        # K's high half, before its two highest bits that count are set
SIGNS = 0b1011                           # which mask elements have their sign bit: no period
SHIFT = {1: 0, 2: 1, 4: 2, 8: 3}
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsEvexKy.lean")
OPS = [o for o in AL.OPS if AL.KINDS[o[1]] == (True, True)]
ROWS = []


def far(scale):
    """K: bit 63 - t is 1 and bit 62 - t is 0, where the scale is 2^t and shifts t bits out."""
    t = SHIFT[scale]
    return ((HIGH << 32 | 1 << (63 - t)) & ~(1 << (62 - t))) & M64


def rule(op, base, y0, idx, mask, fault=None):
    """DERIVATION 1, the SDM's loop with the base in it: YMM0 after the instruction with RBX = buffer + 2048 + base, or None where a selected
    element is outside the buffer. `fault` is a wrong rule: ("sext" | "zext", width) or "sum-not-reduced"."""
    scale, disp = op[3], op[4]
    out, ix = bytearray(y0.to_bytes(32, "little")), idx.to_bytes(32, "little")
    for j in range(4):
        if not mask >> (64 * j + 63) & 1:
            continue
        i = int.from_bytes(ix[8 * j:8 * j + 8], "little", signed=True)
        if isinstance(fault, tuple):
            i &= (1 << fault[1]) - 1
            if fault[0] == "sext" and i >> (fault[1] - 1):
                i -= 1 << fault[1]
        a = MID + base + i * scale + disp
        if fault != "sum-not-reduced":
            a &= M64
        if not 0 <= a <= BUF - 8:
            return None
        out[8 * j:8 * j + 8] = MEM[a:a + 8]
    return int.from_bytes(out, "little")


def wrong_rules(op):
    """{name: the wrong rule} that this function's row must refuse. From 64 - t bits up a wrong width is the right rule."""
    t = SHIFT[op[3]]
    out = {"the index's low %d bits, %s-extended" % (w, "sign" if s == "sext" else "zero"): (s, w) for w in range(32, 64 - t) for s in ("sext", "zext")}
    if t:                                               # at scale 1 a signed index and the base make the address as they stand
        out["base + index x scale not reduced mod 2^64"] = "sum-not-reduced"
    return out


def lanes(vs):
    return sum((v & M64) << (64 * j) for j, v in enumerate(vs))


def build():
    """(name, op, base, YMM0, index, mask, flags, wanted YMM0, the index at the old base)"""
    ROWS.clear()
    for c, op in enumerate(OPS):
        fn, kind, l256, scale, disp = op[:5]
        rnd = random.Random("set CY " + fn)
        lo, hi = -((MID - 128 + disp) // scale), (BUF - MID - 128 - disp) // scale
        # elements 0 and 3 above the base and 1 below it; the unselected one points into the buffer too, so that a mask read wrongly shows
        near = [rnd.randrange(lo, 0) if j == 1 else rnd.randrange(1, hi) for j in range(4)]
        mask = sum((rnd.getrandbits(63) | (SIGNS >> j & 1) << 63) << (64 * j) for j in range(4))
        y0, base = rnd.getrandbits(256), -far(scale) * scale & M64
        idx, old = lanes(far(scale) + i for i in near), lanes(near)
        want = rule(op, base, y0, idx, mask)
        if want is None or want != AL.gather(kind, l256, scale, disp, y0, mask, old):
            raise SystemExit("⛔ mk_gatherhi_rows: the two derivations disagree on %s" % fn)
        ROWS.append((fn + "_hi", op, base, y0, idx, mask, 0 if c % 2 else 0x8d5, want, old))


def refuse_wrong():
    asked = [(r[0], nm, rule(r[1], r[2], r[3], r[4], r[5], f) == r[7]) for r in ROWS for nm, f in wrong_rules(r[1]).items()]
    return len(asked), [a[:2] for a in asked if a[2]]


def header(plant=False, plant_base=False, plant_op=False):
    """--plant: one bit of the first row's wanted YMM0. --plant-base: the first row's base as set AL has it. --plant-op: the first function's last byte."""
    out = ["/* GENERATED by hwprobe/mk_gatherhi_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-base", plant_base), (" --plant-op", plant_op)) if on),
        "#ifndef GA_BASE", '#error "these rows move the base register: -DGA_BASE"', "#endif"]
    for op in OPS:
        out += ["void %s(struct gio *, unsigned char *);" % op[0], "extern const unsigned char %s_at[];" % op[0]]
    out.append("static const struct grow GROWS[] = {")
    for n, (name, op, base, y0, idx, mask, f, want, _old) in enumerate(ROWS):
        out.append('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, {%s}, 0x%016xULL},' % (
            name, op[0], AL.q(y0, 4), AL.q(idx, 4), AL.q(mask, 4), f, AL.q(want ^ (plant and n == 0), 4), 0 if plant_base and n == 0 else base))
    out += ["};", "static const struct gop GOPS[] = {"]
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(op[6])
        bb[-1] ^= plant_op and i == 0
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    return "\n".join(out + ["};"]) + "\n"


# ── THE PINS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
BEGIN = "-- ⟦SET-CY PINS, AVX2, BEGIN — GENERATED by hwprobe/mk_gatherhi_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-CY PINS, AVX2, END⟧"


def anchors_block():
    import mk_gather_anchors as GA
    lines = [BEGIN]
    for name, op, base, y0, idx, mask, f, want, old in ROWS:
        ins, n = GA.instr(op)
        lines += ["", "set_option maxRecDepth 8000 in", "theorem kw_%s_pin :" % name[2:], "  ([  -- %s · %s · x86isa refuses it" % (name, op[5]),
                  "    (%s, 0x%03x, 0x%016x, [%s], %s)" % (", ".join(GA.hx(v, 64) for v in (y0, idx, mask)), f, base,
                                                          ", ".join("(%d, 0x%016x)" % e for e in GA.elements(op, old, mask)), GA.hx(want, 64)),
                  "  ] : List (BitVec 256 × BitVec 256 × BitVec 256 × BitVec 64 × BitVec 64 × List (Nat × BitVec 64) × BitVec 256)).all",
                  "    (fun (y0, y1, y2, f, base, ml, w) =>", "      let s := kwPre y0 y1 y2 f base ml",
                  "      kwAgrees (step %s s) s %d y1 w) = true := by decide" % (ins, n)]
    return lines + ["", END]


def anchors_check():
    import mk_evexky_rows as KY
    return KY.block_check(ANCHORS, BEGIN, END, anchors_block(), len(ROWS))


def selftest():
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)

    build()
    say(len(ROWS) == len(OPS) == 2, "%d rows, one for each function of set AL with a 64-bit index" % len(ROWS))
    asked, bad = refuse_wrong()
    say(asked > 0 and not bad, "every wrong rule is refused by each row it is put to (%d asked, not refused: %s)" % (asked, bad[:4] or "none"))
    # the same questions of set AL's own rows: what these rows are for must be what those leave open
    AL.build()
    mine = [r for r in AL.ROWS if r[1] in OPS]
    told = [r[0] for r in mine if rule(r[1], 0, r[2], r[3], r[4], ("sext", 32)) != r[6]]
    say(len(mine) == 36 and not told, "set AL's %d rows of them tell the low 32 bits, sign-extended, in none (told in %s)" % (len(mine), told[:4] or "none"))
    say(all(rule(r[1], 0, r[2], r[3], r[4]) == r[6] for r in mine), "and `rule` gives what set AL wants in each of those rows")
    say(all(r[2] and not r[2] & 0xffffffff for r in ROWS), "each base is moved by a multiple of 2^32")
    say(all(r[8] >> 127 & 1 and r[4] >> 96 != r[4] >> 32 & 0xffffffff and r[7] != r[3] for r in ROWS),
        "each row selects an element below the base, whose index has another high half than K, and changes YMM0")
    h0 = header().split("\n")[1:]
    for kw, nm in (("plant", ROWS[0][0]), ("plant_base", ROWS[0][0]), ("plant_op", OPS[0][0])):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and '"%s"' % nm in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), nm))
    say(*anchors_check())
    print("✅ mk_gatherhi_rows selftest" if ok else "⛔ mk_gatherhi_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    build()
    if "--anchors" in argv:
        print("\n".join(anchors_block()))
        return 0
    if "--check" in argv:
        ok, msg = anchors_check()
        print("mk_gatherhi_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-base %s plant-op %s" % (len(ROWS), len(OPS), ROWS[0][0], ROWS[0][0], OPS[0][0]))
        return 0
    if "--refuse-wrong" in argv:
        asked, bad = refuse_wrong()
        print("refuse-wrong: %d pairs of a row and a wrong rule, not refused: %s" % (asked, bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-base" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
