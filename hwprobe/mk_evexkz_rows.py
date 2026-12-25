#!/usr/bin/env python3
"""hwprobe/mk_evexkz_rows.py — set CY, second half (row 599): the EVEX gathers and scatters of set CC with a base register far from the
buffer, and under an opmask without a period. No new form and no new function: set CC's `evexvs_ops.S` and its probe, `evexvs_probe.c`,
built with `-DVS_BASE`. Refereed by SILICON alone (D481 §1). The first half is mk_evexky_rows.py.

WHY. A reader put wrong rules to set CC's rows, and two passed.
  1. A 64-bit index read as its low 32 bits, in all 24 forms that have one. CC's WRAP rows look like the test of it and are not: they add
     a multiple of 2^64 / scale, which leaves the low half alone, and with RBX in the buffer every index that hits the buffer is a small
     number. So here RBX is moved DOWN by K x scale (mod 2^64) and every index is K + i: the address is the old one, base + i x scale.
     K is 0 in its low half and mixed in its high half, and its two highest bits that the scale does not shift out are 1 and 0. So an
     index read at ANY width from 32 bits to one below those that count, with its sign or without, misses the buffer.
  2. The opmask bit of element j taken from bit j mod 4 (or 2, or 8): every mask of CC has period two. `MASK` has none.

  hi    24 functions with a qword index: the moved base, and MASK's low n bits (both bits where n = 2)
  mask  the 12 functions with a dword index and n = 8 or 16: MASK, and the old base

EVERY ROW IS DERIVED TWICE: by `rule` below, from the SDM's Operation sections, with the moved base; and by set CC's own textbook at the
OLD base with the index i, for the two are one instruction on one memory. `build()` refuses a disagreement.

Usage: mk_evexkz_rows.py [--plant | --plant-base | --plant-op | --summary | --refuse-wrong | --anchors | --check | --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexk_rows as BW  # noqa: E402  set BW: the frame's structs
import mk_evexvs_rows as CC  # noqa: E402  set CC: the functions, the buffer, the older textbook
import mk_evexky_rows as KY  # noqa: E402  the first half: block_check

REGS, MID, MEM, M64, RUN = CC.REGS, CC.MID, CC.MEM, CC.M64, CC.RUN
MASK = 0x69CD
HIGH = 0x5A36C94B                        # K's high half, before its two highest bits that count are set
ROWS = []


def qword(op):
    return CC.KINDS[op[3]][0] == 1


OPS = [o for o in CC.OPS if o[1] == "run" and (qword(o) or CC.dims(o)[2] >= 8)]


def far(op):
    """K, for a form with a qword index: bit 63 - t is 1 and bit 62 - t is 0, where the scale is 2^t and shifts t bits out."""
    t = {1: 0, 2: 1, 4: 2, 8: 3}[op[8]]
    return ((HIGH << 32 | 1 << (63 - t)) & ~(1 << (62 - t))) & M64 if qword(op) else 0


def moved(op):
    """what the row adds to RBX = buffer + 2048, mod 2^64."""
    return -far(op) * op[8] & M64


# ── DERIVATION 1: the SDM's loop, with the base in it ────────────────────────────────────────────────────────────────
def rule(op, base, regs, ks, fault=None):
    """(registers, k registers, memory) after the instruction with RBX = buffer + 2048 + base, or None where an element it reads or
    writes is outside the buffer. `fault` is a wrong rule: ("sext" | "zext", width), ("bit", f) or "sum-not-reduced"."""
    _fn, _cls, gs, kind, ln, d, x, k, scale, disp = op[:10]
    iq, dq, _fp = CC.KINDS[kind]
    eb, ib = 8 if dq else 4, 8 if iq else 4
    n = ln // 8 // max(eb, ib)
    mem, dest = bytearray(MEM), bytearray(regs[d])
    for j in range(n):
        at = fault[1](j) if fault and fault[0] == "bit" else j
        if not ks[k] >> at & 1:
            continue
        i = int.from_bytes(regs[x][ib * j:ib * (j + 1)], "little", signed=True)
        if fault and fault[0] in ("sext", "zext"):
            w = fault[1]
            i &= (1 << w) - 1
            if fault[0] == "sext" and i >> (w - 1):
                i -= 1 << w
        a = MID + base + i * scale + disp
        if fault != "sum-not-reduced":
            a &= M64
        if not 0 <= a <= CC.BUF - eb:
            return None
        if gs == "g":
            dest[eb * j:eb * (j + 1)] = mem[a:a + eb]
        else:
            mem[a:a + eb] = regs[d][eb * j:eb * (j + 1)]
    if gs == "g":
        dest[eb * n:] = bytes(64 - eb * n)
    return {**regs, d: bytes(dest)}, [0 if r == k else v for r, v in enumerate(ks)], bytes(mem)


def older(op, near, regs, ks):
    """DERIVATION 2: set CC's textbook at the old base, with the index i in place of K + i; the index register is then put back."""
    ib = CC.dims(op)[1]
    x, low = op[6], b"".join((i & ((1 << 8 * ib) - 1)).to_bytes(ib, "little") for i in near)
    r = {**regs, x: low + regs[x][len(low):]}
    want, v, kk, mem, _f = CC.step(op, r, ks)
    return want, {**{q: bytes(z) for q, z in v.items()}, x: regs[x]}, list(kk), mem, r


def wrong_rules(op):
    """{name: the wrong rule} that this function's row must refuse."""
    n, t = CC.dims(op)[2], {1: 0, 2: 1, 4: 2, 8: 3}[op[8]]
    out = {}
    if qword(op):
        # from 64 - t bits up a wrong width is the right rule: those bits are shifted out
        for w in range(32, 64 - t):
            for s in ("sext", "zext"):
                out["the index's low %d bits, %s-extended" % (w, "sign" if s == "sext" else "zero")] = (s, w)
        if t:                                           # at scale 1 a signed index and the base make the address as they stand
            out["base + index x scale not reduced mod 2^64"] = "sum-not-reduced"
    for m in (2, 4, 8):
        if n > m:
            out["mask bit j mod %d" % m] = ("bit", lambda j, m=m: j % m)
    if n > 2:
        out["mask bit 2j"] = ("bit", lambda j: 2 * j)
        out["mask bit j / 2"] = ("bit", lambda j: j // 2)
    return out


def build():
    """(name, op, base, seeds, k seeds, flags, registers after, k after, memory after, set CC's index register)"""
    ROWS.clear()
    for c, op in enumerate(OPS):
        rnd = random.Random("set CY " + op[0])
        eb, ib, n = CC.dims(op)
        x, k, scale, disp = op[6], op[7], op[8], op[9]
        lo, hi = -((MID - 128 + disp) // scale), (CC.BUF - MID - 128 - disp) // scale
        low = 3 if n == 2 else MASK & (1 << n) - 1
        sel = [j for j in range(n) if low >> j & 1]
        # below the base and above it in turn, over the selected elements; an unselected one points into the buffer too, so that a mask read wrongly shows
        near = [rnd.randrange(lo, 0) if j in sel and sel.index(j) % 2 else rnd.randrange(0, hi) for j in range(n)]
        seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
        idx = b"".join(((far(op) + i) & ((1 << 8 * ib) - 1)).to_bytes(ib, "little") for i in near)
        seeds[x] = idx + seeds[x][len(idx):]
        ks = [rnd.getrandbits(64) for _ in range(8)]
        ks[k] = rnd.getrandbits(64) >> n << n | low
        got = rule(op, moved(op), seeds, ks)
        want, regs, kk, mem, old = older(op, near, seeds, ks)
        if got is None or want != RUN or got != (regs, kk, mem):
            raise SystemExit("⛔ mk_evexkz_rows: the two derivations disagree on %s" % op[0])
        ROWS.append(("%s_%s" % (op[0], "hi" if qword(op) else "mask"), op, moved(op), seeds, ks, 0x8d5 if c % 2 else 0) + got + (old,))


def refuse_wrong():
    asked, bad = 0, []
    for r in ROWS:
        for nm, f in wrong_rules(r[1]).items():
            asked += 1
            if rule(r[1], r[2], r[3], r[4], f) == tuple(r[6:9]):
                bad.append((r[0], nm))
    return asked, bad


def plants():
    """(a scatter's row, for its memory; the first moved row, for its base; the first function)"""
    return next(r[0] for r in ROWS if r[1][2] == "s"), next(r[0] for r in ROWS if r[2]), OPS[0][0]


def header(plant=False, plant_base=False, plant_op=False):
    pm, pb, _po = plants()
    out = ["/* GENERATED by hwprobe/mk_evexkz_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-base", plant_base), (" --plant-op", plant_op)) if on),
        "#ifndef VS_BASE", '#error "set CY\'s rows move the base register: -DVS_BASE"', "#endif", "#include <stdint.h>"]
    out += [x.replace("bytes[8]", "bytes[12]") for x in BW.structs() if not x.startswith(("struct kzrow", "  uint64_t z[48], w[48]"))]
    out += ["/* every row runs. base: what is added to RBX = buf + 2048, mod 2^64. The wanted memory is the seeded one with each patch's byte. */",
            "struct vspatch { unsigned short off; unsigned char b; };",
            "struct vsrow { const char *name; kzfn fn; const unsigned char *at; int want; unsigned f;",
            "  uint64_t z[48], w[48], k[8], kw[8]; int flo, fhi; int np; const struct vspatch *p; uint64_t base; };",
            "#define VS_GUARD_LEN %d" % CC.GL]
    for op in OPS:
        out += ["void %s(struct kzio *, unsigned char *);" % op[0], "extern const unsigned char %s_at[];" % op[0]]
    body = []
    for i, (name, op, base, seeds, ks, f, wr, kk, wmem, _old) in enumerate(ROWS):
        patch = [[p, wmem[p]] for p in range(len(MEM)) if wmem[p] != MEM[p]]
        if plant and name == pm:
            patch[0][1] ^= 1
        if patch:
            out.append("static const struct vspatch P%d[] = {%s};" % (i, ", ".join("{%d, 0x%02x}" % (a, b) for a, b in patch)))
        z, w = (CC.AT.q(b"".join(v[r] for r in REGS)) for v in (seeds, wr))
        body.append('  {"%s", %s, %s_at, %d, 0x%03x, {%s}, {%s}, {%s}, {%s}, 0, 0, %d, %s, 0x%016xULL},' % (
            name, op[0], op[0], RUN, f, z, w, ", ".join("0x%016xULL" % v for v in ks), ", ".join("0x%016xULL" % v for v in kk),
            len(patch), "P%d" % i if patch else "0", 0 if plant_base and name == pb else base))
    out += ["static const struct vsrow VSROWS[] = {"] + body + ["};", "static const struct kzop KZOPS[] = {"]
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(CC.code(op))
        if plant_op and i == 0:
            bb[-1] ^= 1
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % v for v in bb)))
    return "\n".join(out + ["};"]) + "\n"


# ── THE PINS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
BEGIN = "-- ⟦SET-CY PINS, SECOND HALF, BEGIN — GENERATED by hwprobe/mk_evexkz_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-CY PINS, SECOND HALF, END⟧"


def anchors_block():
    import mk_evexmov_anchors as AA
    ty = " × ".join(["BitVec 512"] * 6 + ["BitVec 64"] * 10 + ["List (Nat × BitVec 64)", "BitVec 512"])
    lines = [BEGIN]
    for name, op, base, seeds, ks, f, wr, _kk, wmem, old in ROWS:
        ins, n = CC.instr(op)
        g = op[2] == "g"
        ml = CC.memory_list(op, old, ks, RUN, wmem)
        lines += ["", "set_option maxRecDepth 8000 in", "theorem kz_%s_pin :" % name, "  ([  -- %s · %s · x86isa refuses it" % (name, op[10]),
                  "    (%s, 0x%03x, %s, 0x%016x, [%s], %s)" % (
                      ", ".join(AA.hx(seeds[r]) for r in REGS), f, ", ".join("0x%016x" % v for v in ks), base,
                      ", ".join("(%d, 0x%x)" % av for av in ml), AA.hx(wr[op[5]]) if g else "0"),
                  "  ] : List (%s)).all" % ty,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, k0, k1, k2, k3, k4, k5, k6, k7, base, ml, %s) =>" % ("w" if g else "_w"),
                  "      let s := kzPre z1 z2 z3 z17 z18 z19 f ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ %s base" % (
                      "%s ml" % (".q" if CC.dims(op)[0] == 8 else ".d") if g else ".q []"),
                  "      kzAgrees (step %s s) s %d { s.kmask with k%d := 0 } %s %s) = true := by decide" % (
                      ins, n, op[7], "(some (%s, w))" % AA.ZREG[op[5]] if g else "none", "[]" if g else "ml")]
    return lines + ["", END]


def anchors_check():
    return KY.block_check(KY.ANCHORS, BEGIN, END, anchors_block(), len(ROWS))


def selftest():
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)

    build()
    hi = [r for r in ROWS if qword(r[1])]
    say(len(ROWS) == len(OPS) == len({r[0] for r in ROWS}) and len(hi) == 24 and len(ROWS) - len(hi) == 12,
        "%d rows, one a function: %d with the base moved, %d under the mask alone" % (len(ROWS), len(hi), len(ROWS) - len(hi)))
    asked, bad = refuse_wrong()
    say(asked > 0 and not bad, "every wrong rule is refused by each row it is put to (%d asked, not refused: %s)" % (asked, bad[:4] or "none"))
    # the same questions of set CC's own rows: what this half is for must be what they leave open
    CC.build()
    runs = [r for r in CC.ROWS if r[5] == RUN and r[1][1] == "run"]
    low = {o[0] for o in CC.OPS if o[1] == "run" and qword(o)}
    told = {r[1][0] for r in runs if r[1][0] in low and rule(r[1], 0, r[2], r[3], ("sext", 32)) != tuple(r[6:9])}
    say(low == {r[1][0] for r in hi} and not told, "set CC's rows tell the low 32 bits, sign-extended, in none of its %d functions with a qword index (told in %s)" % (
        len(low), sorted(told) or "none"))
    per = {o[0] for o in CC.OPS if o[1] == "run" and CC.dims(o)[2] >= 8}
    told = {r[1][0] for r in runs if r[1][0] in per and rule(r[1], 0, r[2], r[3], ("bit", lambda j: j % 4)) != tuple(r[6:9])}
    say(per == {r[1][0] for r in ROWS if CC.dims(r[1])[2] >= 8} and not told, "nor mask bit j mod 4 in any of its %d functions of 8 or 16 elements (told in %s)" % (
        len(per), sorted(told) or "none"))
    say(all(rule(r[1], 0, r[2], r[3]) == tuple(r[6:9]) for r in runs if all(0 <= a <= CC.BUF - 8 for j, a in enumerate(CC.addresses(r[1], r[2])) if r[3][r[1][7]] >> j & 1)),
        "and `rule` gives what set CC wants in each of its rows that stay in the buffer")
    say(all(0 not in (r[2] >> 32, r[2] & M64) and r[2] & (1 << 32) - 1 == 0 for r in hi) and all(r[2] == 0 for r in ROWS if r not in hi),
        "the base is moved by a multiple of 2^32 in the first kind and not at all in the second")
    say(all(any(int.from_bytes(r[9][r[1][6]][8 * j:8 * j + 8], "little", signed=True) < 0 for j in range(CC.dims(r[1])[2]) if r[4][r[1][7]] >> j & 1) for r in hi),
        "each moved row selects an element below the base, whose index has another high half than K")
    say(all(r[6] != r[3] if r[1][2] == "g" else r[8] != MEM and r[6] == r[3] for r in ROWS) and all(r[4][r[1][7]] >> CC.dims(r[1])[2] and r[7][r[1][7]] == 0 for r in ROWS),
        "each gather moves its register, each scatter memory alone, and each opmask has bits above n and ends at zero")
    pm, pb, po = plants()
    h0 = header().split("\n")[1:]
    for kw, nm in (("plant", "P%d[]" % [r[0] for r in ROWS].index(pm)), ("plant_base", pb), ("plant_op", po)):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and nm in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), nm))
    say(*anchors_check())
    print("✅ mk_evexkz_rows selftest" if ok else "⛔ mk_evexkz_rows selftest FAILED")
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
        print("mk_evexkz_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-base %s plant-op %s" % ((len(ROWS), len(OPS)) + plants()))
        return 0
    if "--refuse-wrong" in argv:
        asked, bad = refuse_wrong()
        print("refuse-wrong: %d pairs of a row and a wrong rule, not refused: %s" % (asked, bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-base" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
