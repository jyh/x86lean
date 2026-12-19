#!/usr/bin/env python3
"""hwprobe/redesign.py — D616 (row 331): three sealed sets, at the DESIGNED values their own rows do not hold.

`redraw.py` moves a set's drawn values and leaves its designed ones, so what a designed value hides no draw shows (D611 §1). There are three such places:

  vexfp   set AF. The flags of a lane other than lane 0, on each two-lane add, subtract and multiply: lane 0 is exact and lane 1 raises a flag alone.
          (`vsubpd` at VEX.128 had no such row.)
  fma     set AG. Which NaN an FMA returns when two or three of its operands are NaNs: every pair and the three together, on every function.
          (23 of the 96 packed mnemonic and length pairs had no row that tells the operand ORDER from the operand POSITION.)
  evexk   set BW-L. A mask that selects some elements and not others, at two and at four elements. (Its HIGH mask has its low four bits set.)

Each is the set's own functions, bytes, rule, second derivation and probe; only the rows are new, and the set's shipped rows are not touched. The header is printed by
the set's own `main`, so it compiles with the set's own probe.

usage: redesign.py SET [--plant]     the header of SET's designed rows (SET is vexfp, fma or evexk)
       redesign.py SET --rows        how many rows
       redesign.py --selftest        each wrong rule is red on EVERY function it can reach, on these rows; the set's own rows are not among them
rc 2: refused, no row printed (a flag no one here knows: rc 1, by the shared guard)"""
import contextlib
import importlib
import io
import os
import random
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ME = os.path.abspath(__file__)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402


def refuse(why):
    sys.stderr.write("⛔ redesign: %s\n" % why)
    raise SystemExit(2)


def vexfp(M):
    """Lane 0 exact, lane 1 raising one thing alone: PE, IE, DE, or OE and PE."""
    sp = M.specials(64)
    one, two, big, inf, ninf, den, tiny = 0x3ff0000000000000, 0x4000000000000000, sp[5], sp[6], sp[7], sp[4], sp[11]
    quiet = (two, one)                                              # 2 + 1, 2 - 1 and 2 * 1 are exact
    loud = {"add": [(one, tiny | 1), (inf, ninf), (den, one), (big, big)], "sub": [(one, tiny | 1), (inf, inf), (den, one), (big, big | 1 << 63)],
            "mul": [(one | 1, one | 1), (inf, 0), (den, one), (big, big)]}
    rows = []
    for k, (fn, mn, fam, w, e, shape, _bs) in enumerate(M.OPS):
        if fam in ("comis", "addsub") or w != 64 or e != "vex128":
            continue
        rng = random.Random(616100 + k)
        for i, (a, b) in enumerate(loud[M.op_of(mn)]):
            first, second = quiet[0] | a << 64, quiet[1] | b << 64
            y1 = (rng.getrandbits(256) & ~M.M128) | first
            y2 = (rng.getrandbits(256) & ~M.M128) | second
            y3 = rng.getrandbits(256) | (1 << 255)
            mem, off = rng.getrandbits(512), 0 if i % 2 == 0 else 5
            if shape == "m":
                mem = (mem & ~(M.M128 << (8 * off))) | (second << (8 * off))
            f, mx = M.ARITH if i % 2 else 0, M.MX | (i << 13)
            args = (fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
            name = "%s_d%d" % (fn[2:], i)
            for what, r, t in M.textbook(*args):
                if r != t:
                    refuse("row %s %s: the rule gives %x, the textbook %x" % (name, what, r, t))
            rows.append((name, fn) + args + M.rule(*args))
    return rows


def fma(M):
    """NaNs with a payload that names their operand and their lane: every pair of operands, the three together, and a signalling one after a quiet one."""
    rows = []
    for k, (fn, mn, kind, o, w, e, shape, _bs) in enumerate(M.OPS):
        rng = random.Random(616200 + k)
        ew, mw = M.FMT[w]
        inf, quiet, one = ((1 << ew) - 1) << mw, 1 << (mw - 1), ((1 << (ew - 1)) - 1) << mw
        for i, (who, loud) in enumerate((("xy", ""), ("xz", ""), ("yz", ""), ("xyz", ""), ("yz", "z"))):
            cases = [tuple((inf | (0 if c in loud else quiet) | (j + 1) << 4 | "xyz".index(c) + 1) if c in who else one for c in "xyz") for j in range(M.nlanes(e, w))]
            ops = [M.to_ops(o, *c) for c in cases]
            A1, A2, A3 = ([t[n] for t in ops] for n in range(3))
            ln = w if e == "scalar" else M.width(e)
            keep = ~((1 << ln) - 1)
            y3 = ((rng.getrandbits(256) | (1 << 255)) & keep) | M.pack(A1, w)
            y1 = (rng.getrandbits(256) & keep) | M.pack(A2, w)
            y2 = (rng.getrandbits(256) & keep) | M.pack(A3, w)
            mem, off = rng.getrandbits(512), 0 if i % 2 == 0 else 5
            if shape == "m":
                mem = (mem & ~(((1 << ln) - 1) << (8 * off))) | (M.pack(A3, w) << (8 * off))
            f, mx = M.ARITH if i % 2 else 0, M.MX | ((i % 4) << 13)
            args = (kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off)
            name = "%s_d%d" % (fn[2:], i)
            for what, r, t in M.textbook_checks(*args):
                if r != t:
                    refuse("row %s %s: the rule gives %s, the textbook %s" % (name, what, r, t))
            rows.append((name, fn) + args + M.rule(*args))
    return rows


def evexk(M):
    """Two masks a function, each other's complement: `vpaddd` and `vpaddq` where they have two or four elements. ⚠️ The bits at and above len/w are of both kinds too:
    all ones there, as in HIGH, a model that reads them selects the unmasked result's zeros and is right (the selftest's (w3) arm was red on the first draft)."""
    rows = []
    for k, op in enumerate(M.OPS):
        n = op[2] // M.WIDTH[op[1]]
        if op[8] != "high" or n > 4:
            continue
        rnd = random.Random(616300 + k)
        for i, (low, above) in enumerate(((0b0110, 0xAAAA_AAAA_AAAA_AAAA), (0b1001, 0x5555_5555_5555_5555))):
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if b == 0 else 0) for b in range(64)) for r in M.REGS}
            kseed = [rnd.getrandbits(64) for _ in range(8)]
            kseed[op[6]] = (above >> n << n) | (low & ((1 << n) - 1))
            rows.append(("%s_d%d" % (op[0], i), op, seeds, kseed, 0x8d5 if i else 0, M.expect(op, seeds, kseed)))
    return rows


SETS = {"vexfp": ("mk_vexfp_rows", vexfp), "fma": ("mk_fma_rows", fma), "evexk": ("mk_evexk_rows", evexk)}


def load(name):
    """The set's module with ROWS the designed rows, `build` keeping them, and the plant on the first of them."""
    mod, make = SETS[name]
    M = importlib.import_module(mod)
    M.build()
    shipped = list(M.ROWS)
    rows = make(M)
    if not rows:
        refuse("no designed row for %s" % name)
    M.ROWS[:] = rows
    M.build = lambda: None
    M.PLANT_ROW = rows[0][0]
    return M, shipped


def wrong(M, tags):
    """{tag: (the wrong rule's own label, the functions on which some row of M.ROWS refuses it)}, by the set's own wrong rules, each asked once."""
    fn = {r[0]: (r[1] if isinstance(r[1], str) else r[1][0]) for r in M.ROWS}
    return {t: (label, {fn[n] for n in M.disagreements(rl)}) for label, rl in M.WRONG for t in tags if label.startswith(t)}


def selftest():
    bad = []

    def say(ok, what):
        print(("  ✔ " if ok else "  ✖ ") + what)
        if not ok:
            bad.append(what)

    def out(*a):
        p = subprocess.run([sys.executable, ME, *a], cwd=HERE, capture_output=True, text=True, encoding="utf-8")
        return p.returncode, p.stdout
    for name, want in (("vexfp", {"(g)": None}), ("fma", {"(b)": None}), ("evexk", {"(w1)": None, "(w2)": "_z_", "(w3)": "_m_", "(w4)": None})):      # under {z} a bit above len/w selects a zero or writes one
        M, shipped = load(name)
        fn_of = {r[0]: (r[1] if isinstance(r[1], str) else r[1][0]) for r in M.ROWS}
        fns = sorted(set(fn_of.values()))
        say(len(fn_of) == len(M.ROWS) and not set(fn_of) & {r[0] for r in shipped}, "%s: %d designed rows over %d functions, no name of the shipped set's %d" % (name, len(M.ROWS), len(fns), len(shipped)))
        red = wrong(M, want)
        for tag, only in want.items():
            label, hit = red[tag]
            reach = [f for f in fns if only is None or only in f]
            say(bool(reach) and set(reach) <= hit, "%s: the wrong rule %s is red on each of the %d functions it can reach%s" % (name, label, len(reach), "" if set(reach) <= hit else ": NOT on %s" % sorted(set(reach) - hit)[:6]))
        if name == "vexfp":
            g = next(rl for label, rl in M.WRONG if label.startswith("(g)"))
            say(len(M.disagreements(g)) == len(M.ROWS), "vexfp: on every one of the %d rows the flag is lane 1's alone" % len(M.ROWS))
        M.ROWS[:] = shipped                                         # what these rows add: functions the shipped rows leave blind to the same rule
        was = wrong(M, want)
        blind = {t: [f for f in fns if (want[t] is None or want[t] in f) and f not in was[t][1]] for t in want}
        say(any(blind.values()), "%s: and the shipped rows leave functions blind to it: %s" % (name, ", ".join("%s %d" % (t, len(b)) for t, b in blind.items() if b)))
        h, p = out(name), out(name, "--plant")
        a, b = h[1].split("\n"), p[1].split("\n")
        moved = [i for i in range(min(len(a), len(b))) if a[i] != b[i]]
        say(h[0] == p[0] == 0 and len(a) == len(b) and len([i for i in moved if a[i].startswith("  {")]) == 1, "%s: --plant changes one row of the header and no other" % name)
        say(len(re.findall(r'^ *\{"[^"]+_d\d+"', h[1], re.M)) == len(fn_of), "%s: the header holds the designed rows and no shipped one" % name)
    for what, a in (("a set it does not have", ("nothing",)), ("no set", ()), ("a flag it does not know", ("fma", "--nope"))):
        say(out(*a) == (2, ""), "%s is refused, rc 2, and prints no row" % what)
    print("✅ redesign selftest" if not bad else "⛔ redesign selftest: %d arm(s) red" % len(bad))
    return 1 if bad else 0


def main(argv):
    P.strict_flags(__file__)
    if argv == ["--selftest"]:
        return selftest()
    if not argv or argv[0] not in SETS or argv[1:] not in ([], ["--plant"], ["--rows"]):
        refuse("usage: redesign.py %s [--plant | --rows], or --selftest" % "|".join(SETS))
    M, _shipped = load(argv[0])
    if argv[1:] == ["--rows"]:
        print(len(M.ROWS))
        return 0
    sys.argv = [os.path.join(HERE, SETS[argv[0]][0] + ".py")] + argv[1:]
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = M.main()
    if rc:
        refuse("%s's main exits %s" % (SETS[argv[0]][0], rc))
    sys.stdout.write(buf.getvalue().replace("Do not edit.", "DESIGNED ROWS, by hwprobe/redesign.py (D616). Do not edit.", 1))
    return 0


if __name__ == "__main__":
    P.utf8_stdio()
    sys.exit(main(sys.argv[1:]))
