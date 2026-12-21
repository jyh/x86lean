#!/usr/bin/env python3
"""hwprobe/redraw.py — D611 (row 329): a sealed set's rows, at ANOTHER DRAW of its random values.

Every generator here draws its operands, masks and flags from `random.Random(<a fixed seed>)`, so each set has been read on one draw alone, and
what that draw cannot tell apart no reading of it has told apart (D611 §1 names the cases). This runs a generator as it is, byte for byte, with the
seed of each `Random` its `main` asks for salted by DRAW: the functions, their bytes, the designed values, the second derivation and the row names
are the set's own, and only the drawn values move. Nothing is committed but this file: a draw is a number.

⛔ NOT THE SEEDS OF THE LOAD (D611 §4). Some sets draw their FUNCTIONS too, an immediate or a register, while the module loads. Salted there, set BH expected
the results of immediates its committed assembly does not hold, and silicon read it red. So a `Random` made while a module loads keeps its seed, and
the selftest asks that a set's assembly be the same text at every draw.

usage: redraw.py DRAW mk_<set>_rows.py [the generator's own arguments]      DRAW 0 is the shipped draw, byte for byte
       redraw.py --selftest
The probe workflow at another draw: `gh workflow run hwprobe.yml --ref <branch> -f draw=N`, through draw_env.sh (D617).
rc: the generator's own; 2 refused, with no row printed (no such generator, a DRAW that is not a number, a seed that is not fixed)"""
import os
import random
import re
import runpy
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ME = os.path.abspath(__file__)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
import portable as P  # noqa: E402


def refuse(why):
    sys.stderr.write("⛔ redraw: %s\n" % why)
    raise SystemExit(2)


def loading():
    """Whether a module is being loaded: the nearest of a module's own frame and a `main`'s, outwards from here, is the module's."""
    f = sys._getframe(2)
    while f is not None and f.f_code.co_name not in ("<module>", "main"):
        f = f.f_back
    return f is None or f.f_code.co_name == "<module>"


class Drawn(random.Random):
    """`random.Random`, its seed salted by `salt` unless a module is being loaded; a generator that asks for a seed of the clock's is refused."""
    salt = 0

    def __init__(self, x=None):
        if x is None:
            refuse("a generator asked for an unseeded Random, and its rows are no draw that can be named")
        super().__init__(x if Drawn.salt == 0 or loading() else "draw %d|%r" % (Drawn.salt, x))


def run(draw, gen, args):
    path = os.path.join(HERE, gen)
    if not re.fullmatch(r"mk_[a-z0-9]+_rows\.py", gen) or not os.path.isfile(path):
        refuse("no generator hwprobe/%s" % gen)
    Drawn.salt, random.Random, sys.argv = draw, Drawn, [path] + args
    sys.path[:0] = [HERE]
    runpy.run_path(path, run_name="__main__")


def selftest():
    bad = []

    def out(*a):
        p = subprocess.run([sys.executable, *a], cwd=HERE, capture_output=True, text=True, encoding="utf-8")
        return p.returncode, p.stdout

    def say(ok, what):
        print(("  ✔ " if ok else "  ✖ ") + what)
        if not ok:
            bad.append(what)

    def names(s):
        return re.findall(r'^ *\{"([^"]+)"', s, re.M)
    for gen in ("mk_evexkb_rows.py", "mk_cmp_rows.py"):
        plain, zero, one, again, two = out(gen), out(ME, "0", gen), out(ME, "1", gen), out(ME, "1", gen), out(ME, "2", gen)
        say(plain[0] == 0 and zero == plain, "%s: draw 0 is the shipped header, byte for byte" % gen)
        say(one[0] == 0 and one == again, "%s: a draw is a number: draw 1 twice is one header" % gen)
        say(len({plain[1], one[1], two[1]}) == 3, "%s: draws 0, 1 and 2 differ" % gen)
        say(names(one[1]) == names(plain[1]) != [], "%s: the rows and the functions are the set's own, in its order (%d names)" % (gen, len(names(one[1]))))
    for gen in ("mk_evexternlog_rows.py", "mk_evexkd_rows.py"):           # the first draws its immediates while it loads
        a, b = out(gen, "--asm"), out(ME, "1", gen, "--asm")
        say(a == b and a[0] == 0 and len(a[1]) > 1000, "%s: the assembly at draw 1 is the committed set's" % gen)
        say(out(gen)[1] != out(ME, "1", gen)[1], "%s: and its rows move" % gen)
    # D617: the same through draw_env.sh, as the workflow's steps reach it: a bash that reads BASH_ENV first
    def sh(cmd, draw="1", named=True):
        env = {k: v for k, v in os.environ.items() if k not in ("DRAW", "BASH_ENV")}
        env.update({"DRAW": draw} if draw else {}, **({"BASH_ENV": os.path.join(HERE, "draw_env.sh")} if named else {}))
        p = subprocess.run(["bash", "-e", "-c", cmd], cwd=HERE, capture_output=True, text=True, encoding="utf-8", env=env)
        return p.returncode, p.stdout
    g = "mk_evexkb_rows.py"
    say(sh("python3 " + g) == out(ME, "1", g) != out(g), "draw_env.sh: a step's plain call is that draw's header")
    say(sh("python3 %s --plant > x.$$; cat x.$$; rm x.$$" % g) == out(ME, "1", g, "--plant") != out(g, "--plant"), "draw_env.sh: so is a plant's, redirected to a file")
    say(sh("cd .. && python3 hwprobe/" + g) == out(ME, "1", g), "draw_env.sh: and one made from the folder above")
    say(sh("python3 %s --asm" % g) == out(g, "--asm") and sh("python3 %s --summary" % g) == out(g, "--summary"), "draw_env.sh: the assembly and the summary are the set's own")
    with tempfile.TemporaryDirectory(prefix="x86lean-redraw-") as td:       # every flag, asked of a python3 that prints how it was called
        with open(os.path.join(td, "python3"), "w", encoding="utf-8") as fh:
            fh.write('#!/bin/bash\necho "${1##*/}"\n')
        os.chmod(os.path.join(td, "python3"), 0o755)
        kept = ["--selftest", "--plant --selftest", "--asm", "--bytes", "--anchors", "--population", "--check-population", "--summary"]
        moved = ["", "--plant", "--plant-op", "--set-b", "--set-b --plant", "--reach", "--refuse-wrong"]
        got = sh("PATH=%s:$PATH; " % td + "; ".join("python3 %s %s" % (g, a) for a in kept + moved))[1].split("\n")[:-1]
        say(got == [g] * len(kept) + ["redraw.py"] * len(moved), "draw_env.sh: %d forms of a call are left as they are and %d go to the draw" % (len(kept), len(moved)))
    say(sh('python3 -c "print(7)"') == (0, "7\n"), "draw_env.sh: another python3 call is not touched")
    say(sh("python3 %s --nope; echo after" % g)[1] == "", "draw_env.sh: a generator that refuses stops the step, as it did")
    say(sh("python3 " + g, draw=None)[0] != 0, "draw_env.sh: named without a DRAW, a call for rows is refused and no row is printed")
    say(sh("python3 " + g, named=False) == out(g), "the same step where draw_env.sh is not named is the shipped header")
    for what, a in (("a generator that does not exist", ("1", "mk_nothing_rows.py")), ("a path outside the folder", ("1", "../scripts/portable.py")),
                    ("a draw that is not a number", ("x", "mk_cmp_rows.py")), ("a flag of its own that it does not know", ("--nope", "mk_cmp_rows.py")),
                    ("no argument", ())):
        say(out(ME, *a) == (2, ""), "%s is refused, rc 2, and prints no row" % what)
    try:
        Drawn()
        say(False, "an unseeded Random is refused")
    except SystemExit as e:
        say(e.code == 2, "an unseeded Random is refused")
    print("✅ redraw selftest" if not bad else "⛔ redraw selftest: %d arm(s) red" % len(bad))
    return 1 if bad else 0


if __name__ == "__main__":
    P.strict_flags(__file__, sys.argv[1:2])         # this script's own flag; what follows the generator's name is the generator's to refuse
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    if len(sys.argv) < 3 or not re.fullmatch(r"[0-9]+", sys.argv[1]):
        sys.stderr.write(__doc__ + "\n")
        sys.exit(2)
    run(int(sys.argv[1]), sys.argv[2], sys.argv[3:])
