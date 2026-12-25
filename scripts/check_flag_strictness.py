#!/usr/bin/env python3
"""EVERY SCRIPT MUST REFUSE A FLAG IT DOES NOT KNOW, RATHER THAN RUN.

⛔⛔ THE MEASUREMENT THAT ORDERED THIS GATE (2026-09-09). 22 of 42 scripts here
dispatched on `"--selftest" in sys.argv` and otherwise **fell through to their
main path**, and 10 more declared no flags at all and ignored everything. Given a
flag they did not know, they did not fail — they RAN:

    check_encodings.py  --self-test   ->  rc 0, "synonym collapse: CLEAN"
    check_windows.py    --self-test   ->  rc 0, "✅ watch windows agree"
    threads_ab.py       --bogus-flag  ->  started `lake env lean -D profiler=true`
                                          on Tests/Coverage.lean, saturated a core
                                          for 300+ s on a machine six seats were
                                          using, and ORPHANED past its caller.

⇒ 🔑 **A SCRIPT THAT FALLS THROUGH ON AN UNKNOWN FLAG DOES NOT MERELY REPORT
SUCCESS — IT EXECUTES ITS MAIN JOB.** For a gate that is a green about the wrong
subject; for a profiler it is minutes of somebody else's CPU.

📌 **HOW IT WAS FOUND, because the method matters more than the bug.** A sweep of
this repository's gates printed a false RED on one script — the *lucky* direction
— because the sweep had guessed `--self-test` where that script says `--selftest`.
The three that had been quietly answering CLEAN were found only by chasing the
one that complained. **The repo spells the flag two ways (26 vs 4), and two of the
four minority spellings had been added that same morning by copying a neighbour.**

⛔ **AND THE CENSUS ITSELF WAS THE INCIDENT.** The first version probed every
script by INVOKING it with a bogus flag. That is what started the profiler above.
**A census that invokes its subjects is not read-only** — this gate is therefore
STATIC and reads source, never runs it.
[[feedback-a-probe-must-create-its-condition]] [[feedback-make-the-probe-cheap]]

## WHAT COUNTS AS PROTECTED
* `argparse` with `.parse_args()`, under no condition — refuses unknown flags by construction.
  `.parse_known_args()` does NOT count: it swallows them, which is the defect.
* a call to `portable.strict_flags(__file__)` before any work.

## WHAT IS NOT A SCRIPT, AND IS PRINTED AS EXCLUDED (D533, row 238, 2026-12-09)
* a DATA MODULE: its docstring and one or more `NAME = <literal>` lines and nothing else
  (`data_only` below). Run as a script it binds names and stops, so there is no main
  path for a flag to reach. The Z3 byte tables (`hwprobe/*_bytes.py`, written by each
  `mk_*_rows.py --bytes`) are this shape, and the gate had two states for three kinds
  of file: it scored them unprotected and reddened CI's build job on the Z3 stack
  (ci.yml run 48462408336). The rule is narrow on purpose: an import, a call, a def,
  an `if`, or a non-literal value anywhere at top level makes the file a script again.
  Every excluded file is NAMED in the verdict line, so the exclusion can be read.

## A FILE KEPT EQUAL WITH OTHER REPOSITORIES (row 407, 2026-12-23)
* `SIBLING` below: a script that refuses an unknown word by its own code, which this gate cannot recognise, and that must
  not be changed here alone. It is exempt BY ITS BYTES: the refusal was driven at that blob (rc 2), and a file with any
  other bytes is unprotected again. It is named in the verdict line.

## ⚠️ WHAT THIS GATE DOES NOT CLAIM
It checks that a REFUSAL MECHANISM IS PRESENT, not that it is correctly placed.
A `strict_flags` call sitting after an expensive block would pass here and still
run the block, and so would one in a function that nothing calls. Placement is a reader's job, but for a call
under a condition, which counts for none (`always`); this catches the population that has
no mechanism at all, which is the one that was 32 scripts wide this morning.
**Stated so the green is not read wider than it is measured.**

## NO LIST EXCUSES A SCRIPT (D672, row 418, 2026-12-23)
There was one, `flag_strictness_baseline.txt`, for the scripts accepted without a refusal. It
said that it may only shrink, and nothing asked: a row written in the same change as a new
script made it CLEAN, and a row whose script had its refusal again was a remark in a green line,
there to hide the day the script lost it. The list has been empty since every script refuses,
so it is gone, and so is the flag that wrote it. SIBLING is not such a list: its row holds for one file at its pinned bytes.
"""
import hashlib
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

if __name__ == "__main__":
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from portable import strict_flags, utf8_stdio
    utf8_stdio()
    strict_flags(__file__)


def protected(src: str) -> bool:
    """⛔⛔ BY CALLS IN THE SYNTAX TREE, NOT BY SUBSTRINGS (2026-09-13). This was
    `"strict_flags(__file__)" in src`, so a guard that sat INSIDE A DOCSTRING counted: three
    scripts carried it there, the gate printed "CLEAN — 53 of 53", and `ku_kind_plants.py`
    handed a bogus flag ran its whole plant job (rc 0) while the census began profiling.
    ⇒ 🔑 A GATE THAT MATCHES THE TEXT OF A CALL CERTIFIES A CITATION OF THE CALL. A file
    that does not parse is unprotected: nothing about it can be read."""
    import ast
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return False
    over = {c: n for n in ast.walk(tree) for c in ast.iter_child_nodes(n)}

    def always(n):
        """Is the call made on every run as a script: under no condition but `if __name__ == "__main__":`, in no loop, no other expression
        and no self-test? (Row 550, item 117: 61 scripts make it under that `if`, and with the `if` turned over each of them read as protected.)"""
        while n in over:
            below, n = n, over[n]
            if isinstance(n, ast.If) and not (below in n.body and ast.unparse(n.test) == "__name__ == '__main__'"):
                return False
            if isinstance(n, (ast.IfExp, ast.BoolOp, ast.Lambda, ast.While, ast.For)) or isinstance(n, ast.FunctionDef) and "selftest" in n.name:
                return False
        return True
    calls = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Call):
            f = n.func
            name = f.id if isinstance(f, ast.Name) else f.attr if isinstance(f, ast.Attribute) else ""
            if (name in ("strict_flags", "_strict_flags") and n.args
                    and isinstance(n.args[0], ast.Name) and n.args[0].id == "__file__" and always(n)):
                return True
            if name != "parse_args" or always(n):
                calls.add(name)
    return "parse_args" in calls and "parse_known_args" not in calls


def odd_main(src: str):
    """The line of the first `if` that asks `__name__` for anything but `== "__main__"`, alone or in front of an `and`, or None. With that `if` turned over a script
    does nothing and exits 0: a gate that never runs, and green (row 550, item 117)."""
    import ast
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return None     # `protected` has refused it
    return next((n.lineno for n in ast.walk(tree) if isinstance(n, ast.If) and any(isinstance(x, ast.Name) and x.id == "__name__" for x in ast.walk(n.test))
                 and ast.unparse(n.test.values[0] if isinstance(n.test, ast.BoolOp) and isinstance(n.test.op, ast.And) else n.test) != "__name__ == '__main__'"), None)


def data_only(src: str) -> bool:
    """True only for a DATA MODULE: an optional docstring, then one or more assignments of a
    LITERAL to a plain name, and nothing else at top level. `ast.literal_eval` decides what a
    literal is (strings, numbers, tuples, lists, dicts, sets, booleans, None), so the value
    runs no code. Such a file has no main path, so the flag question does not apply to it.
    ⛔ NARROW BY DESIGN: an import, a call, a def, an `if __name__ ...` block, a subscript or
    attribute target, or an empty file is NOT data. A wider rule ("no `__main__` block")
    would excuse a script whose job runs at top level, which is the defect this gate exists
    for; the selftest plants each of those shapes and a mutant with the wider rule reds."""
    import ast
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return False
    body = list(tree.body)
    if (body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant)
            and isinstance(body[0].value.value, str)):
        body = body[1:]
    if not body:
        return False
    for n in body:
        if not (isinstance(n, ast.Assign) and all(isinstance(t, ast.Name) for t in n.targets)):
            return False
        try:
            ast.literal_eval(n.value)
        except (ValueError, TypeError, SyntaxError, MemoryError, RecursionError):
            return False
    return True


def classify(src: str) -> str:
    """One of three states: `protected` (a refusal this gate recognises), `data` (no main
    path: `data_only`), or `unprotected`. The first two are disjoint by construction
    (protection needs a call; data admits none), and the selftest checks that over every
    tracked file, so the order of the tests below decides nothing."""
    if protected(src):
        return "protected"
    return "data" if data_only(src) else "unprotected"


SIBLING = {     # path: the git blob at which an unknown flag was driven and refused
    "scripts/push_shapes_test.py": "44d85a666e4272da1b414d570b70a10fd8f9ab9f",     # `--bogus`: "no case named ['--bogus']", rc 2
}


def sibling(rel, raw):
    return SIBLING.get(rel) == hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest()


def lost_siblings(tracked, sib=None):
    """The exempt paths that are tracked no more: their row would wait, unseen, for whatever file takes the name next."""
    return sorted(set(SIBLING if sib is None else sib) - set(tracked))


def population():
    """Every TRACKED .py in the repository, from git — the AUTHORITY, not a glob.

    ⛔⛔ THIS GATE SCANNED `scripts/*.py` AND REPORTED "62 of 62 — the baseline is EMPTY,
    which is the strongest form". That sentence was true and its population was 62 of the
    repository's 67 tracked `.py` files. The five it omitted are `hwprobe/`'s, and when they were
    driven, TWO of them executed their main job on an unknown flag: `rows_on_x86isa.py` printed a
    486-line comparison and exited 0, and `mk_rows.py` printed 514 lines of generated C — with the
    bogus flag echoed into the artifact's own `GENERATED by ...` provenance comment. A third,
    `mk_anchors.py`, refused correctly through a HAND-ROLLED copy this gate cannot recognise, so
    it read as unprotected once the population was widened.
    ⇒ 🔑 A COVERAGE LINE IS ONLY AS WIDE AS THE PATTERN THAT BUILT ITS POPULATION, AND
    "n of n" NAMES THE NUMERATOR AND THE DENOMINATOR WHILE SAYING NOTHING ABOUT THE SCOPE OF
    EITHER. Deriving the list from git makes a new directory of scripts visible the day it lands
    rather than the day someone remembers this glob.
    ⚠️ If git cannot answer (a source tarball, a foreign checkout) this REFUSES rather than
    falling back to the old glob: a silent narrowing is the defect itself."""
    import subprocess
    r = subprocess.run(["git", "ls-files", "*.py"], cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0 or not r.stdout.strip():
        raise SystemExit("⛔ check_flag_strictness: `git ls-files '*.py'` gave nothing, so the "
                         "population cannot be derived from the authority. REFUSING rather than "
                         "falling back to a glob — a narrowed population is exactly the defect "
                         "this gate was widened to fix.")
    return sorted(r.stdout.split())


def scan(scripts_dir=None):
    """[(path, state)] for every tracked .py, or for a directory when one is given; the state
    is `classify`'s: protected, data or unprotected."""
    import pathlib
    if scripts_dir is not None:
        d = pathlib.Path(scripts_dir)
        return [(p.name, classify(p.read_text(encoding="utf-8"))) for p in sorted(d.glob("*.py"))]
    out = []
    for rel in population():
        with open(os.path.join(ROOT, rel), "rb") as fh:
            raw = fh.read()
        state = classify(raw.decode("utf-8"))
        out.append((rel, "sibling" if state == "unprotected" and sibling(rel, raw) else state))
    return out


def selftest() -> int:
    bad = []

    def ok(c, w):
        print(f"   {'ok  ' if c else '⛔ FAIL'} {w}")
        if not c:
            bad.append(w)

    ok(protected('x = 1\nstrict_flags(__file__)\n'), "a strict_flags call counts as protected")
    main = 'if __name__ == "__main__":\n    '
    ok(protected(main + 'strict_flags(__file__)\n'), "and so does one under `if __name__ == \"__main__\":`")
    for what, src in (("under that `if`, turned over", main.replace("==", "!=") + 'strict_flags(__file__)\n'), ("under `not` of it", main.replace("if ", "if not ") + 'strict_flags(__file__)\n'),
                      ("in its `else`", main + 'pass\nelse:\n    strict_flags(__file__)\n'), ("under another condition", 'if "--x" in sys.argv:\n    strict_flags(__file__)\n'),
                      ("under one inside that `if`", main + 'if len(sys.argv) > 2:\n        strict_flags(__file__)\n'), ("behind an `and`", 'x and strict_flags(__file__)\n'),
                      ("in a loop that may not run", 'for a in sys.argv[2:]:\n    strict_flags(__file__)\n'), ("in a self-test", 'def selftest():\n    strict_flags(__file__)\n')):
        ok(not protected(src), f"⛔ a strict_flags call {what} is NOT protection")
    ok([odd_main(main + "sys.exit(main())\n"), odd_main("x = 1\n" + main.replace("==", "!=") + "sys.exit(main())\n"), odd_main(main.replace("if ", "if not ") + "sys.exit(main())\n"),
        odd_main("if __name__ == \"main\":\n    main()\n"), odd_main("print(__name__)\nif x:\n    main()\n"), odd_main('if __name__ == "__main__" and x:\n    main()\n'),
        odd_main('if __name__ == "__main__" or x:\n    main()\n'), odd_main('if __name__ != "__main__" and x:\n    main()\n')] == [None, 2, 1, 1, None, None, 1, 1], "⛔ an `if` that asks `__name__` for another thing is named by its line")
    ok(protected('import argparse\nap.parse_args()\n'), "argparse .parse_args() counts")
    ok(protected('import argparse\ndef main():\n    ap.parse_args()\nif __name__ == "__main__":\n    main()\n'), "argparse .parse_args() in main() counts")
    for what, src in (("in `if False:`", 'import argparse\nif False:\n    ap.parse_args()\n'), ("in a self-test", 'import argparse\ndef selftest():\n    ap.parse_args()\n')):
        ok(not protected(src), f"⛔ a .parse_args() {what} is NOT protection")
    ok(not protected('import argparse\nap.parse_known_args()\n'),
       "⛔ .parse_known_args() does NOT count — it SWALLOWS unknown flags, which is the defect")
    ok(not protected('if "--selftest" in sys.argv:\n    pass\n'),
       "the sys.argv idiom alone is NOT protection — this is the 22-script population")
    ok(not protected('print("hello")\n'), "a script with no flag handling at all is unprotected")
    # ⛔ A MIXED FILE: argparse present but parse_known_args used somewhere is the
    #    trap — the presence of the word `argparse` must not be the test.
    ok(not protected('import argparse\nap.parse_args()\nb.parse_known_args()\n'),
       "argparse + parse_known_args ANYWHERE is unprotected — presence of the "
       "module is not the test")
    # ⛔ THE ARMS FOR THE INCIDENT THAT MOVED THIS TO THE SYNTAX TREE: text that NAMES the call.
    ok(not protected('"""doc\nif __name__ == "__main__":\n    strict_flags(__file__)\n"""\nx = 1\n'),
       "⛔ a strict_flags call INSIDE A DOCSTRING is NOT protection (2026-09-13: three scripts, rc 0 on a bogus flag)")
    ok(not protected('# strict_flags(__file__)\nx = 1\n'), "a strict_flags call in a COMMENT is NOT protection")
    ok(not protected('import argparse\nhelp = "use ap.parse_args()"\n'),
       "`.parse_args()` inside a STRING is NOT protection")
    ok(not protected('strict_flags(__file__\n'), "a file that does not PARSE is not protected")
    # D533 (row 238): the third state. The accepting arm is the byte tables' own shape; every
    # refusing arm is a shape a wider rule ("no __main__ block", "only assignments") would pass.
    table = '"""GENERATED by mk_x_rows.py --bytes."""\nBYTES = {\n    "a": "62f2",\n    "b": "62e2",\n}\n'
    ok(data_only(table) and classify(table) == "data",
       "a docstring and a dict-literal assignment (the Z3 byte tables' shape) is DATA")
    ok(data_only('X = 1\nY = ("a", [1, 2], {3: None}, -4)\n'), "several literal assignments, no docstring, are DATA")
    ok(not data_only(table + 'print(len(BYTES))\n'), "⛔ a top-level CALL after the table is NOT data")
    ok(not data_only('import os\nX = 1\n'), "⛔ an IMPORT is NOT data (it runs code)")
    ok(not data_only('X = dict(a=1)\n'), "⛔ an assignment whose value is a CALL is NOT data")
    ok(not data_only('X = 1\nif __name__ == "__main__":\n    run()\n'),
       "⛔ a literal module WITH a __main__ block is NOT data (it has a main path)")
    ok(not data_only('X = 1\ndef main():\n    pass\n'), "⛔ a DEF is NOT data")
    ok(not data_only('X = {}\nX["a"] = 1\n'), "⛔ a SUBSCRIPT target is NOT data")
    ok(not data_only('X = Y\n'), "⛔ a NAME as the value is NOT data (not a literal)")
    ok(not data_only('') and not data_only('"""doc only."""\n'),
       "⛔ an EMPTY file and a docstring-only file are NOT data (the rule needs an assignment)")
    ok(not data_only('X = 1\n=\n'), "⛔ a file that does not PARSE is NOT data")
    ok(classify('print("hello")\n') == "unprotected", "an unguarded script with a call is `unprotected`")
    both = []
    for rel in population():
        with open(os.path.join(ROOT, rel), encoding="utf-8") as fh:
            src = fh.read()
        if protected(src) and data_only(src):
            both.append(rel)
    ok(not both, f"no tracked file is both protected and data (the states are disjoint){': ' + ', '.join(both) if both else ''}")
    ok(scan() and all(isinstance(t, tuple) for t in scan()),
       "CONTROL — scan() reads the real scripts directory and returns rows")
    ok({s for _, s in scan()} <= {"protected", "data", "unprotected", "sibling"},
       "every row's state is one of the four named states")
    ok(lost_siblings(["a.py", "b.py"], {"b.py": "0", "gone.py": "0"}) == ["gone.py"] and lost_siblings(["b.py"], {"b.py": "0"}) == [],
       "⛔ an exempt path that is tracked no more is named, and one that is tracked is not")
    ok(not lost_siblings(population()), "every path in SIBLING is a tracked file")
    for rel in sorted(set(SIBLING) & set(population())):
        with open(os.path.join(ROOT, rel), "rb") as fh:
            raw = fh.read()
        ok(sibling(rel, raw) and classify(raw.decode("utf-8")) == "unprotected", f"{rel} is exempt at its pinned bytes, and needs to be")
        ok(not sibling(rel, raw + b"\n") and not sibling("scripts/other.py", raw), "⛔ one byte more, or another path, and it is not exempt")
    pop = [n for n, _ in scan()]
    ok(any(n.startswith("hwprobe/") for n in pop),
       "the population reaches OUTSIDE scripts/ — hwprobe/ is in it (the 62-of-67 defect)")
    ok(len(pop) == len(population()),
       "every tracked .py is scanned — the row count equals the authority's")

    # the gate's own verdict, on rows made here: one script without a refusal is red whatever else stands, and it is named
    import contextlib
    import io
    for rows, want in (([("a.py", "protected"), ("b.py", "data")], 0), ([("a.py", "protected"), ("new.py", "unprotected")], 1),
                       ([("new.py", "unprotected"), ("other.py", "unprotected")], 1), ([], 2), ([("a.py", "protected"), ("c.py", "?")], 2),
                       ([("a.py", "protected"), ("sib.py", "sibling")], 0), ([("sib.py", "sibling"), ("new.py", "unprotected")], 1)):
        said = io.StringIO()
        with contextlib.redirect_stdout(said):
            rc = verdict(rows)
        ok(rc == want and ("new.py" in said.getvalue()) == (want == 1), f"the verdict on {rows}: rc {rc}")

    with contextlib.redirect_stdout(io.StringIO()):
        ok(verdict([("a.py", "protected")], lambda rows: ["x"]) == 1, "a finding on the files is red where every script refuses")
    ok(tree_findings([(n, "") for n in population() if n not in SIBLING]) == [f"{len(SIBLING)} row(s) of SIBLING name a file that is not tracked: {', '.join(sorted(SIBLING))}. Take the row out."]
       and tree_findings([(n, "") for n in population()]) == [], "the files' findings: none on the tree, and an exempt path that is gone is one")
    # and the command's own exit code is that verdict
    real, argv = globals()["scan"], sys.argv
    try:
        globals()["scan"], sys.argv = (lambda: [("new.py", "unprotected")]), argv[:1]
        with contextlib.redirect_stdout(io.StringIO()):
            rc = globals()["main"]()      # `main` is a text in this function
    finally:
        globals()["scan"], sys.argv = real, argv
    ok(rc == 1, f"main() returns the verdict: rc {rc} on one script without a refusal")

    if bad:
        return 1
    print("check_flag_strictness SELF-TEST: OK (strict_flags and argparse both count; "
          "parse_known_args refused as protection; the bare sys.argv idiom refused; a "
          "mixed file refused; a literal-only data module is the third state and nine "
          "refusing arms keep it narrow; scan drives the real directory)")
    return 0


def main() -> int:
    if "--selftest" in sys.argv or "--self-test" in sys.argv:
        return selftest()
    return verdict(scan(), tree_findings)


def tree_findings(rows):
    """What is read off the files themselves, not off a row's state."""
    odd = []
    for n, _ in rows:
        with open(os.path.join(ROOT, n), encoding="utf-8") as fh:
            at = odd_main(fh.read())
        odd += [f"{n}:{at}"] if at else []
    lost = lost_siblings([n for n, _ in rows])
    return ([f"{len(odd)} `if` that asks `__name__` for something else than `== \"__main__\"`, so the script may do nothing and exit 0: {', '.join(odd)}"] if odd else []) + (
        [f"{len(lost)} row(s) of SIBLING name a file that is not tracked: {', '.join(lost)}. Take the row out."] if lost else [])


def verdict(rows, more=lambda rows: []) -> int:
    """`more`: what else can be a finding; asked when every script refuses."""
    odd = sorted({s for _, s in rows} - {"protected", "data", "unprotected", "sibling"})
    if not rows or odd:
        print(f"⛔ flag-strictness gate: REFUSED, {f'states this does not know: {odd}' if odd else 'no script was read'}")
        return 2
    unprotected = [n for n, s in rows if s == "unprotected"]
    data = [n for n, s in rows if s == "data"]
    excluded = (f"{len(data)} data module(s) with no main path EXCLUDED, each named: "
                f"{', '.join(data)}" if data else "0 data modules excluded")
    sib = [n for n, s in rows if s == "sibling"]
    if sib:
        excluded += f"; {len(sib)} exempt at its pinned bytes: {', '.join(sib)}"
    if unprotected:
        # ⚠️ THE CLAIM IS ABOUT WHAT THIS GATE CAN SEE, NOT ABOUT WHAT THE SCRIPT DOES. It reads
        # the AST for `strict_flags` or argparse; it does not RUN anything. When the population
        # was widened to the whole tracked tree it named four hwprobe scripts, and driving all
        # four showed only TWO actually ran their main path (486 and 514 lines, rc 0) — a third
        # refused through a hand-rolled copy, and a fourth takes no flags at all. Saying "will
        # RUN THEIR MAIN PATH" would have been a behavioural verdict the gate never measured.
        print(f"⛔ flag-strictness gate: {len(unprotected)} script(s) have no unknown-flag refusal this "
              f"gate can recognise, so an unknown flag may reach their main path:\n")
        for n in sorted(unprotected):
            print(f"    {n}")
        print("\n  Add `strict_flags(__file__)` (see scripts/portable.py) before any work, "
              "or use argparse with .parse_args().")
        print(f"  (also seen: {excluded})")
        return 1
    for finding in more(rows):
        print(f"⛔ flag-strictness gate: {finding}")
        return 1
    print(f"flag-strictness gate: CLEAN — each of {len(rows) - len(data) - len(sib)} scripts refuses an unknown flag; {excluded}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
