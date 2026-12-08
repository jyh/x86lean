#!/usr/bin/env python3
"""WHICH INSTRUCTION CONSTRUCTORS A THEOREM STATES `step`'S EFFECT FOR — derived, for the README to quote.

WHY (STATUS row 206, D504). README.md said "every form has a theorem stating its effect as an equation on the
state record". Measured at master 098d819, theorems in `X86/` apply `step` to an instruction built with 77 of the
159 constructors of `Op`, and the other 82 (movbe, bextr, cmpxchg8b, the scalar SSE arithmetic, ptest, pcmpstr,
the MMX shifts, …) appear on no `step` application in any theorem. A count typed into the README goes stale the
day a constructor or a theorem is added, so the README's numbers are read from this census by
`check_readme_snapshot.py`.

THE CLASSES, per constructor, the strongest any theorem's STATEMENT gives it:
  EQ     `step ⟨.c …⟩ s = …`                      the whole post-state, as an equation
  FIELD  `(step ⟨.c …⟩ s).f = …`, f not `stopped`  one component of the post-state
  STOP   `(step ⟨.c …⟩ s).stopped = …` only        whether the step halts, nothing about values
  ALIAS  `step ⟨.c …⟩ s = step ⟨.d …⟩ s` only      the step equals another form's; no post-state is stated
  NONE   no theorem has `step ⟨.c …⟩` on the LEFT of an equation
Only the left side of an equation classifies (kent's read of D504): an application on an alias's right side or inside
a hypothesis raises no class.
A constructor counts once its FIRST theorem lands: a theorem may fix an operand shape (`step_mov_reg_reg`) or a
kind, or assume a hypothesis, so a class says "for at least one form of the constructor", never "for every form".
`vex` carries every VEX form, so its count of theorems is reported on its own.

⚠️ LIMIT, printed with every result: a regex over each statement's text (from `theorem` to its first `:=`), not
Lean's elaborated types, and it errs BOTH ways: a theorem that states `step i s` with `i` fixed by a hypothesis is
not seen, and a `step ⟨.c …⟩` inside a hypothesis counts as if it were the conclusion (at master 098d819 one theorem
does, `call_ret`, and `call` is EQ by other conclusions, so the 77 is unchanged).

Usage: step_theorem_census.py [--list] [--selftest]
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIMIT = ("LIMIT: a regex over theorem statements in X86/*.lean, not elaborated types; `step i s` with `i` fixed by "
         "a hypothesis is not seen, and `step` inside a hypothesis counts as a conclusion; a class means at least one form "
         "of the constructor, not every form")
RANK = {"EQ": 4, "FIELD": 3, "STOP": 2, "ALIAS": 1}
APP = re.compile(r"step\s*⟨\s*\.([A-Za-z_][A-Za-z0-9_']*)((?:[^⟨⟩]|⟨[^⟨⟩]*⟩)*)⟩\s*(\w+)\s*(\)?)")


def op_constructors(syntax_text):
    lines = syntax_text.split("\n")
    start = [i for i, l in enumerate(lines) if re.match(r"^inductive Op where", l)]
    if len(start) != 1:
        raise ValueError(f"expected one `inductive Op where`, found {len(start)}")
    out = []
    for l in lines[start[0] + 1:]:
        if re.match(r"^\S", l) and not l.startswith("--"):
            break
        m = re.match(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_']*)", l)
        if m:
            out.append(m.group(1))
    if not out or len(out) != len(set(out)):
        raise ValueError(f"`inductive Op` parsed to {len(out)} constructors, {len(set(out))} distinct")
    return out


def classify(texts):
    """{ctor: rank} and {ctor: number of theorems naming it} over an iterable of Lean source texts."""
    best, nthm, names = {}, 0, {}
    for txt in texts:
        for name, body in re.findall(r"(?ms)^(?:private\s+|protected\s+)?theorem\s+(\S+)(.*?):=", txt):
            nthm += 1
            flat = " ".join(body.split())
            for m in APP.finditer(flat):
                c, paren, rest = m.group(1), m.group(4), flat[m.end():]
                # Only the LEFT side of an equation classifies: `step ⟨.c …⟩ s = …` or `(step ⟨.c …⟩ s).f = …`. An
                # application anywhere else (the right side of an alias, an argument inside a hypothesis) is OTHER and
                # raises no class: it read FIELD before kent's read of D504, which made `vex` FIELD by an alias's RHS.
                cls = "OTHER"
                if paren:
                    fm = re.match(r"\s*\.([A-Za-z_][A-Za-z0-9_]*)[^=]*?=", rest)
                    if fm:
                        cls = "STOP" if fm.group(1) == "stopped" else "FIELD"
                elif re.match(r"\s*=\s*\(?\s*step\s*⟨", rest):
                    cls = "ALIAS"       # kent's MED on D504: `step ⟨.c …⟩ s = step ⟨.d …⟩ s` states no post-state
                elif re.match(r"\s*=", rest):
                    cls = "EQ"
                best[c] = max(best.get(c, 0), RANK.get(cls, 0))
                names.setdefault(c, set()).add(name)
    return best, nthm, {c: len(v) for c, v in names.items()}


def census(root=ROOT):
    syn = open(os.path.join(root, "X86", "Syntax.lean"), encoding="utf-8").read()
    ctors = op_constructors(syn)
    d = os.path.join(root, "X86")
    files = sorted(f for f in os.listdir(d) if f.endswith(".lean"))
    best, nthm, nnames = classify(open(os.path.join(d, f), encoding="utf-8").read() for f in files)
    inv = {v: k for k, v in RANK.items()}
    cls = {c: inv.get(best.get(c, 0), "NONE") for c in ctors}
    count = {k: sum(1 for c in ctors if cls[c] == k) for k in ("EQ", "FIELD", "STOP", "ALIAS", "NONE")}
    return {"constructors": len(ctors), "with_theorem": len(ctors) - count["NONE"], "count": count, "class": cls,
            "theorems": nthm, "files": len(files), "vex_theorems": nnames.get("vex", 0),
            "strays": sorted(set(best) - set(ctors))}


def selftest():
    """Each class reached by a planted statement, and the always-wrong arm: a plant the census must NOT count."""
    syn = "inductive Op where\n  | a (x : Nat)\n  | b\n  | c\n  | d\n  | e\n  | f\n  | g\nderiving Repr\n"
    lean = "\n".join([
        "theorem t1 (h : Live s) : step ⟨.a x, len⟩ s = { s with rip := 0 } := by simp",
        "theorem t2 (h : Live s) :\n    (step ⟨.b, len⟩ s).rip = s.rip + 1 := by simp",
        "theorem t3 : (step ⟨.c, len⟩ s).stopped = true := by simp",
        "theorem t4 : (step ⟨.c, len⟩ s).stopped = false := by simp",
        "-- theorem t5 : step ⟨.d, len⟩ s = s := by simp   (a line comment: `theorem` must open its line)",
        "def notATheorem : step ⟨.e, len⟩ s = s := rfl",
        "theorem t6 (h : Live s) : step ⟨.f, len⟩ s = step ⟨.g, len⟩ s := by simp",
    ])
    ctors = op_constructors(syn)
    best, nthm, _ = classify([lean])
    inv = {v: k for k, v in RANK.items()}
    got = {c: inv.get(best.get(c, 0), "NONE") for c in ctors}
    want = {"a": "EQ", "b": "FIELD", "c": "STOP", "d": "NONE", "e": "NONE", "f": "ALIAS", "g": "NONE"}
    ok = True
    for c in ctors:
        good = got[c] == want[c]
        ok &= good
        print(f"  {'✔' if good else '✖'} .{c}: {got[c]} (want {want[c]})")
    try:
        op_constructors(syn.replace("  | b\n", "  | a\n"))
        print("  ✖ a duplicated constructor was accepted"); ok = False
    except ValueError:
        print("  ✔ a duplicated constructor refuses")
    import subprocess
    for flag in ("--self-test", "--no-such-flag-xyz"):
        r = subprocess.run([sys.executable, os.path.abspath(__file__), flag], capture_output=True, text=True)
        good = r.returncode == 2 and "Op constructors:" not in r.stdout
        ok &= good
        print(f"  {'✔' if good else '✖'} an unknown flag {flag} refuses rc 2 and prints no census (rc {r.returncode})")
    print(("✅ step_theorem_census selftest: every class reached, the def and the comment not counted"
           if ok else "⛔ step_theorem_census selftest FAILED"))
    return 0 if ok else 1


KNOWN_FLAGS = {"--list", "--selftest"}


def refuse_unknown(argv):
    """kent's LOW-1 on D504: a flag that does not bind ran the census and exited 0, so `--self-test` (another
    script's spelling) printed a census and read as a passing selftest. Any argument outside KNOWN_FLAGS refuses, rc 2."""
    bad = [a for a in argv if a not in KNOWN_FLAGS]
    if bad:
        print(f"⛔ step_theorem_census.py: unknown argument(s) {bad}; it takes {sorted(KNOWN_FLAGS)} only. "
              f"REFUSED rather than running the census.", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    rc = refuse_unknown(sys.argv[1:])
    if rc:
        sys.exit(rc)
    if "--selftest" in sys.argv:
        sys.exit(selftest())
    r = census()
    c = r["count"]
    print(f"Op constructors: {r['constructors']}; with a theorem applying `step` to them: {r['with_theorem']} "
          f"(EQ {c['EQ']} · FIELD {c['FIELD']} · STOP {c['STOP']} · ALIAS {c['ALIAS']}); NONE {c['NONE']}; `vex` named by "
          f"{r['vex_theorems']} theorem(s); {r['theorems']} theorems parsed in {r['files']} files")
    if r["strays"]:
        print(f"⛔ names on a `step` application that are not Op constructors: {r['strays']}")
        sys.exit(1)
    if "--list" in sys.argv:
        for k, v in r["class"].items():
            print(f"  {k} {v}")
    print(LIMIT)
