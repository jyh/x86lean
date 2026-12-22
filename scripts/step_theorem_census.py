#!/usr/bin/env python3
"""WHICH INSTRUCTION CONSTRUCTORS A THEOREM STATES `step`'S EFFECT FOR — derived, for the README to quote.

WHY (STATUS row 206, D504). README.md said "every form has a theorem stating its effect as an equation on the
state record". Measured at master 098d819, theorems in `X86/` apply `step` to an instruction built with 83 of the
159 constructors of `Op`, and the other 76 (movbe, cmpxchg8b, the scalar SSE arithmetic, ptest, pcmpstr, the MMX
shifts, …) appear on the left of no `step` equation in any theorem. A count typed into the README goes stale the day
a constructor or a theorem is added, so the README's numbers are read from this census by `check_readme_snapshot.py`.

THE CLASSES, per constructor, the strongest any theorem's TYPE gives it:
  EQ     `step ⟨.c …⟩ s = …`                      the whole post-state, as an equation
  FIELD  `(step ⟨.c …⟩ s).f = …`, f not `stopped`  part of the post-state (one or several components)
  HALT   `step ⟨.c …⟩ s = s.halt …` only           the whole post-state, but only of a case in which the step halts (D638 §5);
         or `= { s with ms := some … }`, the same thing written out (math's read, 12-22: a refused division had put `muldiv` in EQ)
  STOP   `(step ⟨.c …⟩ s).stopped = …` only        whether the step halts, nothing about values
  ALIAS  `step ⟨.c …⟩ s = step ⟨.d …⟩ s` only      the step equals another form's; no post-state is stated
  NONE   no theorem has `step ⟨.c …⟩` on the LEFT of an equation in its type
Only the left side of an equation classifies: an application on an alias's right side raises no class.
HALT stands BELOW FIELD: an equation for the state in which a form faults says nothing about what the form does when it runs. Until
D638 there was no such class. Row 373 restated the alignment faults from STOP to `= s.halt (…)`, and 15 constructors rose to EQ by
that alone; the README's "so what those forms do not change is proved unchanged" would have been said of them.
Five constructors halt in EVERY case (`ALWAYS`), so an equation of the halt is all that they do, and they stay EQ.
A constructor counts once its FIRST theorem lands: a theorem may fix an operand shape (`step_mov_reg_reg`) or a
kind, or assume a hypothesis, so a class says "for at least one form of the constructor", never "for every form".
`vex` carries the VEX-encoded vector forms (the VEX-encoded BMI instructions have constructors of their own),
so its count of theorems is reported on its own.

HOW A THEOREM IS READ (kent's reads of D504 §5 and §6): the file is masked first (check_prose_lean.lean_mask:
comments and strings blanked, offsets kept), so a commented-out theorem raises nothing. A `theorem` or `lemma` head
may carry an attribute (`@[simp] theorem`). Only its TYPE is read: from the first depth-0 `:` after the binders to
the proof's `:=`, skipping a `:=` that closes a `let`/`have` binding inside the type. So a binder's hypothesis raises
nothing. The regex this replaced missed `@[simp] theorem` and `let f := (step …)` statements, read comment lines as
theorems and classified binder hypotheses; it printed 77 and FIELD 18 where this prints 83 and 24.

⚠️ LIMIT, printed with every result: a parse of statement text, not Lean's elaborated types. A theorem that states
`step i s` with `i` fixed by a hypothesis is not seen, and a `step` equation in an implication's PREMISE inside the type
counts as if it were the conclusion.

Usage: step_theorem_census.py [--list] [--selftest]
"""
# The repository's unknown-flag guard, the form `check_flag_strictness.py` recognises; `refuse_unknown` below is the
# exact one (it names the two flags), and it stays.
if __name__ == "__main__":
    import os as _os, sys as _sys
    _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
    from portable import strict_flags as _strict_flags
    _strict_flags(__file__)

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIMIT = ("LIMIT: a parse of each theorem's type in X86/*.lean (comments masked, binders skipped), not elaborated types; "
         "`step i s` with `i` fixed by a hypothesis is not seen, and an implication's premise inside the type counts as a "
         "conclusion; a class means at least one form of the constructor, not every form")
RANK = {"EQ": 5, "FIELD": 4, "HALT": 3, "STOP": 2, "ALIAS": 1}
HALTS = re.compile(r"\s*=\s*\(?\s*\w+\.halt\b")                 # of a named state: nothing but the halt is new
HALTS_CHANGED = re.compile(r"\s*=\s*\(?\s*\((?:[^()]|\([^()]*\))*\)\.halt\b")     # of an expression, which has changed something first
STOPS = re.compile(r"\s*=\s*\{\s*\w+\s+with\s+(?:[^{}]*,\s*)?ms\s*:=\s*some\b")
ALWAYS = ("hlt", "incssp", "ud1", "ud2", "int3")     # no case of these runs on: D635, D636 §3.4, D448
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


DECL = re.compile(r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*\n?[ \t]*)?(?:private[ \t]+|protected[ \t]+)?(?:theorem|lemma)[ \t]+(\S+)")


def statement_type(code, start):
    """The TYPE of the declaration whose name ends at `start`: from the first depth-0 `:` after the binders to the
    proof's `:=`. A `:=` that closes a `let`/`have` binding inside the type is skipped (kent's read of D504 §5: a
    `let f := (step …).flags` statement was cut at the let). `code` has comments and strings masked."""
    depth, i, n, colon, pending = 0, start, len(code), None, 0
    while i < n:
        c = code[i]
        if c in "([{\u27e8":
            depth += 1
        elif c in ")]}\u27e9":
            depth = max(0, depth - 1)
        elif depth == 0:
            if code.startswith(":=", i):
                if pending:
                    pending -= 1
                    i += 2
                    continue
                return code[(colon + 1) if colon is not None else start:i]
            if c == ":" and colon is None:
                colon = i
            elif colon is not None and re.match(r"(let|have)\b", code[i:i + 5]) and not (code[i - 1].isalnum() or code[i - 1] in "_'."):
                pending += 1
        i += 1
    return code[(colon + 1) if colon is not None else start:]


def classify(texts):
    """{ctor: rank} and {ctor: number of theorems naming it} over an iterable of Lean source texts. Each text is
    masked first (check_prose_lean.lean_mask: comments and strings blanked, offsets kept), and only each theorem's
    TYPE is read, so a binder's hypothesis and a commented-out theorem raise nothing."""
    import check_prose_lean
    best, nthm, names = {}, 0, {}
    for raw in texts:
        code = check_prose_lean.lean_mask(raw)
        for m in DECL.finditer(code):
            name = m.group(1)
            nthm += 1
            flat = " ".join(statement_type(code, m.end()).split())
            for a in APP.finditer(flat):
                c, paren, rest = a.group(1), a.group(4), flat[a.end():]
                # Only the LEFT side of an equation classifies: `step ⟨.c …⟩ s = …` or `(step ⟨.c …⟩ s).f = …`. An
                # application anywhere else (the right side of an alias) is OTHER and raises no class.
                cls = "OTHER"
                if paren:
                    fm = re.match(r"\s*\.([A-Za-z_][A-Za-z0-9_]*)[^=]*?=", rest)
                    if fm:
                        cls = "STOP" if fm.group(1) == "stopped" else "FIELD"
                elif re.match(r"\s*=\s*\(?\s*step\s*⟨", rest):
                    cls = "ALIAS"       # kent's MED on D504: `step ⟨.c …⟩ s = step ⟨.d …⟩ s` states no post-state
                elif HALTS.match(rest) or STOPS.match(rest):
                    cls = "EQ" if c in ALWAYS else "HALT"
                elif HALTS_CHANGED.match(rest) and c not in ALWAYS:
                    # README's clause for HALT says that nothing else changes; one that has moved RIP first is not that, and it is not EQ
                    raise ValueError(f"{name}: `.{c}` halts from a state already changed, and no class says so; state the halt of `s`, or add a class")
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
    count = {k: sum(1 for c in ctors if cls[c] == k) for k in ("EQ", "FIELD", "HALT", "STOP", "ALIAS", "NONE")}
    return {"constructors": len(ctors), "with_theorem": len(ctors) - count["NONE"], "count": count, "class": cls,
            "theorems": nthm, "files": len(files), "vex_theorems": nnames.get("vex", 0),
            "strays": sorted(set(best) - set(ctors))}


def selftest():
    """Each class reached by a planted statement, and the always-wrong arm: a plant the census must NOT count."""
    syn = ("inductive Op where\n  | a (x : Nat)\n  | b\n  | c\n  | d\n  | e\n  | f\n  | g\n  | h\n  | i\n  | j\n  | k\n  | l\n  | m\n  | n\n  | o\n  | ud2\n"
           "deriving Repr\n")
    lean = "\n".join([
        "theorem t1 (h : Live s) : step ⟨.a x, len⟩ s = { s with rip := 0 } := by simp",
        "theorem t2 (h : Live s) :\n    (step ⟨.b, len⟩ s).rip = s.rip + 1 := by simp",
        "theorem t3 : (step ⟨.c, len⟩ s).stopped = true := by simp",
        "theorem t4 : (step ⟨.c, len⟩ s).stopped = false := by simp",
        "-- theorem t5 : step ⟨.d, len⟩ s = s := by simp   (a line comment: `theorem` must open its line)",
        "def notATheorem : step ⟨.e, len⟩ s = s := rfl",
        "theorem t6 (h : Live s) : step ⟨.f, len⟩ s = step ⟨.g, len⟩ s := by simp",
        # kent's read of D504 §5: each shape below was missed or mis-classed by the regex this replaced.
        "@[simp] theorem t7 (h : Live s) :\n    (step ⟨.h, len⟩ s).regs = s.regs := by simp",
        "theorem t8 (h : Live s) :\n    let f := (step ⟨.i, len⟩ s).flags\n    f.zf = false := by simp",
        "theorem t9 (hx : step ⟨.j, len⟩ s = s) : True := trivial",
        "/- theorem t10 : step ⟨.k, len⟩ s = s := rfl -/",
        # D638 §5: a halt alone; a halt beside a part of the state (the part wins); a halt beside the whole state (the whole wins)
        'theorem t11 (h : Live s) : step ⟨.l, len⟩ s = s.halt (.byDesign "why") := by simp',
        "theorem t12 : (step ⟨.l, len⟩ s).stopped = true := by simp",
        'theorem t13 (h : Live s) : step ⟨.m, len⟩ s = s.halt (.byDesign "why") := by simp',
        "theorem t14 : (step ⟨.m, len⟩ s).flags = s.flags := by simp",
        'theorem t15 (h : Live s) : step ⟨.n, len⟩ s = s.halt (.byDesign "why") := by simp',
        "theorem t16 : step ⟨.n, len⟩ s = { s with rip := 0 } := by simp",
        # the halt written out: of a form that also runs, and of one that never does
        'theorem t17 (h : Live s) : step ⟨.o, len⟩ s = { s with ms := some (.byDesign "why") } := by simp',
        'theorem t18 (h : Live s) : step ⟨.ud2, len⟩ s = { s with ms := some (.byDesign "why") } := by simp',
    ])
    ctors = op_constructors(syn)
    best, nthm, _ = classify([lean])
    inv = {v: k for k, v in RANK.items()}
    got = {c: inv.get(best.get(c, 0), "NONE") for c in ctors}
    want = {"a": "EQ", "b": "FIELD", "c": "STOP", "d": "NONE", "e": "NONE", "f": "ALIAS", "g": "NONE",
            "h": "FIELD", "i": "FIELD", "j": "NONE", "k": "NONE", "l": "HALT", "m": "FIELD", "n": "EQ", "o": "HALT", "ud2": "EQ"}
    ok = True
    for c in ctors:
        good = got[c] == want[c]
        ok &= good
        print(f"  {'✔' if good else '✖'} .{c}: {got[c]} (want {want[c]})")
    # reader-gemini on 7e913242 (MED-1): a constructor with two theorems shows only the stronger, and one of the pair could be read by nothing.
    # So the halts are asked ONE theorem at a time.
    why = '(.byDesign "why")'
    alone = (("a halt of the state itself", f"step ⟨.m, len⟩ s = s.halt {why}", "m", "HALT"),
             ("the same in parentheses", f"step ⟨.m, len⟩ s = (s.halt {why})", "m", "HALT"),
             ("the halt written out", f"step ⟨.m, len⟩ s = {{ s with ms := some {why} }}", "m", "HALT"),
             ("the same with another field first", f"step ⟨.m, len⟩ s = {{ s with rip := 0, ms := some {why} }}", "m", "HALT"),
             ("a halt of a form that never runs", f"step ⟨.ud2, len⟩ s = s.halt {why}", "ud2", "EQ"),
             ("…with RIP moved first, which is all that it does", f"step ⟨.int3, len⟩ s = (s.setRip 1).halt {why}", "int3", "EQ"),
             ("a halt at ONE written-out state, which says nothing of the others", f"step ⟨.m, len⟩ {{}} = ({{}} : Cpu).halt {why}", "m", "NONE"),
             ("a field of a halt", f"(step ⟨.m, len⟩ s).stopped = true", "m", "STOP"))
    for what, stmt, c, cls in alone:
        b, _, _ = classify([f"theorem t (h : Live s) : {stmt} := by simp"])
        g = inv.get(b.get(c, 0), "NONE"); good = g == cls; ok &= good
        print(f"  {'✔' if good else '✖'} alone, {what}: {g} (want {cls})")
    try:
        b, _, _ = classify([f"theorem t (h : Live s) : step ⟨.m, len⟩ s = (s.setRip (s.rip + 1)).halt {why} := by simp"])
        print(f"  ✖ a halt from a state already changed was read as {inv.get(b.get('m', 0), 'NONE')}"); ok = False
    except ValueError as e:
        print(f"  ✔ a halt from a state already changed refuses: {str(e)[:90]}")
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
          f"(EQ {c['EQ']} · FIELD {c['FIELD']} · HALT {c['HALT']} · STOP {c['STOP']} · ALIAS {c['ALIAS']}); NONE {c['NONE']}; `vex` named by "
          f"{r['vex_theorems']} theorem(s); {r['theorems']} theorems parsed in {r['files']} files")
    if r["strays"]:
        print(f"⛔ names on a `step` application that are not Op constructors: {r['strays']}")
        sys.exit(1)
    if "--list" in sys.argv:
        for k, v in r["class"].items():
            print(f"  {k} {v}")
    print(LIMIT)
