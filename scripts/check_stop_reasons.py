#!/usr/bin/env python3
"""scripts/check_stop_reasons.py — row 404: every stop of the model has its reason in a theorem, place by place.

WHY. `step` stops with a reason (`.illegalOperands`, `.unimplemented`, `.byDesign`, `.outsideProgram`), and the differential's records say only
THAT it stopped. A stop whose reason no theorem states can become a different claim (no encoding / not modelled / a fault) and every gate stays
green. D655 closed a census of 59 such reasons by hand; two stops that came after the census had none (RDRAND and RDSEED at 8 bits, D663), and a
reader found them, not a gate. This is the census as a gate.

THE RULE. A PLACE is a stop in a `def` of X86/: the function, the outermost arm that holds it (`.vexmov256 ..`), and the reason. It is HELD when one
ROW of a theorem states the reason, and the row names that arm's constructor, and names the function or the arm of `step` that reaches it. A row is
the smallest tuple that pairs an instruction with the reason, or else the whole declaration. Places that agree in all three need as many rows.
  - An interpolated reason (`s!"v{k.mnemonic} has no load form"`) matches any text in its holes, on both sides.
  - A stop through a named reason (`k.xmmStop`, `X87Op.errRaised`) is held by a row with one of that name's reasons, or with the name itself. Each
    reason of the name's definition has to be stated, as text, somewhere: a theorem that says the name alone follows the definition wherever it goes.
  - A theorem's STATEMENT counts, anywhere in X86/ or Tests/; its proof does not. A `def` of Tests/ that holds a reason counts where a statement names it.
  - DECLARED below: the places that nothing can reach, each with the theorem that says so. A declared place that is gone, or is held, is a finding.

WHAT A GREEN DOES NOT SAY (printed beside it):
  - that the row's claim reaches THIS place: the gate reads text. Two arms with one constructor and one reason are told apart by their number alone.
  - that the state is general, or that nothing was written before the stop: D655's `StopAt` rows say that, and an older pin may be at one state.
  - that a theorem which says only `.stopped = true` is wrong: it holds the stop, and its reason is what is missing. Such a place is printed as such.

Usage: check_stop_reasons.py [--root DIR] [--list] [--selftest]
  rc 0 CLEAN · rc 1 a place without its reason, or a declaration that no longer fits · rc 2 REFUSED: no stop, or a stop that this cannot read
"""
import argparse
import collections
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KINDS = "byDesign|illegalOperands|unimplemented|outsideProgram"
# (function, constructor of the arm, a piece of the reason, the theorem that says that nothing reaches it)
DECLARED = [
    ("stepVex", "vexbin", "a VEX twin not taken (D339)", "vexbin_every_kind_taken"),
    ("stepVex", "vexbin256", "ymm: a VEX.256 twin not taken (D344)", "vexbin_every_kind_taken"),
]
HOLE = "\x00"
REASON = re.compile(r'\.(%s)\s+(s!)?"((?:[^"\\]|\\.)*)"' % KINDS, re.S)
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local)\s+)*"
                  r"(def|theorem|lemma|abbrev|instance|example|structure|inductive|namespace|end|section|open|variable|set_option|macro|syntax|attribute)\b\s*(\S*)", re.M)


def strip(t):
    """Comments to blanks (nested `/- -/` and `--`), strings and every offset kept."""
    out, i, n, depth = [], 0, len(t), 0
    while i < n:
        if depth == 0 and t[i] == '"':
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == "\\" else 1
            out.append(t[i:j + 1])
            i = j + 1
        elif t.startswith("/-", i):
            depth, i = depth + 1, i + 2
            out.append("  ")
        elif depth and t.startswith("-/", i):
            depth, i = depth - 1, i + 2
            out.append("  ")
        elif depth:
            out.append("\n" if t[i] == "\n" else " ")
            i += 1
        elif t.startswith("--", i):
            j = t.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(t[i])
            i += 1
    return "".join(out)


def unquoted(t):
    """`t` with the inside of every string blanked: a name in a sentence is not a use of it."""
    return re.sub(r'"((?:[^"\\]|\\.)*)"', lambda m: '"' + " " * len(m.group(1)) + '"', t, flags=re.S)


def text_of(interpolated, body):
    """A reason as text, each `{..}` of an interpolated one a HOLE."""
    body = re.sub(r"\\\n\s*", "", body)
    if interpolated:
        body = re.sub(r"(?<!\\)\{[^{}]*\}", HOLE, body)
    return " ".join(body.replace("\\{", "{").split())


def same(a, b):
    """Do two reasons agree, a hole on either side standing for any text?"""
    def rx(s):
        return "".join(".+" if c == HOLE else re.escape(c) for c in s)
    return a == b or re.fullmatch(rx(a), b, re.S) is not None or re.fullmatch(rx(b), a, re.S) is not None


def decls(t):
    """(kind, name, start, end) of every declaration that starts a line."""
    ms = list(DECL.finditer(t))
    return [(m.group(1), m.group(2), m.start(), ms[k + 1].start() if k + 1 < len(ms) else len(t)) for k, m in enumerate(ms)]


def arm_of(t, start, pos):
    """The constructor of the OUTERMOST arm of the declaration that holds `pos`, or None."""
    lines = t[start:pos].split("\n")
    indent, best = len(lines[-1]) - len(lines[-1].lstrip()) if lines[-1].strip() else 10 ** 6, None
    for k in range(len(lines) - 1, -1, -1):
        m = re.match(r"(\s*)\|(?!\|)\s*(.*)", lines[k])
        if m and (len(m.group(1)) < indent or k == len(lines) - 1):
            indent = len(m.group(1))
            pat = m.group(2) + " " + (lines[k + 1] if "=>" not in m.group(2) and k + 1 < len(lines) else "")
            best = re.findall(r"(?:^|[|,(\s])\.(\w+)", pat.split("=>")[0])
    return tuple(best) if best else None


TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[(\[{⟨]|[)\]}⟩]|(?<![\w.])let\b|:=', re.S)


def statement_end(t, a, b):
    """Where a theorem's statement ends: its first `:=` outside every bracket and string that is not a `let`'s own."""
    d, let = 0, False
    for m in TOKEN.finditer(t, a, b):
        k = m.group(0)
        if k in "([{⟨":
            d += 1
        elif k in ")]}⟩":
            d -= 1
        elif d == 0 and k == "let":
            let = True
        elif d == 0 and k == ":=":
            if not let:
                return m.start()
            let = False
    return b


def group_end(t, i):
    """The end of the bracket that opens at `i`."""
    d = 0
    for m in TOKEN.finditer(t, i):
        if m.group(0) in "([{⟨":
            d += 1
        elif m.group(0) in ")]}⟩":
            d -= 1
            if d == 0:
                return m.end()
    return len(t)


def rows_at(t, start, end, pos):
    """The row that holds `pos`: the smallest `(⟨..⟩ .. )` tuple around it, else the statement."""
    opens = []
    for m in TOKEN.finditer(t, start, pos):
        if m.group(0) in "([{⟨":
            opens.append(m.start())
        elif m.group(0) in ")]}⟩" and opens:
            opens.pop()
    for o in reversed(opens):
        if re.match(r"\(\s*⟨\s*\.", t[o:o + 40]):
            return o, group_end(t, o)
    return start, end


def read_tree(root):
    files = {}
    for top in ("X86", "Tests"):
        for d, _, fs in os.walk(os.path.join(root, top)):
            for f in fs:
                if f.endswith(".lean"):
                    p = os.path.join(d, f)
                    with open(p, encoding="utf-8") as fh:
                        files[os.path.relpath(p, root).replace(os.sep, "/")] = strip(fh.read())
    return files


def census(files):
    """(places, named, rows, unread). A place: dict(file, line, fn, arm, reasons=[(kind, text)], named)."""
    named, places, unread, rows, owner = {}, [], [], [], collections.defaultdict(set)
    parsed = {f: decls(t) for f, t in files.items()}
    model = [f for f in files if f.startswith("X86/")]
    for f in model:
        t = files[f]
        for kind, name, a, b in parsed[f]:
            if kind != "def":
                continue
            fn = name.split(".")[-1]
            if re.search(r":\s*MsErr\s*:=", t[a:b]):
                named[fn] = [(m.group(1), text_of(m.group(2), m.group(3))) for m in REASON.finditer(t, a, b)]
            if fn == "step":
                for m in re.finditer(r"^  \| \.(\w+)[^\n]*=>\s*(?:\n\s*)?(\w+)\b", t[a:b], re.M):
                    owner[m.group(2)].add(m.group(1))
    for f in model:
        t = files[f]
        for kind, name, a, b in parsed[f]:
            fn = name.split(".")[-1]
            if kind != "def" or fn in named or fn in ("halt", "render"):
                continue
            spans = []
            for m in re.finditer(r"\.halt\b\s*|\bms\s*:=\s*some\s*", t[a:b]):
                pos = a + m.end()
                arg = t[pos:group_end(t, pos)] if t[pos] == "(" else re.match(r"[\w.]*", t[pos:]).group(0)
                spans.append((a + m.start(), arg))
            for m in re.finditer(r"\b(?:\w+\.)?(%s)\b" % "|".join(map(re.escape, named)) if named else r"(?!)", unquoted(t[a:b])):
                if not any(p <= a + m.start() < p + 400 and m.group(1) in g for p, g in spans):
                    unread.append((f, t.count("\n", 0, a + m.start()) + 1, fn, "a named reason outside a halt"))
            for pos, arg in spans:
                line = t.count("\n", 0, pos) + 1
                lit = [(m.group(1), text_of(m.group(2), m.group(3))) for m in REASON.finditer(arg)]
                nm = [n for n in named if re.search(r"(?:\b|\.)%s\b" % re.escape(n), arg)]
                if lit or nm:
                    places.append(dict(file=f, line=line, fn=fn, arm=arm_of(t, a, pos), reasons=lit or named[nm[0]], named=nm[0] if nm and not lit else None))
                else:
                    unread.append((f, line, fn, " ".join(arg.split())[:80]))
    for f, t in files.items():
        helpers, ends = {}, {a: statement_end(t, a, b) for kind, _, a, b in parsed[f] if kind in ("theorem", "lemma", "example")}
        for kind, name, a, b in parsed[f]:
            theorem = kind in ("theorem", "lemma", "example")
            if theorem:
                b = ends[a]
                said = unquoted(t[a:b])
                rows += [(f, name, a, ("name", n), t[a:b]) for n in named if re.search(r"(?:\b|\.)%s\b" % re.escape(n), said)]
            if not theorem and not (f.startswith("Tests/") and kind in ("def", "abbrev")):
                continue
            for m in REASON.finditer(t, a, b):
                r = (m.group(1), text_of(m.group(2), m.group(3)))
                if theorem:
                    x, y = rows_at(t, a, b, m.start())
                    rows.append((f, name, x, r, t[x:y]))
                else:
                    helpers.setdefault(name, []).append((r, t[a:b]))
        for kind, name, a, b in parsed[f]:
            if kind in ("theorem", "lemma", "example"):
                b = ends[a]
                for h, rs in helpers.items():
                    if re.search(r"(?<![\w.])%s\b" % re.escape(h), t[a:b]):
                        rows += [(f, name, a, r, t[a:b] + body) for r, body in rs]
    for p in places:
        p["owner"] = sorted(owner.get(p["fn"], ()))
    return places, named, rows, unread


def names(p, text):
    """Does the row's text name the place's arm, and its function or the arm of `step` that reaches it?"""
    arm = not p["arm"] or any(re.search(r"\.%s\b" % re.escape(c), text) for c in p["arm"])
    if p["fn"] == "step" or not p["owner"]:
        return arm
    return arm and (re.search(r"\b%s\b" % re.escape(p["fn"]), text) is not None or any(re.search(r"\.%s\b" % re.escape(c), text) for c in p["owner"]))


def judge(files, declared=None):
    """(findings, held, declared places, places, unread, reasons of a named stop that no row states)."""
    declared = DECLARED if declared is None else declared
    places, named, rows, unread = census(files)
    findings, held, dec, used = [], 0, 0, set()
    groups = collections.defaultdict(list)
    for p in places:
        groups[p["fn"], p["arm"], p["named"] or tuple(p["reasons"])].append(p)
    for (fn, arm, _), ps in sorted(groups.items(), key=lambda g: (g[1][0]["file"], g[1][0]["line"])):
        p = ps[0]
        hit = {(f, n, x) for f, n, x, r, text in rows if (r == ("name", p["named"]) or any(r[0] == q[0] and same(q[1], r[1]) for q in p["reasons"])) and names(p, text)}
        mine = [k for k, d in enumerate(declared) if d[0] == fn and arm and d[1] in arm and any(d[2] in q[1].replace(HOLE, "") for q in p["reasons"])]
        where = "%s:%s %s%s" % (p["file"], ",".join(str(q["line"]) for q in ps), fn, " | ." + " | .".join(arm) if arm else "")
        what = " / ".join('.%s "%s"' % (k, t.replace(HOLE, "{..}")) for k, t in p["reasons"])
        if mine:
            used.update(mine)
            dec += len(ps)
            if hit:
                findings.append("DECLARED unreachable and yet a theorem states its reason: %s  %s" % (where, what))
        elif len(hit) >= len(ps):
            held += len(ps)
        elif hit:
            held += len(hit)
            findings.append("%d place(s) and %d row(s): %s  %s" % (len(ps), len(hit), where, what))
        else:
            findings.append("no theorem states the reason: %s  %s" % (where, what))
    for k, d in enumerate(declared):
        if k not in used:
            findings.append("DECLARED and not in the model: %s .%s \"%s\"" % d[:3])
        elif not any(re.search(r"\btheorem\s+%s\b" % re.escape(d[3]), t) for t in files.values()):
            findings.append("DECLARED by a theorem that does not exist: %s (%s .%s)" % (d[3], d[0], d[1]))
    for n, rs in sorted(named.items()):
        for r in rs:
            if not any(r[0] == q[0] and same(r[1], q[1]) for _, _, _, q, _ in rows):
                findings.append('a reason of `%s` that no theorem states: .%s "%s"' % (n, r[0], r[1].replace(HOLE, "{..}")))
    return findings, held, dec, places, unread


def main(root, listing=False):
    files = read_tree(root)
    findings, held, dec, places, unread = judge(files)
    if listing:
        for p in places:
            print("  %s:%d %s %s %s" % (p["file"], p["line"], p["fn"], p["arm"], [t.replace(HOLE, "{..}") for _, t in p["reasons"]]))
    if unread or not places:
        for u in unread:
            print("  ⛔ %s:%s in %s: a stop whose reason this cannot read: %s" % u)
        print("check_stop_reasons: REFUSED (%s)" % ("no stop was found under X86/" if not places else "%d stop(s) not read" % len(unread)))
        return 2
    for f in findings:
        print("  ⛔ " + f)
    print("check_stop_reasons: %s: %d places, %d held with their reason, %d declared unreachable, %d finding(s). NOT SAID: that a row reaches its place "
          "(text is read, not proofs), or that nothing was written before the stop."
          % ("CLEAN" if not findings else "FAILED", len(places), held, dec, len(findings)))
    return 1 if findings else 0


# ---- self-test: a small model and its tests, each arm one edit away from the green one --------------------------------------------------
MODEL = '''
def KStop (k : K) : MsErr :=
  match k with
  | .p => .illegalOperands "no such p"
  | _ => .unimplemented s!"{k.name} is not modelled"
def stepV (v : V) (s : Cpu) : Cpu :=
  match v with
  | .mov k d =>
      if k.bad then s.halt (.illegalOperands s!"v{k.name} has no register form")
      else s
  | .dead k => s.halt (.unimplemented s!"v{k.name}: not taken")
def step (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .v x => stepV x s
  | .and sz d =>
      match sz with
      | .d | .q => s
      | _ => s.halt (.illegalOperands "and at 8 bits")  -- s.halt (.byDesign "a comment")
  | .ld a d =>
      if a then s.halt (.byDesign "misaligned") else
      if d then s.halt (.byDesign "misaligned") else s
  | .kb k => s.halt k.KStop
'''
TESTS = '''
theorem rows (s : Cpu) : StopAt s
  [ (⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),
    (⟨.v (.mov .x .rax), 3⟩, .illegalOperands "vx has no register form"),
    (⟨.kb .p, 3⟩, .illegalOperands "no such p") ] := by rfl
theorem ld1 : step ⟨.ld true d, 3⟩ s = s.halt (.byDesign "misaligned") := rfl
theorem ld2 :
    let r := step ⟨.ld false d, 3⟩ s
    r = s.halt (.byDesign "misaligned") := by intro r; exact let q := rfl; q
def want : MsErr := .unimplemented "q is not modelled"
theorem named : step ⟨.kb .q, 3⟩ s = s.halt want := rfl
theorem nothing_reaches_dead : True := trivial
'''
TEST_DECLARED = [("stepV", "dead", ": not taken", "nothing_reaches_dead")]


def selftest():
    def run(model=MODEL, tests=TESTS, declared=None):
        files = {"X86/M.lean": strip(model), "Tests/T.lean": strip(tests)}
        f, held, dec, places, unread = judge(files, TEST_DECLARED if declared is None else declared)
        return f, held, dec, len(places), unread

    def cut(t, old, new=""):
        assert t.count(old) == 1, (t.count(old), old)
        return t.replace(old, new)

    arms, ok = [], True
    f, held, dec, n, un = run()
    arms.append(("the green model: 6 places, 5 held, 1 declared", (f, held, dec, n, un) == ([], 5, 1, 6, [])))

    def red(name, want, count=1, **kw):
        got, _, _, _, unread = run(**kw)
        arms.append((name, len(got) == count and any(want in g for g in got) and not unread))
    red("a row is removed", "no theorem states the reason", tests=cut(TESTS, '(⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),\n'))
    red("the reason's text differs", "and at 8 bits", tests=cut(TESTS, '"and at 8 bits"', '"and at 16 bits"'))
    red("the reason's kind differs", "and at 8 bits", tests=cut(TESTS, '.illegalOperands "and at 8 bits"', '.unimplemented "and at 8 bits"'))
    red("the row is for another instruction", "and at 8 bits", tests=cut(TESTS, "⟨.and .b .rax, 3⟩", "⟨.xor .b .rax, 3⟩"))
    red("the row names the arm and not what reaches it", "has no register form", tests=cut(TESTS, "⟨.v (.mov .x .rax), 3⟩", "⟨.w (.mov .x .rax), 3⟩"))
    red("the constructor stands in a neighbour's row only", "has no register form", tests=cut(TESTS, "⟨.v (.mov .x .rax), 3⟩", "⟨.v (.nop), 3⟩") + "-- .mov\n")
    red("two places and one row", "2 place(s) and 1 row(s)", tests=cut(TESTS, 'r = s.halt (.byDesign "misaligned")', "r = r"))
    red("a stop held only as a stop", "and at 8 bits", tests=cut(TESTS, '(⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),\n')
        + "theorem and_b : (step ⟨.and .b d, 3⟩ s).stopped = true := rfl\n")
    red("the reason in a comment only", "and at 8 bits", tests=cut(TESTS, '(⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),\n',
                                                                   '-- (⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),\n'))
    red("a new stop in the model", "xor at 8 bits", model=MODEL + '  | .xor d => s.halt (.illegalOperands "xor at 8 bits")\n')
    red("one reason of a named stop is unstated", "a reason of `KStop`", tests=cut(TESTS, '(⟨.kb .p, 3⟩, .illegalOperands "no such p")', "(⟨.kb .p, 3⟩, e)"))
    red("a declared place is gone", "DECLARED and not in the model", model=cut(MODEL, '  | .dead k => s.halt (.unimplemented s!"v{k.name}: not taken")\n'))
    red("a declared place is held", "DECLARED unreachable and yet", tests=TESTS + 'theorem d : step ⟨.v (.dead .q), 3⟩ s = s.halt (.unimplemented "vq: not taken") := rfl\n')
    red("the declaring theorem is gone", "by a theorem that does not exist", tests=cut(TESTS, "theorem nothing_reaches_dead", "theorem other"))
    red("the reason stands in a proof only", "and at 8 bits", tests=cut(TESTS, '(⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),\n')
        + 'theorem and_b : True := by have : step ⟨.and .b d, 3⟩ s = s.halt (.illegalOperands "and at 8 bits") := rfl; trivial\n')
    red("a named reason is held by its name, and its text by nothing", "a reason of `KStop` that no theorem states: .illegalOperands",
        tests=cut(TESTS, '(⟨.kb .p, 3⟩, .illegalOperands "no such p")', "(⟨.kb .p, 3⟩, K.p.KStop)"))
    red("the name stands beside another instruction", "no theorem states the reason", count=3,
        tests=cut(cut(TESTS, '(⟨.kb .p, 3⟩, .illegalOperands "no such p")', "(⟨.kc .p, 3⟩, K.p.KStop)"), "step ⟨.kb .q, 3⟩ s = s.halt want", "s = s"))
    red("an undeclared dead place", "not taken", declared=[])
    f, _, _, _, un = run(model=MODEL + 'def note : String := "it halts with KStop"\n')
    arms.append(("a named reason inside a sentence is not a stop", f == [] and un == []))
    un = run(model=MODEL + "  | .odd e => s.halt e\n")[4]
    arms.append(("a stop that cannot be read is refused", len(un) == 1 and un[0][3] == "e"))
    arms.append(("a model without a stop has no place", run(model="def step (s : Cpu) : Cpu := s\n", declared=[])[3] == 0))
    for name, good in arms:
        ok &= good
        print("  %s %s" % ("ok  " if good else "FAIL", name))
    print("%s check_stop_reasons selftest: %d of %d arms" % ("✅" if ok else "⛔", sum(g for _, g in arms), len(arms)))
    return 0 if ok else 1


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="every stop of the model has its reason in a theorem", allow_abbrev=False)
    ap.add_argument("--root", default=ROOT, help="read this tree's X86/ and Tests/ instead")
    ap.add_argument("--list", action="store_true", help="print every place")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    sys.exit(selftest() if args.selftest else main(args.root, args.list))
