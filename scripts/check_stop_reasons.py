#!/usr/bin/env python3
"""scripts/check_stop_reasons.py — row 404: every stop of the model has its reason in a theorem, place by place.

WHY. `step` stops with a reason (`.illegalOperands`, `.unimplemented`, `.byDesign`, `.outsideProgram`), and the differential's records say only
THAT it stopped. A stop whose reason no theorem states can become a different claim (no encoding / not modelled / a fault) and every gate stays
green. D655 closed a census of 59 such reasons by hand; two stops that came after the census had none (RDRAND and RDSEED at 8 bits, D663), and a
reader found them, not a gate. This is the census as a gate.

THE RULE. A PLACE is a stop in the code of X86/: the function, ONE alternative of the outermost arm that holds it (`.rdrand ..` and `.rdseed ..` are two
places), and ONE reason. It is HELD when a ROW of a theorem states the reason, and the row names every constructor of that alternative, and names the
function, one that calls it, or an arm of `step` that reaches it. A row is the smallest tuple that pairs an instruction with the reason, or else the
whole statement. Places that agree in all three are told apart by the arms inside (`.rel`, `.indirect`); where those agree too, TWINS names a theorem each.
  - An interpolated reason (`s!"v{k.mnemonic} has no load form"`) matches any text in its holes, on both sides.
  - A stop through a named reason (`k.xmmStop`) is a place for EACH of that name's reasons, held by a row with the reason or with the name; and each
    reason in the name's own definition is a place there, by its arm, so that a kind which moves from one reason to another needs a row of its own.
  - What a theorem's STATEMENT claims counts, anywhere in X86/ or Tests/: not its proof or its hypotheses, and no clause with a word in it that weakens
    the claim (WEAK: a negation, an `or`, an `iff`, `False`). A `def` of Tests/ that holds a reason counts where a statement names it, entry by entry.
  - THE REMAINDER IS REFUSED: a `halt`, an `ms := ..` or a constructor of a reason in the code of X86/ that is in no place that was read is rc 2.
  - DECLARED below: the places that nothing can reach, each with the theorem that says so. A declared place that is gone, or is held, is a finding.

THE CALLERS (row 412, D669). A stop in a helper is ONE place, held once for whoever calls it, so an arm that leaves its helper loses the refusal and no
place moves. `scripts/stop_callers.tsv` pins every call of every function that stops, or that carries such a call on: the function, the caller, the arms
around the call, how many. A call that leaves, comes or changes its arm is a finding that prints its line. This tool never writes the file: a line that
goes is an edit that a reader sees. A call is a name in the code of X86/, and `f'` is not `f`. Where the name is shared with another definition or with a
constructor, or stands where no code is read, no call can be told: that is refused.

WHAT A GREEN DOES NOT SAY (printed beside it):
  - that a call which stays is reached, or when (`if c` turned to `if !c` keeps every line), or is given what it was given: so does `s.withSimd 0#32 k`
    for `s.withSimd p.2 k`.
  - that the callers pinned are the right ones: the file was born from the text. It says that none has changed.
  - which argument of a constructor a `some` or a number stands in: `.p (some a) _` and `.p _ (some b)` are both `p.some` in a pin. No two arms of the tree are.
  - that the row's claim reaches THIS place: the gate reads text. A wildcard arm (`| _ => ..`) asks for one row, whatever it stands for.
  - that a theorem's hypotheses can hold together: `scripts/vacuity_census.py` asks that.
  - that the state is general, or that nothing was written before the stop: D655's `StopAt` rows say that, and an older pin may be at one state.
  - that a theorem which says only `.stopped = true` is wrong: it holds the stop, and its reason is what is missing. Such a place is printed as such.

Usage: check_stop_reasons.py [--root DIR] [--list] [--callers] [--selftest]
  rc 0 CLEAN · rc 1 a place without its reason, or a declaration that no longer fits · rc 2 REFUSED: no stop, or a stop, a call
  or a line of the callers' file that this cannot read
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
# the two definitions that handle a reason and give none, by file and the name written there: another `halt` or `render` is read like any code
CARRIERS = {("X86/State.lean", "halt"), ("X86/Serialize.lean", "MsErr.render")}
# places that agree in function, arm, reason and inner arms, which no text tells apart: (function, constructor, a piece of the reason, a theorem for each)
TWINS = [
    ("fpush", "", "x87 unmasked", ("push_overflow_halts", "push_exc_halts")),
    ("stepX87", "fldSt", "x87 unmasked", ("step_x87_fldSt_underflow_halts", "step_x87_fldSt_overflow_halts")),
]
PINS = "scripts/stop_callers.tsv"
IDLE = ("namespace", "end", "section", "open", "attribute")  # a function named there is not called
NAME = r"[\w'!?]+"
HOLE = "\x00"
REASON = re.compile(r'\.(%s)\s+(s!)?"((?:[^"\\]|\\.)*)"' % KINDS, re.S)
PRE = r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local|partial|unsafe|nonrec)\s+)*"
DECL = re.compile(r"^(?:[ \t]*%s(def|theorem|lemma|abbrev|instance|example)|%s(structure|inductive|namespace|end|section|open|variable|set_option|macro|syntax|attribute))\b[ \t]*(\S*)"
                  % (PRE, PRE), re.M)
CODE, STATED = ("def", "abbrev", "instance"), ("theorem", "lemma", "example")
STOPPISH = re.compile(r"\bhalt\b|\bms\s*:=(?!\s*none\b)|(?:\.|\bMsErr\.)(?:%s)\b" % KINDS)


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
    return [(m.group(1) or m.group(2), m.group(3), m.start(), ms[k + 1].start() if k + 1 < len(ms) else len(t)) for k, m in enumerate(ms)]


def cut_at(mark, pat):
    """The parts of a pattern between the `mark`s that stand in no bracket."""
    parts, d = [""], 0
    for c in pat:
        d += (c in "([{⟨") - (c in ")]}⟩")
        if c == mark and d == 0:
            parts.append("")
        else:
            parts[-1] += c
    return [x for x in parts if x.strip()]


def alternatives(pat):
    """The constructors of each alternative of a pattern: `.a (.b x) y | .c` is ((a, b), (c,)); a wildcard is the empty tuple."""
    return tuple(tuple(re.findall(r"(?:^|[,(\s])\.(\w+)", x)) for x in cut_at("|", pat))


def pattern(pat):
    """A pattern as a pin writes it, one part for each thing matched on: its constructors, with `none`, `some`, `true`, `false` and numbers among them,
    and as it stands where no constructor has a dot. So `none`, `some w, _`, `some w, some ea` and `_` are four arms."""
    word = re.compile(r"(?<![\w'.)\]])(?:[A-Z][\w']*)?\.\w+|(?<![\w.'])(?:none|some|true|false|\d[\w#]*)(?![\w'])")
    return "|".join(", ".join(".".join(w.split(".")[-1] for w in word.findall(x)) if re.search(r"\.\w", x) else " ".join(x.split()) for x in cut_at(",", alt))
                    for alt in cut_at("|", pat))


def arms_of(t, start, pos, read=alternatives):
    """The arms of the declaration that hold `pos`, outermost first, each as `read` gives its pattern."""
    lines = t[start:pos].split("\n")
    indent, found = len(lines[-1]) - len(lines[-1].lstrip()) if lines[-1].strip() else 10 ** 6, []
    for k in range(len(lines) - 1, -1, -1):
        m = re.match(r"(\s*)\|(?!\|)\s*(.*)", lines[k])
        if m and (len(m.group(1)) < indent or k == len(lines) - 1):
            indent, pat = len(m.group(1)), m.group(2) + " " + (lines[k + 1] if "=>" not in m.group(2) and k + 1 < len(lines) else "")
            j = k - 1
            while j >= 0 and (n := re.match(r"(\s*)\|(?!\|)\s*(.*)", lines[j])) and len(n.group(1)) == indent and "=>" not in n.group(2):
                pat, j = n.group(2) + " | " + pat, j - 1
            found.append(read(pat.split("=>")[0]))
    return found[::-1]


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


WEAK = ("≠", "!=", "¬", "∨", "||", "↔", "<->", "Not", "Ne", "Or", "Iff", "False", "= false")
LEVEL = re.compile(r'"(?:[^"\\]|\\.)*"|[(\[{⟨]|[)\]}⟩]|:=|:|→|->|∧|,|=>|≠|!=|¬|∨|\|\||↔|<->|=\s*false(?![\w.])|(?<![\w.])(?:then|else|if|Not|Ne|Or|Iff|False|false|true|True)(?![\w.])', re.S)


def asserted(t, a, b, pos):
    """Is `pos` in what the statement `t[a:b]` claims? After its colon; in no binder's type; left of no arrow; and in a clause (cut at `∧`, `,`, `=>`,
    `then`, `else`) that holds no word of WEAK and no `if` of a constant, at any depth around it. A clause that this turns away needs a plainer row."""
    toks, d, colon = [], 0, None
    for m in LEVEL.finditer(t, a, b):
        k = m.group(0)
        if k[0] == '"':
            continue
        if k in ")]}⟩":
            d -= 1
        toks.append((m.start(), d, "= false" if k[0] == "=" and k.endswith("false") else k))
        if k in "([{⟨":
            d += 1
        elif k == ":" and d == 0 and colon is None:
            colon = m.start()
    if colon is None or pos < colon:
        return False
    here = [x for x in toks if x[0] > colon]
    level = sum((k in "([{⟨") - (k in ")]}⟩") for x, _, k in here if x < pos)
    for lv in range(level, -1, -1):
        lo = max([x for x, e, k in here if x < pos and e == lv - 1 and k in "([{⟨"], default=colon)
        hi = min([x for x, e, k in here if x > pos and e == lv - 1 and k in ")]}⟩"], default=b)
        mine = [(x, k) for x, e, k in here if lo < x < hi and e == lv and k not in "([{⟨)]}⟩"]
        if any((k in ("→", "->") and x > pos) or (k == ":" and lv > 0 and x < pos and re.fullmatch(r"[\w'\s]+", t[lo + 1:x])) for x, k in mine):
            return False
        if any(k == "if" and any(y > x and q in ("true", "false", "True", "False") for y, q in mine[n + 1:n + 2]) for n, (x, k) in enumerate(mine)):
            return False
        cut = max([x for x, k in mine if x < pos and k in ("∧", ",", "→", "->", "=>", "then", "else")], default=lo)
        end = min([x for x, k in mine if x > pos and k in ("∧", ",", "then", "else")], default=hi)
        if any(k in WEAK and cut < x < end for x, k in mine):
            return False
    return True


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


def callers(files, parsed):
    """(fn -> (the functions that reach it, the constructors of `step`'s arms that do), fn -> the names in its text), over the calls in the text of X86/."""
    body, arms = collections.defaultdict(str), []
    for f, t in files.items():
        for kind, name, a, b in parsed[f] if f.startswith("X86/") else ():
            if kind in CODE:
                s, fn = unquoted(t[a:b]), name.split(".")[-1]
                if fn == "step":
                    at = [m.start() for m in re.finditer(r"^  \|(?!\|)", s, re.M)] + [len(s)]
                    hold = ""
                    for x, y in zip(at, at[1:]):
                        hold += s[x:y]
                        if "=>" in hold:
                            arms.append(({c[0] for c in alternatives(hold.split("=>")[0].strip().lstrip("|")) if c}, set(re.findall(NAME, hold.split("=>", 1)[1]))))
                            hold = ""
                else:
                    body[fn] += s
    words = {fn: set(re.findall(NAME, s)) for fn, s in body.items()}

    def up(fn):
        got, todo = {fn}, [fn]
        while todo:
            g = todo.pop()
            for h, w in words.items():
                if g in w and h not in got:
                    got.add(h)
                    todo.append(h)
        return got, {c for cs, w in arms if w & got for c in cs}
    return up, words


def census(files):
    """(places, rows, unread). A place: dict(file, line, fn, arm, path, reason=(kind, text), named, via, owner)."""
    named, spots, unread, rows = {}, [], [], []
    parsed = {f: decls(t) for f, t in files.items()}
    model = [f for f in files if f.startswith("X86/")]
    for f in model:
        t = files[f]
        for kind, name, a, b in parsed[f]:
            if kind in CODE and re.search(r":\s*MsErr\s*:=", t[a:b]):
                named[name.split(".")[-1]] = [(m.group(1), text_of(m.group(2), m.group(3))) for m in REASON.finditer(t, a, b)]
    call = re.compile(r"\b(?:%s)\b" % "|".join(map(re.escape, named)) if named else r"(?!)")
    for f in model:
        t = files[f]
        for kind, name, a, b in parsed[f]:
            fn, line = name.split(".")[-1], lambda x: t.count("\n", 0, x) + 1
            if kind in STATED or (f, name) in CARRIERS:
                continue
            spans, top = [], a
            a = t.index(name, a) + len(name)  # what the definition is called is no stop
            if fn in named:
                for m in REASON.finditer(t, a, b):
                    spans.append((m.start(), m.end()))
                    spots.append((f, line(m.start()), fn, arms_of(t, top, m.start()), (m.group(1), text_of(m.group(2), m.group(3))), None))
            else:
                for m in re.finditer(r"\.halt\b\s*|\bms\s*:=\s*some\s*", t[a:b]):
                    pos = a + m.end()
                    end = group_end(t, pos) if t[pos:pos + 1] == "(" else pos + len(re.match(r"[\w.]*", t[pos:]).group(0))
                    lit = [(r.group(1), text_of(r.group(2), r.group(3))) for r in REASON.finditer(t, pos, end)]
                    nm = [n.group(0) for n in call.finditer(unquoted(t[pos:end]))]
                    if len(re.findall(r"(?:\.|\bMsErr\.)(?:%s)\b" % KINDS, unquoted(t[pos:end]))) == len(lit) and (lit or nm):
                        spans.append((a + m.start(), end))
                        arms = arms_of(t, top, a + m.start())
                        spots += [(f, line(a + m.start()), fn, arms, r, None) for r in lit]
                        spots += [(f, line(a + m.start()), fn, arms, r, n) for n in nm for r in named[n]]
                    else:
                        spans.append((a + m.start(), end))
                        unread.append((f, line(a + m.start()), fn, " ".join(t[pos:end].split())[:80]))
            said = unquoted(t[a:b])
            for m in list(STOPPISH.finditer(said)) + ([] if fn in named else list(call.finditer(said))):
                if not any(x <= a + m.start() < y for x, y in spans):
                    unread.append((f, line(a + m.start()), fn or kind, "`%s` outside every stop that was read" % m.group(0)))
    up, places = callers(files, parsed)[0], []
    reach = {fn: up(fn) for fn in {s[2] for s in spots}}
    for f, ln, fn, arms, r, nm in spots:
        for alt in (arms[0] if arms else ((),)):
            places.append(dict(file=f, line=ln, fn=fn, arm=alt, path=arms[1:], reason=r, named=nm, via=reach[fn][0], owner=reach[fn][1]))
    for f, t in files.items():
        helpers, ends = {}, {a: statement_end(t, a, b) for kind, _, a, b in parsed[f] if kind in STATED}
        for kind, name, a, b in parsed[f]:
            if kind in STATED:
                b = ends[a]
                said = unquoted(t[a:b])
                for m in call.finditer(said):
                    if asserted(t, a, b, a + m.start()):
                        x, y = rows_at(t, a, b, a + m.start())
                        rows.append((f, name, x, ("name", m.group(0)), unquoted(t[x:y])))
            elif not (f.startswith("Tests/") and kind in CODE):
                continue
            for m in REASON.finditer(t, a, b):
                r = (m.group(1), text_of(m.group(2), m.group(3)))
                if kind not in STATED:
                    x, y = rows_at(t, a, b, m.start())
                    helpers.setdefault(name, []).append((r, unquoted(t[x:y])))
                elif asserted(t, a, b, m.start()):
                    x, y = rows_at(t, a, b, m.start())
                    rows.append((f, name, x, r, unquoted(t[x:y])))
        for kind, name, a, b in parsed[f]:
            if kind in STATED and helpers:
                b = ends[a]
                said = unquoted(t[a:b])
                for h, rs in helpers.items():
                    if any(asserted(t, a, b, a + m.start()) for m in re.finditer(r"(?<![\w.])%s\b" % re.escape(h), said)):
                        rows += [(f, name, a, r, said + body) for r, body in rs]
    return places, rows, unread


def calls(files, places):
    """({(function, caller, the arms around the call): how many}, what was not read), for every function but `step` that stops or carries a stop on."""
    parsed, homes, made = {f: decls(t) for f, t in files.items() if f.startswith("X86/")}, collections.defaultdict(list), collections.defaultdict(list)
    where = lambda f, x: "%s:%d" % (f, files[f].count("\n", 0, x) + 1)
    for f, ds in parsed.items():
        for kind, name, a, b in ds:
            if kind in CODE:
                homes[name.split(".")[-1]].append((f, a))
            elif kind == "inductive":
                for m in re.finditer(r"\|\s*(%s)" % NAME, unquoted(files[f][a:b])):
                    made[m.group(1)].append((f, a + m.start(1)))
    words, carry, todo = callers(files, parsed)[1], set(), sorted({p["fn"] for p in places} - {"step"})
    shared = {g for g in homes if len(homes[g]) > 1 or made[g]}
    while todo:
        g = todo.pop()
        if g not in carry:
            carry.add(g)
            todo += [] if g in shared else [h for h, w in words.items() if g in w]
    count, unread = collections.Counter(), []
    for g in sorted(carry & shared):
        unread.append((homes[g][0][0], files[homes[g][0][0]].count("\n", 0, homes[g][0][1]) + 1, g, "`%s` stops, and its name is shared: definitions at %s%s. A call of one reads "
                       "like a call of the other, so what stops needs a name of its own" % (g, ", ".join(where(*h) for h in homes[g]), "".join(", a constructor at " + where(*h) for h in made[g]))))
    rx = re.compile(r"(?<![\w'])(?:%s)(?![\w'!?])" % "|".join(map(re.escape, sorted(carry - shared))) if carry - shared else r"(?!)")
    for f, ds in parsed.items():
        t, said = files[f], unquoted(files[f])
        known = {a: (kind, name) for kind, name, a, _ in ds}
        heads = sorted([*known.items()] + [(m.start(), ("?", m.group(0))) for m in re.finditer(r"^[a-z#@]\S*", said, re.M) if m.start() not in known])
        for m in rx.finditer(said):
            a, (kind, name) = max([h for h in heads if h[0] <= m.start()], default=(0, ("?", "")))
            if kind in STATED + IDLE or (kind in CODE and t.index(name, a) <= m.start() < t.index(name, a) + len(name)):
                continue
            if kind in CODE:
                path = " / ".join(arms_of(t, a, m.start(), pattern))
                count[m.group(0), name.split(".")[-1], path or "-"] += 1
            else:
                unread.append((f, t.count("\n", 0, m.start()) + 1, name or kind, "`%s`, which stops, outside every definition that was read" % m.group(0)))
    return dict(count), unread


def line_of(key, n):
    return "\t".join(key + (str(n),))


def read_pins(text):
    """({(function, caller, arms): how many}, the lines that are no pin). No text, or none with a pin, is not an empty list: it is refused."""
    pins, bad = {}, []
    for k, line in enumerate((text or "").splitlines(), 1):
        if line.strip() and not line.startswith("#"):
            w = line.split("\t")
            if len(w) != 4 or not all(w) or not re.fullmatch(r"[1-9]\d*", w[3]) or tuple(w[:3]) in pins:
                bad.append((PINS, k, "the callers", "not `function, caller, arms, count` between tabs, or a line twice: %r" % line[:80]))
            else:
                pins[tuple(w[:3])] = int(w[3])
    return pins, bad


def compare(now, pins):
    """The findings: each call that left, came or changed its arm."""
    out = []
    for key in sorted(set(now) | set(pins)):
        n, was = now.get(key, 0), pins.get(key, 0)
        if n < was:
            out.append("a caller has left: %s calls `%s`, which stops, %d time(s) under %s, and %d are pinned. Its refusal is gone, or stands elsewhere: say which, then %s"
                       % (key[1], key[0], n, key[2], was, "make the line `%s`" % line_of(key, n) if n else "take the line `%s` out" % line_of(key, was)))
        elif n > was:
            out.append("a caller without its line: %s calls `%s`, which stops, %d time(s) under %s, and %d are pinned. The line is `%s`" % (key[1], key[0], n, key[2], was, line_of(key, n)))
    return out


def pins_of(root):
    p = os.path.join(root, PINS)
    if not os.path.exists(p):
        return ""
    with open(p, encoding="utf-8") as fh:
        return fh.read()


def names(p, words, dotted):
    """Does the row name every constructor of the place's arm, and its function, one that calls it, or an arm of `step` that reaches it?"""
    return all(c in dotted for c in p["arm"]) and (p["fn"] == "step" or bool(p["via"] & words) or bool(p["owner"] & dotted))


def tells(p, dotted):
    """Does the row name an alternative of each inner arm around the place?"""
    return all(any(all(c in dotted for c in alt) for alt in arm) for arm in p["path"])


def judge(files, declared=None, twins=None, pins=None):
    """(findings, held, declared places, places, unread). `pins` is the text of the callers' file."""
    declared, twins = DECLARED if declared is None else declared, TWINS if twins is None else twins
    places, rows, unread = census(files)
    findings, held, dec, used = [], 0, 0, set()
    now, unheard = calls(files, places)
    pinned, bad = read_pins(pins_of(ROOT) if pins is None else pins)
    unread = unread + unheard + bad
    if now and not pinned:
        unread.append((PINS, 0, "the callers", "no pin in it, or no such file, and %d call(s) to pin" % sum(now.values())))
    rows = [(f, n, x, r, set(re.findall(r"\w+", s)), set(re.findall(r"\.(\w+)", s))) for f, n, x, r, s in rows]
    groups = collections.defaultdict(list)
    for p in places:
        groups[p["fn"], p["arm"], p["named"], p["reason"]].append(p)
    for (fn, arm, nm, r), ps in sorted(groups.items(), key=lambda g: (g[1][0]["file"], g[1][0]["line"], g[0][1], g[0][3])):
        hit = [w for w in rows if (w[3] == ("name", nm) or (w[3][0] == r[0] and same(r[1], w[3][1]))) and names(ps[0], w[4], w[5])]
        mine = [k for k, d in enumerate(declared) if d[0] == fn and d[1] in arm and d[2] in r[1].replace(HOLE, "")]
        paths = collections.defaultdict(list)
        for p in ps:
            paths[tuple(p["path"]) if len(ps) > 1 else ()].append(p)
        for path, qs in paths.items():
            where = "%s:%s %s%s%s" % (qs[0]["file"], ",".join(str(q["line"]) for q in qs), fn, " | ." + " .".join(arm) if arm else "", " (through `%s`)" % nm if nm else "")
            what = '.%s "%s"' % (r[0], r[1].replace(HOLE, "{..}"))
            got = {n for _, n, _, _, _, dotted in hit if len(ps) == 1 or tells(qs[0], dotted)}
            named_for = {n for w in twins if w[0] == fn and w[1] in arm + ("",) and w[2] in r[1].replace(HOLE, "") for n in w[3]}
            if mine:
                used.update(mine)
                dec += len(qs)
                if got:
                    findings.append("DECLARED unreachable and yet a theorem states its reason: %s  %s" % (where, what))
            elif got and (len(qs) == 1 or len(named_for & got) >= len(qs)):
                held += len(qs)
            elif got:
                findings.append("%d places that no text tells apart, and TWINS names %d theorem(s) that hold them: %s  %s" % (len(qs), len(named_for & got), where, what))
            else:
                findings.append("no theorem states the reason: %s  %s" % (where, what))
    for k, d in enumerate(declared):
        if k not in used:
            findings.append("DECLARED and not in the model: %s .%s \"%s\"" % d[:3])
        elif not any(re.search(r"\btheorem\s+%s\b" % re.escape(d[3]), t) for t in files.values()):
            findings.append("DECLARED by a theorem that does not exist: %s (%s .%s)" % (d[3], d[0], d[1]))
    return findings + ([] if unheard or bad or not pinned else compare(now, pinned)), held, dec, places, unread


def main(root, listing=False, callers_only=False):
    files = read_tree(root)
    if callers_only:
        now, unheard = calls(files, census(files)[0])
        print("\n".join(line_of(k, n) for k, n in sorted(now.items())))
        for u in unheard:
            print("  ⛔ %s:%s in %s: %s" % u, file=sys.stderr)
        return 2 if unheard or not now else 0
    pins = pins_of(root)
    findings, held, dec, places, unread = judge(files, pins=pins)
    if listing:
        for p in places:
            print("  %s:%d %s %s %s" % (p["file"], p["line"], p["fn"], ".".join(p["arm"]) or "-", p["reason"][1].replace(HOLE, "{..}")))
    if unread or not places:
        for u in unread:
            print("  ⛔ %s:%s in %s: a stop, a call or a pin that this cannot read: %s" % u)
        print("check_stop_reasons: REFUSED (%s)" % ("no stop was found under X86/" if not places else "%d stop(s), call(s) or pin(s) not read" % len(unread)))
        return 2
    for f in findings:
        print("  ⛔ " + f)
    print("check_stop_reasons: %s: %d places, %d held with their reason, %d declared unreachable; %d calls of what stops pinned; %d finding(s). NOT SAID: that a row "
          "reaches its place (text is read, not proofs), that nothing was written before the stop, or that a call which stays is reached, when, or with what."
          % ("CLEAN" if not findings else "FAILED", len(places), held, dec, sum(read_pins(pins)[0].values()), len(findings)))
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
CALLED = '''
def raw (s : Cpu) (d : D) : Cpu := s
def chk' (s : Cpu) (d : D) : Cpu := s
def chk (s : Cpu) (d : D) : Cpu := if ok d then raw s d else s.halt (.unimplemented "far")
def wrap (s : Cpu) (d : D) : Cpu := chk (s.next) d
'''
CALLERS = '''  | .jr d => chk s d
  | .jc d => chk s d
  | .lp d => wrap s d
  | .two b d e => if b then chk s d else chk s e
  | .inn i d =>
      match i with
      | .x => chk s d
      | .y => s
  | .ja d | .jb d => chk s d
  | .both d => chk (wrap s d) d
  | .opt o d =>
      match o with
      | none => chk s d
      | some _ => s
  | .duo a b d =>
      match a, b with
      | some w, _ => chk s d
      | some w, some e => s
      | _, _ => s
  | .nst (some e) => chk s e
  | .nst none => s
'''
TEST_TWINS = [("step", "ld", "misaligned", ("ld1", "ld2"))]
TEST_DECLARED = [("stepV", "dead", ": not taken", "nothing_reaches_dead")]


def selftest():
    def lines(model):
        files = {"X86/M.lean": strip(model)}
        return "\n".join(line_of(k, n) for k, n in sorted(calls(files, census(files)[0])[0].items()))

    def run(model=MODEL, tests=TESTS, declared=None, pins=None):
        """An arm that is not about the callers pins the callers of its own model."""
        files = {"X86/M.lean": strip(model), "Tests/T.lean": strip(tests)}
        f, held, dec, places, unread = judge(files, TEST_DECLARED if declared is None else declared, TEST_TWINS, lines(model) if pins is None else pins)
        return f, held, dec, len(places), unread

    def cut(t, old, new=""):
        assert t.count(old) == 1, (t.count(old), old)
        return t.replace(old, new)

    arms, ok = [], True
    f, held, dec, n, un = run()
    arms.append(("the green model: 9 places, 8 held, 1 declared", (f, held, dec, n, un) == ([], 8, 1, 9, [])))

    def red(name, want, count=1, **kw):
        got, _, _, _, unread = run(**kw)
        arms.append((name, len(got) == count and any(want in g for g in got) and not unread))
    red("a row is removed", "no theorem states the reason", tests=cut(TESTS, '(⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),\n'))
    red("the reason's text differs", "and at 8 bits", tests=cut(TESTS, '"and at 8 bits"', '"and at 16 bits"'))
    red("the reason's kind differs", "and at 8 bits", tests=cut(TESTS, '.illegalOperands "and at 8 bits"', '.unimplemented "and at 8 bits"'))
    red("the row is for another instruction", "and at 8 bits", tests=cut(TESTS, "⟨.and .b .rax, 3⟩", "⟨.xor .b .rax, 3⟩"))
    red("the row names the arm and not what reaches it", "has no register form", tests=cut(TESTS, "⟨.v (.mov .x .rax), 3⟩", "⟨.w (.mov .x .rax), 3⟩"))
    red("the constructor stands in a neighbour's row only", "has no register form", tests=cut(TESTS, "⟨.v (.mov .x .rax), 3⟩", "⟨.v (.nop), 3⟩") + "-- .mov\n")
    red("two places that no text tells apart and a row for one", "TWINS names 1 theorem(s)", tests=cut(TESTS, 'r = s.halt (.byDesign "misaligned")', "r = r"))
    red("a stop held only as a stop", "and at 8 bits", tests=cut(TESTS, '(⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),\n')
        + "theorem and_b : (step ⟨.and .b d, 3⟩ s).stopped = true := rfl\n")
    red("the reason in a comment only", "and at 8 bits", tests=cut(TESTS, '(⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),\n',
                                                                   '-- (⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),\n'))
    red("a new stop in the model", "xor at 8 bits", model=MODEL + '  | .xor d => s.halt (.illegalOperands "xor at 8 bits")\n')
    red("one reason of a named stop is unstated, at its caller and in its definition", "KStop | .p", count=2,
        tests=cut(TESTS, '(⟨.kb .p, 3⟩, .illegalOperands "no such p")', "(⟨.kb .p, 3⟩, e)"))
    red("a declared place is gone", "DECLARED and not in the model", model=cut(MODEL, '  | .dead k => s.halt (.unimplemented s!"v{k.name}: not taken")\n'))
    red("a declared place is held", "DECLARED unreachable and yet", tests=TESTS + 'theorem d : step ⟨.v (.dead .q), 3⟩ s = s.halt (.unimplemented "vq: not taken") := rfl\n')
    red("the declaring theorem is gone", "by a theorem that does not exist", tests=cut(TESTS, "theorem nothing_reaches_dead", "theorem other"))
    red("the reason stands in a proof only", "and at 8 bits", tests=cut(TESTS, '(⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),\n')
        + 'theorem and_b : True := by have : step ⟨.and .b d, 3⟩ s = s.halt (.illegalOperands "and at 8 bits") := rfl; trivial\n')
    red("a named reason is held by its name at its caller, and its text by nothing", 'KStop | .p  .illegalOperands "no such p"',
        tests=cut(TESTS, '(⟨.kb .p, 3⟩, .illegalOperands "no such p")', "(⟨.kb .p, 3⟩, K.p.KStop)"))
    red("the name stands beside another instruction", "no theorem states the reason", count=4,
        tests=cut(cut(TESTS, '(⟨.kb .p, 3⟩, .illegalOperands "no such p")', "(⟨.kc .p, 3⟩, K.p.KStop)"), "step ⟨.kb .q, 3⟩ s = s.halt want", "s = s"))
    red("an undeclared dead place", "not taken", declared=[])
    # reader-gemini's mutants of the first version (line 92), each green there
    red("a kind of a named stop with no row of its own", "KStop | .p2", model=cut(MODEL, "  | .p => ", "  | .p | .p2 => "))
    two = MODEL + '  | .rd d\n  | .rs d => s.halt (.illegalOperands "random at 8 bits")\n'
    row = 'theorem rnd : step ⟨.rd .b, 3⟩ s = s.halt (.illegalOperands "random at 8 bits") := rfl\n'
    red("an arm of two instructions and a row for one", "step | .rs", model=two, tests=TESTS + row)
    gath = 'def gath (s : Cpu) : Cpu := s.halt (.illegalOperands "no mask")\n' + MODEL + "  | .ga d => gath s\n"
    red("a function without an arm, and a row for an instruction that never comes to it", "gath", model=gath,
        tests=TESTS + 'theorem g : step ⟨.nop, 1⟩ s = s.halt (.illegalOperands "no mask") := rfl\n')
    got = run(model=gath, tests=TESTS + 'theorem g : step ⟨.ga d, 1⟩ s = s.halt (.illegalOperands "no mask") := rfl\n')
    arms.append(("the same function, and a row for the arm that reaches it", got[0] == [] and got[4] == []))
    bare = cut(TESTS, '(⟨.and .b .rax, 3⟩, .illegalOperands "and at 8 bits"),\n')
    for name, th in (("under a ≠", 'x : step ⟨.and .b d, 3⟩ s ≠ s.halt (.illegalOperands "and at 8 bits")'),
                     ("in a hypothesis", '(h : step ⟨.and .b d, 3⟩ s = s.halt (.illegalOperands "and at 8 bits")) : True'),
                     ("left of an arrow", ': step ⟨.and .b d, 3⟩ s = s.halt (.illegalOperands "and at 8 bits") → True'),
                     ("under a ¬", ': ¬ (step ⟨.and .b d, 3⟩ s = s.halt (.illegalOperands "and at 8 bits"))'),
                     # line 97
                     ("beside an ∨", ': True ∨ step ⟨.and .b d, 3⟩ s = s.halt (.illegalOperands "and at 8 bits")'),
                     ("left of ->", ': step ⟨.and .b d, 3⟩ s = s.halt (.illegalOperands "and at 8 bits") -> True'),
                     ("under Not", ': Not (step ⟨.and .b d, 3⟩ s = s.halt (.illegalOperands "and at 8 bits"))'),
                     ("under Ne", ': Ne (step ⟨.and .b d, 3⟩ s) (s.halt (.illegalOperands "and at 8 bits"))'),
                     ("in a binder of ∀", ': ∀ (_ : step ⟨.and .b d, 3⟩ s = s.halt (.illegalOperands "and at 8 bits")), True'),
                     ("before ↔ False", ': step ⟨.and .b d, 3⟩ s = s.halt (.illegalOperands "and at 8 bits") ↔ False'),
                     ("in an equation with False", ': (step ⟨.and .b d, 3⟩ s = s.halt (.illegalOperands "and at 8 bits")) = False'),
                     ("in an equation with false", ': (step ⟨.and .b d, 3⟩ s == s.halt (.illegalOperands "and at 8 bits")) = false'),
                     ("in the dead branch of an if", ': step ⟨.and .b d, 3⟩ s = if false then s.halt (.illegalOperands "and at 8 bits") else s')):
        red("the reason stands " + name, "and at 8 bits", tests=bare + "theorem neg " + th + " := x\n")
    call = MODEL + '  | .call t =>\n      match t with\n      | .rel d => s.halt (.byDesign "far")\n      | .ind o => s.halt (.byDesign "far")\n'
    rel = 'theorem c_rel : step ⟨.call (.rel d), 3⟩ s = s.halt (.byDesign "far") := rfl\ntheorem c_rel_witness : step ⟨.call (.rel 5), 3⟩ s = s.halt (.byDesign "far") := rfl\n'
    red("two arms inside, and a theorem with its witness for one of them", "step | .call", model=call, tests=TESTS + rel)
    red("a second reason in one halt", "neither", model=MODEL + '  | .nd c => s.halt (if c then .byDesign "misaligned" else .byDesign "neither")\n', count=2)
    red("a stop in an abbrev", "hidden", model='abbrev hid (s : Cpu) : Cpu := s.halt (.byDesign "hidden")\n' + MODEL)
    red("a stop in an indented partial def", "hidden", model='  partial def hid (s : Cpu) : Cpu := s.halt (.byDesign "hidden")\n' + MODEL)
    red("a second theorem under another name is no second place", "TWINS names 1 theorem(s)", tests=cut(TESTS, "theorem ld2 :", "theorem ld1_ex :"))
    red("a constructor from one entry of a helper and the reason from another", "and at 8 bits",
        tests=bare + 'def rowsB := [(⟨.and .b .rax, 3⟩, e), (⟨.zz .b, 3⟩, .illegalOperands "and at 8 bits")]\ntheorem two : StopAt s rowsB := rfl\n')
    un = run(model=MODEL + '  | .mx w => s.halt (if a then KStop w else .unimplemented (toString w))\n')[4]
    arms.append(("a named reason beside one that is no text is refused", len(un) >= 1))
    un = run(model='structure D where\n  ms : Option MsErr := some (.byDesign "hidden")\n' + MODEL)[4]
    arms.append(("a reason in a structure's default is refused", len(un) >= 1))
    red("a stop in a def that is called halt", "hidden", model='def Foo.halt (s : Cpu) : Cpu := s.halt (.byDesign "hidden")\n' + MODEL)
    for name, line in (("`halt` without its state", '  | .nh => halt s (.byDesign "x")\n'), ("`ms := Option.some`", '  | .nh => { s with ms := Option.some (.byDesign "x") }\n'),
                       ("a reason bound to a name first", '  | .nh => let e := MsErr.byDesign "x"; s\n')):
        un = run(model=MODEL + line)[4]
        arms.append((name + " is refused", len(un) >= 1))
    f, _, _, _, un = run(model=MODEL + 'def note : String := "it halts with KStop"\n')
    arms.append(("a named reason inside a sentence is not a stop", f == [] and un == []))
    un = run(model=MODEL + "  | .odd e => s.halt e\n")[4]
    arms.append(("a stop that cannot be read is refused", len(un) == 1 and un[0][3] == "e"))
    # row 412: gemini's edits, an arm that leaves the helper in which its stop stands. Every one of these is green in the gate without the pins
    helped, base = CALLED + MODEL + CALLERS, lines(CALLED + MODEL + CALLERS)
    tests = TESTS + 'theorem far : step ⟨.jr d, 1⟩ s = s.halt (.unimplemented "far") := rfl\n'
    got = run(model=helped, tests=tests, pins=base)
    arms.append(("the model with callers: 14 lines, 15 calls", got[0] == [] and got[4] == [] and base.count("\n") == 13 and sum(read_pins(base)[0].values()) == 15))
    bare = run(model=helped.replace("chk s d", "raw s d").replace("wrap s", "raw s").replace("chk s e", "raw s e"), tests=TESTS + 'theorem far : chk s d = s.halt (.unimplemented "far") := rfl\n', pins="")
    arms.append(("no pins are refused, and ten callers have left where nothing else in the gate sees one",
                 bare[0] == [] and len(bare[4]) == 1 and "no pin in it" in bare[4][0][3]))

    def left(name, old, new, want, count=1):
        red(name, want, count=count, model=cut(helped, old, new), tests=tests, pins=base)
    left("an arm leaves its helper", "| .jc d => chk s d", "| .jc d => raw s d", "step calls `chk`, which stops, 0 time(s) under jc, and 1 are pinned")
    left("an arm leaves a function that only carries the stop on", "| .lp d => wrap s d", "| .lp d => raw s d", "step calls `wrap`")
    left("that function leaves the helper", "def wrap (s : Cpu) (d : D) : Cpu := chk", "def wrap (s : Cpu) (d : D) : Cpu := raw", "wrap calls `chk`", count=3)  # and its own two callers: it carries nothing now
    left("one of two calls under one arm leaves", "if b then chk s d else chk s e", "if b then chk s d else raw s e", "make the line `chk\tstep\ttwo\t1`")
    left("a call moves to the arm beside it", "| .x => chk s d\n      | .y => s", "| .x => s\n      | .y => chk s d", "without its line", count=2)
    # gemini's read of a497aa7f: `none`, `some` and a wildcard were one arm in a pin
    left("`none` and `some` change places", "| none => chk s d\n      | some _ => s", "| none => s\n      | some _ => chk s d", "without its line", count=2)
    left("two arms that begin alike change places", "| some w, _ => chk s d\n      | some w, some e => s", "| some w, _ => s\n      | some w, some e => chk s d", "without its line", count=2)
    left("`none` and `some` inside a constructor change places", "| .nst (some e) => chk s e\n  | .nst none => s", "| .nst (some e) => s\n  | .nst none => chk s e", "without its line", count=2)
    left("the second alternative leaves an arm of two", "| .ja d | .jb d => chk s d", "| .ja d => chk s d\n  | .jb d => raw s d", "`chk\tstep\tja\t1`", count=2)
    left("the first alternative leaves an arm of two", "| .ja d | .jb d => chk s d", "| .ja d => raw s d\n  | .jb d => chk s d", "`chk\tstep\tjb\t1`", count=2)
    left("a caller of a named reason leaves", "| .kb k => s.halt k.KStop", "| .kb k => s", "step calls `KStop`", count=3)  # and the name's two reasons, which nothing reaches
    left("a primed twin takes the call", "| .jc d => chk s d", "| .jc d => chk' s d", "0 time(s) under jc")
    left("the call stands in a comment", "| .jc d => chk s d", "| .jc d => raw s d -- chk s d", "0 time(s) under jc")
    left("the call stands in a sentence", "| .jc d => chk s d", '| .jc d => note s "chk s d"', "0 time(s) under jc")
    red("a new caller asks for its line", "The line is `chk\tstep\tnw\t1`", model=helped + "  | .nw d => chk s d\n", tests=tests, pins=base)
    red("a line for a caller that is not there", "take the line `chk\tstep\tzz\t1` out", model=helped, tests=tests, pins=base + "\nchk\tstep\tzz\t1")
    red("a line that is missing", "The line is `chk\tstep\tjc\t1`", model=helped, tests=tests, pins=cut(base, "chk\tstep\tjc\t1\n"))
    got = run(model=helped + "theorem t : chk s d = s := by simp [chk, wrap]\nattribute [local simp] chk\n", tests=tests, pins=base)
    arms.append(("a theorem and an attribute that name a helper do not call it", got[0] == [] and got[4] == []))
    for name, more, why in (("a second definition of a helper's name", "def Other.chk (s : Cpu) (d : D) : Cpu := s\n", "`chk` stops, and its name is shared: definitions at X86/M.lean:4, X86/M.lean:"),
                            ("a constructor of that name", "inductive I where\n  | chk (d : D)\n", "a constructor at X86/M.lean:"),
                            ("a call in a command that this does not read", "opaque o : Cpu := chk s d\n", "outside every definition"),
                            ("a call in a macro", 'macro "m" : term => `(chk s d)\n', "outside every definition")):
        got = run(model=helped + more, tests=tests, pins=base)
        arms.append((name + " is refused", got[0] == [] and len(got[4]) == 1 and why in got[4][0][3]))
    for name, pins in (("a line twice", base + "\n" + base.split("\n")[0]), ("a line of three words", base + "\nchk\tstep\t1"), ("a count of zero", base + "\nchk\tstep\tzz\t0"),
                       ("a line with blanks for tabs", base + "\nchk step zz 1")):
        arms.append((name + " in the callers' file is refused", len(run(model=helped, tests=tests, pins=pins)[4]) == 1))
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
    ap.add_argument("--callers", action="store_true", help="print the lines of the callers' file as this tree has them; it writes nothing")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    sys.exit(selftest() if args.selftest else main(args.root, args.list, args.callers))
