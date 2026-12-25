#!/usr/bin/env python3
"""scripts/check_flag_vecs.py — row 521: the forms that read a flag, derived from the model, are the forms that run `flagStates`.

WHY. The shared states of the differential never hold SF apart from OF, so D651 gave the forms that READ a flag before they write one 32 states more
(`flagStates`, every combination of CF, PF, ZF, SF and OF). Which forms those are is a list written by hand: `isFlagVec` in Tests/Vectors.lean, and
`sysStates` for `pushfq`. A form that starts to read a flag, or an arm that leaves the list, changed no gate.

THE RULE. In the code that `step` runs, EVERY mention of a flag is a READ unless it is shown to be one of these:
  - a keep: `{ F with .. }`, `flags := F`, or a flag that goes to its own field unchanged (`cf := f.cf`, `let cf := if n = 0 then f.cf else ..`);
  - an argument of a function of X86/ whose own code, read by this same rule, does not read that parameter;
  - a `let` (`let zf := s.flags.zf`): then each use of the name is the mention, where it stands.
A keep makes a record, and so does a function that gives a `Flags`. That record still holds flags of before, so it is followed in its turn by the same rule
(`made`), until it is the flags of a state, or what a function that gives a `Flags` gives.
So a shape that this does not know counts as a read, and turns the gate red with its line. A read belongs to the arm of `step` that holds it or that calls
the function that holds it; where it stands inside `match k with` on the constructor's first argument it belongs to that kind alone.
The two lists are compared kind by kind, both ways, and the way from the list to `flagStates` is read too.
What it can not follow it REFUSES, with the line: a `def` that does not begin its line, `mutual`, `variable`, an instance, a notation or a type that names the
flags (but for `HOLDERS`), a function of the state that gives them, a `let` whose body it does not find, a parameter without a type, a command that is not in the first
column (`INNER`); and what X86/ has no use for today, so that a refusal
costs nothing until somebody writes one (`unread`): `in`, `where`, `rec`, `if let`, a `let` whose pattern may fail, a default value that is no constant, a name
bound in a body that is a function which reads a flag too, a definition that runs as another one (`implemented_by`, `extern`, `csimp`), a default value
or an instance that is not written as one (`optParam`, `@[instance]`), a type inside the pattern of a `let`.

WHAT A GREEN DOES NOT SAY (printed beside it):
  - that a read reaches the result: `if s.flags.cf then a else a` is a read here.
  - that a state read after a write is the state before it: `s'.flags.zf` after an iteration counts as a read (the string forms read DF anyway).
  - that the 32 states tell a right rule from a wrong one: `flagStates_cover` says that they are the 32 points, and the differential does the rest.
  - anything of a flag that is read outside X86/'s imports of Semantics.lean, or of a state taken apart by position (`s.1`, `s.3.cf`, `⟨a, b⟩`)
    or handed whole to what is no function of X86/ (`s == t`, `repr s`).
  - where an `open` ends: one in a closed section, for one definition or with `hiding` counts for its whole file and for each file of X86/. That refuses more, never less.
  - that a kept flag which its `let` hands on is harmless (`KEPT_THEN_USED` below: each is read by a person and pinned).

Usage: check_flag_vecs.py [--root DIR] [--list] [--selftest]
  rc 0 CLEAN · rc 1 a form without its states, a form in the list that reads no flag, or a list that is not wired · rc 2 REFUSED: a file, a
  definition or a pattern that this cannot read

The first draft and the list of the 14 forms are paris-gemini's (item 64); its reader took a shape that it did not know for no read.
"""
import argparse
import collections
import functools
import itertools
import os
import re
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIELDS = ("cf", "pf", "af", "zf", "sf", "of", "df")
SEM, VEC = "X86/Semantics.lean", "Tests/Vectors.lean"
# A `let` that carries a kept flag and is used for more than its own field: (function, name) -> why that use reads no flag of the state before.
KEPT_THEN_USED = {
    ("rotFlags", "cf"): "OF reads `cf` at n = 1 alone, and there `cf` is a bit of the operand or the result: it is f.cf only at n = 0 (t = 0)",
}
ID = r"[^\W\d][\w'!?]*"
TOKEN = re.compile(rf"\"[^\"\n]*(?:\"|$)|{ID}(?:\.{ID})*|\.{ID}(?:\.{ID})*|\d[\w#]*|:=|=>|\|\|\||\|\||\|>|&&&|&&|<<<|>>>|\^\^\^|~~~|\+\+|→|\.\.|\S")
WORDS = {"let", "if", "then", "else", "match", "with", "fun", "do", "in", "return", "have", "show", "from", "by", "for", "where", "at"}
MARK, NEST = re.compile(r"/-|--|\"|'"), re.compile(r"/-|-/")  # where code may turn into a comment or a string, and a comment into another depth
OPEN, CLOSE = {"(": ")", "{": "}", "[": "]", "⟨": "⟩"}, {")", "}", "]", "⟩"}
HEADS = set("def abbrev instance structure class inductive theorem example namespace section end open import attribute set_option deriving "
            "termination_by decreasing_by".split())  # what may begin a line of a file; a notation, a macro, an alias or an axiom is refused
HOLDERS = {"Flags", "FlagField", "Cpu"}  # the types that name the flags: the record, its table of places, and the state
NO_RULE = {"in", "where", "rec"}  # words of a body that this has no rule for
MAY_FAIL = {"true", "false", "none", "some", "nil", "cons"}  # constructors that a pattern may name without a dot
RUNS_AS = re.compile(r"(?<![\w.'])(implemented_by|extern|csimp)(?![\w'])")  # what runs is another definition than the one that is read
HIDES = re.compile(r"(?<![\w.'])(?:optParam|autoParam)(?![\w'])|(?:@|(?<![\w.'])attribute\s*)\[[^\]]*(?<![\w.'])(?:default_)?instance(?![\w'])[^\]]*\]")  # a default value or an instance that is not written as one
# A command that `parse` reads, or refuses, in the first column alone: anywhere else it is refused by its word (row 560).
INNER = re.compile(r"(?<![\w.'])(macro|macro_rules|syntax|declare_syntax_cat|notation|infix[lr]?|prefix|postfix|elab|elab_rules|instance|structure|class|inductive|opaque|axiom|alias|export)(?![\w'])")
PARSED = {}
Tok = collections.namedtuple("Tok", "s line col first end")
Read = collections.namedtuple("Read", "where line kinds text")  # kinds: {name of a scrutinee: frozenset of constructors}


class Refused(Exception):
    pass


@functools.lru_cache(maxsize=None)
def strip(text, name):
    """Comments and the text of strings to blanks, every line and column kept. A string that prints a flag is code, and is refused."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth or two == "/-":
            j = i + 2 if two in ("/-", "-/") else i + 1
            depth += (two == "/-") - (two == "-/")
            if depth:
                m = NEST.search(text, j)
                j = m.start() if m else n
            out.append(re.sub(r"[^\n]", " ", text[i:j]))
            i = j
        elif two == "--":
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif text[i] == '"':
            m = re.compile(r'"(?:\\.|[^"\\])*"', re.S).match(text, i)
            if not m:
                raise Refused(f"{name}:{text.count(chr(10), 0, i) + 1}: a string that does not end")
            body = m.group()[1:-1]
            shown = re.sub(r"[^\n]", " ", body)
            if text[i - 1:i] == "!":
                line, bare = f"{name}:{text.count(chr(10), 0, i) + 1}", re.sub(r"\\.", "  ", body, flags=re.S)
                if re.search(r"\{[^}]*\bflags\b", bare):
                    raise Refused(f"{line}: a string that prints a flag: this gate does not read inside strings")
                shown = re.sub(r"[^{}]*(\{[^{}]*\}|$)", lambda b: re.sub(r"[^\n]", " ", b.group()[:b.start(1) - b.start()]) + b.group(1), bare)
                if bare.count("{") != len(re.findall(r"\{[^{}]*\}", bare)) or "\n" in shown and shown.strip():
                    raise Refused(f"{line}: a string that prints something, with a string or a line inside it")
            out.append('"' + shown + (" " if "\n" in shown else '"'))
            i = m.end()
        elif re.match(r"'(\\.|[^\\'])'", text[i:i + 4]) and not re.match(r"[\w'!?]", text[i - 1:i] or " "):
            m = re.match(r"'(\\.|[^\\'])'", text[i:i + 4])
            out.append(" " * m.end())
            i += m.end()
        else:
            j = MARK.search(text, i + 1)
            j = j.start() if j else n
            out.append(text[i:j])
            i = j
    return "".join(out)


def tokens(code, above=0):
    """The tokens of a piece of a file that has `above` lines over it."""
    out = []
    for ln, line in enumerate(code.split("\n"), above + 1):
        first = True
        for m in TOKEN.finditer(line):
            out.append(Tok("=>" if m.group() == "↦" else m.group(), ln, m.start(), first, m.end()))
            first = False
    return out


def plain_name(word):
    return word.removeprefix("_root_.").removeprefix("X86.")


# The types whose values hold no state and no function of one (row 549). A `BitVec` with one word or one bracket behind it: what follows an arrow or a `×` may be a state.
PLAIN = re.compile(r"Bool|Nat|Int|Val|Flags|UInt(?:8|16|32|64)|BitVec (?:[\w.]+|\( [^()→×]* \))")


def opened(code):
    """The words that the `open` lines of a file name (row 549). A name may go on in the next line, so the words run until the first that begins a command or is no name;
    `open A (f)` opens A for one name, and `«A»` and `_root_.A` are A. A name in `«»` that is no word is none here."""
    code, words = re.sub(r"«([^»\n]*)»", lambda m: m[1] if re.fullmatch(ID, m[1]) and m[1] not in HEADS else "_", code), set()
    for m in re.finditer(rf"(?<![\w.])open((?:\s+{ID}(?:\.{ID})*)+)", code):
        words |= set(map(plain_name, itertools.takewhile(lambda w: w not in HEADS | {"in"}, m[1].split())))
    return words


class Def:
    """One `def`: its full name, its parameters (name, type, explicit), the positions that its own patterns match, and its body."""

    def __init__(self, path, space, toks):
        self.path, self.toks = path, toks
        self.short = toks[1].s.split(".")[-1]
        self.full = ".".join([*space, toks[1].s])
        self.params, self.defaults, self.untyped, i, depth = [], [], None, 2, 0
        while i < len(toks) and toks[i].s in OPEN:
            j = close(toks, i)
            inner = [t.s for t in toks[i + 1:j]]
            if ":" in inner:
                k = inner.index(":")
                kind = [plain_name(x) for x in (inner[k + 1:inner.index(":=")] if ":=" in inner else inner[k + 1:])]
                self.params += [(nm, " ".join(kind), toks[i].s == "(") for nm in inner[:k]]
                self.defaults += [toks[i + 2 + inner.index(":="):j]] if ":=" in inner else []
            elif toks[i].s != "[":  # `[Inhabited A]` is a type by itself
                self.untyped = self.untyped or toks[i]
            i = j + 1
        if i < len(toks) and toks[i].s not in (":", ":=", "|"):
            self.untyped = self.untyped or toks[i]
        sig = i
        while i < len(toks) and not (depth == 0 and (toks[i].s == ":=" or toks[i].s == "|" and toks[i].first)):
            depth += (toks[i].s in OPEN) - (toks[i].s in CLOSE)
            i += 1
        self.lo = i + 1 if i < len(toks) and toks[i].s == ":=" else i
        self.takes, part = [], []
        for t in toks[sig + 1:i]:  # what the type after the colon still takes: `SysFlagOp → Cpu`
            if t.s == "→":
                self.takes.append(" ".join(part))
                part = []
            else:
                part.append(plain_name(t.s))
        self.gives = part  # the type of what it gives: nothing where none is written
        self.locals, self.binders = {p[0] for p in self.params}, set()
        for i in range(self.lo, len(toks)):
            if toks[i].s in ("let", "fun", "have"):
                j, depth = i + 1, 0
                while j < len(toks) and not (depth == 0 and toks[j].s in (":=", "=>", ":", "←")):
                    depth += (toks[j].s in OPEN) - (toks[j].s in CLOSE)
                    if re.fullmatch(ID, toks[j].s) and not (depth and toks[j + 1].s == ":="):  # `{ flags := g, .. }` binds g
                        self.locals.add(toks[j].s)
                        self.binders.add(j)
                    j += 1
        self.groups, self.matches = groups(self)  # and for each group the token of its `match`, None for the function's own patterns

    def local(self, name, i):
        """May the name at token i be a local one: a parameter, or bound before it in the arms that it stands in."""
        if name not in self.locals or name in {p[0] for p in self.params}:
            return name in self.locals
        return any(b < i and self.toks[b].s == name and all(lo <= i < hi for _, arms in self.groups for _, lo, hi in arms if lo <= b < hi) for b in self.binders)

    def explicit(self):
        return [p for p in self.params if p[2]] + [(f"#{i}", t, True) for i, t in enumerate(self.takes)]


def close(toks, i):
    depth = 0
    for j in range(i, len(toks)):
        depth += (toks[j].s in OPEN) - (toks[j].s in CLOSE)
        if depth == 0:
            return j
    raise Refused(f"line {toks[i].line}: a bracket that does not close")


def arms_at(toks, i, hi):
    """The arms of a group whose first `|` is token i, first in its line: [(patterns, from, to)], a pattern being its tokens. An operator that begins a line
    goes on with the last arm, wherever it stands: `| _ => s` and `|> f` under it give `f s` for that arm."""
    col, starts, j = toks[i].col, [], i
    while j < hi:
        if toks[j].first and toks[j].col <= col:
            if toks[j].s == "|" and toks[j].col == col:
                starts.append(j)
            elif ends(toks, j) or toks[j].s in WORDS:
                break
        j += 1
    out, pending = [], []
    for a, b in zip(starts, starts[1:] + [j]):
        k, depth = a + 1, 0
        cur = []
        while k < b and not (toks[k].s == "=>" and depth == 0):
            depth += (toks[k].s in OPEN) - (toks[k].s in CLOSE)
            if toks[k].s == "|" and depth == 0:
                pending.append(cur)
                cur = []
            else:
                cur.append(toks[k].s)
            k += 1
        pending.append(cur)
        if k < b:
            out.append((pending, k + 1, b))
            pending = []
    return out


def groups(d):
    """[(what is matched: the names, one for each pattern, or None for an expression; its arms)]"""
    toks, out, at = d.toks, [], []
    if d.lo < len(toks) and toks[d.lo].s == "|":
        at.append(None)
        out.append(([f"#{i}" for i in range(len(d.takes))], arms_at(toks, d.lo, len(toks))))
    for i in range(d.lo, len(toks)):
        if toks[i].s != "match":
            continue
        j, depth, names, part = i + 1, 0, [], []
        while j < len(toks) and not (toks[j].s == "with" and depth == 0):
            depth += (toks[j].s in OPEN) - (toks[j].s in CLOSE)
            if toks[j].s == "," and depth == 0:
                names.append(part)
                part = []
            else:
                part.append(toks[j].s)
            j += 1
        names.append(part)
        if j + 1 < len(toks) and toks[j + 1].s == "|" and toks[j + 1].first:
            at.append(i)
            out.append(([p[0] if len(p) == 1 else None for p in names], arms_at(toks, j + 1, len(toks))))
    return out, at


def glued(toks, j):
    """Does token j hang on the one before it: `(..).cf`, `xs[0]`, `s!"..."`?"""
    return j > 0 and toks[j].s[0] in '.["' and toks[j - 1].end == toks[j].col and toks[j - 1].line == toks[j].line


def ends(toks, j):
    """Does an expression that has token j behind it end there? A new line ends it only if it begins with a thing: an operator there goes on with it."""
    if j >= len(toks) or toks[j].s in CLOSE or toks[j].s in (",", ";", "else"):
        return True
    s = toks[j].s
    if s == "|":
        return toks[j].first
    return toks[j].first and (s in OPEN or s in ("let", "have", "if", "match") or s not in WORDS and re.match(rf"{ID}|\d|\"", s) is not None)


def around(toks, i, lo):
    """The bracket that token i stands in, or None."""
    depth = 0
    for j in range(i - 1, lo - 1, -1):
        depth += (toks[j].s in CLOSE) - (toks[j].s in OPEN)
        if depth < 0:
            return j
    return None


class Model:
    def __init__(self, root):
        self.root, self.defs, self.enums, self.ops, self.others, seen, todo = root, collections.defaultdict(list), {}, {}, [], set(), [SEM]
        self.opened = set()
        while todo:
            path = todo.pop()
            if path in seen:
                continue
            seen.add(path)
            code = strip(read(root, path), path)
            todo += [m.replace(".", "/") + ".lean" for m in re.findall(r"\bimport\s+(?:all\s+)?(X86\.\S+)", code)]
            self.opened |= opened(code)
            other = RUNS_AS.search(code)
            if other:
                raise Refused(f"{path}:{code.count(chr(10), 0, other.start()) + 1}: `{other.group()}`: what runs is another definition than the one that this reads")
            hidden = HIDES.search(code)
            if hidden:
                raise Refused(f"{path}:{code.count(chr(10), 0, hidden.start()) + 1}: `{hidden.group()}`: a default value or an instance where this does not look for one")
            self.file(path, code)
        self.files = sorted(seen)
        self.memo, self.busy, self.kept, self.mentions = {}, set(), set(), collections.Counter()
        steps = [d for d in self.defs["step"] if d.path == SEM and d.full == "X86.step"]
        if len(steps) != 1:
            raise Refused(f"{len(steps)} definitions of X86.step in {SEM}, not one")
        self.step = steps[0]
        for path, what, toks in self.others:  # a type or an instance runs functions that no arm calls by name
            runs, holder = False, what.split(" ")[1] in HOLDERS
            for t, after in zip(toks, [*toks[1:], toks[-1]]):  # what stands behind a `:=` or an arrow is run; before it a name is a constructor's or a field's
                runs = (runs and not (holder and t.first and after.s == ":")) or t.s in (":=", "=>")
                if holder and not runs:  # the record itself: its fields name the flags, and their default values must not
                    continue
                named = [g for part in t.s.split(".") for g in self.defs.get(part, ()) if runs and g is not self.step]
                if re.search(r"(^|\.)[fF]lags(\.|$)", t.s) or any(self.state_reads(g) or any(p[1] == "Flags" for p in g.params) for g in named):
                    raise Refused(f"{path}:{t.line}: `{what}` names the flags or a function that reads one ({t.s}), and this gate does not follow them there")
        for g in (g for gs in self.defs.values() for g in gs if g is not self.step):
            untold = (not g.gives and g.params) or (not g.gives or {"Type", "Sort"} & set(g.gives)) and any(t.s.split(".")[-1] == "Flags" for t in g.toks)
            if untold or "Flags" in g.gives and (g.gives != ["Flags"] or any("flags" in t.s.split(".") for t in g.toks[2:])):
                raise Refused(f"{g.path}:{g.toks[0].line}: {g.full} gives {' '.join(g.gives) or 'what it does not say'}: this gate follows a function of a "
                              "record of flags that gives one, and no function of the state that does, no pair and no option")
            whole = self.hands_on(g) if "Flags" in g.gives else None
            if whole:
                raise Refused(f"{g.path}:{whole.line}: {g.full} gives Flags and hands on `{whole.s}`, which may hold a state, whole: what reads it there, this "
                              "gate does not follow")
            self.unread(g)
        self.unread(self.step)

    def hands_on(self, g, seen=()):
        """The token where a function takes a state, or anything but the plain values of the model, and uses it otherwise than by a field of the state: line 297's
        `{ .. with cf := readerBox.read s }`. By patterns, any such parameter is one. A field of another record may hold a state, and what stands behind the state's dot may be a
        function that hands it on in its turn, or makes another (row 549: `w.c`, `s.readCf`, `s.next`). X86/ has no function that gives Flags and takes a state."""
        plain = lambda kind: PLAIN.fullmatch(kind) or kind.split(".")[-1] in self.enums
        held = {p[0]: p[1] for p in g.params if not plain(p[1])}

        def whole(t):
            name, _, field = t.s.partition(".")
            called = [f for f in self.defs.get(field.split(".")[0], ()) if f is not g and f not in seen]
            return name in held and (not field or held[name] != "Cpu" or any(not plain(" ".join(f.gives)) or self.hands_on(f, (*seen, g)) for f in called))
        return g.toks[1] if not all(map(plain, g.takes)) else next((t for t in g.toks[g.lo:] if whole(t)), None)

    def unread(self, g):
        """Refuse what this has no rule for, with its line. X86/ has none of it (row 537: each of them read CLEAN, or red by luck)."""
        toks = g.toks

        def no(t, what):
            raise Refused(f"{g.path}:{t.line}: {g.full} has {what}, and this gate has no rule for that: {self.text(g, t.line)[:90]}")
        if g.untyped:
            no(g.untyped, "a parameter without a type")
        for value in g.defaults:
            if len(value) != 1 or not (value[0].s in ("true", "false", "none", "default") or re.match(r"\d|\"|\.", value[0].s)):
                no(value[0] if value else toks[0], "a default value that is no constant")
        for i, t in enumerate(toks):
            if t.s in NO_RULE:
                no(t, f"`{t.s}`")
            if t.s not in ("let", "have"):
                continue
            if toks[i - 1].s in ("if", "while"):
                no(t, f"`{toks[i - 1].s} let`")
            j, depth, typed = i + 1, 0, None  # typed: the depth of the brackets in which a `:` was met; behind it stands a type, and no pattern
            while j < len(toks) and not (depth == 0 and toks[j].s in (":=", ":", "←")):
                s = toks[j].s
                depth += (s in OPEN) - (s in CLOSE)
                typed = depth if s == ":" and typed is None else None if typed is not None and depth < typed else typed
                if typed is not None and s == ":=":
                    no(toks[j], "a default value in a `let`")
                if typed is None and (s in MAY_FAIL or "." in s and s != ".." or re.match(r"\d|\"", s)):
                    no(t, "a `let` whose pattern may fail")
                j += 1
        for b in g.binders:
            for f in self.defs.get(toks[b].s, ()):
                space = f.full.rpartition(".")[0]
                seen = (g.full + ".").startswith(space + ".") or any(("." + space).endswith("." + o) for o in self.opened)
                if seen and f is not self.step and self.state_reads(f):
                    no(toks[b], f"a local name that is a function which reads a flag too, `{toks[b].s}`")

    def file(self, path, code):
        """The definitions and the enumerated types of one file. Read once for each text: nothing changes them afterwards."""
        if (path, code) not in PARSED:
            was = self.defs, self.enums, self.ops, self.others
            self.defs, self.enums, self.ops, self.others = collections.defaultdict(list), {}, {}, []
            self.parse(path, code)
            PARSED[path, code] = self.defs, self.enums, self.ops, self.others
            self.defs, self.enums, self.ops, self.others = was
        defs, enums, ops, others = PARSED[path, code]
        self.others += others
        for name, ds in defs.items():
            self.defs[name] += ds
        self.enums.update(enums)
        self.ops = ops or self.ops

    def parse(self, path, code):
        space, stack = [], []
        lines = code.split("\n")
        heads = [i for i, ln in enumerate(lines) if ln[:1].strip() and ln[0] not in "|)}]"] + [len(lines)]
        for a, b in zip(heads, heads[1:]):
            m = re.match(r"(?:noncomputable\s+)?(namespace|section|end)\b\s*(\S*)", lines[a])
            if m:
                stack = [*stack, m.group(2) if m.group(1) == "namespace" else ""] if m.group(1) != "end" else stack[:-1]
                space = [x for x in stack if x]
            head = re.match(r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|partial|noncomputable|unsafe)\s+)*(def|abbrev|inductive)\b", lines[a])
            for n in range(a, b):
                for w in re.finditer(r"(?<![\w.'])(def|abbrev|mutual|variable|renaming)(?![\w'])", lines[n]):
                    if not (head and n == a and w.start() == head.start(1)):
                        raise Refused(f"{path}:{n + 1}: a `{w.group()}` that this does not read: {lines[n].strip()[:90]}")
            other = re.match(r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|partial|noncomputable|unsafe|scoped|local|public|meta)\s+)*(\w+)\s*(\S*)", lines[a])
            for n in range(a, b):
                for w in INNER.finditer(lines[n]):
                    if not (other and n == a and w.start() == other.start(1)):
                        raise Refused(f"{path}:{n + 1}: a `{w.group()}` that this does not read: {lines[n].strip()[:90]}")
            if other and other.group(1) not in HEADS:
                raise Refused(f"{path}:{a + 1}: a `{other.group(1)}`, which this does not read: {lines[a].strip()[:90]}")
            if other and other.group(1) in ("instance", "structure", "class", "inductive"):
                self.others.append((path, other.group(1) + " " + other.group(2), tokens("\n".join(lines[a:b]), a)))
            if m or not head:
                continue
            toks = tokens(" " * head.start(1) + lines[a][head.start(1):] + "\n" + "\n".join(lines[a + 1:b]), a)
            if head.group(1) == "inductive":
                self.inductive(toks)
            else:
                d = Def(path, space, toks)
                self.defs[d.short].append(d)

    def inductive(self, toks):
        name, ctors, i = toks[1].s, {}, 2
        while i < len(toks):
            if toks[i].s == "deriving":
                break
            if toks[i].s == "|" and i + 1 < len(toks):
                ctor, i = toks[i + 1].s, i + 2
                first = None
                if i < len(toks) and toks[i].s == "(":
                    inner = [t.s for t in toks[i + 1:close(toks, i)]]
                    first = inner[inner.index(":") + 1] if ":" in inner else "?"
                elif i < len(toks) and toks[i].s not in ("|", "deriving"):
                    first = "?"
                ctors[ctor] = first
                while i < len(toks) and toks[i].s not in ("|", "deriving"):
                    i = close(toks, i) + 1 if toks[i].s in OPEN else i + 1
            else:
                i += 1
        if name == "Op":
            self.ops = ctors
        elif ctors and not any(ctors.values()):
            self.enums[name] = list(ctors)

    # ── what stands where ────────────────────────────────────────────────────

    def kinds_at(self, d, i, types):
        """The constructors that the arms around token i leave open, for each matched name of an enumerated type."""
        out = {}
        for names, arms in d.groups:
            hit = [n for n, (_, lo, hi) in enumerate(arms) if lo <= i < hi]
            if not hit:
                continue
            for pos, name in enumerate(names):
                full = self.enums.get(types.get(name))
                if not full:
                    continue
                column = [[self.column(p, pos, len(names)) for p in pats] for pats, _, _ in arms]
                if any(c is None for row in column for c in row):
                    continue
                here, before = set(), set()
                for n, row in enumerate(column[:hit[0] + 1]):
                    got = set()
                    for c in row:
                        got |= {c[1:]} if c.startswith(".") else set(full)
                    if n == hit[0]:
                        # a name or `_` is what no earlier arm took whole, when this is the only thing matched
                        here = got - before if len(names) == 1 else got
                    before |= got
                out[name] = out.get(name, frozenset(full)) & frozenset(here)
        return out

    @staticmethod
    def column(pattern, pos, n):
        """The one token that stands at place `pos` of a pattern of n places: `.ctor`, or a name or `_` for any. None: this cannot tell."""
        parts, part, depth = [], [], 0
        for t in pattern:
            depth += (t in OPEN) - (t in CLOSE)
            if t == "," and depth == 0:
                parts.append(part)
                part = []
            else:
                part.append(t)
        parts.append(part)
        return parts[pos][0] if len(parts) == n and len(parts[pos]) == 1 else None

    @staticmethod
    def target(d, i):
        """What the value at token i is given to: ("let", names, index of the let) or ("field", [name], None), or None."""
        toks, depth, j = d.toks, 0, i - 1
        while j >= d.lo:
            s = toks[j].s
            if s in CLOSE:
                depth += 1
            elif s in OPEN:
                depth -= 1
            elif depth <= 0 and s == ";":
                return None  # the `let` before it has its value already
            elif depth <= 0 and s == ":=":
                if toks[j - 1].first or toks[j - 2].s in ("with", ",", "{"):
                    return "field", [toks[j - 1].s], None
                k = j - 1
                while k >= d.lo and toks[k].s != "let" and toks[k].line == toks[j].line:
                    k -= 1
                if k >= d.lo and toks[k].s == "let":
                    if not Model.inside(toks, k, i):
                        return None
                    names, deep = [], 0
                    for t in toks[k + 1:j]:
                        deep += (t.s in OPEN) - (t.s in CLOSE)
                        if t.s == ":" and deep > 0:
                            raise Refused(f"{d.path}:{t.line}: a type inside the pattern of a `let`: this reads the names before it alone")
                        if t.s == ":":
                            break
                        if re.fullmatch(ID, t.s):
                            names.append(t.s)
                    return "let", names, k
                return None
            j -= 1
        return None

    @staticmethod
    def inside(toks, k, i):
        """Is token i still in the value of the `let` at token k: no line between them starts at the let's column or left of it."""
        return not any(t.first and t.col <= toks[k].col for t in toks[k + 1:i + 1])

    @staticmethod
    def scope(d, k, i):
        """The tokens where the names of the `let` at k can be used, its value being known to reach token i. A `let` that begins its line: to the first line
        that starts left of it. Another: to the end of the arm or of the bracket that it stands in, which is too much rather than too little."""
        toks, own = d.toks, d.toks[k].first
        stop = min((hi for _, arms in d.groups for _, lo, hi in arms if lo <= k < hi), default=len(toks))
        body, last, depth, j = None, k, 0, k + 1
        while j < stop:
            t = toks[j]
            if depth == 0 and t.first and t.col <= toks[k].col and ends(toks, j):  # an operator goes on with the body
                if own and t.col < toks[k].col:
                    break
                body, last = body or j, j
            depth += (t.s in OPEN) - (t.s in CLOSE)
            if depth < 0:
                break
            if depth == 0 and t.s == ";":
                body, last = body or j + 1, None
            j += 1
        if toks[k - 1].s != "if" and (body is None or own and last is not None and toks[last].s in ("let", "have")):
            raise Refused(f"{d.path}:{toks[k].line}: a `let` without a body that this can find: {Model.text(d, toks[k].line)}")
        return max(body or 0, i + 1), j

    @staticmethod
    def atom_left(toks, j, lo):
        """The first token of the atom that ends at token j, or None when none does."""
        s = toks[j].s
        if s in CLOSE:
            depth = 0
            while j >= lo:
                depth += (toks[j].s in CLOSE) - (toks[j].s in OPEN)
                if depth == 0:
                    return j
                j -= 1
            return None
        return j if s not in WORDS and re.match(rf"\.?{ID}|\d|\"", s) else None

    def call_of(self, d, i):
        """(head token, how many atoms stand before the one that ends at token i) when that is an argument by itself, else None. A mention that begins a
        statement is no argument: a word stands there, or the count runs past the parameters, and it stays a read."""
        toks, j, n, head = d.toks, i, 0, None
        while j - 1 >= d.lo and self.let_before(toks, j, d.lo) is None:  # a new statement is no argument of the line over it
            k = self.atom_left(toks, j - 1, d.lo)
            if k is None:
                break
            hangs = glued(toks, j)
            j = k
            n += not hangs
            head = j
            if toks[j].s == "(" and toks[j + 2].s == ":=":  # a named argument: the place of the others is not known
                return None
        if head is None or toks[j - 1].s == "@":
            return None
        return self.head(toks, j, i), n, j

    @staticmethod
    def head(toks, j, i):
        """The head that begins at token j: `(..).f` is headed by its `.f`."""
        if toks[j].s in OPEN:
            k = close(toks, j) + 1
            if k < i and glued(toks, k):
                return k
        return j

    def resolve(self, d, i):
        """[(definition, does the text before the last dot stand for an argument)] for the name at token i. A local name is no function of the model, and
        `unread` refuses one that is a reader's name too."""
        return self.named(d, i, d.toks[i].s.split("."))

    def owners(self, d, i):
        """The definitions that stand before a dot of the name at token i: `readerBox` in `readerBox.read` (row 560). What they read, a field of theirs may read.
        `x.f` calls `T.f` for an `x` of type T alone, so one with no parameter of its own type is not meant; another name for a type counts as any."""
        parts = d.toks[i].s.split(".")
        takes = lambda g: any(t.split(" ")[0] == g.full.split(".")[-2] or t.split(" ")[0] in self.defs for _, t, _ in g.explicit())
        return [g for n in range(1, len(parts)) for g, method in self.named(d, i, parts[:n]) if not method or takes(g)]

    def named(self, d, i, parts):
        if not re.fullmatch(ID, parts[-1]) or (len(parts) == 1 and d.local(parts[0], i)):
            return []
        out = []
        for g in self.defs.get(parts[-1], ()):
            if g is getattr(self, "step", None):
                continue
            named = ("." + g.full).endswith("." + ".".join(parts))
            if named or parts[0] == "" or parts[0] in d.locals or parts[0][:1].islower():
                if named and parts[0] != "":
                    out.append((g, False))
                elif len(parts) > 1 and g.full.rpartition(".")[0] not in ("", "X86"):  # a function of the model's own namespace is no method; behind any other name it may be one
                    out.append((g, True))
        return out

    def places(self, g, method):
        """The explicit parameters in the order in which a call writes them; a method call has its receiver already."""
        ps = g.explicit()
        if method:
            owner = g.full.split(".")[-2]
            at = next((n for n, p in enumerate(ps) if p[1].split(" ")[0] == owner), 0)
            return ps[:at] + ps[at + 1:]
        return ps

    @staticmethod
    def atoms(d, i):
        """The atoms written after token i: [(the text of one token, or None for a longer one; its last token)]"""
        toks, j, out = d.toks, i + 1, []
        while j < len(toks):
            s = toks[j].s
            k = close(toks, j) if s in OPEN else j
            if s not in OPEN and (s in WORDS or not re.match(rf"\.?{ID}|\d|\"|_", s)):
                break
            if glued(toks, j):
                if out:
                    out[-1] = None, k
            else:
                out.append((None if s in OPEN else s, k))
            j = k + 1
        return out

    @staticmethod
    def place(d, a, b):
        """Where the value of the expression in tokens a to b goes, unchanged: ("with", the brace) · ("field", its name, the brace) · ("let", its names, the
        `let`, did it come through a branch) · ("tail",) · ("here", a, b): none of these, the brackets round it taken in · None: a part of it is taken."""
        toks, open_, branch = d.toks, False, False  # open_: an `if`, a `match` or a `let` in front: it goes on to the end of what it stands in
        while a > d.lo and glued(toks, a):
            a = Model.atom_left(toks, a - 1, d.lo)
            if a is None:
                return None
        while True:
            p, lo = toks[a - 1].s, d.lo
            if a > lo and p == "(" and (open_ or close(toks, a - 1) == b + 1):
                a, b, open_ = a - 1, close(toks, a - 1), False
                continue
            if a > lo and p == "{" and not open_ and b + 1 < len(toks) and toks[b + 1].s == "with":
                return "with", a - 1
            if not open_ and not ends(toks, b + 1):
                return "here", a, b
            up = Model.let_before(toks, a, lo)
            if up is None and a == lo:
                return ("tail",)
            if up is None and p == ":=":
                to, brace = Model.target(d, a), around(toks, a, lo)
                if to and to[0] == "let":
                    return *to, branch
                return ("field", to[1][0], brace) if to and brace is not None and toks[brace].s == "{" else None
            if up is None and p in ("then", "else"):
                up, need, j = None, 1, a - 2
                while j >= lo and up is None:
                    need += (toks[j].s == "else") - (toks[j].s == "if")
                    up = j if need == 0 else None
                    j -= 1
                branch = True
            elif up is None and p == "=>":
                for m, (_, arms) in zip(d.matches, d.groups):
                    if any(lo_ == a for _, lo_, _ in arms):
                        if m is None:
                            return ("tail",)
                        up, branch = m, True
            if up is None:
                return None if open_ else ("here", a, b)
            a, open_ = up, True

    @staticmethod
    def let_before(toks, a, lo):
        """The `let` whose body begins at token a: the line over it at its own column, or what a `;` ends. None: no `let`."""
        depth, semi = 0, toks[a - 1].s == ";"
        if not semi and not toks[a].first:
            return None
        for j in range(a - 1, lo - 1, -1):
            depth += (toks[j].s in CLOSE) - (toks[j].s in OPEN)
            if depth < 0:
                return None
            if depth == 0 and toks[j].s in ("let", "have") and (semi or toks[j].first and toks[j].col == toks[a].col):
                return j
            if depth == 0 and not semi and toks[j].first and toks[j].col <= toks[a].col:
                return None
        return None

    # ── the reads ────────────────────────────────────────────────────────────

    def carry(self, d, i, call, g, method, reads, here):
        """The reads of a called function, said of the caller: a kind stays known when the call hands on a matched name or a constructor."""
        written = dict(zip([p[0] for p in self.places(g, method)], [x for x, _ in self.atoms(d, call)]))
        out = []
        for r in reads:
            kinds, dead = dict(here), False
            for name, only in r.kinds.items():
                given = written.get(name)
                if given and given.startswith(".") and given[1:] not in only:
                    dead = True
                elif given and re.fullmatch(ID, given):
                    kinds[given] = kinds.get(given, only) & only
            if not dead and all(kinds.values()):
                out.append(Read(f"{d.short} -> {r.where}", d.toks[i].line, kinds, r.text))
        return out

    def param_reads(self, g, name):
        """The reads of the parameter `name` in the function g."""
        key = (g.full, g.path, name)
        if key in self.busy:
            return []
        if key not in self.memo:
            self.busy.add(key)
            types = {p[0]: p[1] for p in g.explicit()}
            whole = types.get(name) == "Flags"
            if name.startswith("#"):  # matched by the function's own patterns, under a name that this does not follow
                self.memo[key] = [Read(g.short, g.toks[0].line, {}, "a parameter without a name")]
            else:
                self.memo[key] = self.follow(g, g.lo, len(g.toks), {name: "flags" if whole else "value"}, types)
            self.busy.discard(key)
        return self.memo[key]

    def state_reads(self, g):
        """The reads of a flag of any state in the function g."""
        key = (g.full, g.path, None)
        if key in self.busy:
            return []
        if key not in self.memo:
            self.busy.add(key)
            self.memo[key] = self.follow(g, g.lo, len(g.toks), {}, {p[0]: p[1] for p in g.explicit()}, state=True)
            self.busy.discard(key)
        return self.memo[key]

    def follow(self, d, lo, hi, names, types, state=False, outer=None):
        """Every read in the tokens lo to hi: of the names given ("flags": a whole record; "value": anything made of a flag) and, with
        `state`, of the flags of a state and of what the called functions read of theirs."""
        out, toks, outer = [], d.toks, outer or {}
        for i in range(lo, hi):
            t = toks[i]
            shown = re.findall(rf"{ID}(?:\.{ID})*", t.s) if t.s[0] == '"' else []
            bound = state and i in d.binders and t.s == "flags" and (around(toks, i, d.lo) or 0) and toks[around(toks, i, d.lo)].s == "{"
            if i in d.binders and not bound:
                continue
            parts = t.s.split(".")
            here = self.kinds_at(d, i, types)
            for k, v in outer.items():
                here[k] = here.get(k, v) & v
            if not all(here.values()):
                continue
            if bound or any(x.split(".")[0] in names or state and any(self.state_reads(g) for part in x.split(".") for g in self.defs.get(part, ())) for x in shown):
                out.append(Read(d.short, t.line, here, self.text(d, t.line)))  # `let { flags, .. } := s`, or a string that prints it
                continue
            if i + 1 < hi and toks[i + 1].s == ":=" and (toks[i - 1].s in ("with", ",", "{") or toks[i - 1].line < t.line):
                if t.s == "flags" and not self.record_update(toks, i):
                    out.append(Read(d.short, t.line, here, self.text(d, t.line)))
                continue  # the name of a field that is written
            mode, rest = None, []
            if parts[0] in names:
                mode, rest = names[parts[0]], parts[1:]
                if mode == "state":
                    mode = None
            if mode is None and state and "flags" in parts and not (parts[0] == "flags" and len(parts) == 1 and "flags" in d.locals):
                mode, rest = "flags", parts[parts.index("flags") + 1:]
            if mode is None and state:
                for g, method in self.resolve(d, i):
                    inner = self.state_reads(g)
                    if inner:
                        out += self.carry(d, i, i, g, method, inner, here)
                out += [Read(f"{d.short} -> {r.where}", t.line, here, r.text) for g in self.owners(d, i) for r in self.state_reads(g)]
                continue
            if mode is None:
                continue
            self.mentions[(d.path, d.full, t.line, t.col)] += 1
            out += self.mention(d, i, hi, mode, rest, types, here, outer)
        return out

    @staticmethod
    def record_update(toks, i):
        depth, j = 0, i - 1
        while j >= 0:
            depth += (toks[j].s in CLOSE) - (toks[j].s in OPEN)
            if depth < 0:
                return any(t.s == "with" for t in toks[j:i])
            j -= 1
        return False

    @staticmethod
    def text(d, line):
        return " ".join(t.s for t in d.toks if t.line == line)

    def mention(self, d, i, hi, mode, rest, types, here, outer):
        t, to = d.toks[i], self.target(d, i)
        me = [Read(d.short, t.line, here, self.text(d, t.line))]
        if mode == "flags" and not rest:
            return self.made(d, i, i, me, types, here, outer, hi)
        if mode == "flags" and len(rest) == 1:
            at = self.place(d, i, i)
            if at and at[0] == "field" and at[1] == rest[0]:
                return self.made(d, at[2], close(d.toks, at[2]), me, types, here, outer, hi)
            if at and at[0] == "let" and at[1] == rest and at[3]:
                return self.keep(d, at, i, me, types, here, outer, hi)
        call = self.call_of(d, i)
        if call:
            found = self.resolve(d, call[0])
            if found:
                out, known = [], True
                for g, method in found:
                    ps = self.places(g, method)
                    n = call[1] - 1
                    if not 0 <= n < len(ps):
                        known = False
                        break
                    out += self.carry(d, i, call[0], g, method, self.param_reads(g, ps[n][0]), here)
                if known:
                    # what the function makes of a flag that it reads may still be named by a `let`: the read stands at the call, for the kinds there
                    return out
        if to and to[0] == "let":
            return self.uses(d, to, i, hi, "value", types, outer, here)
        return me

    def made(self, d, a, b, me, types, here, outer, hi):
        """The reads of the record of flags that stands in tokens a to b. `me`: the read that it is where nothing here knows what becomes of it."""
        at = self.place(d, a, b)
        if at and at[0] == "with":
            return self.made(d, at[1], close(d.toks, at[1]), me, types, here, outer, hi)
        if at and (at[0] == "field" and at[1] == "flags" or at[0] == "tail" and d.gives == ["Flags"]):
            return []
        if at and at[0] == "let" and len(at[1]) == 1:
            return self.uses(d, at, b, hi, "flags", types, outer, here)
        call = self.call_of(d, at[1]) if at and at[0] == "here" else None
        found = self.resolve(d, call[0]) if call else []
        out = []
        for g, method in found:
            ps, n, atoms = self.places(g, method), call[1] - 1, self.atoms(d, call[0])
            if not 0 <= n < len(ps) or len(atoms) < len(ps):
                return me
            out += self.carry(d, a, call[0], g, method, self.param_reads(g, ps[n][0]), here)
            if "Flags" in g.gives:
                out += self.made(d, call[2], atoms[len(ps) - 1][1], me, types, here, outer, hi)
        return out if found else me

    def uses(self, d, to, i, hi, mode, types, outer, here):
        lo, end = self.scope(d, to[2], i)
        # the kinds known where the flag was taken hold for each use; a name `_` is used nowhere
        names = {n: mode for n in to[1] if n != "_"}
        merged = dict(outer)
        for k, v in here.items():
            merged[k] = merged.get(k, v) & v
        key = d.path, d.full, lo, min(end, hi), tuple(names.items()), frozenset(types.items()), frozenset(merged.items())
        if key not in self.memo:  # `let f := { f with .. }`, thirty times in a row, is thirty readings and not two to the thirtieth
            found = self.follow(d, lo, min(end, hi), names, types, outer=merged) if names else []
            self.memo[key] = list({(r.where, r.line, r.text, frozenset(r.kinds.items())): r for r in found}.values())
        return self.memo[key]

    def keep(self, d, to, i, me, types, here, outer, hi):
        """A `let` that keeps a flag under the flag's own name. Its use as that field makes a record, which is followed; any other is a thing for a person to
        read."""
        lo, end = self.scope(d, to[2], i)
        name, out = to[1][0], []
        for j in range(lo, min(end, hi)):
            s = d.toks[j].s
            if not (s.split(".")[0] == name or s[0] == '"' and name in re.findall(ID, s)) or j in d.binders or (j + 1 < len(d.toks) and d.toks[j + 1].s == ":="):
                continue
            into = self.place(d, j, j) if s == name else None
            if into and into[0] == "field" and into[1] == name:
                out += self.made(d, into[2], close(d.toks, into[2]), me, types, here, outer, hi)
            else:
                self.kept.add((d.short, name))
        return out

    def forms(self):
        """{(constructor of Op, kind or None): the reads}"""
        d, out = self.step, collections.defaultdict(list)
        main = [g for g in d.groups if any(len(p) and p[0] == ".bin" for pats, _, _ in g[1] for p in pats)]
        if len(main) != 1 or len(self.ops) < 50:
            raise Refused(f"the match of `step` on the instruction was not found ({len(main)} candidates, {len(self.ops)} constructors of Op)")
        arms = main[0][1]
        if arms[-1][2] != len(d.toks):
            raise Refused(f"something stands behind the last arm of `step`, line {d.toks[arms[-1][2]].line}: {self.text(d, d.toks[arms[-1][2]].line)[:90]}")
        types = {p[0]: p[1] for p in d.explicit()}
        first = min(lo for _, lo, _ in arms)
        if self.follow(d, d.lo, first, {}, types, state=True):
            raise Refused("`step` reads a flag before it looks at the instruction: this gate cannot say for which form")
        seen = set()
        for pats, lo, hi in arms:
            for pat in pats:
                if not pat or not pat[0].startswith("."):
                    raise Refused(f"an arm of `step` that names no constructor: {' '.join(pat)}")
                op = pat[0][1:]
                seen.add(op)
                arg = pat[1] if len(pat) > 1 and re.fullmatch(ID, pat[1]) else None
                fixed = pat[1][1:] if len(pat) > 1 and pat[1].startswith(".") else None
                kinds = self.enums.get(self.ops.get(op))
                mine = dict(types)
                if arg:
                    mine[arg] = self.ops.get(op)
                for r in self.follow(d, lo, hi, {}, mine, state=True):
                    for k in ([fixed] if fixed and kinds else r.kinds.get(arg, kinds) if kinds else [None]):
                        out[(op, k)].append(r)
        lost = set(self.ops) - seen
        if lost:
            raise Refused(f"constructors of Op without an arm in `step`: {', '.join(sorted(lost))}")
        extra = self.kept - set(KEPT_THEN_USED)
        if extra:
            raise Refused("a kept flag is handed on by its `let` and used for something else; read it and pin it in KEPT_THEN_USED: "
                          + ", ".join(f"{a}: {b}" for a, b in sorted(extra)))
        gone = set(KEPT_THEN_USED) - self.kept
        if gone:
            raise Refused("KEPT_THEN_USED names what is no longer there: " + ", ".join(f"{a}: {b}" for a, b in sorted(gone)))
        return dict(out)


def read(root, path):
    try:
        with open(os.path.join(root, path), encoding="utf-8") as fh:
            return fh.read()
    except OSError as e:
        raise Refused(f"{path}: {e.strerror}")


def armless(d):
    """The body of a definition with ARMS in the place of the arms of each group."""
    out, i = [], d.lo
    for m, (_, arms) in zip(d.matches, d.groups):
        while m is not None and i < len(d.toks) and not (i > m and d.toks[i].s == "|" and d.toks[i].first):
            out.append(d.toks[i].s)
            i += 1
        out.append("ARMS")
        i = max(i, arms[-1][2])
    return " ".join(out + [t.s for t in d.toks[i:]])


def listed(model, root):
    """{(constructor, kind)} that the vectors give `flagStates`, and the faults of the way there."""
    code = strip(read(root, VEC), VEC)
    m2 = Model.__new__(Model)
    m2.defs, m2.enums, m2.ops, m2.others = collections.defaultdict(list), {}, {}, []
    m2.file(VEC, code)

    def one(name):
        got = m2.defs.get(name, [])
        if len(got) != 1:
            raise Refused(f"{len(got)} definitions of {name} in {VEC}, not one")
        return got[0]

    def expand(op, kind, where):
        if op not in model.ops:
            raise Refused(f"{where} names .{op}, which is no constructor of Op")
        kinds = model.enums.get(model.ops[op])
        if kind and kind not in (kinds or ()):
            raise Refused(f"{where}: .{op} .{kind}: no such kind")
        return {(op, kind)} if kind else {(op, k) for k in kinds} if kinds else {(op, None)}

    def patterns(name, want):
        """The constructors whose arm of `name` gives `want`, kind by kind; a pattern narrower than a kind is refused, and so is an arm that gives the
        other value and is not the wildcard: what it takes never comes to the arms below it."""
        out, d = set(), one(name)
        body = [t.s for t in d.toks[d.lo:]]
        if len(d.groups) != 1 or body[:3] != ["match", d.params[0][0] + ".instr.op", "with"] or d.groups[0][1][-1][2] != len(d.toks):
            raise Refused(f"{name}: its body is not one `match` on the instruction of its vector")
        for pats, lo, hi in d.groups[0][1]:
            gives = " ".join(t.s for t in d.toks[lo:hi])
            if gives not in ("true", "false"):
                raise Refused(f"{name}: an arm that gives neither `true` nor `false`, line {d.toks[lo].line}: {gives[:60]}")
            if gives != want:
                if pats != [["_"]]:
                    raise Refused(f"{name}: an arm with a constructor gives `{gives}`, line {d.toks[lo].line}: only `_` may")
                continue
            for p in pats:
                if p == ["_"]:
                    raise Refused(f"{name}: a wildcard gives {want}")
                kind = p[1][1:] if len(p) > 1 and re.fullmatch(r"\." + ID, p[1]) else None
                if not re.fullmatch(r"\." + ID, p[0]) or any(x not in ("_", "..") for x in p[2 if kind else 1:]):
                    raise Refused(f"{name}: a pattern narrower than a kind: {' '.join(p)}")
                out |= expand(p[0][1:], kind, name)
        return out

    def near(name):
        """Every form that an arm of `name` may take, a narrower pattern being the whole kind: for a branch that must not have a form."""
        out, d = set(), one(name)
        for pats, lo, hi in d.groups[0][1] if len(d.groups) == 1 else [([["_"]], 0, 0)]:
            for p in pats if [t.s for t in d.toks[lo:hi]] != ["false"] else ():
                kind = p[1][1:] if len(p) > 1 and re.fullmatch(r"\." + ID, p[1]) else None
                out |= expand(p[0][1:], kind, name) if p[0].startswith(".") else {f for op in model.ops for f in expand(op, None, name)}
        return out

    faults, flag = [], patterns("isFlagVec", "true")
    if not flag:
        raise Refused("isFlagVec names no form")
    way = one("statesFor")
    flat = " ".join(t.s for t in way.toks)
    # the whole way, from the first word of the function to the branch: `last` gives its list on with others behind it, and nothing stands in between
    wired = re.match(r"def statesFor [^=]*: List Cpu := let ps := \w+ \w+ \w+ let (?P<rip>\w+) \( s : Cpu \) : Cpu := if \w+ v then \{ s with rip := \w+ \} else s "
                     r"let last \( ss : List Cpu \) : List Cpu := (?:let ss := ss \+\+ \( \w+ ss\.length \) \.map (?P=rip) )?ss \+\+ edgeStates v ss\.length "
                     r"(?P<before>(?:if \w+ v then last \( ps \+\+ \w+ ps\.length \) else )*)if isFlagVec v (?:\|\| (?P<beside>\w+) v )?then "
                      r"let ss := if isFlagVec v then ps \+\+ flagStates ps\.length else ps "
                      r"last \( if \w+ v then ss \+\+ \w+ ss\.length else ss \) (?=else match v\.instr\.op with )", flat)
    if not wired:
        faults.append("NOT WIRED: `statesFor` does not give `ps ++ flagStates ps.length` to a vector of isFlagVec, in the shape that this reads")
    earlier = re.findall(r"if (\w+) v then last", wired["before"]) if wired else []
    taken = {}
    for name in earlier:
        for f in patterns(name, "true"):
            taken[f] = name
    for f in sorted(flag & set(taken), key=str):
        faults.append(f"TAKEN EARLIER: {show(f)} is in {taken[f]}, whose branch of `statesFor` comes first and gives no flagStates")
    direct = set()
    # the forms that have states of their own: the first arm of the match behind the branches, and the function there gives on what its match makes
    m = re.search(r"else match v\.instr\.op with \| \.(\w+) k => (\w+) k ps (?=\| [._])", flat)
    if m:
        op, d = m.group(1), one(m.group(2))
        # its two matches, and every token that is not an arm of theirs
        whole = re.fullmatch(r"let (\w+) := match k with ARMS \1\.zipIdx\.map fun \( (\w+) , (\w+) \) => let \2 := \{ \2 with sys := \w+ \3 \} "
                             r"match k with ARMS", armless(d))
        last = [([p[0] for p in pats if p], " ".join(t.s for t in d.toks[lo:hi])) for pats, lo, hi in (d.groups[1][1] if whole else ())]
        kept = lambda kind: next((does for names, does in last if kind in names or "_" in names), None) == whole.group(2)
        for pats, lo, hi in (d.groups[0][1] if whole else ()):
            if " ".join(t.s for t in d.toks[lo:hi]) == "ps ++ flagStates ps.length":
                for p in pats:
                    direct |= expand(op, p[0][1:], m.group(2)) if kept(p[0]) else set()
        before = [*earlier, *([wired["beside"]] if wired and wired["beside"] else [])]
        for f in sorted(direct - flag, key=str):
            for name in (x for x in before if f in near(x)):
                faults.append(f"TAKEN EARLIER: {show(f)} is in {name}, whose branch of `statesFor` comes before its own states and gives no flagStates")
    return flag, direct, earlier, faults


def show(f):
    return f".{f[0]}" + (f" .{f[1]}" if f[1] else "")


def short(forms, model):
    """The forms as the list writes them: one entry where every kind of a constructor is in."""
    out = []
    for op in sorted({f[0] for f in forms}):
        kinds = {k for o, k in forms if o == op}
        full = model.enums.get(model.ops.get(op))
        out += [f".{op}"] if kinds == {None} or (full and kinds == set(full)) else [f".{op} .{k}" for k in sorted(kinds)]
    return out


LIMITS = ("a read that changes nothing is a read here; a state read after a write counts as the state before; nothing is said of a state taken "
          "apart by position, or compared or printed whole, of the last words of statesFor, of code outside the imports of Semantics.lean, or of whether the 32 states tell a right rule from a wrong one")


def check(root, listing=False, say=print):
    try:
        model = Model(root)
        reads = model.forms()
        flag, direct, earlier, faults = listed(model, root)
    except Refused as e:
        say(f"check_flag_vecs: REFUSED: {e}")
        return 2
    have = flag | direct
    for f in sorted(set(reads) - have, key=str):
        r = reads[f][0]
        faults.append(f"NO STATES: {show(f)} reads a flag ({r.where}, line {r.line}: {r.text}) and neither isFlagVec nor its own states give it flagStates")
    for f in sorted(have - set(reads), key=str):
        faults.append(f"READS NONE: {show(f)} has flagStates and no read of a flag was found in its arm")
    if listing:
        for op in short(set(reads), model):
            r = next(v[0] for f, v in sorted(reads.items(), key=str) if op in (f".{f[0]}", show(f)))
            say(f"  {op:18} {r.where}, line {r.line}: {r.text}")
    for x in faults:
        say(f"check_flag_vecs: {x}")
    say(f"check_flag_vecs: {'FAIL, ' + str(len(faults)) if faults else 'CLEAN'}: {len(short(set(reads), model))} forms, in {len({f[0] for f in reads})} of the "
        f"{len(model.ops)} constructors, read a flag ({len(reads)} kinds), {len(short(flag, model))} in isFlagVec and {len(short(direct, model))} by its own states; {len(model.mentions)} mentions "
        f"followed in {len(model.files)} files; {len(earlier)} earlier branches of statesFor take none of them. LIMITS: {LIMITS}")
    return 1 if faults else 0


def main():
    ap = argparse.ArgumentParser(description="the forms that read a flag are the forms that run flagStates", allow_abbrev=False)
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--list", action="store_true", help="print each form with the line that reads")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    return selftest() if a.selftest else check(a.root, a.list)


# (name, file, old text, new text, rc, the forms or the words that the faults must be about: all of them and nothing else)
NEG = "          let res := Flags.subResult sz 0 a\n"
HELP = "/-- The small-step transition.  A stopped model"
PLANTS = [
    ("a read by a `let` that is used", SEM, NEG, "          let c := s.flags.cf\n          let res := Flags.subResult sz (Flags.carryVal c) a\n", 1, {".un .neg"}),
    ("a `let` that nobody uses is no read", SEM, NEG, "          let c := s.flags.cf\n" + NEG, 0, set()),
    ("a flag in a comment is no read", SEM, NEG, "          -- s.flags.cf decides nothing\n" + NEG, 0, set()),
    ("a read with no `let`", SEM, NEG, "          let res := if s.flags.cf then 0 else Flags.subResult sz 0 a\n", 1, {".un .neg"}),
    ("a `let` of two names", SEM, NEG, "          let (c, z) := (s.flags.pf, a)\n          let res := if c then z else 0\n", 1, {".un .neg"}),
    ("a `let` of a `let`", SEM, NEG, "          let c := s.flags.pf\n          let e := !c\n          let res := if e then a else 0\n", 1, {".un .neg"}),
    ("a `match` on a flag", SEM, NEG, "          let res := match s.flags.cf with\n            | true => a\n            | false => Flags.subResult sz 0 a\n", 1, {".un .neg"}),
    ("the whole record under a name", SEM, NEG, "          let g := s.flags\n          let res := if g.sf then a else 0\n", 1, {".un .neg"}),
    ("a record given to a function that nobody knows", SEM, NEG, "          let res := outside s.flags a\n", 1, {".un .neg"}),
    ("a state's flags through a pipe", SEM, NEG, "          let res := if (s |>.flags).cf then a else 0\n", 1, {".un .neg"}),
    ("a pattern that takes the state apart", SEM, NEG, "          let { flags := g, .. } := s\n          let res := if g.cf then a else 0\n", 1, {".un .neg"}),
    ("an argument before it that ends in `(..).x` is one", SEM, NEG, NEG + "          let s := s.setFlags (Flags.logic sz (s.regs).rax s.flags.cf default)\n", 1, {".un .neg"}),
    ("a constructor that reads is passed on", SEM, NEG, "          let res := Flags.rotResult .rcl sz a s.flags.cf 1\n", 1, {".un .neg"}),
    ("a constructor that reads none is passed on", SEM, NEG, "          let res := Flags.rotResult .rol sz a s.flags.cf 1\n", 0, set()),
    ("a keep of `(..).flags`", SEM, NEG, NEG + "          let s := s.setFlags (Flags.neg sz a (s.setRip nr).flags)\n", 0, set()),
    ("a keep by a method of `(..)`", SEM, NEG, NEG + "          let s := (s.setRip nr).setFlags s.flags\n", 0, set()),
    ("a wildcard is the kinds that are left", SEM, "        | .std => { f with df := true }\n", "        | _ => { f with df := !f.df }\n", 1, {".flagop .std"}),
    ("a constructor of Op without an arm", SEM, "  | .env k => stepEnv s nr k\n", "", 2, {"without an arm in `step`: env"}),
    ("a wildcard arm of `step`", SEM, "  | .env k => stepEnv s nr k\n", "  | _ => s\n", 2, {"names no constructor"}),
    ("a flag to another flag's field", SEM, NEG, NEG + "          let s := s.setFlags { s.flags with cf := s.flags.zf }\n", 1, {".un .neg"}),
    ("a flag to its own field is a keep", SEM, NEG, NEG + "          let s := s.setFlags { s.flags with cf := s.flags.cf }\n", 0, set()),
    ("a flag to its own field, inverted", SEM, NEG, NEG + "          let s := s.setFlags { s.flags with cf := !s.flags.cf }\n", 1, {".un .neg"}),
    ("LOOP reads the name that LOOPE reads", SEM, "| .loop   => cnt' != 0\n", "| .loop   => cnt' != 0 && zf\n", 1, {".loop .loop"}),
    ("LOOPE stops to read", SEM, "| .loope  => cnt' != 0 && zf\n", "| .loope  => cnt' != 0\n", 1, {".loop .loope"}),
    ("a new function of the state, two calls deep", SEM, HELP,
     "def Cpu.peek (s : Cpu) : Bool := s.flags.pf\n\ndef Cpu.peek2 (s : Cpu) (a : Val) : Val := if s.peek then a else 0\n\n" + HELP, 0, set()),
    ("ROR reads ZF in Flags.lean", "X86/Flags.lean", "| .ror => if n = 0 then f.cf else Value.msb sz res\n", "| .ror => if n = 0 then f.cf else Value.msb sz res != f.zf\n", 1, {".rot .ror"}),
    ("the string forms read DF no more", SEM, "if s.flags.df then 0 - step else step\n", "step\n", 1, {f".strop .{k}" for k in ("movs", "stos", "lods", "cmps", "scas")}),
    ("a kept flag handed on by its `let`", "X86/Flags.lean", "def inc (sz : Size) (a : Val) (f : Flags) : Flags :=\n",
     "def inc (sz : Size) (a : Val) (f : Flags) : Flags :=\n  let af := if a = 0 then f.af else false\n  let a := if af then a else 0\n", 2, {"inc: af"}),
    ("a pin of a kept flag that is gone", "X86/Flags.lean", "!= cf\n      | .ror", "!= false\n      | .ror", 0, set()),
    ("a string that prints a flag", SEM, NEG, '          let _ := s!"{s.flags.cf}"\n' + NEG, 2, {"a string that prints a flag"}),
    ("`step` reads a flag before its match", SEM, "  if s.stopped then s else\n", "  if s.stopped || s.flags.cf then s else\n", 2, {"before it looks"}),
    ("a form in the list that reads none", VEC, "  | .bin .adc .. | .bin .sbb ..", "  | .bin .add .. | .bin .adc .. | .bin .sbb ..", 1, {".bin .add"}),
    ("a pattern narrower than a kind", VEC, "  | .bin .adc .. | .bin .sbb ..", "  | .bin .adc .b .. | .bin .sbb ..", 2, {"narrower than a kind"}),
    ("a wildcard in the list", VEC, "  | .loop .loope .. | .loop .loopne .. => true\n  | _ => false", "  | .loop .loope .. | .loop .loopne .. => true\n  | _ => true", 2, {"a wildcard"}),
    ("an earlier branch takes a form", VEC, "  | .vcmp .. | .vcmpm .. => true", "  | .vcmp .. | .vcmpm .. | .jcc .. => true", 1, {f".jcc .{k}" for k in "o no b ae e ne be a s ns p np l ge le g".split()}),
    ("the list is not wired", VEC, "if isFlagVec v then ps ++ flagStates ps.length else ps", "ps", 1, {"NOT WIRED"}),
    ("a branch of another shape before it", VEC, "  if isMxcsrVec v then last", "  if v.name == \"x\" then ps else if isMxcsrVec v then last", 1, {"NOT WIRED"}),
    ("the list under another name", VEC, "def isFlagVec ", "def isFlagVek ", 2, {"0 definitions of isFlagVec"}),
    ("`step` under another name", SEM, "\ndef step (i", "\ndef stepp (i", 2, {"0 definitions of X86.step"}),
]

PEEK = "def peekQ (s : Cpu) : Bool := s.flags.cf"
HIDDEN = "namespace Hidden\n\n" + PEEK + "\n\nend Hidden\n\n"
BOX = "structure RBox where\n  read : Cpu → Bool\n\ndef readerBox : RBox := { read := fun s => s.flags.cf }\n\n"
IF, SET = "          let res := if %s then a else 0\n", "          let s := s.setFlags %s\n"
OWN, SENT = "    | .pushfq => ps ++ flagStates ps.length\n    | _ => ps\n", "(popfValue i) }\n    | _ => s\n"
FIRST, GOES, PRE = "  | .bin .adc .. | .bin .sbb ..", "  let last (ss : List Cpu) : List Cpu :=\n", "  let ps := preStates seed nRandom\n"
BEHIND = "          let s := s.setFlags (Flags.dshiftFlags k sz a res n ofU afU s.flags)\n          (s.writeOperand sz nr dst res).setRip nr\n"
IS_FLAG = "def isFlagVec (v : Vec) : Bool :=\n  match v.instr.op with\n"


def neg(new):
    return [(SEM, NEG, new)]


def helped(definition, new):
    return [(SEM, HELP, definition + "\n\n" + HELP), (SEM, NEG, new)]


# row 527: (name, edits, rc, what the faults are about; None: any)
MORE = [
    # 1. what a keep makes
    ("the record that a keep makes, by a `let`", neg("          let f := { s.flags with af := false }\n" + IF % "f.cf"), 1, {".un .neg"}),
    ("the record that a keep makes, by a `let`, with a projection behind it", neg(IF % "{ s.flags with af := false }.cf"), 1, {".un .neg"}),
    ("the record that a keep makes, by a `let`, in brackets, with a projection", neg(IF % "({ s.flags with af := false }).cf"), 1, {".un .neg"}),
    ("the record that a keep makes, by a `let`, given to a condition", neg(IF % "Cond.eval .b { s.flags with af := false }"), 1, {".un .neg"}),
    ("the record that a keep makes, by a `let`, in a branch", neg("          let f := if a = 0 then { s.flags with af := false } else { s.flags with af := true }\n" + IF % "f.cf"), 1, {".un .neg"}),
    ("the record that a keep makes, by a `let`, in a branch, nobody reads it", neg("          let f := if a = 0 then { s.flags with af := false } else { s.flags with af := true }\n" + NEG + SET % "f"), 0, set()),
    ("the record that a function of a keep gives", neg("          let f := Flags.inc sz a s.flags\n" + IF % "f.cf"), 1, {".un .neg"}),
    ("the record that a function of a keep gives, with a projection behind it", neg(IF % "(Flags.inc sz a s.flags).cf"), 1, {".un .neg"}),
    ("the record that a function of a keep gives, kept", neg("          let f := Flags.inc sz a s.flags\n" + NEG + SET % "f"), 0, set()),
    ("the record that a function of a keep gives, through a second function", neg("          let f := Flags.dec sz a (Flags.inc sz a s.flags)\n" + IF % "f.cf"), 1, {".un .neg"}),
    ("the record that a function of a keep gives, of a function that reads", neg("          let f := Flags.rotFlags .rol sz a a 1 1 false s.flags\n" + IF % "f.zf"), 1, {".un .neg"}),
    ("a flag kept by a field, the record read", neg("          let g := { (default : Flags) with cf := s.flags.cf }\n" + IF % "g.cf"), 1, {".un .neg"}),
    ("a flag kept by a `let`, the record read", neg("          let cf := if a = 0 then s.flags.cf else false\n          let g := { (default : Flags) with cf := cf }\n" + IF % "g.cf"), 1, {".un .neg"}),
    ("a kept flag in brackets that go on", neg("          let g := { (default : Flags) with cf := (if a = 0 then s.flags.cf else false) != true }\n" + NEG + SET % "g"), 1, {".un .neg"}),
    ("a kept flag, its `let` with a method", neg("          let cf := if a = 0 then s.flags.cf else false\n" + IF % "cf.not"), 2, {"kept flag"}),
    ("a kept record, the operator in the next line", neg("          let g := { (default : Flags) with\n            cf := s.flags.cf\n              != true }\n" + NEG + SET % "g"), 1, {".un .neg"}),
    ("a record as the tail of a block", neg("          let f :=\n            let u := false\n            { s.flags with af := u }\n" + IF % "f.cf"), 1, {".un .neg"}),
    ("a record as the tail of a block, kept", neg("          let f :=\n            let u := false\n            { s.flags with af := u }\n" + NEG + SET % "f"), 0, set()),
    ("a part of the arguments alone", neg("          let f := Flags.logic sz a false\n" + NEG + SET % "(f s.flags)"), 1, {".un .neg"}),
    ("a part of the arguments alone, the record among them", helped("def twoQ (f : Flags) (a : Val) : Flags := { f with af := a = 0 }",
                                                                    "          let g := twoQ s.flags\n" + IF % "(g a).cf"), 1, {".un .neg"}),
    ("a record in one line, kept", neg("          let f := s.flags; let r := a\n          let res := Flags.subResult sz 0 r\n" + SET % "f"), 0, set()),
    ("a record behind a `;`, kept", neg("          let f := (let u := false; { s.flags with af := u })\n" + NEG + SET % "f"), 0, set()),
    ("a record at the end of a function that gives another thing", helped("def tailQ (f : Flags) : Val := f", IF % "tailQ s.flags = 0"), 1, {".un .neg"}),
    ("a record in a field of another thing", neg("          let p : Prod Flags Val := { fst := s.flags, snd := a }\n" + IF % "p.fst.cf"), 1, {".un .neg"}),
    # 2. lets in one line
    ("two `let`s in one line, the second read", neg("          let c := s.flags.cf; let r := c\n" + IF % "r"), 1, {".un .neg"}),
    ("two `let`s in one line, the second read, the first read in the next line", neg("          let c := s.flags.cf; let r := c\n" + IF % "c"), 1, {".un .neg"}),
    ("two `let`s in one line, the second read, of no flag", neg("          let c := true; let r := c\n" + IF % "r"), 0, set()),
    ("two `let`s in one line, the second read, nobody reads", neg("          let c := s.flags.cf; let r := a\n          let res := Flags.subResult sz 0 r\n"), 0, set()),
    ("a `let` in brackets", neg(IF % "(let c := s.flags.cf; c)"), 1, {".un .neg"}),
    ("a `let` in brackets of no flag", neg(IF % "(let c := true; c)"), 0, set()),
    ("a `let` over its own name", neg("          let c := s.flags.cf; let c := c && true\n" + IF % "c"), 1, {".un .neg"}),
    ("a `let` behind an arrow, its body to the left", neg("          let res := match sz with\n            | .b => let c := s.flags.cf\n              if c then a else 0\n            | _ => a\n"), 1, None),
    ("a `let` with its body to the left", [(SEM, HELP, "def dedent (s : Cpu) (a : Val) : Val :=\n    let c := s.flags.cf\n  if c then a else 0\n\n" + HELP), (SEM, NEG, "          let res := dedent s a\n")], 2, {"a `let` without a body"}),
    ("two `let`s, and their body to the left", [(SEM, HELP, "def dedent (s : Cpu) (a : Val) : Val :=\n    let c := s.flags.cf\n    let d := a\n  if c then d else 0\n\n" + HELP),
                                              (SEM, NEG, "          let res := dedent s a\n")], 2, {"a `let` without a body"}),
    ("a `let` behind an arrow does not reach the next arm", neg("          let res := match sz with\n            | .b => let c := s.flags.cf; a\n"
                                                              "            | _ => let c := true; if c then a else 0\n"), 0, set()),
    # 5. names
    ("a function with the name of a local", helped("def res (s : Cpu) : Bool := s.flags.cf", IF % "res s"), 2, {"a local name that is a function", "`res`"}),
    ("a `def` that does not begin its line", [(SEM, HELP, "mutual\n  def peekQ (s : Cpu) : Bool := s.flags.cf\nend\n\n" + HELP), (SEM, NEG, IF % "peekQ s")], 2, {"mutual"}),
    ("a `partial def` is a function", helped("partial " + PEEK, IF % "peekQ s"), 1, {".un .neg"}),
    ("a `nonrec def`", helped("nonrec def peekQ (s : Cpu) : Bool := s.flags.cf", IF % "peekQ s"), 2, {"`def`"}),
    ("`open .. in def`", helped("open Nat in def peekQ (s : Cpu) : Bool := s.flags.cf", IF % "peekQ s"), 2, {"`def`"}),
    ("a `section` with a name", [(SEM, HELP, "section Q\n\nend Q\n\n" + HELP)], 0, set()),
    ("the bare name `flags` bound", neg("          let { flags, .. } := s\n" + IF % "Cond.eval .b flags"), 1, {".un .neg"}),
    ("`X86.Flags` is `Flags`, a keep", helped("def keepQ (f : X86.Flags) : X86.Flags := { f with cf := true }", NEG + SET % "(keepQ s.flags)"), 0, set()),
    ("`X86.Flags` is `Flags`, a read", helped("def keepQ (f : X86.Flags) : X86.Flags := { f with cf := !f.cf }", NEG + SET % "(keepQ s.flags)"), 1, {".un .neg"}),
    ("a function of the state that gives the flags", helped("def peekF (s : Cpu) : Flags := s.flags", IF % "(peekF s).cf"), 2, {"peekF"}),
    ("a function that gives a pair with the flags", helped("def peekF (f : Flags) : Flags × Bool := (f, false)", IF % "(peekF s.flags).1.cf"), 2, {"peekF"}),
    ("a type with a flag record in it", helped("structure Hold where\n  fl : Flags", IF % "(Hold.mk s.flags).fl.cf"), 2, {"Hold"}),
    ("an instance that reads a flag", helped("instance : Coe Cpu Bool := ⟨fun s => s.flags.cf⟩", IF % "(s : Bool)"), 2, {"instance"}),
    ("a notation that reads a flag", helped('notation "CFOF" s => Flags.cf (Cpu.flags s)', IF % "(CFOF s)"), 2, {"notation"}),
    *[(f"{what} before the record", helped(f"def putQ {takes} (f h : Flags) : Bool := f.cf", IF % f"{call} s.flags default"), 1, {".un .neg"}) for what, takes, call in (
        ("a string", "(n : String)", 'putQ "x"'), ("a string that prints", "(n : String)", 'putQ s!"x"'), ("a character", "(c : Char)", "putQ 'x'"),
        ("an index", "(n : Nat)", "putQ xs[0]"), ("a value for a name", "{g : Flags}", "putQ (g := default)"), ("`@` and a value", "{g : Flags}", "@putQ default"))],
    ("a name in a string that prints", neg("          let c := s.flags.cf\n          let _ := s!\"{c}\"\n" + NEG), 1, {".un .neg"}),
    ("a function of the state in a string that prints", helped(PEEK, "          let _ := s!\"{peekQ s}\"\n" + NEG), 1, {".un .neg"}),
    ("a `public import`", [(SEM, "import X86.Flags\n","public import X86.Flags\n")], 0, set()),
    # my own attack on the cure
    ("a function under `↦`", helped(PEEK, "          let g := fun t ↦ peekQ t\n          let res := match sz with\n            | .b => if g s then a else 0\n            | _ => a\n"), 1, {".un .neg"}),
    ("a function under `λ`", helped(PEEK, "          let g := λ t => peekQ t\n" + IF % "g s"), 1, {".un .neg"}),
    ("a `let` by an arrow of a monad", helped(PEEK, "          let res := Id.run do\n            let c ← peekQ s\n            let d := c\n            pure (if d then a else 0)\n"), 1, {".un .neg"}),
    ("a function given on under a name that is local elsewhere", helped("def res (s : Cpu) : Bool := s.flags.cf", "          let q := List.map res [s]\n" + NEG), 2, {"a local name that is a function", "`res`"}),
    ("an instance that calls a reader", [(SEM, HELP, PEEK + "\n\ninstance : Coe Cpu Bool := ⟨peekQ⟩\n\n" + HELP), (SEM, NEG, IF % "(s : Bool)")], 2, {"instance"}),
    ("a notation that calls a reader", [(SEM, HELP, PEEK + "\n\nnotation \"Q\" => peekQ\n\n" + HELP), (SEM, NEG, IF % "(Q s)")], 2, {"notation"}),
    ("an alias", [(SEM, HELP, PEEK + "\n\nalias pq := peekQ\n\n" + HELP), (SEM, NEG, IF % "pq s")], 2, {"alias"}),
    ("a field of a type that calls a reader", [(SEM, HELP, PEEK + "\n\nstructure Hold where\n  st : Cpu\n  c : Bool := peekQ st\n\n" + HELP), (SEM, NEG, IF % "({ st := s } : Hold).c")], 2, {"Hold"}),
    ("`open .. renaming`", [(SEM, HELP, "open Flags renaming inc → up\n\n" + HELP)], 2, {"renaming"}),
    ("thirty records in a row, kept", neg("".join("          let f := { %s with af := false }\n" % (f or "s.flags") for f in ["", *"f" * 29]) + NEG + SET % "f"), 0, set()),
    ("thirty records in a row, read", neg("".join("          let f := { %s with af := false }\n" % (f or "s.flags") for f in ["", *"f" * 29]) + IF % "f.cf"), 1, {".un .neg"}),
    ("a function without a type", helped("def peekF (f : Flags) := { f with af := false }", IF % "(peekF s.flags).cf"), 2, {"peekF"}),
    ("another name for the type", helped("abbrev Fl := Flags", NEG), 2, {"Fl"}),
    ("a record taken apart by a `let`", neg("          let { cf, .. } := s.flags\n" + IF % "cf"), 1, {".un .neg"}),
    ("a record taken apart by its places", neg("          let ⟨c, _, _, _, _, _, _⟩ := s.flags\n" + IF % "c"), 1, {".un .neg"}),
    ("a record in a `fun`", neg("          let g := fun (b : Bool) => { s.flags with af := b }\n" + IF % "(g true).cf"), 1, {".un .neg"}),
    ("a record compared", neg(IF % "{ s.flags with af := false } == s.flags"), 1, {".un .neg"}),
    ("a kept flag in a `bif`", neg("          let g := { (default : Flags) with cf := bif s.flags.cf then true else false }\n" + NEG + SET % "g"), 1, {".un .neg"}),
    ("a kept flag under a `match`", neg("          let g := { (default : Flags) with cf := match sz with\n            | .b => s.flags.cf\n            | _ => false }\n" + NEG + SET % "g"), 0, set()),
    ("sysStates drops the flags in its second match", [(VEC, "    | .popfq => { s with mem := s.mem.writeSize .q (s.regs.get .rsp) (popfValue i) }\n", "    | .popfq => { s with mem := s.mem.writeSize .q (s.regs.get .rsp) (popfValue i) }\n    | .pushfq => { s with flags := {} }\n")], 1, {".sysflag .pushfq"}),
    # 3, 4. the vectors
    *[(f"`pushfq` taken by {p}", [(VEC, IS_FLAG.replace("isFlagVec", p), IS_FLAG.replace("isFlagVec", p) + "  | .sysflag .pushfq => true\n")], 1,
       {".sysflag .pushfq"}) for p in ("isMxcsrVec", "isShiftClEdgeVec")],
    ("`pushfq` in isFlagVec too", [(VEC, IS_FLAG, IS_FLAG + "  | .sysflag .pushfq => true\n")], 0, set()),
    ("`pushfq` in isFlagVec and in isShiftClEdgeVec", [(VEC, x, x + "  | .sysflag .pushfq => true\n") for x in (IS_FLAG, IS_FLAG.replace("isFlagVec", "isShiftClEdgeVec"))],
     0, set()),
    ("a wildcard takes `pushfq`", [(VEC, ".dshift _ _ _ _ .cl => true\n  | _ => false", ".dshift _ _ _ _ .cl => true\n  | _ => true")], 1, {".sysflag .pushfq"}),
    ("sysStates drops what it made", [(VEC, "  qs.zipIdx.map fun (s, i) =>\n    let s := { s with sys := sysPattern i }\n", "  ps.zipIdx.map fun (s, i) =>\n    let s := { s with sys := sysPattern i }\n")], 1, {".sysflag .pushfq"}),
    ("isFlagVec turned over", [(VEC, "def isFlagVec (v : Vec) : Bool :=\n  match", "def isFlagVec (v : Vec) : Bool :=\n  !match")], 2, {"isFlagVec"}),
    ("isFlagVec asks another thing", [(VEC, "def isFlagVec (v : Vec) : Bool :=\n  match v.instr.op with", "def isFlagVec (v : Vec) : Bool :=\n  match w.instr.op with")], 2, {"isFlagVec"}),
    # row 537 (line 292): what read CLEAN at f722af0c, and the attack on the cure
    *[(f"a function of the state that gives the flags, {how}", helped(d, IF % f"({call}).cf"), 2, {"getF gives Flags"}) for how, d, call in (
        ("by patterns", "def getF : Cpu → Flags\n  | s => s.flags", "getF s"), ("by patterns, the second thing", "def getF : Bool → Cpu → Flags\n  | _, s => s.flags", "getF true s"),
        ("the state under another name", "abbrev St := Cpu\n\ndef getF (s : St) : Flags := s.flags", "getF s"))],
    # line 297: two that were red before D761 and read CLEAN behind it
    *[(f"a function of the state that gives the flags, {how}", helped(d + "\n\ndef getF (s : Cpu) : Flags := { (default : Flags) with cf := " + cf + " }", IF % "(getF s).cf"), 2, {"getF gives Flags"}) for how, d, cf in (
        ("through a record's field", "structure RBox where\n  read : Cpu → Bool\n\ndef readerBox : RBox := { read := fun s => s.flags.cf }", "readerBox.read s"),
        ("through a list of readers", "def readersQ : List (Cpu → Bool) := [fun s => s.flags.cf]", "readersQ.any (fun p => p s)"),
        ("through a pipe", "structure RBox where\n  read : Cpu → Bool\n\ndef readerBox : RBox := { read := fun s => s.flags.cf }", "(s |> readerBox.read)"))],
    ("the same, the state under another name", helped("abbrev St := Cpu\n\nstructure RBox where\n  read : Cpu → Bool\n\ndef readerBox : RBox := { read := fun s => s.flags.cf }\n\n"
     "def getF (s : St) : Flags := { (default : Flags) with cf := readerBox.read s }", IF % "(getF s).cf"), 2, {"getF gives Flags"}),
    ("the same, by patterns", helped("structure RBox where\n  read : Cpu → Bool\n\ndef readerBox : RBox := { read := fun s => s.flags.cf }\n\n"
     "def getF : Cpu → Flags\n  | s => { (default : Flags) with cf := readerBox.read s }", IF % "(getF s).cf"), 2, {"getF gives Flags"}),
    *[(f"a reader's name bound again, its namespace opened {how}", helped(HIDDEN + how_open, "          let g := fun (peekQ : Nat) => peekQ + 1\n" + IF % "peekQ s"), 2, {"a local name that is a function which reads a flag too"})
      for how, how_open in (("in the first column", "open Hidden"), ("behind a space", "  open Hidden"), ("in a section", "section\n  open Hidden\n\nend"), ("in the line of a section", "section open Hidden\n\nend"), ("behind another `open`", "open Nat; open Hidden"),
                            ("for one definition", "open Hidden in\ndef oneQ : Nat := 1"), ("for one name", "open Hidden(peekQ)"), ("for one name, behind a space", "open Hidden (peekQ)"),
                            ("in guillemets", "open «Hidden»"), ("from the root", "open _root_.X86.Hidden"), ("in the next line", "open X86\n  Hidden"), ("in the next line, in a section", "section\n  open Nat\n    Hidden\n\nend"))],
    ("a namespace that begins behind an `open` is not open", helped("open Nat\n\n" + HIDDEN, "          let g := fun (peekQ : Nat) => peekQ + 1\n" + NEG), 0, set()),
    ("a name in guillemets that says `open`", helped(HIDDEN + "theorem «open Hidden x» : True := trivial", "          let g := fun (peekQ : Nat) => peekQ + 1\n" + NEG), 0, set()),
    # row 549 (line 304)
    *[(f"another name for the type, with a type of its own: `{w}`", helped(BOX + f"{w} Fl : {t} := Flags\n\ndef getF (s : Cpu) : Fl := {{ (default : Flags) with cf := readerBox.read s }}", IF % "(getF s).cf"), 2, {"Fl gives Type"})
      for w, t in (("abbrev", "Type"), ("def", "Type"), ("abbrev", "Type 0"))],
    *[(f"a function of the state that gives the flags, {how}", helped(BOX + d + "\n\ndef getF " + of + " : Flags := { (default : Flags) with cf := " + cf + " }", IF % f"(getF {arg}).cf"), 2, {"getF gives Flags", f"hands on `{told}`"})
      for how, d, of, cf, arg, told in (
        ("through a function behind its dot", "def Cpu.readCf (s : Cpu) : Bool := readerBox.read s", "(s : Cpu)", "s.readCf", "s", "s.readCf"),
        ("through two of them", "def Cpu.readCf (s : Cpu) : Bool := readerBox.read s\n\ndef Cpu.readTwo (s : Cpu) : Bool := !s.readCf", "(s : Cpu)", "s.readTwo", "s", "s.readTwo"),
        ("out of a state that a function behind its dot makes", "def Cpu.nextQ (s : Cpu) : Cpu := { (default : Cpu) with flags := s.flags }", "(s : Cpu)", "readerBox.read s.nextQ", "s", "s.nextQ"),
        ("out of a record's field", "structure WBox where\n  c : Cpu", "(w : WBox)", "readerBox.read w.c", "⟨s⟩", "w.c"),
        ("out of a function of a number", "def noQ : Nat := 0", "(g : Nat → Cpu)", "readerBox.read (g 0)", "(fun _ => s)", "g"),
        ("out of a pair with a number", "def noQ : Nat := 0", "(g : BitVec 8 × Cpu)", "readerBox.read g.2", "(0, s)", "g"))],
    ("a function of the state that gives a record through one that reads a flag itself: it is followed", helped("def Cpu.peekR (s : Cpu) : Bool := s.flags.cf\n\ndef getF (s : Cpu) : Flags := { (default : Flags) with cf := s.peekR }",
                                                                                                         IF % "(getF s).cf"), 1, {".un .neg"}),
    ("a function of the state that gives a record, and reads a field that is no flag", helped("def ripQ (s : Cpu) : Flags := { (default : Flags) with cf := s.rip == 0 }", NEG + SET % "(ripQ s)"), 0, set()),
    *[(f"a function of a record and of a plain value: {t}", helped(f"def putN (n : {t}) (f : Flags) : Flags := {{ f with af := n == n }}", NEG + SET % "(putN default s.flags)"), 0, set())
      for t in ("UInt64", "UInt8", "Int", "BitVec 8", "BitVec (4 + 4)", "_root_.X86.Flags")],
    # row 560 (line 316): a reader that stands before the dot, what a command inside a section makes, a parameter without a type
    *[(f"a reader kept in a record, {how}", helped(BOX + d, new), 1, {".un .neg"}) for how, d, new in (
        ("called where `step` stands", "", IF % "readerBox.read s"), ("behind a `let` of a function", "", "          let mk := fun (x : Cpu) => readerBox.read x\n" + IF % "mk s"),
        ("called by a function that gives a record of its own", "structure MyF where\n  cf : Bool\n\ndef getF (s : Cpu) : MyF := { cf := readerBox.read s }", IF % "(getF s).cf"),
        ("called by a function that gives a Bool", "def getB (s : Cpu) : Bool := readerBox.read s", IF % "getB s"),
        ("that a function of the state gives", "def Cpu.boxQ (_ : Cpu) : RBox := readerBox", IF % "s.boxQ.read s"),
        ("that one by patterns gives", "def Cpu.boxQ : Cpu → RBox\n  | _ => readerBox", IF % "s.boxQ.read s"),
        ("that a function of another name for the state gives", "abbrev St := Cpu\n\ndef Cpu.boxQ (_ : St) : RBox := readerBox", IF % "s.boxQ.read s"),
        ("that a function of a number gives", "def Nat.boxQ (_ : Nat) : RBox := readerBox", "          let n : Nat := 0\n" + IF % "n.boxQ.read s"),
        ("in a namespace", "namespace Hidden\n\ndef boxH : RBox := { read := fun s => s.flags.zf }\n\nend Hidden", IF % "Hidden.boxH.read s"),
        ("in a string that prints it", "", '          let _ := s!"{readerBox.read s}"\n' + NEG))],
    ("a reader kept in a list", helped("def readersQ : List (Cpu → Bool) := [fun s => s.flags.cf]", IF % "readersQ.any (fun p => p s)"), 1, {".un .neg"}),
    ("a reader kept in a record, run by an instance", helped(BOX + "instance : Inhabited RBox := ⟨{ read := fun s => readerBox.read s }⟩", NEG), 2, {"names the flags or a function that reads one (readerBox.read)"}),
    ("a record without a reader", helped("structure NBox where\n  num : Nat → Nat\n\ndef numBox : NBox := { num := fun n => n + 1 }", "          let n := numBox.num 0\n" + NEG), 0, set()),
    ("a field of a state that a function makes and that keeps the flags", helped("def Cpu.nextQ (s : Cpu) : Cpu := { (default : Cpu) with flags := s.flags }", "          let n := s.nextQ.rip\n" + NEG), 0, set()),
    *[(f"a parameter without a type: `{of}`", helped(d, IF % call), 2, {"a parameter without a type"}) for of, d, call in (
        ("(s)", "def getB (s) : Bool := Cpu.halted s", "getB s"), ("{s}", "def getB {s} (n : Nat) : Bool := n == 0", "getB 0"), ("s", "def getB s : Bool := Cpu.halted s", "getB s"),
        ("(f), and the next one is taken for it", "def getB (f) (_ : Nat) : Bool := f.cf", "getB s.flags 0"), ("(n : Nat) f", "def getB (n : Nat) f : Bool := f.cf", "getB 0 s.flags"))],
    *[(f"a command that is not in the first column: `{d.split()[0]}`, {how}", helped(BOX + text % d, IF % "s.stopped"), 2, {f"a `{re.match(r'[a-z]+', d)[0]}` that this does not read"})
      for how, text in (("in a section", "section\n  %s\n\nend"), ("in the line of a section", "section %s\n\nend")) for d in (
        'macro "peekM" x:term : term => `(($x).flags.cf)', 'notation "peekN" x => Cpu.flags x', 'syntax "peekS" term : term', 'infixl:65 " +++ " => peekI', "structure MyBox where", "instance : Inhabited Nat := ⟨0⟩",
        "class MyC where", "inductive MyI where", "opaque peekO : Cpu → Bool", "axiom peekA : Cpu → Bool", 'elab "peekE" : term => peekE', "export Hidden (peekQ)")],
    ("a function by patterns that keeps", helped("def keepP : Flags → Flags\n  | f => { f with af := false }", NEG + SET % "(Flags.neg sz a s.flags)"), 0, set()),
    *[(f"no rule: {what}", neg(new), 2, {f"X86.step has {what}"}) for what, new in (
        ("`in`", "          let res := let c := s.flags.cf in if c then a else 0\n"), ("`rec`", "          let rec go (f : Flags) : Bool := f.cf\n" + IF % "go s.flags"),
        ("`if let`", IF.replace("if %s", "if let true := s.flags.cf")), ("`while let`", "          let res := Id.run do\n            while let true := s.flags.cf do\n              return a\n            return 0\n"),
        ("a default value in a `let`", "          let f (b : Bool := s.flags.cf) : Val := if b then a else 0\n          let res := f\n"))],
    ("no rule: `where`", helped("def whQ (s : Cpu) : Bool := go s\n  where go (x : Cpu) : Bool := x.flags.cf", IF % "whQ s"), 2, {"X86.whQ has `where`"}),
    *[(f"no rule: `let {p}`", neg(f"          let {p} := s.flags.cf | s\n" + NEG), 2, {"pattern may fail"}) for p in ("true", ".true", "Bool.true", "(true, _)", "0")],
    ("a `let` of a function with a type of its own", neg("          let f (c : Bool) (n : BitVec 8) : Val := if c then a else 0\n          let res := f true 0\n"), 0, set()),
    ("a default value that reads a flag", helped("def dflt (s : Cpu) (b : Bool := s.flags.cf) : Bool := b", IF % "dflt s"), 2, {"X86.dflt has a default value"}),
    ("a default value that is a constant", helped("def dflt (a : Val) (b : Bool := true) : Val := if b then a else 0", "          let res := dflt a\n"), 0, set()),
    *[(f"a `fun` with a reader's name before {call}", helped(PEEK, "          let g := fun (peekQ : Nat) => peekQ + 1\n" + IF % call), 2, {"a local name that is a function", "`peekQ`"})
      for call in ("(s |> peekQ)", "(peekQ) s")],
    ("a local name of a reader in a namespace that is not open", helped("def Hidden.res (s : Cpu) : Bool := s.flags.cf", NEG), 0, set()),
    ("and in one that is", helped("open Hidden\n\ndef Hidden.res (s : Cpu) : Bool := s.flags.cf", NEG), 2, {"a local name that is a function", "`res`"}),
    *[(f"a default value or an instance that is not written as one: {w}", helped(PEEK + "\n\n" + d, NEG), 2, {"where this does not look for one", w}) for w, d in (
        ("optParam", "def dflt (_s : Cpu) (b : optParam Bool true) : Bool := b"), ("@[instance]", "@[instance] def coeQ : Coe Cpu Bool := ⟨peekQ⟩"),
        ("@[reducible, instance]", "@[reducible, instance] def coeQ : Coe Cpu Bool := ⟨peekQ⟩"), ("attribute [instance]", "def coeQ : Coe Cpu Bool := ⟨peekQ⟩\n\nattribute [instance] coeQ"),
        ("@[default_instance]", "@[default_instance] def coeQ : Coe Cpu Bool := ⟨peekQ⟩"), ("attribute [default_instance]", "def coeQ : Coe Cpu Bool := ⟨peekQ⟩\n\nattribute [default_instance] coeQ"))],
    ("a name that only ends in `instance`", helped("@[simp, my_instance] theorem my_instance : True := trivial", NEG), 0, set()),
    ("a type inside the pattern of a `let`", helped("", "          let ((x : Val), c) := (a, s.flags.cf)\n          let res := if c then x else 0\n"), 2, {"a type inside the pattern of a `let`"}),
    ("a type behind the pattern of a `let`", helped("", "          let (x, c) : Val × Bool := (a, true)\n          let res := if c then x else 0\n"), 0, set()),
    ("an instance with the record's name", helped(PEEK + "\n\ninstance Flags : Coe Cpu Bool := ⟨peekQ⟩", IF % "(s : Bool)"), 2, {"instance Flags"}),
    ("a method of a structure outside the namespace", [(SEM, "\nnamespace X86", "\nstructure RBox where\n  read : X86.Cpu → Bool\n\ndef RBox.make (_ : RBox) : RBox := { read := fun s => s.flags.cf }\n\nnamespace X86"),
        (SEM, HELP, "def b0 : RBox := { read := fun _ => true }\n\n" + HELP), (SEM, NEG, IF % "b0.make.read s")], 1, {".un .neg"}),
    ("a method of a type of the library, outside the namespace", [(SEM, "\nnamespace X86", "\ndef Prod.peek (p : X86.Cpu × Nat) : Bool := p.1.flags.cf\n\nnamespace X86"), (SEM, NEG, IF % "(s, 0).peek")], 1, {".un .neg"}),
    ("a method of a type of the library, inside it", helped("def Prod.peek (p : Cpu × Nat) : Bool := p.1.flags.cf", IF % "(s, 0).peek"), 1, {".un .neg"}),
    ("a method of a type whose bracket touches its name", helped("structure RBox(n : Nat) where\n  read : Cpu → Bool\n\ndef RBox.make (_ : RBox 0) : RBox 0 := { read := fun s => s.flags.cf }\n\n"
        "def b0 : RBox 0 := { read := fun _ => true }", IF % "b0.make.read s"), 1, {".un .neg"}),
    ("a plain function of the namespace is no method", helped("structure NBox where\n  num : Nat → Nat\n\ndef numBox : NBox := { num := fun n => n + 1 }\n\ndef num (s : Cpu) : Bool := s.flags.cf",
        "          let n := numBox.num 0\n" + NEG), 0, set()),
    ("a plain function outside every namespace is no method", [(SEM, "\nnamespace X86", "\ndef num (s : X86.Cpu) : Bool := s.flags.cf\n\nnamespace X86"),
        (SEM, HELP, "structure NBox where\n  num : Nat → Nat\n\ndef numBox : NBox := { num := fun n => n + 1 }\n\n" + HELP), (SEM, NEG, "          let n := numBox.num 0\n" + NEG)], 0, set()),
    ("a default value in the state's record", [(SEM, HELP, PEEK + "\n\n" + HELP), ("X86/State.lean", "  flags : Flags := {}\n", "  extra : Bool := peekQ default\n  flags : Flags := {}\n")], 2, {"structure Cpu"}),
    *[(f"another definition runs: {w}", helped(PEEK + "\n\n" + d, NEG), 2, {f"`{w}`"}) for w, d in (
        ("implemented_by", "@[implemented_by peekQ] def quick (_s : Cpu) : Bool := false"), ("csimp", "@[csimp] theorem q_s : quick = peekQ := sorry"), ("extern", 'attribute [extern "q"] peekQ'))],
    *[(f"an operator to the left goes on with {what}", helped(d, "          let res := " + call + "\n"), 1, {".un .neg"}) for what, d, call in (
        ("the body of a `let`", "def dedQ (s : Cpu) (a : Val) : Val :=\n    let c := s.flags.cf\n    a\n  |> fun t => if c then t else 0", "dedQ s a"),
        ("the body of a `let` in an arm", "def dedQ (s : Cpu) (a : Val) (sz : Size) : Val :=\n  match sz with\n  | .b =>\n      let c := s.flags.cf\n      a\n    |> fun t => if c then t else 0\n  | _ => a", "dedQ s a sz"))],
    *[(f"sysStates makes its list again: {x}", [(VEC, OWN, OWN + f"  let qs := {x}\n")], 1, {".sysflag .pushfq"}) for x in ("match k with | _ => ps", "if true then qs.drop 1 else match k with | _ => ps")],
    *[(f"sysStates clears the flags behind its last arm, at column {len(c)}", [(VEC, SENT, SENT + c + "|> fun s => { s with flags := default }\n")], 1, {".sysflag .pushfq"}) for c in ("  ", "    ", "      ")],
    ("sysStates does a thing to the other kinds' list", [(VEC, OWN, OWN + "    |>.map fun s => { s with flags := default }\n")], 0, set()),
    ("sysStates under other names", [(VEC, "  qs.zipIdx.map fun (s, i) =>\n    let s := { s with sys := sysPattern i }\n", "  qs.zipIdx.map fun (t, i) =>\n    let t := { t with sys := sysPattern i }\n"), (VEC, SENT, SENT.replace("_ => s", "_ => t"))], 0, set()),
    *[(f"isFlagVec: `{arm}` stands first", [(VEC, FIRST, f"  | {arm}\n" + FIRST)], 2, {"isFlagVec", w}) for arm, w in (
        (".bin .adc .b .. => false", "only `_` may"), (".bin .adc .. => false", "only `_` may"), (".bin .add .. => v.name == v.name", "neither `true` nor `false`"))],
    *[(f"the way to the states: {what}", [(VEC, old, new)], 1, {"NOT WIRED"}) for what, old, new in (
        ("`last` keeps three", GOES, GOES + "    let ss := ss.take 3\n"), ("`last` clears the flags", "    ss ++ edgeStates v ss.length\n", "    ss.map (fun s => { s with flags := default }) ++ edgeStates v ss.length\n"),
        ("another `flagStates`", PRE, PRE + "  let flagStates := fun (_ : Nat) => ([] : List Cpu)\n"), ("another `isFlagVec`", PRE, PRE + "  let isFlagVec := fun (_ : Vec) => false\n"))],
    ("`last` gives RIP and a flag another value", [(VEC, "{ s with rip := 0x400000 }", "{ s with rip := 0x400000, flags := default }")], 1, {"NOT WIRED"}),
    ("a `then` under a match ends its last arm", [(SEM, "  | .sysflag k => stepSysFlag s nr k\n", "  | .sysflag k =>\n      if match k with\n        | .popfq => true\n        | _ => false\n"
                                                  "      then (if s.flags.cf then s else s) else stepSysFlag s nr k\n")], 1, {".sysflag .popfq", ".sysflag .cli", ".sysflag .sti"}),
    ("something behind the last arm of `step`", [(SEM, BEHIND, BEHIND + "  else if s.flags.cf then s else s\n")], 2, {"behind the last arm of `step`"}),
    ("a function of the state and a record that gives one, and reads none", helped("def giveQ (s : Cpu) (f : Flags) : Flags := if s.stopped then f else { f with af := false }", NEG + SET % "(giveQ s s.flags)"), 0, set()),
    ("`open Flags`, and a local name that is a function of the record", [(SEM, HELP, "open Flags\n\n" + HELP)], 0, set()),
    ("the match on the instruction goes to another function", [(VEC, "    | .sysflag k => sysStates k ps\n", "    | .sysflag k => sysStates k ps |>.take 3\n")], 1, {".sysflag .pushfq"}),
]


TEXT = {}  # the files of the tree, read once by the self-test before its workers are made


def drive(edits, drop=None):
    """rc, and what `check` says of the tree with these edits, or without the file `drop`."""
    with tempfile.TemporaryDirectory(prefix="x86lean-flagvecs-") as tmp:
        for f, body in TEXT.items():
            if f == drop:
                continue
            os.makedirs(os.path.dirname(os.path.join(tmp, f)), exist_ok=True)
            for path, old, new in edits:
                if path == f:
                    if body.count(old) != 1:
                        return None, [f"the plant's text stands {body.count(old)} times in {f}: {old.strip()[:60]!r}"]
                    body = body.replace(old, new)
            with open(os.path.join(tmp, f), "w", encoding="utf-8") as fh:
                fh.write(body)
        lines = []
        return check(tmp, say=lines.append), lines


def subjects(lines):
    """What the lines are about: the form of each fault, or its words."""
    out = set()
    for ln in lines[:-1]:
        m = re.match(r"check_flag_vecs: (?:NO STATES|READS NONE|TAKEN EARLIER): (\.\w+(?: \.\w+)?) ", ln)
        out.add(m.group(1) if m else "NOT WIRED" if "NOT WIRED" in ln else ln)
    return out


def planted(job):
    """One arm: (name, did it do what it must, what it did)"""
    name, edits, want, about = job
    try:
        rc, lines = drive(edits)
    except RecursionError:
        return name, False, "RecursionError"
    ok = rc == want and (about is None or (subjects(lines) == about if want < 2 else all(w in lines[-1] for w in about)))
    return name, ok, (rc, lines)


def jobs(model):
    """The arms that change the tree: the list and the states, an entry less each time, then the plants."""
    flag, direct, _, _ = listed(model, ROOT)
    body = TEXT[VEC]
    at = body.index("def isFlagVec")
    mid = body[at:body.index("\n\n", at)]
    out = [("the tree as it is", [], 0, set())]
    for entry in short(flag, model):
        new, n = re.subn(rf"\| {re.escape(entry)}(?: \.\.)? (?=\||=>)", "", mid)  # each line keeps its column, and a line keeps an entry
        want = {show(f) for f in flag if entry in (f".{f[0]}", show(f))}
        out.append((f"{entry} leaves the list", [(VEC, mid, new)] if n == 1 else [(VEC, "no such text", "")], 1, want))
    for f in sorted(direct):
        out.append((f"{show(f)} loses its own states", [(VEC, f"    | .{f[1]} => ps ++ flagStates ps.length\n", "")], 1, {show(f)}))
    for name, path, old, new, want, about in PLANTS:
        if "two calls deep" in name:
            for call in ("s.peek2 a", "Cpu.peek2 s a", "(s.setRip nr).peek2 a"):
                out.append((f"{name}: {call}", [(path, old, new), (SEM, NEG, f"          let res := {call}\n")], 1, {".un .neg"}))
            name = "a function of the state that no arm calls"
        out.append((name, [(path, old, new)], want, about))
    return out + MORE


def selftest():
    import multiprocessing
    import subprocess
    bad = ran = 0

    def arm(name, ok, got=""):
        nonlocal bad, ran
        ran += 1
        bad += not ok
        print(f"  {'ok  ' if ok else 'FAIL'} {name}" + ("" if ok else f": {got}"))

    model = Model(ROOT)
    TEXT.update({f: read(ROOT, f) for f in [*model.files, VEC]})
    with multiprocessing.get_context("fork").Pool(min(6, os.cpu_count() or 1)) as pool:
        for got in pool.imap(planted, jobs(model)):
            arm(*got)
    saved = dict(KEPT_THEN_USED)
    KEPT_THEN_USED[("rotFlags", "of")] = "a pin of nothing"
    rc, lines = drive([])
    arm("a pin of what is not there", rc == 2 and "rotFlags: of" in lines[-1], lines)
    KEPT_THEN_USED.clear()
    rc, lines = drive([])
    arm("the one pin taken out", rc == 2 and "rotFlags: cf" in lines[-1], lines)
    KEPT_THEN_USED.update(saved)
    for f in (SEM, "X86/Flags.lean", VEC):
        rc, lines = drive([], drop=f)
        arm(f"{f} is not there", rc == 2 and f in lines[-1], lines)
    for argv, want in ((["--root", os.path.join(ROOT, "docs")], 2), (["--selftes"], 2), (["--list"], 0)):
        p = subprocess.run([sys.executable, os.path.abspath(__file__), *argv], capture_output=True, text=True, encoding="utf-8")
        arm(f"the command line: {argv[0]}", p.returncode == want, p.stdout[-300:] + p.stderr[-300:])
    print(f"check_flag_vecs selftest: {'FAIL, ' + str(bad) + ' of' if bad else 'OK,'} {ran} arms")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
