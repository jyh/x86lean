#!/usr/bin/env python3
"""scripts/check_flag_vecs.py — row 521: the forms that read a flag, derived from the model, are the forms that run `flagStates`.

WHY. The shared states of the differential never hold SF apart from OF, so D651 gave the forms that READ a flag before they write one 32 states more
(`flagStates`, every combination of CF, PF, ZF, SF and OF). Which forms those are is a list written by hand: `isFlagVec` in Tests/Vectors.lean, and
`sysStates` for `pushfq`. A form that starts to read a flag, or an arm that leaves the list, changed no gate.

THE RULE. In the code that `step` runs, EVERY mention of a flag is a READ unless it is shown to be one of these:
  - a keep: `{ F with .. }`, `flags := F`, or a flag that goes to its own field unchanged (`cf := f.cf`, `let cf := if n = 0 then f.cf else ..`);
  - an argument of a function of X86/ whose own code, read by this same rule, does not read that parameter;
  - a `let` (`let zf := s.flags.zf`): then each use of the name is the mention, where it stands.
So a shape that this does not know counts as a read, and turns the gate red with its line. A read belongs to the arm of `step` that holds it or that calls
the function that holds it; where it stands inside `match k with` on the constructor's first argument it belongs to that kind alone.
The two lists are compared kind by kind, both ways, and the way from the list to `flagStates` is read too.

WHAT A GREEN DOES NOT SAY (printed beside it):
  - that a read reaches the result: `if s.flags.cf then a else a` is a read here.
  - that a state read after a write is the state before it: `s'.flags.zf` after an iteration counts as a read (the string forms read DF anyway).
  - that the 32 states tell a right rule from a wrong one: `flagStates_cover` says that they are the 32 points, and the differential does the rest.
  - anything of a flag that is read outside X86/'s imports of Semantics.lean, or of a state taken apart by position (`s.1`, `⟨a, b⟩`).
  - that a kept flag which its `let` hands on is harmless (`KEPT_THEN_USED` below: each is read by a person and pinned).

Usage: check_flag_vecs.py [--root DIR] [--list] [--selftest]
  rc 0 CLEAN · rc 1 a form without its states, a form in the list that reads no flag, or a list that is not wired · rc 2 REFUSED: a file, a
  definition or a pattern that this cannot read

The first draft and the list of the 14 forms are paris-gemini's (item 64); its reader took a shape that it did not know for no read.
"""
import argparse
import collections
import functools
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIELDS = ("cf", "pf", "af", "zf", "sf", "of", "df")
SEM, VEC = "X86/Semantics.lean", "Tests/Vectors.lean"
# A `let` that carries a kept flag and is used for more than its own field: (function, name) -> why that use reads no flag of the state before.
KEPT_THEN_USED = {
    ("rotFlags", "cf"): "OF reads `cf` at n = 1 alone, and there `cf` is a bit of the operand or the result: it is f.cf only at n = 0 (t = 0)",
}
ID = r"[^\W\d][\w'!?]*"
TOKEN = re.compile(rf"{ID}(?:\.{ID})*|\.{ID}(?:\.{ID})*|\d[\w#]*|:=|=>|\|\|\||\|\||&&&|&&|<<<|>>>|\^\^\^|~~~|\+\+|→|\.\.|\S")
WORDS = {"let", "if", "then", "else", "match", "with", "fun", "do", "in", "return", "have", "show", "from", "by", "for", "where", "at"}
MARK, NEST = re.compile(r"/-|--|\"|'"), re.compile(r"/-|-/")  # where code may turn into a comment or a string, and a comment into another depth
OPEN, CLOSE = {"(": ")", "{": "}", "[": "]", "⟨": "⟩"}, {")", "}", "]", "⟩"}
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
            if re.search(r"\{[^}]*\bflags\b[^}]*\}", m.group()) and text[i - 1:i] == "!":
                raise Refused(f"{name}:{text.count(chr(10), 0, i) + 1}: a string that prints a flag: this gate does not read inside strings")
            out.append('"' + re.sub(r"[^\n]", " ", m.group()[1:-1]) + '"')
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
            out.append(Tok(m.group(), ln, m.start(), first, m.end()))
            first = False
    return out


class Def:
    """One `def`: its full name, its parameters (name, type, explicit), the positions that its own patterns match, and its body."""

    def __init__(self, path, space, toks):
        self.path, self.toks = path, toks
        self.short = toks[1].s.split(".")[-1]
        self.full = ".".join([*space, toks[1].s])
        self.params, i, depth = [], 2, 0
        while i < len(toks) and toks[i].s in OPEN:
            j = close(toks, i)
            inner = [t.s for t in toks[i + 1:j]]
            if ":" in inner:
                k = inner.index(":")
                kind = inner[k + 1:inner.index(":=")] if ":=" in inner else inner[k + 1:]
                self.params += [(nm, " ".join(kind), toks[i].s == "(") for nm in inner[:k]]
            i = j + 1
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
                part.append(t.s)
        self.locals, self.binders = {p[0] for p in self.params}, set()
        for i in range(self.lo, len(toks)):
            if toks[i].s in ("let", "fun", "have"):
                j, depth = i + 1, 0
                while j < len(toks) and not (depth == 0 and toks[j].s in (":=", "=>", ":")):
                    depth += (toks[j].s in OPEN) - (toks[j].s in CLOSE)
                    if re.fullmatch(ID, toks[j].s) and not (depth and toks[j + 1].s == ":="):  # `{ flags := g, .. }` binds g
                        self.locals.add(toks[j].s)
                        self.binders.add(j)
                    j += 1
        self.groups = groups(self)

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
    """The arms of a group whose first `|` is token i, first in its line: [(patterns, from, to)], a pattern being its tokens."""
    col, starts, j = toks[i].col, [], i
    while j < hi:
        if toks[j].first and toks[j].col <= col:
            if not (toks[j].s == "|" and toks[j].col == col):
                break
            starts.append(j)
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
    toks, out = d.toks, []
    if d.lo < len(toks) and toks[d.lo].s == "|":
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
            out.append(([p[0] if len(p) == 1 else None for p in names], arms_at(toks, j + 1, len(toks))))
    return out


class Model:
    def __init__(self, root):
        self.root, self.defs, self.enums, self.ops, seen, todo = root, collections.defaultdict(list), {}, {}, set(), [SEM]
        while todo:
            path = todo.pop()
            if path in seen:
                continue
            seen.add(path)
            code = strip(read(root, path), path)
            todo += [m.replace(".", "/") + ".lean" for m in re.findall(r"^import (X86\.\S+)", code, re.M)]
            self.file(path, code)
        self.files = sorted(seen)
        self.memo, self.busy, self.kept, self.mentions = {}, set(), set(), collections.Counter()
        steps = [d for d in self.defs["step"] if d.path == SEM and d.full == "X86.step"]
        if len(steps) != 1:
            raise Refused(f"{len(steps)} definitions of X86.step in {SEM}, not one")
        self.step = steps[0]

    def file(self, path, code):
        """The definitions and the enumerated types of one file. Read once for each text: nothing changes them afterwards."""
        if (path, code) not in PARSED:
            was = self.defs, self.enums, self.ops
            self.defs, self.enums, self.ops = collections.defaultdict(list), {}, {}
            self.parse(path, code)
            PARSED[path, code] = self.defs, self.enums, self.ops
            self.defs, self.enums, self.ops = was
        defs, enums, ops = PARSED[path, code]
        for name, ds in defs.items():
            self.defs[name] += ds
        self.enums.update(enums)
        self.ops = ops or self.ops

    def parse(self, path, code):
        space = []
        lines = code.split("\n")
        heads = [i for i, ln in enumerate(lines) if ln[:1].strip() and ln[0] not in "|)}]"] + [len(lines)]
        for a, b in zip(heads, heads[1:]):
            m = re.match(r"(namespace|end)\b\s*(\S*)", lines[a])
            if m:
                space = [*space, m.group(2)] if m.group(1) == "namespace" else space[:-1] if m.group(2) else space
                continue
            head = re.match(r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|partial|noncomputable|unsafe)\s+)*(def|abbrev|inductive)\b", lines[a])
            if not head:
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
            elif depth <= 0 and s == ":=":
                if toks[j - 1].first or toks[j - 2].s in ("with", ",", "{"):
                    return "field", [toks[j - 1].s], None
                k = j - 1
                while k >= d.lo and toks[k].s != "let" and toks[k].line == toks[j].line:
                    k -= 1
                if k >= d.lo and toks[k].s == "let":
                    if not Model.inside(toks, k, i):
                        return None
                    names = []
                    for t in toks[k + 1:j]:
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
    def scope(d, k):
        """The tokens where the names of the `let` at k can be used: to the first line that starts left of it."""
        toks, j, value = d.toks, k + 1, None
        while j < len(toks) and not (toks[j].first and toks[j].col < toks[k].col):
            if value is None and toks[j].first and toks[j].col <= toks[k].col:
                value = j
            j += 1
        return (value if value is not None else k + 1), j

    def atom_left(self, toks, j, lo):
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
        while j - 1 >= d.lo:
            k = self.atom_left(toks, j - 1, d.lo)
            if k is None:
                break
            glued = toks[j].s.startswith(".") and toks[j - 1].end == toks[j].col and toks[j - 1].line == toks[j].line
            j = k
            n += not glued
            head = j
        return None if head is None else (self.head(toks, j, i), n)

    @staticmethod
    def head(toks, j, i):
        """The head that begins at token j: `(..).f` is headed by its `.f`."""
        if toks[j].s in OPEN:
            k = close(toks, j) + 1
            while k < i and toks[k].s.startswith(".") and toks[k - 1].end == toks[k].col:
                return k
        return j

    def resolve(self, d, i):
        """[(definition, does the text before the last dot stand for an argument)] for the name at token i."""
        parts = d.toks[i].s.split(".")
        if not re.fullmatch(ID, parts[-1]) or (len(parts) == 1 and parts[0] in d.locals):
            return []
        out = []
        for g in self.defs.get(parts[-1], ()):
            if g is getattr(self, "step", None):
                continue
            named = ("." + g.full).endswith("." + ".".join(parts))
            if named or parts[0] == "" or parts[0] in d.locals or parts[0][:1].islower():
                if named and parts[0] != "":
                    out.append((g, False))
                elif g.full.count(".") > 1 and len(parts) > 1:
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

    def args(self, d, i):
        """The atoms written after token i, each the text of one token, or None for a longer one."""
        toks, j, out = d.toks, i + 1, []
        while j < len(toks):
            s = toks[j].s
            if s in OPEN:
                k = close(toks, j)
                out.append(None)
                j = k + 1
            elif s in WORDS or not re.match(rf"\.?{ID}|\d|\"|_", s):
                break
            elif s.startswith(".") and toks[j - 1].end == toks[j].col and toks[j - 1].line == toks[j].line:
                if out:
                    out[-1] = None
                j += 1
            else:
                out.append(s)
                j += 1
        return out

    # ── the reads ────────────────────────────────────────────────────────────

    def carry(self, d, i, call, g, method, reads, here):
        """The reads of a called function, said of the caller: a kind stays known when the call hands on a matched name or a constructor."""
        written = dict(zip([p[0] for p in self.places(g, method)], self.args(d, call)))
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
            if i in d.binders:
                continue
            parts = t.s.split(".")
            here = self.kinds_at(d, i, types)
            for k, v in outer.items():
                here[k] = here.get(k, v) & v
            if not all(here.values()):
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
        toks = d.toks
        t, prev, nxt = toks[i], toks[i - 1], toks[i + 1] if i + 1 < len(toks) else None
        end = nxt is None or nxt.first or nxt.s in (",", "}", "else", ")")
        lone = prev.s in (":=", "then", "else", "=>") and end
        to = self.target(d, i)
        me = [Read(d.short, t.line, here, self.text(d, t.line))]
        if mode == "flags" and not rest:
            if prev.s == "{" and nxt is not None and nxt.s == "with":
                return []
            if lone and to and to[0] == "field" and to[1] == ["flags"]:
                return []
            if prev.s == ":=" and lone and to and to[0] == "let" and len(to[1]) == 1:
                return self.uses(d, to, hi, "flags", types, outer, here)
        elif mode == "flags" and len(rest) == 1 and lone and to and to[1] == rest and not (to[0] == "let" and prev.s == ":="):
            if to[0] == "let":
                self.keep(d, to, hi)
            return []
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
        if mode == "value" or rest:
            if to and to[0] == "let":
                return self.uses(d, to, hi, "value", types, outer, here)
        return me

    def uses(self, d, to, hi, mode, types, outer, here):
        lo, end = self.scope(d, to[2])
        # the kinds known where the flag was taken hold for each use; a name `_` is used nowhere
        names = {n: mode for n in to[1] if n != "_"}
        merged = dict(outer)
        for k, v in here.items():
            merged[k] = merged.get(k, v) & v
        return self.follow(d, lo, min(end, hi), names, types, outer=merged) if names else []

    def keep(self, d, to, hi):
        """A `let` that keeps a flag under the flag's own name: its use as anything but that field is a thing for a person to read."""
        lo, end = self.scope(d, to[2])
        name = to[1][0]
        for i in range(lo, min(end, hi)):
            if d.toks[i].s != name or (i + 1 < len(d.toks) and d.toks[i + 1].s == ":="):
                continue
            into = self.target(d, i)
            if not (d.toks[i - 1].s == ":=" and into and into[1] == [name] and into[0] == "field"):
                self.kept.add((d.short, name))

    def forms(self):
        """{(constructor of Op, kind or None): the reads}"""
        d, out = self.step, collections.defaultdict(list)
        main = [g for g in d.groups if any(len(p) and p[0] == ".bin" for pats, _, _ in g[1] for p in pats)]
        if len(main) != 1 or len(self.ops) < 50:
            raise Refused(f"the match of `step` on the instruction was not found ({len(main)} candidates, {len(self.ops)} constructors of Op)")
        arms = main[0][1]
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


def listed(model, root):
    """{(constructor, kind)} that the vectors give `flagStates`, and the faults of the way there."""
    code = strip(read(root, VEC), VEC)
    m2 = Model.__new__(Model)
    m2.defs, m2.enums, m2.ops = collections.defaultdict(list), {}, {}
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
        """The constructors whose arm of `name` gives `want`, kind by kind; a pattern narrower than a kind is refused."""
        out, d = set(), one(name)
        if len(d.groups) != 1:
            raise Refused(f"{name}: {len(d.groups)} matches, not one")
        for pats, lo, hi in d.groups[0][1]:
            if [t.s for t in d.toks[lo:hi]] != [want]:
                continue
            for p in pats:
                if p == ["_"]:
                    raise Refused(f"{name}: a wildcard gives {want}")
                kind = p[1][1:] if len(p) > 1 and re.fullmatch(r"\." + ID, p[1]) else None
                if not re.fullmatch(r"\." + ID, p[0]) or any(x not in ("_", "..") for x in p[2 if kind else 1:]):
                    raise Refused(f"{name}: a pattern narrower than a kind: {' '.join(p)}")
                out |= expand(p[0][1:], kind, name)
        return out

    faults, flag = [], patterns("isFlagVec", "true")
    if not flag:
        raise Refused("isFlagVec names no form")
    way = one("statesFor")
    flat = " ".join(t.s for t in way.toks)
    # the whole way, from the definition of `last` to the branch: a branch in between of another shape is no match
    wired = re.search(r"edgeStates v ss\.length ((?:if \w+ v then last \( ps \+\+ \w+ ps\.length \) else )*)if isFlagVec v (?:\|\| \w+ v )?then "
                      r"let ss := if isFlagVec v then ps \+\+ flagStates ps\.length else ps "
                      r"last \( if \w+ v then ss \+\+ \w+ ss\.length else ss \)", flat)
    if not wired:
        faults.append("NOT WIRED: `statesFor` does not give `ps ++ flagStates ps.length` to a vector of isFlagVec, in the shape that this reads")
    earlier = re.findall(r"if (\w+) v then last", wired.group(1)) if wired else []
    taken = {}
    for name in earlier:
        for f in patterns(name, "true"):
            taken[f] = name
    for f in sorted(flag & set(taken), key=str):
        faults.append(f"TAKEN EARLIER: {show(f)} is in {taken[f]}, whose branch of `statesFor` comes first and gives no flagStates")
    direct = set()
    m = re.search(r"\| \.(\w+) k => (\w+) k ps", flat)
    if m:
        op, d = m.group(1), one(m.group(2))
        for pats, lo, hi in (d.groups[0][1] if d.groups else ()):
            if " ".join(t.s for t in d.toks[lo:hi]) == "ps ++ flagStates ps.length":
                for p in pats:
                    direct |= expand(op, p[0][1:], m.group(2))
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
          "apart by position, of code outside the imports of Semantics.lean, or of whether the 32 states tell a right rule from a wrong one")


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
    say(f"check_flag_vecs: {'FAIL, ' + str(len(faults)) if faults else 'CLEAN'}: {len(short(set(reads), model))} forms of {len(model.ops)} constructors "
        f"read a flag ({len(reads)} kinds), {len(short(flag, model))} in isFlagVec and {len(short(direct, model))} by its own states; {len(model.mentions)} mentions "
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


def selftest():
    import shutil
    import subprocess
    import tempfile
    bad = ran = 0

    def arm(name, ok, got=""):
        nonlocal bad, ran
        ran += 1
        bad += not ok
        print(f"  {'ok  ' if ok else 'FAIL'} {name}" + ("" if ok else f": {got}"))

    model = Model(ROOT)
    files = [*model.files, VEC]
    text = {f: read(ROOT, f) for f in files}

    def drive(edits, drop=None):
        """rc, and what the lines are about: the form of each fault, or the words of a refusal"""
        with tempfile.TemporaryDirectory(prefix="flag-vecs-") as tmp:
            for f in files:
                if f == drop:
                    continue
                os.makedirs(os.path.dirname(os.path.join(tmp, f)), exist_ok=True)
                body = text[f]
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
        out = set()
        for ln in lines[:-1]:
            m = re.match(r"check_flag_vecs: (?:NO STATES|READS NONE|TAKEN EARLIER): (\.\w+(?: \.\w+)?) ", ln)
            out.add(m.group(1) if m else "NOT WIRED" if "NOT WIRED" in ln else ln)
        return out

    rc, lines = drive([])
    arm("the tree as it is", rc == 0, lines)
    flag, direct, _, _ = listed(model, ROOT)
    body = text[VEC]
    at = body.index("def isFlagVec")
    mid = body[at:body.index("\n\n", at)]
    for entry in short(flag, model):
        new, n = re.subn(rf"\| {re.escape(entry)}(?: \.\.)? (?=\||=>)", "", mid)  # each line keeps its column, and a line keeps an entry
        want = {show(f) for f in flag if entry in (f".{f[0]}", show(f))}
        rc, lines = drive([(VEC, mid, new)])
        arm(f"{entry} leaves the list", n == 1 and rc == 1 and subjects(lines) == want, lines)
    for f in sorted(direct):
        rc, lines = drive([(VEC, f"    | .{f[1]} => ps ++ flagStates ps.length\n", "")])
        arm(f"{show(f)} loses its own states", rc == 1 and subjects(lines) == {show(f)}, lines)
    for name, path, old, new, want, about in PLANTS:
        edits = [(path, old, new)]
        if "two calls deep" in name:
            for call in ("s.peek2 a", "Cpu.peek2 s a", "(s.setRip nr).peek2 a"):
                rc, lines = drive([*edits, (SEM, NEG, f"          let res := {call}\n")])
                arm(f"{name}: {call}", rc == 1 and subjects(lines) == {".un .neg"}, lines)
            name = "a function of the state that no arm calls"
        rc, lines = drive(edits)
        ok = rc == want and (subjects(lines) == about if want < 2 else all(w in lines[-1] for w in about))
        arm(name, ok, (rc, lines))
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
