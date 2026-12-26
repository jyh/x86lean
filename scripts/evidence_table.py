#!/usr/bin/env python3
"""scripts/evidence_table.py — D691 (row 444): what holds the rule of each instruction form, one line for each form.

    evidence_table.py --write        writes docs/EVIDENCE.tsv and docs/EVIDENCE.md; rc 1, after it has written them, where a number of rows is behind
    evidence_table.py --check        rc 1 if they are not what this writes, or a number of rows is behind (no network, no Lean)
    evidence_table.py --selftest
    evidence_table.py --third INT SSE ASM RUN COMMIT     writes docs/THIRD.tsv from the two checkers' lists of a whole run (`--by-vector`) and its `emit-asm`

A form is (mnemonic, operand shape, encoding): form_sweep.py's two, and whether the bytes are EVEX, for the model has one rule for VEX and another for
EVEX, and a probe of the one says nothing of the other. The lines are the forms that the census corpus holds and the model covers (docs/FORM-COVERAGE.md.json)
and the forms of the vectors and the probes beside them. Nothing here is typed: the vectors are read from their bytes, the probes from what their generators
print, the processors from hwprobe/READINGS.tsv, the tiers from docs/COVERAGE.md, the third computation from docs/THIRD.tsv, the moved limits from hwprobe/LIMITS.tsv.
LANE. Personal lane, public sources only."""
import collections
import glob
import json
import os
import re
import sys

import portable as P

import demand_census as D
import form_sweep as F
import harvest_readings as H

ROOT = F.ROOT
TSV, MD = os.path.join(ROOT, "docs", "EVIDENCE.tsv"), os.path.join(ROOT, "docs", "EVIDENCE.md")
THIRD, LIMITS = os.path.join(ROOT, "docs", "THIRD.tsv"), os.path.join(ROOT, "hwprobe", "LIMITS.tsv")
HEAD = "mnemonic\toperands\tencoding\tinstances\ttier\tvectors\tsets\trows\tvendors\tthird\tlimits"
# How many numbers of rows are read in each place, when it was last looked at (D738). Any other number is red: a number that is not read is not compared, and one that came would hide one that went.
READ = {"TRUSTBASE.md": 22, "Tests/Anchors*.lean": 65, "hwprobe/README.md": 15}
BY = {"int": "check_int_cases.py", "sse": "check_sse_arith.py"}
EVEX, OTHER = "EVEX", "VEX or legacy"
# The sets that read a PART of a form's rule and not its result (D699; gemini): {set: (what they read, is that all of this form's rule?, which those are)}. They
# stand in the table with a `*` and never count as the processors' half of the evidence. ⛔ Four compare a processor with ITSELF (D703, D819): the masked run with the
# unmasked one, and a function with its own on other registers. There a masked form is read, and its unmasked twin is not.
_OWN = "the masked run beside the processor's own unmasked one", lambda f: "{%k" in f[1], "a masked form is read, down to its twin's result"
PART = {"align_probe": ("whether the instruction stops at an address that is not aligned", lambda f: False, ""),
        "mmx87_probe": ("the x87 tag word and TOP", lambda f: f[0] == "emms", "for EMMS that is all of it"),
        "evexkw_probe": _OWN, "evexkv_probe": _OWN, "evexkp_probe": _OWN,
        "evexlo_probe": ("the same function on registers 0 to 15 and on 16 to 31, one beside the other", lambda f: False, "")}


def corpus_forms(data, tab):
    """{(mnemonic, shape, is-EVEX): instances} of the covered classes. The census's EVEX class holds the opmask instructions as well, whose encoding is VEX,
    and its bounded class holds both encodings: there COVERAGE.md's row says which."""
    out = collections.Counter()
    for mn, sh, _ad, cols in data["rows"]:
        out[mn, sh, False] += sum(cols.values())
    for cls, mn, sh, cols in data["referees"]:
        evex = cls == "silicon-evex" and not mn.startswith("k") or cls == "bound" and any(r[1] for r in tab.get(mn, ()))
        out[mn, sh, evex] += sum(cols.values())
    bad = sorted(f[0] for f in out if not f[2] and re.search(r"(^|,)z|\{", f[1]))
    if bad:
        raise SystemExit("⛔ evidence_table REFUSES: a ZMM register or a mask says EVEX, and the census's class does not: %s" % ", ".join(bad[:5]))
    return out


# What COVERAGE.md calls an operand, by the word that a line of this table has for it. A word that is not here is no operand, and the piece of text that begins with it names no form.
_WORD = {**{w: [w] for w in ("x", "y", "z", "k", "mm", "m", "r", "i", "rel")}, "r8": ["r"], "rh": ["r"], "rh8": ["r"], "acc": ["r"], "r/m64": ["r", "m"], "imm": ["i"], "imm8": ["i"], "imm8/cl": ["i", "r"],
         "rel8": ["rel"], "rel32": ["rel"], "m32": ["m"], "m8": ["m"], "vm32x": ["m"], "vm32y": ["m"], "vm64y": ["m"], "<xmm0>": ["x"]}
_MODS = (r"\{%k", "{k"), (r"\{1to", "{1to"), (r"\{r[nduz]-sae\}", "{er}"), (r"\{sae\}", "{sae}")          # a modifier in a line's operands, and the letters by which a row would name it


def forms_of(text):
    """{operands, in the manual's order} that a row of COVERAGE.md names: `r,r · r,m(rmw) — all of b/w/l/q` is {r,r  r,m}. Every piece between dots and dashes is asked, for a row may name a form behind the
    dash. The count of a shift stands behind it (`one/imm8/cl`); an accumulator stands first or last; and an operand that the row calls implicit is printed by objdump (SHA256RNDS2's XMM0)."""
    out, bare = set(), re.sub(r"\([^()]*\)", "", text)
    for piece in re.split(r" · | — |·", bare):
        words = re.match(r"\s*([^\s,]+(?:, ?[^\s,]+)*)", piece)
        ops = [_WORD.get(w.strip()) for w in re.split(r",", words[1])] if words else [None]
        if re.match(r"\s*(no operands\b|none\b|—\s*$)", piece):
            out.add("")
        elif piece.strip().startswith("one/imm8/cl"):
            out |= {f + c for f in out for c in (",i", ",r")}
        elif all(ops):
            got = {()}
            for o in ops:
                got = {g + (x,) for g in got for x in o}
            out |= {",".join(g) for g in got} | ({",".join(g[::-1]) for g in got} if "acc" in piece else set())
    return out | ({f + ",x" for f in out} if re.search(r"XMM0\b.*\bimplicit operand", bare + text) else set())


# A word that denies, and the phrases of today's rows that have one beside a form and deny something else: a check, a flag, a lane rule, a reading. A phrase that no row has any more is refused (`derive`).
_NO = re.compile(r"\b(?:not|no|never|nor|neither|none|without|except|refuse[sd]?|absent|cannot)\b", re.I)
_ELSE = ("when not dst", "when no operand is a NaN", "(no rel32 encoding exists)", "no alignment rule", "no alignment check", "x86isa does not check it", "NOT per lane", "never a 256-bit pack",
         "not read on silicon", "no DE,", "no flag written", "no register written", "SRC AND NOT DEST", "no arithmetic", "other imm8 refused", "no alignment requirement")

_OPENS = re.compile(r"[\s,;]*(?:(?:and|but) )?(?:(?:it )?(?:is|are) )?" + _NO.pattern, re.I)          # a denial that opens a piece, a phrase of _ELSE before it taken out
_NAMED = re.compile(r"(?:VEX\.256|\{(?:k|1to|er|sae)[^ }]*\})\s*$")             # a piece that ends in VEX.256 or a modifier


def denied(text, phrases=_ELSE):
    """The places of a row where a form, a modifier or VEX.256 is named and denied: `m,r is not modelled`, `unmasked (no {k1})`, `not VEX.256`. The readers here know the name and not the denial, so such a row would GIVE the
    tier that it withholds (row 524). A piece that begins with operands is asked whole, and so is a clause that begins with some or has a modifier or VEX.256 in it. A denial that opens the piece behind a dash is of the form that stands right before it: `m,r — not modelled`."""
    bare = text  # an excuse loses its denying word in `text` and keeps the others; in `bare` it goes, and the stops and opening brackets behind it too
    for x in phrases:
        text, bare = text.replace(x, _NO.sub("", x)), re.sub(re.escape(x) + r"(?:\s*[;.,:(\[])*", "", bare)
    named = lambda p: bool(forms_of(p) - {""})
    at = [p for p in re.split(r" · | — |·", text) if named(p)] + [c for c in re.split(r"; | · | — |·", text) if named(c) or "VEX.256" in c or any(w in c for _m, w in _MODS)]
    at += ["%s — %s" % (a, b) for p in re.split(r"; | · |·", bare) for q in [p.split(" — ")] for a, b in zip(q, q[1:]) if _OPENS.match(b) and (named(a) or _NAMED.search(a))]
    return [p.strip() for p in dict.fromkeys(at) if _NO.search(p)]


_ROW = re.compile(r"\| `([^`]+)` \| (.*) \| (T-[a-z]+) \| ")


def idle(text):
    """The phrases of _ELSE that excuse no row: one that excuses nothing today would hide a denial tomorrow. Asked of the rows and not of the page: `no alignment rule` stands 121 times on it and excuses three."""
    rows = [m[2] for m in map(_ROW.match, text.split("\n")) if m]
    return ["no row of COVERAGE.md needs %r any more: take it out of _ELSE" % x for x in _ELSE if not any(denied(t, [y for y in _ELSE if y != x]) for t in rows if x in t)]


def table(text):
    """What `derive` takes from COVERAGE.md: the tiers, and the phrases of _ELSE that excuse nothing. One function, so that neither can be asked without the other."""
    return tiers(text), idle(text)


def tiers(text):
    """{mnemonic: [(tier, is the row EVEX's, is it another's, its forms, its text)]} from the tables of COVERAGE.md. The table of the VEX.128 twins says ABOVE its rows that each is modelled at VEX.256 too, so its
    rows have that word added. A row is EVEX's where its text OPENS with an EVEX length behind its forms: the word alone
    stands in a VEX row too, that says what is not modelled (VPBROADCASTD; row 515)."""
    out, wide, twins = collections.defaultdict(list), "", False
    for ln in text.split("\n"):
        if ln.startswith("## "):
            twins, wide = "VEX.128 register twins" in ln, ""
        elif "VEX.256" in ln and not ln.startswith("|") and wide == "" and twins:
            wide = " VEX.256"
        m = _ROW.match(ln)
        if m:
            if denied(m.group(2)):
                raise SystemExit("⛔ evidence_table REFUSES: the row of `%s` in COVERAGE.md has a tier and denies a form where this reads one: %s. Take the form, the modifier or VEX.256 out of the row's list: a denial in a sentence of its own leaves the tier where it is"
                                 % (m.group(1), "; ".join(denied(m.group(2)))))
            evex = bool(re.search(r" — EVEX\.(?:128|256|512|LIG)", m.group(2)))
            out[m.group(1)].append((m.group(3), evex, not evex, forms_of(m.group(2)), m.group(2) + wide))
    return out


def names_form(evex, forms, text, shape):
    """Does a row of COVERAGE.md name this form? The operands must be among its own, in the other order (`shape` is AT&T's). A row that says VEX.256 lists its XMM forms and means the YMM ones too. A mask, a
    broadcast, a rounding and a `{sae}` must each be named: the EVEX rows that have a tier say `unmasked`."""
    if any(re.search(m, shape) and w not in text for m, w in _MODS):
        return False
    ops = [re.sub(r"^\*?(?:[rh]\d+|(m|rel))$", lambda x: x[1] or "r", o) for o in re.sub(r"\{[^}]*\}", "", shape).split(",") if o not in ("", "-")][::-1]
    return ",".join(ops) in forms or not evex and "y" in ops and "VEX.256" in text and ",".join("x" if o == "y" else o for o in ops) in forms


def tier_of(tab, mn, evex, shape="", stops=False):
    """The tier of the rows that name this form, and none where no row does (row 515; until then a tier came by the name alone, and 338 EVEX lines had that of another form). The size of `cvtsi2ss %eax` is its
    register's, and objdump prints none; of `vcvtpd2psx (%rax)` it prints one that COVERAGE.md does not have; and `movq` between two general registers is MOV, whose name is asked where MOVQ's rows have no
    such form. A locked line that always stops is no form of the row without the lock."""
    if stops and mn.startswith("lock "):
        return ""
    last = mn.split()[-1]
    if last not in tab and "si2s" in last:
        last += {"r32": "l", "r64": "q"}.get(shape.split(",")[0], "")
    elif last not in tab and last[:-1] in tab and last[-1] in "xy":
        last = last[:-1]
    for nm in dict.fromkeys((last, D.to_roster(last, None, set(tab)))):
        got = sorted({r[0] for r in tab.get(nm, ()) if (r[1] if evex else r[2]) and names_form(evex, r[3], r[4], shape)})
        if got:
            return "/".join(got)
    return ""


_OP = re.compile(r'\s*\{"(\w+)", (?:(?:(\w+), )?(\w+)_at, (?:\d+, )?|\1, )(\d+), \{((?:0x[0-9a-f]{2}(?:, )?)+)\}\},?')        # it ends in its bytes; a row that names the label does not


def operation(ln):
    """The match of a line that is a function's own bytes, or None. mk_rows.py's have no `_at`: there the line is its label, the same name again and the count of the bytes behind it, and with another count it is a row (D815)."""
    m = _OP.fullmatch(ln)
    return m if m and (m[3] or int(m[4]) == m[5].count("0x")) else None


def rows_in(out):
    """The lines of a generator's output that are rows, and not operations."""
    return [ln for ln in out.split("\n") if re.match(r'\s*\{"', ln) and not operation(ln)]


def said_of(text, heads, counts):
    """(how many numbers of rows a page gives for a set, what is wrong with them): row 484. A number is a set's where the set is named before it in the same clause,
    60 letters back at most: `set BS, 480 rows`, `set BW, its 52 layer rows`; or as a total, `BS at registers 17-19, 240 of 480`. `set BQ's 69 rows` are a part and not
    read. A set's generator is the one whose own text names it first (`D557 set BS`, `D449 step (c), set AP`), or has it as its flag (`--cu`); of a set with two, a number says whose it is by a word of
    that one's title (`its 52 layer rows`). ⛔ NOT READ: a number further off, or of a set named after it."""
    own = collections.defaultdict(list)
    for g, head in heads.items():
        head = " ".join(head.split())[:300]
        m, flag = re.search(r"\b[Ss]et ([A-Z]{2}\d?)\b(?!')", head), re.search(r" --([a-z]{2})$", g)
        if m:
            own[flag[1].upper() if flag else m[1]].append((counts[g], head.split(". ")[0].lower()))
    t, got = " ".join(text.split()), []
    for m in re.finditer(r"\b(\d[\d,]*)((?: [\w-]+)?) rows\b", t):
        near = re.search(r".*\b[Ss]ets? ([A-Z]{2}\d?)\b(?!')[^.;)]*$", t[max(0, m.start() - 60):m.start()])
        got += [(near[1], m[1], m[2])] if near else []
    got += [(s, n, "") for s, n in re.findall(r"\b([A-Z]{2}) at [^.;)]{1,40}, \d+ of (\d[\d,]*)", t)]
    bad = ["set %s: %s%s rows, and %s" % (s, n, w, "its generator writes " + " and ".join(map(str, sorted(c for c, _ in own[s]))) if s in own else "no generator begins with it")
           for s, n, w in got if not any(int(n.replace(",", "")) == c and (len(own[s]) == 1 or w and w.strip().lower() in title) for c, title in own.get(s, ()))]
    return len(got), bad


WORDS = "one two three four five six seven eight nine ten eleven twelve".split()


def parts(text):
    """(rows, functions) that a bracket behind a number of rows adds up to, or None where it has no part: row 501. EVERY number of it is a part, in digits or a word, but one behind a letter (`D438`),
    one before `until` (an older reading) and one before `apart` (a distance); `288 functions, two rows each` is a product. So a number that is no part and has none of these forms makes the sum wrong, and is seen."""
    num = r"(?<![\w.-])(\d[\d,]*|%s)\b" % "|".join(WORDS)
    val = lambda s: WORDS.index(s) + 1 if s in WORDS else int(s.replace(",", ""))
    each = re.fullmatch(num + r" functions, " + num + r" rows each", text)
    if each:
        return val(each[1]) * val(each[2]), val(each[1])
    got = [(val(m[1]), text.startswith(" functions", m.end())) for m in re.finditer(num + r"(?! (?:until|apart)\b)", text)]
    return (sum(n for n, f in got if not f), sum(n for n, f in got if f)) if got else None


def below(text):
    """(how many numbers of rows the header of a module of pins gives for itself, what is wrong with them): rows 496 and 499. `The 52 rows below`, `The 56 rows `hwprobe/shuf_probe.c` runs`, `92 functions, 369 rows`;
    two of them are two parts, and their sum is the module's; the number of functions is compared with it. A row is a line that begins with a tuple of numbers, and a function a name after `of hwprobe's`.
    The numbers of older readings stand in brackets behind today's, `The 312 rows below (260 of D438, ...)`: they are its `parts`, their sum is compared with it, and a bracket that has them counts as one number more."""
    head = " ".join(text.partition("/-!")[2].partition("-/")[0].split())
    at = [(m, [int((n or "0").replace(",", "")) for n in m.groups()]) for m in re.finditer(r"\b[Tt]he (\d[\d,]*) rows (?:below|`hwprobe/[\w.]*` runs)|\b(\d[\d,]*) functions, (\d[\d,]*) rows\b", head)]
    got = [g for _, g in at]
    rows, functions = [a + c for a, _, c in got], [b for _, b, _ in got if b]
    there = len(re.findall(r"(?m)^ {2,6}\(+(?:0x|\d)", text)), len(set(re.findall(r"\bof hwprobe's (\w+) rows", text)))
    inner = [(a + c, b or there[1], parts(head[m.end() + 2:].partition(")")[0])) for m, (a, b, c) in at if head.startswith(" (", m.end())]
    inner = [(r, f, p) for r, f, p in inner if p]
    return len(got) + len(inner), ["%s %s, and %d are below" % (" and ".join(map(str, said)), what, n) for what, said, n in (("rows", rows, there[0]), ("functions", functions, there[1])) if said and sum(said) != n] + [
        "the parts in brackets are %d %s, and the number is %d" % (s, what, n) for r, f, p in inner for what, s, n in (("rows", p[0], r), ("functions", p[1] or f, f)) if s != n]


def named(text, counts):
    """(how many numbers of rows a page gives for a generator that it names, what is wrong with them): ``mk_aes_rows.py` (207 rows`, or a colon and up to 80 letters between."""
    got = re.findall(r"`(mk_\w+_rows\.py(?: --[\w-]+)?)`(?: \(|: )[^.;()]{0,80}?\b(\d[\d,]*) rows\b", " ".join(text.split()))
    return len(got), ["%s: %s rows, and it writes %s" % (g, n, counts.get(g, "none")) for g, n in got if int(n.replace(",", "")) != counts.get(g)]


def behind(said, counts):
    """What is red of {place: (how many numbers are read, what is wrong with them)}."""
    return ["%s, %s. Correct the sentence there" % (p, b) for p, (_n, bad) in said.items() for b in bad] + [
        "%s: %d numbers of rows are read, and READ says %d. One that is not read is not compared: write it as `said_of`, `below` or `named` reads it, or, where one came or went, correct READ" % (p, said[p][0], n) for p, n in counts.items() if said[p][0] != n]


def asked(gen, out, more=()):
    """({function: rows}, rows of no function) of what a generator prints. A row names its function after its own name, or two of them, or its operation by index
    (mk_tiny_rows.py); an MMX set's names its operation in its label; where no row names one, each function runs them all (bound_probe.c's loop). `more` is the functions of the set's `.S` file."""
    ops = [m for m in map(operation, out.split("\n")) if m]
    fns = [m[2] or m[3] or m[1] for m in ops] + re.findall(r"extern const unsigned char (\w+)_at\[\]", out) + re.findall(r"(?m)^\s*(?:extern )?void (\w+)\(", out)
    known, n, left = set(fns) | set(more), collections.Counter(), 0
    rows = rows_in(out)
    for ln in rows:
        nm, rest = re.match(r'\s*\{"([^"]*)",?(.*)', ln).groups()
        first = [w.strip() for w in rest.split(",")[:3]]
        lab = re.match(r"([a-z0-9]+)_(%s)_" % "|".join(F.MMX_LABEL), nm) if gen in F.MMX_SETS else None
        who = {w for w in first if w in known} or ({"%s_%s" % lab.groups()} if lab else {nm.split("_")[0]} if gen == "mk_mmxmov_rows.py" else {fns[int(first[0])]} if ops and ops[0].group(2) and first[0].isdigit() else set())
        for w in who:
            n[w] += 1
        left += not who
    if rows and left == len(rows) and known:
        return {f: len(rows) for f in known}, 0
    return dict(n), left


def placed(sources, sets):
    """({form: {probe: {function}}}, the sources that are no set's): a source is a generator's command, a `.S` file or a hand-written C file, and each must be some set's."""
    by = collections.defaultdict(set)
    for b, d in sets.items():
        for x in ([d["gen"]] if d["gen"] else []) + d["asm"] + list(H.BY_HAND.get(b, ())):
            by[x].add(b)
    lost = sorted({x for ss in sources.values() for x, _fn in ss if x not in by})
    out = {}
    for f, ss in sources.items():
        out[f] = collections.defaultdict(set)
        for x, fn in ss:
            for b in by[x]:
                out[f][b].add(fn)
    return out, lost


def compiled(c):
    """The C of a probe written by hand, as the run that is no plant has it (D703): no comment, no branch of a plant, no function that is only declared, no `extern` line and no DECL. A name that is
    left stands where a row is made or run. ⛔ A row that is made and never run is not told from one that is."""
    c = F.shipped(re.sub(r"/\*.*?\*/|//[^\n]*", " ", c, flags=re.S))
    return re.sub(r"\bextern\b[^;{]*;|\bDECL\w*\([^)]*\)|(?m:^)[ \t]*(?!(?:return|else|goto|case)\b)[A-Za-z_]\w*(?:[ \t*]+\w+)*[ \t*]+\w+[ \t]*\([^;{}()]*\)[ \t]*;", " ", c)


def run_by(at, per, cs):
    """(`at` with the functions that a row of the set runs and no other, how many credits went). Two sets can be built with one `.S` file, and a file can hold what
    no row asks. `per` is {probe: {function: rows}}; a set that is not there is written by hand, and `cs` has its C text, which must name the function, or its stem as the first word of a macro that makes a row (`F(addps, "0f 58 43 08")` is x_addps_u)."""
    named = lambda fn, c: re.search(r"\b%s\b|\b[A-Z]\w*\(\s*%s\s*[,)]" % (re.escape(fn), re.escape(re.sub(r"^x_|_[ua]$", "", fn))), c)
    out, gone = {}, 0
    for f, d in at.items():
        out[f] = {}
        for b, fns in d.items():
            keep = {fn for fn in fns if (per[b].get(fn) if b in per else named(fn, cs[b]))}
            gone += not keep
            if keep:
                out[f][b] = keep
    return out, gone


def newest_record():
    """(number, cases of its whole run) of the newest record: the larger of its `cases=` lines, for the main table is a part of the whole."""
    n, p = max((int(m[1]), p) for p in glob.glob(os.path.join(ROOT, "docs", "DIFFERENTIAL-P2-BATCH*.md")) for m in [re.search(r"BATCH(\d+)\.md$", p)] if m)
    return n, max(map(int, re.findall(r"(?m)^cases=(\d+) ", open(p, encoding="utf-8").read())), default=0)


def third(text, names, record):
    """{vector: (cases with a third result, whether each case has one, whether one of them runs)} of docs/THIRD.tsv, a case that is computed to stop among them. It must have a line for each vector of today and no other, and be the newest record's."""
    head, _, *ls = text.rstrip("\n").split("\n")
    m = re.fullmatch(r"# record (\d+), (\d+) cases, run (\d+) at ([0-9a-f]{12})", head)
    got = {v: (by, int(c), int(s), int(u)) for v, by, c, s, u in (ln.split("\t") for ln in ls)}
    odd = ["its first line is not read"] if not m else [] if (int(m[1]), int(m[2])) == record else ["it is of record %s with %s cases, and the newest is %d with %d" % (m[1], m[2], *record)]
    odd += ["%d vectors have no line (%s)" % (len(x), ", ".join(x[:3])) for x in [sorted(set(names) - set(got))] if x] + ["%d lines are no vector's (%s)" % (len(x), ", ".join(x[:3])) for x in [sorted(set(got) - set(names))] if x]
    odd += ["%s: %s" % (v, g) for v, g in got.items() if (g[0] == "-") != (g[1:] == (0, 0, 0)) or g[0] not in ("-", *BY.values())][:3] + (["a vector stands twice"] if len(got) != len(ls) else [])
    if odd:
        raise SystemExit("⛔ evidence_table REFUSES docs/THIRD.tsv: %s. A whole differential writes it: --by-vector, then --third" % "; ".join(odd))
    return {v: (c + s, by != "-" and not u, c > 0) for v, (by, c, s, u) in got.items()}


def write_third(lists, asm, run, commit, record):
    """docs/THIRD.tsv: `lists` is {checker: text of its --by-vector list}. A vector that both read is refused, for its cases would count twice."""
    names = sorted({ln.partition(":")[0] for ln in asm.split("\n") if ln.partition(":")[2].strip()})
    got, twice = {}, []
    for k, text in lists.items():
        for ln in text.rstrip("\n").split("\n"):
            v, *n = ln.split("\t")
            twice += [v] if v in got else []
            got[v] = [BY[k]] + n
    if twice or set(got) - set(names):
        raise SystemExit("⛔ evidence_table REFUSES: read by both, or in no emission: %s" % ", ".join((twice or sorted(set(got) - set(names)))[:5]))
    return "# record %d, %d cases, run %s at %s\nvector\tcomputed by\tcases\tstops\tnot computed\n" % (*record, run, commit[:12]) + "".join("\t".join([v] + got.get(v, ["-", "0", "0", "0"])) + "\n" for v in names)


def moved(text, gens):
    """{generator: what was moved} of hwprobe/LIMITS.tsv: "rows", the limits of the rules; "mask", those of the merge under a mask alone; "none", it has no limit;
    "" where it was not asked. Each generator that the workflow runs has a line, and no other."""
    def kind_of(notes):
        m = re.fullmatch(r"-|(?:(mask|none) )?D\d+(?: D\d+)*", notes)
        if not m:
            raise SystemExit("⛔ evidence_table REFUSES hwprobe/LIMITS.tsv: %r is not `-`, nor decisions, nor `mask` or `none` before them" % notes)
        return "" if notes == "-" else m[1] or "rows"
    got = {g: kind_of(notes) for g, notes, _why in (ln.split("\t") for ln in text.rstrip("\n").split("\n")[1:])}
    if set(got) != set(gens):
        raise SystemExit("⛔ evidence_table REFUSES hwprobe/LIMITS.tsv: %s. A new row file has its limits moved by a step (D684), or says why not" % "; ".join(
            "%s: %s" % (w, ", ".join(sorted(x)[:5])) for w, x in (("no line for", set(gens) - set(got)), ("a line for what no step runs", set(got) - set(gens))) if x))
    return got


def unlike(limits):
    """The sets that LIMITS.tsv and `PART` read differently, `limits` as `lines` has it: a set whose limits are `mask` or `none` compares a processor with itself, so it
    must be in PART, or its rows would count for a result that it never asked (D819); and a set of PART that has a generator is one of these."""
    return sorted(b for b, k in limits.items() if (k in ("mask", "none")) != (b in PART))


def lines(corpus, vecs, probes, standing, tab, rows=None, cases=None, limits=None):
    """`rows` is {probe: {function: rows}}; a set whose rows are written in C has none there, and a line that such a set holds says `+` behind the count of the others.
    `cases` is {vector: (cases with a third result, whether each has one, whether one runs)}; `limits` is {probe: what was moved}, as `moved` says it. A word of the last column has
    a `*` where it is so of some and not of each: a case with no third result, or a set that was not asked (D702)."""
    out, rows, cases, limits = [], rows or {}, cases or {}, limits or {}
    for f in sorted(set(corpus) | set(vecs) | set(probes), key=lambda f: (f[0].split()[-1], f[0], f[1], f[2])):
        read = {b: standing.get(b, {}) for b in probes.get(f, ())}
        some = sorted(b for b, ps in read.items() if ps and b in PART and not PART[b][1](f))
        held = [b for b, ps in read.items() if ps and b not in some]
        nrows = "%d%s" % (sum(rows[b].get(fn, 0) for b in held if b in rows for fn in probes[f][b]), "+" if any(b not in rows for b in held) else "") if held else "0"
        who = sorted({H.vendor(p) for b in held for p in read[b]})
        did, was = [cases.get(v, (0, False, False)) for v in vecs.get(f, ())], {limits.get(b, "") for b in held}
        word = ([("cases" if any(r for _n, _w, r in did) else "stops") + "*" * (not all(w for _n, w, _r in did))] if any(n for n, _w, _r in did) else []) + (["rows" + "*" * ("" in was)] if "rows" in was else []) + ["mask" + "*" * ("" in was and "rows" not in was)] * ("mask" in was)
        out.append((f[0], f[1], EVEX if f[2] else OTHER, corpus.get(f, 0), tier_of(tab, f[0], f[2], f[1], "stops" in word), len(vecs.get(f, ())),
                    " ".join(sorted(map(short, held)) + [short(b) + "*" for b in some]), nrows, "+".join(who), sum(n for n, _w, _r in did), "+".join(word)))
    return out


def kind(ln):
    """What the line stands on."""
    return {(1, 1): "both", (1, 0): "x86isa alone", (0, 1): "processors alone", (0, 0): "nothing"}[bool(ln[5]), bool(ln[8])]


def tsv(ls):
    return HEAD + "\n" + "".join("\t".join(str(x) if x != "" else "-" for x in ln) + "\n" for ln in ls)


def name(ln):
    return "`%s`%s" % (ln[0], " `%s`" % ln[1] if ln[1] else " (no operand)")


def short(b):
    """A set's name as the table has it."""
    return b[:-6] if b.endswith("_probe") else b


def whence(sets, by_hand):
    """The paragraph that leads from a set's name in the table to its rows (row 547): the rule that most file names follow, and each set that does not."""
    own = [b for b, d in sets.items() if d["gen"] == "mk_%s_rows.py" % short(b)]
    odd = {b: d["gen"] for b, d in sets.items() if d["gen"] and b not in own}
    c = [b for b, d in sets.items() if not d["gen"]]
    lost = [b for b in c if short(b) + "_probe.c" not in by_hand.get(b, ())]
    made = {b: h for b in c for h in by_hand.get(b, ()) if h.endswith("_rows.h")}
    if lost:
        raise SystemExit("⛔ evidence_table REFUSES: no file is known for the rows of %s" % ", ".join(sorted(lost)))
    return ("The rows of a set `x` are written by `hwprobe/mk_x_rows.py`, whose first lines say what they ask: so for %d of the %d sets of `hwprobe.yml`." % (len(own), len(sets))
            + (" By another file: %s." % ", ".join("`%s` (`%s`)" % (short(b), g) for b, g in sorted(odd.items())) if odd else "")
            + (" By hand in C, in `hwprobe/x_probe.c`: %s." % ", ".join("`%s`" % short(b) for b in sorted(c) if b not in made) if set(c) - set(made) else "")
            + (" In C too, with the rows in a header that a program wrote (its first line says from what): %s." % ", ".join("`%s` (`hwprobe/%s`)" % (short(b), h) for b, h in sorted(made.items())) if made else ""))


def page(ls, nsets, nproc, refused=0, where=""):
    """docs/EVIDENCE.md. Every number is counted here from the lines."""
    kinds = ["both", "x86isa alone", "processors alone", "nothing"]
    n = collections.Counter((kind(x), x[2]) for x in ls)
    inst = collections.Counter()
    for x in ls:
        inst[kind(x)] += x[3]
    seen = [x for x in ls if x[3]]
    tot = lambda k: sum(n[k, e] for e in (OTHER, EVEX))
    none = [x for x in ls if kind(x) == "nothing"]
    one = [x for x in ls if x[8] and "+" not in x[8]]
    seldom = [x for x in ls if kind(x) == "processors alone" and "+" not in x[7]]
    bare = [x for x in ls if x[4] == ""]
    untold = [x for x in ls if x[5] and not x[9]]
    part = [x for x in ls if {"cases*", "stops*"} & set(x[10].split("+"))]
    still = collections.Counter(kind(x) for x in ls if x[10] in ("", "mask", "mask*"))
    halts = [x for x in ls if "stops" in x[10].split("+")]
    alone = [x for x in ls if x[10] in ("mask", "mask*")]
    line = {x[:3]: x for x in ls}
    twin = lambda x: line.get((x[0], re.sub(r"\{%k\d?\}|\{z\}", "", x[1]), x[2]))
    lone = [x for x in alone if not (twin(x) and "rows" in twin(x)[10].split("+"))]
    b = ["# What holds the rule of each instruction form", "",
         "*Written by `scripts/evidence_table.py` (D691). Do not edit. The lines are in [EVIDENCE.tsv](EVIDENCE.tsv).*", "",
         "A person who asks why one rule of this model should be believed finds its line in the table: the instruction, the shape of its operands (AT&T order), and",
         "its encoding. The model has one rule for a VEX instruction and another for the EVEX one of the same name, so they have a line each.", "",
         "| column | what it says | what it does not say |", "|---|---|---|",
         "| `instances` | how often the nine user-space programs of the census corpus hold the form; 0 is a form that none of them holds | that a rare form is right; that no program has a form with a 0: the corpus has a kernel too, counted by name and not by form, so it is not in this column (`sti` is there alone) |",
         "| `tier` | how much of the result the MODEL computes (COVERAGE.md): `T-exact`, every bit of it and of the flags; `T-frame`, some bits are drawn, for the manual leaves them undefined; `T-bound`, the manual gives a bound and no value; `-`, no row of that table names this form | that a theorem states it (README.md counts the forms for which one does), or that the rule is the processor's. A masked form has `-` where its row says `unmasked`: `d612_masked_is_a_select` says that a masked step is a select of the unmasked one, where no flag is due and the step does not halt |",
         "| `vectors` | the test vectors of this form on which the model was run beside ACL2 x86isa | that the manual was read twice: x86isa is one more model |",
         "| `sets` | the sets of `hwprobe` that run this form, where a processor has read their rows as they stand today | every value: the rows are chosen |",
         "| | a set with a `*` read a part of the rule alone: %s | the result |" % "; ".join("`%s*`, %s%s" % (b[:-6], w, " (%s)" % why if why else "") for b, (w, _all, why) in sorted(PART.items())),
         "| `rows` | how many rows of those sets run this form: one state and the wanted result each; `+` where a set beside them keeps its rows in C, uncounted | that the rows differ in what matters |",
         "| `vendors` | who made the processors that read them (READINGS.tsv has the processor, the run and the date) | what another processor does |",
         "| `third` | the cases of those vectors whose result was computed a third time, by rules written from the manual (THIRD.tsv, D674 and D675), with one known exception: after the last iteration of a repeated string instruction RIP is where x86isa has it and not where the manual has it, in 60 cases of 24 vectors (D46); the model's record and x86isa's both agreed with it, or x86isa was computed to differ. A case that stops is one of them, where the rules say that it stops | that each case was: see the `*` below; that the manual was read by another person |",
         "| `limits` | where each limit of the rule (a last count, a bound, a tie) was moved by a step to see whether a test fails: `cases`, the rules of the third computation over the vectors' cases (D681, D683); `rows`, the rules that make the set's rows (for the first set, those of the third computation), over the rows (LIMITS.tsv names the notes) | that a test saw every move: the others were read by a person, and a second reader found gaps among them (D689); and where a row file takes a rule from another one, some of its limits are held by that file's rows and not by these, where the model has one function under both (D704, which names the four conversions of which that was not so) |",
         "| | `mask`: the merge under a mask alone was moved, for the set compares a masked run with the same run unmasked | the limits of the instruction's own rule |",
         "| | `stops`: every case of the form's vectors stops, and that was computed; no case has a result | that a result was asked: for a form that can run, none was |",
         "| | a word with a `*` is so of some and not of each: a case of the form's vectors has no third result, or a set beside was not asked | which: THIRD.tsv and LIMITS.tsv say it |", "",
         "A set is said for a form if one of its rows runs it, on a processor that read every row of the set."
         + (" %d functions more hold bytes that are no instruction, which each processor refused; they are no form and have no line." % refused if refused else ""),
         *([where] if where else []),
         "A processor's answer says that the rows are right, and not that the model gives them. What holds the model to the rows is in [TRUSTBASE.md](../TRUSTBASE.md), with the sets that stand there as not pinned.",
         "**Not in this table yet:** a comparison with a second model of the instruction set (D692).", "",
         "## The counts", "", "%s lines, %s of them forms that the nine user-space programs hold. %d sets, read by %d different processors." % (f"{len(ls):,}", f"{len(seen):,}", nsets, nproc), "",
         "| the form stands on | lines | VEX or legacy | EVEX | instances in user space |", "|---|---:|---:|---:|---:|"]
    for k in kinds:
        b.append("| %s | %s | %s | %s | %s |" % ({"both": "x86isa and processors", "nothing": "**nothing of these**"}.get(k, k), *(f"{x:,}" for x in (tot(k), n[k, OTHER], n[k, EVEX], inst[k]))))
    b += ["", "**One of the two alone** holds %s of %s lines. For the processors' share that is no choice: x86isa refuses those instructions." % (f"{tot('x86isa alone') + tot('processors alone'):,}", f"{len(ls):,}"), "",
          "## Forms that nothing here holds", "", "The model covers each. No vector runs it, and no set that a processor has read as it stands today.", "", *(["- %s, %s, %s in user space" % (name(x), x[2], f"{x[3]:,}") for x in none] or ["None."]), "",
          "## Forms that one vendor's processors have read", "", *(["- %s, %s: %s" % (name(x), x[2], x[8]) for x in one] or ["None: each form that a processor has read was read by an Intel and by an AMD one."]), "",
          "## How often a form that stands on processors alone was asked", "", "| rows | lines | lines in user space |", "|---:|---:|---:|",
          *("| %s | %s | %s |" % (w, f"{sum(a <= int(x[7]) <= z for x in seldom):,}", f"{sum(a <= int(x[7]) <= z and x[3] > 0 for x in seldom):,}") for w, a, z in (("1", 1, 1), ("2 to 5", 2, 5), ("6 to 20", 6, 20), ("more", 21, 10 ** 9))), "",
          "%d lines more are held by a set whose rows are written in C." % sum(kind(x) == "processors alone" and "+" in x[7] for x in ls),
          "A row asks one state. A form with few rows shares its rule with others in most cases (another length, another register): the table can not show that, and the count does not say it.", "",
          "## Forms that x86isa was asked, and that were not computed a third time", "", *(["- %s, %s, %s in user space" % (name(x), x[2], f"{x[3]:,}") for x in untold] or ["None."]), "",
          "%d forms more have vectors of which some cases were computed a third time and some were not:" % len(part), "", *(["- %s, %s, %s cases computed, %s in user space" % (name(x), x[2], f"{x[9]:,}", f"{x[3]:,}") for x in part] or ["None."]), "",
          "## Forms whose every case stops", "", "That it stops was computed a third time. For INT3, UD2 and a LOCK that the instruction refuses, that is the whole rule; a form that can run has had no result asked of its vectors.", "",
          *(["- %s, %s, %s in user space" % (name(x), x[2], f"{x[3]:,}") for x in halts] or ["None."]), "",
          "## Forms whose limits nobody moved", "", "%s lines: %s." % (f"{sum(still.values()):,}", ", ".join("%s that stand on %s" % (f"{still[k]:,}", k) for k in kinds if still[k]) or "none"),
          "Their rows are written by hand in C, or by a file whose rows want no value (LIMITS.tsv says which), or their vectors stand under \"Forms that x86isa was asked, and that were not computed a third time\", or nothing holds them."
          + (" %s of them say `mask`: how the result is merged was moved, and not how it is made. For %s of these the same form without the mask has a line that says `rows`, so what "
             "is merged is asked there; %s." % (f"{len(alone):,}", f"{len(alone) - len(lone):,}", "not so for " + ", ".join(map(name, lone)) if lone else "there is no other") if alone else ""), "",
          "## Forms with no tier in COVERAGE.md", "", "%s lines, %s of them EVEX: COVERAGE.md lists most EVEX instructions by name and gives them no tier, and of the others it says `unmasked` and seldom names a modifier." % (f"{len(bare):,}", f"{sum(x[2] == EVEX for x in bare):,}"), "",
          "Not EVEX, and in user space: its row there does not list these operands, or it has none.", "", *(["- %s, %s in user space" % (name(x), f"{x[3]:,}") for x in bare if x[2] != EVEX and x[3]] or ["None."]), ""]
    return "\n".join(b)


def derive(said=None):
    """The text of the two files. `said`, a dict, is given what each place of READ says of numbers of rows, for the generators have run here."""
    data = json.load(open(F.DOC + ".json", encoding="utf-8"))
    vs, ps, dead = {}, {}, set()
    vecs = F.vectors()
    F.vector_forms(vecs, vs)
    texts = F.probe_texts()
    F.probe_forms(texts, glob.glob(os.path.join(ROOT, "hwprobe", "*_ops.S")) + [os.path.join(ROOT, "hwprobe", "mxcsr_main.S")], ps, dead)
    if said is not None:
        gens = {g: out for g, rc, out in texts if rc == 0 and g.startswith("mk_")}
        heads = {g: (open(os.path.join(ROOT, "hwprobe", g.split()[0]), encoding="utf-8").read().split('"""') + [""])[1] for g in gens}
        counts = {g: len(rows_in(out)) for g, out in gens.items()}
        read = lambda *p: open(os.path.join(ROOT, *p), encoding="utf-8").read()
        said["TRUSTBASE.md"] = said_of(read("TRUSTBASE.md"), heads, counts)
        pins = {os.path.basename(p): below(read(p)) for p in sorted(glob.glob(os.path.join(ROOT, "Tests", "Anchors*.lean")))}
        said["Tests/Anchors*.lean"] = sum(n for n, _ in pins.values()), ["%s: %s" % (p, b) for p, (_n, bad) in pins.items() for b in bad]
        said["hwprobe/README.md"] = named(read("hwprobe", "README.md"), counts)
    sets, rows = H.today_rows({g: out.encode("utf-8") for g, rc, out in texts if rc == 0 and out})
    at, lost = placed(ps, sets)
    if lost:
        raise SystemExit("⛔ evidence_table REFUSES: no set of hwprobe.yml has the rows of %s" % ", ".join(lost))
    st = H.standing(H.load(), rows)
    cov = open(os.path.join(ROOT, "docs", "COVERAGE.md"), encoding="utf-8").read()
    tab, odd = table(cov)
    per = {}
    for g, rc, out in texts:
        b = next((b for b, d in sets.items() if d["gen"] == g), None)
        if b and rc == 0:
            per[b], left = asked(g, out, {fn for d in at.values() for fn in d.get(b, ())} if sets[b]["asm"] else ())
            odd += ["%s: %d rows of no function" % (g, left)] if left or not per[b] else []
    cs = {b: "".join(open(os.path.join(ROOT, "hwprobe", x), encoding="utf-8").read() for x in H.BY_HAND.get(b, ())) for b in sets if b not in per}
    cs = {b: compiled(c) for b, c in cs.items()}
    at, _gone = run_by(at, per, cs)
    have = {(b, fn) for d in at.values() for b, fns in d.items() for fn in fns}
    none = {(b, fn) for b, d in sets.items() for src, fn in dead if src in [d["gen"], *d["asm"], *H.BY_HAND.get(b, ())]}
    odd += ["%s: a row runs `%s`, and no form is read from it" % (b, fn) for b, d in sorted(per.items()) for fn, n in sorted(d.items()) if n and (b, fn) not in have | none and fn != "ctrl"]     # mk_mmxmov_rows.py's `ctrl` is its rows with no instruction
    odd += ["%s: no form is read from it" % b for b in sorted(set(sets) - {b for d in at.values() for b in d})]
    if odd:
        raise SystemExit("⛔ evidence_table REFUSES: %s" % "; ".join(odd))
    done = third(open(THIRD, encoding="utf-8").read(), [n for n, _ in vecs], newest_record())
    notes = moved(open(LIMITS, encoding="utf-8").read(), {d["gen"].split()[0] for d in sets.values() if d["gen"]})
    limits = {b: notes[d["gen"].split()[0]] for b, d in sets.items() if d["gen"]}
    if unlike(limits):
        raise SystemExit("⛔ evidence_table REFUSES: %s: hwprobe/LIMITS.tsv and PART do not agree whether the set compares a processor with itself" % ", ".join(unlike(limits)))
    ls = lines(corpus_forms(data, tab), vs, at, st, tab, per, done, limits)
    if len(ls) < 1000 or sum(x[5] for x in ls) != len(vecs):
        raise SystemExit("⛔ evidence_table REFUSES: %d lines, %d of %d vectors placed" % (len(ls), sum(x[5] for x in ls), len(vecs)))
    return tsv(ls), page(ls, sum(1 for p in st.values() if p), len({x for p in st.values() for x in p}), sum((b, fn) in none - have for b, d in per.items() for fn, n in d.items() if n), whence(sets, H.BY_HAND))


def main(argv):
    P.utf8_stdio()
    P.strict_flags(__file__, argv)
    if argv == ["--selftest"]:
        return selftest()
    if argv[:1] == ["--third"] and len(argv) == 6:
        read = lambda p: open(p, encoding="utf-8").read()
        open(THIRD, "w", encoding="utf-8").write(write_third({"int": read(argv[1]), "sse": read(argv[2])}, read(argv[3]), argv[4], argv[5], newest_record()))
        print("wrote docs/THIRD.tsv")
        return 0
    if argv not in (["--write"], ["--check"]):
        print(__doc__)
        return 2
    red, said = 0, {}
    for path, want in zip((TSV, MD), derive(said)):
        rel = os.path.relpath(path, ROOT)
        if argv == ["--write"]:
            open(path, "w", encoding="utf-8").write(want)
            print("wrote", rel)
        elif not os.path.isfile(path) or open(path, encoding="utf-8").read() != want:
            print("⛔ evidence_table: %s is not what this writes. Write it again: evidence_table.py --write" % rel)
            red = 1
    for b in behind(said, READ):
        print("⛔ evidence_table: %s." % b)
        red = 1
    if argv == ["--check"] and not red:
        print("evidence_table: CLEAN — docs/EVIDENCE.tsv and docs/EVIDENCE.md are what the vectors, the probes and hwprobe/READINGS.tsv derive; the numbers of rows are what is there: %s" % ", ".join("%d in %s" % (n, p) for p, (n, _) in said.items()))
    return red


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and bool(c)

    def refuses(f, needle):
        try:
            f()
        except SystemExit as e:
            return needle in str(e)
        return False
    row = lambda nm, txt, tr="T-exact": f"| `{nm}` | {txt} | {tr} | hand | - | Vol |\n"
    tab = tiers(row("add", "r,r · r,imm · m,r — all of b/w/l/q") + row("vrcp14pd", "z,z — EVEX.512 only", "T-bound") + row("vpaddd", "x,x,x · x,x,m — VEX.128 and VEX.256") + "| `vpaddd` | z,z,z · z,z,m — EVEX.128/256/512, unmasked | T-frame | hand | - | Vol |\n| not a row | T-exact |\n"
                + row("lea", "r, m") + row("mov", "r,r · m,r — all") + row("movq", "x,r · x,x · x,m · m,x — out of XMM") + row("shl", "r · m(rmw) — one/imm8/cl, b/w/l/q", "T-frame"))
    say([tier_of(tab, "vpaddd", e, s) for e, s in ((False, "x,x,x"), (True, "z,z,z"))] == ["T-exact", "T-frame"] and [tier_of(tab, "vrcp14pd", e, "z,z") for e in (False, True)] == ["", "T-bound"],
        "a tier is its own encoding's")
    say([tier_of(tab, m, False, "r64,r64") for m in ("addq", "lock addq", "nosuch")] == ["T-exact", "T-exact", ""], "an AT&T name and a locked one are found by the census's own mapping, and an unknown name has no tier")
    t2 = tiers(row("cvtsi2ssq", "x,r", "T-frame") + row("cvtsi2ssl", "x,r") + row("vcvtpd2ps", "x,m"))
    say([tier_of(t2, "cvtsi2ss", False, s) for s in ("r32,x", "r64,x", "x,x")] == ["T-exact", "T-frame", ""] and tier_of(t2, "vcvtpd2psx", False, "m,x") == "T-exact", "a size that objdump leaves out is the register's, and one that it adds is taken off")
    # Row 515: the tier is of the FORM. Each plant had the tier of another form while the name alone was asked.
    say([tier_of(tab, "vpaddd", True, s) for s in ("m,z,z", "z,z,z{%k}", "z,z,z{%k}{z}", "m{1to16},z,z", "{rn-sae},z,z,z", "{sae},z,z,z")] == ["T-frame"] + [""] * 5, "plant: a mask, a broadcast, a rounding and a `{sae}` that the row does not name have none of its tier")
    t3 = tiers(row("vany", "z,z,z · z,z,m — EVEX.512, under {k1}, at {1to16}, {er} and {sae}"))
    say([tier_of(t3, "vany", True, s) for s in ("z,z,z{%k}", "m{1to16},z,z", "{rn-sae},z,z,z", "{sae},z,z,z")] == ["T-exact"] * 4, "and have it where the row names them")
    t4 = tiers(row("vpbroadcastd", "x,x · x,m — VEX.128 and VEX.256 · the GPR source is EVEX-only and not modelled"))
    say([tier_of(t4, "vpbroadcastd", e, s) for e, s in ((True, "x,x"), (True, "r32,x"), (False, "x,x"), (False, "m,y"))] == ["", "", "T-exact", "T-exact"], "plant: the word EVEX in a VEX row does not make it an EVEX row; and VEX.256 means the YMM forms too")
    say([tier_of(tiers(h + row("vpxor", "x,x,x — VEX.128: the legacy function")), "vpxor", False, "y,y,y") for h in ("", "## VEX.128 register twins, tested\nEach is tested at VEX.256.\n", "## Another table\nVEX.256.\n")] == ["", "T-exact", ""],
        "plant: a row of VEX.128 alone says nothing of YMM, but where the head of the twins' table does")
    say([tier_of(tab, "lock " + m, False, s, stops) for m, s, stops in (("leaq", "m,r64", True), ("addq", "r64,m", True), ("addq", "r64,m", False))] == ["", "", "T-exact"] and [tier_of(tab, "leaq", False, "m,r64", s) for s in (False, True)] == ["T-exact"] * 2,
        "plant: a locked line that always stops has no tier; one that runs has the row's, and so has a line without a lock that stops")
    say([tier_of(tab, "movl", False, s) for s in ("r32,m", "i,m", "m,r32")] == ["T-exact", "", ""], "plant: a form that the row does not list has none, whatever its name (MOV of an immediate to memory)")
    say([tier_of(tab, "movq", False, s) for s in ("r64,r64", "x,x", "r64,x", "x,r64")] == ["T-exact", "T-exact", "T-exact", ""] and tier_of(tiers(row("movq", "x,x") + row("mov", "r,r", "T-frame")), "movq", False, "r64,r64") == "T-frame",
        "`movq` between general registers is MOV's row, and one direction of the vector one does not give the other")
    say([forms_of(x) for x in ("no operands — #UD", "none — every tag", "— — AL := a byte", "r · m(rmw) — one/imm8/cl, b/w/l/q", "m,acc — b/w/l/q", "x,x — two rounds, from XMM0's low quadword (an implicit operand)", "call it a day", "x,foo — a word")]
        == [{""}, {""}, {""}, {"r", "m", "r,i", "r,r", "m,i", "m,r"}, {"m,r", "r,m"}, {"x,x", "x,x,x"}, set(), set()], "the forms of a row are read from every piece that begins with operands, and a sentence is none")
    # Row 524: seven changes to `names_form` and `tier_of` moved real lines and no arm (gemini and its reader, line 285), and an eighth would move a line that a row may bring.
    t5 = tiers(row("call", "rel32 · r/m64") + row("vcvtsi2ssl", "x,x,r") + row("vcvtsi2ssq", "x,x,r", "T-frame") + row("vcvtpd2ps", "x,x · x,m — VEX.128 and VEX.256") + row("vwide", "x,x — EVEX.128, the function of VEX.256"))
    say([tier_of(t5, "callq", False, s) for s in ("*r64", "*m", "rel", "i")] == ["T-exact"] * 3 + [""], "the star of an indirect call is no part of its operand, and a displacement is `rel` and no register")
    say([tier_of(tiers(row("jz", "rel8 · rel32") + row("mulq", "r/m64")), m, False, "rel") for m in ("jz", "mulq")] == ["T-exact", ""], "a displacement is no register where the row has the one and not the other")
    say([tier_of(tab, m, False, s) for m, s in (("addb", "r8,r8"), ("addb", "h8,r8"), ("addw", "r16,r16"), ("addl", "r32,r32"), ("addb", "r8,m"))] == ["T-exact"] * 5, "a register of each width is a register, the high bytes too")
    say([tier_of(t5, "vcvtsi2ss", False, s) for s in ("r32,x,x", "r64,x,x")] == ["T-exact", "T-frame"], "the size of a conversion with three operands is that of the first, which is the register")
    say([tier_of(t5, m, False, "m,x") for m in ("vcvtpd2psx", "vcvtpd2psy", "vcvtpd2psz")] == ["T-exact", "T-exact", ""], "each of the two letters that objdump adds is taken off, and no other")
    say([tier_of(tab, "vpaddd", True, "{r%s-sae},z,z,z" % r) for r in "nduz"] == [""] * 4 and [tier_of(t3, "vany", True, "{r%s-sae},z,z,z" % r) for r in "nduz"] == ["T-exact"] * 4, "plant: each of the four roundings must be named, not the first alone")
    say([tier_of(t5, "vwide", True, s) for s in ("x,x", "y,y")] == ["T-exact", ""], "plant: VEX.256 in an EVEX row does not bring the YMM forms")
    bad = {"m,r is not modelled": "r,r — l/q · m,r is not modelled", "m,r (not modelled)": "r,r · m,r (not modelled) — l/q", "m,r refused at b": "r,r · m,r refused at b", "unmasked (no {k1})": "z,z,z — EVEX.512, unmasked (no {k1})",
           "at no {1to16}": "z,z,z — EVEX.512; at no {1to16}", "{er} is absent": "z,z,z — EVEX.512; {er} is absent", "without {sae}": "z,z,z — EVEX.512, without {sae}", "not VEX.256": "x,x — VEX.128 · not VEX.256",
           "VEX.256 (not modelled)": "x,x — VEX.128 and VEX.256 (not modelled)", "NOT DEST; m,r never": "r,r — SRC AND NOT DEST · m,r never",
           "m,r cannot": "r,r · m,r cannot be locked", "m,r in none": "r,r · m,r in none of the sizes", "m,r in neither": "r,r · m,r in neither size", "m,r except": "r,r · m,r except at b", "nor {sae}": "z,z,z — EVEX.512; {er} nor {sae}",
           "m,r NOT": "r,r · m,r NOT modelled", "m,r — not": "r,r · m,r — not modelled", "m,r — is refused": "r,r · m,r — is refused at b", "VEX.256 — not": "x,x — VEX.128 and VEX.256 — not modelled", "{sae} — it is": "z,z,z — EVEX.512, {er} and {sae} — it is refused",
           "x,m behind a phrase": "r,r — l/q · no alignment rule; x,m is not modelled", "behind `no alignment rule,`": "r,r · m,r — no alignment rule, not modelled", "and not": "r,r · m,r — no alignment rule and not modelled",
           "behind `no alignment rule;`": "r,r · m,r — no alignment rule; not modelled", "behind `no alignment rule.`": "r,r · m,r — no alignment rule. Not modelled", "behind `no alignment rule:`": "r,r · m,r — no alignment rule: not modelled", "behind `no alignment rule (`": "r,r · m,r — no alignment rule (not modelled)", "behind an excuse and a `;`": "r,r · m,r — x86isa does not check it ; it is not modelled",
           "an excuse in its own clause": "r,r · x,r has no alignment rule, r,x is not modelled"}
    say([k for k, x in bad.items() if not refuses(lambda: tiers(row("vbad", x)), "the row of `vbad` in COVERAGE.md has a tier and denies a form")] == [], "plant: a row that names a form, a modifier or VEX.256 to deny it is refused by name (%d sentences)" % len(bad))
    say([x for x in _ELSE if denied("r,r %s · VEX.256 %s" % (x, x))] == [] and denied("r,r — l/q · the GPR source is not modelled; not the legacy one") == [], "each phrase that denies something else is let through, and so is a denial in a piece that names none of the three")
    say([x for x in ("x,x — VEX.128 and VEX.256; XMM0 is not read", "r,r — the high half is not read", "r,r — l/q, and the GPR source is not read", "x,x — VEX.128 and VEX.256 (the same function per lane): four words — no saturation", "x,m — (NOT DEST) AND SRC", "no operands — #UD", "none — every tag") if denied(x)] == [], "a denial behind a `;`, or later in the piece behind a dash, is not of the form")
    say(refuses(lambda: tiers(row("vbad", "r,r · m,r is not modelled")), "Take the form, the modifier or VEX.256 out of the row's list"), "the refusal does not advise to say it in another piece, which would leave the form its tier")
    say([x for x in ("; (", ", (", "[", ": [(") if not denied("r,r — no alignment rule%snot modelled)" % x)] == [], "a denial that opens behind an excuse and more than one stop or bracket is seen (D786)")
    excused = [row("vone", "r,r %s" % x) for x in _ELSE]
    said = ["no row of COVERAGE.md needs %r any more: take it out of _ELSE" % x for x in _ELSE]
    say(idle("".join(excused)) == [] and [idle("".join(excused[:k] + excused[k + 1:])) for k in range(len(_ELSE))] == [[x] for x in said], "a phrase that excuses nothing is named, each of them")
    say(idle("".join(excused[1:]) + row("vone", "r,r %s · %s" % (_ELSE[1], _ELSE[0])) + _ELSE[0]) == said[:1], "plant: a phrase that stands in a row or on the page, and excuses nothing there, is named")
    say(table("".join(excused[1:])) == (tiers("".join(excused[1:])), said[:1]) and len(table("")[1]) == len(_ELSE), "the tiers and the idle phrases come together")
    data = {"rows": [["addq", "r64,r64", "-", {"a": 3, "b": 1}], ["addq", "r64,r64", "m", {"a": 2}]], "referees": [["silicon-vex", "vpaddd", "m,x,x", {"a": 5}], ["silicon-evex", "vpaddd", "m,x,x", {"a": 7}],
                                                                                                                ["silicon-evex", "kmovw", "r32,k", {"a": 1}], ["bound", "vrcp14pd", "z,z", {"a": 2}]]}
    c = corpus_forms(data, tab)
    say(c == {("addq", "r64,r64", False): 6, ("vpaddd", "m,x,x", False): 5, ("vpaddd", "m,x,x", True): 7, ("kmovw", "r32,k", False): 1, ("vrcp14pd", "z,z", True): 2},
        "instances are summed over addresses and columns; VEX and EVEX are two lines; an opmask instruction is VEX; the bounded class asks COVERAGE.md")
    say(refuses(lambda: corpus_forms({"rows": [], "referees": [["silicon-vex", "vpaddd", "z,z,z", {"a": 1}]]}, tab), "vpaddd") and refuses(lambda: corpus_forms({"rows": [["addq", "x,x{%k}", "-", {"a": 1}]], "referees": []}, tab), "addq"),
        "a ZMM register or a mask on a line that is not EVEX is refused")
    # the join, from bytes: one VEX and one EVEX vpaddd of the same shape, and a vector
    ps, vs = {}, {}
    F.probe_forms([("mk_a_rows.py", 0, '  {"v", v_at, 4, {0xc5, 0xf1, 0xfe, 0x03}},\n'), ("mk_b_rows.py --set-b", 0, '  {"e", e_at, 6, {0x62, 0xf1, 0x75, 0x08, 0xfe, 0x03}},\n')], [], ps)
    say(ps == {("vpaddd", "m,x,x", False): {("mk_a_rows.py", "v")}, ("vpaddd", "m,x,x", True): {("mk_b_rows.py --set-b", "e")}}, "a probe's encoding is read from its bytes (%s)" % sorted(ps))
    F.vector_forms([("one", "4801c3"), ("two", "4801c3"), ("three", "f0480103")], vs)
    say(vs == {("addq", "r64,r64", False): {"one", "two"}, ("lock addq", "r64,m", False): {"three"}}, "two vectors of one form are two, and a locked one is another form (%s)" % vs)
    sets = {"a_probe": {"gen": "mk_a_rows.py", "asm": ["a_ops.S"], "steps": ["x"]}, "b_probe": {"gen": "mk_b_rows.py --set-b", "asm": ["a_ops.S"], "steps": ["x"]}}
    at, lost = placed({**ps, ("q", "", False): {("a_ops.S", "w")}}, sets)
    say(at["vpaddd", "m,x,x", True] == {"b_probe": {"e"}} and at["q", "", False] == {"a_probe": {"w"}, "b_probe": {"w"}} and not lost, "a generator is its set, and a shared .S file is each of its sets")
    two = {("vaes", "x,x,x", False): {"a_probe": {"e_vaes"}, "b_probe": {"e_vaes"}}, ("vclmul", "i,y,y,y", False): {"a_probe": {"e_cl_00", "e_cl_01"}, "b_probe": {"e_cl_00", "e_cl_01"}}, ("movaps", "m,x", False): {"c_probe": {"x_movaps_u"}}, ("plant", "", False): {"c_probe": {"x_bad"}}}
    say(run_by(two, {"a_probe": {"e_vaes": 3}, "b_probe": {"e_cl_01": 2, "e_cl_00": 0}}, {"c_probe": "  {F(movaps, 1)},"}) == ({("vaes", "x,x,x", False): {"a_probe": {"e_vaes"}}, ("vclmul", "i,y,y,y", False): {"b_probe": {"e_cl_01"}}, ("movaps", "m,x", False): {"c_probe": {"x_movaps_u"}}, ("plant", "", False): {}}, 3),
        "two sets built with one .S file have each its own rows' functions, and a function that nothing asks is no set's")
    C = "extern void x_a(void), x_b(void); DECL(c) DECLR(d)\n/* x_e\n runs */ // x_f\n#ifdef PLANT_OP\n  R(g)\n#else\n  R(h)\n#endif\n#if defined(PLANT_X)\nR(i)\n#elif defined(PLANT_Y)\nR(j)\n#else\nR(k)\n#endif\n#ifndef PLANT\nR(l)\n#else\nR(m)\n#endif\n#ifdef __APPLE__\nR(n)\n#else\nR(o)\n#endif\n#if !defined(PLANT)\nR(p)\n#else\nR(q)\n#endif\n#ifndef PLANT_Z\nR(r)\n#elif defined(PLANT_W)\nR(s)\n#else\nR(t)\n#endif\nR(a)\n"
    say(re.findall(r"R\((\w)\)|x_(\w)", compiled(C)) == [(x, "") for x in "hklnopra"] and "DECL" not in compiled(C), "in a probe written by hand a comment, a declaration and the branch of a plant name no row")
    say(placed({("q", "", False): {("new_ops.S", "w")}}, sets)[1] == ["new_ops.S"], "a source that is no set's is named, not passed over")
    say(placed({f: {("mmx87_probe.c", "emms")} for f in [("emms", "", False)]}, {"mmx87_probe": {"gen": None, "asm": [], "steps": ["x"]}})[0] == {("emms", "", False): {"mmx87_probe": {"emms"}}}, "a probe written by hand in C is its own set")
    amd, intel, v = "AMD EPYC 1", "Intel(R) 2", ("1", "a" * 12, "2026-12-23")
    say(run_by({("pause", "", False): {"h": {"x_plant_pause"}}, ("ud2", "", False): {"h": {"x_count_u"}}, ("addps", "m,x", False): {"h": {"x_addps_u"}}}, {}, {"h": compiled("#ifdef PLANT\nR(plant_pause)\n#endif\nint count = 0;\nF(addps, 1)\n")})
        == ({("pause", "", False): {}, ("ud2", "", False): {}, ("addps", "m,x", False): {"h": {"x_addps_u"}}}, 2), "a plant's function, and a stem that is a word of the C, are no row's; the stem in a row's macro is")
    own = {x[:2]: x for x in lines({}, {}, {("vaddps", s, True): {"evexkw_probe": {"e"}, "evexlo_probe": {"e"}, **({"b_probe": {"e"}} if s == "z,z,z" else {})} for s in ("z,z,z", "z,z,z{%k}{z}")},
                                    {p: {amd: v} for p in ("evexkw_probe", "evexlo_probe", "b_probe")}, tab, {p: {"e": 1} for p in ("evexkw_probe", "evexlo_probe", "b_probe")}, {},
                                    {"evexkw_probe": "mask", "evexlo_probe": "none", "b_probe": "rows"})}
    say([own["vaddps", s][6:8] + own["vaddps", s][10:] for s in ("z,z,z", "z,z,z{%k}{z}")] == [("b evexkw* evexlo*", "1", "rows"), ("evexkw evexlo*", "1", "mask")], "a run beside the processor's own is a part of the unmasked form's rule, and the masked form's down to its twin")
    say([unlike(x) for x in ({"evexkp_probe": "mask", "evexlo_probe": "none", "b_probe": "rows", "c_probe": ""}, {"b_probe": "mask"}, {"evexkp_probe": "rows"})] == [[], ["b_probe"], ["evexkp_probe"]],
        "a set that compares a processor with itself is starred: LIMITS.tsv and PART agree, or the page is refused")
    twins = page(list(own.values()), 2, 2)
    say("For 1 of these the same form without the mask has a line that says `rows`" in twins and "there is no other" in twins and "not so for `vaddps` `z,z,z{%k}{z}`" in page([own["vaddps", "z,z,z{%k}{z}"]], 2, 2)
        and "not so for `vaddps`" in page([own["vaddps", "z,z,z{%k}{z}"], (*own["vaddps", "z,z,z"][:10], "")], 2, 2), "the page asks each line that says `mask` alone for its twin, and names those that have none")
    full = {"a_probe": {amd: v, intel: v}, "b_probe": {amd: v}}
    per = {"a_probe": {"v": 7, "w": 2}, "b_probe": {"e": 1}}
    ls = lines(c, vs, at, full, tab, per, {"one": (91, True, True), "three": (0, False, False)}, {"b_probe": "rows"})
    by = {(x[0], x[1], x[2]): x for x in ls}
    say(by["vpaddd", "m,x,x", OTHER][6:] == ("a", "7", "AMD+Intel", 0, "") and by["vpaddd", "m,x,x", EVEX][6:] == ("b", "1", "AMD", 0, "rows")
        and by["addq", "r64,r64", OTHER][9:] == (91, "cases*") and by["lock addq", "r64,m", OTHER][9:] == (0, "") and by["addq", "r64,r64", OTHER][5] == 2 and by["lock addq", "r64,m", OTHER][3] == 0, "each column reaches its own line")
    say([kind(by[k]) for k in (("addq", "r64,r64", OTHER), ("vpaddd", "m,x,x", EVEX), ("kmovw", "r32,k", OTHER))] == ["x86isa alone", "processors alone", "nothing"], "what a line stands on")
    gone = {(x[0], x[1], x[2]): x for x in lines(c, vs, at, {"a_probe": {}, "b_probe": {amd: v}}, tab, per)}
    say(gone["vpaddd", "m,x,x", OTHER][6:] == ("", "0", "", 0, "") and kind(gone["vpaddd", "m,x,x", OTHER]) == "nothing", "a set whose rows have changed since they were read holds nothing")
    half = {(x[0], x[1]): x for x in lines({}, {}, {("movaps", "m,x", False): {"align_probe": {"x"}, "b_probe": {"e"}}, ("movdqa", "m,x", False): {"align_probe": {"y"}}, ("emms", "", False): {"mmx87_probe": {"z"}}, ("movd", "mm,m", False): {"mmx87_probe": {"w"}}},
                                                       {"align_probe": {amd: v, intel: v}, "b_probe": {amd: v}, "mmx87_probe": {intel: v}}, tab, per, {}, {"b_probe": "rows"})}
    say([half[k][6:9] for k in (("movaps", "m,x"), ("movdqa", "m,x"), ("emms", ""), ("movd", "mm,m"))] == [("b align*", "1", "AMD"), ("align*", "0", ""), ("mmx87", "0+", "Intel"), ("mmx87*", "0", "")] and kind(half["movdqa", "m,x"]) == "nothing",
        "a set that reads a part of the rule is starred, brings no vendor and holds no line; for EMMS the x87 part is the whole")
    stale = lines(c, vs, at, {"a_probe": {amd: v}, "b_probe": {}}, tab, per, {}, {"b_probe": "rows"})
    ends = lambda did, was: [x[9:] for x in lines({}, {("f", "", False): set(did)} if did else {}, {("f", "", False): {b: {"e"} for b in was}}, {b: {amd: v} for b in was}, tab, {b: {"e": 1} for b in was}, did, was)][0]
    say([ends(d, {}) for d in ({"p": (9, True, True)}, {"p": (9, True, True), "q": (4, True, False)}, {"p": (9, True, True), "q": (0, False, False)}, {"p": (9, False, True)}, {"q": (0, False, False)}, {"q": (4, True, False)}, {"q": (4, False, False)})]
        == [(9, "cases"), (13, "cases"), (9, "cases*"), (9, "cases*"), (0, ""), (4, "stops"), (4, "stops*")],
        "a third result is said of a form where each case of each vector has one, starred where some have, and not at all where none has; where no case runs, it is `stops`")
    say([ends({}, dict(zip("abc", w)))[1] for w in (["rows"], ["rows", "rows"], ["rows", ""], ["rows", "none"], ["mask"], ["mask", "rows"], ["mask", ""], ["none"], [""])] == ["rows", "rows", "rows*", "rows", "mask", "rows+mask", "mask*", "", ""],
        "a moved limit is said where each set was asked, starred where one was not; a merge alone is `mask`, and a set with no limit takes nothing away")
    say(all(x[10] == "" for x in stale), "a set whose limits were moved and whose rows nobody has read as they stand says nothing")
    t, m = tsv(ls), page(ls, 2, 2)
    say("\n%d lines: 1 that stand on x86isa alone, 1 that stand on processors alone, " % sum(x[10] == "" for x in ls) in m and sum(x[10] == "" for x in ls) == len(ls) - 3, "the page counts the lines whose limits nobody moved, by what they stand on")
    say(t.count("\n") == len(ls) + 1 and all(ln.count("\t") == 10 for ln in t.split("\n")[:-1]), "a line for each form, eleven cells in each")
    say("1 forms more have vectors of which some" in m and "- `addq` `r64,r64`, VEX or legacy, 91 cases computed, 6 in user space" in m, "the page names a form of whose cases some were computed and some were not")
    masked = page([(*x[:10], "mask") if x[10] == "rows" else x for x in ls], 2, 2)
    say("1 of them say `mask`" in masked and "say `mask`" not in m and "\n%d lines: " % (sum(x[10] == "" for x in ls) + 1) in masked, "a line that says `mask` alone is one whose own limits nobody moved")
    say("## Forms whose every case stops\n\nThat" in m and "- `addq` `r64,r64`, VEX or legacy, 6 in user space" in page([(*x[:10], "stops") if x[10] == "cases*" else x for x in ls], 2, 2).split("every case stops")[1].split("\n## ")[0], "the page names the forms of which every case stops")
    some = page([(*x[:10], "stops*") if x[10] == "cases*" else x for x in ls], 2, 2)
    say("\n1 forms more have vectors of which some" in some and "`addq` `r64,r64`" not in some.split("every case stops")[1].split("\n## ")[0], "a form whose cases stop where they were computed, and some were not, is one of the partial ones and not one of which every case stops (line 225)")
    say("not so for `vaddps`" in page([own["vaddps", "z,z,z{%k}{z}"], (*own["vaddps", "z,z,z"][:10], "rows*")], 2, 2), "a twin that says `rows*` was asked in a part, and does not stand for the masked form (line 225)")
    say(compiled("static void x_foo(void);\nint x_bar(int a,\n  int b);\nvoid go(void) { x_baz(1); return; }\n").split() == "void go(void) { x_baz(1); return; }".split(), "a function that is declared and not run is no row, with `extern` or without (line 225)")
    say("[TRUSTBASE.md](../TRUSTBASE.md)" in m and os.path.isfile(os.path.join(os.path.dirname(MD), "..", "TRUSTBASE.md")), "the page points to TRUSTBASE.md, and the file is there (D749 said so before it did)")
    say("| rows | lines | lines in user space |" in m, "a column that counts lines says so, for the page counts instances elsewhere")
    say(not re.search(r"\n\n\|[^\n]*\n(?!\|--)", m), "no table of the page is cut in two by an empty line")
    say("- `lock addq` `r64,m`, VEX or legacy, 0 in user space" in m.split("computed a third time\n")[1].split("\n## ")[0], "the page names a form that has vectors and no third result")
    T = write_third({"int": "one\t90\t1\t0\n", "sse": "two\t5\t0\t2\n"}, "one: addq %rax, %rbx\ntwo: addsd %xmm1, %xmm0\nthree: aesenc %xmm1, %xmm0\nfour:\n", "7", "ab" * 20, (9, 98))
    say(third(T, ["one", "two", "three"], (9, 98)) == {"one": (91, True, True), "two": (5, False, True), "three": (0, False, False)} and T.count("\n") == 5, "the list has a line for each vector of the run, a case that stops counts, and one that was not computed does not")
    say(refuses(lambda: third(T, ["one", "two", "three", "new"], (9, 98)), "1 vectors have no line (new)") and refuses(lambda: third(T, ["one", "two"], (9, 98)), "no vector's (three)"), "a vector with no line, and a line with no vector, are refused")
    say(refuses(lambda: third(T, ["one", "two", "three"], (10, 98)), "the newest is 10") and refuses(lambda: third(T, ["one", "two", "three"], (9, 99)), "with 99"), "a list of an older record is refused")
    say(refuses(lambda: third(T.replace("check_int_cases.py", "-"), ["one", "two", "three"], (9, 98)), "one: ('-', 90"), "cases that nobody computed are refused")
    say(refuses(lambda: write_third({"int": "one\t1\t0\t0\n", "sse": "one\t1\t0\t0\n"}, "one: nop\n", "7", "ab" * 20, (9, 98)), "one"), "a vector that both scripts read is refused")
    L = "generator\tnotes\twhy not\nmk_a_rows.py\tD1\t\nmk_b_rows.py\t-\tno build\n"
    say(moved(L, ["mk_a_rows.py", "mk_b_rows.py"]) == {"mk_a_rows.py": "rows", "mk_b_rows.py": ""} and moved(L.replace("\tD1", "\tmask D1").replace("\t-", "\tnone D2"), ["mk_a_rows.py", "mk_b_rows.py"]) == {"mk_a_rows.py": "mask", "mk_b_rows.py": "none"} and refuses(lambda: moved(L, ["mk_a_rows.py", "mk_b_rows.py", "mk_c_rows.py"]), "no line for: mk_c_rows.py")
        and refuses(lambda: moved(L, ["mk_a_rows.py"]), "no step runs: mk_b_rows.py") and refuses(lambda: moved(L.replace("\tD1", "\tmasks D1"), ["mk_a_rows.py", "mk_b_rows.py"]), "'masks D1'"), "a row file that the workflow runs and the list of moved limits does not have is refused, and so is the other way")
    both = {(x[0], x[1], x[2]): x for x in lines(c, vs, {**at, ("q", "", False): {"a_probe": {"w"}, "c_probe": {"w"}}}, {**full, "c_probe": {amd: v}}, tab, per)}
    say(both["q", "", OTHER][7] == "2+", "a set whose rows are in C adds a `+` and no number")
    B = "{0xc5, 0xf1}"
    say(asked("mk_a_rows.py", 'void f(struct x *);\n  {"f", f_at, 2, %s},\n  {"g", g_at, 2, %s}\n  {"r1", f, {0x1ULL}},\n  {"r2", f, f_at, 0, 0x0u, {0x1ULL}},\n  {"r3", g, 0x8d5},\n' % (B, B)) == ({"f": 2, "g": 1}, 0),
        "a row is its function's, and one that names the label is no operation")
    say(asked("mk_a_rows.py", '  {"f_u", f_u_at, 2, %s},\n  {"f_m", f_m_at, 2, %s},\n  {"r1", f_u, f_m, 0x1},\n' % (B, B)) == ({"f_u": 1, "f_m": 1}, 0), "a row that runs two functions counts for each")
    say(asked("mk_a_rows.py", '  {"f", f_at, 2, %s},\n  {"g", g_at, 2, %s},\n  {"r1", {0x1u}, 0},\n  {"r2", {0x1u}, 0},\n' % (B, B)) == ({"f": 2, "g": 2}, 0), "where no row names a function, each runs them all")
    say(asked("mk_a_rows.py", '  {"f", f_at, 2, %s},\n  {"r1", f, 0},\n  {"r2", h, 0},\n' % B) == ({"f": 1}, 1), "a row of a function that is not there is counted as nobody's")
    say(asked("mk_tiny_rows.py", '  {"s", ct_s, ct_s_at, 1, 2, %s},\n  {"a", ct_a, ct_a_at, 1, 2, %s},\n  {"r1", 1, 0x8ull},\n  {"r2", 1, 0x8ull},\n  {"r3", 0, 0x8ull},\n' % (B, B)) == ({"ct_s": 1, "ct_a": 2}, 0), "a row that names its operation by index is that operation's")
    say(asked("mk_mmxsil_rows.py --set-b", '  {"pminsw_rr_e0", OP_PMINSW, 0},\n  {"pminsw_rm_e0", OP_PMINSW, 1},\n  {"pminsw_rr_e1", OP_PMINSW, 0},\n') == ({"pminsw_rr": 2, "pminsw_rm": 1}, 0), "an MMX row is its label's")
    heads, n = {"mk_a_rows.py": "x — D557 set BS (Z4-R): a set in set BC's frame", "mk_b_rows.py": "x — D571 set BW: the LAYER. Not the width", "mk_c_rows.py": "x — D608 §6 set BW (row 3): the WIDTH", "mk_d_rows.py": "x: in set BS's frame", "mk_e_rows.py": "x — D449 step (c), set AP: y",
                 "mk_f_rows.py": "x -- set CT (row 394)", "mk_f_rows.py --cu": "x -- set CT (row 394)", "mk_g_rows.py": "x — D437 set AK2: y"}, {"mk_a_rows.py": 480, "mk_b_rows.py": 52, "mk_c_rows.py": 362, "mk_d_rows.py": 9, "mk_e_rows.py": 117, "mk_f_rows.py": 28, "mk_f_rows.py --cu": 19, "mk_g_rows.py": 136}
    good = "(set BS, 480 rows, on two parts) and set BW, its 52 layer\nrows pinned and its 362 width rows; BS at registers 17-19, 240 of 480; set BS's 69 rows; set CA stops (16 rows)"
    say(said_of(good.replace("set CA", "set CA)"), heads, n) == (4, []), "each number of rows beside a set's name is read, over a line's end too; a part of a set is not (%s)" % (said_of(good.replace("set CA", "set CA)"), heads, n),))
    for a, b, want in (("BS, 480", "BS, 479", "set BS: 479 rows, and its generator writes 480"), ("its 362", "its 361", "set BW: 361 width rows, and its generator writes 52 and 362"), ("its 362", "its 52", "set BW: 52 width rows"),
                       ("of 480", "of 640", "set BS: 640 rows"), ("set BS,", "set CM,", "set CM: 480 rows, and no generator begins with it"), ("(16", "at 16 places, 16", "set CA: 16 rows")):
        out = said_of(good.replace("set CA", "set CA)" if a != "(16" else "set CA").replace(a, b), heads, n)
        say(len(out[1]) == 1 and want in out[1][0], "a wrong number is named: %s (%s)" % (want, out[1]))
    say(said_of("set AP, 117 rows; set CT, 28 rows; set CU, 19 rows; set AK2, 136 rows", heads, n) == (4, []) and said_of("set BW, 52 rows", heads, n)[1] == ["set BW: 52 rows, and its generator writes 52 and 362"],
        "a generator's set is the first that its text names, or its flag; and a number of a set with two generators says whose it is")
    edge = {"two sets": "sets BS and CM, 480 rows", "a bracket between": "set BS (on two parts, 480 rows", "60 letters off": "set BS" + ", " + "x" * 51 + " 480 rows", "40 letters of a total": "BS at " + "y" * 40 + ", 240 of 480"}
    say({k: said_of(t, heads, n)[0] for k, t in edge.items()} == dict.fromkeys(edge, 1) and said_of("set BS" + ", " + "x" * 52 + " 480 rows", heads, n)[0] == 0,
        "each form of a number is read out to its own edge (%s)" % {k: said_of(t, heads, n)[0] for k, t in edge.items()})
    pins = "/-\nThe 9 rows below\n-/\n/-! ## The 1,0\n%s\n-/\n  ([  -- all 1 of hwprobe's f_a rows\n    (0x1, 2),\n  -- all 1 of hwprobe's f_b rows\n    ((0x2, 3), true)] : List).all f = true\n      ([(false, .d)] : List)\n"
    for h, want in (("The 2 rows below", (1, [])), ("The 3 rows\nbelow", (1, ["3 rows, and 2 are below"])), ("1 functions, 1 rows. Set X: 1 functions, 1 rows", (2, [])), ("The 2 rows `hwprobe/a.c` runs", (1, [])), ("The 1 rows below. The 1 are the rows of D438, and", (1, ["1 rows, and 2 are below"])),
                    ("The 2 rows below (1 of D438, one of D712)", (2, [])), ("The 2 rows below (1 of D438, two of D712)", (2, ["the parts in brackets are 3 rows, and the number is 2"])),
                    ("The 2 rows below (D438's 1, whose elements are one apart, and D712's 1)", (2, [])), ("The 2 rows below (1 until D530 added f_b)", (1, [])), ("The 2 rows below (set AT's probe)", (1, [])), ("The 2 rows below (2 functions, one rows each)", (2, [])),
                    ("The 2 rows below (2 functions, two rows each)", (2, ["the parts in brackets are 4 rows, and the number is 2"])), ("The 2 rows below (1 functions, two rows each)", (2, ["the parts in brackets are 1 functions, and the number is 2"])),
                    ("2 functions, 2 rows (1 functions and 1 rows of D596, one functions and one rows of D718)", (2, [])), ("2 functions, 2 rows (two functions and 1 rows of D596, one functions and one rows of D718)", (2, ["the parts in brackets are 3 functions, and the number is 2"])),
                    ("The 2 rows below (1, and one near ones since D721)", (2, [])), ("The 2 rows `hwprobe/a.c` runs (1 of D438, 2 of D712)", (2, ["the parts in brackets are 3 rows, and the number is 2"])), ("3 functions, 2 rows", (1, ["3 functions, and 2 are below"])), ("1 functions, 1 rows", (1, ["1 rows, and 2 are below", "1 functions, and 2 are below"])), ("no number", (0, []))):
        say(below(pins.replace("The 1,0\n%s", h)) == want, "a module's own number of rows: %r (%s)" % (h, below(pins.replace("The 1,0\n%s", h))))
    say(named("`mk_a_rows.py` (480\nrows, 9 rows), `mk_f_rows.py --cu`: PMINSW, 19 rows; `mk_b_rows.py`, 7 rows; `mk_c_rows.py` (361 rows) `mk_z_rows.py` (5 rows)", n) == (4, ["mk_c_rows.py: 361 rows, and it writes 362", "mk_z_rows.py: 5 rows, and it writes none"]), "a page's number of a generator that it names")
    say(behind({"p": (21, []), "q": (3, ["x"])}, {"p": 22, "q": 3}) == ["q, x. Correct the sentence there", "p: 21 numbers of rows are read, and READ says 22. One that is not read is not compared: write it as `said_of`, `below` or `named` reads it, or, where one came or went, correct READ"],
        "a number less than READ's is red, and a page that gives none")
    say([b.split(". ")[0] for b in behind({"p": (23, [])}, {"p": 22})] == ["p: 23 numbers of rows are read, and READ says 22"] and behind({"p": (22, [])}, {"p": 22}) == [], "and so is one more, for it would hide one that went")
    say(rows_in('  {"f", f_at, 2, {0xc5, 0xf1}},\n  {"r1", f, {0x1ULL}},\nx') == ['  {"r1", f, {0x1ULL}},'], "an operation is no row")
    P = '  {"p", p, 2, {0xc5, 0xf1}},'
    say(asked("mk_rows.py", '  {"r1", p, 0x1f80, 0x1ULL},\n  {"r2", p, 0x1f80, 0x1ULL},\n%s\n' % P) == ({"p": 2}, 0), "and one whose bytes stand without a label `_at` is none either (D815)")
    say([len(rows_in(x)) for x in (P, P.replace(" 2,", " 3,"), P.replace(" p,", " q,"), P.replace(" 2,", ""), P.replace("0xf1", "0xf1ULL"), P.replace("{0xc5", "{0x1ULL}, {0xc5"))] == [0, 1, 1, 1, 1, 1],
        "but a row is one still: with a number that is not the count of its bytes, with a label that is not its function's, with no number, with a value or with one more list")
    three = {"a_probe": {"gen": "mk_a_rows.py"}, "b_probe": {"gen": "mk_a_rows.py --set-b"}, "b_probe_c": {"gen": "mk_b_rows.py --set-c"}, "d_probe": {"gen": None}}
    led = whence(three, {"d_probe": ("d_probe.c", "d_regs.h")})
    say("so for 1 of the 4 sets of `hwprobe.yml`. By another file: `b` (`mk_a_rows.py --set-b`), `b_probe_c` (`mk_b_rows.py --set-c`). By hand in C, in `hwprobe/x_probe.c`: `d`." in led and led in page(ls, 2, 2, 0, led),
        "the page leads from a set's name to the file of its rows, and names each set that the rule does not hold for (%s)" % led)
    by, both = whence(three, {"d_probe": ("d_probe.c", "d_rows.h")}), whence(dict(three, e_probe={"gen": None}), {"d_probe": ("d_probe.c", "d_rows.h"), "e_probe": ("e_probe.c",)})
    say("By hand" not in by and by.endswith(" In C too, with the rows in a header that a program wrote (its first line says from what): `d` (`hwprobe/d_rows.h`).") and "By hand in C, in `hwprobe/x_probe.c`: `e`. In C too" in both,
        "a set whose rows stand in a header `_rows.h` is not one by hand, and the header is named (%s)" % by)
    heads_c = {h: open(os.path.join(ROOT, "hwprobe", h), encoding="utf-8").readline() for h in sorted(os.listdir(os.path.join(ROOT, "hwprobe"))) if h.endswith("_rows.h")}
    mute = [h for h, v in heads_c.items() if not re.match(r"/\* GENERATED (by|from) \S", v)]
    say(heads_c and not mute, "and each header `_rows.h` of the tree says so in its first line (%d are asked; not so: %s)" % (len(heads_c), mute))
    say(refuses(lambda: whence(three, {}), "rows of d_probe") and refuses(lambda: whence(three, {"d_probe": ("e_probe.c",)}), "rows of d_probe"), "a set with no file for its rows is refused, and one whose file has another name")
    say("8 functions more hold bytes that are no instruction" in page(ls, 2, 2, 8) and "no instruction" not in m, "the page says how many functions are no form, where there are any")
    say("`vpaddd` `m,x,x`, EVEX: AMD" in m and "`kmovw` `r32,k`, VEX or legacy, 1 in user space" in m, "the page names what nothing holds and what one vendor read")
    cells = [int(x.replace(",", "")) for ln in m.split("\n") if re.match(r"\| (x86isa|processors|\*\*nothing)", ln) for x in ln.split("|")[2:3]]
    say(sum(cells) == len(ls) and len(cells) == 4, "the four counts of the page are its lines (%s)" % cells)
    print("✅ evidence_table selftest" if ok else "⛔ evidence_table selftest FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
