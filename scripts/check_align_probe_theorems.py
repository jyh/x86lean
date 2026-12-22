#!/usr/bin/env python3
"""Row 170 (D463): every FAULT row of set AS names a theorem that states its fault, and no RUN row is under one.

THE CLAIM IT BACKS. The paper's probe paragraph says the 26 FAULT rows of `hwprobe/align_probe.c` are forms "whose
fault a theorem states". Until this gate that rested on a mapping from rows to the `*_unaligned_faults`
statements made BY NAME (kent's NOTE 2 on D462 unit 3). This gate makes the mapping, per row, from three sources:

  1. the row's AST CLASS (constructor + the arguments that select a kind), DECLARED in
     `hwprobe/align_probe_theorems.tsv`, one line per ROWS entry, and CHECKED against every differential vector
     in `Tests/Vectors.lean` whose encoding has the row's opcode bytes and a memory operand (the vectors' bytes are
     clang's: check_encodings.py), and (D467) against every silicon ANCHOR whose generator pairs those opcode bytes
     with the model's AST (ANCHOR_SOURCES below). x86lean has no decoder, so where neither exists the class is
     TRUSTED, and the report says which rows those are. Two constructors the model gives one instruction are an
     `@alias` line in the TSV, naming the lemma that equates them;
  2. each `theorem *_unaligned_faults` in `X86/` and `Tests/` (the population is found, not listed): its subject's
     constructor, the literals in its kind positions, and its side conditions (`k.aligned = true`,
     `k.widens = false`, `ea.lock = false`), each EVALUATED for the row: a kind predicate by its defining
     equations in the Lean source, `ea.lock` by the absence of an F0 prefix in the row's bytes;
  3. the address: the theorem's alignment hypothesis (`aligned16` or `alignedVex w`, its mask read from
     `X86/Semantics.lean`) must be FALSE at RBX + the row's displacement and TRUE at the aligned twin's, with RBX's
     residue read from align_probe.c (`_Alignas(N) ... buf`, `RBX = buf + K`) and the twin's displacement from the
     pairs the probe itself checks.

A FAULT row (the F, FV and MS macros: a row with an aligned twin; MS rows are the SHA rows, a FAULT on Intel, whose
rule the model keeps) must be covered by at least one theorem; a RUN row (R, RV: no twin) by none. Which macro is
which is read from the macros' own field lists. ⭐ AND THE REVERSE (D463 §2, kent's NOTE 1 on D464): every
`*_unaligned_faults` statement must be reached by at least one FAULT row, because the paper's conclusion says of
these faults "a theorem states it and the processor probe asks it". Until §2 an unreached statement was printed in the
count line and the verdict stayed CLEAN (kent's plant: pabsb's trusted class declared `vloadnt` left
`vabsm_unaligned_faults` unreached, CLEAN).

Exit 0: every row agrees. 1: a finding (printed). 2: REFUSED (a source could not be read as this gate reads it:
the gate cannot judge, and says what it could not read).

NOT CHECKED, and printed with every verdict: that the theorem's statement is right (the kernel proves it, this gate
reads it); that the declared class is what a processor decodes, where no vector has the opcode bytes; `Live s`,
assumed. The theorem match is this gate's reading of the statement's TEXT.

⭐ ROW 373 (D638): A STATEMENT SAYS WHY. Each theorem read here concludes `step ⟨…, len⟩ s = s.halt (.byDesign "… (#GP(0))")`,
the reason and the whole state; until D638 it concluded `stopped = true`, which a form the model does not implement
satisfies too. The gate REFUSES any other conclusion, and a reason that does not end in `(#GP(0))`. A statement whose
silicon is another set's has an `@other-set` line in the TSV, and that set's FAULT rows are read as data (OTHER_SETS).

⭐ ROW 171 (D479): THE KERNEL APPLIES THE SAME MATCHES. `--emit` prints `Tests/AlignProbeTheorems.lean`, generated from
the functions the verdict uses: per FAULT row, a theorem applying the matched statement to the row's AST under `Live s`
and RBX's residue as the probe sets it (the alignment hypothesis at RBX + disp DERIVED in the kernel, with each
predicate TRUE at the aligned twin as a fact of its own); per RUN row, the side condition that keeps it from its near
theorem, by `rfl`. `--check` exits 1 unless the tracked module is that output byte for byte, so a match this gate
reads from text and the kernel refuses cannot pass both the check and the build. `--control-run` and `--control-rbx0`
print the two red-first files (a RUN row applied to its near theorem; the block at RBX ≡ 0 mod 64): each must FAIL to
elaborate.

    python3 scripts/check_align_probe_theorems.py               the verdict
    python3 scripts/check_align_probe_theorems.py --emit        print the generated module
    python3 scripts/check_align_probe_theorems.py --check       exit 1 unless Tests/AlignProbeTheorems.lean is --emit's output
    python3 scripts/check_align_probe_theorems.py --selftest    the mutants, the control first

`--selftest` drives one mutant per way the check can fail, each through the real path, and requires each to red (or
refuse) with ITS OWN reason in the finding text (an arm whose label names two reasons requires both); the unmutated
tree must be clean first.
"""
import os
import re
import sys

# ⛔ REFUSE AN UNKNOWN FLAG BEFORE ANY WORK HAPPENS (see portable.strict_flags).
if __name__ == "__main__":
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from portable import strict_flags as _strict_flags
    _strict_flags(__file__)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

PROBE = "hwprobe/align_probe.c"
TSV = "hwprobe/align_probe_theorems.tsv"
SYNTAX = "X86/Syntax.lean"
SEMANTICS = "X86/Semantics.lean"
VECTORS = "Tests/Vectors.lean"
THEOREM_DIRS = ("X86", "Tests")

LIMITS = ("NOT checked: that a theorem's statement is right (the kernel proves it; this gate reads its text, and the kernel "
          "applies each match only in Tests/AlignProbeTheorems.lean, which --check holds to this gate's output); that a "
          "declared class is what a processor decodes where no vector and no anchor has the row's opcode bytes; that an "
          "@alias's step lemma is proven (the kernel's; this gate reads its statement); Live s (assumed)")

GENERATED = "Tests/AlignProbeTheorems.lean"
GEN_MARK = ("-- ⟦GENERATED by scripts/check_align_probe_theorems.py --emit (row 171, D479): never edit by hand; change the "
            "probe, the TSV or a theorem and regenerate⟧")


class Refused(Exception):
    pass


# ── reading the sources ───────────────────────────────────────────────────────────────────────────────────────────

def load(root):
    """Every file the gate reads, by path, so a selftest can mutate any of them in memory."""
    files = {}
    for p in (PROBE, TSV, SYNTAX, SEMANTICS, VECTORS):
        with open(os.path.join(root, p), encoding="utf-8") as f:
            files[p] = f.read()
    # D479: an @alias names a step lemma, which may live in any file (D436's is in Tests/AnchorsCvt.lean); its file is
    # read so the alias check can read the lemma's STATEMENT, not only find its name.
    lemmas = [ln.split("\t")[3] for ln in files[TSV].split("\n") if ln.startswith("@alias\t") and ln.count("\t") == 3]
    for d in THEOREM_DIRS:
        for dirpath, _, names in os.walk(os.path.join(root, d)):
            for n in sorted(names):
                if n.endswith(".lean"):
                    p = os.path.relpath(os.path.join(dirpath, n), root)
                    if p in files or p == GENERATED:
                        continue
                    with open(os.path.join(root, p), encoding="utf-8") as f:
                        t = f.read()
                    if "_unaligned_faults" in t or any("theorem " + x in t for x in lemmas):
                        files[p] = t
    return files


def probe_rows(c):
    """ROWS of align_probe.c: (macro, name, bytes, fault, split). FAULT = the macro fills the aligned twin."""
    c = re.sub(r"#ifdef PLANT_OP\n.*?#else\n", "", c, flags=re.S)  # the planted byte string is not the row's
    macros = {}
    for m, fields in re.findall(r"#define (\w+)\(n, b\) \{(.*?)\}", c):
        fs = [x.strip() for x in fields.split(",")]
        if len(fs) != 9:
            raise Refused(f"{PROBE}: row macro {m} has {len(fs)} fields, not the 9 of struct row")
        macros[m] = (fs[4] != "0", fs[7] == "1")  # (has an aligned twin, measure = vendor-split)
    if not macros:
        raise Refused(f"{PROBE}: no row macro (#define X(n, b) {{...}}) found")
    strings = dict(re.findall(r'#define (\w+)\s+"([0-9a-fA-F ]+)"', c))
    start = c.find("static const struct row ROWS[] = {")
    if start < 0:
        raise Refused(f"{PROBE}: no ROWS[] table")
    body = c[start:c.index("};", start)]
    body = re.sub(r"/\*.*?\*/", "", body, flags=re.S)
    rows = []
    for m, name, b in re.findall(r"\b(" + "|".join(sorted(macros)) + r")\((\w+),\s*(\"[^\"]*\"|\w+)\)", body):
        if b.startswith('"'):
            b = b.strip('"')
        elif b in strings:
            b = strings[b]
        else:
            raise Refused(f"{PROBE}: row {name}'s bytes name {b}, which is no string #define")
        rows.append({"macro": m, "name": name, "bytes": [int(x, 16) for x in b.split()],
                     "fault": macros[m][0], "split": macros[m][1]})
    if not rows:
        raise Refused(f"{PROBE}: ROWS[] parsed to ZERO rows (an empty population is not a pass)")
    return rows


def probe_rbx(c):
    a = re.search(r"_Alignas\((\d+)\)\s+uint8_t\s+buf\[", c)
    k = re.search(r"p->r\[1\]\s*=\s*\(uint64_t\)\(uintptr_t\)\(buf \+ (\d+)\)", c)
    if not a or not k:
        raise Refused(f"{PROBE}: cannot read RBX's residue (_Alignas(N) ... buf[ and p->r[1] = ...(buf + K))")
    return int(k.group(1)), int(a.group(1))


def probe_twins(c):
    pairs = re.findall(r"ROWS\[r\]\.at_u\[i\] == (0x[0-9a-fA-F]+) && ROWS\[r\]\.at_a\[i\] == (0x[0-9a-fA-F]+)", c)
    if not pairs:
        raise Refused(f"{PROBE}: cannot read the twin displacement pairs the probe checks")
    return {int(u, 16): int(a, 16) for u, a in pairs}


LEGACY_PREFIX = {0x66, 0xF2, 0xF3, 0xF0, 0x2E, 0x3E, 0x26, 0x64, 0x65, 0x36, 0x67}


def modrm_at(bs):
    """Index of the ModRM byte, by the opcode map (legacy, 0F, 0F 38, 0F 3A, VEX C5/C4); None if absent."""
    i = 0
    while i < len(bs) and bs[i] in LEGACY_PREFIX:
        i += 1
    if i < len(bs) and 0x40 <= bs[i] <= 0x4F:
        i += 1
    if i >= len(bs):
        return None
    if bs[i] == 0xC5:
        j = i + 3
    elif bs[i] == 0xC4:
        j = i + 4
    elif bs[i] == 0x0F:
        j = i + 3 if i + 1 < len(bs) and bs[i + 1] in (0x38, 0x3A) else i + 2
    else:
        j = i + 1
    return j if j < len(bs) else None


def opcode_key(bs):
    """The bytes that select the form, registers masked out: REX keeps W; VEX keeps map, W, L and pp (not R/X/B/vvvv).

    ⛔ A C4/C5 byte is a VEX prefix ONLY where `modrm_at` reads one, after the legacy prefixes and a REX: `0F C4` is
    PINSRW and `0F C5` PEXTRW. Until D467 this read any C4/C5 before the ModRM as VEX, which mis-keyed those forms (an
    anchor's `66 0f c4 …` raised IndexError; a vector's would have been mis-keyed silently)."""
    j = modrm_at(bs)
    if j is None:
        return None
    out, i = [], 0
    while i < len(bs) and bs[i] in LEGACY_PREFIX:
        out.append("%02x" % bs[i])
        i += 1
    if i < len(bs) and 0x40 <= bs[i] <= 0x4F:
        if bs[i] & 0x08:
            out.append("W")
        i += 1
    if bs[i] == 0xC5:
        return " ".join(out + ["c5", "%02x" % (bs[i + 1] & 0x07), "%02x" % bs[i + 2]])
    if bs[i] == 0xC4:
        return " ".join(out + ["c4", "%02x" % (bs[i + 1] & 0x1F), "%02x" % (bs[i + 2] & 0x87), "%02x" % bs[i + 3]])
    return " ".join(out + ["%02x" % b for b in bs[i:j]])


def row_address(r):
    """(displacement, refusal) of a row: ModRM mod=01 with rm=RBX and a disp8, the only shape set AS uses."""
    j = modrm_at(r["bytes"])
    if j is None or j + 1 >= len(r["bytes"]):
        return None, "no ModRM + disp8"
    m = r["bytes"][j]
    if m >> 6 != 1 or m & 7 != 3:
        return None, f"ModRM {m:02x} is not [RBX + disp8]"
    d = r["bytes"][j + 1]
    return d - 256 if d >= 128 else d, None


def split_top(s):
    """Whitespace-separated tokens at depth 0; (...) {...} ⟨...⟩ stay whole."""
    toks, cur, depth = [], "", 0
    for ch in s:
        if ch in "({⟨":
            depth += 1
        elif ch in ")}⟩":
            depth -= 1
        if ch.isspace() and depth == 0:
            if cur:
                toks.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        toks.append(cur)
    return toks


def binders(text):
    """[(names, type)] for every top-level (...) group in a declaration header."""
    out, depth, start = [], 0, None
    for i, ch in enumerate(text):
        if ch == "(":
            if depth == 0:
                start = i
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0 and start is not None:
                g = text[start + 1:i]
                if " : " in g:
                    n, t = g.split(" : ", 1)
                    out.append((n.split(), " ".join(t.split())))
                start = None
    return out


def constructors(syntax):
    """{name: [(param, type)]} for `inductive Op`, `VexOp` and `EvexOp`, read from their own constructor lines."""
    sig = {}
    for ind in ("Op", "VexOp", "EvexOp"):
        m = re.search(r"^inductive " + ind + r" where\n", syntax, flags=re.M)
        if not m:
            raise Refused(f"{SYNTAX}: no `inductive {ind} where`")
        end = re.search(r"^\S", syntax[m.end():], flags=re.M)
        block = syntax[m.end(): m.end() + (end.start() if end else len(syntax))]
        lines = block.split("\n")
        for k, ln in enumerate(lines):
            cm = re.match(r"\s+\| (\w+)\b(.*)$", ln)
            if not cm:
                continue
            text = cm.group(2)
            q = k + 1
            while q < len(lines) and re.match(r"\s+\(", lines[q]):
                text += " " + lines[q]
                q += 1
            ps = []
            for names, t in binders(text):
                ps += [(n, t) for n in names]
            sig[(ind, cm.group(1))] = ps
    return sig


def is_kind(t):
    return not (t.endswith("Reg") or t in ("Ea", "VEa", "Nat", "Int") or t.startswith("BitVec"))


def term_class(term, sig):
    """`.vparithm .add false .x0 {..}` → ('vparithm', ('.add', 'false')); `.vex (.vexload ...)` → ('vex.vexload', ...)."""
    toks = split_top(term.strip())
    if not toks or not toks[0].startswith("."):
        raise Refused(f"cannot read the term {term!r}")
    head = toks[0][1:]
    if head in ("vex", "evex"):
        if len(toks) == 2 and re.fullmatch(r"\.\w+", toks[1]):
            inner = [toks[1]]                     # a nullary VexOp, unparenthesized: `.vex .vexzeroupper`
        elif len(toks) != 2 or not toks[1].startswith("("):
            raise Refused(f"cannot read the {head.upper()} term {term!r}")
        else:
            inner = split_top(toks[1][1:-1])
        key, args, name = ("VexOp" if head == "vex" else "EvexOp", inner[0][1:]), inner[1:], f"{head}.{inner[0][1:]}"
    else:
        key, args, name = ("Op", head), toks[1:], head
    if key not in sig:
        raise Refused(f"{SYNTAX}: no constructor {name} in inductive {key[0]}")
    ps = sig[key]
    if len(args) != len(ps):
        raise Refused(f"term {term!r}: {len(args)} arguments for {name}'s {len(ps)} parameters")
    return name, tuple(a for a, (_, t) in zip(args, ps) if is_kind(t)), [(a, p, t) for a, (p, t) in zip(args, ps)]


def kind_fn(files, fname, arity):
    """The defining equations of `def fname : T1 → … → Bool`, as an ordered list of (alternative patterns, value).

    Lean matches top-down, so evaluation takes the FIRST arm whose patterns match (a `_` matches anything)."""
    for p, t in files.items():
        if not p.endswith(".lean"):
            continue
        m = re.search(r"^def " + re.escape(fname) + r" : ([^\n]*?) → Bool\n", t, flags=re.M)
        if not m:
            continue
        if len(m.group(1).split(" → ")) != arity:
            raise Refused(f"{p}: {fname} takes {len(m.group(1).split(' → '))} argument(s), the condition gives {arity}")
        # An arm may run over several lines (`| .a | .b`, then `| .c => true`), with comments between them: its text is
        # joined up to the line that has the `=>`. Text left over with no `=>` is an arm this gate did not read: REFUSED.
        arms, held = [], ""
        body = t[m.end():].split("\n")
        for n, ln in enumerate(body):
            if re.match(r"\s+--", ln):
                continue
            if not ln.strip():  # a blank line ends the definition only if no arm follows it (reader-gemini on 7e913242, LOW-4)
                after = next((x for x in body[n:] if x.strip() and not re.match(r"\s+--", x)), "")
                if re.match(r"\s+\|", after):
                    continue
                break
            if not re.match(r"\s+(\||=>)", ln):
                break
            held += " " + re.sub(r"\s--.*$", "", ln).strip()
            am = re.match(r"\s*\|(.*?)=>\s*(true|false)\s*$", held)
            if not am:
                if "=>" in held:
                    raise Refused(f"{p}: {fname} has an arm {held.strip()!r} this gate cannot read")
                continue
            held = ""
            for alt in am.group(1).split("|"):
                pats = tuple(x.strip() for x in alt.split(","))
                if len(pats) != arity or not all(x == "_" or re.fullmatch(r"\.\w+", x) for x in pats):
                    raise Refused(f"{p}: {fname} has an arm {alt.strip()!r} this gate cannot read")
                arms.append((pats, am.group(2) == "true"))
        if held:
            raise Refused(f"{p}: {fname} has an arm with no value: {held.strip()!r}")
        if not arms:
            raise Refused(f"{p}: {fname} has no arms this gate can read")
        return arms
    raise Refused(f"no `def {fname} : … → Bool` in the Lean sources read: a side condition cannot be evaluated")


def evaluate(arms, vals):
    for pats, v in arms:
        if all(x == "_" or x == a for x, a in zip(pats, vals)):
            return v
    return None


def masks(sem):
    a = re.search(r"def aligned16 \(a : BitVec 64\) : Bool := \(a &&& (0x[0-9A-Fa-f]+)\) == 0", sem)
    v = re.search(r"def alignedVex \(wide : Bool\) \(a : BitVec 64\) : Bool :=\s*\(a &&& \(if wide then "
                  r"(0x[0-9A-Fa-f]+) else (0x[0-9A-Fa-f]+)\)\) == 0", sem)
    if not a or not v:
        raise Refused(f"{SEMANTICS}: cannot read aligned16's or alignedVex's mask")
    return {"aligned16": int(a.group(1), 16), "alignedVex true": int(v.group(1), 16),
            "alignedVex false": int(v.group(2), 16)}


def qualname(text, pos, name):
    """`name`'s full name at offset `pos`: the open `namespace`s above it (a `section` opens none; `end` closes the
    innermost of either). The generated module names each theorem in full, so the kernel resolves the name it states."""
    stack = []
    for m in re.finditer(r"^(namespace|section|end)\b[ \t]*([\w.]*)[ \t]*$", text[:pos], flags=re.M):
        if m.group(1) == "end":
            if not stack:
                raise Refused(f"an `end {m.group(2)}` above {name} closes nothing")
            stack.pop()
        else:
            stack.append(m.group(2) if m.group(1) == "namespace" else None)
    return ".".join([s for s in stack if s] + [name])


def theorems(files, sig):
    out = []
    for p, t in sorted(files.items()):
        if not p.endswith(".lean"):
            continue
        for m in re.finditer(r"^theorem (\w+_unaligned_faults) (.*?):=", t, flags=re.M | re.S):
            name, head = m.group(1), m.group(2)
            c = re.search(r"step ⟨(.*?), len⟩ s = s\.halt \(\.byDesign\s+\"([^\"]*)\"\)\s*$", head, flags=re.S)
            if not c:
                raise Refused(f"{p}: {name}'s conclusion is not `step ⟨…, len⟩ s = s.halt (.byDesign \"…\")`: it does not "
                              f"say why the model stops")
            if not c.group(2).endswith("(#GP(0))"):
                raise Refused(f"{p}: {name}'s reason does not end in (#GP(0)): {c.group(2)!r}")
            subj_name, _, full = term_class(c.group(1), sig)
            bs = binders(head[:c.start()])
            typ = {n: ty for ns, ty in bs for n in ns}
            pred, conds = None, []
            for ns, ty in bs:
                pm = re.match(r"(aligned16|alignedVex (?:true|false)|alignedEvex \w+) \(ea\.addr s \(s\.rip \+ BitVec\.ofNat 64 len\)\)"
                              r" = false$", ty)
                if pm:
                    pred = pm.group(1)
                    continue
                cm = re.match(r"(\w+)\.(\w+) = (true|false)$", ty)
                if cm:  # k.widens = false: the function `<k's type>.widens` at k
                    conds.append((cm.group(2), [cm.group(1)], cm.group(3) == "true", True))
                    continue
                am = re.match(r"(\w+)((?: \w+)+) = (true|false)$", ty)
                if am:  # vshiftEncodable op w = true: a function of the subject's kinds
                    conds.append((am.group(1), am.group(2).split(), am.group(3) == "true", False))
                    continue
                if ty == "Live s" or ns[0] in [a for a, _, _ in full] or ty in ("Cpu", "Nat"):
                    continue  # a variable's own type, or Live s (assumed, in the limits)
                raise Refused(f"{p}: {name} has a hypothesis this gate cannot evaluate: ({' '.join(ns)} : {ty})")
            if pred is None:
                raise Refused(f"{p}: {name} has no alignment hypothesis of the form this gate reads")
            out.append({"name": name, "file": p, "subject": subj_name, "args": full, "types": typ,
                        "pred": pred, "conds": conds, "qual": qualname(t, m.start(), name), "reason": c.group(2)})
    if not out:
        raise Refused("no `theorem *_unaligned_faults` found (an empty population is not a pass)")
    return out


def covers(thm, rclass, rfull, rbytes, files, why=None):
    """None if the theorem states this row's fault (address aside), else the reason it does not. When the reason is a
    kind side condition evaluated false, `why` (a list, if given) receives (the function, its arguments, the value), the
    fact the generated module states by `rfl`."""
    name, kinds = rclass
    if thm["subject"] != name:
        return "another constructor"
    bind = {}
    tpos = [a for a, p, t in thm["args"]]
    for (ta, (ra, rp, rt)) in zip(tpos, rfull):
        if not is_kind(rt):
            continue
        if ta.startswith(".") or ta in ("true", "false") or ta[:1].isdigit():
            if ta != ra:
                return f"its {rp} is {ta}, the row's is {ra}"
        else:
            bind[ta] = (ra, rt)
    for fn, vars_, want, dotted in thm["conds"]:
        if dotted and vars_ == ["ea"] and fn == "lock":
            locked = 0xF0 in rbytes[:modrm_at(rbytes) or 0]
            if locked != want:
                return "ea.lock: the row's bytes carry a LOCK prefix" if locked else "ea.lock = true is needed"
            continue
        missing = [v for v in vars_ if v not in bind]
        if missing:
            raise Refused(f"{thm['file']}: {thm['name']}'s side condition on {', '.join(missing)} names no kind of "
                          f"its subject")
        vals = [bind[v][0] for v in vars_]
        fname = f"{bind[vars_[0]][1]}.{fn}" if dotted else fn
        got = evaluate(kind_fn(files, fname, len(vars_)), vals)
        if got is None:
            raise Refused(f"{fname} has no arm for {', '.join(vals)}")
        if got != want:
            if why is not None:
                why.append((fname, vals, got))
            shown = f"{vars_[0]}.{fn}" if dotted else f"{fn} {' '.join(vars_)}"
            return f"{shown} = {str(got).lower()} at {' '.join(vals)}, the statement needs {str(want).lower()}"
    return None


# ── the check ──────────────────────────────────────────────────────────────────────────────────────────────────────

# ⭐ ROW 173 (D467): A SECOND SOURCE FOR THE DECLARED CLASSES, the silicon anchor generators. Each pairs a probe's
# declared bytes with the model's AST through its OWN `instr()`, from its rows module's static OPS table; the generated
# pins then hold that AST to the processor's reading of those bytes. One line per generator: its module, the OPS tables,
# where an OPS row keeps its function name and its bytes, and how its `instr` is called. A generator this cannot import
# or call REFUSES (rc 2): the evidence it would give is not silently dropped.
ANCHOR_SOURCES = (
    ("mk_cvt_anchors", ("OPS",), 0, 5, lambda G, o: G.instr(o[0], o[1], o[2], o[3], o[4], o[5])),
    ("mk_sha_anchors", ("OPS",), 1, 2, lambda G, o: G.instr(o[1], o[2], o[3], o[4])),
    ("mk_shuf_anchors", ("OPS", "OPS_N"), 0, 1, lambda G, o: G.instr(o[0], o[1], o[2], o[3], o[4])),
    ("mk_vexsili_anchors", ("OPS",), 0, 4, lambda G, o: G.instr(o[1], o[2], o[3], o[4])),
    ("mk_vexsilj_anchors", ("OPS",), 0, 5, lambda G, o: G.instr(o[2], o[3], o[4], o[5])),
)


# ⭐ ROW 373 (D638): a statement that no row of set AS can reach, because its form's silicon is another set's. The TSV
# declares it (`@other-set<TAB>theorem<TAB>module<TAB>shape`); this reads that set's own rows and requires a FAULT row of
# that shape at each vector length, so the line is a pointer that is followed and not a name that is believed.
# The shape says which constructor its rows run and which alignment they ask, so a line cannot lend one form's rows to
# another's theorem. NOT ASKED: whether each row's own move meets the theorem's side conditions (`k.aligned = true`).
OTHER_SETS = {"mk_evexmov_rows": {"l": ("evex.load", "alignedEvex"), "s": ("evex.store", "alignedEvex")}}


def other_set_rows(root, mod, shape):
    """The FAULT rows of `hwprobe/<mod>.py` of one shape (`l` a load, `s` a store): {length in bits: [row names]}."""
    import importlib
    if mod not in OTHER_SETS:
        raise Refused(f"{TSV}: @other-set names {mod}, which this gate does not know how to read ({', '.join(OTHER_SETS)})")
    q = os.path.join(root, "hwprobe")
    if q not in sys.path:
        sys.path.insert(0, q)
    try:
        M = importlib.import_module(mod)
        rows = M.build()
        out = {}
        for name, op, _off, _seeds, _flags, want in rows:
            if want is None and op[3] == shape:
                out.setdefault(op[2], []).append(name)
    except Exception as e:  # noqa: BLE001 -- any failure to read a source is a refusal, named
        raise Refused(f"hwprobe/{mod}.py: cannot read its rows ({type(e).__name__}: {e})")
    return out


def anchors(root, sig):
    """{opcode key: [(label, class)]} over every memory-form OPS row of the anchor generators."""
    import importlib
    for d in ("hwprobe", "scripts"):
        q = os.path.join(root, d)
        if q not in sys.path:
            sys.path.insert(0, q)
    out = {}
    for mod, attrs, fi, bi, call in ANCHOR_SOURCES:
        try:
            G = importlib.import_module(mod)
            rows = [o for a in attrs for o in getattr(G.M, a)]
        except Exception as e:  # noqa: BLE001 -- any failure to read a source is a refusal, named
            raise Refused(f"hwprobe/{mod}.py: cannot read its OPS tables ({type(e).__name__}: {e})")
        if not rows:
            raise Refused(f"hwprobe/{mod}.py: its OPS tables are empty")
        for o in rows:
            bs = [int(o[bi][q:q + 2], 16) for q in range(0, len(o[bi]), 2)]
            j = modrm_at(bs)
            if j is None or bs[j] >> 6 == 3:
                continue
            try:
                ins = call(G, o)[0]
            except Exception as e:  # noqa: BLE001
                raise Refused(f"hwprobe/{mod}.py: its instr() refused {o[fi]} ({type(e).__name__}: {e})")
            m = re.fullmatch(r"⟨(.*), \d+⟩", ins.strip(), flags=re.S)
            if not m:
                raise Refused(f"hwprobe/{mod}.py: {o[fi]}'s instruction {ins!r} is not ⟨term, length⟩")
            out.setdefault(opcode_key(bs), []).append((f"{mod}:{o[fi]}", term_class(m.group(1), sig)[:2]))
    return out


def check(files, anc=None):
    c = files[PROBE]
    rows = probe_rows(c)
    k, n = probe_rbx(c)
    twins = probe_twins(c)
    sig = constructors(files[SYNTAX])
    mask = masks(files[SEMANTICS])
    thms = theorems(files, sig)

    decl, findings, report, alias, elsewhere = {}, [], [], {}, {}
    for i, ln in enumerate(files[TSV].split("\n"), 1):
        if not ln.strip() or ln.startswith("#"):
            continue
        if ln.startswith("@alias\t"):
            # @alias <class A> <class B> <lemma>: two constructors the model gives the SAME instruction (D467: CVTPD2PS's
            # memory form is `vcvtpd2psm` in the differential and `vcvtpkm .pd2ps` in D436's anchors). The lemma must
            # exist as a theorem in the sources read; the step-level equality beyond it is READ, not proven.
            a = ln.split("\t")
            if len(a) != 4:
                raise Refused(f"{TSV}:{i}: an @alias line is `@alias<TAB>class A<TAB>class B<TAB>lemma`")
            ca = (a[1].split()[0], tuple(a[1].split()[1:]))
            cb = (a[2].split()[0], tuple(a[2].split()[1:]))
            heads = [mm.group(1) for q, t in files.items() if q.endswith(".lean")
                     for mm in re.finditer(r"^theorem " + re.escape(a[3]) + r"\b(.*?):=", t, flags=re.M | re.S)]
            if not heads:
                findings.append(f"{TSV}:{i}: the alias {a[1]} = {a[2]} names {a[3]}, which is no theorem in the sources read")
            else:
                # ⭐ D479: the lemma must STATE the alias, `step ⟨A …, len⟩ s = step ⟨B …, len⟩ s` on the same remaining
                # arguments. Until D479 a name sufficed, and the TSV named `cvtpkAll_pd2ps` (rfl on the lane function),
                # while the step-level lemma D467 called owed had been proven since D436 (`d436_vcvtpkm_pd2ps_is_landed`).
                eq = re.search(r"step ⟨(.*?), (\w+)⟩ (\w+) = step ⟨(.*?), (\w+)⟩ (\w+)\s*$", heads[0], flags=re.S)
                sides = None
                if eq and eq.group(2, 3) == eq.group(5, 6):
                    sides = [term_class(eq.group(g), sig) for g in (1, 4)]
                rest = [[x for x, _, ty in s[2] if not is_kind(ty)] for s in sides] if sides else None
                if not sides or {s[:2] for s in sides} != {ca, cb} or rest[0] != rest[1]:
                    findings.append(f"{TSV}:{i}: the alias {a[1]} = {a[2]} names {a[3]}, which does not state "
                                    f"`step ⟨{a[1]} …, len⟩ s = step ⟨{a[2]} …, len⟩ s` on the same arguments")
            alias[(ca, cb)] = alias[(cb, ca)] = a[3]
            continue
        if ln.startswith("@other-set\t"):
            a = ln.split("\t")
            if len(a) != 4:
                raise Refused(f"{TSV}:{i}: an @other-set line is `@other-set<TAB>theorem<TAB>module<TAB>shape`")
            if a[1] not in {t["name"] for t in thms}:
                findings.append(f"{TSV}:{i}: @other-set names {a[1]}, which is no alignment theorem in the sources read")
                continue
            got = other_set_rows(ROOT, a[2], a[3])
            gone = [w for w in (128, 256, 512) if not got.get(w)]
            thm = next(t for t in thms if t["name"] == a[1])
            subj, pred = OTHER_SETS[a[2]].get(a[3], (None, None))
            if subj and (thm["subject"] != subj or thm["pred"].split()[0] != pred):
                findings.append(f"{TSV}:{i}: {a[1]} is about {thm['subject']} by {thm['pred'].split()[0]}, and the rows of shape {a[3]} "
                                f"in {a[2]} run {subj} by {pred}: they are not its referee")
            if gone:
                findings.append(f"{TSV}:{i}: {a[2]} has no FAULT row of shape {a[3]} at {', '.join(map(str, gone))} bits, so "
                                f"no processor row asks {a[1]} there")
            elsewhere[a[1]] = f"{a[2]}, {sum(len(v) for v in got.values())} FAULT rows at 128, 256 and 512 bits"
            continue
        parts = ln.split("\t")
        if len(parts) != 2:
            raise Refused(f"{TSV}:{i}: not two TAB-separated fields")
        if parts[0] in decl:
            findings.append(f"{TSV}:{i}: row {parts[0]} declared twice")
        decl[parts[0]] = parts[1].strip()
    names = [r["name"] for r in rows]
    for x in sorted(set(decl) - set(names)):
        findings.append(f"{TSV}: {x} is declared but is no row of {PROBE}")
    for x in names:
        if x not in decl:
            findings.append(f"{PROBE}: row {x} has no line in {TSV}")

    # ⭐ D469 (kent's LOW on D463's code, bus 12-03 08:46): read each vector RECORD by its fields, not by a one-line
    # shape. The old regex needed `bytes := …, instr := ⟨…⟩` on one line and silently skipped 147 of 1,770 records
    # whose `instr` sits on the next line (two of them share a key with a set AS row). A record is the text from one
    # `id := "` to the next. One whose bytes or AST cannot be read is COUNTED as unread and printed, and an unread
    # record whose bytes share a row's opcode key REFUSES: that row's evidence was not read.
    text = files[VECTORS]
    starts = [m.start() for m in re.finditer(r'\bid := "', text)]
    vecs, n_vread, unread = {}, 0, []
    for a, b in zip(starts, starts[1:] + [len(text)]):
        rec = text[a:b]
        vid = re.match(r'id := "([^"]+)"', rec).group(1)
        mb = re.search(r'\bbytes := "([0-9a-f]+)"', rec)
        mt = re.search(r'\binstr := ⟨(.*?), (\d+)⟩', rec, flags=re.S)
        try:
            cls = term_class(mt.group(1), sig)[:2] if (mb and mt) else None
        except Refused:
            cls = None
        if cls is None:
            unread.append((vid, mb.group(1) if mb else None))
            continue
        n_vread += 1
        bs = [int(mb.group(1)[q:q + 2], 16) for q in range(0, len(mb.group(1)), 2)]
        j = modrm_at(bs)
        if j is None or bs[j] >> 6 == 3:
            continue
        vecs.setdefault(opcode_key(bs), []).append((vid, cls))
    if not starts:
        raise Refused(f"{VECTORS}: zero vector records (no `id := \"`)")
    anc = anchors(ROOT, sig) if anc is None else anc
    if not vecs:
        raise Refused(f"{VECTORS}: zero memory-form vectors read")

    fault_thms, split_thms, n_vec = set(), set(), 0
    row_keys = {opcode_key(r["bytes"]) for r in rows}
    for vid, vb in unread:
        if vb and opcode_key([int(vb[q:q + 2], 16) for q in range(0, len(vb), 2)]) in row_keys:
            raise Refused(f"{VECTORS}: vector {vid} shares a set AS row's opcode key and its AST could not be read")
    for r in rows:
        if r["name"] not in decl:
            continue
        # A declared class lists only the kinds; give the reader a full argument list with placeholders.
        dname = decl[r["name"]].split()[0]
        dkinds = decl[r["name"]].split()[1:]
        key = ("VexOp", dname[4:]) if dname.startswith("vex.") else ("Op", dname)
        if key not in sig:
            findings.append(f"{r['name']}: declared constructor {dname} is not in inductive {key[0]}")
            continue
        ps = sig[key]
        kp = [(p, t) for p, t in ps if is_kind(t)]
        if len(kp) != len(dkinds):
            findings.append(f"{r['name']}: {dname} has {len(kp)} kind parameter(s) "
                            f"({', '.join(p for p, _ in kp) or 'none'}), the line names {len(dkinds)}")
            continue
        it = iter(dkinds)
        full = [(next(it) if is_kind(t) else "_" + p, p, t) for p, t in ps]
        rclass = (dname, tuple(dkinds))

        disp, why = row_address(r)
        if why:
            findings.append(f"{r['name']}: {why}")
            continue
        okey = opcode_key(r["bytes"])
        vs = vecs.get(okey, [])
        vnote = "declared (no vector and no anchor has these opcode bytes)"
        if vs:
            n_vec += 1
            bad = [(vid, cl) for vid, cl in vs if cl != rclass and (cl, rclass) not in alias]
            if bad:
                vid, cl = bad[0]
                findings.append(f"{r['name']}: declared {dname} {' '.join(dkinds)}, but vector {vid} with the same "
                                f"opcode bytes is {cl[0]} {' '.join(cl[1])}")
            vnote = f"= vector {vs[0][0]}" + (f" (+{len(vs) - 1})" if len(vs) > 1 else "")
        an = anc.get(okey, [])
        if an:
            bad = [(lab, cl) for lab, cl in an if cl != rclass and (cl, rclass) not in alias]
            if bad:
                lab, cl = bad[0]
                findings.append(f"{r['name']}: declared {dname} {' '.join(dkinds)}, but anchor {lab} with the same "
                                f"opcode bytes is {cl[0]} {' '.join(cl[1])}")
            if not vs:
                n_vec += 1
                vnote = f"= anchor {an[0][0]}" + (f" (+{len(an) - 1})" if len(an) > 1 else "")
            else:
                vnote += f", anchor {an[0][0]}"
            for lab, cl in an:
                if cl != rclass and (cl, rclass) in alias:
                    vnote += f" [alias {cl[0]} {' '.join(cl[1])} by {alias[(cl, rclass)]}]"
                    break
        addr_u = (k + disp) % n
        hit, why_not = [], []
        for t in thms:
            reason = covers(t, rclass, full, r["bytes"], files)
            if reason == "another constructor":
                continue
            if reason:
                why_not.append(f"{t['name']}: {reason}")
                continue
            mk = mask[t["pred"]]
            if (k + disp) & mk == 0:
                why_not.append(f"{t['name']}: RBX+{disp:#x} is aligned under {t['pred']} (mask {mk:#x})")
                continue
            hit.append(t)
        if r["fault"]:
            if not hit:
                findings.append(f"FAULT row {r['name']} ({dname} {' '.join(dkinds)}): no theorem states its fault"
                                + (" — " + "; ".join(why_not) if why_not else ""))
                continue
            if disp not in twins:
                findings.append(f"FAULT row {r['name']}: displacement {disp:#x} has no aligned-twin pair in {PROBE}")
                continue
            tw = twins[disp]
            for t in hit:
                mk = mask[t["pred"]]
                if (k + tw) & mk != 0:
                    findings.append(f"FAULT row {r['name']}: {t['name']} faults the aligned TWIN too "
                                    f"(RBX+{tw:#x} under {t['pred']}, mask {mk:#x}), so the twin cannot complete")
            (split_thms if r["split"] else fault_thms).update(t["name"] for t in hit)
            report.append(f"  FAULT{'*' if r['split'] else ' '} {r['name']:<12} {dname + ' ' + ' '.join(dkinds):<26} "
                          f"→ {', '.join(t['name'] for t in hit)}  [RBX+{disp:#x} ≡ {addr_u:#x} mod {n}; twin "
                          f"+{tw:#x}]  {vnote}")
        else:
            if hit:
                findings.append(f"RUN row {r['name']} ({dname} {' '.join(dkinds)}) is under "
                                f"{', '.join(t['name'] for t in hit)}: the model says it faults, the probe says it runs")
                continue
            report.append(f"  RUN    {r['name']:<12} {dname + ' ' + ' '.join(dkinds):<26} → none"
                          f"{' (' + '; '.join(why_not) + ')' if why_not else ' (no alignment theorem has this constructor)'}"
                          f"  {vnote}")
    n_fault = sum(1 for r in rows if r["fault"] and not r["split"])
    n_split = sum(1 for r in rows if r["split"])
    n_run = sum(1 for r in rows if not r["fault"])
    for u in sorted(set(elsewhere) & (fault_thms | split_thms)):
        findings.append(f"{TSV}: @other-set names {u}, and a row of set AS reaches it: the line is stale")
    unreached = sorted(t["name"] for t in thms if t["name"] not in fault_thms | split_thms | set(elsewhere))
    for u in sorted(elsewhere):
        report.append(f"  OTHER  {u}: its silicon is {elsewhere[u]}")
    for u in unreached:
        findings.append(f"{u} is reached by no FAULT row: no processor row asks the fault it states")
    summary = (f"{len(rows)} rows: {n_fault} FAULT → {len(fault_thms)} theorems; {n_split} vendor-split (FAULT on "
               f"Intel, the model's rule) → {', '.join(sorted(split_thms)) or 'none'}; {n_run} RUN under none; "
               f"{n_vec} of {len(rows)} classes checked against a "
               f"vector or a silicon anchor, {len(rows) - n_vec} declared; vectors read {n_vread} of {len(starts)}"
               + (f" (unread: {', '.join(v for v, _ in unread[:5])}{' …' if len(unread) > 5 else ''})" if unread else "")
               + f"; RBX ≡ {k} mod {n}; {len(thms)} *_unaligned_faults theorems read"
               + (f", {len(elsewhere)} asked by another set" if elsewhere else "")
               + (f", {len(unreached)} not reached by a row: {', '.join(unreached)}" if unreached else ""))
    return findings, report, summary


def run(root, quiet=False):
    try:
        findings, report, summary = check(load(root))
    except Refused as e:
        print(f"check_align_probe_theorems: REFUSED — {e}")
        print(f"  {LIMITS}")
        return 2
    if not quiet:
        for ln in report:
            print(ln)
        print("  (* = an MS row: a FAULT row on GenuineIntel, a RUN row on AuthenticAMD; the model keeps Intel's rule)")
    for f in findings:
        print(f"  FINDING {f}")
    verdict = "CLEAN" if not findings else f"FAIL ({len(findings)} finding(s))"
    print(f"check_align_probe_theorems: {verdict} — {summary}")
    print(f"  {LIMITS}")
    return 0 if not findings else 1


# ── the generated module (row 171, D479) ───────────────────────────────────────────────────────────────────────────

XMM = [".x%d" % i for i in range(16)]

# The module's fixed lemmas: they turn RBX's residue into each alignment fact, so the address a theorem needs unaligned
# is a KERNEL fact here, where D463's gate computes it in Python. Text, not code: --check compares it like the rest.
LEMMAS = """\
/-- `{{base := some .rbx, disp := d}}` names RBX + d, mod 2^64: no segment, no index, not RIP-relative. -/
theorem ea_rbx_toNat (s : Cpu) (nr d : BitVec 64) :
    (({{ base := some .rbx, disp := d }} : Ea).addr s nr).toNat
      = ((s.regs.get .rbx).toNat + d.toNat) % 2 ^ 64 := by
  simp [Ea.addr, Ea.offset, BitVec.toNat_add]

/-- `aligned16 a` is `a mod 16 = 0` (its mask `0xF` is `2^4 - 1`). -/
theorem aligned16_eq (a : BitVec 64) : aligned16 a = (a.toNat % 16 == 0) := by
  have h : (a &&& 0xF).toNat = a.toNat % 16 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 4
  unfold aligned16
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← h]
  constructor
  · intro e; rw [e]; rfl
  · intro e; exact BitVec.eq_of_toNat_eq (by rw [e]; rfl)

/-- `alignedVex w a` is `a mod 32 = 0` at VEX.256 and `a mod 16 = 0` at VEX.128. -/
theorem alignedVex_eq (w : Bool) (a : BitVec 64) :
    alignedVex w a = (a.toNat % (if w then 32 else 16) == 0) := by
  have h : (a &&& (if w then 0x1F else 0xF)).toNat = a.toNat % (if w then 32 else 16) := by
    cases w
    · rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 4
    · rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 5
  unfold alignedVex
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← h]
  constructor
  · intro e; rw [e]; rfl
  · intro e; exact BitVec.eq_of_toNat_eq (by rw [e]; rfl)
"""


def reg_field(bs, j):
    """ModRM.reg with its extension bit (REX.R, or VEX's inverted R), read where `modrm_at` reads the prefixes."""
    i = 0
    while bs[i] in LEGACY_PREFIX:
        i += 1
    ext = 0
    if 0x40 <= bs[i] <= 0x4F:
        ext = (bs[i] >> 2) & 1
    elif bs[i] in (0xC4, 0xC5):
        ext = 1 - (bs[i + 1] >> 7)
    return ((bs[j] >> 3) & 7) | (ext << 3)


def row_term(r, dname, dkinds, sig):
    """The row's AST: its declared class, ModRM.reg's XMM register, [RBX + disp8], its imm8; and its displacement."""
    key = ("VexOp", dname[4:]) if dname.startswith("vex.") else ("Op", dname)
    disp, why = row_address(r)
    if why or disp < 0:
        raise Refused(f"{r['name']}: {why or 'a negative displacement'}: the generator states [RBX + disp8], disp ≥ 0")
    bs, it, args, nreg = r["bytes"], iter(dkinds), [], 0
    j = modrm_at(bs)
    imm = bs[j + 2:]
    for p, t in sig[key]:
        if is_kind(t):
            args.append(next(it))
        elif t == "Ea":
            args.append("{ base := some .rbx, disp := %#x }" % disp)
        elif t == "XmmReg":
            args.append(XMM[reg_field(bs, j)])
            nreg += 1
        elif t.startswith("BitVec") and len(imm) == 1:
            args.append("%#x" % imm[0])
        else:
            raise Refused(f"{r['name']}: the generator places no argument for {dname}'s ({p} : {t})")
    if nreg > 1:
        raise Refused(f"{r['name']}: {dname} has {nreg} XMM parameters; ModRM.reg names one")
    inner = "." + key[1] + "".join(" " + a for a in args)
    return ("(.vex (%s))" % inner if key[0] == "VexOp" else inner), disp


def addr_fact(pred, disp, want):
    """(name, text) of the fact `pred` at RBX + disp is `want`, from `probeRbx s`."""
    name = "%s_%s_%#x" % ("twin" if want else "unal", pred.replace(" ", "_"), disp)
    eq = "aligned16_eq" if pred == "aligned16" else "alignedVex_eq"
    return name, (f"theorem {name} (s : Cpu) (nr : BitVec 64) (hR : probeRbx s) :\n"
                  f"    {pred} (({{ base := some .rbx, disp := {disp:#x} }} : Ea).addr s nr) = {str(want).lower()} := by\n"
                  f"  simp only [probeRbx] at hR\n"
                  f"  rw [{eq}, ea_rbx_toNat]; simp; omega")


def module(files, rbx=None, control_run=False):
    """The lines of Tests/AlignProbeTheorems.lean. `rbx` overrides the probe's residue (the --control-rbx0 file);
    `control_run` appends one RUN row applied to its near theorem (the --control-run file). Both must fail to build."""
    c = files[PROBE]
    rows = probe_rows(c)
    k, n = probe_rbx(c)
    k = k if rbx is None else rbx
    twins = probe_twins(c)
    sig = constructors(files[SYNTAX])
    thms = theorems(files, sig)
    decl = {}
    for ln in files[TSV].split("\n"):
        if ln.strip() and not ln.startswith(("#", "@alias\t", "@other-set\t")):
            a, b = ln.split("\t")
            decl[a] = b.strip()
    unal, twin, faults, runs, silent, ctl = {}, {}, [], [], [], None
    for r in rows:
        if r["name"] not in decl:
            raise Refused(f"{PROBE}: row {r['name']} has no line in {TSV}")
        dname, *dkinds = decl[r["name"]].split()
        key = ("VexOp", dname[4:]) if dname.startswith("vex.") else ("Op", dname)
        if key not in sig:
            raise Refused(f"{r['name']}: declared constructor {dname} is not in inductive {key[0]}")
        it = iter(dkinds)
        full = [(next(it) if is_kind(t) else "_" + p, p, t) for p, t in sig[key]]
        if r["fault"]:
            term, disp = row_term(r, dname, dkinds, sig)  # a RUN row's AST is built only for the control
            hit = [t for t in thms if covers(t, (dname, tuple(dkinds)), full, r["bytes"], files) is None]
            if not hit:
                raise Refused(f"FAULT row {r['name']}: no theorem covers it, so there is nothing to apply (the verdict "
                              f"names why)")
            t = hit[0]
            if disp not in twins:
                raise Refused(f"FAULT row {r['name']}: displacement {disp:#x} has no aligned twin in {PROBE}")
            un, ut = addr_fact(t["pred"], disp, False)
            tn, tt = addr_fact(t["pred"], twins[disp], True)
            unal[un], twin[tn] = ut, tt
            tag = "MS: a FAULT on GenuineIntel, the model's rule" if r["split"] else "FAULT"
            faults.append(f"/-- {r['name']} ({tag}): `{t['name']}` at RBX + {disp:#x} (`{un}`); its aligned twin is "
                          f"RBX + {twins[disp]:#x} (`{tn}`). -/\n"
                          f"theorem {r['name']}_faults (s : Cpu) (len : Nat) (h : Live s) (hR : probeRbx s) :\n"
                          f"    step ⟨{term}, len⟩ s = s.halt (.byDesign\n"
                          f"      \"{t['reason']}\") := by\n"
                          f"  apply {t['qual']} <;>\n"
                          f"    first | exact h | exact {un} s _ hR | rfl\n\n"
                          f"theorem {r['name']}_faults_witness : step ⟨{term}, {len(r['bytes'])}⟩ probe0 = probe0.halt (.byDesign\n"
                          f"      \"{t['reason']}\") :=\n"
                          f"  {r['name']}_faults probe0 {len(r['bytes'])} rfl probeRbx_sat")
        else:
            facts = []
            for t in thms:
                why = []
                reason = covers(t, (dname, tuple(dkinds)), full, r["bytes"], files, why)
                if reason and why:
                    facts.append((t, why[0]))
                    if ctl is None and control_run:
                        ctl = (r,) + row_term(r, dname, dkinds, sig) + (t,)
            if not facts:
                near = [covers(t, (dname, tuple(dkinds)), full, r["bytes"], files) for t in thms]
                near = [x for x in near if x != "another constructor"]
                silent.append(f"--   {r['name']}: " + (near[0] if near else "no alignment theorem has this constructor"))
            for q, (t, (fname, vals, got)) in enumerate(facts):
                nm = f"{r['name']}_runs" + (f"_{q + 1}" if len(facts) > 1 else "")
                runs.append(f"/-- {r['name']} (RUN): `{t['name']}` needs `{fname} {' '.join(vals)} = "
                            f"{str(not got).lower()}`. -/\n"
                            f"theorem {nm} : {fname} {' '.join(vals)} = {str(got).lower()} := rfl")
    if control_run and ctl is None:
        raise Refused("no RUN row has a near theorem with a false side condition: no --control-run file to emit")
    mods = sorted({t["file"][:-5].replace("/", ".") for t in thms})
    out = [GEN_MARK] + [f"import {m}" for m in mods] + ["", f"""\
/-! # Set AS in the kernel: each FAULT row applied to the theorem D463's gate matched (row 171, D479)

`scripts/check_align_probe_theorems.py` matches every row of `hwprobe/align_probe.c` to the `*_unaligned_faults`
statements by reading their text. Each theorem below is one of those matches, applied by the kernel to the row's AST
(its declared class in `hwprobe/align_probe_theorems.tsv`, ModRM.reg's register, [RBX + disp8], its imm8) under
`Live s` and RBX's residue as the probe sets it. The alignment hypothesis at RBX + disp is DERIVED from that residue,
and each predicate is TRUE at the row's aligned twin. Each RUN row's fact is the side condition that keeps it from its
near theorem. CI's `--check` holds this file to the generator's output, so the gate's reading and this build agree.
{len(faults)} FAULT applications · {len(unal)} unaligned and {len(twin)} twin address facts · {len(runs)} RUN facts.
-/

namespace X86.AlignProbeTheorems
open X86

/-- RBX ≡ {k} (mod {n}), as `hwprobe/align_probe.c` sets it (`_Alignas({n}) buf`, `RBX = buf + {k}`). -/
def probeRbx (s : Cpu) : Prop := (s.regs.get .rbx).toNat % {n} = {k}

/-- `probeRbx` can hold: the default state with RBX = {k} meets it (an inhabitant for the vacuity census, D519). -/
theorem probeRbx_sat : probeRbx {{ ({{}} : Cpu) with regs := ({{}} : Cpu).regs.set .rbx {k} }} := by
  unfold probeRbx; decide

/-- That state. Each FAULT theorem below is applied at it, at its row's own length, so that none is vacuous (D638). -/
abbrev probe0 : Cpu := {{ ({{}} : Cpu) with regs := ({{}} : Cpu).regs.set .rbx {k} }}
""", LEMMAS.format(), "/-! ## The addresses: unaligned at each row, aligned at its twin -/", ""]
    for d in (unal, twin):
        for nm in sorted(d):
            out += [d[nm], ""]
    out += ["/-! ## The FAULT rows -/", ""]
    for f in faults:
        out += [f, ""]
    out += ["/-! ## The RUN rows: the side condition that keeps each from its near theorem -/", ""]
    for f in runs:
        out += [f, ""]
    if silent:
        out += ["-- RUN rows with no side-condition fact (the gate's reason):"] + silent + [""]
    if control_run:
        r, term, disp, t = ctl
        un, _ = addr_fact(t["pred"], disp, False)
        out += [f"/-- CONTROL (--control-run): {r['name']} is a RUN row; `{t['name']}` must NOT apply to it. -/",
                f"theorem {r['name']}_control (s : Cpu) (len : Nat) (h : Live s) (hR : probeRbx s) :",
                f"    step ⟨{term}, len⟩ s = s.halt (.byDesign", f"      \"{t['reason']}\") := by",
                f"  apply {t['qual']} <;>", f"    first | exact h | exact {un} s _ hR | rfl", ""]
    out += ["end X86.AlignProbeTheorems"]
    return "\n".join(out).split("\n")


def check_bytes(raw, want):
    """`--check`'s comparison, BYTE FOR BYTE: the tracked module's bytes against `--emit`'s exact output (its lines, each
    ended by a newline, in UTF-8). ⛔ Until 2026-12-06 `--check` read the file in TEXT mode, which turns CRLF into LF, and
    `compare` forgave a missing final newline, so a CRLF copy and a truncated last line both passed a check that said
    "byte for byte" (the helm's L3 on #240). `compare` still names the first differing LINE when the lines differ."""
    emitted = ("\n".join(want) + "\n").encode("utf-8")
    if raw == emitted:
        return []
    return compare(raw.decode("utf-8", "replace"), want) or [
        f"{GENERATED}: the same lines as --emit's output but not its bytes ({len(raw)} B against {len(emitted)} B): "
        f"a line ending, the final newline or the encoding differs"]


def compare(text, want):
    got = text.split("\n")
    if got and got[-1] == "":
        got = got[:-1]
    if got == want:
        return []
    bad = [q for q in range(max(len(got), len(want))) if q >= len(got) or q >= len(want) or got[q] != want[q]]
    return [f"{GENERATED}: {len(bad)} line(s) differ from --emit's output, first at line {bad[0] + 1}"
            + (f" (got {got[bad[0]][:80]!r})" if bad[0] < len(got) else " (the file is shorter)")]


# ── the selftest ───────────────────────────────────────────────────────────────────────────────────────────────────

def selftest(root):
    real = load(root)

    def drive(label, path, old, new, want_rc, *want):
        files = dict(real)
        if path is not None:
            if files[path].count(old) < 1:
                print(f"  ⛔ arm {label}: the mutation's anchor {old!r} is not in {path} (a stale arm)")
                return False
            files[path] = files[path].replace(old, new, 1)
        try:
            fs, _, _ = check(files)
            rc, text = (1 if fs else 0), "\n".join(fs)
        except Refused as e:
            rc, text = 2, str(e)
        ok = rc == want_rc and all(w in text for w in want)
        print(f"  {'ok ' if ok else '⛔ '} arm {label}: rc {rc}" + ("" if ok else f" (wanted {want_rc}, {want!r}): {text[:300]}"))
        return ok

    arms = [
        ("control (the tree as it is)", None, None, None, 0),
        ("a FAULT row named by a register constructor", TSV, "sqrtps\tvsqrtpsm", "sqrtps\tvsqrtps", 1,
         "FAULT row sqrtps"),
        ("a RUN row declared narrowing", TSV, "cvtps2pd\tvcvtpkm .ps2pd", "cvtps2pd\tvcvtpkm .pd2ps", 1,
         "RUN row cvtps2pd"),
        ("a row with no line", TSV, "pabsb\tvabsm .b\n", "", 1, "row pabsb has no line"),
        ("a line for no row", TSV, "pabsb\tvabsm .b\n", "pabsb\tvabsm .b\nbogus\tvloadnt\n", 1,
         "bogus is declared"),
        # The needle is the ADDRESS finding's own text: buf + 0 also puts the VEX.256 twins at 0x30, unaligned under
        # the 32-byte rule, so the twin check reds this arm too, and a needle naming only the row passed with the
        # address check deleted (the no-address-check mutant survived it).
        ("RBX 32-aligned (buf + 0)", PROBE, "(uintptr_t)(buf + 16)", "(uintptr_t)(buf + 0)", 1,
         "FAULT row vmovdqa_yl", "RBX+0x20 is aligned under alignedVex true"),
        ("an aligned kind declared unaligned (vector AND side condition)", TSV, "movdqa_ld\tvload .dqa",
         "movdqa_ld\tvload .dqu", 1, "vector movdqa_load_m", "k.aligned = false at .dqu"),
        ("a statement no row reaches (kent's plant: a trusted class re-declared)", TSV, "pabsb\tvabsm .b",
         "pabsb\tvloadnt", 1, "vabsm_unaligned_faults is reached by no FAULT row"),
        ("a two-kind side condition false (psllb has no encoding)", TSV, "psllw\tvshiftm .sll .w16",
         "psllw\tvshiftm .sll .w8", 1, "vshiftEncodable op w = false at .sll .w8", "FAULT row psllw"),
        ("a kind predicate the gate cannot find", SYNTAX, "def CvtKind.widens : CvtKind → Bool",
         "def CvtKind.widensX : CvtKind → Bool", 2, "CvtKind.widens"),
        ("a scalar compare declared packed", TSV, "cmpss\tvcmpm true false", "cmpss\tvcmpm false false", 1,
         "RUN row cmpss"),
        ("ROWS empty", PROBE, "static const struct row ROWS[] = {", "static const struct row ROWS[] = {};\n"
         "static const struct row UNUSED[] = {", 2, "ZERO rows"),
        ("a LOCK prefix on a FAULT row", PROBE, 'F(addpd, "66 0f 58 43 08")', 'F(addpd, "f0 66 0f 58 43 08")', 1,
         "FAULT row addpd"),
        ("the twin displacement unaligned", PROBE, "ROWS[r].at_a[i] == 0x10", "ROWS[r].at_a[i] == 0x18", 1,
         "faults the aligned TWIN"),
        ("the vector cross-check alone (op is a variable)", TSV, "addps\tvparithm .add false",
         "addps\tvparithm .mul false", 1, "vector addps_m0"),
    ]
    arms += [
        ("the anchor arm alone (pabsb has no vector)", TSV, "pabsb\tvabsm .b", "pabsb\tvabsm .w", 1,
         "anchor mk_vexsilj_anchors:x_pabsb_m"),
        ("the CVTPD2PS alias removed (two constructors for one instruction)", TSV,
         "@alias\tvcvtpd2psm\tvcvtpkm .pd2ps\td436_vcvtpkm_pd2ps_is_landed\n", "", 1,
         "anchor mk_cvt_anchors:x_cvtpd2ps_m"),
        ("an alias naming no lemma", TSV, "\td436_vcvtpkm_pd2ps_is_landed\n", "\td436_nope\n", 1, "is no theorem"),
        # D479: the alias's lemma must STATE the step equation; the TSV's line before D479 named a lane-function lemma.
        ("an alias naming a lemma that is no step equation (the pre-D479 line)", TSV,
         "\td436_vcvtpkm_pd2ps_is_landed\n", "\tcvtpkAll_pd2ps\n", 1, "does not state"),
        ("an alias whose step lemma equates other classes", TSV, "\tvcvtpkm .pd2ps\td436_",
         "\tvcvtpkm .dq2ps\td436_", 1, "does not state"),
        # D469: a record laid out over two lines (its `instr` on the next line) is READ, so a disagreeing one reds; the
        # old one-line reader skipped it and stayed CLEAN.
        ("a two-line vector record is read (kent's LOW on D463's code)", VECTORS,
         "instr := ⟨.vload .dqu .x0 { base := some .rbx, disp := 8 }, 5⟩",
         "instr := ⟨.vload .dqa .x0 { base := some .rbx, disp := 8 }, 5⟩", 1, "vector movdqu_load_unal"),
        ("an unreadable vector on a row's opcode key REFUSES", VECTORS,
         "instr := ⟨.vload .dqu .x0 { base := some .rbx, disp := 8 }, 5⟩",
         "instr := ⟨.no_such_ctor .x0, 5⟩", 2, "movdqu_load_unal"),
    ]
    # ⭐ D638: a statement that does not say why is not read as one that does, and an @other-set line is followed.
    th = "X86/Theorems.lean"
    evl = "@other-set\tevexload_unaligned_faults\tmk_evexmov_rows\tl\n"
    arms += [
        ("a theorem put back to `stopped = true` REFUSES", th,
         "step ⟨.vsqrtpsm d ea, len⟩ s = s.halt (.byDesign\n      \"a Type-4 128-bit memory operand at an address that is not "
         "16-byte aligned (#GP(0))\")", "(step ⟨.vsqrtpsm d ea, len⟩ s).stopped = true", 2, "vsqrtpsm_unaligned_faults",
         "does not say why"),
        ("a reason that is no #GP(0) REFUSES", th, "\"movntdqa at an address that is not 16-byte aligned (#GP(0))\"",
         "\"movntdqa at an address that is not 16-byte aligned\"", 2, "vloadnt_unaligned_faults", "(#GP(0))"),
        ("a stop filed as unimplemented REFUSES", th, "step ⟨.vabsm k d ea, len⟩ s = s.halt (.byDesign",
         "step ⟨.vabsm k d ea, len⟩ s = s.halt (.unimplemented", 2, "vabsm_unaligned_faults", "does not say why"),
        ("the EVEX load's @other-set line removed", TSV, evl, "", 1, "evexload_unaligned_faults is reached by no FAULT row"),
        ("an @other-set line for no theorem", TSV, evl, evl + "@other-set\tnope_unaligned_faults\tmk_evexmov_rows\tl\n", 1,
         "nope_unaligned_faults, which is no alignment theorem"),
        ("an @other-set line for a theorem set AS reaches", TSV, evl,
         evl + "@other-set\tvabsm_unaligned_faults\tmk_evexmov_rows\tl\n", 1, "vabsm_unaligned_faults, and a row of set AS"),
        ("an @other-set shape with no FAULT row", TSV, evl, evl.replace("\tl\n", "\tr\n"), 1, "no FAULT row of shape r"),
        # reader-gemini on 7e913242 (MED-3): the line was followed to the rows and never back to the theorem
        ("the EVEX load's @other-set line sent to the store's rows", TSV, evl, evl.replace("\tl\n", "\ts\n"), 1,
         "evexload_unaligned_faults is about evex.load"),
        ("the EVEX store's @other-set line sent to the load's rows", TSV, evl.replace("evexload", "evexstore").replace("\tl\n", "\ts\n"),
         evl.replace("evexload", "evexstore"), 1, "evexstore_unaligned_faults is about evex.store"),
        ("…and its theorem made to ask another alignment", th, "(hl : ea.lock = false) (hk : k.aligned = true) (hso : k.storeOnly = false)\n    (hU : alignedEvex vl (",
         "(hl : ea.lock = false) (hk : k.aligned = true) (hso : k.storeOnly = false)\n    (hU : aligned16 (", 1, "by aligned16"),
        ("an @other-set module the gate cannot read REFUSES", TSV, evl, evl.replace("mk_evexmov_rows", "mk_nope_rows"), 2,
         "mk_nope_rows"),
        ("a side condition that is false at a row (paddb's kind declared one with no legacy form)", TSV, "paddb\tvbinm .addb",
         "paddb\tvbinm .shufb", 1, "k.xmmTaken = false at .shufb"),
    ]
    results = [drive(*a) for a in arms]
    for label, gap in (("a blank line", "\n"), ("a blank line and a comment", "\n  -- why\n"), ("nothing", "")):
        got = kind_fn({"X86/T.lean": "def foo : K → Bool\n  | .a => true\n" + gap + "  | .b => false\n\ndef bar : K → Bool\n  | .c => true\n"}, "foo", 1)
        ok = got == [((".a",), True), ((".b",), False)]
        print(f"  {'ok ' if ok else '⛔ '} arm kind_fn with {label} between two arms keeps both, and stops at the next definition"
              + ("" if ok else f": {got}"))
        results.append(ok)
    # Two arms on functions, not files. ⛔ opcode_key at the PINSRW/PEXTRW opcodes (0F C4 / 0F C5), which a reader that
    # takes any C4/C5 before the ModRM as VEX mis-keys (D467); and an anchor generator that cannot be read REFUSES.
    for label, got, want in (("modrm_at: 66 0F 3A 0F (PALIGNR) puts the ModRM at +4",
                              modrm_at([0x66, 0x0F, 0x3A, 0x0F, 0x43, 0x08, 0x04]), 4),
                             ("modrm_at: C4 (3-byte VEX) puts the ModRM at +4",
                              modrm_at([0xC4, 0xE2, 0x79, 0x00, 0xC1]), 4),
                             ("opcode_key: 66 0F C4 is PINSRW, not VEX", opcode_key([0x66, 0x0F, 0xC4, 0x03, 0x05]),
                              "66 0f c4"),
                             ("opcode_key: 66 0F C5 is PEXTRW, not VEX", opcode_key([0x66, 0x0F, 0xC5, 0xC1, 0x05]),
                              "66 0f c5")):
        ok = got == want
        print(f"  {'ok ' if ok else '⛔ '} arm {label}: {got!r}" + ("" if ok else f" (wanted {want!r})"))
        results.append(ok)
    # D479: the summary prints the residue it READ. From D463 to D479 it printed the literal `RBX ≡ {k} mod {n}`.
    k0, n0 = probe_rbx(real[PROBE])
    summary = check(dict(real))[2]
    ok = f"RBX ≡ {k0} mod {n0}; " in summary and "{" not in summary
    print(f"  {'ok ' if ok else '⛔ '} arm the summary prints the residue it read (RBX ≡ {k0} mod {n0})"
          + ("" if ok else f": {summary[-160:]!r}"))
    results.append(ok)
    # ⭐ D479: `--check` (the tracked module is the generator's output), control first, then each way it goes stale.
    want = module(real)
    try:
        with open(os.path.join(root, GENERATED), "rb") as f:
            text = f.read().decode("utf-8")
    except OSError as e:
        text = f"<{GENERATED} unreadable: {e}>"
    fault_line = next((ln for ln in want if ln.startswith("theorem ") and "_faults (s : Cpu)" in ln), None)
    wits = sum(1 for ln in want if "_faults_witness : " in ln)
    ok = wits == sum(1 for ln in want if "_faults (s : Cpu)" in ln) > 0
    print(f"  {'ok ' if ok else '⛔ '} arm every FAULT theorem has its witness ({wits})")
    results.append(ok)
    moved = dict(real)
    moved[PROBE] = moved[PROBE].replace("(uintptr_t)(buf + 16)", "(uintptr_t)(buf + 48)", 1)
    for label, got_text, want_lines, want_red in (
            ("--check control: the tracked module is --emit's output", text, want, False),
            ("--check: a FAULT theorem's line changed", text.replace("first | exact h |", "first | exact h | trivial |", 1),
             want, True),
            ("--check: a FAULT theorem's statement line dropped", text.replace((fault_line or "\0") + "\n", "", 1), want,
             True),
            ("--check: the GENERATED marker lost", text.replace(GEN_MARK, "--", 1), want, True),
            ("--check: an input moved (RBX = buf + 48), so the tracked module is stale", text, module(moved), True),
            # ⭐ the helm's L3 on #240 (12-06): BYTES, not lines. Both passed the text-mode check before.
            ("--check: the same lines with CRLF endings (a Windows checkout)", text.replace("\n", "\r\n"), want, True),
            ("--check: the final newline dropped", text[:-1] if text.endswith("\n") else text + "x", want, True)):
        red = bool(check_bytes(got_text.encode("utf-8"), want_lines))
        ok = red == want_red and got_text is not None
        print(f"  {'ok ' if ok else '⛔ '} arm {label}: {'red' if red else 'clean'}" + ("" if ok else " (wrong)"))
        results.append(ok)
    global ANCHOR_SOURCES
    saved = ANCHOR_SOURCES
    ANCHOR_SOURCES = saved + (("mk_no_such_anchors", ("OPS",), 0, 1, lambda G, o: None),)
    try:
        anchors(root, constructors(real[SYNTAX]))
        ok, text = False, "no refusal"
    except Refused as e:
        ok, text = "mk_no_such_anchors" in str(e), str(e)
    finally:
        ANCHOR_SOURCES = saved
    print(f"  {'ok ' if ok else '⛔ '} arm an anchor generator that cannot be read REFUSES" + ("" if ok else f": {text[:200]}"))
    results.append(ok)
    n = sum(results)
    verdict = "OK" if all(results) else "FAIL"
    print(f"check_align_probe_theorems --selftest: {verdict} ({n} of {len(results)} arms, the control first)")
    return 0 if all(results) else 1


def generated_main(argv):
    try:
        if "--control-run" in argv or "--control-rbx0" in argv:
            want = module(load(ROOT), rbx=0 if "--control-rbx0" in argv else None, control_run="--control-run" in argv)
        else:
            want = module(load(ROOT))
    except Refused as e:
        print(f"check_align_probe_theorems: REFUSED — {e}")
        return 2
    if "--check" not in argv:
        print("\n".join(want))
        return 0
    path = os.path.join(ROOT, GENERATED)
    if not os.path.exists(path):
        print(f"⛔ {GENERATED} does not exist: run --emit > {GENERATED}")
        return 1
    with open(path, "rb") as f:
        bad = check_bytes(f.read(), want)
    for b in bad:
        print("⛔ " + b)
    if not bad:
        print(f"✅ {GENERATED} carries --emit's output byte for byte ({len(want)} lines). TRANSPORT only: the kernel "
              f"applies the matches when the module builds.")
    return 1 if bad else 0


if __name__ == "__main__":
    if "--selftest" in sys.argv[1:]:
        sys.exit(selftest(ROOT))
    if {"--emit", "--check", "--control-run", "--control-rbx0"} & set(sys.argv[1:]):
        sys.exit(generated_main(sys.argv[1:]))
    sys.exit(run(ROOT))
