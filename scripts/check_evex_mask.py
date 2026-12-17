#!/usr/bin/env python3
"""Z2-3a (D571): THE MASKING LAYER'S GATE (`EvexOp.dstZ?` and `EvexOp.mxcsr` in `X86/EvexElem.lean`, read against
`stepEvex` in `X86/Semantics.lean`).

`stepEvexMask` steps a form by `stepEvex`, unchanged, and then rewrites ONE register, the one `dstZ?` names, at the
length `dstZ?` names. It refuses an MXCSR form (`mxcsr`). Both tables are hand-written over 87 arms, so each is read here
against the step it describes. Comments and string literals are stripped first: `withSimd` and `setZmmEvex` appear in
both, and a comment that names a call is not the call.

  D1 WRITE     for every `stepEvex` arm, the vector writes its body makes: `setZmmEvex <len> <reg>` and
               `setZmmEvex128 <reg>` (= `setZmmEvex .l128` of the value zero-extended, `setZmmEvex128_eq`). An arm
               with exactly one (len, reg) pair must have the `dstZ?` row `some (len, reg)`, the register read by its
               POSITION in the constructor (both patterns bind the constructor's fields in order). An arm with none must
               have `none`. DECLARED, printed beside the verdict: an arm whose write is not its destination's length
               (`pmovdn`: it writes `.l512` with zeros above a len/2-len/8-bit result) or is conditional on a field
               (`movg`: a GPR or an XMM by `toXmm`) has `none`, and is listed by name below; any other disagreement
               is RED.
  D2 MXCSR     every `withSimd` call in `stepEvex` lies inside an arm `mxcsr` marks `true`, and every arm marked `true`
               contains one. RED both ways.
  D3 ROWS      every constructor of `EvexOp` (from `X86/Syntax.lean`) has a row in both tables and an arm in
               `stepEvex`, each once. Lean's exhaustiveness already refuses a missing row (no catch-all: A1 of
               `check_evex_elem.py` reads this file); this arm says which, by name.

  check_evex_mask.py              the verdict (rc 0 CLEAN, 1 RED, 2 REFUSED: a file did not parse)
  check_evex_mask.py --selftest   each arm against a plant that must red it, and the real tree as the control

LANE. Personal lane, public sources only.  See CLAUDE.md.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DECLARED = {"pmovdn": "writes .l512 over a len/2-len/8-bit result: its VL is not an EVEX length",
            "movg": "a GPR or an XMM destination, by the toXmm field"}


def strip(src):
    """Lean source with comments and string literals blanked (newlines kept, so line numbers survive)."""
    src = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), src, flags=re.S)
    src = re.sub(r'"(?:[^"\\\n]|\\.)*"', '""', src)
    return re.sub(r"--[^\n]*", "", src)


def block(src, head):
    """The text of the top-level definition that starts with `head`, up to the next top-level declaration."""
    i = src.find(head)
    if i < 0:
        raise ValueError(f"no `{head}`")
    m = re.search(r"\n(?=(?:@\[[^\]]*\]\s*)?(?:def|theorem|private|abbrev|instance|structure|inductive|namespace|end|/--)\b)",
                  src[i + len(head):])
    return src[i: i + len(head) + (m.start() if m else len(src))]


def constructors(syntax):
    body = block(syntax, "inductive EvexOp where")
    return [(m.group(1), m.group(2)) for m in re.finditer(r"^\s+\| (\w+)((?: \([^)]*\))*)", body, re.M)]


def fields(binders):
    """Field names in order: `(dst src : ZReg) (imm : BitVec 8)` -> ['dst', 'src', 'imm']."""
    out = []
    for grp in re.findall(r"\(([^)]*)\)", binders):
        out += grp.split(":")[0].split()
    return out


def arms(body, start_re):
    """[(names, pattern-args-by-name, text)] for each top-level `| .c args | .d args => text` arm of a match."""
    out, cur = [], None
    for line in body.split("\n"):
        m = re.match(start_re, line)
        if m:
            if cur:
                out.append(cur)
            head, _, rest = line.partition("=>")
            pats = [p.strip() for p in head.split("|") if p.strip().startswith(".")]
            cur = ([(p.split()[0][1:], p.split()[1:]) for p in pats], rest)
        elif cur:
            cur = (cur[0], cur[1] + "\n" + line)
    if cur:
        out.append(cur)
    return out


def table_rows(evexelem, head):
    body = block(evexelem, head)
    rows = {}
    for pats, text in arms(body, r"^  \| \."):
        for name, args in pats:
            if name in rows:
                raise ValueError(f"{head}: `{name}` has two rows")
            rows[name] = (args, text.strip())
    return rows


def step_arms(sem):
    body = block(sem, "@[simp] def stepEvex (e : EvexOp)")
    out = {}
    for pats, text in arms(body, r"^  \| \.[a-z0-9]+"):
        for name, args in pats:
            if name in out:
                raise ValueError(f"stepEvex: `{name}` has two arms")
            out[name] = (args, text)
    return out


def writes(text):
    w = set()
    for m in re.finditer(r"setZmmEvex128\s+(\w+)", text):
        w.add((".l128", m.group(1)))
    for m in re.finditer(r"setZmmEvex\s+(\.l128|\.l256|\.l512|\w+)\s+(\w+)", text):
        w.add((m.group(1), m.group(2)))
    return w


def check(syntax, evexelem, sem):
    """(red findings, notes). Raises ValueError when a file does not parse."""
    syntax, evexelem, sem = strip(syntax), strip(evexelem), strip(sem)
    ctors = constructors(syntax)
    names = [c for c, _ in ctors]
    fld = {c: fields(b) for c, b in ctors}
    dst = table_rows(evexelem, "def EvexOp.dstZ? : EvexOp → Option (EvexLen × ZReg)")
    mx = table_rows(evexelem, "def EvexOp.mxcsr : EvexOp → Bool")
    st = step_arms(sem)
    red, notes = [], []
    if len(names) < 80:
        raise ValueError(f"EvexOp read {len(names)} constructors (fewer than 80): the parser, not the tree")
    for tbl, what in ((dst, "dstZ?"), (mx, "mxcsr"), (st, "stepEvex")):
        miss = [c for c in names if c not in tbl]
        extra = [c for c in tbl if c not in names]
        if miss or extra:
            red.append(f"D3 {what}: missing {miss} extra {extra}")
    compared = 0
    for c in names:
        if c not in dst or c not in st:
            continue
        compared += 1
        args, text = dst[c]
        sargs, body = st[c]
        w = writes(body)
        m = re.match(r"some \((\.l128|\.l256|\.l512|\w+), (\w+)\)$", text)
        if text == "none":
            if w and c not in DECLARED:
                red.append(f"D1 {c}: dstZ? is none but the arm writes {sorted(w)}")
            elif c in DECLARED:
                notes.append(f"DECLARED {c}: none ({DECLARED[c]})")
            continue
        if not m:
            red.append(f"D1 {c}: dstZ? row not read: {text!r}")
            continue
        ln, reg = m.group(1), m.group(2)
        if len(w) != 1:
            red.append(f"D1 {c}: dstZ? is some ({ln}, {reg}) but the arm writes {sorted(w) or 'no vector register'}")
            continue
        (wl, wr), = w
        pos = [i for i, a in enumerate(args) if a == reg]
        if len(pos) != 1 or pos[0] >= len(sargs):
            red.append(f"D1 {c}: dstZ?'s register `{reg}` is not one position of its pattern {args}")
            continue
        if sargs[pos[0]] != wr:
            red.append(f"D1 {c}: dstZ? names field {pos[0]} ({fld[c][pos[0]] if pos[0] < len(fld[c]) else '?'}), "
                       f"the arm writes `{wr}` (field {sargs.index(wr) if wr in sargs else '?'})")
        lpos = [i for i, a in enumerate(args) if a == ln]
        want = ln if ln.startswith(".") else (sargs[lpos[0]] if len(lpos) == 1 and lpos[0] < len(sargs) else None)
        if want != wl:
            red.append(f"D1 {c}: dstZ? length {ln} (reads as {want}), the arm writes at {wl}")
    for c in names:
        if c not in mx or c not in st:
            continue
        val = mx[c][1]
        has = bool(re.search(r"\bwithSimd\b", st[c][1]))
        if val not in ("true", "false"):
            red.append(f"D2 {c}: mxcsr row not read: {val!r}")
        elif has and val != "true":
            red.append(f"D2 {c}: the arm calls withSimd and mxcsr is false")
        elif not has and val == "true":
            red.append(f"D2 {c}: mxcsr is true and the arm calls no withSimd")
    notes.append(f"D1 compared {compared} rows against their arms' writes")
    notes.append(f"read {len(names)} constructors; dstZ? some {sum(1 for c in names if c in dst and dst[c][1] != 'none')}, "
                 f"none {sum(1 for c in names if c in dst and dst[c][1] == 'none')}; mxcsr true "
                 f"{sum(1 for c in names if c in mx and mx[c][1] == 'true')}")
    return red, notes


def read(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as fh:
        return fh.read()


def selftest():
    sy, ee, se = read("X86/Syntax.lean"), read("X86/EvexElem.lean"), read("X86/Semantics.lean")
    fails = []
    red, _ = check(sy, ee, se)
    if red:
        fails.append(f"CONTROL: the real tree must be CLEAN, got {red[:3]}")
    plants = [
        ("a dstZ? row at the wrong length", ee.replace("| .ext32x4 _ dst _ _ => some (.l128, dst)",
                                                       "| .ext32x4 _ dst _ _ => some (.l256, dst)", 1), se, "D1 ext32x4"),
        ("a dstZ? row naming a source", ee.replace("| .shiftv _ len dst _ _ => some (len, dst)",
                                                   "| .shiftv _ len _ dst _ => some (len, dst)", 1), se, "D1 shiftv"),
        ("a register write read as none", ee.replace("| .bcastg _ len dst _ => some (len, dst)",
                                                     "| .bcastg .. => none", 1).replace(
            "| .bcast _ _ len dst _ | .bcastm _ _ len dst _ | .bcastg _ len dst _ => some (len, dst)",
            "| .bcast _ _ len dst _ | .bcastm _ _ len dst _ => some (len, dst)\n  | .bcastg .. => none", 1), se, "D1 bcastg"),
        ("an MXCSR arm marked false", ee.replace("  | .prndscale .. | .prndscalem .. | .pbound14 .. => true\n",
                                                 "  | .prndscale .. | .prndscalem .. => true\n  | .pbound14 .. => false\n", 1),
         se, "D2 pbound14"),
        ("a plain arm marked true", ee.replace("  | .parith .. | .parithm .. | .fma .. | .fmam .. | .cvtpk .. | .cvtpkm .. => true\n",
                                               "  | .parith .. | .parithm .. | .fma .. | .fmam .. | .cvtpk .. | .cvtpkm .. => true\n  | .mullq .. => true\n", 1).replace(
            "| .shiftvw .. | .prot .. | .protm .. | .mullq .. |", "| .shiftvw .. | .prot .. | .protm .. |", 1), se, "D2 mullq"),
        ("a withSimd only in a comment or a string counts for nothing", ee, se.replace(
            "  | .mullq len dst src1 src2 =>",
            "  | .mullq len dst src1 src2 =>\n      -- withSimd s.mxcsr, in a comment\n      let _x := \"withSimd\"", 1), None),
        ("the same withSimd as a CALL reds", ee, se.replace(
            "  | .mullq len dst src1 src2 =>",
            "  | .mullq len dst src1 src2 =>\n      let _x := s.withSimd 0 fun s => s", 1), "D2 mullq"),
    ]
    for what, e2, s2, want in plants:
        if e2 == ee and s2 == se:
            fails.append(f"plant `{what}` did not apply (its anchor moved)")
            continue
        r, _ = check(sy, e2, s2)
        if want is None:
            if r:
                fails.append(f"plant `{what}` must stay CLEAN, got {r[:2]}")
        elif not any(x.startswith(want) for x in r):
            fails.append(f"plant `{what}` must red `{want}`, got {r[:3] or 'CLEAN'}")
    # the stripper: a comment or a string naming a call is not the call
    t = strip('x -- withSimd here\n/- setZmmEvex .l512 dst -/ y "withSimd" z')
    if "withSimd" in t or "setZmmEvex" in t:
        fails.append("strip() left a call named in a comment or a string")
    for f in fails:
        print("SELFTEST FAIL:", f)
    print(f"check_evex_mask selftest: {'FAIL' if fails else 'PASS'} ({len(plants)} plants, 1 control, 1 stripper arm)")
    return 1 if fails else 0


def main():
    if sys.argv[1:] == ["--selftest"]:
        return selftest()
    if sys.argv[1:]:
        print(f"check_evex_mask: unknown argument(s) {sys.argv[1:]}; REFUSED", file=sys.stderr)
        return 2
    try:
        red, notes = check(read("X86/Syntax.lean"), read("X86/EvexElem.lean"), read("X86/Semantics.lean"))
    except (ValueError, OSError) as e:
        print(f"check_evex_mask: REFUSED: {e}")
        return 2
    for n in notes:
        print(n)
    for r in red:
        print("RED", r)
    print(f"check_evex_mask: {'RED' if red else 'CLEAN'} ({len(red)} finding(s)). Sees: the vector writes `setZmmEvex` "
          f"and `setZmmEvex128` and the `withSimd` calls in `stepEvex`'s own arms; not a write made by a helper the arm "
          f"calls, which it does not open.")
    return 1 if red else 0


if __name__ == "__main__":
    sys.exit(main())
