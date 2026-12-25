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
  D4 STORE     Z2-3b (D579): a masked store is stepped, then its bytes are written again as a select, which is right only
               if `stepEvex`'s `.store` arm makes exactly ONE memory write, `writeEvex <len> a (s.getZmm <src>)` at
               `a := <ea>.addr s nr`. `stepEvexMask`'s memory branch must name `.store`, D5's two forms and no other, make one
               memory write itself, at the same length, address and source (fields read by POSITION), take its old bytes
               from `s` (the state BEFORE the step) and its new ones from the register, merge (`false`), and return a
               halted step as it is. RED on any other text. Both branches (the register one too) must step
               `e.maskAlign w (s.getK k)`, D579 §7's alignment rule, and nothing else.
  D5 VSIB      Z2-7 (D581): a gather and a scatter are not a select after a step, so `stepEvex`'s arm for them must be a plain
               #UD halt that writes nothing, and the memory branch must hand every field, the state BEFORE any step included,
               to `stepEvexGather` and `stepEvexScatter` in order. The first must make ONE vector write (`setZmmEvex len dst`),
               no memory write, and halt #UD on `z` and on `dst = a.index`; the second ONE memory write inside its fold, at
               `a.addr idxQ s j`, no vector write, and halt #UD on `z`. Each must clear `k` whole (`setK k 0`), once.

  check_evex_mask.py              the verdict (rc 0 CLEAN, 1 RED, 2 REFUSED: a file did not parse)
  check_evex_mask.py --selftest   each arm against a plant that must red it, and the real tree as the control

LANE. Personal lane, public sources only.  See CLAUDE.md.
"""
import os
import re
import sys

import portable

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# D673: constructor -> (exactly the writes that it excuses, the reason). It was the reason alone, so an entry excused any write, and one
# whose constructor was gone, or needed no excuse, was silent.
DECLARED = {"pmovdn": ({(".l512", "dst")}, "writes .l512 over a len/2-len/8-bit result: its VL is not an EVEX length"),
            "movg": ({(".l128", "x")}, "a GPR or an XMM destination, by the toXmm field")}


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


MEMW = r"\b(?:writeEvex|writeMem128|writeMem|writeDown|writeOperand)\b"


def store_arm(sem, st):
    """D4's findings: the `.store` arm of `stepEvex` against `stepEvexMask`'s memory branch."""
    red = []
    flat = lambda x: " ".join(x.split())
    if "store" not in st:
        return ["D4 store: stepEvex has no `.store` arm"]
    args, text = st["store"]
    text = flat(text)
    m = re.search(r"\(s\.writeEvex (\w+) a \(s\.getZmm (\w+)\)\)\.setRip nr", text)
    a = re.search(r"let a := (\w+)\.addr s nr", text)
    n = len(re.findall(MEMW, text))
    if n != 1 or not m or not a:
        return [f"D4 store: stepEvex's arm makes {n} memory write(s), not the one `writeEvex <len> a (s.getZmm <src>)`"]
    try:
        want = tuple(args.index(x) for x in (m.group(1), a.group(1), m.group(2)))
    except ValueError:
        return [f"D4 store: stepEvex's arm names a field outside its pattern {args}"]
    body = block(sem, "def stepEvexMask ")
    i = body.find("| none => match e with")
    j = body.find("| some (len, r) =>", i)
    if i < 0 or j < 0:
        return ["D4 store: stepEvexMask's memory branch (`| none => match e with` … `| some (len, r) =>`) not found"]
    br = body[i:j]
    heads = re.findall(r"^\s+\| (\.\w+[^=\n]*|_) =>", br, re.M)
    if [h.split()[0] for h in heads] != [".store", ".gather", ".scatter", "_"]:
        return [f"D4 store: stepEvexMask's memory branch steps {heads}; D4 reads `.store`, D5 `.gather` and `.scatter`, then "
                "comes the named halt"]
    margs = heads[0].split()[1:]
    k = br.index("| _ =>")
    arm, rest = flat(br[:br.index("| .gather")]), flat(br[k:])
    if re.search(MEMW, rest) or "s.halt (.unimplemented" not in rest:
        red.append("D4 store: the memory branch's catch-all is not a plain named halt")
    g = re.search(r"let a := (\w+)\.addr s nr let s' := stepEvex \(e\.maskAlign w \(s\.getK k\)\) s nr if s'\.ms\.isSome then s' "
                  r"else s'\.writeEvex (\w+) a \(maskSelect w (\w+) \(s\.getK k\) false \(s\.readEvex (\w+) a\) "
                  r"\(s\.getZmm (\w+)\)\)$", arm)
    if not g or len(re.findall(MEMW, arm)) != 1:
        return red + ["D4 store: the masked store's text is not step, then one `writeEvex` of `maskSelect` over `s`'s bytes"]
    ea, l1, l2, l3, src = g.groups()
    if not (l1 == l2 == l3) or l1 not in margs or ea not in margs or src not in margs:
        return red + [f"D4 store: the masked store's lengths or fields disagree: {g.groups()} over {margs}"]
    got = (margs.index(l1), margs.index(ea), margs.index(src))
    if got != want:
        red.append(f"D4 store: the masked store reads fields {got} (len, ea, src), stepEvex's arm {want}")
    steps = re.findall(r"stepEvex (\([^\n]*?\)|\w+) s nr", body)
    if steps != ["(e.maskAlign w (s.getK k))"] * 2:
        red.append(f"D4 store: stepEvexMask steps {steps}, not `e.maskAlign w (s.getK k)` in both branches")
    if not re.search(r"if z then s\.halt \(\.illegalOperands", arm):
        red.append("D4 store: `z` does not halt #UD")
    return red


def vsib_arms(sem, st):
    """D5's findings: the gathers and scatters, forwarded whole and each with its own writes."""
    red = []
    flat = lambda x: " ".join(x.split())
    for c in ("gather", "scatter"):
        text = flat(st[c][1]) if c in st else ""
        if not re.fullmatch(r"s\.halt \(\.illegalOperands \"\"\)", text):
            red.append(f"D5 {c}: stepEvex's arm is not a plain #UD halt: {text[:80]!r}")
    br = flat(block(sem, "def stepEvexMask "))
    for want in ("| .gather _ idxQ dataQ len dst a => stepEvexGather k z idxQ dataQ len dst a s nr |",
                 "| .scatter _ idxQ dataQ len a src => stepEvexScatter k z idxQ dataQ len a src s nr |"):
        if want not in br:
            red.append(f"D5 {want.split()[1][1:]}: stepEvexMask does not hand its fields on in order")
    body = {c: flat(block(sem, f"def stepEvex{c.capitalize()} ")) for c in ("gather", "scatter")}
    for c, vec, mem in (("gather", 1, 0), ("scatter", 0, 1)):
        b = body[c]
        got = (len(re.findall(r"\bsetZmmEvex(?:128)?\b", b)), len(re.findall(MEMW, b)))
        if got != (vec, mem):
            red.append(f"D5 {c}: {got[0]} vector and {got[1]} memory write(s), not {vec} and {mem}")
        if re.findall(r"\.setK (\w+ \w+)", b) != ["k 0"]:
            red.append(f"D5 {c}: the opmask is not cleared whole, once")
        if not re.search(r"if z then s\.halt \(\.illegalOperands", b):
            red.append(f"D5 {c}: `z` does not halt #UD")
    if "s.setZmmEvex len dst v" not in body["gather"]:
        red.append("D5 gather: the write is not `setZmmEvex len dst v` on the input state")
    if "else if dst = a.index then s.halt (.illegalOperands" not in body["gather"]:
        red.append("D5 gather: a destination that is the index does not halt #UD")
    if "(a.addr idxQ s j)" not in body["gather"] or "(a.addr idxQ s j)" not in body["scatter"]:
        red.append("D5 scatter: an element's address is not read from the input state")
    return red


def check(syntax, evexelem, sem, declared=DECLARED):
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
    red += [f"D1 DECLARED {c}: no arm of that name with `none` in dstZ?" for c in declared if c not in st or dst.get(c, ("", ""))[1] != "none"]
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
            want, why = declared.get(c, (set(), ""))
            if set(w) != want:
                red.append(f"D1 {c}: dstZ? is none but the arm writes {sorted(w)}" + (f"; DECLARED {sorted(want)}" if want else ""))
            elif why:
                notes.append(f"DECLARED {c}: none ({why})")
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
    d4 = store_arm(sem, st)
    red += d4
    if not d4:
        notes.append("D4 read the masked store against stepEvex's `.store` arm: one write, same length, address and source")
    d5 = vsib_arms(sem, st)
    red += d5
    if not d5:
        notes.append("D5 read the gathers and scatters: forwarded whole, one vector or one memory write, the opmask cleared once")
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
    red, notes = check(sy, ee, se)
    if red:
        fails.append(f"CONTROL: the real tree must be CLEAN, got {red[:3]}")
    # what a clean run says that it read, and each declared exception by its name (row 550, item 117)
    said = [n for n in notes if n.startswith(("DECLARED ", "D4 read", "D5 read"))]
    if len(said) != len(DECLARED) + 2 or not all(any(n.startswith(f"DECLARED {c}: ") for n in said) for c in DECLARED):
        fails.append(f"CONTROL: a clean run must name D4, D5 and each DECLARED entry, got {said}")
    plants = [
        ("a dstZ? row at the wrong length", ee.replace("| .ext32x4 _ dst _ _ => some (.l128, dst)",
                                                       "| .ext32x4 _ dst _ _ => some (.l256, dst)", 1), se, "D1 ext32x4"),
        ("a dstZ? row naming a source", ee.replace("| .shiftv _ len dst _ _ => some (len, dst)",
                                                   "| .shiftv _ len _ dst _ => some (len, dst)", 1), se, "D1 shiftv"),
        ("a register write read as none", ee.replace("| .bcastg _ len dst _ => some (len, dst)",
                                                     "| .bcastg .. => none", 1).replace(
            "| .bcast _ _ len dst _ | .bcastm _ _ len dst _ | .bcastg _ len dst _ => some (len, dst)",
            "| .bcast _ _ len dst _ | .bcastm _ _ len dst _ => some (len, dst)\n  | .bcastg .. => none", 1), se, "D1 bcastg"),
        ("an MXCSR arm marked false", ee.replace("  | .prndscale .. | .prndscalem .. | .pbound14 .. | .pgetexp .. | .pgetexpm .. => true\n",
                                                 "  | .prndscale .. | .prndscalem .. | .pgetexp .. | .pgetexpm .. => true\n  | .pbound14 .. => false\n", 1),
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
        # Z2-3b (D579), D4: each clause against the edit it exists for.
        ("the store arm writes another length", ee, se.replace(
            "else (s.writeEvex len a (s.getZmm src)).setRip nr", "else (s.writeEvex .l512 a (s.getZmm src)).setRip nr", 1),
         "D4 store"),
        ("the store arm makes a second memory write", ee, se.replace(
            "else (s.writeEvex len a (s.getZmm src)).setRip nr",
            "else ((s.writeMem .b a 0).writeEvex len a (s.getZmm src)).setRip nr", 1), "D4 store"),
        ("the masked store takes its old bytes AFTER the step", ee, se.replace(
            "false (s.readEvex len a) (s.getZmm src))", "false (s'.readEvex len a) (s.getZmm src))", 1), "D4 store"),
        ("a masked load steps its form without the alignment rule", ee, se.replace(
            "let s' := stepEvex (e.maskAlign w (s.getK k)) s nr\n            if s'.ms.isSome then s'\n            else s'.setZmmEvex",
            "let s' := stepEvex e s nr\n            if s'.ms.isSome then s'\n            else s'.setZmmEvex", 1), "D4 store"),
        ("the masked store's old and new are swapped", ee, se.replace(
            "false (s.readEvex len a) (s.getZmm src))", "false (s.getZmm src) (s.readEvex len a))", 1), "D4 store"),
        ("the masked store zeroes instead of merging", ee, se.replace(
            "(s.getK k) false (s.readEvex len a)", "(s.getK k) true (s.readEvex len a)", 1), "D4 store"),
        ("the masked store's fields are bound in another order", ee, se.replace(
            "          | .store _ len ea src =>\n              if z then", "          | .store len _ ea src =>\n              if z then", 1),
         "D4 store"),
        ("`{z}` on a store no longer halts", ee, se.replace(
            'if z then\n                s.halt (.illegalOperands', 'if z then\n                s.halt (.unimplemented', 1), "D4 store"),
        ("a second form joins the memory branch unread", ee, se.replace(
            "          | _ =>\n              s.halt (.unimplemented s!\"{e.mnemonic}: an opmask on a form without a vector",
            "          | .ext32x4m _ ea src _ => s.writeEvex .l128 (ea.addr s nr) (s.getZmm src)\n          | _ =>\n"
            "              s.halt (.unimplemented s!\"{e.mnemonic}: an opmask on a form without a vector", 1), "D4 store"),
        # Z2-7 (D581), D5: each clause against the edit it exists for.
        ("an unmasked gather no longer halts #UD", ee, se.replace(
            '      s.halt (.illegalOperands "an EVEX gather or scatter with no opmask',
            '      s.halt (.unimplemented "an EVEX gather or scatter with no opmask', 1), "D5 gather"),
        ("the gather's index and data widths are handed on swapped", ee, se.replace(
            "=> stepEvexGather k z idxQ dataQ len", "=> stepEvexGather k z dataQ idxQ len", 1), "D5 gather"),
        ("the scatter is stepped from another state", ee, se.replace(
            "=> stepEvexScatter k z idxQ dataQ len a src s nr", "=> stepEvexScatter k z idxQ dataQ len a src (s.setK k 0) nr", 1),
         "D5 scatter"),
        ("the gather keeps its opmask", ee, se.replace(
            "((s.setZmmEvex len dst v).setK k 0).setRip nr", "(s.setZmmEvex len dst v).setRip nr", 1), "D5 gather"),
        ("the gather writes another length", ee, se.replace(
            "((s.setZmmEvex len dst v).setK k 0)", "((s.setZmmEvex .l512 dst v).setK k 0)", 1), "D5 gather"),
        ("a gather onto its own index runs", ee, se.replace(
            "  else if dst = a.index then s.halt (.illegalOperands", "  else if dst = a.index then s.halt (.unimplemented", 1), "D5 gather"),
        ("`{z}` on a scatter no longer halts #UD", ee, se.replace(
            'if z then s.halt (.illegalOperands "a scatter with', 'if z then s.halt (.unimplemented "a scatter with', 1), "D5 scatter"),
        ("the scatter reads its addresses from the state it is writing", ee, se.replace(
            "t.writeMem (if dataQ then .q else .d) (a.addr idxQ s j)", "t.writeMem (if dataQ then .q else .d) (a.addr idxQ t j)", 1),
         "D5 scatter"),
        ("the scatter writes twice an element", ee, se.replace(
            "        t.writeMem (if dataQ then .q else .d)", "        (t.writeMem .b 0 0).writeMem (if dataQ then .q else .d)", 1),
         "D5 scatter"),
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
    # D673: a declared exception stands for one constructor and its writes, exactly
    moved = se.replace("(s.setZmmEvex .l512 dst (vpmovdnAux", "(s.setZmmEvex .l256 dst (vpmovdnAux", 1)
    exceptions = [
        ("an entry for no constructor", {**DECLARED, "nosuch": ({(".l512", "dst")}, "x")}, se, "D1 DECLARED nosuch"),
        ("an entry for one that needs none", {**DECLARED, "shiftv": ({("len", "dst")}, "x")}, se, "D1 DECLARED shiftv"),
        ("an entry with another write", {**DECLARED, "pmovdn": ({(".l256", "dst")}, "x")}, se, "D1 pmovdn"),
        ("the arm of an entry writes another length", DECLARED, moved, "D1 pmovdn"),
        ("no entry", {k: v for k, v in DECLARED.items() if k != "movg"}, se, "D1 movg"),
    ]
    if moved == se:
        fails.append("plant `the arm of an entry` did not apply (its anchor moved)")
    for what, decl, s2, want in exceptions:
        r, _ = check(sy, ee, s2, decl)
        if len(r) != 1 or not r[0].startswith(want):
            fails.append(f"exception `{what}` must red `{want}` alone, got {r[:3] or 'CLEAN'}")
    # the stripper: a comment or a string naming a call is not the call
    t = strip('x -- withSimd here\n/- setZmmEvex .l512 dst -/ y "withSimd" z')
    if "withSimd" in t or "setZmmEvex" in t:
        fails.append("strip() left a call named in a comment or a string")
    # D782: a red run begins with its first finding, and the notes stand below it
    import contextlib
    import io
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        rc = verdict(["D1 movg: x", "D4 y"], ["a note"])
    said = portable.printed(out.getvalue())
    if rc != 1 or not said[0].startswith("FAIL X86/EvexElem.lean: D1 movg: x (and 1 more). ") or said[1:4] != ["a note", "RED D1 movg: x", "RED D4 y"]:
        fails.append(f"a red run must begin with its first finding, got {said[:4]}")
    for f in fails:
        print("SELFTEST FAIL:", f)
    print(f"check_evex_mask selftest: {'FAIL' if fails else 'PASS'} ({len(plants)} plants, {len(exceptions)} exceptions, 1 control, 1 stripper arm, 1 of the first line)")
    return 1 if fails else 0


@portable.finding_first
def verdict(red, notes):
    if red:
        portable.first_line("X86/EvexElem.lean", red[0], "Make its row and the arm in X86/Semantics.lean agree", len(red) - 1)
    for n in notes:
        print(n)
    for r in red:
        print("RED", r)
    print(f"check_evex_mask: {'RED' if red else 'CLEAN'} ({len(red)} finding(s)). Sees: the vector writes `setZmmEvex` "
          f"and `setZmmEvex128` and the `withSimd` calls in `stepEvex`'s own arms, and the `.store` arm's one memory write "
          f"against the masked store's; not a write made by a helper the arm calls, which it does not open.")
    return 1 if red else 0


def main():
    portable.strict_flags(__file__)  # the one refusal check_flag_strictness reads; the test below is exact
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
    return verdict(red, notes)


if __name__ == "__main__":
    sys.exit(main())
