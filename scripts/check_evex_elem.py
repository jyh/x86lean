#!/usr/bin/env python3
"""Z4-0 (D555): THE EVEX ELEMENT-WIDTH TABLE'S GATE (`X86/EvexElem.lean`, `EvexOp.elem`).

The table is what Z2's masking layer and Z4-B's broadcast reader both read: the opmask's granularity and the
broadcast element of every `EvexOp` arm.  A missing row is the defect this gate exists for, and Lean already refuses
one, PROVIDED no arm is a catch-all.  So the arms, each a red of its own:

  A1 NO-CATCHALL   no match arm in `X86/EvexElem.lean` whose pattern is `_` or a bare variable.  Then a new `EvexOp`
                   arm, or a new constructor of a kind the table reads, is a BUILD ERROR until it has a row.
  A2 EMIT          the table's rows, printed by Lean from `EvexElem.samples` (one `EvexOp` per arm x kind x Bool),
                   through `lean_route`.  Zero rows, or a count that disagrees with the emitter's own, is REFUSED (2).
  A3 ARMS          every `EvexOp` constructor, and every constructor of every inductive type an `EvexOp` argument
                   reaches (derived from `X86/Syntax.lean` and `X86/Basic.lean`, never a hand list), occurs in an
                   emitted sample.  The types no row reads are EXCLUDED and printed.
  A4 POPULATION    every mnemonic the census credits at AVX-512 has a `form` row.  The population is DERIVED (D575): what
                   `demand_census.evex_credits` reads from `_decide`, the census's one decision, over every AVX-512 bucket,
                   so a credit added to the census is in it by construction.  EXCLUDED and printed, by the `Model` set
                   holding them (`A4_EXCLUDED`): `kmov` (D567 §7), `kcmp` (D573 §9) and `ksel` (D574 §8), credited on the
                   census's EVEX line but never an `EvexOp`: the VEX-encoded opmask moves (`KOp`) have no element width to
                   have a row for, a result into a mask (`KCmp`) carries its width in its own constructor, asked by A11 and
                   refereed per mnemonic by set BX, and so does a select (`KSel`: `BlendM.ew` or its own `ew`), by set BY.  An exclusion
                   that excludes nothing is RED (stale).  Until D575 the population was six tables listed here, so
                   `kselTable` (D574 step 2) was in neither half and A4 read green without seeing its rows.
  A5 X86ISA        the BROADCAST column against ACL2 x86isa's EVEX catalogue (`inst-listing.lisp`, as extracted to
                   `docs/x86isa-evex.tsv`), per mnemonic, as SETS (one mnemonic can have a broadcast form and a
                   form without: `vpsrld zmm, zmm/m512/m32bcst, imm8` beside `vpsrld zmm, zmm, xmm/m128`).
                   An entry's SDM exception class is read as:
                     E4.NB, E4NF.NB        no broadcast      (the SDM's ".nb")
                     E2, E4, E4NF          a broadcast at EVEX.W (W0 32, W1 64, WIG any width)
                     any other class       UNREFEREED        (E3 holds both: `vcvtps2pd` broadcasts, `vaddss` cannot)
                   EXCLUDED by feature, printed: AVX512_4FMAPS and AVX512_4VNNIW (`v4fmaddps zmm, zmm+3, m128`
                   is E2 with no broadcast).
                   RED: a reading the table's set lacks; a table value no reading matches when every entry is
                   refereed; a `noForm` mnemonic x86isa catalogues.  UNREFEREED (printed, not red): the rest, and a
                   mnemonic x86isa does not catalogue at all (VNNI, GFNI, VBMI2, …).
                   ERRATA: six slips in the catalogue (VPABSD, VPSLLQ, VPSRLQ, VPSRAVW, VPSUBUSB, VPSUBUSW), each
                   decided by x86isa's own sibling rows and by LLVM, never by the table, are corrected before the
                   comparison; an erratum that matches no entry is RED (stale).
  A7 LLVM          the BROADCAST set and the `{k1}` set of every mnemonic against LLVM's assembler (`clang`, Intel
                   syntax, registers 16-31 so no template can assemble as VEX): each memory template that assembles
                   is a form; per form, the widths of the `dword`/`qword ptr [rax]{1toN}` spellings it accepts, and
                   whether `{k1}` is accepted.  The one origin that reaches every mnemonic.  RED: any set unequal, a
                   `noForm` mnemonic LLVM assembles, a `form` mnemonic it assembles no EVEX memory form of.
                   ⭐ D581: a gather or scatter (every emitted `EvexOp.gather`/`.scatter`, never a list) has a vector-index
                   memory operand and exists only under an opmask, so its templates carry both; and LLVM must REFUSE
                   the same text with no mask and with `{z}`, the two #UDs `stepEvex` and `stepEvexMask` halt on.
  A8 LOADS         on the MODEL: no row with a broadcast width writes memory (`stepEvexBcst` drops the memory view it
                   steps on); control: every `store` sample reads as a write, or the probe saw nothing and REFUSES.
  A9 SET BR        set BR's committed `{1toN}` widths (`hwprobe/evexbcst_widths.py`, D556) equal the table's.
  A6 EXTRACT       where the x86isa listing is on this machine (`vendor/acl2`, or the main checkout's), the committed
                   extract is re-derived and must be byte-equal.  Absent (a CI runner), the committed extract is
                   used and that is printed.

  A10 XED          the MASK column against Intel XED's instruction tables (extracted to `docs/xed-evex-mask.tsv`, D715), per
                   mnemonic, as SETS: an entry that reads an opmask selects elements of its destination's type, and that
                   type is written in the entry (`REG0=ZMM_R3():w:zu8`).  RED: a width that XED's entries lack, or the
                   reverse; a mnemonic that XED lacks; a `noForm` mnemonic that XED has.  An entry that writes a mask register
                   under an opmask (the EVEX compares) selects bits of its result, one an element compared, so it is read at its
                   SOURCES' type, `k8` to `k64` (D739; no such mnemonic was compared before), and as `k` where two sources differ.
                   Four mnemonics write one and take no opmask (`K_NO_OPMASK`): their answer is `-`, and no width of theirs is asked.
  A11 KCMP         the results into a mask that the model RUNS (`KCmp`, stepped by `stepKCmp`; the table of A10 refuses that arm), against
                   the same extract (D745).  The width is read off what the step DOES, never off the constructor: from k0, at EVEX.512, over
                   seven pairs of sources (`KCMP_PAIRS`: each source one byte over and over), the number of mask bits that hold is the number of elements; and
                   with one bit turned in each of the 64 bytes of a source, one at a time, the mask bit that moves says to which element
                   that byte belongs (every element shows the same of its bytes).  And how much of an element is READ (D745, row 506): over the pairs every byte of
                   it must move the mask, in each source by itself; `kcmp_must` has the predicates that can not show it.  And how much of a BYTE (row 508): of the integer
                   compares and the tests every bit of the low quadword of each source is turned, and each must move the mask bit of its own element at one
                   pair or another; of the float compares, the class tests and the bit shuffle bit 0 of each byte is turned and no other.  And WHAT the mask says
                   (D748, row 514): at each of the pairs every element holds or none does, as the predicate that the mnemonic names has it of
                   those two numbers (`kcmp_holds`); a compare of integers stepped as one of floats passed every rule above.  XED's name is read
                   off the model's mnemonic.  RED: a mask that holds where its predicate does not, or the reverse, a byte that does not move it, a width that is not XED's, two readings of one form
                   that differ, a mask that is not the low 8, 16, 32 or 64 bits, a form that shows no width unless its predicate is always false, a mnemonic that the census credits
                   to `KCmp` and no sample has, a constructor that no sample has, a mnemonic that writes a mask register in XED and is neither
                   asked nor named (`K_NO_FORM`), and a step that halts where its mnemonic is an instruction, or the reverse.

⚠️ WHAT THIS GATE DOES NOT CLAIM.  Until D715 the mask WIDTH had no second origin here: x86isa's classes do not say whether a
form takes `{k}` (VMOVDQA32 is E9NF beside VMOVD), and LLVM reads `{k1}`'s PRESENCE, not its granularity.  D713 found that
158 of the 220 widths of the table are read by no pin, so a wrong one was invisible wherever the form takes no broadcast; A10 is their referee, and Z2's silicon
sets are the second one for the forms that they ask.  A5 sees a broadcast WIDTH only where
EVEX.W is W0 or W1.  The rows are the SDM's, read by hand (D555), and the three other origins are TABLES (x86isa's
catalogue, LLVM's, XED's): none of this is a processor's reading, which Z4-B's silicon set supplies.
A10 compares SETS, one a mnemonic (D719): two forms of one mnemonic whose widths were exchanged would read the same.  No mnemonic has two widths
today, in the table or in XED's.  And it asks the table, not `stepEvexMask`, which reads it.

Usage:
    check_evex_elem.py              the gate (A1-A11)
    check_evex_elem.py --extract-xed DIR SHA    write docs/xed-evex-mask.tsv from XED's `*-isa.xed.txt` files in DIR, taken at commit SHA
    check_evex_elem.py --extract    re-derive docs/x86isa-evex.tsv from the listing
    check_evex_elem.py --selftest   every arm against a plant that must red it, and a control that must not
Exit codes: 0 ok · 1 red · 2 refused (an input is missing or unreadable; never a verdict).
"""
import collections, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

TABLE = os.path.join(ROOT, "X86", "EvexElem.lean")
SYNTAX = [os.path.join(ROOT, "X86", "Syntax.lean"), os.path.join(ROOT, "X86", "Basic.lean")]
EXTRACT = os.path.join(ROOT, "docs", "x86isa-evex.tsv")
XED_EXTRACT = os.path.join(ROOT, "docs", "xed-evex-mask.tsv")
LISTING_REL = os.path.join("books", "projects", "x86isa", "machine", "inst-listing.lisp")

# Types an `EvexOp` argument reaches that NO ROW READS: the table is a function of the arm and its kinds only.
EXCLUDED_TYPES = {
    "EvexLen": "the length: no row reads it (samples fix l512)",
    "ZReg": "a register", "XmmReg": "a register", "GPR": "a register",
    "Ea": "an address", "Operand": "a register or an address",
    "Bool": "both values are enumerated by `samples`; a Bool has no constructor to find in a repr",
    "BitVec": "the imm8",
}
BCAST_CLASSES = {"E2", "E4", "E4NF"}
NB_CLASSES = {"E4.NB", "E4NF.NB"}
EXCLUDED_FEATS = {":AVX512_4FMAPS", ":AVX512_4VNNIW"}

# ⭐ D555 §3: SIX SLIPS IN x86isa's CATALOGUE (six mnemonics, 16 entries), found by A5's first run against the sealed table (a8274bf) and each
# decided by evidence that is NOT the table: x86isa's own sibling rows, and LLVM's assembler and decoder (A7).  x86isa
# executes none of its EVEX entries (D481 §1), so the slips are inert there.  Each erratum names the catalogued entry it
# corrects (mnemonic, a regex over its :EVEX fields, its class) and must match at least one entry: an erratum that
# matches nothing is RED (stale), so an allowance cannot outlive the slip it was written for.
ERRATA = [
    ("VPABSD", r":512 :66 :W1$", "E4", (":W1", ":W0"), None,
     "its own 128 and 256 entries are W0, and W1 is VPABSQ's encoding; LLVM assembles `vpabsd (%rax){1to16}`"),
    ("VPSLLQ", r"^:0F :NDD ", "E4NF.NB", None, "E4NF",
     "the imm8 form (73 /6 ib) carries AVX512BW and .NB as the WORD rows do; VPSRAQ's NDD rows read E4NF AVX512F, and "
     "LLVM assembles `vpsllq $3, (%rax){1to8}`"),
    ("VPSRLQ", r"^:0F :NDD ", "E4NF.NB", None, "E4NF", "as VPSLLQ (73 /2 ib)"),
    ("VPSRAVW", r".", "E4", None, "E4.NB",
     "its siblings VPSLLVW and VPSRLVW are E4.NB, and LLVM refuses `vpsravw (%rax){1to32}` and decodes EVEX.b as <unknown>"),
    ("VPSUBUSB", r".", "E4", None, "E4.NB",
     "its siblings VPSUBSB, VPADDUSB, VPSUBB are E4.NB, and LLVM refuses `{1to64}` (\"Invalid memory broadcast primitive\")"),
    ("VPSUBUSW", r".", "E4", None, "E4.NB", "as VPSUBUSB (siblings VPSUBSW, VPADDUSW E4.NB)"),
]


def apply_errata(ents):
    """(corrected ents, [(erratum name, entries corrected)]).  Raises nothing; a stale erratum is reported by the caller."""
    out = {k: list(v) for k, v in ents.items()}
    used = []
    for name, evre, cls, wfix, newcls, _why in ERRATA:
        k, n = name.lower(), 0
        fixed = []
        for evex, c, feat in out.get(k, []):
            if c == cls and re.search(evre, evex):
                n += 1
                if wfix:
                    evex = evex.replace(*wfix)
                c = newcls or c
            fixed.append((evex, c, feat))
        if k in out:
            out[k] = fixed
        used.append((name, n))
    return out, used
CTOR_NAMES = {"some", "none", "true", "false"}   # constructors spelled without a dot: never a catch-all


class Refused(Exception):
    pass


# ── A1 ─────────────────────────────────────────────────────────────────────────────────────────────────
def strip_comments(src):
    src = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def split_top(s, sep):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == sep and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    out.append(cur)
    return out


def catchalls(src):
    """(arms read, [(line, pattern)]) for every match arm whose pattern, in any scrutinee, is `_` or a bare variable."""
    found, n = [], 0
    for i, line in enumerate(strip_comments(src).split("\n"), 1):
        s = line.strip()
        # Arms: a line that opens with `|`, or the text after `fun` (a one-line `fun | a => … | b => …`).  EVERY arm
        # on the line is read: the text up to its LAST `=>`, split at top-level `|`, each segment's pattern being the
        # part before its own `=>` (a segment with none continues the alternatives of the next).  The first version
        # read only a line's first arm, so `fun | some n => … | _ => …` hid its catch-all (the selftest's control
        # count, 8 where 9 arms are written, is how it showed).
        if s.startswith("|"):
            seg = s
        else:
            m = re.search(r"\bfun\s*(\|.*)$", s)
            if not m:
                continue
            seg = m.group(1)
        if "=>" not in seg:
            continue
        seg = seg[: seg.rindex("=>")]
        for part in split_top(seg, "|")[1:]:
            alt = part.split("=>")[0].strip()
            if not alt:
                continue
            n += 1
            for pat in split_top(alt, ","):
                head = pat.strip().split(" ")[0] if pat.strip() else ""
                if head == "_" or (re.fullmatch(r"[a-z_][A-Za-z0-9_']*", head) and head not in CTOR_NAMES):
                    found.append((i, alt))
    return n, found


# ── A2 ─────────────────────────────────────────────────────────────────────────────────────────────────
# The fifth column is READ ON THE MODEL (Z4-B, D556): does `stepEvex` change the 64 bytes at the form's address, from a
# state whose register is all ones and whose memory is zero?  `stepEvexBcst` drops the memory view it steps on, which is
# right only if no form with a broadcast width writes memory (A8).
EMITTER = """import X86.Semantics
open X86 in
def wm (op : EvexOp) : Bool :=
  let s0 : Cpu := ({} : Cpu).setZmmEvex .l512 (.lo .x0) (BitVec.allOnes 512)
  (stepEvex op s0 0).readEvex .l512 0 != s0.readEvex .l512 0
open X86 in
#eval show IO Unit from do
  IO.println "EVEXELEM-BEGIN"
  for op in EvexElem.samples do IO.println s!"{EvexElem.row op}\t{if wm op then 1 else 0}"
  IO.println s!"EVEXELEM-END {EvexElem.samples.length}"
"""


# The pairs of sources at which A11 steps a result into a mask, each by the byte that its source has everywhere: this list alone, for `kcmpBases` below and the number of fields of a line come from it.
# The last two (row 523) are numbers in order and numbers of opposite signs.  Until then the float pairs were equal numbers or a NaN, so LT with its sources exchanged read as LT does.
KCMP_PAIRS = ((0x00, 0x00), (0x00, 0xFF), (0xFF, 0x00), (0xFF, 0xFF), (0x01, 0x01), (0x00, 0x01), (0x7F, 0x80))
KCMP_BITS = 2 + 3 * len(KCMP_PAIRS)                       # the first of a line's two last fields, which have the bits of each source

# D745 (row 502): the results into a mask, stepped.  A line is the mnemonic, the constructor, and for each of the pairs of sources (`kcmpBases`) three fields: the mask in hex, or
# `halt`; which mask bits move when bit 0 of byte i of the first source is turned (`i:j`, or `i:j+j`; `-` for none); and the same for the second source, in zmm2 and in memory both.
# Row 508: two fields more, for the integer compares and the tests: which mask bits move, at one of the pairs or another, when bit i of the low quadword of each source is turned; `-` for any other form.
KCMP_EMITTER = """
open X86 in
def kcmpSamples : List KCmp :=
  let a : ZReg := .lo .x1
  let b : ZReg := .lo .x2
  let e : Ea := {}
  let L : EvexLen := .l512
  let bs := [false, true]
  let ws : List Size := [.b, .w, .d, .q]
  let ps : List CmpPred := [.eq, .lt, .le, .fls, .neq, .nlt, .nle, .tru, .gt]
  (ps.flatMap fun p => bs.flatMap fun u => ws.flatMap fun w => [KCmp.pcmp p u w L .k1 a b, .pcmpm p u w L .k1 a e]) ++
  (bs.flatMap fun n => ws.flatMap fun w => [KCmp.ptestm n w L .k1 a b, .ptestmm n w L .k1 a e]) ++
  (ws.map fun w => KCmp.pmov2m w L .k1 b) ++
  (bs.flatMap fun d => (List.range 32).flatMap fun p =>
    [KCmp.fcmp d (BitVec.ofNat 5 p) false L .k1 a b, .fcmp d (BitVec.ofNat 5 p) true L .k1 a b, .fcmpm d (BitVec.ofNat 5 p) L .k1 a e]) ++
  [KCmp.pshufbitqmb L .k1 a b, .pshufbitqmbm L .k1 a e] ++
  (bs.flatMap fun d => [KCmp.fpclass d 2 L .k1 b, .fpclassm d 2 L .k1 e])
open X86 in
def kcmpState (a b : BitVec 512) : Cpu :=
  ((({} : Cpu).setZmmEvex .l512 (.lo .x1) a).setZmmEvex .l512 (.lo .x2) b).writeEvex .l512 0 b
def kcmpBases : List (BitVec 512 × BitVec 512) :=
  let every := fun (v : Nat) => BitVec.ofNat 512 v * (BitVec.allOnes 512 / 255#512)
  ([@PAIRS@] : List (Nat × Nat)).map fun (a, b) => (every a, every b)
open X86 in
def kcmpStates : List (Cpu × List Cpu × List Cpu) :=
  kcmpBases.map fun (a, b) =>
    let bit := fun (i : Nat) => (1 : BitVec 512) <<< (8 * i)
    (kcmpState a b, (List.range 64).map fun i => kcmpState (a ^^^ bit i) b, (List.range 64).map fun i => kcmpState a (b ^^^ bit i))
open X86 in
def kcmpMask (c : KCmp) (s : Cpu) : Option (BitVec 64) :=
  let t := stepKCmp .k0 c s 0
  if t.stopped then none else some (t.getK .k1)
open X86 in
def kcmpMoves (c : KCmp) (m : BitVec 64) (l : List Cpu) : String :=
  let f := (l.zip (List.range 64)).filterMap fun (s, i) =>
    match kcmpMask c s with
    | none => some s!"{i}:halt"
    | some n => if n = m then none else some s!"{i}:{"+".intercalate (((List.range 64).filter fun j => (n ^^^ m).getLsbD j).map toString)}"
  if f.isEmpty then "-" else " ".intercalate f
open X86 in
def kcmpInt : KCmp → Bool
  | .pcmp .. | .pcmpm .. | .ptestm .. | .ptestmm .. => true
  | _ => false
open X86 in
def kcmpBitStates : List (Cpu × List Cpu × List Cpu) :=
  kcmpBases.map fun (a, b) =>
    let bit := fun (i : Nat) => (1 : BitVec 512) <<< i
    (kcmpState a b, (List.range 64).map fun i => kcmpState (a ^^^ bit i) b, (List.range 64).map fun i => kcmpState a (b ^^^ bit i))
open X86 in
def kcmpBitMoves (c : KCmp) (l : List (Cpu × List Cpu)) : String :=
  let ms := l.map fun (s, ts) => (kcmpMask c s, ts.map (kcmpMask c))
  let f := (List.range 64).filterMap fun i =>
    let ns := ms.map fun (m, ts) => (m, (ts.getD i none))
    if ns.any fun (m, n) => m.isNone || n.isNone then some s!"{i}:halt" else
      let x : BitVec 64 := ns.foldl (fun x (m, n) => x ||| (m.getD 0 ^^^ n.getD 0)) 0
      if x = 0 then none else some s!"{i}:{"+".intercalate (((List.range 64).filter fun j => x.getLsbD j).map toString)}"
  if f.isEmpty then "-" else " ".intercalate f
open X86 in
#eval show IO Unit from do
  let sts := kcmpStates
  let bits := kcmpBitStates
  IO.println "KCMP-BEGIN"
  for c in kcmpSamples do
    let fs := sts.map fun (s, l, r) =>
      match kcmpMask c s with
      | none => "halt\\t-\\t-"
      | some m => s!"{String.ofList (Nat.toDigits 16 m.toNat)}\\t{kcmpMoves c m l}\\t{kcmpMoves c m r}"
    IO.println s!"{c.mnemonic}\\t{(repr c).pretty 100000}\\t{"\\t".intercalate fs}\\t{if kcmpInt c then kcmpBitMoves c (bits.map fun (s, l, _) => (s, l)) else "-"}\\t{if kcmpInt c then kcmpBitMoves c (bits.map fun (s, _, r) => (s, r)) else "-"}"
  IO.println s!"KCMP-END {kcmpSamples.length}"
""".replace("@PAIRS@", ", ".join(f"({x}, {y})" for x, y in KCMP_PAIRS))


def parse_emission(out):
    if "EVEXELEM-BEGIN" not in out:
        raise Refused("the emitter printed no EVEXELEM-BEGIN marker")
    body = out.split("EVEXELEM-BEGIN", 1)[1]
    m = re.search(r"EVEXELEM-END (\d+)", body)
    if not m:
        raise Refused("the emitter printed no EVEXELEM-END marker")
    rows = []
    for line in body[:m.start()].strip("\n").split("\n"):
        f = line.split("\t")
        if len(f) != 5:
            raise Refused(f"an emitted line has {len(f)} fields, not 5: {line[:120]!r}")
        rows.append(tuple(f))
    if not rows or len(rows) != int(m.group(1)):
        raise Refused(f"{len(rows)} rows read, the emitter counted {m.group(1)}")
    return rows


def emission(text):
    """What Lean prints over `text`, one run through the fleet's route."""
    import lean_route, scratch
    d = scratch.mkdtemp(prefix="x86lean-evexelem-")
    f = os.path.join(d, "EmitEvexElem.lean")
    open(f, "w", encoding="utf-8").write(text)
    r = lean_route.run("lean", [f], cwd=ROOT)
    if r.returncode != 0:
        raise Refused(f"the emitter exited {r.returncode}:\n{(r.stdout + r.stderr)[-2000:]}")
    return r.stdout


def emit():
    """The table's rows alone, for the row generators that import this."""
    return parse_emission(emission(EMITTER))


def parse_moves(f):
    """`0:0 1:0 2:1` -> {0: (0,), 1: (0,), 2: (1,)}; `-` -> {}.  A byte that halts the step has None."""
    if f == "-":
        return {}
    out = {}
    for x in f.split(" "):
        m = re.fullmatch(r"(\d+):(halt|\d+(?:\+\d+)*)", x)
        if not m or int(m[1]) > 63 or int(m[1]) in out:
            raise Refused(f"a mask result's move that is not `byte:bits`, once a byte: {x[:60]!r}")
        out[int(m[1])] = None if m[2] == "halt" else tuple(map(int, m[2].split("+")))
    return out


def parse_kcmp(out):
    """[(mnemonic, constructor, [(mask or None, moves of the first source, of the second)] at the pairs, (the bits of the low quadword of each source and what they move))] of the emitter's second block."""
    b = re.search(r"^KCMP-BEGIN\n(.*?)^KCMP-END (\d+)$", out, re.M | re.S)
    if not b:
        raise Refused("the emitter printed no KCMP block")
    rows = []
    for line in b[1].split("\n")[:-1]:
        f = line.split("\t")
        if len(f) != KCMP_BITS + 2:
            raise Refused(f"a line of the KCMP block has {len(f)} fields, not {KCMP_BITS + 2}: {line[:120]!r}")
        if not all(re.fullmatch(r"halt|[0-9a-f]{1,16}", m) for m in f[2:KCMP_BITS:3]):
            raise Refused(f"a mask that is not hex: {line[:120]!r}")
        rows.append((f[0], f[1], [(None if m == "halt" else int(m, 16), parse_moves(p), parse_moves(q)) for m, p, q in zip(f[2:KCMP_BITS:3], f[3:KCMP_BITS:3], f[4:KCMP_BITS:3])], (parse_moves(f[-2]), parse_moves(f[-1]))))
    if not rows or len(rows) != int(b[2]):
        raise Refused(f"{len(rows)} lines of the KCMP block read, the emitter counted {b[2]}")
    return rows


# ── A3 ─────────────────────────────────────────────────────────────────────────────────────────────────
def inductives(srcs):
    """{type: [(ctor, [arg types])]} for every `inductive T where` in the sources."""
    out = {}
    for src in srcs:
        src = strip_comments(src)
        for m in re.finditer(r"^inductive (\w+) where\n(.*?)(?=^\S|\Z)", src, re.M | re.S):
            ctors = []
            for line in m.group(2).split("\n"):
                s = line.strip()
                if s.startswith("deriving"):
                    break
                for alt in re.findall(r"\|\s*([^|]+)", s):
                    alt = alt.strip()
                    name = alt.split(" ")[0]
                    if not re.fullmatch(r"\w+", name):
                        continue
                    args = []
                    for grp in re.findall(r"\(([^():]+):\s*([^()]+?)\)", alt):
                        t = grp[1].strip().split(" ")[0]
                        args += [t] * len(grp[0].split())
                    ctors.append((name, args))
            out[m.group(1)] = ctors
    return out


def arms_check(reprs, types, root="EvexOp"):
    """([missing], [excluded]) — every constructor of `root` (EvexOp; KCmp for A11) and every constructor of every type reached."""
    blob = "\n".join(reprs)
    missing, excluded, seen, todo = [], {}, set(), [root]
    if root not in types:
        raise Refused(f"`inductive {root}` not found in X86/Syntax.lean")
    while todo:
        t = todo.pop()
        if t in seen:
            continue
        seen.add(t)
        for c, args in types[t]:
            if not re.search(rf"\bX86\.{t}\.{c}\b", blob):
                missing.append(f"{t}.{c}")
            for a in args:
                if a in EXCLUDED_TYPES:
                    excluded[a] = EXCLUDED_TYPES[a]
                elif a in types:
                    todo.append(a)
                else:
                    excluded[a] = "not an inductive in X86/Syntax.lean or X86/Basic.lean"
    return missing, excluded, sorted(seen)


# ── A4 ─────────────────────────────────────────────────────────────────────────────────────────────────
# ⭐ Row 280 (D575): the census credits A4 does NOT ask for a `form` row, keyed by the `Model` set holding them (an attribute
# name, `demand_census.credit_sets`), each with its reason; PRINTED beside A4's verdict so the population it checked is never
# read as the whole credit. An entry that excludes no credited mnemonic is STALE and reds, as an erratum matching no entry
# does (A5): an allowance cannot outlive the table it was written for.
A4_EXCLUDED = {
    "kmov": "D567 §7: VEX-encoded opmask moves (`KOp`, never an `EvexOp`): no element width",
    "kcmp": "D573 §9, D585: results into a mask (`KCmp`, never an `EvexOp`): the element width is its constructor's own `ew` "
            "(`dbl` for an FP compare or class test; the bit shuffle's is the byte), asked by A11 and refereed per mnemonic by sets BX, CE and CG",
    "ksel": "D574 §8: selects (`KSel`, never an `EvexOp`): the element width is `BlendM.ew` or the constructor's own `ew`, "
            "refereed per mnemonic by set BY",
}


def a4_check(forms, model):
    """A4 over a census `Model` and the table's `form` mnemonics -> (population {mnemonic: credits}, Counter of the
    population's AVX-512 buckets, lost, excluded {key: [mnemonics]}, stale [keys]).

    The population is every mnemonic `demand_census.evex_credits` credits in an AVX-512 bucket (asked of `_decide`, the
    census's one decision), minus the members of the `Model` sets `A4_EXCLUDED` names. Until D575 it was six table readers
    listed here, so a new credit was in neither half until a line was added: D574's `kselTable` read green unseen.
    ⚠️ LIMIT: an exclusion is by set membership; that an excluded mnemonic has no `EvexOp` credit elsewhere is the census's
    refusals' to say (`kmov_refusal`, `kcmp_refusal`, `ksel_refusal`), not this function's."""
    import demand_census as dc
    cred = dc.evex_credits(model)
    if not cred:
        raise Refused("A4 read no credited EVEX mnemonic — refusing, not reading zero")
    sets = dc.credit_sets(model)
    excluded = {k: sorted(m for m in cred if m in sets.get(k, ())) for k in A4_EXCLUDED}
    stale = sorted(k for k, v in excluded.items() if not v)
    gone = set().union(*map(set, excluded.values()))
    pop = {m: v for m, v in cred.items() if m not in gone}
    buckets = collections.Counter(e for v in pop.values() for e in {c[0] for c in v})
    return pop, buckets, sorted(set(pop) - set(forms)), excluded, stale


# ── A5 ─────────────────────────────────────────────────────────────────────────────────────────────────
def load_extract(path=EXTRACT):
    if not os.path.isfile(path):
        raise Refused(f"{os.path.relpath(path, ROOT)} is missing (re-derive with --extract)")
    ents = collections.defaultdict(list)
    for line in open(path, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        name, evex, cls, feat = line.rstrip("\n").split("\t")
        ents[name.lower()].append((evex, cls, feat))
    if not ents:
        raise Refused(f"{os.path.relpath(path, ROOT)} has no entries — refusing, not reading zero")
    return ents


def reading(evex, cls, feat):
    """One entry's broadcast reading: 'none', 32, 64, 'any', 'unref' or 'excluded'."""
    if any(f in EXCLUDED_FEATS for f in feat.split()):
        return "excluded"
    if cls in NB_CLASSES:
        return "none"
    if cls in BCAST_CLASSES:
        w = evex.split()
        return 32 if ":W0" in w else 64 if ":W1" in w else "any"
    return "unref"


def compare(table, ents):
    """table: {mnemonic: set of bcast values (int or None), or the string 'noForm'}.  -> (reds, unref, absent, n)"""
    reds, unref, absent = [], [], []
    for m in sorted(table):
        es = ents.get(m, [])
        t = table[m]
        if t == "noForm":
            if es:
                reds.append(f"{m}: the table says noForm, x86isa catalogues {len(es)} EVEX entr{'y' if len(es) == 1 else 'ies'} "
                            f"({', '.join(sorted({e[1] for e in es}))})")
            continue
        if not es:
            absent.append(m)
            continue
        rs = [reading(*e) for e in es]
        ref = [r for r in rs if r not in ("unref", "excluded")]
        for r in sorted(set(ref), key=str):
            ok = (None in t) if r == "none" else (any(isinstance(v, int) for v in t) if r == "any" else r in t)
            if not ok:
                reds.append(f"{m}: x86isa reads {'no broadcast' if r == 'none' else 'a broadcast' if r == 'any' else f'a {r}-bit broadcast'} "
                            f"({', '.join(sorted({e[1] + ' ' + (e[0].split()[-1]) for e in es}))}); the table's set is {sorted(t, key=str)}")
        matched = lambda v: any((r == "none" and v is None) or (r == "any" and v is not None) or r == v for r in ref)
        loose = [v for v in t if not matched(v)]
        if loose:
            if len(ref) == len(rs):
                reds.append(f"{m}: the table's {sorted(loose, key=str)} matches no x86isa entry, and every entry is refereed")
            else:
                unref.append(m)
        elif len(ref) < len(rs):
            unref.append(m)
    return reds, unref, absent


# ── A7 ─────────────────────────────────────────────────────────────────────────────────────────────────
# LLVM's assembler, a third origin (its X86 tables are neither the SDM read by hand nor x86isa's transcription), and the
# only one that reaches every mnemonic: x86isa catalogues no VNNI, GFNI or VBMI2 entry, and its classes leave E3, E5,
# E6, E9NF unrefereed.  Intel syntax names the broadcast ELEMENT (`dword ptr [rax]{1to16}`), so a width is read off the
# accepted spelling, never computed from N and a guessed source length.  Registers 16-31 only: EVEX alone can name
# them, so no plain template can assemble as a VEX form (`vpcmpeqd ymm0, ymm1, [rax]` would).
A7_DS = [("zmm16", "zmm17"), ("ymm16", "ymm17"), ("xmm16", "xmm17"), ("zmm16", "ymm17"), ("zmm16", "xmm17"),
         ("ymm16", "zmm17"), ("ymm16", "xmm17"), ("xmm16", "zmm17"), ("xmm16", "ymm17")]
A7_PLAIN = ["[rax]", "zmmword ptr [rax]", "ymmword ptr [rax]", "xmmword ptr [rax]", "qword ptr [rax]",
            "dword ptr [rax]", "word ptr [rax]", "byte ptr [rax]"]
A7_BAD = ["vpaddd zmm16, zmm17, qword ptr [rax]{1to8}", "vpsadbw zmm16 {k1}, zmm17, [rax]"]
A7_GOOD = ["vpaddd zmm16, zmm17, dword ptr [rax]{1to16}", "vpaddd zmm16 {k1}, zmm17, [rax]"]


def a7_templates():
    """Every memory-operand shape an `EvexOp` memory arm has: (destination, source, memory, imm8) and the stores."""
    out = []
    for D, S in A7_DS:
        out += [f"{{m}} {D}{{K}}, {S}, {{M}}", f"{{m}} {D}{{K}}, {S}, {{M}}, 3"]
    for D in ("zmm16", "ymm16", "xmm16"):
        out += [f"{{m}} {D}{{K}}, {{M}}", f"{{m}} {D}{{K}}, {{M}}, 3"]
    for S in ("zmm17", "ymm17", "xmm17"):
        out += [f"{{m}} {{M}}{{K}}, {S}", f"{{m}} {{M}}{{K}}, {S}, 3",
                f"{{m}} k1{{K}}, {S}, {{M}}", f"{{m}} k1{{K}}, {S}, {{M}}, 3"]
    return out


def a7_assemble(clang, lines):
    """[assembled?] per line, one clang run; refused unless the planted bad lines at the END are both reported and the
    good controls are not (an assembler that stopped early, or a syntax this clang does not read, is not a verdict)."""
    import scratch
    d = scratch.mkdtemp(prefix="x86lean-evexelem-llvm-")
    f = os.path.join(d, "p.s")
    body = [".intel_syntax noprefix"] + A7_GOOD + lines + A7_BAD
    open(f, "w", encoding="utf-8").write("\n".join(body) + "\n")
    r = subprocess.run([clang, "-c", "-target", "x86_64-linux-gnu", "-x", "assembler", f, "-o", os.path.join(d, "p.o")],
                       capture_output=True, text=True)
    bad = {int(x) for x in re.findall(r"p\.s:(\d+):\d+: error", r.stderr)}
    n, g = len(body), len(A7_GOOD)
    if not {n - 1, n} <= bad:
        raise Refused(f"A7: clang did not report the planted bad lines at the end of the batch ({n - 1}, {n}): "
                      f"it stopped early or reads another syntax\n{r.stderr[-800:]}")
    if bad & set(range(2, 2 + g)):
        raise Refused(f"A7: clang refused a good control ({A7_GOOD}): this clang does not read the probe's syntax")
    return [(i + 2 + g) not in bad for i in range(len(lines))]


def a7_probe(clang, mnemonics):
    """{mnemonic: [(form, {bcast widths}, mask?)]} — the EVEX memory forms LLVM assembles, and per form what it accepts."""
    T = a7_templates()
    cand = [(m, ti, M) for m in mnemonics for ti in range(len(T)) for M in A7_PLAIN]
    ok = a7_assemble(clang, [T[ti].format(m=m, K="", M=M) for m, ti, M in cand])
    forms = collections.defaultdict(dict)
    for (m, ti, M), a in zip(cand, ok):
        if a and ti not in forms[m]:
            forms[m][ti] = M
    var = []
    for m, fs in forms.items():
        for ti, M in fs.items():
            var.append((m, ti, None, T[ti].format(m=m, K=" {k1}", M=M)))
            for w in ("dword", "qword"):
                for N in (2, 4, 8, 16):
                    var.append((m, ti, w, T[ti].format(m=m, K="", M=f"{w} ptr [rax]{{1to{N}}}")))
    ok2 = a7_assemble(clang, [v[3] for v in var]) if var else []
    bc, mk = collections.defaultdict(set), {}
    for (m, ti, w, _), a in zip(var, ok2):
        if w is None:
            mk[(m, ti)] = a
        elif a:
            bc[(m, ti)].add(32 if w == "dword" else 64)
    return {m: [(T[ti].format(m=m, K="", M=M), bc[(m, ti)], mk[(m, ti)]) for ti, M in forms[m].items()]
            for m in mnemonics}, len(cand) + len(var)


def a7_vsib(clang, mnemonics):
    """D581: `a7_probe` for the gathers and scatters. ({mnemonic: [(form, {bcast widths}, True)]}, reds, lines). A form is a text
    that assembles under `{k1}`; the same text with no mask, or with `{z}`, must not."""
    cand = [(m, (f"{m} {d}{{K}}, {{M}}" if "gather" in m else f"{m} {{M}}{{K}}, {d}"), f"[rax + {i}]")
            for m in mnemonics for d in ("zmm16", "ymm16", "xmm16") for i in ("zmm17", "ymm17", "xmm17")]
    ok = a7_assemble(clang, [t.format(K=" {k1}", M=M) for _, t, M in cand])
    forms = [c for c, a in zip(cand, ok) if a]
    var = [(m, t, M, w, t.format(K=k, M=M + b)) for m, t, M in forms for w, k, b in
           [("bare", "", ""), ("z", " {k1} {z}", "")] +
           [(w, " {k1}", f"{{1to{n}}}") for w in (32, 64) for n in ((16, 8, 4) if w == 32 else (8, 4, 2))]]
    ok2 = a7_assemble(clang, [v[4] for v in var]) if var else []
    out, reds = {m: [] for m in mnemonics}, []
    for m, t, M in forms:
        mine = [(v, a) for v, a in zip(var, ok2) if v[:3] == (m, t, M)]
        out[m].append((t.format(K=" {k1}", M=M), {v[3] for v, a in mine if a and v[3] in (32, 64)}, True))
        reds += [f"{m}: LLVM assembles `{v[4]}`, a spelling the model halts as #UD" for v, a in mine if a and v[3] in ("bare", "z")]
    return out, reds, len(cand) + len(var)


def a7_compare(table, masks, llvm):
    """table: {m: set of bcast (int|None) or 'noForm'}; masks: {m: set of bool}; llvm: a7_probe's map.  -> reds"""
    reds = []
    for m in sorted(table):
        fs = llvm.get(m, [])
        if table[m] == "noForm":
            if fs:
                reds.append(f"{m}: the table says noForm, LLVM assembles {len(fs)} EVEX form(s): {fs[0][0]}")
            continue
        if not fs:
            reds.append(f"{m}: LLVM assembles no EVEX memory form of a mnemonic the table gives a form")
            continue
        lb = set().union(*[(b if b else {None}) for _, b, _ in fs])
        lm = {k for _, _, k in fs}
        if lb != table[m]:
            reds.append(f"{m}: broadcast LLVM {sorted(lb, key=str)} · table {sorted(table[m], key=str)} "
                        f"(forms: {'; '.join(f for f, _, _ in fs)})")
        if lm != masks[m]:
            reds.append(f"{m}: `{{k1}}` accepted LLVM {sorted(lm)} · table mask present {sorted(masks[m])}")
    return reds


# ── A8 ─────────────────────────────────────────────────────────────────────────────────────────────────
def a8_check(rows):
    """(rows that write, rows with a broadcast width that write, the `store` control rows).  Refused when the control
    fails: every `store` sample must read as a write, or the probe sees no write at all and its silence is no verdict."""
    wrote = [r for r in rows if r[4] == "1"]
    bw = [r for r in wrote if r[2] not in ("-", "noForm")]
    stores = [r for r in rows if r[3].startswith("X86.EvexOp.store ")]
    if not stores or any(r[4] != "1" for r in stores):
        raise Refused(f"A8's control: the {len(stores)} `store` samples must each read as a memory write, and "
                      f"{sum(r[4] != '1' for r in stores)} do not (the probe cannot see a write)")
    return wrote, bw, stores


# ── A9 ─────────────────────────────────────────────────────────────────────────────────────────────────
def a9_check(rows, widths):
    """[(mnemonic, committed width, the table's widths)] that disagree: set BR's committed `{1toN}` widths
    (`hwprobe/evexbcst_widths.py`) against the table's broadcast column.  A mnemonic with no broadcast row reads {}."""
    tw = collections.defaultdict(set)
    for m, _mask, b, _r, _w in rows:
        if b not in ("-", "noForm"):
            tw[m].add(int(b))
    return [(m, w, sorted(tw.get(m, set()))) for m, w in sorted(widths.items()) if tw.get(m, set()) != {w}]


def committed_widths():
    p = os.path.join(ROOT, "hwprobe", "evexbcst_widths.py")
    if not os.path.isfile(p):
        raise Refused("hwprobe/evexbcst_widths.py is missing (set BR's widths, D556)")
    ns = {}
    exec(compile(open(p, encoding="utf-8").read(), p, "exec"), ns)
    if not ns.get("WIDTHS"):
        raise Refused("hwprobe/evexbcst_widths.py has no WIDTHS — refusing, not reading zero")
    return ns["WIDTHS"]


# ── A6 ─────────────────────────────────────────────────────────────────────────────────────────────────
def listing_path():
    import lean_route
    for base in (ROOT, lean_route.main_checkout(ROOT)):
        if base:
            p = os.path.join(base, "vendor", "acl2", LISTING_REL)
            if os.path.isfile(p):
                return p
    return None


def derive_extract(listing):
    acl2 = listing[: -len(LISTING_REL) - 1]
    r = subprocess.run(["git", "-C", acl2, "rev-parse", "HEAD"], capture_output=True, text=True)
    sha = r.stdout.strip() if r.returncode == 0 else "UNKNOWN"
    s = open(listing, encoding="utf-8", errors="replace").read()
    starts = [m.start() for m in re.finditer(r'\(INST "', s)]
    lines = []
    for a, b in zip(starts, starts[1:] + [len(s)]):
        ch = s[a:b]
        ev = re.search(r":EVEX '\(([^)]*)\)", ch)
        if not ev:
            continue
        ex = re.search(r"CHK-EXC :TYPE-([A-Z0-9.]+)", ch)
        ft = re.search(r":FEAT '\(([^)]*)\)", ch)
        name = re.match(r'\(INST "([^"]+)"', ch).group(1)
        if not ex:
            raise Refused(f"x86isa entry {name} has an :EVEX form and no CHK-EXC class")
        lines.append("\t".join([name, " ".join(ev.group(1).split()), ex.group(1),
                                " ".join(ft.group(1).split()) if ft else ""]))
    if not lines:
        raise Refused("the x86isa listing yielded no EVEX entries")
    head = ["# x86isa's EVEX catalogue, derived by `scripts/check_evex_elem.py --extract` (Z4-0, D555). Do not edit.",
            f"# source: github.com/acl2/acl2 {sha} {LISTING_REL.replace(os.sep, '/')}",
            "# licence: BSD-3-Clause, (C) 2015 Regents of the University of Texas (PROVENANCE.md); facts, one per entry",
            f"# columns: mnemonic, the entry's :EVEX fields, its CHK-EXC class, its :FEAT  ({len(lines)} entries)"]
    return "\n".join(head + lines) + "\n"


# ── A10 ────────────────────────────────────────────────────────────────────────────────────────────────
XED_TYPE = re.compile(r"(?:^|:)z?[iuf](8|16|32|64|128)(?=:|$)")
# Every spelling of an operand of the mask kind in the twelve tables (D739): an opmask, or a mask register that is an operand of its own (in ModRM or VEX.vvvv). Any other is REFUSED.
XED_MASK = re.compile(r"REG\d=MASK(?:1|NOT0)\(\):rw?:mskw(?::TXT=ZEROSTR)?")
XED_KREG = re.compile(r"REG\d=MASK_[RBN]\(\):(?:r|w|rw):mskw(?::u(?:8|16|32|64))?(?::TXT=SAESTR)?")
XED_ANSWER = re.compile(r"-|k|k?(?:8|16|32|64)")
# D719: values of the syntax that no instruction spells, under the name of a form that stands. `bcast true .b` would be a floating-point broadcast of a byte;
# the SDM has them for a doubleword and a quadword only (`bcastReg`), and the model gives the value the integer form's name.
# D739: by the VALUE and not by the mnemonic, or a real form that the table refused by mistake would be set aside with them.
NOFORM_BESIDE = {"vpbroadcastb": ("bcast true b", "bcastm true b"), "vpbroadcastw": ("bcast true w", "bcastm true w")}
# Row 503 (gemini on D739): these write a mask register and take no opmask, so XED's answer is `-` and the extract does not show what they write. Named here, for a count of the
# mnemonics that write one missed them. Held to XED at --extract-xed (an entry of this kind with another name, or one of these that is of another kind, is REFUSED) and to the extract by `k_writers`.
K_NO_OPMASK = ("vpmovb2m", "vpmovd2m", "vpmovq2m", "vpmovw2m")
BESIDE_REPR = re.compile(r"X86\.EvexOp\.(\w+) (true|false) \(?X86\.Size\.(\w+)\)?(?= |$)")


def beside_value(rep):
    """`bcast true b` of an emitted row's fourth column, `X86.EvexOp.bcast true (X86.Size.b) …`; None for any other kind of value."""
    m = BESIDE_REPR.match(rep)
    return " ".join(m.groups()) if m else None


def xed_entries(text):
    """[(mnemonic, what its opmask selects)] of one XED table: the width of an element of the destination; `k` and the width of an element of the sources, where the destination is a mask register
    (`k` alone where they have two); or `-` (no opmask)."""
    out = []
    for b in re.findall(r"^\{\n(.*?)^\}", text, re.M | re.S):
        if not re.search(r"^EXTENSION[ \t]*:[ \t]*AVX512EVEX[ \t]*$", b, re.M):
            continue
        names = re.findall(r"^ICLASS[ \t]*:[ \t]*(\S+)", b, re.M)
        if len(names) != 1:
            raise Refused(f"an EVEX entry of XED with {len(names)} ICLASS lines: {b.strip()[:80]!r}")
        name = names[0].lower()
        pats, ops = re.findall(r"^PATTERN[ \t]*:(.*)$", b, re.M), re.findall(r"^OPERANDS[ \t]*:(.*)$", b, re.M)
        if not ops or len(pats) != len(ops):
            raise Refused(f"XED entry {name}: {len(pats)} patterns and {len(ops)} operand lines")
        for o in ops:
            ws = o.split()
            if not ws:
                raise Refused(f"XED entry {name}: an operand line with no operand")
            for w in ws:                              # each operand of the mask kind is the opmask or a mask register, in a spelling that is known
                if ("MASK" in w or "mskw" in w) and not XED_MASK.fullmatch(w) and not XED_KREG.fullmatch(w):
                    raise Refused(f"XED entry {name}: an operand of the mask kind in a spelling that is not read: {w[:80]}")
            masked = any(XED_MASK.fullmatch(w) for w in ws)
            bare = not masked and any(XED_KREG.fullmatch(w) and {"w", "rw"} & set(w.split(":")) for w in ws)
            if bare != (name in K_NO_OPMASK):
                raise Refused(f"XED entry {name}: " + ("it writes a mask register and takes no opmask, and K_NO_OPMASK does not name it" if bare else
                                                       "K_NO_OPMASK names it, and the entry takes an opmask or writes no mask register") + f": {o.strip()[:120]}")
            if not masked:
                out.append((name, "-"))
                continue
            t = XED_TYPE.findall(ws[0])
            wrote = {"w", "rw"} & set(ws[0].split(":"))
            if ws[0].startswith("REG0=MASK_R()") and wrote:
                src = {x for w in ws[1:] if "MASK" not in w and not w.startswith("IMM") for x in XED_TYPE.findall(w) or ["none"]}
                if not src or "none" in src:
                    raise Refused(f"XED entry {name}: no element type read off a source of a result in a mask register: {o.strip()[:120]}")
                out.append((name, "k" + (src.pop() if len(src) == 1 else "")))
                continue
            if len(t) != 1 or not wrote:
                raise Refused(f"XED entry {name}: no element type read off its destination: {o.strip()[:120]}")
            out.append((name, t[0]))
    return out


def derive_xed(d, sha):
    import glob
    import hashlib
    ents, src = collections.defaultdict(set), []
    for f in sorted(glob.glob(os.path.join(d, "*-isa.xed.txt"))):
        raw = open(f, "rb").read()
        es = xed_entries(raw.decode("utf-8"))
        if es:
            src.append(f"{os.path.basename(f)} {hashlib.sha256(raw).hexdigest()[:16]}")
        for m, w in es:
            ents[m].add(w)
    if not ents:
        raise Refused(f"no EVEX entry in {d}")
    head = ["# What the opmask of each EVEX mnemonic selects, by Intel XED's instruction tables, derived by `scripts/check_evex_elem.py --extract-xed` (D715). Do not edit.",
            f"# source: github.com/intelxed/xed {sha} datafiles/; sha256/16 of each file: {' · '.join(src)}",
            "# licence: Apache-2.0 (PROVENANCE.md); facts, one line a mnemonic",
            f"# columns: mnemonic, its entries' answers: the width of an element of the destination; `k` and the width of an element of the sources where the destination is a mask register (`k` alone: its sources have two); `-` for an entry without an opmask  ({len(ents)} mnemonics)"]
    return "\n".join(head + [f"{m}\t{' '.join(sorted(ents[m]))}" for m in sorted(ents)]) + "\n"


def load_xed(path=XED_EXTRACT):
    if not os.path.isfile(path):
        raise Refused(f"{os.path.relpath(path, ROOT)} is missing (derive it with --extract-xed)")
    ents = {}
    for line in open(path, encoding="utf-8"):
        if not line.startswith("#") and line.strip():
            f = line.rstrip("\n").split("\t")
            ws = f[-1].split(" ")
            if len(f) != 2 or not re.fullmatch(r"[a-z0-9_]+", f[0]) or not all(XED_ANSWER.fullmatch(w) for w in ws) or ws != sorted(set(ws)):
                raise Refused(f"{os.path.relpath(path, ROOT)}: a line that is not a mnemonic, one tab and its answers: {line[:80]!r}")
            if f[0] in ents:
                raise Refused(f"{os.path.relpath(path, ROOT)}: two lines for {f[0]}")
            ents[f[0]] = set(ws)
    if not ents:
        raise Refused(f"{os.path.relpath(path, ROOT)} has no entries — refusing, not reading zero")
    return ents


def a10_check(rows, ents, beside=NOFORM_BESIDE):
    """(reds, mnemonics compared, those of them whose every XED entry writes a mask register) of the emitted rows' MASK column. A row is set aside where it refuses a value that `beside` names under its
    mnemonic, and no other row is; a value that is named and that no row refuses is red, and so is a mnemonic that has left the table."""
    table, refused = collections.defaultdict(set), collections.defaultdict(set)
    for r in rows:
        v = beside_value(r[3]) if r[0] in beside and r[1] == "noForm" else None
        if v in beside.get(r[0], ()):
            refused[r[0]].add(v)
        else:
            table[r[0]].add(r[1])
    reds, same, kdst = [], [], []
    for m in sorted(beside):
        lost = [v for v in beside[m] if v not in refused[m]]
        if lost:
            reds.append((m, sorted(table.get(m, ())), f"NOFORM_BESIDE names a value that no row refuses: {', '.join(lost)}"))
        if m not in table:
            reds.append((m, "no form", "NOFORM_BESIDE names it, and no form of it is left beside the value"))
    for m in sorted(table):
        t, x = table[m], ents.get(m)
        if t == {"noForm"}:
            if x:
                reds.append((m, "no EVEX form", sorted(x)))
            continue
        if x is None:
            reds.append((m, sorted(t), "XED has no such mnemonic"))
            continue
        k = all(a[0] == "k" for a in x)               # a result in a mask register: the table's width is that of the elements compared (D739)
        if t != ({a[1:] for a in x} if k else x):     # the whole answers (D719): `-`, `k` or `noForm` beside a width is a difference too
            reds.append((m, sorted(t), sorted(x)))
        else:
            same.append(m)
            kdst += [m] if k else []
    return reds, same, kdst


def k_writers(ents):
    """The mnemonics of the extract that write a mask register under an opmask: those with a `k` answer and no other. REFUSED where a name of K_NO_OPMASK has another answer than `-`."""
    lost = [m for m in K_NO_OPMASK if ents.get(m) != {"-"}]
    if lost:
        raise Refused(f"K_NO_OPMASK names {', '.join(lost)}, whose answer in {os.path.relpath(XED_EXTRACT, ROOT)} is not `-` alone")
    return {m for m, x in ents.items() if all(a[0] == "k" for a in x)}


# ── A11 ────────────────────────────────────────────────────────────────────────────────────────────────
# The mnemonics that write a mask register under a write mask in XED and that the model has no form of: the scalar compares and class tests.
K_NO_FORM = ("vcmpsd", "vcmpss", "vfpclasssd", "vfpclassss")
KC_INT = re.compile(r"vpcmp(eq|lt|le|false|neq|nlt|nle|true|gt)(u?)([bwdq])")
KC_FP = re.compile(r"vcmp(eq|lt|le|unord|neq|nlt|nle|ord|nge|ngt|false|ge|gt|true)(?:_(?:uq|oq|us|os|s))?p([sd])")
KC_SELF = re.compile(r"vptestn?m[bwdq]|vfpclassp[sd]|vpshufbitqmb|vpmov[bwdq]2m")


def kcmp_names(mn):
    """XED's names for a mnemonic of `KCmp`, which objdump's spelling has with the predicate inside.  VPCMPEQ* is VPCMP* at predicate 0, and the model spells the two alike, so `eq` signed has both names.
    VPCMPGT* is signed alone: read unsigned it names no instruction, and has none."""
    m = KC_INT.fullmatch(mn)
    if m:
        if m[1] == "gt":
            return () if m[2] else ("vpcmpgt" + m[3],)
        return ("vpcmp" + m[2] + m[3],) + (("vpcmpeq" + m[3],) if m[1] == "eq" and not m[2] else ())
    m = KC_FP.fullmatch(mn)
    if m:
        return ("vcmpp" + m[2],)
    if KC_SELF.fullmatch(mn):
        return (mn,)
    raise Refused(f"A11: a mnemonic of KCmp that is read as no instruction of XED's: {mn!r}")


def kcmp_counted(bases):
    """(widths by the number of bits that hold, [what is no such mask]).  Each source is one element over and over, so all of them hold or none does."""
    ws, bad = set(), []
    for m, _p, _q in bases:
        n = (m or 0).bit_length()
        if m and (n not in (8, 16, 32, 64) or m != 2 ** n - 1):
            bad.append(f"the mask {m:#x} is not the low 8, 16, 32 or 64 bits")
        elif m:
            ws.add(512 // n)
    return ws, bad


def kcmp_moved(bases):
    """(widths by the mask bit that each byte of a source moves, [what is no such move]).  Not every byte need move it: bit 0 of the top byte of a float of all ones is a bit of its exponent, so that byte
    alone makes a number of the NaN.  But the elements are alike, so the bytes that do are the same ones in each."""
    ws, bad = set(), []
    for _m, *srcs in bases:
        for i, mv in enumerate(srcs):
            if not mv:
                continue
            fit = {w for w in (8, 16, 32, 64) if all(j == (8 * b // w,) for b, j in mv.items())
                   and set(mv) == {b for b in range(64) if b % (w // 8) in {c % (w // 8) for c in mv}}}
            if len(fit) != 1:
                bad.append(f"the {len(mv)} bytes of source {i + 1} that move the mask are not the same bytes of every element of one width")
            ws |= fit
    return ws, bad


def kcmp_constant(mn):
    """`false` or `true` for a compare whose predicate is always that; None for any other mnemonic."""
    m = KC_INT.fullmatch(mn) or KC_FP.fullmatch(mn)
    return m[1] if m and m[1] in ("false", "true") else None


def kcmp_must(mn, n):
    """(the bytes of an element of `n` of the first source, those of the second) whose lowest bit, turned, moves the mask at one of the pairs or another.  Where both sources have 0x01 in every
    byte they are equal numbers, and a byte turned makes its source the smaller one: that shows each byte of each source to every predicate that compares, and the pairs of zeros and ones show them to the
    tests.  Three can not show all: a predicate that is always false or always true; UNORD and ORD, where a byte turned makes a number of the NaN by the exponent's byte alone; and the class test, whose
    first source is none of its own (it is the register that the encoding leaves free)."""
    every, m = set(range(n)), KC_FP.fullmatch(mn)
    if kcmp_constant(mn):
        return set(), set()
    if m and m[1] in ("ord", "unord"):
        return {n - 1}, {n - 1}
    return (set() if mn.startswith("vfpclass") else every), every


KC_ORDER = {"eq": lambda x, y: x == y, "neq": lambda x, y: x != y, "lt": lambda x, y: x < y, "nlt": lambda x, y: x >= y, "le": lambda x, y: x <= y, "nle": lambda x, y: x > y, "gt": lambda x, y: x > y, "ngt": lambda x, y: x <= y,
            "ge": lambda x, y: x >= y, "nge": lambda x, y: x < y, "false": lambda x, y: False, "true": lambda x, y: True, "ord": lambda x, y: True, "unord": lambda x, y: False}


def kcmp_holds(mn, x, y):
    """Does what the mnemonic asks hold of two elements, each the byte `x` or `y` of `KCMP_PAIRS` over and over?  No width comes into it: over and over, 0xFF is -1 or the greatest number, 0x01 is a positive one
    below it, 0x7F a positive and 0x80 a negative one, or the next above it.  As a float 0xFF is a NaN and each other is finite, in the order of its sign and then its magnitude: 0x80 is a small number below zero.
    The class test is the emitter's, class 0x02, +0."""
    m = KC_INT.fullmatch(mn)
    if m:
        return KC_ORDER[m[1]](*((x, y) if m[2] else ((v ^ 0x80) - 0x80 for v in (x, y))))
    m = KC_FP.fullmatch(mn)
    if m:
        how = mn.partition("_")[2][:2]                    # uq, us: true of a NaN; oq, os: false; `s` and nothing leave it to the name
        return KC_ORDER[m[1]](*(v if v < 0x80 else 0x7F - v for v in (x, y))) if 0xFF not in (x, y) else how[0] == "u" if how in ("uq", "us", "oq", "os") else m[1] in ("unord", "neq", "nlt", "nle", "nge", "ngt", "true")
    if mn.startswith("vptest"):
        return (x & y == 0) == mn.startswith("vptestn")
    return y == 0 if mn.startswith("vfpclass") else y >> 7 == 1 if mn.startswith("vpmov") else x >> (y & 7) & 1 == 1


def kcmp_said(mn, bases):
    """[the pairs at which the mask is not what the mnemonic says]: its elements hold where the predicate does not, or the reverse.  How many hold is `kcmp_counted`'s."""
    return [f"at elements of bytes {x:#04x} and {y:#04x} the mask is {m:#x}, and {mn} {'holds' if kcmp_holds(mn, x, y) else 'does not hold'} there"
            for (m, _p, _q), (x, y) in zip(bases, KCMP_PAIRS) if (m != 0) != kcmp_holds(mn, x, y)]


def kcmp_read(mn, n, bases):
    """[what of an element is not read as `kcmp_must` has it].  Each source by itself: a compare that reads one of the two short would be hidden by the other (D745, row 506)."""
    name, bad = lambda q: " ".join(map(str, sorted(q))) or "none", []
    for i, must in enumerate(kcmp_must(mn, n)):
        seen = {b % n for x in bases for b in x[i + 1]}
        if seen != must:
            bad.append(f"of the {n} bytes of an element of source {i + 1} these move the mask: {name(seen)}; and these must: {name(must)}")
    return bad


def kcmp_wants_bits(mn):
    """Is it one of the mnemonics whose every bit is asked: an integer compare whose predicate is not constant, or a test."""
    return bool(KC_INT.fullmatch(mn) or mn.startswith("vptest")) and not kcmp_constant(mn)


def kcmp_whole(mn, w, bits):
    """[what of the low quadword is not read, bit by bit] (row 508).  Bit 0 of each byte shows that a byte is read and not how much of it: a compare that drops the top bit of each element passed.  Asked of
    the integer compares and the tests alone, whose every bit moves the mask at one of the pairs or another; in an element of `w` bits, bit i must move mask bit i // w and no other."""
    whole = kcmp_wants_bits(mn)
    want, bad = {i: (i // w,) for i in range(64)} if whole else {}, []
    for i, got in enumerate(bits):
        off = sorted(b for b in set(want) | set(got) if want.get(b) != got.get(b))
        if off:
            bad.append(f"of the low 64 bits of source {i + 1}, {len(off)} do not move the mask bit of their own element and no other: {' '.join(map(str, off[:8]))}{' ...' if len(off) > 8 else ''}" if whole
                       else f"bits of source {i + 1} move the mask, and this mnemonic is not one whose bits are asked: {' '.join(map(str, off[:8]))}")
    return bad


def a11_check(rows, ents, types, credited):
    """(reds, {XED's name: the width}, {name: the width by count} for which the extract has none, lines that show no width, lines that halt, constructors and types read)."""
    reds, asked, bare, silent, halted = [], {}, {}, 0, 0
    missing, _x, seen = arms_check([r[1] for r in rows], types, "KCmp")
    reds += [(m, "the syntax has it", "no sample has it") for m in missing]
    reds += [(m, "the census credits it to KCmp", "no sample has it") for m in sorted(set(credited) - {r[0] for r in rows})]
    read = collections.defaultdict(set)
    for mn, rep, bases, bits in rows:
        names, stop, form = kcmp_names(mn), [b[0] is None for b in bases], rep.split(" (X86.EvexLen")[0]
        if any(stop) or not names:
            halted += all(stop)
            if names or not all(stop):
                reds.append((mn, form, "the step halts, and it is an instruction" if names else "the step runs, and it names no instruction"))
            continue
        if any(None in mv.values() for _m, *srcs in bases for mv in srcs):
            reds.append((mn, form, "the step halts at some operands"))
            continue
        ctor = re.match(r"X86\.KCmp\.(\w+)", rep)
        if not ctor:
            raise Refused(f"A11: a line whose second field is no constructor of KCmp: {rep[:80]!r}")
        cw, bad = kcmp_counted(bases)
        bad = bad + kcmp_said(mn, bases)
        for name in names:
            x = ents.get(name)
            if x is None:
                reds.append((name, mn, "XED has no such mnemonic"))
            elif x in ({"k"}, {"-"}):
                bare.setdefault(name, set()).update(cw)
            elif not all(re.fullmatch(r"k\d+", a) for a in x):
                reds.append((name, sorted(x), "XED's form writes no mask register"))
            else:
                mw, worse = kcmp_moved(bases)
                read[name, ctor[1]] |= cw | mw
                bad = bad + [w for w in worse if w not in bad]
        # The extract's width, and never the model's.  Two widths at once (no mnemonic has them today) are red below, by the width.
        xw, quiet = {int(a[1:]) for name in names for a in ents.get(name, ()) if re.fullmatch(r"k\d+", a)}, not any(b[0] or b[1] or b[2] for b in bases)
        if len(xw) == 1:
            w = xw.pop()
            bad = bad + kcmp_read(mn, w // 8, bases) + kcmp_whole(mn, w, bits)
        elif quiet and kcmp_constant(mn) != "false":
            bad = bad + [f"it shows no width at any of the {len(KCMP_PAIRS)} pairs, and its predicate is not one that is always false"]
        reds += [(mn, form, b) for b in dict.fromkeys(bad)]
        silent += quiet
    for (name, ctor), ws in sorted(read.items()):
        want = {int(a[1:]) for a in ents[name]}
        if ws != want:
            reds.append((f"{name} ({ctor})", sorted(ws) or "no line shows a width", sorted(want)))
        asked.setdefault(name, set()).update(ws)
    writes_k = k_writers(ents)
    reds += [(m, "XED has it, and it writes a mask register", "it is not asked, and K_NO_FORM does not name it") for m in sorted(writes_k - set(asked) - set(bare) - set(K_NO_FORM))]
    reds += [(m, "K_NO_FORM names it", "the model has a form of it" if m in asked or m in bare else "XED has no such mnemonic") for m in K_NO_FORM if m in asked or m in bare or m not in writes_k]
    return reds, asked, bare, silent, halted, seen


# ── the gate ───────────────────────────────────────────────────────────────────────────────────────────
def gate():
    red = False
    if not os.path.isfile(TABLE):
        raise Refused("X86/EvexElem.lean is missing")
    n, ca = catchalls(open(TABLE, encoding="utf-8").read())
    if n == 0:
        raise Refused("A1 read no match arm in X86/EvexElem.lean")
    if ca:
        red = True
        print(f"⛔ A1 NO-CATCHALL: {len(ca)} catch-all arm(s) in X86/EvexElem.lean (a new arm would land on them silently):")
        for i, p in ca:
            print(f"     line {i}: | {p}")
    else:
        print(f"✅ A1 NO-CATCHALL: {n} arm alternatives read in X86/EvexElem.lean, none `_` or a bare variable")

    said = emission(EMITTER + KCMP_EMITTER)
    rows, krows = parse_emission(said), parse_kcmp(said)
    print(f"✅ A2 EMIT: {len(rows)} rows of the table and {len(krows)} results into a mask, equal to the emitter's own counts")

    types = inductives(open(p, encoding="utf-8").read() for p in SYNTAX)
    missing, excluded, seen = arms_check([r[3] for r in rows], types)
    if missing:
        red = True
        print(f"⛔ A3 ARMS: {len(missing)} constructor(s) occur in no sample: {', '.join(missing)}")
    else:
        nc = sum(len(types[t]) for t in seen)
        print(f"✅ A3 ARMS: all {nc} constructors of {len(seen)} types occur in a sample "
              f"(EvexOp: {len(types['EvexOp'])} arms)")
    for t, why in sorted(excluded.items()):
        print(f"   EXCLUDED {t}: {why}")

    forms = {r[0] for r in rows if r[1] != "noForm"}
    import demand_census as dc
    pop, buckets, lost, a4x, stale = a4_check(forms, dc.model_mnemonics())
    if lost:
        red = True
        print(f"⛔ A4 POPULATION: {len(lost)} credited EVEX mnemonic(s) have no `form` row: {', '.join(lost)}")
    else:
        print(f"✅ A4 POPULATION: all {len(pop)} credited EVEX mnemonics have a `form` row (derived from the census's "
              f"`_decide`, by AVX-512 bucket: {' · '.join(f'{k} {n}' for k, n in sorted(buckets.items()))})")
    for k, v in a4x.items():
        print(f"   EXCLUDED from A4: `Model.{k}` ({len(v)}: {' '.join(v)}) — {A4_EXCLUDED[k]}")
    if stale:
        red = True
        print(f"⛔ A4 STALE EXCLUSION: {', '.join(stale)} exclude(s) no credited mnemonic (no such `Model` set, or none of "
              "its rows is credited): an allowance outliving its table")

    wrote, bw, stores = a8_check(rows)
    if bw:
        red = True
        print(f"⛔ A8 LOADS: {len(bw)} row(s) with a broadcast width WRITE memory on the model (stepEvexBcst would drop "
              f"the write): {', '.join(sorted({r[0] for r in bw}))}")
    else:
        print(f"✅ A8 LOADS: no row with a broadcast width writes memory on the model ({len(wrote)} rows write, all with "
              f"no broadcast; control: all {len(stores)} `store` samples read as writes)")

    cw = committed_widths()
    bad9 = a9_check(rows, cw)
    if bad9:
        red = True
        print(f"⛔ A9 SET BR: {len(bad9)} committed broadcast width(s) differ from the table: {bad9}")
    else:
        print(f"✅ A9 SET BR: hwprobe/evexbcst_widths.py equals the table's broadcast column for all {len(cw)} mnemonics")

    xed = load_xed()
    reds, same, kdst = a10_check(rows, xed)
    if not same:
        raise Refused("A10 compared no mnemonic")
    if reds:
        red = True
        print(f"⛔ A10 XED: {len(reds)} mnemonic(s) whose opmask selects at another width by XED's tables (mnemonic, the table's, XED's):")
        for x in reds:
            print(f"     {x[0]}: {x[1]} · {x[2]}")
    else:
        print(f"✅ A10 XED: the opmask's element width of all {len(same)} mnemonics is that of the destination in XED's tables, or of the sources where the result is a mask")
    print(f"   A10 sets aside the `noForm` of {sum(map(len, NOFORM_BESIDE.values()))} values of the syntax that no instruction spells, beside a form of the same name: {' · '.join(f'{m} ({", ".join(v)})' for m, v in sorted(NOFORM_BESIDE.items()))}")
    writes_k = k_writers(xed)
    print(f"   A10 asks {len(kdst)} of the {len(writes_k)} mnemonics whose EVEX form writes a mask register under a write mask, at their sources' width (the model refuses that arm of the table): {' '.join(kdst)}")

    kreds, asked, bare, silent, halted, kseen = a11_check(krows, xed, types, a4x["kcmp"])
    if not asked:
        raise Refused("A11 compared no mnemonic")
    if kreds:
        red = True
        print(f"⛔ A11 KCMP: {len(kreds)} finding(s) over the results into a mask that the model runs (which, the model's, XED's):")
        for x in kreds:
            print(f"     {x[0]}: {x[1]} · {x[2]}")
    else:
        print(f"✅ A11 KCMP: {len(asked)} of the {len(writes_k)} mnemonics whose EVEX form writes a mask register under a write mask are run by `stepKCmp` at XED's element width, "
              f"read off the mask bits that hold and move, read every byte of an element of each source, and hold at the {len(KCMP_PAIRS)} pairs where the mnemonic does: {' '.join(sorted(asked))}")
    print(f"   {len(krows)} forms stepped at EVEX.512 from k0, every constructor of {' '.join(kseen)} and all {len(a4x['kcmp'])} mnemonics that the census credits to `KCmp` among them; {silent} show no width at any of the {len(KCMP_PAIRS)} pairs of sources (each has a predicate that is always false, or stands above as a finding), {halted} halt (VPCMPGT read unsigned, no instruction)")
    print(f"   ⛔ NO WIDTH IN THE EXTRACT for {len(bare)} that the model runs, so nothing here holds theirs to XED (the model's, by count): {' · '.join(f'{m} {"/".join(map(str, sorted(w))) or "none"}' for m, w in sorted(bare.items()))}")
    print("   ⛔ HOW MUCH OF AN ELEMENT IS READ is not shown by UNORD and ORD (the top byte alone) nor by a predicate that is always false or always true (nothing)")
    print(f"   ⛔ WHAT IS HELD is asked at {len(KCMP_PAIRS)} pairs of sources whose elements are all alike, and at one bit turned in one of the two. Of a turned bit A11 asks THAT the mask moves, not which way, and no pair has a zero of each sign: a float EQ that tells -0 from +0 passes (D805). Nor is a rule seen that is wrong only at two elements that differ in more than one bit")
    whole = sum(bool(kcmp_wants_bits(r[0])) for r in krows if r[2][0][0] is not None)
    print(f"   ⛔ HOW MUCH OF A BYTE is shown for the {whole} integer compares and tests alone, by the bits of the low quadword; of the float compares, the class tests and the bit shuffle one bit of each byte is turned, the lowest")
    print(f"   ⛔ NOT ASKED: {len(K_NO_FORM)} that the model has no form of: {' '.join(K_NO_FORM)}")

    listing = listing_path()
    if listing:
        want = derive_extract(listing)
        have = open(EXTRACT, encoding="utf-8").read() if os.path.isfile(EXTRACT) else None
        if have != want:
            red = True
            print(f"⛔ A6 EXTRACT: docs/x86isa-evex.tsv differs from the listing at {listing} (re-derive with --extract)")
        else:
            print(f"✅ A6 EXTRACT: docs/x86isa-evex.tsv is byte-equal to its derivation from {listing}")
    else:
        print("ⓘ A6 EXTRACT: no x86isa listing on this machine; the committed docs/x86isa-evex.tsv is used as committed")

    ents, used = apply_errata(load_extract())
    stale = [n for n, k in used if k == 0]
    if stale:
        red = True
        print(f"⛔ A5 ERRATA: {len(stale)} erratum(s) match no catalogued entry (stale: the slip is gone or moved): "
              f"{', '.join(stale)}")
    else:
        print(f"✅ A5 ERRATA: {len(used)} x86isa slips corrected, each matching its entries "
              f"({' · '.join(f'{n} {k}' for n, k in used)}; evidence in ERRATA and D555 §3)")
    table = collections.defaultdict(set)
    masks = collections.defaultdict(set)
    nof = collections.defaultdict(int)
    for m, mask, b, _, _w in rows:
        if mask == "noForm":
            nof[m] += 1
        else:
            table[m].add(None if b == "-" else int(b))
            masks[m].add(mask != "-")
    full = {m: v for m, v in table.items()}
    for m in nof:
        if m not in full:
            full[m] = "noForm"
    reds, unref, absent = compare(full, ents)
    excl = sorted({m for m in full if any(reading(*e) == "excluded" for e in ents.get(m, []))})
    if reds:
        red = True
        print(f"⛔ A5 X86ISA: {len(reds)} broadcast disagreement(s) with x86isa's catalogue:")
        for r in reds:
            print(f"     {r}")
    else:
        print(f"✅ A5 X86ISA: no disagreement over {len(full)} mnemonics")
    print(f"   UNREFEREED {len(unref)} (an entry of a class that does not decide it): {', '.join(unref)}")
    print(f"   ABSENT {len(absent)} (x86isa catalogues no EVEX entry): {', '.join(absent)}")
    if excl:
        print(f"   EXCLUDED by feature {len(excl)}: {', '.join(excl)}")

    import shutil
    clang = shutil.which("clang")
    if not clang:
        raise Refused("A7: no `clang` on PATH (the build job has one: check_encodings.py assembles with it)")
    ver = subprocess.run([clang, "--version"], capture_output=True, text=True).stdout.split("\n")[0]
    vs = sorted({r[0] for r in rows if re.match(r"X86\.EvexOp\.(gather|scatter)\b", r[3])} & set(full))
    llvm, nlines = a7_probe(clang, sorted(set(full) - set(vs)))
    vllvm, vreds, nv = a7_vsib(clang, vs)
    llvm.update(vllvm)
    nlines += nv
    lreds = a7_compare(full, masks, llvm) + vreds
    print(f"   A7 D581: {len(vs)} gathers and scatters probed with a vector index under `{{k1}}`: "
          f"{sum(len(v) for v in vllvm.values())} forms, each refused with no mask and with {{z}}" if not vreds else
          f"   A7 D581: {len(vreds)} spelling(s) LLVM should refuse")
    if lreds:
        red = True
        print(f"⛔ A7 LLVM: {len(lreds)} disagreement(s) with {ver}:")
        for r in lreds:
            print(f"     {r}")
    else:
        nf = sum(len(v) for v in llvm.values())
        print(f"✅ A7 LLVM: the broadcast set and the `{{k1}}` set of all {len(full)} mnemonics agree with {ver} "
              f"({nf} EVEX memory forms, {nlines} lines assembled)")
    print("   NOT CHECKED by A7: the mask WIDTH (LLVM reads `{k1}`'s presence, not its granularity; A10 asks XED for it, and Z2's silicon sets referee the forms they run)")
    return 1 if red else 0


# ── selftest ───────────────────────────────────────────────────────────────────────────────────────────
def selftest():
    fails, ran = [], []

    def arm(name, ok):
        print(("✅ " if ok else "⛔ ") + name)
        ran.append(name)
        if not ok:
            fails.append(name)

    ctl = "def f : VShiftW → EvexElem\n  | .w8 => .noForm\n  | .w16 | .w32 => nb 16\n" \
          "def g : Bool → Size → EvexElem\n  | false, .b => nb 8\n  | true, .d => nb 32\n" \
          "  let s : Option Nat → String := fun | some n => toString n | none => \"-\"\n" \
          "def h : EvexOp → EvexElem\n  | .shifti _ w .. | .shiftim _ w .. => shiftImm w\n"
    n, ca = catchalls(ctl)
    arm(f"A1 control: {n} arms (9 written), no catch-all", n == 9 and not ca)
    for plant in ("  | _ => .noForm\n", "  | w => nb 16\n", "  | false, _ => nb 8\n", "  | .ddup | x => nb 64\n",
                  "  let s : Option Nat → String := fun | _ => \"-\"\n",
                  "  let s : Option Nat → String := fun | some n => toString n | _ => \"-\"\n"):
        arm(f"A1 plant {plant.strip()!r} is a catch-all", bool(catchalls(ctl + plant)[1]))
    arm("A1 a catch-all inside a comment is not read", not catchalls(ctl + "  -- | _ => x\n/- | w => y -/\n")[1])

    good = "EVEXELEM-BEGIN\nvpaddd\t32\t32\tX86.EvexOp.bin X86.VBinKind.addd\t0\nEVEXELEM-END 1\n"
    arm("A2 control parses", parse_emission(good) == [("vpaddd", "32", "32", "X86.EvexOp.bin X86.VBinKind.addd", "0")])
    for name, bad in (("no rows", "EVEXELEM-BEGIN\nEVEXELEM-END 0\n"), ("a count mismatch", good.replace("END 1", "END 2")),
                      ("a 4-field row", good.replace("\t32\tX86", "\tX86")), ("no marker", "nothing\n")):
        try:
            parse_emission(bad)
            arm(f"A2 plant {name} is REFUSED", False)
        except Refused:
            arm(f"A2 plant {name} is REFUSED", True)

    types = {"EvexOp": [("bin", ["VBinKind", "EvexLen", "ZReg"]), ("mullq", ["EvexLen"])],
             "VBinKind": [("addd", []), ("addq", [])]}
    rows = [("vpaddd", "32", "32", "X86.EvexOp.bin X86.VBinKind.addd X86.EvexLen.l512"),
            ("vpaddq", "64", "64", "X86.EvexOp.bin X86.VBinKind.addq X86.EvexLen.l512"),
            ("vpmullq", "64", "64", "X86.EvexOp.mullq X86.EvexLen.l512")]
    reps = lambda rs: [r[3] for r in rs]
    miss, exc, _ = arms_check(reps(rows), types)
    arm("A3 control: nothing missing, EvexLen and ZReg excluded", not miss and set(exc) == {"EvexLen", "ZReg"})
    arm("A3 plant: a missing arm", arms_check(reps(rows[:2]), types)[0] == ["EvexOp.mullq"])
    arm("A3 plant: a missing kind", arms_check(reps([rows[0], rows[2]]), types)[0] == ["VBinKind.addq"])
    arm("A3 a prefix is not a match (addq vs addqq)",
        "VBinKind.addq" in arms_check(reps([rows[0], (rows[1][0],) + rows[1][1:3] + (rows[1][3].replace("addq", "addqq"),), rows[2]]), types)[0])

    st = ("vmovdqa32", "32", "-", "X86.EvexOp.store X86.EvexMovKind.dqa32", "1")
    ld = ("vpaddd", "32", "32", "X86.EvexOp.binm X86.VBinKind.addd", "0")
    arm("A8 control: a store writes, a broadcast load does not", not a8_check([st, ld])[1])
    arm("A8 plant: a broadcast row that writes reds", bool(a8_check([st, ld[:4] + ("1",)])[1]))
    for name, rs in (("a store that reads as no write", [st[:4] + ("0",), ld]), ("no store sample", [ld])):
        try:
            a8_check(rs)
            arm(f"A8 plant: {name} is REFUSED", False)
        except Refused:
            arm(f"A8 plant: {name} is REFUSED", True)

    ent = lambda name, ops, ext="AVX512EVEX": "{\nICLASS:      %s\nEXTENSION:   %s\n" % (name, ext) + "".join("PATTERN:    EVV\nOPERANDS:    %s\n" % o for o in ops) + "}\n"
    z = "REG0=ZMM_R3():w:zu8 REG1=MASK1():r:mskw:TXT=ZEROSTR REG2=ZMM_N3():r:zu8 MEM0:r:zd:u8"
    for what, text, want in (
            ("a masked form selects at its destination's type", ent("VPADDB", [z]), [("vpaddb", "8")]),
            ("a pack selects at the narrow type that it writes", ent("VPACKSSDW", ["REG0=XMM_R3():w:dq:i16 REG1=MASK1():r:mskw:TXT=ZEROSTR REG2=XMM_N3():r:dq:i32"]), [("vpackssdw", "16")]),
            ("a store's destination is memory", ent("VEXTRACTI32X4", ["MEM0:w:dq:u32 REG0=MASK1():r:mskw REG1=ZMM_R3():r:zu32 IMM0:r:b"]), [("vextracti32x4", "32")]),
            ("a gather's opmask is read and written", ent("VPGATHERQQ", ["REG0=ZMM_R3():w:zu64 REG1=MASKNOT0():rw:mskw MEM0:r:q:u64"]), [("vpgatherqq", "64")]),
            ("a compare writes a mask register, and is read at its sources' type", ent("VPCMPEQB", ["REG0=MASK_R():w:mskw REG1=MASK1():r:mskw REG2=ZMM_N3():r:zu8 MEM0:r:zd:u8 IMM0:r:b"]), [("vpcmpeqb", "k8")]),
            ("a compare of doublewords", ent("VPCMPD", ["REG0=MASK_R():w:mskw:TXT=SAESTR REG1=MASK1():r:mskw REG2=ZMM_N3():r:zi32"]), [("vpcmpd", "k32")]),
            ("a result in a mask register over two types of source", ent("VPSHUFBITQMB", ["REG0=MASK_R():w:mskw REG1=MASK1():r:mskw REG2=ZMM_N3():r:zu64 REG3=ZMM_B3():r:zu8"]), [("vpshufbitqmb", "k")]),
            ("a form without an opmask", ent("VPSADBW", ["REG0=ZMM_R3():w:zu16 REG1=ZMM_N3():r:zu8"]), [("vpsadbw", "-")]),
            ("a VEX entry is not read", ent("VPADDB", [z], "AVX2"), [])):
        arm(f"A10 {what}", xed_entries(text) == want)
    arm("A10 a mask register that is an operand is no opmask", xed_entries(ent("VPMOVM2B", ["REG0=ZMM_R3():w:zu8 REG1=MASK_B():r:mskw"])) == [("vpmovm2b", "-")])
    for what, text in (("a destination with no type", ent("VPADDB", ["REG0=ZMM_R3():w REG1=MASK1():r:mskw"])),
                       ("an opmask in a spelling that is not read", ent("VPADDB", ["REG0=ZMM_R3():w:zu8 REG1=MASK_NOT0():r:mskw"])),
                       ("another such, beside an entry that is read", ent("VPADDB", [z, z.replace("MASK1()", "MASK7()")])),
                       ("an opmask that is only written", ent("VPADDB", [z.replace(":r:mskw", ":w:mskw")])),
                       ("an opmask with no type", ent("VPADDB", [z.replace(":r:mskw:TXT=ZEROSTR", ":r")])),
                       ("an opmask of another type", ent("VPADDB", [z.replace(":r:mskw", ":r:u64")])),
                       ("a mask register that is an operand, with no type", ent("VPMOVM2B", ["REG0=ZMM_R3():w:zu8 REG1=MASK_B():r"])),
                       ("a destination of a type that is not known", ent("VPADDB", [z.replace("zu8", "zbf16", 1)])),
                       ("a destination that is read alone, of the length `wrd`", ent("VPADDB", [z.replace("REG0=ZMM_R3():w:zu8", "MEM0:r:wrd:u8")])),
                       ("a compare whose source has no type", ent("VPCMPEQB", ["REG0=MASK_R():w:mskw REG1=MASK1():r:mskw REG2=ZMM_N3():r"])),
                       ("a mask register written with no opmask, under a name that K_NO_OPMASK lacks (row 503)", ent("VPMOVX2M", ["REG0=MASK_R():w:mskw REG1=ZMM_B3():r:zu8"])),
                       ("the same, read and written", ent("VPMOVX2M", ["REG0=MASK_R():rw:mskw REG1=ZMM_B3():r:zu8"])),
                       ("a name of K_NO_OPMASK that takes an opmask", ent("VPMOVB2M", ["REG0=MASK_R():w:mskw REG1=MASK1():r:mskw REG2=ZMM_B3():r:zu8"])),
                       ("a name of K_NO_OPMASK that writes a vector", ent("VPMOVB2M", ["REG0=ZMM_R3():w:zu8 REG1=ZMM_B3():r:zu8"])),
                       ("an entry without ICLASS", ent("VPADDB", [z]).replace("ICLASS:      VPADDB\n", "")),
                       ("an entry with two ICLASS lines", ent("VPADDB", [z]).replace("ICLASS:      VPADDB\n", "ICLASS:      VPADDB\nICLASS:      VPADDW\n")),
                       ("an ICLASS line with no name", ent("VPADDB", [z]).replace("ICLASS:      VPADDB\n", "ICLASS:\n")),
                       ("an operand line with no operand", ent("VPADDB", [""])),
                       ("an operand line without a pattern", ent("VPADDB", [z]).replace("PATTERN:    EVV\n", ""))):
        try:
            xed_entries(text)
            arm(f"A10 plant: {what} is REFUSED", False)
        except Refused:
            arm(f"A10 plant: {what} is REFUSED", True)
    arm("A10 control: a mask register written with no opmask is `-` for the four that are named (row 503)",
        [xed_entries(ent(m.upper(), ["REG0=MASK_R():w:mskw REG1=ZMM_B3():r:zu8"])) for m in K_NO_OPMASK] == [[(m, "-")] for m in K_NO_OPMASK])
    kx = {**{m: {"-"} for m in K_NO_OPMASK}, "vpcmpeqb": {"k8"}, "vpshufbitqmb": {"k"}, "vpcmpd": {"k32", "32"}, "vpaddb": {"8"}, "vpmovm2b": {"-"}}
    arm("A10 the writers under an opmask are those with a `k` answer and no other (row 503)", k_writers(kx) == {"vpcmpeqb", "vpshufbitqmb"})
    for what, x in (("has a width in the extract", {**kx, "vpmovq2m": {"k64"}}), ("has a width beside `-`", {**kx, "vpmovq2m": {"-", "64"}}), ("has left the extract", {m: a for m, a in kx.items() if m != "vpmovb2m"})):
        try:
            k_writers(x)
            arm(f"A10 plant: a name of K_NO_OPMASK that {what} is REFUSED", False)
        except Refused:
            arm(f"A10 plant: a name of K_NO_OPMASK that {what} is REFUSED", True)
    X = {"vpaddb": {"8"}, "vpackssdw": {"16"}, "vpcmpeqb": {"k8"}, "vpsadbw": {"-"}, "vpslldq": {"-"}, "vpcmpd": {"k32", "32"}, "vpshufbitqmb": {"k"}}
    T = [("vpaddb", "8", "-"), ("vpackssdw", "16", "32"), ("vpcmpeqb", "8", "-"), ("vpsadbw", "-", "-"), ("vpsignb", "noForm", "noForm")]
    a10 = lambda rs, x, beside={}: a10_check([r if len(r) > 3 else r + ("X86.EvexOp.bin (X86.VBinKind.addb)",) for r in rs], x, beside)
    arm("A10 control: equal, the compare read at its sources' width, a kind without a form passed", a10(T, X) == ([], ["vpackssdw", "vpaddb", "vpcmpeqb", "vpsadbw"], ["vpcmpeqb"]))
    for what, rs, x in (("a width one more", [("vpaddb", "9", "-")], X), ("the source's width for the destination's", [("vpackssdw", "32", "32")], X),
                        ("an opmask on a form that takes none", [("vpsadbw", "64", "-")], X), ("no opmask on a form that takes one", [("vpaddb", "-", "-")], X),
                        ("a compare at another width than its sources' (D739)", [("vpcmpeqb", "16", "-")], X), ("a compare without an opmask", [("vpcmpeqb", "-", "-")], X), ("a compare that is no form", [("vpcmpeqb", "noForm", "noForm")], X),
                        ("a compare whose sources have two widths", [("vpshufbitqmb", "8", "-")], X), ("XED has a vector beside the mask register", [("vpcmpd", "32", "-")], X),
                        ("a mnemonic that XED lacks", [("vpnew", "8", "-")], X), ("no form, and XED has one", [("vpaddb", "noForm", "noForm")], X),
                        ("a form with no opmask beside the width (D719)", [("vpaddb", "8", "-"), ("vpaddb", "-", "-")], X), ("a form refused beside the width", [("vpaddb", "8", "-"), ("vpaddb", "noForm", "noForm")], X),
                        ("XED has a form with no opmask beside the width", [("vpaddb", "8", "-")], {"vpaddb": {"8", "-"}}), ("XED has a mask register beside the width", [("vpaddb", "8", "-")], {"vpaddb": {"8", "k"}})):
        arm(f"A10 plant: {what} reds", bool(a10(rs, x)[0]))
    # D719, and by the value since D739: the ten rows of the two mnemonics as Lean prints them, `bcast` and `bcastm` at both flags and `bcastg`, at .b and .w.
    N, bv = {"b": "8", "w": "16"}, lambda c, sz, form: ("vpbroadcast" + sz, N[sz] if form else "noForm", "-" if form else "noForm", f"X86.EvexOp.{c} (X86.Size.{sz}) (X86.EvexLen.l512) (X86.ZReg.lo (X86.XmmReg.x0))")
    B = [bv(c, sz, c[-4:] != "true") for sz in "bw" for c in ("bcast false", "bcast true", "bcastm false", "bcastm true", "bcastg")]
    BX, at = {"vpbroadcastb": {"8"}, "vpbroadcastw": {"16"}}, lambda i, r: B[:i] + [r] + B[i + 1:]
    arm("A10 a value that no instruction spells is set aside for a mnemonic that is named", a10_check(B, BX) == ([], sorted(BX), []))
    arm("A10 a value's name is read with and without the brackets, and no longer name for it", [beside_value(x) for x in ("X86.EvexOp.bcast true X86.Size.b X86.EvexLen.l512", "X86.EvexOp.bcastm true (X86.Size.w) (", "X86.EvexOp.bcast true (X86.Size.bb) (", "X86.EvexOp.bcastg (X86.Size.b) (")] == ["bcast true b", "bcastm true w", "bcast true bb", None])
    for what, rs, x in (("a REAL form of a named mnemonic that is refused, from a general register", at(4, bv("bcastg", "b", False)), BX), ("the same at .w", at(9, bv("bcastg", "w", False)), BX), ("the same from a vector register", at(0, bv("bcast false", "b", False)), BX),
                        ("the same from memory", at(7, bv("bcastm false", "w", False)), BX), ("a named mnemonic with another width", at(0, (B[0][0], "16", "-", B[0][3])), BX), ("a named value that has a form now", at(1, bv("bcast true", "b", True)), BX),
                        ("a named value that has left the table", B[:3] + B[4:], BX), ("a named mnemonic that has left the table", B[:5], BX), ("a named mnemonic with no form left", [r for r in B if r[1] != "8"], BX)):
        arm(f"A10 plant: {what} reds", bool(a10_check(rs, x)[0]))
    # D719: the two functions that had no arm. A directory of two tables, one mnemonic in both, and the file that is made of them.
    with tempfile.TemporaryDirectory(prefix="x86lean-a10-") as td:
        put = lambda f, s: open(os.path.join(td, f), "w", encoding="utf-8").write(s)
        put("a-isa.xed.txt", ent("VPADDB", [z]) + ent("VPSADBW", ["REG0=ZMM_R3():w:zu16 REG1=ZMM_N3():r:zu8"]))
        put("b-isa.xed.txt", ent("VPADDB", [z.replace("zu8", "zu16")]))
        put("c-isa.xed.txt", ent("PADDB", ["REG0=XMM_R():rw:dq:u8"], "SSE2"))
        put("notes.txt", ent("VPFAKE", [z]))
        text = derive_xed(td, "0" * 40)
        arm("A10 the extract: one line a mnemonic over the tables, and only their EVEX entries", [x for x in text.split("\n") if x and x[0] != "#"] == ["vpaddb\t16 8", "vpsadbw\t-"] and "c-isa" not in text and "a-isa.xed.txt " in text)
        put("x.tsv", text)
        arm("A10 the file reads back as the entries that made it", load_xed(os.path.join(td, "x.tsv")) == {"vpaddb": {"16", "8"}, "vpsadbw": {"-"}})
        stated = re.search(r"\((\d+) mnemonics\)$", next(x for x in open(XED_EXTRACT, encoding="utf-8") if x.startswith("# columns")).rstrip())
        try:
            n = len(load_xed())
        except Refused as e:
            n = str(e)
        arm(f"A10 the committed extract is read, with as many mnemonics as it says ({n})", stated is not None and n == int(stated[1]))
        try:
            n = len(k_writers(load_xed()))
        except Refused as e:
            n = str(e)
        arm(f"A10 the committed extract has `-` for each name of K_NO_OPMASK, and mnemonics that write a mask register under a write mask ({n}) (row 503)", isinstance(n, int) and n > 0)
        put("two.tsv", text + "vpaddb\t8\n")
        put("none.tsv", "# columns\n")
        for i, bad in enumerate(("vpaddb 8", "vpaddb\t8\t16", "vpaddb\t", "vpaddb\t8  16", "vpaddb\t24", "vpaddb\tzmm", "VPADDB\t8", "vpaddb\t8 8", "  # a note", "vpaddb\tk24")):
            put(f"bad{i}.tsv", "vpsadbw\t-\n" + bad + "\n")
            try:
                load_xed(os.path.join(td, f"bad{i}.tsv"))
                arm(f"A10 plant: a line of the file that is not one, {bad!r}, is REFUSED", False)
            except Refused:
                arm(f"A10 plant: a line of the file that is not one, {bad!r}, is REFUSED", True)
        os.mkdir(os.path.join(td, "bare"))
        for what, go in (("a mnemonic that stands twice in the file", lambda: load_xed(os.path.join(td, "two.tsv"))), ("a file with no entry", lambda: load_xed(os.path.join(td, "none.tsv"))),
                         ("a file that is not there", lambda: load_xed(os.path.join(td, "gone.tsv"))), ("a directory with no table", lambda: derive_xed(os.path.join(td, "bare"), "0" * 40))):
            try:
                go()
                arm(f"A10 plant: {what} is REFUSED", False)
            except Refused:
                arm(f"A10 plant: {what} is REFUSED", True)

    # D745 (row 502): the results into a mask.  A model written by hand, `kc`, prints what the emitter does for each line; a plant moves one thing in it.
    O64 = 2 ** 64 - 1
    move = lambda w, top=False: " ".join(f"{b}:{8 * b // w}" for b in range(64) if not top or (b + 1) % (w // 8) == 0)
    def kc(mn, rep, w, full=(0,), src1=(0,), src2=(), halt=False, count=None, top=(), top2=()):
        """One line: `w` bits an element; the pairs of sources (by their place in `KCMP_PAIRS`) at which every element holds, those at which a byte of the first and of the second source moves the mask, and those at
        which the top byte of an element of the first (`top`) or of the second (`top2`) does and no other byte of it."""
        f = []
        for i in range(len(KCMP_PAIRS)):
            f += ["halt", "-", "-"] if halt else [f"{(2 ** (512 // (count or w)) - 1) if i in full else 0:x}", move(w, i in top) if i in src1 + top else "-", move(w, i in top2) if i in src2 + top2 else "-"]
        ask = re.match(r"X86\.KCmp\.(pcmp|ptest)", rep) and mn[:9] not in ("vpcmpfals", "vpcmptrue")
        return "\t".join([mn, rep] + f + [" ".join(f"{b}:{'halt' if halt else b // w}" for b in range(64)) if ask else "-"] * 2)
    SZ = {"b": 8, "w": 16, "d": 32, "q": 64}
    def model():
        at, reg, mem = " (X86.EvexLen.l512) (X86.KReg.k1)", " (X86.ZReg.lo (X86.XmmReg.x1))", " { base := none }"
        ls = []
        # the pairs at which each holds: read signed, read unsigned.  By hand, and not by `kcmp_holds`; Lean printed the same at the first five (D748)
        for pr, name, signed, unsigned in (("eq", "eq", (0, 3, 4), (0, 3, 4)), ("lt", "lt", (2, 5), (1, 5, 6)), ("le", "le", (0, 2, 3, 4, 5), (0, 1, 3, 4, 5, 6)), ("fls", "false", (), ()), ("neq", "neq", (1, 2, 5, 6), (1, 2, 5, 6)),
                                           ("nlt", "nlt", (0, 1, 3, 4, 6), (0, 2, 3, 4)), ("nle", "nle", (1, 6), (2,)), ("tru", "true", (0, 1, 2, 3, 4, 5, 6), (0, 1, 2, 3, 4, 5, 6)), ("gt", "gt", (1, 6), ())):
            for u in (False, True):
                for z, w in SZ.items():
                    for c, x in (("pcmp", reg), ("pcmpm", mem)):
                        ls.append(kc(f"vpcmp{name}{'u' if u else ''}{z}", f"X86.KCmp.{c} (X86.CmpPred.{pr}) {str(u).lower()} (X86.Size.{z}){at}{reg}{x}", w,
                                     unsigned if u else signed, *((), ()) if pr in ("fls", "tru") else ((0, 3), (0, 3)), halt=pr == "gt" and u))
        for n in ("", "n"):
            for z, w in SZ.items():
                ls += [kc(f"vptest{n}m{z}", f"X86.KCmp.{c} {'true' if n else 'false'} (X86.Size.{z}){at}", w, (3, 4) if not n else (0, 1, 2, 5, 6), (1, 5), (2, 6)) for c in ("ptestm", "ptestmm")]
        ls += [kc(f"vpmov{z}2m", f"X86.KCmp.pmov2m (X86.Size.{z}){at}", w, (1, 3, 6), ()) for z, w in SZ.items()]
        for d, z, w in (("false", "s", 32), ("true", "d", 64)):
            ls += [kc(f"vcmpltp{z}", f"X86.KCmp.{c} {d} 0x01#5{at}", w, (5,), (4,), (0,), top=(2,)) for c in ("fcmp", "fcmpm")]
            ls += [kc(f"vcmplep{z}", f"X86.KCmp.{c} {d} 0x02#5{at}", w, (0, 4, 5), (0,), (4,), top=(2,)) for c in ("fcmp", "fcmpm")]
            ls += [kc(f"vcmpnlep{z}", f"X86.KCmp.{c} {d} 0x06#5{at}", w, (1, 2, 3, 6), (0,), (4,), top=(2,)) for c in ("fcmp", "fcmpm")]
            ls += [kc(f"vcmpordp{z}", f"X86.KCmp.{c} {d} 0x07#5{at}", w, (0, 4, 5, 6), (), top=(2,), top2=(1,)) for c in ("fcmp", "fcmpm")]
            ls += [kc(f"vfpclassp{z}", f"X86.KCmp.{c} {d} 0x02#8{at}", w, (0, 2), (), (0, 2)) for c in ("fpclass", "fpclassm")]
        return ls + [kc("vpshufbitqmb", f"X86.KCmp.{c}{at}", 8, (2, 3, 6), ()) for c in ("pshufbitqmb", "pshufbitqmbm")]
    said = lambda ls: "\n".join(["EVEXELEM-END 1", "KCMP-BEGIN"] + ls + [f"KCMP-END {len(ls)}", ""])
    KT, KE, K0 = inductives(open(q, encoding="utf-8").read() for q in SYNTAX), load_xed(), model()
    cred = {x.split("\t")[0] for x in K0} - {f"vpcmpgtu{z}" for z in SZ}
    a11 = lambda ls, ents=KE, credited=cred: a11_check(parse_kcmp(said(ls)), ents, KT, credited)
    arm("A11 the hand model has the fields of VCMPLTPD that Lean printed (D745): the top byte of each NaN alone", next(x for x in K0 if x.startswith("vcmpltpd")).split("\t")[2:17]
        == ["0", "-", move(64), "0", "-", "-", "0", "7:0 15:1 23:2 31:3 39:4 47:5 55:6 63:7", "-", "0", "-", "-", "0", move(64), "-"])
    r0 = a11(K0)
    arm(f"A11 control: {len(K0)} lines, no finding, {len(r0[1])} mnemonics at XED's width, {len(r0[2])} with none in the extract, {r0[3]} lines that show none, {r0[4]} that halt",
        r0[0] == [] and set(r0[1]) | {"vpshufbitqmb"} | set(K_NO_FORM) == k_writers(KE) and all(KE[m] == {f"k{x}" for x in w} for m, w in r0[1].items())
        and r0[2] == {"vpshufbitqmb": {8}, "vpmovb2m": {8}, "vpmovw2m": {16}, "vpmovd2m": {32}, "vpmovq2m": {64}} and r0[3:5] == (16, 8))
    def moved(pat, f, ls=K0):
        """The lines with `f` applied to each whose start is `pat`; at least one must be."""
        out = [f(x) if re.match(pat, x) else x for x in ls]
        if out == ls:
            raise AssertionError(f"a plant that plants nothing: {pat}")
        return out
    field = lambda i, v: lambda x: "\t".join(x.split("\t")[:i] + [v(x.split("\t")[i]) if callable(v) else v] + x.split("\t")[i + 1:])
    AT = " (X86.EvexLen.l512) (X86.KReg.k1)"
    for what, pat, f, hit in (
            ("one form at another width, the count and the moves alike", r"vfpclasspd\tX86\.KCmp\.fpclassm ", lambda x: kc("vfpclasspd", x.split("\t")[1], 32, (0, 2), (), (0, 2)), "vfpclasspd (fpclassm)"),
            ("the count alone at another width", r"vcmpltpd\tX86\.KCmp\.fcmpm ", lambda x: kc("vcmpltpd", x.split("\t")[1], 64, (1,), (), (0,), count=32), "vcmppd (fcmpm)"),
            ("the right count over other elements", r"vpcmpeqq\tX86\.KCmp\.pcmp ", field(3, " ".join(f"{b}:{7 - b // 8}" for b in range(64))), "vpcmpeqq"),
            ("the moves alone at another width", r"vpcmpltw\tX86\.KCmp\.pcmp ", field(3, move(8)), "vpcmpw (pcmp)"),
            ("a byte of a source that moves no bit", r"vpcmpleub\tX86\.KCmp\.pcmp ", field(3, lambda v: v.replace(" 63:63", "")), "vpcmpleub"),
            ("a top byte that moves no bit where the others do", r"vcmpltpd\tX86\.KCmp\.fcmp ", field(9, lambda v: v.replace(" 39:4", "")), "vcmpltpd"),
            ("a byte that moves two bits", r"vpcmpleub\tX86\.KCmp\.pcmp ", field(4, lambda v: v.replace(" 9:9", " 9:9+10")), "vpcmpleub"),
            ("a mask with a hole", r"vpcmptrued\tX86\.KCmp\.pcmp ", field(2, "bfff"), "vpcmptrued"),
            ("a mask one bit too long", r"vpcmptrued\tX86\.KCmp\.pcmp ", field(2, "1ffff"), "vpcmptrued"),
            ("a form whose every line shows no width", r"vptestmq\tX86\.KCmp\.ptestmm ", lambda x: kc("vptestmq", x.split("\t")[1], 64, (), ()), "vptestmq (ptestmm)"),
            ("an instruction that halts", r"vptestnmb\tX86\.KCmp\.ptestm ", lambda x: kc("vptestnmb", x.split("\t")[1], 8, halt=True), "vptestnmb"),
            ("an instruction that halts at one pair of sources", r"vptestnmb\tX86\.KCmp\.ptestm ", lambda x: "\t".join(x.split("\t")[:14] + ["halt", "-", "-"] + x.split("\t")[17:]), "vptestnmb"),
            ("an instruction that halts at one byte", r"vpcmpleub\tX86\.KCmp\.pcmp ", field(3, lambda v: v.replace(" 63:63", " 63:halt")), "vpcmpleub"),
            ("a form with no width in the extract that halts at one byte", r"vpmovw2m\t", field(4, "63:halt"), "vpmovw2m"),
            ("VPCMPGT read unsigned that runs", r"vpcmpgtuw\tX86\.KCmp\.pcmpm ", lambda x: kc("vpcmpgtuw", x.split("\t")[1], 16), "vpcmpgtuw"),
            ("the names of two forms exchanged", r"vfpclassp[sd]\t", field(0, lambda v: {"vfpclassps": "vfpclasspd", "vfpclasspd": "vfpclassps"}[v]), "vfpclassps (fpclass)")):
        arm(f"A11 plant: {what} reds, by its name", any(hit == x[0] for x in a11(moved(pat, f))[0]))
    # Row 506 (gemini's read of D745): each of these reads another number of the bytes of an element at the right distance, and passed the rules above.  Exactly the lines that were moved must be found.
    def short(n, keep, srcs=(0, 1)):
        """Of the moves of the sources `srcs`, those of the bytes `keep` of each element of `n`."""
        cut = lambda v, u=1: " ".join(y for y in v.split(" ") if int(y.split(":")[0]) // u % n in keep) or "-"
        return lambda x: "\t".join(v if v == "-" or i < 2 else cut(v, 8) if i >= KCMP_BITS and i - KCMP_BITS in srcs else cut(v) if i < KCMP_BITS and (i - 2) % 3 and (i - 3) % 3 in srcs else v for i, v in enumerate(x.split("\t")))
    low, none = {0, 1, 2, 3}, lambda x: "\t".join(x.split("\t")[:2] + ["0", "-", "-"] * len(KCMP_PAIRS) + ["-", "-"])
    for what, pat, f in (
            ("VPCMP[U]Q compares the low 32 bits", r"vpcmp(?!true|false|gtu)\w+q\t", short(8, low)),
            ("the same, `eq` alone", r"vpcmpequ?q\t", short(8, low)),
            ("VPCMP[U]Q compares the high 32 bits", r"vpcmp(?!true|false|gtu)\w+q\t", short(8, {4, 5, 6, 7})),
            ("VPCMP[U]W from memory compares the low byte", r"vpcmp(?!true|false|gtu)\w+w\tX86\.KCmp\.pcmpm ", short(2, {0})),
            ("VPCMPQ signed is handed a width of 32", r"vpcmp(lt|le|nlt|nle|gt)q\t", short(8, low)),
            ("VPTESTMQ and VPTESTNMQ test the low 32 bits", r"vptestn?mq\t", short(8, low)),
            ("VCMPPD reads a binary32", r"vcmp(lt|le|nle|ord)pd\t", short(8, low)),
            ("the same, VCMPLTPD alone", r"vcmpltpd\t", short(8, low)),
            ("VCMPPS from memory reads a binary16", r"vcmp(lt|le|nle|ord)ps\tX86\.KCmp\.fcmpm ", short(4, {0, 1})),
            ("VFPCLASSPD asks the class of a binary32", r"vfpclasspd\t", short(8, low)),
            ("VPCMPLTD from memory is always 0", r"vpcmpltd\tX86\.KCmp\.pcmpm ", none),
            ("a mnemonic with no width in the extract is always 0", r"vpmovd2m\t", none),
            ("VPCMPEQQ reads the second source alone short", r"vpcmpeqq\t", short(8, low, (1,))),
            ("VCMPLTPD reads the first source alone short", r"vcmpltpd\t", short(8, low | {7}, (0,))),
            ("VCMPLTPD does not read its second source", r"vcmpltpd\t", short(8, (), (1,))),
            ("VCMPORDPD is moved by a byte of the fraction", r"vcmpordpd\t", field(9, move(64))),
            ("a class test is moved by the register that is not its own", r"vfpclassps\tX86\.KCmp\.fpclassm ", field(3, move(32))),
            ("a predicate that is always false holds at one pair", r"vpcmpfalseb\tX86\.KCmp\.pcmp ", field(14, "f" * 16)),
            ("a predicate that is always true fails at one pair", r"vpcmptruew\tX86\.KCmp\.pcmpm ", field(14, "0")),
            ("a predicate that is always true is moved by a byte", r"vpcmptrued\tX86\.KCmp\.pcmp ", field(4, move(32)))):
        ls = moved(pat, f)
        want = {(y.split("\t")[0], y.split("\t")[1].split(" (X86.EvexLen")[0]) for x, y in zip(K0, ls) if x != y}
        arm(f"A11 plant: {what}: the {len(want)} lines moved red, and no other", {x[:2] for x in a11(ls)[0]} == want)
    # Row 508 (gemini's read of row 506): each of these reads a part of a BYTE, and passed the rules above.  Its six models, and where a bit goes.
    def part(keep, srcs=(0, 1)):
        """Of the bits of the low quadword of the sources `srcs`, those that `keep` has, by the bit of the element and its width; the bytes as they were, for bit 0 of each byte is what the rules above turn."""
        def go(x):
            v = x.split("\t"); w = SZ[re.search(r"[bwdq]$", v[0])[0]]
            return "\t".join(v[:KCMP_BITS] + [" ".join(y for y in q.split(" ") if keep(int(y.split(":")[0]) % w, w)) or "-" if i in srcs else q for i, q in enumerate(v[KCMP_BITS:])])
        return go
    INT, n120 = r"vpcmp(?!true|false|gtu)|vptest", sum(kcmp_wants_bits(x.split("\t")[0]) and "halt" not in x for x in K0)
    arm(f"A11 control: {n120} integer forms have every bit of the low quadword asked, and no line of another form has a bit", n120 == 120 and all((x.split("\t")[KCMP_BITS:] != ["-", "-"]) == bool(kcmp_wants_bits(x.split("\t")[0])) for x in K0))
    for what, pat, f in (
            ("the integer compares and tests drop the top bit of each element", INT, part(lambda b, w: b < w - 1)),
            ("the same, of the first source alone", INT, part(lambda b, w: b < w - 1, (0,))),
            ("the same, of the second source alone", INT, part(lambda b, w: b < w - 1, (1,))),
            ("they drop the top seven bits", INT, part(lambda b, w: b < w - 7)),
            ("they read bit 0 of each byte and nothing else", INT, part(lambda b, w: b % 8 == 0)),
            ("VPTESTMB alone drops one bit in the middle", r"vptestmb\t", part(lambda b, w: b != 4)),
            ("a bit moves the mask bit of the next element", r"vpcmpequw\t", field(KCMP_BITS, lambda v: v.replace(" 17:1", " 17:2"))),
            ("a bit moves two mask bits", r"vptestnmd\t", field(KCMP_BITS + 1, lambda v: v.replace(" 33:1", " 33:0+1"))),
            ("a bit halts the step", r"vpcmpleud\tX86\.KCmp\.pcmp ", field(KCMP_BITS + 1, lambda v: v.replace(" 33:1", " 33:halt"))),
            ("a predicate that is always true is moved by a bit", r"vpcmptrued\tX86\.KCmp\.pcmp ", field(KCMP_BITS, "31:0")),
            ("a float compare has a bit, and none is asked of it", r"vcmpltpd\tX86\.KCmp\.fcmp ", field(KCMP_BITS + 1, "63:0"))):
        ls = moved(pat, f)
        want = {(y.split("\t")[0], y.split("\t")[1].split(" (X86.EvexLen")[0]) for x, y in zip(K0, ls) if x != y}
        arm(f"A11 plant: {what}: the {len(want)} lines moved red, and no other", {x[:2] for x in a11(ls)[0]} == want)
    # Row 514 (gemini's read of D748): each of these moves with every bit, at the right distance, and says another thing.
    def says(*pairs):
        """The mask turned over at these pairs of sources: where every element held none does, and the reverse."""
        def go(x):
            v = x.split("\t"); w = SZ[v[0][-1]] if v[0][-1] in SZ and v[0][0:4] != "vcmp" else {"s": 32, "d": 64}[v[0][-1]]
            for i in pairs:
                v[2 + 3 * i] = "0" if v[2 + 3 * i] != "0" else f"{2 ** (512 // w) - 1:x}"
            return "\t".join(v)
        return go
    nan = lambda x: "\t".join(v if i not in (12, 13) else "-" for i, v in enumerate(says(3)(x).split("\t")))
    for what, pat, f in (
            ("VPCMPEQ and VPCMPNEQ compare their elements as floats (a NaN is not itself)", r"vpcmpn?equ?[wdq]\t", nan),
            ("the same, VPCMPEQQ from memory alone", r"vpcmpeqq\tX86\.KCmp\.pcmpm ", nan),
            ("VPCMPLT reads its elements unsigned", r"vpcmplt[bwdq]\t", says(1, 2, 6)),
            ("VPCMPNLEU reads its elements signed", r"vpcmpnleu[bwdq]\t", says(1, 2, 6)),
            ("VPCMPLE is VPCMPLT", r"vpcmple[bwdq]\t", says(0, 3, 4)),
            ("each integer compare is its own complement", r"vpcmp(?!gtu)", says(*range(len(KCMP_PAIRS)))),
            ("VPTESTM and VPTESTNM exchanged", r"vptest", says(*range(len(KCMP_PAIRS)))),
            ("VCMPLT holds of a NaN", r"vcmpltp", says(1, 2, 3)),
            ("VCMPORD is VCMPUNORD", r"vcmpordp", says(*range(len(KCMP_PAIRS)))),
            ("a class test that asks for -0", r"vfpclassp", says(0, 2)),
            # Row 523 (reader-gemini's line 284, gemini's drive): each of these five passed while the float pairs were equal numbers or a NaN and no two integers were far apart.
            ("VCMPLT with its sources exchanged", r"vcmpltp", says(5, 6)),
            ("VCMPNLE with its sources exchanged", r"vcmpnlep", says(5, 6)),
            ("VCMPLT is VCMPNEQ_OQ", r"vcmpltp", says(6)),
            ("VCMPLE is VCMPEQ", r"vcmplep", says(5)),
            ("VPCMPLT is the sign of a difference that wraps", r"vpcmplt[bwdq]\t", says(6)),
            *((f"VPCMPLEUD is wrong at the pair {x:#04x}, {y:#04x} alone", r"vpcmpleud\tX86\.KCmp\.pcmp ", says(i)) for i, (x, y) in enumerate(KCMP_PAIRS))):
        ls = moved(pat, f)
        want = {(y.split("\t")[0], y.split("\t")[1].split(" (X86.EvexLen")[0]) for x, y in zip(K0, ls) if x != y}
        arm(f"A11 plant: {what}: the {len(want)} lines moved red, and no other", {x[:2] for x in a11(ls)[0]} == want)
    held = lambda mn: "".join(str(int(kcmp_holds(mn, x, y))) for x, y in KCMP_PAIRS)
    arm("A11 what the float predicates say, by the manual's table of them: of two equal numbers, of a NaN (row 514), of a number and a greater one, of a number and a lesser one (row 523)",
        {p: held(f"vcmp{p}pd")[0:2] + held(f"vcmp{p}pd")[5:7] for p in ("eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord", "eq_uq", "nge", "ngt", "false", "neq_oq", "ge", "gt", "true")}
        == {"eq": "1000", "lt": "0010", "le": "1010", "unord": "0100", "neq": "0111", "nlt": "1101", "nle": "0101", "ord": "1011", "eq_uq": "1100", "nge": "0110", "ngt": "1110", "false": "0000", "neq_oq": "0011", "ge": "1001", "gt": "0001", "true": "1111"}
        and all(held(f"vcmp{p}ps") == held(f"vcmp{q}ps") for p, q in (("eq_os", "eq"), ("lt_oq", "lt"), ("le_oq", "le"), ("unord_s", "unord"), ("neq_us", "neq"), ("nlt_uq", "nlt"), ("nle_uq", "nle"), ("ord_s", "ord"),
                                                                      ("eq_us", "eq_uq"), ("nge_uq", "nge"), ("ngt_uq", "ngt"), ("false_os", "false"), ("neq_os", "neq_oq"), ("ge_oq", "ge"), ("gt_oq", "gt"), ("true_us", "true"))))
    arm("A11 plant: a compare with no width in the extract that shows nothing reds", any("shows no width" in x[2] for x in a11(moved(r"vcmpltps\t", none), {**KE, "vcmpps": {"k"}})[0]))
    drop = lambda pat: [x for x in K0 if not re.search(pat, x)]
    arm("A11 plant: a constructor that no sample has reds", any(x[0] == "KCmp.fpclassm" for x in a11(drop(r"KCmp\.fpclassm "))[0]))
    arm("A11 plant: a predicate that no sample has reds", any(x[0] == "CmpPred.nlt" for x in a11(drop(r"CmpPred\.nlt\)"))[0]))
    arm("A11 plant: a mnemonic that the census credits and no sample has reds", [x[0] for x in a11(K0, credited=cred | {"vcmpgepd"})[0]] == ["vcmpgepd"])
    arm("A11 plant: a mnemonic of XED's that no sample asks reds without the census too", [x[0] for x in a11(drop(r"^vptestnmw\t"), credited=())[0]] == ["vptestnmw"])
    arm("A11 plant: a mnemonic that XED lacks reds", any(x[0] == "vptestmd" and "lacks" not in x[2] and "no such" in x[2] for x in a11(K0, {m: w for m, w in KE.items() if m != "vptestmd"})[0]))
    arm("A11 plant: a mnemonic whose result XED has in a vector reds", any(x[0] == "vptestmd" for x in a11(K0, {**KE, "vptestmd": {"32"}})[0]))
    arm("A11 plant: a mnemonic at another width in XED reds", sorted(x[0] for x in a11(K0, {**KE, "vptestmd": {"k16"}})[0]) == ["vptestmd"] * 4 + ["vptestmd (ptestm)", "vptestmd (ptestmm)"])
    arm("A11 plant: a scalar form that XED has not reds", [x[0] for x in a11(K0, {m: w for m, w in KE.items() if m != "vcmpss"})[0]] == ["vcmpss"])
    names, globals()["KC_SELF"] = KC_SELF, re.compile(KC_SELF.pattern + "|vcmpss")
    try:
        arm("A11 plant: a scalar form that the model has now reds until K_NO_FORM lets it go", any(x[0] == "vcmpss" and "the model has" in x[2] for x in a11(K0 + [kc("vcmpss", "X86.KCmp.fcmp false 0x00#5" + AT, 32)])[0]))
    finally:
        globals()["KC_SELF"] = names
    arm("A11 a mnemonic's names in XED", [kcmp_names(m) for m in ("vpcmpltub", "vpcmpeqw", "vpcmpequw", "vpcmpgtq", "vpcmpgtuq", "vpcmpfalsed", "vpcmpnequd", "vcmpnlt_uqpd", "vcmpeqps", "vcmpord_sps", "vptestnmb", "vpmovq2m")]
        == [("vpcmpub",), ("vpcmpw", "vpcmpeqw"), ("vpcmpuw",), ("vpcmpgtq",), (), ("vpcmpd",), ("vpcmpud",), ("vcmppd",), ("vcmpps",), ("vcmpps",), ("vptestnmb",), ("vpmovq2m",)])
    good = said(K0[:2])
    for what, go in (("a mnemonic of no known form", lambda: a11(K0 + [kc("vpcmpltsb", "X86.KCmp.pcmp" + AT, 8)])), ("a second field that is no constructor of KCmp", lambda: a11(K0 + [kc("vptestmb", "X86.KSel.blendm" + AT, 8)])),
                     ("an emission with no KCMP block", lambda: parse_kcmp("EVEXELEM-END 1\n")), ("a block without its end", lambda: parse_kcmp(good.replace("KCMP-END 2", ""))), ("an empty block", lambda: parse_kcmp(said([]))),
                     ("a count that is not the emitter's", lambda: parse_kcmp(good.replace("KCMP-END 2", "KCMP-END 3"))), ("a line one field short", lambda: parse_kcmp(said([K0[0].rsplit("\t", 1)[0]]))),
                     ("a mask that is not hex", lambda: parse_kcmp(said(moved(r"vpcmpeqb", field(2, "0xff"))))), ("a mask that is not hex at the last pair", lambda: parse_kcmp(said(moved(r"vpcmpeqb", field(KCMP_BITS - 3, "0xff"))))), ("a move that is not one", lambda: parse_kcmp(said(moved(r"vpcmpeqb", field(3, "0:0,1:0"))))),
                     ("a byte that stands twice", lambda: parse_kcmp(said(moved(r"vpcmpeqb", field(3, "0:0 0:1"))))), ("a byte past the 64th", lambda: parse_kcmp(said(moved(r"vpcmpeqb", field(3, "64:0"))))),
                     ("a line without the fields of the bits", lambda: parse_kcmp(said([x.rsplit("\t", 2)[0] for x in K0])))):
        try:
            go()
            arm(f"A11 plant: {what} is REFUSED", False)
        except Refused:
            arm(f"A11 plant: {what} is REFUSED", True)

    # ⭐ Row 280 (D575): A4's population is what the census credits at AVX-512, derived (`demand_census.evex_credits`), so a
    # credit table added to the census is in A4's population or in its exclusions by construction, never in neither.
    # On the census's own model; `forms` is a plant here (the real one is A2's emission, which needs a build).
    import demand_census as dc
    M = dc.model_mnemonics()
    every = set(dc.evex_credits(M))
    pop, _bb, lost, exc, stale = a4_check(every, M)
    gone = set().union(*map(set, exc.values()))
    arm(f"A4 control: {len(pop)} in the population + {len(gone)} excluded partition the census's {len(every)} AVX-512 credits; "
        "nothing lost, no stale exclusion", set(pop) | gone == every and not set(pop) & gone and not lost and not stale)
    one = sorted(pop)[len(pop) // 2]
    arm(f"A4 plant: a population member with no `form` row ({one}) reds", a4_check(every - {one}, M)[2] == [one])
    k1 = exc["kmov"][0]
    arm(f"A4 an excluded member with no `form` row ({k1}) is not lost", not a4_check(every - {k1}, M)[2])
    # THE ROW'S RED: a NEW credit table, in the shape every one since D449 arrived (a `Model` set and a `_decide` clause
    # crediting its rows in an AVX-512 bucket), with no line in this file. It must red A4, not read green beside it.
    real = dc._decide

    def planted(m, ext, model):
        if m == "vfakeop" and ext == dc.AVX512_KRES and "vfakeop" in getattr(model, "kfake", ()):
            return dc.evex_name(m), False, "silicon-evex"
        return real(m, ext, model)
    M.kfake = frozenset({"vfakeop"})
    dc._decide = planted
    try:
        lost_p = a4_check(every, M)[2]
    finally:
        dc._decide = real
        del M.kfake
    arm(f"A4 plant: a new census credit table with no A4 line reds A4 (lost {lost_p})", lost_p == ["vfakeop"])
    A4_EXCLUDED["knotaset"] = "a plant"
    try:
        st = a4_check(every, M)[4]
    finally:
        del A4_EXCLUDED["knotaset"]
    arm(f"A4 plant: an exclusion naming no Model set is STALE ({st})", st == ["knotaset"])

    rw = [("vpaddd", "32", "32", "X86.EvexOp.binm", "0"), ("vpandq", "64", "64", "X86.EvexOp.logicm", "0"),
          ("vpaddb", "8", "-", "X86.EvexOp.binm", "0")]
    arm("A9 control: committed widths equal the table's", not a9_check(rw, {"vpaddd": 32, "vpandq": 64}))
    arm("A9 plant: a committed width the table does not give reds", bool(a9_check(rw, {"vpaddd": 64})))
    arm("A9 plant: a committed mnemonic with no broadcast row reds", bool(a9_check(rw, {"vpaddb": 8})))

    E = lambda *xs: [tuple(x.split("|")) for x in xs]
    ents = {"vpaddd": E(":0F :NDS :512 :66 :W0|E4|:AVX512F"),
            "vpaddb": E(":0F :NDS :512 :66 :WIG|E4.NB|:AVX512BW"),
            "vpsrld": E(":0F :NDD :512 :66 :W0|E4|:AVX512F", ":0F :NDS :512 :66 :W0|E4NF.NB|:AVX512F"),
            "vcvtps2pd": E(":0F :512 :W0|E3|:AVX512F"),
            "v4fmaddps": E(":0F38 :512 :F2 :W0|E2|:AVX512_4FMAPS"),
            "vpsignb": []}
    ctl = {"vpaddd": {32}, "vpaddb": {None}, "vpsrld": {32, None}, "vcvtps2pd": {32}, "v4fmaddps": {None},
           "vpsignb": "noForm", "vpdpwssd": {32}}
    reds, unref, absent = compare(ctl, ents)
    arm(f"A5 control: no red, vcvtps2pd and v4fmaddps unrefereed, vpdpwssd absent ({reds})",
        not reds and set(unref) == {"vcvtps2pd", "v4fmaddps"} and absent == ["vpdpwssd"])
    for name, k, v in (("a broadcast the SDM marks .NB", "vpaddb", {8}),
                       ("no broadcast where x86isa reads one", "vpaddd", {None}),
                       ("the wrong width against W0", "vpaddd", {64}),
                       ("half of a two-form mnemonic", "vpsrld", {32}),
                       ("noForm on a catalogued mnemonic", "vpaddd", "noForm")):
        p = dict(ctl)
        p[k] = v
        arm(f"A5 plant: {name} reds", bool(compare(p, ents)[0]))
    arm("A5 reading: WIG in a broadcast class is 'any'", reading(":0F :512 :66 :WIG", "E4", ":AVX512F") == "any")

    slip = {"vpsubusb": E(":0F :NDS :512 :66 :WIG|E4|:AVX512BW"), "vpabsd": E(":0F38 :512 :66 :W1|E4|:AVX512F"),
            "vpsllq": E(":0F :NDD :512 :66 :W1|E4NF.NB|:AVX512BW", ":0F :NDS :512 :66 :W1|E4NF.NB|:AVX512F")}
    fixed, used = apply_errata(slip)
    arm("A5 errata: VPSUBUSB's E4 reads E4.NB", fixed["vpsubusb"][0][1] == "E4.NB")
    arm("A5 errata: VPABSD's 512 W1 reads W0", fixed["vpabsd"][0][0].endswith(":W0"))
    arm("A5 errata: VPSLLQ's NDD row is corrected and its NDS row is not",
        fixed["vpsllq"][0][1] == "E4NF" and fixed["vpsllq"][1][1] == "E4NF.NB")
    arm("A5 errata: an erratum with no entry reads 0 (stale)", dict(used)["VPSRAVW"] == 0 and dict(used)["VPSUBUSB"] == 1)
    arm("A5 errata: the uncorrected slip reds, the corrected one does not",
        bool(compare({"vpsubusb": {None}}, slip)[0]) and not compare({"vpsubusb": {None}}, fixed)[0])

    llvm = {"vpaddd": [("vpaddd zmm16, zmm17, [rax]", {32}, True)],
            "vpsrld": [("vpsrld zmm16, zmm17, [rax]", set(), True), ("vpsrld zmm16, [rax], 3", {32}, True)],
            "vpsadbw": [("vpsadbw zmm16, zmm17, [rax]", set(), False)], "vpxor": []}
    tb = {"vpaddd": {32}, "vpsrld": {32, None}, "vpsadbw": {None}, "vpxor": "noForm"}
    mk = {"vpaddd": {True}, "vpsrld": {True}, "vpsadbw": {False}}
    arm("A7 control: no red", not a7_compare(tb, mk, llvm))
    for name, k, v, m2 in (("a wrong width", "vpaddd", {64}, None), ("half of a two-form mnemonic", "vpsrld", {32}, None),
                           ("a mask where LLVM refuses {k1}", "vpsadbw", {None}, {True}),
                           ("noForm where LLVM assembles", "vpaddd", "noForm", None),
                           ("a form where LLVM assembles none", "vpxor", {None}, {True})):
        t2, m3 = dict(tb), dict(mk)
        t2[k] = v
        if m2 is not None or k == "vpxor":
            m3[k] = m2
        arm(f"A7 plant: {name} reds", bool(a7_compare(t2, m3, llvm)))
    import shutil
    clang = shutil.which("clang")
    if clang:
        got, _ = a7_probe(clang, ["vpaddd", "vpaddb", "vpsadbw", "vpdpwssd", "vcvtdq2pd", "vpxor"])
        bset = lambda m: set().union(*[(b if b else {None}) for _, b, _ in got[m]]) if got[m] else "none"
        arm(f"A7 live clang: vpaddd {bset('vpaddd')}, vpaddb {bset('vpaddb')}, vpdpwssd {bset('vpdpwssd')}, "
            f"vcvtdq2pd {bset('vcvtdq2pd')}, vpsadbw {{k1}} {sorted({k for _, _, k in got['vpsadbw']})}, vpxor {bset('vpxor')}",
            bset("vpaddd") == {32} and bset("vpaddb") == {None} and bset("vpdpwssd") == {32}
            and bset("vcvtdq2pd") == {32} and {k for _, _, k in got["vpsadbw"]} == {False} and bset("vpxor") == "none")
        # ⭐ D581: the vector-index probe on a gather, a scatter and a qword-index form; on an arithmetic mnemonic it finds no
        # form; and the plain probe finds none for a gather (which is why the second probe exists).
        gv, rv, _ = a7_vsib(clang, ["vpgatherdd", "vscatterdpd", "vpgatherqd", "vpaddd"])
        arm(f"A7 live clang, D581: vpgatherdd {len(gv['vpgatherdd'])}, vscatterdpd {len(gv['vscatterdpd'])}, vpgatherqd "
            f"{len(gv['vpgatherqd'])} forms, vpaddd {len(gv['vpaddd'])}; reds {len(rv)}",
            [len(gv[m]) for m in ("vpgatherdd", "vscatterdpd", "vpgatherqd", "vpaddd")] == [3, 3, 3, 0] and not rv
            and not any(b for m in gv for _f, b, _k in gv[m]))
        arm("A7 live clang, D581: the plain probe finds no form of vpgatherdd", not a7_probe(clang, ["vpgatherdd"])[0]["vpgatherdd"])
        real = globals()["a7_assemble"]
        globals()["a7_assemble"] = lambda c, ls: [a or not re.search(r"\{k1\}", x) for x, a in zip(ls, real(c, ls))]
        try:
            arm("A7 plant, D581: an assembler that takes an unmasked gather reds", bool(a7_vsib(clang, ["vpgatherdd"])[1]))
        finally:
            globals()["a7_assemble"] = real
    else:
        arm("A7 live clang: NOT RUN (no clang on PATH)", False)
    print(f"selftest: {'GREEN' if not fails else 'RED'} ({len(ran)} arms, {len(fails)} failed)")
    return 1 if fails else 0


def main(argv):
    import portable
    portable.strict_flags(__file__, argv[1:])
    try:
        if argv[1:] == ["--selftest"]:
            return selftest()
        if argv[1:] == ["--extract"]:
            listing = listing_path()
            if not listing:
                raise Refused("no x86isa listing (vendor/acl2) here or in the main checkout")
            open(EXTRACT, "w", encoding="utf-8").write(derive_extract(listing))
            print(f"wrote {os.path.relpath(EXTRACT, ROOT)} from {listing}")
            return 0
        if argv[1:2] == ["--extract-xed"] and len(argv) == 4 and re.fullmatch(r"[0-9a-f]{40}", argv[3]):
            open(XED_EXTRACT, "w", encoding="utf-8").write(derive_xed(argv[2], argv[3]))
            print(f"wrote {os.path.relpath(XED_EXTRACT, ROOT)}")
            return 0
        if argv[1:]:
            raise Refused(f"unknown arguments {argv[1:]!r} (expected none, --extract, --extract-xed DIR SHA or --selftest)")
        return gate()
    except Refused as e:
        print(f"⛔ REFUSED (not a verdict): {e}")
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
