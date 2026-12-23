/-
# X86.Syntax — the instruction AST for the P0 scalar roster

Plan v1 §3.2.  ONE inductive keyed by mnemonic with a shared operand pair, not
one constructor per (mnemonic, operand-shape) pair: 20 mnemonics × 4 shapes
would be 80 constructors and 80 nearly identical proofs, and the shapes are the
same shapes for every mnemonic — that is what a ModR/M byte IS (SDM Vol. 2A
§2.1.5).

WHAT DECODING HAS ALREADY DONE by the time an `Instr` exists (this model is
post-decode — test ASTs are written by hand, or by a script from a table, and paired with clang-assembled
bytes; decode trust is a NAMED item in TRUSTBASE.md and a COLUMN in the coverage
table, D639):

* prefixes are resolved — the operand `Size` is a datum on the instruction;
* REX.R/X/B are folded into the `GPR` values;
* immediates are already sign- or zero-extended to 64 bits per their form, so
  `Operand.imm` carries the final value and the semantics never re-extends;
* the encoded LENGTH is on the instruction, because RIP-relative addressing and
  every relative branch are defined against the address of the NEXT instruction
  (SDM Vol. 2A §2.2.1.6) and that address is `rip + len`.

`Instr.len` being a datum rather than a computed property is precisely the
decode-trust boundary: a wrong length is a wrong model and no theorem here can
catch it.  The differential harness can, and does.

LANE. Personal lane, public sources only.
-/
import X86.State

namespace X86

/-- SIB scale factor (SDM Vol. 2A §2.1.5, Table 2-3). -/
inductive Scale where
  | s1 | s2 | s4 | s8
  deriving DecidableEq, Repr, Inhabited, BEq

def Scale.toVal : Scale → Val
  | .s1 => 1 | .s2 => 2 | .s4 => 4 | .s8 => 8

/-- An effective address: `base + index*scale + disp`, or `next_rip + disp` when
RIP-relative, plus the segment whose base a prefix selects.

⭐⭐ P2 ITEM 1 ADDED `seg`, AND IT IS THE ONLY FIELD HERE THAT IS NOT PART OF THE
OFFSET.  `base + index*scale + disp` is what the SDM calls the *effective
address*; the segment base turns it into a *linear address* (SDM Vol. 3A §3.4).
Two consumers want different ones of those, so `Ea` has two functions rather
than one — `Ea.offset` and `Ea.addr` — and `lea` is the reason: **LEA writes the
effective address, with no segment base added** (SDM Vol. 2A, LEA: "Computes the
effective address of the second operand"), so a segment prefix on a `lea` is
architecturally inert.  See the note on `Ea.addr` in `X86/Semantics.lean`. -/
structure Ea where
  base : Option GPR := none
  index : Option GPR := none
  scale : Scale := .s1
  /-- The displacement, ALREADY sign-extended to 64 bits by the decoder. -/
  disp : Val := 0
  /-- RIP-relative (ModR/M mod=00, r/m=101 in 64-bit mode). -/
  ripRel : Bool := false
  /-- The segment override, if the encoding carried one (prefix `64` = FS,
  `65` = GS).  `none` is every other case, including an explicit `%ds:`/`%ss:`
  override, whose base is zero in 64-bit mode and which therefore has nothing
  for this model to carry. -/
  seg : Option Seg := none
  /-- ⭐⭐ P2 ITEM 2: THE `LOCK` PREFIX (`F0`), CARRIED ON THE EFFECTIVE ADDRESS
  RATHER THAN ON THE INSTRUCTION, and the placement is the design.

  The SDM is explicit (Vol. 2A, "LOCK"): the prefix may be used *"only to those
  forms of the instruction where the destination operand is a MEMORY
  OPERAND"* — anything else is #UD.  So `lock` without a memory operand is not
  a state this AST should be able to describe, and putting the flag here makes
  that combination UNREPRESENTABLE instead of a runtime check somebody has to
  remember to write.

  ⚠️ THE ILLEGALITY IS A DECODE FACT, AND THIS AST IS POST-DECODE.  `f0 48 01
  c8` (`lock addq %rcx, %rax`) is rejected by decoding, which lies outside this
  post-decode AST (`TRUSTBASE.md`, and the coverage table's decode-trust
  column).  A model that could express it and then halted would be
  answering a question its own trust boundary says it does not answer.  What IS
  expressible, and therefore has to be checked here, is a lock on a memory
  destination of an instruction that is NOT on the SDM's lockable list — see
  `Op.lockable`.

  ⛔ AND IT DOES NOT CLAIM ATOMICITY.  A single-step, single-threaded semantics
  has no observation that distinguishes an atomic read-modify-write from a
  non-atomic one, and this field does not pretend otherwise: it RECORDS that the
  access is architecturally atomic, which is what D25 said the model lacked the
  vocabulary to say.  Having the vocabulary is what unblocks `xchg` at memory;
  it is not a claim that the model verifies anything about concurrency, and
  `TRUSTBASE.md` says so where a reader is looking. -/
  lock : Bool := false
  /-- ⭐ D382: a RIP-relative address names NO base and NO index — ModR/M mod=00 r/m=101 has no SIB byte, so
  `disp(%rip,%rcx,8)` is not an instruction. The field makes that shape UNREPRESENTABLE: every literal discharges it
  with no evaluation (`ripRel := false` makes the premise absurd; a bare RIP-relative `Ea` is `⟨rfl, rfl⟩`), and a hand-written `{ ripRel := true, index := some .rcx }` fails to elaborate. Before this field the
  model read such an `Ea` as RIP+disp and silently dropped both registers (D382's witness). -/
  ripWf : ripRel = true → base = none ∧ index = none := by
    intro h; first | exact absurd h Bool.false_ne_true | exact ⟨rfl, rfl⟩
  deriving DecidableEq, Repr

/-- `Inhabited` by hand: Lean 4.27.0 (the harness pin) cannot derive it through the proof field; `{}` discharges `ripWf`
by the default tactic and gives the same field values the derived default did (paper's finding at its #154 read). -/
instance : Inhabited Ea := ⟨{}⟩

/-- `BEq` by hand because a proof field cannot be derived through; it compares exactly the data fields the derived
instance compared (the proof field is a proposition, so two `Ea`s with equal data are equal). -/
instance : BEq Ea := ⟨fun a b => a.base == b.base && a.index == b.index && a.scale == b.scale && a.disp == b.disp &&
  a.ripRel == b.ripRel && a.seg == b.seg && a.lock == b.lock⟩

/-- ⭐⭐ D438 F1 (A) — A VSIB ADDRESS (SDM Vol. 2A, "Vector SIB (VSIB) Memory Addressing"): for each element `j` of the
VECTOR register `index`, `base + sign_extend(index_j) × scale + disp`.  Carried ONLY by the gathers (`VexOp.vgather`), so
no match on `Ea` moves for 278 instructions that use it nowhere else (F1's reason).  Every corpus instance names a GPR base
and no segment override (D438 §0's 278: `%r9`, `%rdx`, `%rax`), so neither a base-less nor a segmented VSIB form is
representable.  No `lock`: LOCK on a gather is #UD at decode, which this post-decode AST does not describe (`Ea.lock`'s
reason). -/
structure VEa where
  base : GPR
  index : XmmReg
  scale : Scale := .s1
  /-- The displacement, ALREADY sign-extended to 64 bits by the decoder (`Ea.disp`'s convention). -/
  disp : Val := 0
  deriving DecidableEq, Repr, Inhabited, BEq

/-- An operand.  The operand WIDTH is not here: it is one datum on the
instruction, because these forms all have a single operand size. -/
inductive Operand where
  /-- A general-purpose register; `high8` selects AH/CH/DH/BH. -/
  | reg (r : GPR) (high8 : Bool := false)
  /-- A memory operand at an effective address. -/
  | mem (ea : Ea)
  /-- An immediate, ALREADY extended to 64 bits by the decoder. -/
  | imm (v : Val)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Is this operand a memory reference?  Two memory operands cannot be encoded
in one instruction (there is one ModR/M byte), so this is the well-formedness
test `step` uses before it gives anything a meaning. -/
def Operand.isMem : Operand → Bool
  | .mem _ => true
  | _ => false

def Operand.isImm : Operand → Bool
  | .imm _ => true
  | _ => false

/-- The two-operand arithmetic/logic mnemonics.  `cmp` and `test` are here
rather than beside them because they are exactly `sub` and `and` with the result
DISCARDED — the flags are the whole instruction (SDM Vol. 2A, CMP and TEST). -/
inductive BinKind where
  | add | sub | and | or | xor | cmp | test
  /-- P1 BATCH 2: ADC and SBB, the two forms that READ CF as well as writing it
  (SDM Vol. 2A, ADC: "Adds the destination operand, the source operand, and the
  carry (CF) flag").  They are in `BinKind` rather than a kind of their own
  because their operand shapes are the same shapes — but they are a different
  TEMPLATE, because their result depends on a flag, which no P0 form's does. -/
  | adc | sbb
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 11 — WHICH 128-BIT MOVE THIS IS.

This field was `aligned : Bool` and it carried TWO facts at once: which mnemonic
a disassembler prints, and whether the form requires a 16-byte-aligned address.
That worked while there were exactly two mnemonics and the flag could stand for
both. `movaps`/`movups` are a THIRD and FOURTH spelling of the same 128-bit move
with the same alignment rule (SDM Vol. 2B, MOVAPS: "#GP(0) — if a memory operand
is not aligned on a 16-byte boundary"; MOVUPS states no such requirement), so a
Bool can no longer name the mnemonic.

⛔ THE ALIGNMENT RULE IS NOW DERIVED FROM THE MNEMONIC (`VMovKind.aligned`)
RATHER THAN CARRIED BESIDE IT. Two fields that must agree are two sources for
one fact and the second goes stale — the shape `vlanes` refuses for its lane
count and `vbinApply` for its widths. Here the mnemonic is the primitive datum
(it is what the encoding selects) and alignment is a function of it.

⚠️ FOUR MNEMONICS, FOUR OPCODES, ONE STATE TRANSITION BETWEEN REGISTERS —
`66 0f 6f`, `f3 0f 6f`, `0f 28`, `0f 10`. That they agree between registers is a
claim about the architecture and not an accident of this encoding, so it is a
theorem over ALL FOUR kinds (`vmov_kind_irrelevant`, Tests/Coverage.lean) rather
than the comment that first stated it for two.

⚠️ `aps`/`ups` are the SINGLE-PRECISION spellings and this model does not
distinguish them from the integer ones. That is deliberate and it is an
ARCHITECTURAL claim, not an oversight: the SDM gives MOVAPS and MOVDQA the same
data movement and the same fault, and the difference between them — a
domain-crossing forwarding penalty — is a MICROARCHITECTURAL property that no
architectural state in this model, or in the SDM, can observe. A model that
distinguished them would be modelling the pipeline. -/
inductive VMovKind where
  /-- `movdqa` — `66 0f 6f` / `66 0f 7f`. Aligned. -/
  | dqa
  /-- `movdqu` — `f3 0f 6f` / `f3 0f 7f`. Unaligned permitted. -/
  | dqu
  /-- `movaps` — `0f 28` / `0f 29`. Aligned. -/
  | aps
  /-- `movups` — `0f 10` / `0f 11`. Unaligned permitted. -/
  | ups
  /-- ⭐ P2 BATCH 35 — `movapd` — `66 0f 28` / `66 0f 29`. Aligned.

  ⚠️ THE `66` IS A MANDATORY PREFIX, NOT AN OPERAND-SIZE OVERRIDE. `0f 28` with
  no prefix is `movaps` and with `66` it is `movapd`; the prefix SELECTS THE
  MNEMONIC and changes nothing this model can observe about the transfer. Both
  move all 128 bits and both fault on a misaligned memory operand, so the pair
  stands to `movaps` exactly as `movdqa` does — a spelling a disassembler
  prints, held apart by the encoding gate and not by the differential. -/
  | apd
  /-- ⭐ P2 BATCH 35 — `movupd` — `66 0f 10` / `66 0f 11`. Unaligned permitted. -/
  | upd
  /-- ⭐ D421 — `movntdq` — `66 0f e7`, a STORE ONLY (ModRM.mod = 11 is #UD, and no opcode loads under the name).
  Aligned. The non-temporal hint and its weak ordering are not state here (`movnti`'s and `movntdqa`'s reading).
  Refereed by silicon (`mk_vexsils_rows.py`); `VMovKind.storeOnly` refuses its register and load forms. -/
  | ntdq
  /-- ⭐ D421 — `movntps` — `0f 2b`, a STORE ONLY, as `ntdq`. Aligned. -/
  | ntps
  /-- ⭐ D428 — `lddqu` — `f2 0f f0`, a LOAD ONLY (no register form, no store opcode): an UNALIGNED 16-byte load (32 at
  VEX.256), movdqu's value; its cache-line behaviour is not state here. Refereed by silicon (`mk_vexsilz_rows.py`);
  `VMovKind.loadOnly` refuses its register and store forms (D421's store-only gate mirrored, D428 F4 (A)). -/
  | lddqu
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ⭐⭐ P2 BATCH 22 — the PREFETCH locality hint (SDM Vol. 2B, PREFETCHh).

⛔ **THE HINT IS ARCHITECTURALLY INVISIBLE**, and that is the whole difficulty of
the form rather than a detail of it. All four spellings share opcode `0f 18` and
differ only in the ModRM `/reg` field; the SDM says the hint influences cache
state and *"does not affect program behavior"*. So the four are FOUR ROWS — a
disassembler prints four names — carrying ONE semantics, and no differential
vector can tell them apart. See `Op.prefetch`. -/
inductive PrefetchHint where
  /-- `prefetchnta` — `0f 18 /0`. Non-temporal. -/
  | nta
  /-- `prefetcht0` — `0f 18 /1`. All cache levels. -/
  | t0
  /-- ⭐ D437 F1 (A) — `prefetcht1` (`0f 18 /2`) and `prefetcht2` (`0f 18 /3`).  Batch 22 left them out for zero demand
  (and four roster rows then put `Tests.Coverage` 700 ms over its kernel-cost ceiling); record 54's census reads 64 and 4
  (D437 §0), x86isa executes both (D437 §1), and K1 meters the two rows. -/
  | t1
  | t2
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The mnemonic a disassembler prints for this hint. -/
def PrefetchHint.mnemonic : PrefetchHint → String
  | .nta => "prefetchnta" | .t0 => "prefetcht0"
  -- ⚠️ D437: t1/t2 on their OWN line — `kernel_delta.py`'s constructor plant anchors on the line above, byte for byte.
  | .t1 => "prefetcht1" | .t2 => "prefetcht2"

/-- ⭐ D437 F2 (A) — THE FENCES AND PAUSE (SDM Vol. 2A/2B: SFENCE `NP 0F AE F8`, LFENCE `NP 0F AE E8`, MFENCE `NP 0F AE
F0`, PAUSE `F3 90`).  Each orders or delays memory accesses, and none changes architectural state in a single-threaded
model: RIP only (`Op.hintop`).  x86isa executes SFENCE, LFENCE and PAUSE (part A's differential) and REFUSES MFENCE
(D437 §1), so `mfence` is `siliconTable`'s row (set AK1 reads it changing nothing). -/
inductive HintKind where
  | sfence | lfence | mfence | pause
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The mnemonic a disassembler prints. -/
def HintKind.mnemonic : HintKind → String
  | .sfence => "sfence" | .lfence => "lfence" | .mfence => "mfence" | .pause => "pause"

/-- ⭐ D438 F4 — WHICH SSE4.2 STRING COMPARE: PCMPISTRI (implicit lengths, the index to ECX), PCMPESTRI (EAX and EDX the
lengths, the index to ECX), PCMPISTRM (implicit lengths, the bit mask to XMM0). -/
inductive PcmpKind where
  | istri | estri | istrm
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The mnemonic a disassembler prints. -/
def PcmpKind.mnemonic : PcmpKind → String
  | .istri => "pcmpistri" | .estri => "pcmpestri" | .istrm => "pcmpistrm"

/-- Whether this mnemonic requires a 16-byte-aligned memory operand (SDM Vol. 2B,
MOVDQA / MOVAPS: #GP(0) otherwise). ⚠️ DERIVED, never stored beside the kind. -/
def VMovKind.aligned : VMovKind → Bool
  | .dqa | .aps | .apd | .ntdq | .ntps => true
  | .dqu | .ups | .upd | .lddqu => false

/-- ⭐ D421 — THE KINDS WITH NO REGISTER AND NO LOAD FORM: MOVNTDQ and MOVNTPS exist only as stores (SDM Vol. 2B). `step`
and `stepVex` REFUSE them (`illegalOperands`) at `vmov`, `vload`, `vexmov`, `vexmov256`, `vexload` and `vexload256`, as
`VBinKind.xmmTaken` refuses a kind at `%xmm`: the AST can spell those forms, and the model gives them no meaning. Written
EXHAUSTIVELY, so a new kind is a missing case here rather than a silent `false`. -/
def VMovKind.storeOnly : VMovKind → Bool
  | .ntdq | .ntps => true
  | .dqa | .dqu | .aps | .ups | .apd | .upd | .lddqu => false

/-- ⭐ D428 — THE KINDS WITH NO REGISTER AND NO STORE FORM: LDDQU exists only as a load (SDM Vol. 2A LDDQU). `step` and
`stepVex` REFUSE it (`illegalOperands`) at `vmov`, `vstore`, `vexmov`, `vexmov256`, `vexstore` and `vexstore256`, mirroring
`storeOnly`. Every load-only kind is UNALIGNED (`vmov_load_only_is_by_kind`), so a store arm may test it after the
alignment check without changing any outcome. Written EXHAUSTIVELY, as `storeOnly`. -/
def VMovKind.loadOnly : VMovKind → Bool
  | .lddqu => true
  | .dqa | .dqu | .aps | .ups | .apd | .upd | .ntdq | .ntps => false

/-- The mnemonic a disassembler prints for this kind. -/
def VMovKind.mnemonic : VMovKind → String
  | .dqa => "movdqa" | .dqu => "movdqu" | .aps => "movaps" | .ups => "movups"
  | .apd => "movapd" | .upd => "movupd"
  | .ntdq => "movntdq" | .ntps => "movntps"
  | .lddqu => "lddqu"

/-- ⭐⭐ P2 BATCH 35 — EVERY KIND, so a claim about the alignment rule can be made
about the TYPE rather than about a list of literals someone remembered to update.

⛔ THIS EXISTS BECAUSE THE CLAIM THAT MOTIVATED IT WAS FALSE WHEN I ARRIVED.
`Tests.vmov_alignment_is_by_kind` asserted the partition over `dqa`/`aps`/`dqu`/
`ups` and its docstring said *"written as a claim about the derived flag rather
than as four separate cases, so a fifth mnemonic cannot be added without
answering the question."*  It is four separate cases. Adding `.apd` and `.upd`
left the theorem TRUE, GREEN and SILENT about both — the prose described the
theorem the author meant to write.  Paired with `vmov_kinds_are_all_listed`
below, whose `cases` is exhaustive by construction, the enumeration now cannot
fall behind the type: a seventh kind fails to compile rather than passing
unmentioned.  [[feedback-a-declared-list-inherits-its-default]]
[[feedback-a-citation-is-an-ungated-claim]] -/
def VMovKind.all : List VMovKind := [.dqa, .dqu, .aps, .ups, .apd, .upd, .ntdq, .ntps, .lddqu]

/-- ⭐⭐ P2 BATCH 36 — WHICH QUADWORD OF THE DESTINATION A HALF-MOVE WRITES.

The four half-moves (`movlps` `movlpd` `movhps` `movhpd`) differ from one another
in exactly two independent ways, and this is the one with SEMANTIC content: the
half that is written, and therefore the half that is PRESERVED. -/
inductive VHalf where
  /-- The LOW quadword is written; `dst[127:64]` is preserved. `0f 12` / `0f 13`. -/
  | lo
  /-- The HIGH quadword is written; `dst[63:0]` is preserved. `0f 16` / `0f 17`. -/
  | hi
  deriving DecidableEq, Repr

/-- ⭐⭐ P2 BATCH 36 — THE MANDATORY PREFIX OF A HALF-MOVE, i.e. ITS SPELLING.

⚠️ THIS IS A DIFFERENT FIELD FROM `VMovKind` AND THE DIFFERENCE IS THE ARGUMENT
FOR IT. `VMovKind`'s entire content is `VMovKind.aligned` — the 16-byte #GP rule —
and `vloadq`'s docstring is right that a half-move has no such rule to carry (an
8-byte operand is Exception Type 5, MEASURED on the oracle at three alignments
with a two-sided control, D119). `VQuadKind`'s content is the PREFIX BYTE, and
the prefix selects the MNEMONIC: `0f 12` is `movlps` and `66 0f 12` is `movlpd`.
That is meaningful where an `aligned` answer would not have been, which is why
this is a kind and not a fifth and sixth constructor. -/
inductive VQuadKind where
  /-- No prefix — the `ps` spelling. -/
  | ps
  /-- `66` — the `pd` spelling. -/
  | pd
  deriving DecidableEq, Repr

/-- Every half, so a claim can be made about the TYPE rather than about a list of
literals someone remembered to update — `VMovKind.all`'s reason, and batch 35's. -/
def VHalf.all : List VHalf := [.lo, .hi]

/-- Every spelling, for the same reason. -/
def VQuadKind.all : List VQuadKind := [.ps, .pd]

/-- The mnemonic a disassembler prints for a half-move.

⚠️ FOUR LITERALS AND NOT A CONCATENATION. This string is walked character by
character inside a kernel `decide`, and building it with `++` would put that
work on the hot path — the cost this repository has already paid twice.
[[feedback-prose-in-a-kernel-reduced-string-is-a-cost]] -/
def quadMnemonic : VHalf → VQuadKind → String
  | .lo, .ps => "movlps" | .lo, .pd => "movlpd"
  | .hi, .ps => "movhps" | .hi, .pd => "movhpd"

/-- ⭐⭐⭐ P2 VECTOR WAVE — THE PACKED-INTEGER BINARY OPERATIONS, and the LANE
WIDTH is part of the kind rather than a `Size`.

`Size` in this model means the width of ONE value (SDM Vol. 1 §3.4.1.1's rule
about what a write does to the rest of the register).  A packed operation has
two widths that are both essential and neither of which is that one: the
register is always 128 bits, and the LANE is 8, 16, 32 or 64.  Reusing `Size`
here would have made `paddd` and `paddw` differ in a field that every other
`Op` uses to mean something else — so the lane lives in the kind, exactly as
`BinKind` carries the difference between `add` and `adc` rather than a flag.

⚠️ The lane WIDTH is not repeated in a table beside this type. It is written
once per case in `vbinApply` (X86/Semantics.lean) and the lane COUNT is derived
from it there, never written down — a width and a count side by side is two
sources for one fact and the second one goes stale (D41/D74's shape).

⚠️ The bitwise three (`pxor`, `pand`, `por`) have NO lane width: they are the
same function at every lane, which is why the SDM gives them one entry and no
`b/w/d/q` suffix. They are here rather than in `BinKind` because their operands
are XMM registers, and that is a different register FILE, not a different
width. -/
inductive VBinKind where
  /-- Packed add, 16 lanes of 8 / 8 of 16 / 4 of 32 / 2 of 64 (SDM Vol. 2B,
  PADDB/PADDW/PADDD/PADDQ).  Each lane wraps independently — there is no carry
  between lanes and no flag is written. -/
  | addb | addw | addd | addq
  /-- Packed subtract (SDM Vol. 2B, PSUBB/PSUBW/PSUBD/PSUBQ). -/
  | subb | subw | subd | subq
  /-- The bitwise trio (SDM Vol. 2B, PXOR/PAND/POR): lane-independent. -/
  | xor | and | or
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 7 — THE UNPACK (INTERLEAVE) GROUP, SDM Vol. 2B
  PUNPCKL*/PUNPCKH*.  These are the first vector operations here that are not
  lane-wise ARITHMETIC but a PERMUTATION: they take half the lanes of each
  operand and interleave them, destination lane first.

  ⚠️ `l`/`h` selects WHICH half is consumed — the low half of each operand or the
  high half — and it is not a variant of the same function: `punpckl` and
  `punpckh` read disjoint halves of their inputs, so no pre-state in which the
  two halves agree can tell them apart.  That is worth knowing before trusting a
  green run on them. -/
  | unpcklb | unpcklw | unpckld | unpcklq
  | unpckhb | unpckhw | unpckhd | unpckhq
  /-- ⭐⭐ P2 BATCH 37 — THE `ps`/`pd` SPELLINGS OF FOUR UNPACKS.  Batch 34's
  shape exactly: the SAME function at another opcode, so they join `vbinApply`'s
  arm rather than copying it, and they are separate KINDS because the BYTES
  differ (`0f 14` against `66 0f 62`).

  ⛔⛔ THE IDENTITY WAS DECIDED ON K'S LEAF SEQUENCE, NOT ON ITS TEXT, AND THE
  TEXT WOULD HAVE SAID SOMETHING ELSE.  Whitespace-normalised, the two `pd` pairs
  are byte-identical and the two `ps` pairs DIFFER at char 122 of 345 — the
  difference being pure RE-ASSOCIATION of `concatenateMInt`, which is associative
  on bit strings.  Under the leaf-sequence normal form all four pairs are
  identical and three controls (`unpcklps`/`unpckhps`, `unpcklpd`/`unpcklps`,
  `punpckldq`/`punpcklqdq`) DIFFER.
  ⇒ 🔑 a byte comparison over the four would have reported *two spellings, two new
  semantics* — a self-consistent WRONG design with a ready-made `ps`/`pd`
  explanation attached.  A comparison that fails on HALF a set invites a theory of
  the half.  ⭐ A THIRD SOURCE agrees independently of K: LLVM's disassembler
  prints the same operand comment for each pair (`unpcklps` and `punpckldq` both
  `xmm0[0],xmm1[0],xmm0[1],xmm1[1]`).
  [[feedback-a-generated-files-text-is-not-its-meaning]]
  [[feedback-the-third-source-turns-a-disagreement-into-a-finding]] -/
  | unpcklps | unpckhps | unpcklpd | unpckhpd
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 17 — THE PACKED COMPARES (SDM Vol. 2B,
  PCMPEQB/W/D and PCMPGTB/W/D).  They join `VBinKind` rather than taking a kind of
  their own, and the reason is that they ARE packed binary operations: two XMM
  operands, lane-wise, no flag written, and — the part that decides it — BOTH
  OPERAND SHAPES COME FREE, because `Op.vbin` and `Op.vbinm` already carry them.
  A separate inductive would have needed its own memory constructor, its own step
  arm and its own alignment branch, all identical to these.

  ⚠️ THE RESULT IS A MASK, NOT A FLAG: a lane is set to ALL ONES or all zeros,
  never to 1.  That is the model a reader coming from `Flags` writes, and it is
  bit-identical to this one in the low bit of every lane — which is why the
  planted `boolean` arm exists and why it is caught weakly at `pcmpeqd` (12 of 88
  pre-states agree with it) and strongly at the memory forms (0 of 88).

  ⛔ `pcmpgt` IS A **SIGNED** COMPARISON, and `pcmpeq` is neither signed nor
  unsigned — equality is the same relation either way, so an `eq` vector prices
  NOTHING about signedness and the two must not be pooled when counting what the
  group tests. -/
  | cmpeqb | cmpeqw | cmpeqd
  | cmpgtb | cmpgtw | cmpgtd
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 18 — `packuswb` (SDM Vol. 2B, PACKUSWB): eight
  SIGNED words from the destination and eight from the source, each SATURATED to
  an UNSIGNED byte, destination's low.

  ⛔⛔ **THE SIGNEDNESS IS ASYMMETRIC AND THAT IS THE WHOLE INSTRUCTION**: the
  SOURCE lanes are read as SIGNED and the RESULT lanes are UNSIGNED, so a negative
  word saturates to **0** and a word above 255 to **255**. A model that read the
  source as unsigned would send every negative word to 255 — the opposite end of
  the range — and it agrees with this one at 32 of 88 pre-states at the register
  shape and 0 of 88 at the memory shape (measured before this was written).

  ⚠️ AND TRUNCATION IS THE OTHER MODEL: keeping the low byte is bit-identical at
  every in-range value, which is every value a casual vector table contains. It
  agrees at 0 of 88 here only because the pre-states reach out of range.

  ⛔ HISTORICAL NOTE (at P2 batch 18, D115): its two signed siblings `packsswb` and
  `packssdw` refused on x86isa and were not added then; both joined `VBinKind` later
  on silicon's word (`packssdw` D335, `packsswb` D409/D419, below). -/
  | packuswb
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 34 — THE BITWISE COMPLEMENT, and the group is
  named by what it does NOT need rather than by an extension.

  Nine mnemonics that operate on XMM registers and are **pure bit manipulation**:
  no rounding, no MXCSR, no lane width, no new state.  They are the part of the
  SSE-legacy residue that the soft-float commission's forty pairs do not cover —
  measured, 24 pairs / 11,040 instructions, of which these nine are the bitwise
  half (D157).  Being FP-TYPED is not the same as being FP-VALUED: `xorps` reads
  no exponent and writes no rounded result, and neither does any member here.

  ⛔⛔ **`ANDN` IS ASYMMETRIC AND THAT IS THE WHOLE OPERATION.** SDM Vol. 2B
  (PANDN/ANDNPS/ANDNPD): `DEST ← (NOT DEST) AND SRC`.  The destination is
  complemented, **not** the source.  The model a reader writes from the mnemonic
  is `DEST AND (NOT SRC)`, which is a different function everywhere the two
  operands differ, and `wrongAndnComplementsSource` is that model planted.
  ⭐ CONFIRMED ON A SECOND, INDEPENDENT SOURCE before this was written: K's
  `pandn_xmm_xmm.k` reads `andMInt(negMInt(DEST), SRC)`, and `negMInt` is bitwise
  NOT rather than arithmetic negation — read off `sbbb_rh_imm8.k`, where
  `a + negMInt(b)` is the CF=1 arm of `a - b - CF` and so can only be one's
  complement.  A rule this easy to get backwards is not taken from one reading
  ([[feedback-two-readings-are-not-two-witnesses]]).

  ⚠️ **SIX OF THE NINE ARE NEW ENCODINGS OF AN OPERATION ALREADY HERE**, and they
  are separate KINDS rather than a field because the bytes differ — `pand` is
  `66 0f db`, `andps` is `0f 54`, `andpd` is `66 0f 54`, all three measured on the
  assembler.  That is the `movdqa`/`movaps` rule (`VMovKind`), not the
  `pmovmskb` r32/r64 one: batch 18 refused a width field because the two
  spellings emitted IDENTICAL bytes, so no encoding could set it.  Here every
  spelling is distinguishable, and the `synonym collapse` gate is what would say
  otherwise.

  ⚠️ Their SEMANTICS is shared by NOT branching on the kind — `vbinApply` gives
  `.and`, `.andps` and `.andpd` one arm — so nine kinds add three arms and one new
  function.  A second copy of `a &&& b` under another name is a duplicate born in
  agreement ([[feedback-a-duplicate-born-in-agreement]]). -/
  | andn | andnps | andnpd
  | andps | andpd | orps | orpd | xorps | xorpd
  /-- ⭐⭐ P2 BATCH 38 — MINPS / MAXPS (SDM Vol. 2B), the first FLOATING-POINT
  kinds here: four binary32 lanes, each `SoftFloat.fmin`/`fmax` with the
  DESTINATION's lane as the first operand.  ⚠️ NOT COMMUTATIVE — a NaN in either
  lane, or two zeros of either sign, yield the SOURCE's lane (see `SoftFloat.fmin`).
  Kinds rather than a new constructor because the operand shapes, the alignment
  rule and the `#GP` branch are exactly `vbin`/`vbinm`'s. -/
  | minps | maxps
  /-- ⭐ D437 F4 (A) — MINPD / MAXPD (SDM Vol. 2B, 66 0F 5D / 5F): the same rule on two binary64 lanes (MINSD's per lane:
  the SOURCE on a NaN or a pair of zeros; IE on any NaN, DE; LANE-OR).  Legacy: x86isa executes both under CR4_ON (D437
  §1), so they are part A's differential forms.  Their VEX twins, and VMINPS / VMAXPS, are `vexSilTaken` (set AK2). -/
  | minpd | maxpd
  /-- ⭐⭐ D335 (V1a) — ELEVEN PACKED-INTEGER ARITHMETIC KINDS THE DIFFERENTIAL CANNOT
  REFEREE: ACL2 x86isa refuses every one at every pre-state
  (`scripts/oracle_availability.py`), so they are checked by `hwprobe/` on silicon
  and pinned by `decide` in `Tests/AnchorsSimd.lean`, and their coverage rows live in
  `siliconTable`, never `tableP0`.  Kinds rather than a constructor for batch 17's
  reason: two XMM operands, lane-wise, no flag written, and `Op.vbin`/`Op.vbinm`
  carry both operand shapes and the 16-byte `#GP` rule already (SDM Vol. 2B,
  PMADDWD PMADDUBSW PMULLW PMULHRSW PMULUDQ PADDSW PSUBUSW PSUBUSB PMAXSW PSADBW
  PACKSSDW).

  ⛔ FOUR OF THEM ARE ASYMMETRIC IN THEIR OPERANDS AND THAT IS THEIR CONTENT:
  `pmaddubsw` reads the DESTINATION's bytes UNSIGNED and the SOURCE's SIGNED;
  `packssdw` puts the DESTINATION's dwords in the LOW words; `psubus*` subtracts the
  source FROM the destination; `pmaxsw` keeps the source on a tie (the same value).
  `a` is the destination at both operand shapes, as everywhere in `vbinApply`. -/
  | maddwd | maddubsw | mullw | mulhrsw | muludq
  | addsw | subusw | subusb | maxsw | sadbw | packssdw
  /-- ⭐ D373 — FOUR MORE, THE SAME CASE AS D335's ELEVEN (x86isa refuses each at every
  pre-state; `hwprobe/mk_simda_rows.py --set-b` on silicon; pinned in
  `Tests/AnchorsSimdB.lean`). `pminsw` keeps the source on a tie (the same value);
  `pmulhw`/`pmulhuw` are the HIGH halves of the product whose low half is `pmullw`, and
  differ only in signedness; `pavgb` rounds up (SDM Vol. 2B, PMINSW PMULHW PMULHUW PAVGB). -/
  | minsw | mulhw | mulhuw | avgb
  /-- ⭐ D379 — `pmulld` (SSE4.1): the LOW 32 bits of each 32×32 dword product (SDM Vol. 2B PMULLD), the dword
  twin of `mullw`; x86isa refuses it and its VEX twins (D379 P1), `hwprobe/` `vexsilj` referees them. -/
  | mulld
  /-- ⭐ D384 (wave E) — refereed by silicon (`mk_simda_rows.py --set-c`, `mk_vexsilk_rows.py`), each the mirror of a
  modelled kind: `psubsw` (signed saturating word subtract, `addsw`'s), `pavgw` (the rounded unsigned word average,
  `avgb`'s at word width) and `pmuldq` (the EVEN dwords, SIGNED, full 64-bit product: `muludq`'s signed twin). -/
  | subsw | avgw | muldq
  /-- ⭐ D409 — FIVE KINDS GIVEN ONLY AN MMX MEANING (SDM Vol. 2B, PACKSSWB PADDUSB PADDUSW PADDSB PSUBSB). x86isa
  executes their MMX forms (88 of 88, D409) and refuses their 66-prefixed XMM forms (inst-listing `'NIL`), so each is
  refereed by the differential at `%mm` and was REFUSED at `%xmm` (`VBinKind.xmmTaken`) until a referee ran the XMM form:
  since D419 a processor does (`mk_simda_rows.py --set-e`, `Tests.AnchorsSimdE`). Each mirrors a kind above: `packsswb` is `packssdw` at bytes (signed words saturated to SIGNED bytes); `addus*` is
  `subus*` with the sum (UNSIGNED saturation, so FFH + 01H is FFH); `addsb`/`subsb` are `addsw`/`subsw` at bytes. -/
  | packsswb | addusb | addusw | addsb | subsb
  /-- ⭐ D414 — D411 §1's PART C at xmm: eight integer min/max kinds and PSIGN (SDM Vol. 2B, PMINUB/PMINUW, PMINSD,
  PMINUD, PMAXUB/PMAXUW, PMAXSD, PMAXUD, PSIGNB/PSIGNW/PSIGND). x86isa refuses every legacy form, register and m128
  (D414 (i), by execution), so each is refereed by silicon (`hwprobe/mk_simda_rows.py --set-d`). `minsd`/`maxsd` are the
  PACKED SIGNED dword min/max (PMINSD/PMAXSD), not the scalar double MINSD (`Op.vminmax`). `sign*` negate DEST's lane
  (two's complement, no saturation) where SRC's is negative, zero it where SRC's is zero, and keep it otherwise. -/
  | minub | maxub | minuw | maxuw | minsd | maxsd | minud | maxud | signb | signw | signd
  /-- ⭐ D420 — PHADDW and PHADDD (SDM Vol. 2B), HORIZONTAL: the destination's adjacent pairs summed become the LOW half
  of the result and the source's the high half, wrapping (no saturation; PHADDSW is `.haddsw` below, D441). x86isa refuses
  every legacy and VEX form (D420 (i), by execution), so each is refereed by silicon (`mk_simda_rows.py --set-f`,
  `mk_vexsilr_rows.py`). Two kinds and not one parametric kind: D420 §3's fork (A), D414's precedent. -/
  | haddw | haddd
  /-- ⭐ D441 — PHADDSW (SDM Vol. 2B): PHADDW's pairing with each sum SIGNED-SATURATED (`phaddswRule`, step (a)'s draft,
  D441 §6). VPCMPGTQ and VPMAXSB (SDM Vol. 2B PCMPGTQ, PMAXSB): the signed quadword greater-than mask and the signed byte
  maximum, lane-wise. x86isa refuses every one (D441 §1); set AN referees PHADDSW (legacy, VEX.128, VEX.256) and the other
  two at VEX.256, the corpus's only shapes; legacy PCMPGTQ/PMAXSB have no demand and are NOT taken (`xmmTaken`). -/
  | haddsw | cmpgtq | maxsb
  /-- ⭐ D441 §13 — VPCMPEQQ (SDM Vol. 2B PCMPEQQ): each quadword of SRC1 equal to SRC2's ? all ones : 0, lane-wise. x86isa
  EXECUTES it at VEX.128 and VEX.256 and REFUSES legacy PCMPEQQ under both CR4 settings (D441 §13, by execution), so it is a
  DIFFERENTIAL kind at VEX only (`vexTaken`); the legacy form is NOT taken (`xmmTaken`), and the `vexTable` row names its
  refused twin in `vexTwinRefused`. -/
  | cmpeqq
  /-- ⭐ D423 — PSHUFB as a KIND, for its VEX.256 form (D423 §3 fork 1 (A)): `vbinApply .shufb a b = vshufbApply a b`, the
  data `a` and the control `b`, each control byte indexing its OWN 128-bit lane. Taken at VEX only (`vexSilTaken`,
  `vexSilMemTaken`), so VPSHUFB ymm rides `vexbin256`/`vexbinm256`. NOT at `%xmm` (legacy pshufb is `Op.vshufb`) and NOT at
  `%mm` (MMX pshufb indexes with 3 bits, D412). VEX.128 has two spellings, `vexbin .shufb` and `vexshufb`; the theorems
  `vexbin_shufb_is_vexshufb` and `vexbinm_shufb_is_vexshufbm` state that `step` gives them the same transition. -/
  | shufb
  /-- ⭐ D431 (§2 F2 (A)) — VPERMILPS, the VARIABLE form (VEX.66.0F38.W0 0C /r): in each 128-bit lane, dword i := `a`'s
  dword (`b`'s dword i & 3), `a` the data (VEX.vvvv) and `b` the control. Lane-wise, so it rides `vexbin`/`vexbin256` and
  their memory twins. There is no legacy encoding, so it is NOT taken at `%xmm` (`xmmTaken`, `.shufb`'s case). -/
  | permilps
  /-- ⭐ D431 (§2 F3 (A)) — PACKUSDW (66 0F 38 2B /r, SSE4.1; VEX.66.0F38.WIG 2B /r): `a`'s four dwords become the low four
  words and `b`'s the high four, each SIGNED dword saturated to an UNSIGNED word. Each lane packs its own sources at
  VEX.256 (the SDM's pseudo-code), so the per-lane rule is the whole rule. -/
  | packusdw
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ⭐ D379 — the lane width of `pabs{b,w,d}` and its VEX twins. Its own type and not `VShiftW`, whose `w64` would
make a `pabsq` spellable that no SSE or AVX2 encoding has (`vloadq`'s reason, one level down). -/
inductive VAbsW where
  | b | w | d
  deriving DecidableEq, Repr, Inhabited, BEq

def VAbsW.bits : VAbsW → Nat
  | .b => 8 | .w => 16 | .d => 32

/-- Three literals, not a concatenation (`quadMnemonic`'s reason). -/
def VAbsW.mnemonic : VAbsW → String
  | .b => "pabsb" | .w => "pabsw" | .d => "pabsd"

/-- The assembler spelling of each packed binary operation.  ⭐ ONE TABLE FOR
BOTH OPERAND SHAPES (`Op.vbin` and `Op.vbinm`): the memory form prints exactly
what the register form does, and a second copy would be a duplicate that diverges
the day one of them is corrected. -/
def VBinKind.mnemonic : VBinKind → String
  | .addb => "paddb" | .addw => "paddw" | .addd => "paddd" | .addq => "paddq"
  | .subb => "psubb" | .subw => "psubw" | .subd => "psubd" | .subq => "psubq"
  | .xor => "pxor"   | .and => "pand"   | .or => "por"
  | .unpcklb => "punpcklbw" | .unpcklw => "punpcklwd"
  | .unpckld => "punpckldq" | .unpcklq => "punpcklqdq"
  | .unpckhb => "punpckhbw" | .unpckhw => "punpckhwd"
  | .unpckhd => "punpckhdq" | .unpckhq => "punpckhqdq"
  -- P2 BATCH 37: four spellings of operations two lines above.  The BYTES differ,
  -- so they are four roster rows; the semantics is shared by not branching.
  | .unpcklps => "unpcklps" | .unpckhps => "unpckhps"
  | .unpcklpd => "unpcklpd" | .unpckhpd => "unpckhpd"
  | .cmpeqb => "pcmpeqb" | .cmpeqw => "pcmpeqw" | .cmpeqd => "pcmpeqd"
  | .cmpgtb => "pcmpgtb" | .cmpgtw => "pcmpgtw" | .cmpgtd => "pcmpgtd"
  | .packuswb => "packuswb"
  -- P2 BATCH 34: one spelling per kind.  ⚠️ `pandn`, `andnps` and `andnpd` are
  -- ONE function at three opcodes, so they share `vbinApply`'s arm and differ
  -- only here and in the bytes a vector carries.
  | .andn => "pandn"   | .andnps => "andnps" | .andnpd => "andnpd"
  | .andps => "andps"  | .andpd => "andpd"
  | .orps => "orps"    | .orpd => "orpd"
  | .xorps => "xorps"  | .xorpd => "xorpd"
  | .minps => "minps"  | .maxps => "maxps"
  | .minpd => "minpd"  | .maxpd => "maxpd"
  -- D335 (V1a): silicon-refereed, `siliconTable`'s rows (never `rosterP0`).
  | .mulld => "pmulld"
  | .maddwd => "pmaddwd" | .maddubsw => "pmaddubsw" | .mullw => "pmullw"
  | .mulhrsw => "pmulhrsw" | .muludq => "pmuludq" | .addsw => "paddsw"
  | .subusw => "psubusw" | .subusb => "psubusb" | .maxsw => "pmaxsw"
  | .sadbw => "psadbw" | .packssdw => "packssdw"
  -- D373: silicon-refereed, `siliconTable`'s rows.
  | .minsw => "pminsw" | .mulhw => "pmulhw" | .mulhuw => "pmulhuw" | .avgb => "pavgb"
  -- D384: silicon-refereed, `siliconTable`'s rows.
  | .subsw => "psubsw" | .avgw => "pavgw" | .muldq => "pmuldq"
  -- D409: differential at `%mm`; D419: their XMM forms silicon-refereed, `siliconTable`'s rows.
  | .packsswb => "packsswb" | .addusb => "paddusb" | .addusw => "paddusw"
  | .addsb => "paddsb" | .subsb => "psubsb"
  -- D414: silicon-refereed, `siliconTable`'s rows.
  | .minub => "pminub" | .maxub => "pmaxub" | .minuw => "pminuw" | .maxuw => "pmaxuw"
  | .minsd => "pminsd" | .maxsd => "pmaxsd" | .minud => "pminud" | .maxud => "pmaxud"
  | .signb => "psignb" | .signw => "psignw" | .signd => "psignd"
  -- D420: silicon-refereed, `siliconTable`'s rows.
  | .haddw => "phaddw" | .haddd => "phaddd"
  -- D441: the legacy spellings (the VEX ones put a `v` in front).
  | .haddsw => "phaddsw" | .cmpgtq => "pcmpgtq" | .maxsb => "pmaxsb"
  -- D441 §13: the legacy spelling; only `vpcmpeqq` is taken.
  | .cmpeqq => "pcmpeqq"
  -- D423: the VEX spelling of `Op.vshufb`'s function (`vpshufb` through the `v` prefix).
  | .shufb => "pshufb"
  -- D431: `vpermilps` through the `v` prefix (no legacy spelling exists); `packusdw` is SSE4.1's.
  | .permilps => "permilps" | .packusdw => "packusdw"

/-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 13 — THE PACKED SHIFTS' OPERATION, HELD APART
FROM THEIR LANE WIDTH.

⚠️ **THIS IS A DEPARTURE FROM `VBinKind`, WHICH PUTS THE LANE IN THE KIND**
(`addb`/`addw`/`addd`/`addq`), and the burden is on the departure.  What let
`VBinKind` do that is that it has NO HOLE: add and sub both exist at all four
lane widths, so there was never an absent pair to represent.  The shifts have
TWO holes, and each is an ENCODING FACT rather than a decision of this model:

  * there is **no packed BYTE shift at all** — `psllb` does not assemble, at any
    of the three operations;
  * there is **no `psraq`** in this model's encoding space.  `psllq` and `psrlq`
    exist, and the ARITHMETIC right shift stops at the doubleword (SDM Vol. 2B,
    PSRAW/PSRAD list W and D and no Q).  `psraq` is real but EVEX-only, i.e. in
    the AVX-512 batch this model has measured its oracle cannot answer at all.

A hole is exactly what `bitcntEncodable` exists for, and this repository's rule
is that a form the model declines is DATA A THEOREM CAN READ rather than a
constructor nobody wrote.  A flat eight-constructor kind list would have made
"there is no `psraq`" an ABSENCE, and an absence in a declared list falls the way
the default points ([[feedback-a-declared-list-inherits-its-default]]). -/
inductive VShiftOp where
  /-- Packed shift left LOGICAL (SDM Vol. 2B, PSLLW/PSLLD/PSLLQ). -/
  | sll
  /-- Packed shift right LOGICAL (PSRLW/PSRLD/PSRLQ): zeroes shift in. -/
  | srl
  /-- Packed shift right ARITHMETIC (PSRAW/PSRAD): the lane's own SIGN BIT
  shifts in, which is the whole difference from `srl` and is invisible at any
  pre-state whose lanes are all non-negative. -/
  | sra
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The lane width a packed shift operates at.

⚠️ `w8` IS HERE ON PURPOSE, so that "there is no packed byte shift" is a ROW OF
`vshiftEncodable` rather than a constructor nobody wrote — the same choice
`vmovsEncodable` makes by ranging over all four `Size`s and admitting two.  It is
NOT `Size`, for the reason `VBinKind`'s note gives: `Size` in this model means
the width of ONE value, and a packed operation's register is always 128 bits
while its LANE is 8, 16, 32 or 64. -/
inductive VShiftW where
  | w8 | w16 | w32 | w64
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The lane width in bits.  ⚠️ The LANE COUNT is never written beside it —
`vshiftApply` derives `128 / bits`, for the reason `vlanes` does. -/
def VShiftW.bits : VShiftW → Nat
  | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64

/-- Which (operation, lane width) pairs EXIST, written as data beside the AST for
the reason `bitcntEncodable` is: `Tests/Coverage.lean` asserts the exact declined
set, so the two holes are re-checked by the kernel rather than by a reader. -/
def vshiftEncodable : VShiftOp → VShiftW → Bool
  | _,    .w8  => false        -- no packed byte shift exists, at any operation
  | .sra, .w64 => false        -- and no PSRAQ outside AVX-512
  | _,    _    => true

/-- The assembler spelling.  ⚠️ THE SUFFIX NAMES THE LANE, NOT THE OPERAND SIZE:
`psrad` shifts four 32-bit lanes of a 128-bit register, and every other `w/d/q`
suffix in this AST names the width of the whole value.

⚠️ The two UNENCODABLE pairs are given their real architectural names rather than
a placeholder — `psraq` is a genuine AVX-512 mnemonic and `psllb` is what a byte
shift would be called — because a `mnemonic` that lied about an unreachable case
would be a worse thing to read than one that is simply out of this model's
encoding space.  `vshiftEncodable` is what says which are reachable. -/
def VShiftOp.mnemonic : VShiftOp → VShiftW → String
  | .sll, .w8 => "psllb" | .sll, .w16 => "psllw"
  | .sll, .w32 => "pslld" | .sll, .w64 => "psllq"
  | .srl, .w8 => "psrlb" | .srl, .w16 => "psrlw"
  | .srl, .w32 => "psrld" | .srl, .w64 => "psrlq"
  | .sra, .w8 => "psrab" | .sra, .w16 => "psraw"
  | .sra, .w32 => "psrad" | .sra, .w64 => "psraq"

/-- ⭐⭐⭐ SUB-GROUP B2 — THE SCALAR FLOATING-POINT ARITHMETIC OPERATION, held apart
from the format (SDM Vol. 2B: ADDS?/SUBS?/MULS?/DIVS?, opcodes `0F 58`/`5C`/`59`/`5E`
under the `F3`/`F2` mandatory prefixes).

⚖️ **WHY A FIELD AND NOT SIX MORE CONSTRUCTORS — D268 §8, PRICED ON THIS DRAFT.**
B1 landed `mulss`/`mulsd` as two constructors and said so in terms: *"an op field
would have one member until add, sub and div land, and B2 is where it is priced."*
B2 brings three more operations at two formats, so the choice is one op field
against **eight constructors** where there were two.  The four operations share
their operand shape, their flag rule, their lane-preserving write and their
memory form EXACTLY; only the `SoftFloat` call differs, which is precisely the
shape `VShiftOp` holds above and for the same reason.

⚠️ THE ORDER IS THE OPCODE'S, NOT THE ALPHABET'S, so a reader comparing this to
the SDM's table is not doing an extra mapping in their head. -/
inductive VArithOp where
  /-- ADDSS / ADDSD (`0F 58`). -/
  | add
  /-- MULSS / MULSD (`0F 59`).  ⚠️ The ONLY one of the four B1 landed, and the only
  one whose tininess can be detected before rounding as well as after (D268 §2). -/
  | mul
  /-- SUBSS / SUBSD (`0F 5C`).  `a - b`, and NOT `add` of a negated `b` at the AST
  level: the negation is inside `SoftFloat.faddsub`, where a NaN operand's sign is
  left alone, so folding it here would change what a SNaN propagates. -/
  | sub
  /-- DIVSS / DIVSD (`0F 5E`).  ⚠️ The only one of the four that can raise `ZE`, and
  the rule it carries is **ZE-BEFORE-DE**: a denormal dividend over zero raises `ZE`
  ALONE (SDM Vol. 1 §4.9.2 ranks divide-by-zero above the denormal-operand
  exception, and a masked divide-by-zero returns its special result).  Read on
  silicon, both vendors, before this constructor existed — D269 §2. -/
  | div
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The assembler spelling.  ⚠️ `sz` IS THE FORMAT, as everywhere in sub-group B:
`.q` is binary64 (the `sd` suffix) and every other `Size` is binary32 (`ss`).

⚠️ **THE `.q`-OR-`ss` SHAPE IS B1's, KEPT DELIBERATELY RATHER THAN TIGHTENED.**
`vmul`'s mnemonic read `if sz == .q then "mulsd" else "mulss"`, so `.b` and `.w`
already spelled `mulss`.  Writing `addps`/`mulps` for them here would be WORSE
than that: those are real and DIFFERENT instructions (the packed forms), so the
lie would name something that exists — which is exactly what `VShiftOp.mnemonic`'s
note is about, in the one direction that note does not cover.  ⛔ The right repair
is an encodability table in the shape of `bitcntEncodable`'s, whose declined set IS
asserted in `Tests/Coverage.lean` by
`bitcnt_declined_forms_are_exactly_the_unencodable_ones`; it is NOT taken in this
pricing draft, because it is a change to what the model DECLINES and would not
belong in a commit measuring a refactor's ku.

⚠️ THIS SENTENCE FIRST CITED `vmovsEncodable`, WHICH HAS NO SUCH THEOREM — caught by
`check_citations.py`, not by me.  I took the name from the `VShiftOp` note above,
which cites it for a DIFFERENT property (ranging over all four `Size`s and admitting
two), and carried it into a claim about KERNEL ASSERTION that is not true of it.
⇒ A NAME BORROWED FROM ONE CLAIM ARRIVES IN THE NEXT ONE CARRYING CREDIBILITY IT
DID NOT EARN THERE. -/
def VArithOp.mnemonic (op : VArithOp) (sz : Size) : String :=
  let suffix := if sz == .q then "sd" else "ss"
  match op with
  | .add => "add" ++ suffix
  | .mul => "mul" ++ suffix
  | .sub => "sub" ++ suffix
  | .div => "div" ++ suffix

/-- SUB-GROUP B5's spelling: the packed forms, `ps` for binary32 lanes and `pd` for binary64. ONE
function for both operand shapes, as `mnemonic` is for the scalar forms. -/
def VArithOp.mnemonicP (op : VArithOp) (dbl : Bool) : String :=
  let suffix := if dbl then "pd" else "ps"
  match op with
  | .add => "add" ++ suffix
  | .mul => "mul" ++ suffix
  | .sub => "sub" ++ suffix
  | .div => "div" ++ suffix

/-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 14 — THE PERMUTE (SHUFFLE) GROUP'S KIND.

`pshufd`, `pshuflw` and `pshufhw` are ONE opcode (`0F 70 /r ib`) under three
mandatory prefixes (`66`, `F2`, `F3`), and they are the first operations in this
model that **read a source and write a destination without combining them**: no
lane of the result is a function of the destination's old value, and no lane is a
function of more than one source lane.  A permutation, not an operation.

⚠️ **THERE IS NO LANE-WIDTH FIELD, AND ITS ABSENCE IS THE POINT.**  The reflex
from `VShiftW` is to carry `w16`/`w32` beside the kind, and it would be wrong
twice: `lw` and `hw` are not one function at two widths (they consume DISJOINT
halves of the source, exactly as `punpckl`/`punpckh` do), and `d` is not a third
width of the same function (it replaces the whole register, where both word forms
COPY the untouched quadword through).  The width is a consequence of the kind,
so it is derived in `vshufApply` and written nowhere else.

⛔ **`pshufw` IS NOT IN `VShufKind` BY REGISTER FILE (`0F 70 /r ib` takes MMX operands).**
It was originally declined when this model had no MMX register file (D107); after the
MMX register file was added (D402), `pshufw` was modelled separately as `Op.mmpshufw`
(D405) rather than in this XMM kind. -/
inductive VShufKind where
  /-- `pshufd` (`66 0F 70 /r ib`): four 32-bit lanes selected from the source by
  the four 2-bit fields of the immediate.  The WHOLE register is written. -/
  | d
  /-- `pshuflw` (`F2 0F 70 /r ib`): the source's four LOW words are selected into
  the destination's four low words; **the high quadword is COPIED FROM THE
  SOURCE**, not preserved from the destination — the destination's old value is
  not read at all. -/
  | lw
  /-- `pshufhw` (`F3 0F 70 /r ib`): the source's four HIGH words, selected into
  the destination's four high words, with the source's low quadword copied
  through.  ⚠️ `lw` and `hw` consume DISJOINT halves, so no pre-state whose two
  halves agree can tell them apart. -/
  | hw
  /-- ⭐ D428 — `movshdup` (`F3 0F 16 /r`): dword j := the source's dword (j | 1), PSHUFD's function at the FIXED selector
  F5H. The constructor's imm8 is not read (`vshuf_shdup_ignores_imm`). -/
  | shdup
  /-- ⭐ D428 — `movsldup` (`F3 0F 12 /r`): dword j := the source's dword (j & ~1), PSHUFD's function at A0H. -/
  | sldup
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The assembler spelling.  One mnemonic per kind and no suffix table: unlike
the shifts, the letter in the name (`d`/`lw`/`hw`) is the KIND and not a lane
width, so there is nothing here for a width to disagree with. -/
def VShufKind.mnemonic : VShufKind → String
  | .d => "pshufd" | .lw => "pshuflw" | .hw => "pshufhw"
  | .shdup => "movshdup" | .sldup => "movsldup"

/-- ⭐ D424 — the element width of the AVX2 immediate blends (D424 §3 fork 2 (A)): `d`, VPBLENDD (VEX.66.0F3A.W0 02 /r ib,
32-bit elements, one imm8 bit per dword ACROSS BOTH LANES, so the high lane reads imm8[7:4]); `w`, VPBLENDW (VEX.66.0F3A
0E /r ib, 16-bit elements, the imm8 REPEATED in each lane); since D430 (§3 F4 (A)), `ps`, VBLENDPS (VEX.66.0F3A.WIG 0C /r
ib), VPBLENDD's bit function under the FP spelling. The legacy PBLENDW is `Op.pblendw` (D430 F3 (A)), at `.w`'s function. -/
inductive VBlendKind where
  | d | w | ps
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The VEX spelling (there is no legacy `pblendd`, so the kind names the VEX mnemonic itself). -/
def VBlendKind.mnemonic : VBlendKind → String
  | .d => "vpblendd" | .w => "vpblendw" | .ps => "vblendps"

/-- ⭐ D424 — the imm8 the HIGH lane of a VEX.256 blend reads: VPBLENDD's dwords 7:4 take imm8[7:4]; VPBLENDW repeats the
same imm8 (SDM Vol. 2C VPBLENDD; Vol. 2B PBLENDW, the VEX.256 pseudo-code). D424 wrong rules (c) and (d) swap these. -/
def VBlendKind.hiSel : VBlendKind → BitVec 8 → BitVec 8
  | .d, sel => sel >>> 4
  | .w, sel => sel
  | .ps, sel => sel >>> 4

/-- ⭐ D427 — the (source, destination) element widths of PMOVZX/PMOVSX (SDM Vol. 2B, D427 §3): `bw` byte to word, `bd`
byte to dword, `bq` byte to quadword, `wd` word to dword, `wq` word to quadword, `dq` dword to quadword. All twelve
(signedness × kind) pairs are taken, three of them with no demand in the corpus: the function is parametric. -/
inductive PmovKind where
  | bw | bd | bq | wd | wq | dq
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The source element width f, in bits. -/
def PmovKind.fromBits : PmovKind → Nat
  | .bw | .bd | .bq => 8
  | .wd | .wq => 16
  | .dq => 32

/-- The destination element width t, in bits. -/
def PmovKind.toBits : PmovKind → Nat
  | .bw => 16
  | .bd | .wd => 32
  | .bq | .wq | .dq => 64

/-- ⭐ D429 — the element of the VEX variable blends (SDM Vol. 2C VPBLENDVB, VBLENDVPS, VBLENDVPD): `b` a byte, `ps` a
dword, `pd` a qword. The mask register's element i selects by its TOP bit. -/
inductive VBlendvKind where
  | b | ps | pd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The element width in bits. -/
def VBlendvKind.bits : VBlendvKind → Nat
  | .b => 8 | .ps => 32 | .pd => 64

/-- The VEX spelling (the legacy forms, with the implicit XMM0 mask, joined later in D441 as `legacyMnemonic` / `Op.vblendvx`). -/
def VBlendvKind.mnemonic : VBlendvKind → String
  | .b => "vpblendvb" | .ps => "vblendvps" | .pd => "vblendvpd"

/-- ⭐ D441 (b3): the legacy spelling (XMM0 the implicit mask, `Op.vblendvx`). -/
def VBlendvKind.legacyMnemonic : VBlendvKind → String
  | .b => "pblendvb" | .ps => "blendvps" | .pd => "blendvpd"

/-- The legacy spelling, `pmovzxbw` … `pmovsxdq`; a VEX form prefixes `v`. -/
def PmovKind.mnemonic (sx : Bool) (k : PmovKind) : String :=
  "pmov" ++ (if sx then "sx" else "zx") ++
    (match k with | .bw => "bw" | .bd => "bd" | .bq => "bq" | .wd => "wd" | .wq => "wq" | .dq => "dq")

/-- ⭐⭐⭐ P2 BATCH 37 — THE TWO-SOURCE SHUFFLE, AND WHY IT IS NOT A `VShufKind`.

`shufps` and `shufpd` are 88% of this batch's demand (1,545 + 70 of 1,833) and the
only new SEMANTICS in it.  ⛔⛔ **`VShufKind` IS THE WRONG HOME AND THE REASON IS
STRUCTURAL, NOT STYLISTIC**: every member of that kind selects lanes from ONE
source (`pshufd` permutes its source; `pshuflw`/`pshufhw` permute half of it and
copy the other half THROUGH from the same source).  These read BOTH operands —
the low half of the result comes from the DESTINATION and the high half from the
SOURCE — so `vshufApply`, whose signature takes a single `src`, could not express
them at any kind.  A new constructor, not a new member.

⭐ K DECIDES BOTH, and the bit order is K's big-endian read against the SDM's
`Select4`:
```
   shufps   lane0 ← DEST[imm[1:0]]   lane1 ← DEST[imm[3:2]]
            lane2 ← SRC [imm[5:4]]   lane3 ← SRC [imm[7:6]]
   shufpd   qword0 ← DEST[imm[0]]    qword1 ← SRC[imm[1]]
```
⭐ CONFIRMED BY A THIRD SOURCE before a line was written: LLVM disassembles
`shufps $0x1b,%xmm1,%xmm0` as `xmm0 = xmm0[3,2],xmm1[1,0]` and
`shufpd $0x1,%xmm1,%xmm0` as `xmm0 = xmm0[1],xmm1[0]` — both exactly this rule.

⚠️ BOTH PRESERVE THE YMM UPPER 128 (legacy SSE), which K writes explicitly as
`extractMInt(R3, 0, 128)`.  This model's `XmmReg` is 128 bits wide, so that half
of the rule is carried by the TYPE and there is nothing here to state it. -/
inductive VShufpKind where
  /-- `shufps` (`0F C6 /r ib`): four 32-bit lanes, two from each operand. -/
  | ps
  /-- `shufpd` (`66 0F C6 /r ib`): two 64-bit lanes, one from each operand.
  ⚠️ Only the low TWO bits of the immediate are read; the SDM's `imm8[7:2]` are
  ignored, so a vector varying them cannot witness anything. -/
  | pd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Every two-source shuffle spelling, so a claim can be made about the TYPE. -/
def VShufpKind.all : List VShufpKind := [.ps, .pd]

/-- The assembler spelling.  Two literals, not a concatenation (`quadMnemonic`'s
reason: this is walked character by character inside a kernel `decide`). -/
def VShufpKind.mnemonic : VShufpKind → String
  | .ps => "shufps" | .pd => "shufpd"

/-- ⭐ D428 — the imm8 the HIGH lane of a VEX.256 two-source shuffle reads: VSHUFPS repeats its imm8 in each lane, while
VSHUFPD's high lane reads imm8[3:2] (SDM Vol. 2C VSHUFPD, the VEX.256 pseudo-code; set Z's mutant reading imm8[1:0] is
refused by the rule). `VBlendKind.hiSel`'s device. -/
def VShufpKind.hiSel : VShufpKind → BitVec 8 → BitVec 8
  | .ps, sel => sel
  | .pd, sel => sel >>> 2

/-- ⭐ Z1-8 (D490 §2.1) — the imm8 lane i of an EVEX shuffle reads: VSHUFPS the same imm8 in every lane, VSHUFPD
imm8[2i+1:2i] (SDM Vol. 2B SHUFPD, the EVEX Operation section), so lanes 2 and 3 read bits 5:4 and 7:6, which VEX.256 has
no lane to read. Lane 1 is VEX.256's high lane: `Tests.AnchorsEvexShuf.d490_laneSel_one_is_hiSel`. -/
def VShufpKind.laneSel : VShufpKind → Nat → BitVec 8 → BitVec 8
  | .ps, _, sel => sel
  | .pd, i, sel => sel >>> (2 * i)

/-- D338 (V2): WHICH SHA-NI SHA-256 STEP — three mnemonics (SDM Vol. 2B), one
operand shape each (`NP 0F 38 CC/CD/CB /r`, legacy SSE), so they are KINDS on one
pair of constructors (`Op.vsha`, `Op.vsham`) rather than six constructors.
⚠️ `rnds2` reads a THIRD operand that no field names: XMM0, implicitly (its low
quadword is WK0:WK1).  The two message kinds do not read it.  x86isa refuses all
three (`scripts/oracle_availability.py`, D338); `hwprobe/` referees them. -/
inductive ShaKind where
  /-- `sha256msg1` (`NP 0F 38 CC /r`): the σ0 half of the message schedule for
  four words; only SRC2's LOW dword (W4) is read. -/
  | msg1
  /-- `sha256msg2` (`NP 0F 38 CD /r`): the σ1 half, W16..W19 in one serial chain;
  only SRC2's HIGH two dwords (W14, W15) are read. -/
  | msg2
  /-- `sha256rnds2` (`NP 0F 38 CB /r`, `<XMM0>` implicit): two compression rounds
  over the state split ABEF (SRC2) / CDGH (SRC1, the destination). -/
  | rnds2
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Every SHA-NI SHA-256 spelling, so a claim can be made about the TYPE. -/
def ShaKind.all : List ShaKind := [.msg1, .msg2, .rnds2]

/-- The assembler spelling.  Three literals, not a concatenation (`quadMnemonic`'s
reason: this is walked character by character inside a kernel `decide`). -/
def ShaKind.mnemonic : ShaKind → String
  | .msg1 => "sha256msg1" | .msg2 => "sha256msg2" | .rnds2 => "sha256rnds2"

/-- ⭐ V4 (D342): which AES round an AES-NI instruction performs.  `aesenc` is a
middle round (ShiftRows, SubBytes, MixColumns, AddRoundKey); `aesenclast` the final
one, WITHOUT MixColumns (SDM Vol. 2A AESENC/AESENCLAST; FIPS-197 §5.1). -/
inductive AesKind where
  | enc
  | enclast
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Every AES-NI encryption-round spelling taken. -/
def AesKind.all : List AesKind := [.enc, .enclast]

/-- Whether the round omits MixColumns. -/
def AesKind.last : AesKind → Bool
  | .enc => false | .enclast => true

/-- The legacy spelling; literals, as `ShaKind.mnemonic`. -/
def AesKind.mnemonic : AesKind → String
  | .enc => "aesenc" | .enclast => "aesenclast"

/-- The VEX.128 spelling; literals, as `ShaKind.mnemonic`. -/
def AesKind.vexMnemonic : AesKind → String
  | .enc => "vaesenc" | .enclast => "vaesenclast"

/-- ⭐⭐ P2 BATCH 37 — WHICH LANE WIDTH A SIGN-MASK REDUCES, i.e. WHICH
MNEMONIC.  `Op.vmovmsk` carried no field at all until this batch: it was built for
`pmovmskb` alone (batch 23) and its lane count was the literal sixteen.

`movmskps` is the SAME REDUCTION at a different lane width — one sign bit per
32-bit lane instead of one per byte — so it is a KIND on the existing constructor
and not a new one.  The two are held apart by their BYTES (`66 0f d7` against
`0f 50`), which `scripts/check_encodings.py` is the instrument for.

⚠️ **THE LANE COUNT IS DERIVED FROM `laneBits`, NOT WRITTEN.**  `Op.vmovmsk`'s
semantics folded over a literal `List.range 16`, and the comment beside it already
said why that was a hazard — *"a literal sixteen repeated in the body is a place
for a typo no type can catch"*.  A second kind is exactly the change that would
have paid that price, so the count is `128 / laneBits` and appears once.

⛔ **AND THERE IS STILL NO WIDTH FIELD, MEASURED ON THIS MNEMONIC RATHER THAN
INHERITED FROM `pmovmskb`'s.**  The `r32`/`r64` question has to be asked again for
every mnemonic that has both rows, because the answer is a fact about the
ASSEMBLER and not about the family: `movmskps %xmm1,%eax` and `movmskps %xmm1,%rax`
both assemble to `0f50c1` (measured with `clang -target x86_64-unknown-linux-gnu`,
the assembler `check_encodings.py` uses), exactly as `pmovmskb`'s two rows both give
`660fd7c1`.  K agrees on the other side — `movmskps_r32_xmm.k` and
`movmskps_r64_xmm.k` are the identical `concatenateMInt(mi(60,0), …)` — so the two
SDM rows are one semantics AND one encoding here too.
[[feedback-inherited-diagnosis-is-a-hypothesis]] [[feedback-a-batch-cannot-be-sampled]] -/
inductive VMovMskKind where
  /-- `pmovmskb` (`66 0F D7 /r`): one sign bit per BYTE, sixteen lanes. -/
  | b
  /-- `movmskps` (`0F 50 /r`): one sign bit per 32-bit lane, four lanes. -/
  | ps
  /-- ⭐ D433 F1 (A): `movmskpd` (`66 0F 50 /r`): one sign bit per 64-bit lane, two lanes.  It was declined here
  in writing at ZERO measured demand; D432 §0's census at `556aa7e` read 55 (glibc 52 · coreutils 3), and the
  fold takes it unchanged.  x86isa stalls on it (D433 §1), so set AE's processors are its referee. -/
  | pd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Every kind, so a claim can be made about the TYPE rather than about a list of
literals someone remembered to update — `VMovKind.all`'s reason, and batch 35's. -/
def VMovMskKind.all : List VMovMskKind := [.b, .ps, .pd]

/-- The assembler spelling.

⚠️ TWO LITERALS AND NOT A CONCATENATION, for `quadMnemonic`'s reason: this string
is walked character by character inside a kernel `decide`.
[[feedback-prose-in-a-kernel-reduced-string-is-a-cost]] -/
def VMovMskKind.mnemonic : VMovMskKind → String
  | .b => "pmovmskb" | .ps => "movmskps" | .pd => "movmskpd"

/-- The WIDTH OF ONE LANE in bits, which is the whole semantic content of the
kind: the lane COUNT is `128 / laneBits` and the sign bit of lane `i` sits at
`laneBits * i + (laneBits - 1)`.  Both are derived in `X86.Semantics` and written
nowhere else. -/
def VMovMskKind.laneBits : VMovMskKind → Nat
  | .b => 8 | .ps => 32 | .pd => 64

/-- The one-operand mnemonics. -/
inductive UnKind where
  | inc | dec | neg | not
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The shift mnemonics in the P0 roster (rotates and the arithmetic right shift
are P1). -/
inductive ShiftKind where
  | shl | shr
  /-- P1 BATCH 7: SAR, the ARITHMETIC right shift — the one shift that
  propagates the sign rather than zeros.  `sal` is NOT here: it is an alias of
  `shl` with the same opcode (`/4`), so a post-decode model cannot distinguish
  them and should not (X86/Syntax.lean's header). -/
  | sar
  deriving DecidableEq, Repr, Inhabited, BEq

/-- P1 BATCH 7/8: the ROTATE mnemonics.  They are a separate kind from
`ShiftKind` and not an extension of it, because their flag rules are different
in kind: a rotate's CF is a COPY of a bit that stayed in the value (or, for
`rcl`/`rcr`, a bit that passed THROUGH CF), never a bit that fell off the end,
and CF is an INPUT to two of the four. -/
inductive RotKind where
  | rol | ror
  /-- Rotate THROUGH the carry: the operand and CF together form a `w+1`-bit
  ring (SDM Vol. 2A, RCL/RCR).  This is why their counts are taken modulo 9 and
  17 at widths b and w rather than modulo 8 and 16. -/
  | rcl | rcr
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A shift count: an 8-bit immediate, or CL. -/
inductive ShiftAmt where
  | imm8 (v : BitVec 8)
  | cl
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The sixteen condition codes (SDM Vol. 1 Appendix B / Vol. 2A "Jcc").
Synonyms are collapsed to one constructor per PREDICATE, not one per mnemonic:
`jz`/`je` are the same instruction and a model that distinguishes them is
modelling the assembler, not the machine.  The mnemonic strings a disassembler
prints are in `Cc.mnemonic`. -/
inductive Cc where
  | o | no | b | ae | e | ne | be | a
  | s | ns | p | np | l | ge | le | g
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Evaluate a condition code against the flags (SDM Vol. 2A, "Jcc" table). -/
def Cc.eval : Cc → Flags → Bool
  | .o,  f => f.of
  | .no, f => !f.of
  | .b,  f => f.cf                      -- below / carry / not above-or-equal
  | .ae, f => !f.cf
  | .e,  f => f.zf
  | .ne, f => !f.zf
  | .be, f => f.cf || f.zf
  | .a,  f => !f.cf && !f.zf
  | .s,  f => f.sf
  | .ns, f => !f.sf
  | .p,  f => f.pf
  | .np, f => !f.pf
  | .l,  f => f.sf != f.of
  | .ge, f => f.sf == f.of
  | .le, f => f.zf || (f.sf != f.of)
  | .g,  f => !f.zf && (f.sf == f.of)

def Cc.mnemonic : Cc → String
  | .o => "jo" | .no => "jno" | .b => "jb" | .ae => "jae"
  | .e => "je" | .ne => "jne" | .be => "jbe" | .a => "ja"
  | .s => "js" | .ns => "jns" | .p => "jp" | .np => "jnp"
  | .l => "jl" | .ge => "jge" | .le => "jle" | .g => "jg"

/-- ⭐ EVERY ASSEMBLER SPELLING OF EACH CONDITION (SDM Vol. 1 Appendix B).
`Cc` has one constructor per PREDICATE, because `jz` and `je` are the same
instruction and a model that distinguishes them is modelling the assembler.  But
K's tree files them SEPARATELY — 30 branch mnemonics for these 16 predicates —
so a coverage claim over K's roster has to say which spellings a predicate
accounts for.  That is what this table is: it turns "the synonyms are covered"
from a sentence into a list a theorem can count.

`Cc.mnemonic` above returns the spelling this model PRINTS; these are all the
spellings that decode to it. -/
def Cc.suffixes : Cc → List String
  | .o  => ["o"]              | .no => ["no"]
  | .b  => ["b", "c", "nae"]  | .ae => ["ae", "nb", "nc"]
  | .e  => ["e", "z"]         | .ne => ["ne", "nz"]
  | .be => ["be", "na"]       | .a  => ["a", "nbe"]
  | .s  => ["s"]              | .ns => ["ns"]
  | .p  => ["p", "pe"]        | .np => ["np", "po"]
  | .l  => ["l", "nge"]       | .ge => ["ge", "nl"]
  | .le => ["le", "ng"]       | .g  => ["g", "nle"]

/-- ⭐ AND THE SAME SUFFIXES SPELL EVERY `Jcc`, `SETcc` AND `CMOVcc`, which is
why P1 batch 6 costs almost nothing: K files 30 branch mnemonics, 30 `set`
mnemonics and 30 `cmov` mnemonics, and they are ONE table of sixteen predicates
read three ways.  A model with a `Cc` type gets the second and third for free;
a model with one constructor per mnemonic would have written 90. -/
def Cc.synonyms (c : Cc) : List String := c.suffixes.map ("j" ++ ·)
def Cc.setSpellings (c : Cc) : List String := c.suffixes.map ("set" ++ ·)
def Cc.cmovSpellings (c : Cc) : List String := c.suffixes.map ("cmov" ++ ·)

/-- Every condition code, for the generated coverage table and for exhaustive
tests. -/
def Cc.all : List Cc :=
  [.o, .no, .b, .ae, .e, .ne, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

/-- A branch target. -/
inductive JmpTarget where
  /-- Relative to the address of the NEXT instruction; `d` is already
  sign-extended to 64 bits by the decoder. -/
  | rel (d : Val)
  /-- Indirect through a register or memory operand (always 64-bit in 64-bit
  mode for `jmp`/`call` near forms — SDM Vol. 2A, JMP/CALL). -/
  | indirect (o : Operand)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- P1 BATCH 9: the BIT-TEST group (SDM Vol. 2A, BT/BTC/BTR/BTS).  One kind per
what-happens-after-the-test, because the TEST is identical in all four: CF takes
the selected bit, and only then does the destination change (or not). -/
inductive BitKind where
  /-- Test only — the destination is READ and never written, like `cmp`. -/
  | bt
  | bts | btr | btc
  deriving DecidableEq, Repr, Inhabited, BEq

/-- P1 BATCH 14: the BIT-COUNTING group.  Six mnemonics that share one operand
shape — read one source at the operand width, write one GPR, set flags — and
agree on nothing else.

⭐ THEY ARE ONE CONSTRUCTOR FOR THE REASON `BinKind` IS: the shape is the same
and the RESULT and FLAG RULE are what vary, which is what a kind parameter is
for.  Compare `.shiftx`, which is a separate constructor from `.shift` because
its operand shape really is different (three operands, and a count register that
is not the destination).

⛔ AND THE SDM GIVES THREE DIFFERENT ANSWERS AT A ZERO SOURCE, which is the
whole content of the group and the reason these are not one function with a
flag:
* `popcnt` answers **0** — there are no set bits.
* `lzcnt`/`tzcnt` answer the **OPERAND WIDTH** — 64, 32 or 16, and set CF.
* `bsf`/`bsr` leave the **DESTINATION UNDEFINED** and set ZF.  This is the first
  form in this AST whose undefined region is a REGISTER rather than a flag; see
  the note on `step` and `X86.undefinedRegs`.
* `blsi` answers **0** and is not a count at all — it isolates the lowest set
  bit, `(-src) AND src`. -/
inductive BitCntKind where
  | popcnt | lzcnt | tzcnt | bsf | bsr | blsi
  deriving DecidableEq, Repr, Inhabited, BEq

/-- P1 BATCH 15: the STRING group (SDM Vol. 2A/2B: MOVS, STOS, LODS, CMPS, SCAS).

⭐ THE FIRST FORMS IN THIS AST WITH NO OPERAND FIELD AT ALL, and that is the
point of them rather than an economy.  Every other memory-touching form in this
model names its address in a `ModR/M` byte that the decoder handed us; these
five name theirs NOWHERE.  The addresses are RSI and RDI by opcode, the
accumulator is RAX by opcode, and the only thing the encoding varies is the
WIDTH.  `Operand` therefore has nothing to hold, and a constructor carrying one
would be inventing a field the machine does not have.

⭐ AND THEY ARE THE FIRST FORMS THAT WRITE A POINTER THEY ALSO READ.  Each one
advances RSI and/or RDI by the operand width — **forward or backward according
to DF** — so a single step both dereferences a register and updates it.  DF has
been in `Flags` since P0 and only `cld`/`std` (batch 11) could write it; these
are the first forms that READ it, and the first for which it changes an answer
rather than a bit of output.

⛔ `cmps` COMPUTES `[RSI] − [RDI]`, WHICH IS THE REVERSE OF HOW AT&T PRINTS IT.
clang disassembles the byte `A7` as `cmpsq %es:(%rdi), (%rsi)` — destination
first, as AT&T does everywhere — but the SUBTRACTION is source minus
destination, and the flags are of that difference.  A model written from the
printed operand order gets every `cmps` flag inverted.  ⚠️ `scas` is `RAX −
[RDI]` and would NOT be inverted by the same mistake, so the two do not fail
together and the differential would report `cmps` alone.  Measured against the
oracle before the semantics were written: `[rsi]=a0`, `[rdi]=b0` gives
`cf=1 sf=1 pf=1`, which is `0xa0 − 0xb0`, not `0xb0 − 0xa0`.

Every one of the five exists at all four widths — there is no `Encodable` table
here as there is for `.bitcnt`, because nothing in this group is missing. -/
inductive StringOp where
  | movs | stos | lods | cmps | scas
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The roster's base name for each string form.  The WIDTH is a suffix AT&T
adds (`movsb`/`movsw`/`movsl`/`movsq`), exactly as it does for `shl`, so the
base name is what `p1/roster.tsv` files them under.

⛔ `movs` IS NOT `movsb`/`movsw`/`movslq`.  Those three are `Op.movx` — the
SIGN-EXTENDING moves of batch 10 — and AT&T spells the byte-width string move
`movsb` too.  The two are distinguished here by the ROSTER BASE NAME (`movs`
against `movsw`), which is the only place the ambiguity is resolved; a coverage
claim keyed on the AT&T spelling alone would count one group twice and the
other never. -/
def StringOp.mnemonic : StringOp → String
  | .movs => "movs" | .stos => "stos" | .lods => "lods"
  | .cmps => "cmps" | .scas => "scas"

/-- P1 BATCH 16: THE REPEAT PREFIXES, which turn a string operation into a
loop.  Three constructors because the roster's `prefix` column has three base
names; TWO PREFIX BYTES, because `rep` and `repe` are both `F3`.

⭐ THE SPLIT BETWEEN `.rep` AND `.repe` IS A NAMING FACT, NOT AN ENCODING ONE,
and that is the one thing about this type a reader must not get wrong.  Measured
with clang: `rep cmpsq` and `repe cmpsq` assemble to the IDENTICAL bytes
`f3 48 a7`.  What differs is which string operation the byte prefixes — `F3` on
`movs`/`stos`/`lods` is spelled `rep` and repeats on the count alone, while `F3`
on `cmps`/`scas` is spelled `repe` and ALSO stops on `ZF = 0` — so the same byte
means two different loops depending on whether the instruction it prefixes sets
ZF.  Modelling that as one constructor with a context-dependent rule would hide
the branch inside `step`; modelling it as two makes `repApplies` below the place
where the partition is stated and checked.

⚠️ CONTRAST WITH `bitcntEncodable`, WHICH LOOKS LIKE THIS AND IS NOT.  That table
records which forms HAVE NO ENCODING — an architectural fact.  `repApplies` is a
ROSTER partition: every pair it rejects assembles perfectly well.  A comment
calling both "which forms exist" would be wrong about this one, and the
difference is exactly the sort a later reader would take on trust. -/
inductive RepPrefix where
  /-- `F3` on `movs`/`stos`/`lods`: repeat while RCX ≠ 0, and on nothing else. -/
  | rep
  /-- `F3` on `cmps`/`scas`: repeat while RCX ≠ 0 AND ZF = 1 (`repe`, `repz`). -/
  | repe
  /-- `F2` on `cmps`/`scas`: repeat while RCX ≠ 0 AND ZF = 0 (`repne`, `repnz`). -/
  | repn
  deriving DecidableEq, Repr, Inhabited, BEq

def RepPrefix.all : List RepPrefix := [.rep, .repe, .repn]

def RepPrefix.mnemonic : RepPrefix → String
  | .rep => "rep" | .repe => "repe" | .repn => "repne"

/-- ⭐ EVERY ASSEMBLER SPELLING OF EACH REPEAT PREFIX, for the same reason
`loopSpellings` and `movxSpellings` exist: the roster files FIVE prefix names and
this model has three constructors.  `repz` is `repe` and `repnz` is `repne`, and
clang assembles each pair to identical bytes, so the collapse is a fact about the
machine rather than a convenience. -/
def repSpellings : RepPrefix → List String
  | .rep => ["rep"]
  | .repe => ["repe", "repz"]
  | .repn => ["repne", "repnz"]

/-- WHICH (prefix, string op) PAIRS THIS MODEL CLAIMS — the roster's partition,
written as data beside the AST so that `Tests/Coverage.lean` can assert the exact
set rather than leaving it implicit in a chain of `halt` branches.

⛔ AND IT IS A CLAIM ABOUT THE ROSTER, NOT ABOUT THE MACHINE.  Both rejected
shapes assemble, and one of them was MEASURED against the oracle rather than
assumed:

* `F3` on `cmps`/`scas` spelled `rep` is the SAME INSTRUCTION as `repe` — same
  bytes — so `.rep` on a comparison would be a second name for a form `.repe`
  already covers, and the roster files it only under `repe`/`repz`.
* `F2` on `movs`/`stos`/`lods` (`repne movsq`, `f2 48 a5`) assembles, and
  x86isa EXECUTES IT AS AN UNPREFIXED STRING OP: one iteration, **RCX not
  decremented**, RIP advanced.  That is the oracle declining to treat `F2` as a
  repeat prefix there.  The roster does not file the form and this model does
  not claim it — copying an oracle's treatment of a shape nobody filed would be
  taking a quirk for a specification. -/
def repApplies : RepPrefix → StringOp → Bool
  | .rep, k => k == .movs || k == .stos || k == .lods
  | .repe, k => k == .cmps || k == .scas
  | .repn, k => k == .cmps || k == .scas

/-- ⭐⭐ WHETHER THE REPEAT ENDS IN *THIS* STEP — and it reads the flags the
iteration just wrote, not the incoming ones.

Measured, not assumed: `repe cmpsq` on operands that differ came back with
`ZF = 0` and RIP ADVANCED in the same step, from a pre-state whose incoming ZF
was 0 as well; `repne scasq` on operands that MATCH came back `ZF = 1` and RIP
advanced.  Both predicates therefore fire on the comparison's own result.

⛔ COUNT EXHAUSTION IS NOT IN THIS FUNCTION, AND THAT IS THE BATCH'S FINDING.
See the `.repstrop` case of `step`. -/
def RepPrefix.terminates : RepPrefix → Bool → Bool
  | .rep, _ => false
  | .repe, zf => !zf
  | .repn, zf => zf

/-- P1 BATCH 10: which way a WIDTH-CHANGING move fills the bits it invents.
Two constructors rather than a `Bool` because the two are one character apart in
the mnemonic (`movzbl` / `movsbl`) and opposite in effect, and a `Bool` named
`signed` reads the same at both call sites. -/
inductive MovxKind where
  | zero | sign
  deriving DecidableEq, Repr, Inhabited, BEq

/-- P1 BATCH 10: the IMPLICIT-ACCUMULATOR sign extensions (SDM Vol. 2A,
CBW/CWDE/CDQE and CWD/CDQ/CQO).  Six constructors and no operands at all: the
source and the destination are both fixed by the opcode.

⭐ THE TWO TRIOS DIFFER IN WHERE THE SIGN LANDS, and that is the whole content
of the group.  `cbw`/`cwde`/`cdqe` widen the accumulator IN PLACE — AL into AX,
AX into EAX, EAX into RAX.  `cwd`/`cdq`/`cqo` leave the accumulator alone and
fill **rDX** with copies of its sign bit, which is what makes a
double-width dividend for the `idiv` that always follows.  They are one bit
apart in the opcode (`98` vs `99`) and they write different registers.

The AT&T spellings are the names K's tree files them under, and are the names
this model prints: `cbtw cwtl cltq` and `cwtd cltd cqto`. -/
inductive CextKind where
  | cbw | cwde | cdqe
  | cwd | cdq | cqo
  deriving DecidableEq, Repr, Inhabited, BEq

def CextKind.mnemonic : CextKind → String
  | .cbw => "cbtw" | .cwde => "cwtl" | .cdqe => "cltq"
  | .cwd => "cwtd" | .cdq => "cltd"  | .cqo => "cqto"

/-- P1 BATCH 10: LOOP / LOOPE / LOOPNE (SDM Vol. 2A, LOOP/LOOPcc).  One
constructor per PREDICATE, exactly as `Cc` is: `loopz` is `loope` and `loopnz`
is `loopne` — clang assembles `loopz` and `loope` to the SAME BYTES (`E1 cb`),
and a model that distinguished them would be modelling the assembler.
`loopSpellings` below is the table that says which names each accounts for. -/
inductive LoopKind where
  | loop | loope | loopne
  deriving DecidableEq, Repr, Inhabited, BEq

/-- P1 BATCH 10: the FLAG-CONTROL singles (SDM Vol. 2A, CLC/STC/CMC/CLD/STD;
roster families 54-59).  No operands, one byte each, and each writes EXACTLY ONE
flag and leaves every other bit of the machine alone.

⭐ THEY ARE THE FIRST INSTRUCTIONS IN THIS MODEL THAT WRITE `df` AT ALL.  The
flag has been in `Flags` since P0 and in the differential comparator since P0 —
`Serialize.lean` prints it and diffs it — and until this batch nothing could
change it and no pre-state set it.  See docs/DECISIONS.md D27. -/
inductive FlagOp where
  | clc | stc | cmc | cld | std
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ⭐ T1 of system mode (D636): the four forms that read or write RFLAGS outside the status flags (SDM Vol. 2A CLI; Vol. 2B
POPF, PUSHF and STI). 64-bit operand size only: `pushfw` and `popfw` have no demand and are not modelled. -/
inductive SysFlagOp where
  | pushfq | popfq | cli | sti
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ⭐ T2 of system mode (D637): the six forms that read the world outside the state: a clock, the processor's identity, the
enabled register state, a random source (SDM Vol. 2A CPUID; Vol. 2B RDRAND, RDSEED, RDTSC, RDTSCP; Vol. 2D XGETBV). -/
inductive EnvKind where
  | rdtsc | rdtscp | cpuid | xgetbv
  | rdrand (sz : Size) (r : GPR)
  | rdseed (sz : Size) (r : GPR)
  deriving DecidableEq, Repr, Inhabited, BEq

def EnvKind.mnemonic : EnvKind → String
  | .rdtsc => "rdtsc" | .rdtscp => "rdtscp" | .cpuid => "cpuid" | .xgetbv => "xgetbv"
  | .rdrand .. => "rdrand" | .rdseed .. => "rdseed"

def SysFlagOp.mnemonic : SysFlagOp → String
  | .pushfq => "pushfq" | .popfq => "popfq" | .cli => "cli" | .sti => "sti"

def FlagOp.mnemonic : FlagOp → String
  | .clc => "clc" | .stc => "stc" | .cmc => "cmc"
  | .cld => "cld" | .std => "std"

/-- P1 BATCH 17: the four one-operand members of opcode group `F6`/`F7`
(SDM Vol. 2A, MUL · IMUL · DIV · IDIV).  One operand is written in the
instruction; the other, and the destination, are `RDX:RAX` by opcode.

⭐ THEY ARE ONE KIND BECAUSE THEY ARE ONE ENCODING AND ONE REGISTER PAIR — `/4`,
`/5`, `/6`, `/7` of the same two opcodes — and because the thing that is hard
about them is shared: a result twice as wide as the operand, held in a pair
whose LOW half is the accumulator at every width but one.

⛔ AT `.b` THE PAIR IS `AH:AL`, NOT `DX:AX`.  "byte → AX", says the SDM's table,
and AX is one register.  A model that reached for RDX at every width would be
right at three widths out of four and would silently clobber RDX at the fourth. -/
inductive MulDivKind where
  | mul | imul | div | idiv
  deriving DecidableEq, Repr, Inhabited, BEq

def MulDivKind.mnemonic : MulDivKind → String
  | .mul => "mul" | .imul => "imul" | .div => "div" | .idiv => "idiv"

def MulDivKind.all : List MulDivKind := [.mul, .imul, .div, .idiv]

/-- Is this member of the group a DIVISION — the two whose meaning includes a
fault that depends on the operands?  Named rather than matched inline so the
distinction is one definition and the theorems can quantify over it. -/
def MulDivKind.isDiv : MulDivKind → Bool
  | .div | .idiv => true
  | _ => false

/-! ### P1 BATCH 18 — the DOUBLE-PRECISION SHIFTS

`shld` and `shrd` shift a destination by `n` and fill the vacated bits from a
SECOND operand instead of with zeros, the sign, or the carry.  They are one kind
for the reason `shl`/`shr`/`sar` are: one encoding family (`0F A4`/`A5` and
`0F AC`/`AD`), one count rule, one flag rule, and the only difference is the
DIRECTION — which decides which end of the destination the last bit leaves from
and which end of the source the incoming bits come from.

⛔ THEY ARE THE FIRST FORMS IN THIS MODEL WITH A "BAD PARAMETERS" BRANCH.  The
SDM (Vol. 2A, SHLD/SHRD) masks the count to 5 bits (6 at `.q`) and then says:
"If the count operand is 0, the flags are not affected.  If the count is greater
than the operand size, the result is undefined" — DEST *and* CF, OF, SF, ZF, AF
and PF, all six.  A 5-bit mask reaches 31 and a 16-bit operand is 16 wide, so
the branch is reachable at ONE width only, `.w`, and it is not a corner: over
this harness's own eighty-two pre-states a masked count lands above 16 in
THIRTY-FIVE of them.  Measured on the oracle before this constructor existed —
see docs/DECISIONS.md D52. -/
inductive DShiftKind where
  | shld | shrd
  deriving DecidableEq, Repr, Inhabited, BEq

def DShiftKind.mnemonic : DShiftKind → String
  | .shld => "shld" | .shrd => "shrd"

def DShiftKind.all : List DShiftKind := [.shld, .shrd]

/-- ⭐⭐ D435 F2 (A) — THE FMA3 KIND (SDM Vol. 1 §14.5.2): which of `(x·y) + z`, `(x·y) − z`, `−(x·y) + z`, `−(x·y) − z`
a lane computes, and for the two ALTERNATING kinds which of them an even and an odd lane compute (Vol. 2 VFMADDSUB…:
even lanes SUBTRACT z, odd lanes ADD it; VFMSUBADD… the reverse).  The scalar forms take the first four only. -/
inductive FmaKind where
  | madd | msub | nmadd | nmsub | maddsub | msubadd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The kind's spelling inside `vf…`: six literals. -/
def FmaKind.mnemonic : FmaKind → String
  | .madd => "madd" | .msub => "msub" | .nmadd => "nmadd" | .nmsub => "nmsub"
  | .maddsub => "maddsub" | .msubadd => "msubadd"

/-- An alternating kind: packed only (no scalar instruction exists). -/
def FmaKind.alt : FmaKind → Bool
  | .maddsub | .msubadd => true
  | _ => false

/-- Lane `i`'s `(np, nz)`: whether the product, and whether the addend, enter the sum negated. -/
def FmaKind.lane (k : FmaKind) (i : Nat) : Bool × Bool :=
  match k with
  | .madd => (false, false) | .msub => (false, true) | .nmadd => (true, false) | .nmsub => (true, true)
  | .maddsub => (false, i % 2 == 0) | .msubadd => (false, i % 2 == 1)

/-- ⭐⭐ D435 F2 (A) — THE FMA3 OPERAND ORDER (SDM Vol. 1 §14.5.1): the digits name the operand positions (1 the
destination, 2 VEX.vvvv, 3 ModRM.rm) of the multiplicand x, the multiplier y and the addend z.  NaN priority follows
x, y, z (Table 14-17), so the order is observable beyond the commutative product. -/
inductive FmaOrd where
  | o132 | o213 | o231
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The digits: three literals. -/
def FmaOrd.digits : FmaOrd → String
  | .o132 => "132" | .o213 => "213" | .o231 => "231"

/-- `(x, y, z)` from the operands at positions 1, 2 and 3, written once for every lane and every form. -/
def FmaOrd.xyz {α : Type} (o : FmaOrd) (p1 p2 p3 : α) : α × α × α :=
  match o with
  | .o132 => (p1, p3, p2) | .o213 => (p2, p1, p3) | .o231 => (p2, p3, p1)

/-- ⭐⭐ D436 F3 (A) — THE PACKED CONVERSION KIND (SDM Vol. 2A CVTDQ2PS · CVTPS2DQ · CVTTPS2DQ · CVTDQ2PD · CVTTPD2DQ ·
CVTPS2PD · CVTPD2PS).  The geometry is a function of the kind: `widens` (dq2pd, ps2pd: the low 64 bits into 128),
`narrows` (tpd2dq, pd2ps: 128 into the low 64, bits 127:64 ZEROED), else same-width (128 into 128).  CVTPD2DQ (rounding)
has no demand and is not a kind (D436 F3). -/
inductive CvtKind where
  | dq2ps | ps2dq | tps2dq | dq2pd | tpd2dq | ps2pd | pd2ps
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The legacy spelling: seven literals (the VEX forms put a `v` in front). -/
def CvtKind.mnemonic : CvtKind → String
  | .dq2ps => "cvtdq2ps" | .ps2dq => "cvtps2dq" | .tps2dq => "cvttps2dq" | .dq2pd => "cvtdq2pd"
  | .tpd2dq => "cvttpd2dq" | .ps2pd => "cvtps2pd" | .pd2ps => "cvtpd2ps"

/-- A WIDENING kind reads two 32-bit lanes (the low quadword, or an m64) and writes two 64-bit lanes. -/
def CvtKind.widens : CvtKind → Bool
  | .dq2pd | .ps2pd => true
  | _ => false

/-- A NARROWING kind reads two 64-bit lanes and writes two 32-bit lanes into bits 63:0, bits 127:64 zeroed. -/
def CvtKind.narrows : CvtKind → Bool
  | .tpd2dq | .pd2ps => true
  | _ => false

/-- ⭐⭐ D436 F1 (A) — THE COMPARE PREDICATE'S WORD: LLVM's spelling of imm8 `p` inside `cmp<word>ps` (`nge` but
`nge_uq`, so it is not a function of the bits a reader would guess).  The 32 words are MEASURED from clang and objdump
(`hwprobe/mk_cmp_rows.py --measure`, its `WORD`), written here by `hwprobe/mk_cmp_anchors.py`, and `--check` re-derives
them byte for byte; never typed.  The legacy forms read entries 0-7. -/
-- ⟦D436 CMP-WORD BEGIN — GENERATED by hwprobe/mk_cmp_anchors.py from mk_cmp_rows.WORD; regenerate, never edit⟧
def cmpWords : List String :=
  ["eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord", "eq_uq", "nge", "ngt", "false", "neq_oq", "ge", "gt", "true",
   "eq_os", "lt_oq", "le_oq", "unord_s", "neq_us", "nlt_uq", "nle_uq", "ord_s", "eq_us", "nge_uq", "ngt_uq", "false_os",
   "neq_os", "ge_oq", "gt_oq", "true_us"]
-- ⟦D436 CMP-WORD END⟧

/-- The word of predicate `p` (imm8 bits 4:0). -/
def cmpWord (p : BitVec 5) : String := cmpWords.getD p.toNat ""
/-- ⭐⭐ V5 (D343) — THE NINE VEX.128 FORMS, NESTED UNDER ONE `Op.vex`.  The constructors are
V3's and V4's verbatim (D341, D342); only their home moved.  `X86.Syntax`'s kernel cost is
STRUCTURAL over `Op`'s constructor count (`Op.noConfusion`, the derived `match_on_same_ctor`s,
`Op.anyLocked_eq`, `Op.ctorElim` all scale with it), so a family nested under one constructor
stops the outer inductive growing — D71's remedy for `Cpu`'s fields, applied to the AST.
Every consumer routes `.vex v` to a function over `VexOp`; no rule changed. -/
inductive VexOp where
  /-- ⭐⭐⭐ V3 (D341) — THE VEX.128 TWIN OF A REGISTER MOVE (`vmovdqa vmovdqu vmovaps
  vmovups vmovapd vmovupd`, SDM Vol. 2B): the same transfer as `vmov`, written through
  `setXmmVex128`, so bits 255:128 of the destination's YMM register become ZERO where the
  legacy form preserves them (SDM Vol. 1 §14.1.2).  Register forms only. -/
  | vexmov (k : VMovKind) (dst src : XmmReg)
  /-- ⭐⭐ V3 (D341) — `vmovddup xmm, xmm` (VEX.128 F2 0F 12): `vddupR`'s value, written
  through `setXmmVex128`. -/
  | vexddup (dst src : XmmReg)
  /-- ⭐⭐⭐ V3 (D341) — THE VEX.128 TWIN OF A PACKED BINARY OPERATION, register form:
  `dst := src1 op src`, where `src1` is the NON-DESTRUCTIVE first source named by
  VEX.vvvv and `src` the ModRM.rm operand the legacy form already names.  The 128-bit
  function is `vbinApply`'s, with `src1` in the place the legacy form gives its
  DESTINATION — so `vpandn` complements `src1` and `vpcmpgt` asks `src1 > src`, exactly
  as `pandn`/`pcmpgt` ask of their destination (SDM Vol. 2B: VPANDN `DEST ← (NOT SRC1)
  AND SRC2`).  Kinds in `VBinKind.vexTaken` (differential, D339) or `VBinKind.vexSilTaken`
  (silicon-refereed) are taken — currently all 87 `VBinKind` constructors. -/
  | vexbin (k : VBinKind) (dst src1 src : XmmReg)
  /-- ⭐⭐ V4 (D342) — THE VEX.128 TWIN OF A PACKED BINARY OPERATION, MEMORY form:
  `dst := src1 op [ea]`, the 128-bit operand at `ea` in the place `vexbin` gives its
  ModRM.rm register.  ⛔ NO ALIGNMENT CHECK, and that is the departure from `vbinm`: a
  VEX-encoded m128 operand of Exception Type 4 does not fault on a misaligned address (SDM
  Vol. 2A Table 2-21; x86isa's `logical.lisp` passes `inst-ac? nil` for the VEX form), where
  the legacy form's #GP(0) is `vbinm`'s.  Kinds in `VBinKind.vexMemTaken` (differential, D342/D353) or `VBinKind.vexSilMemTaken`
  (silicon-refereed, D350+) are taken; `step` refuses any other as unimplemented. -/
  | vexbinm (k : VBinKind) (dst src1 : XmmReg) (ea : Ea)
  /-- ⭐⭐ V4 (D342) — VAESENC / VAESENCLAST (VEX.128 66 0F38 DC/DD): `dst := round(src1, src)`,
  `src1` (VEX.vvvv) the state and `src` (ModRM.rm) the round key, written through `setXmmVex128`
  (bits 255:128 ZEROED).  Register form only; silicon-refereed. -/
  | vexaes (k : AesKind) (dst src1 src : XmmReg)
  /-- ⭐⭐ V4 (D342) — VPCLMULQDQ (VEX.128 66 0F3A 44 /r ib): the carry-less product of `src1`'s
  quadword imm8[0] and `src`'s quadword imm8[4] (the other imm8 bits ignored), written through
  `setXmmVex128`.  Register form only; silicon-refereed. -/
  | vexclmul (dst src1 src : XmmReg) (imm : BitVec 8)
  /-- ⭐ D446 (STATUS-paris row 144) — VPCLMULQDQ at VEX.256 (VEX.256.66.0F3A.WIG 44 /r ib): `vexclmul`'s product on EACH
  128-bit lane with the ONE imm8 (`src1`'s quadword imm8[0] and `src`'s quadword imm8[4] of that lane), through `setYmm`
  (both halves written).  Register form only; silicon-refereed (set AR, its own CPUID bit, 07H.0:ECX[10]). -/
  | vexclmul256 (dst src1 src : XmmReg) (imm : BitVec 8)
  /-- ⭐ V4 (D342) — VPSHUFB (VEX.128 66 0F38 00 /r): `vshufbApply src1 src` — `src1` the DATA (where
  the legacy form reads its destination) and `src` the control — through `setXmmVex128`. -/
  | vexshufb (dst src1 src : XmmReg)
  /-- ⭐ V4 (D342) — VPALIGNR (VEX.128 66 0F3A 0F /r ib): `valignrApply src1 src imm`, `src1` in the
  legacy destination's (high) place, through `setXmmVex128`. -/
  | vexalignr (dst src1 src : XmmReg) (imm : BitVec 8)
  /-- ⭐ V4 (D342) — VPSLLDQ / VPSRLDQ (VEX.128 66 0F 73 /7 ib, /3 ib): `dst` is VEX.vvvv and `src`
  the ModRM.rm register; `vshiftdqApply`'s value, through `setXmmVex128`. -/
  | vexshiftdq (left : Bool) (dst src : XmmReg) (cnt : BitVec 8)
  /-- ⭐ D430 (§3 F1 (A)) — VPSLLDQ / VPSRLDQ at VEX.256 (VEX.256.66.0F.WIG 73 /7 ib, /3 ib): `dst` is VEX.vvvv and `src`
  the ModRM.rm register; `vshiftdqApply` on EACH 128-bit lane with the ONE imm8, through `setYmm` (no byte crosses a lane;
  D430 wrong rule (c) shifts all 256 bits). Silicon-refereed (x86isa refuses both, D430 §6). -/
  | vexshiftdq256 (left : Bool) (dst src : XmmReg) (cnt : BitVec 8)
  /-- ⭐⭐⭐ V6 (D344) — THE VEX.256 TWIN OF A REGISTER MOVE: all 256 bits of `src`'s YMM
  register to `dst`'s, through `setYmm` (both halves WRITTEN).  Register forms only. -/
  | vexmov256 (k : VMovKind) (dst src : XmmReg)
  /-- ⭐⭐ V6 (D344) — `vmovddup ymm, ymm` (VEX.256 F2 0F 12): `vexddup`'s value in each
  128-bit lane separately (SDM Vol. 2B MOVDDUP: `DEST[191:128] ← SRC[191:128]`,
  `DEST[255:192] ← SRC[191:128]`), never the low quadword copied across lanes. -/
  | vexddup256 (dst src : XmmReg)
  /-- ⭐ D359 — `vmovddup m64, xmm` (VEX.128): the quadword at `ea` in both halves, bits 255:128 zeroed. -/
  | vexddupm (dst : XmmReg) (ea : Ea)
  /-- ⭐ D359 — `vmovddup m256, ymm` (VEX.256): the low lane duplicates the quadword at `ea`, the high lane the
  quadword at `ea + 16` (SDM: `DEST[191:128] ← SRC[191:128]`), never `ea + 8`. -/
  | vexddupm256 (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ V6 (D344) — THE VEX.256 TWIN OF A PACKED BINARY OPERATION, register form:
  `vexbin`'s 128-bit function applied to the low halves and, separately, to the high
  halves of `src1` and `src`.  Every kind `VBinKind.vexTaken` lists is lane-wise, so
  this is the whole 256-bit rule. -/
  | vexbin256 (k : VBinKind) (dst src1 src : XmmReg)
  /-- ⭐⭐ V7 (D345), widened by `VShufpKind` in D428 (F1 (A)) — VSHUFPS / VSHUFPD (VEX.128 / VEX.256 [66] 0F C6 /r ib):
  `vshufpApply k src1 src sel`, `src1` (VEX.vvvv) in the legacy destination's place. At VEX.256 each lane selects WITHIN
  itself, the high lane at `k.hiSel sel` (the same imm8 for `ps`, imm8[3:2] for `pd`). Register forms only;
  silicon-refereed (x86isa refuses every length, D345 and D428). -/
  | vexshufp (k : VShufpKind) (dst src1 src : XmmReg) (sel : BitVec 8)
  | vexshufp256 (k : VShufpKind) (dst src1 src : XmmReg) (sel : BitVec 8)
  /-- ⭐ D423 — VPSHUFD / VPSHUFLW / VPSHUFHW (VEX.{128,256}.{66,F2,F3}.0F 70 /r ib, VEX.vvvv = 1111b): `vshufApply k`, the
  legacy `0F 70` group's function, on `src`. VEX.128 zeroes the destination's bits 255:128; VEX.256 applies the SAME
  imm8 to each 128-bit lane (vpshuflw/vpshufhw permute the low/high four words of EACH lane and copy the other
  quadword of that lane). Silicon-refereed (x86isa refuses all six; memory twins `vexshufm`/`vexshufm256` joined in D428 below). -/
  | vexshuf (k : VShufKind) (dst src : XmmReg) (sel : BitVec 8)
  | vexshuf256 (k : VShufKind) (dst src : XmmReg) (sel : BitVec 8)
  /-- ⭐ D428 — the memory forms of `vexshuf`/`vexshuf256`: `vshufApply k` on the 16 (32) bytes at `ea`, no alignment check
  (VEX Exception Type 4). Taken for VMOVSHDUP/VMOVSLDUP because set Z probes them (D428 §8's fork); the 0F 70 group's
  memory forms ride the same constructors. Silicon-refereed. -/
  | vexshufm (k : VShufKind) (dst : XmmReg) (ea : Ea) (sel : BitVec 8)
  | vexshufm256 (k : VShufKind) (dst : XmmReg) (ea : Ea) (sel : BitVec 8)
  /-- ⭐ D428 — VPALIGNR ymm (VEX.256.66.0F3A.WIG 0F /r ib): `valignrApply` on each 128-bit lane with the SAME imm8, each
  lane's own concatenation (never one 512-bit one, D428 wrong rule (g)). Register form only (F5 (A)). Silicon-refereed. -/
  | vexalignr256 (dst src1 src : XmmReg) (imm : BitVec 8)
  /-- ⭐ D424 — VPERMQ (VEX.256.66.0F3A.W1 00 /r ib, VEX.vvvv = 1111b): `vpermqApply`, `DEST.q[i] := SRC.q[imm8[2i+1:2i]]`
  over all FOUR quadwords, so an output quadword may come from either 128-bit lane. The model's first function that moves
  data ACROSS the lane boundary: it is not a 128-bit function applied per lane. SRC is a ymm register or the 32 bytes at
  `ea`, no alignment check (VEX Exception Type 4). There is no VEX.128 form. Silicon-refereed (x86isa refuses both). -/
  -- ⭐ D437 F10: `fp` is VPERMPD (VEX.256.66.0F3A.W1 01 /r ib), VPERMQ's selection bit for bit, read only by the mnemonic.
  -- Register form only: VPERMPD's m256 has no demand and no row, so the memory constructor does not spell it.
  | vexpermq (fp : Bool) (dst src : XmmReg) (sel : BitVec 8)
  | vexpermqm (dst : XmmReg) (ea : Ea) (sel : BitVec 8)
  /-- ⭐ D431 (§2 F1 (A)) — VPERMD / VPERMPS (VEX.256.66.0F38.W0 36 / 16 /r): `vpermdApply`, `DEST.d[i] := SRC.d[IDX.d[i]
  & 7]` over all EIGHT dwords, so an output dword may come from either lane. `idx` is VEX.vvvv; SRC is ModRM.rm or the 32
  bytes at `ea`, no alignment check. `fp` (the PS spelling) is read only by the mnemonic. There is no VEX.128 form.
  Silicon-refereed (x86isa refuses all four, D431 §5). -/
  | vexpermd (fp : Bool) (dst idx src : XmmReg)
  | vexpermdm (fp : Bool) (dst idx : XmmReg) (ea : Ea)
  /-- ⭐ D424 — VPBLENDD / VPBLENDW (VEX.{128,256}.66.0F3A 02 / 0E /r ib): `vblendApply k src1 src sel`, element `i` from
  `src` where imm8 bit `i` is set, else from `src1` (VEX.vvvv). VEX.128 zeroes the destination's bits 255:128; VEX.256's
  high lane reads `k.hiSel sel` (imm8[7:4] for dwords, the same imm8 for words). The memory forms are `vexblendm` (D609);
  silicon-refereed (x86isa refuses all four). -/
  | vexblend (k : VBlendKind) (dst src1 src : XmmReg) (sel : BitVec 8)
  | vexblend256 (k : VBlendKind) (dst src1 src : XmmReg) (sel : BitVec 8)
  /-- ⭐ D426 — VPERM2I128 / VPERM2F128 (VEX.256.66.0F3A.W0 46 / 06 /r ib; there is no VEX.128 form): each 128-bit lane of
  `dst` is one of four candidates, `src1`'s low or high lane or `src`'s low or high lane (`vperm2Apply`). The low lane
  takes candidate imm8[1:0] and is zeroed if imm8[3]; the high lane takes imm8[5:4] and is zeroed if imm8[7]; imm8 bits
  2 and 6 are ignored. `src` is a ymm register or the 32 bytes at `ea`, no alignment check. `fp` (the F spelling) is
  read only by the mnemonic, `vexins128`'s reason. Silicon-refereed (x86isa refuses all four, D426 §6). -/
  | vexperm2 (fp : Bool) (dst src1 src : XmmReg) (sel : BitVec 8)
  | vexperm2m (fp : Bool) (dst src1 : XmmReg) (ea : Ea) (sel : BitVec 8)
  /-- ⭐ D427 — VPMOVZX / VPMOVSX (VEX.{128,256}.66.0F38.WIG 30-35 / 20-25 /r, VEX.vvvv = 1111b): `vpmovxApply sx k` on
  the source's low elements, 128/t of them at VEX.128 (bits 255:128 ZEROED) and 256/t at VEX.256. ⛔ VEX.256 is NOT per
  lane: the destination's high lane comes from the source's later elements (D427 wrong rule (c)). The memory forms read
  exactly (elements × f) bits at `ea`, with no alignment check. Silicon-refereed (x86isa refuses every form, D427 §6). -/
  | vexpmovx (sx : Bool) (k : PmovKind) (dst src : XmmReg)
  | vexpmovx256 (sx : Bool) (k : PmovKind) (dst src : XmmReg)
  | vexpmovxm (sx : Bool) (k : PmovKind) (dst : XmmReg) (ea : Ea)
  | vexpmovxm256 (sx : Bool) (k : PmovKind) (dst : XmmReg) (ea : Ea)
  /-- ⭐ D429 — VPBLENDVB / VBLENDVPS / VBLENDVPD (VEX.{128,256}.66.0F3A.W0 4C / 4A / 4B /r /is4): element i of `dst` :=
  `src`'s (ModRM.rm) if the TOP bit of `msk`'s element i is set, else `src1`'s (VEX.vvvv); `msk` is the register named
  by imm8[7:4]. VEX.128 zeroes bits 255:128; VEX.256 applies the same rule to each lane (no element crosses a lane).
  The memory forms are `vexblendvm` (D609). Silicon-refereed (x86isa refuses all twelve, D429 §6). -/
  | vexblendv (k : VBlendvKind) (dst src1 src msk : XmmReg)
  | vexblendv256 (k : VBlendvKind) (dst src1 src msk : XmmReg)
  /-- ⭐ D609 — the six blends with a MEMORY second source: `vexblend`'s and `vexblendv`'s own functions, SRC2 the 16 bytes at
  `ea` (VEX.128, bits 255:128 zeroed) or the 32 (VEX.256, `y`), no alignment check (VEX Exception Type 4). One constructor a
  family, the length a flag, where the register forms have two. Silicon-refereed (set CR; x86isa refuses the family). -/
  | vexblendm (k : VBlendKind) (y : Bool) (dst src1 : XmmReg) (ea : Ea) (sel : BitVec 8)
  | vexblendvm (k : VBlendvKind) (y : Bool) (dst src1 : XmmReg) (ea : Ea) (msk : XmmReg)
  /-- ⭐⭐ V7 (D345), widened to every `VShiftOp` by D417 — VPSRAW/VPSRAD (VEX 66 0F E1/E2 /r), and since D417
  VPSRLW/D/Q (D1/D2/D3) and VPSLLW/D/Q (F1/F2/F3), with an XMM count: each element of `src1` shifted by
  `cnt`'s low 64 bits, unsigned.  The count register is an XMM even at VEX.256, and ONE count applies to both
  lanes (SDM Vol. 2B, the VEX.256 pseudo-code).  `w` is the legacy shift's lane width; `vshiftEncodable op w`
  says which exist (no byte shift at any op, no `.sra .w64`). -/
  | vexshiftx (op : VShiftOp) (w : VShiftW) (dst src1 cnt : XmmReg)
  | vexshiftx256 (op : VShiftOp) (w : VShiftW) (dst src1 cnt : XmmReg)
  /-- ⭐⭐ V7 (D345), widened by D417 — the packed shifts by imm8 (VEX 66 0F 71/72/73, ModRM.reg /2 `srl`,
  /4 `sra`, /6 `sll`, ib): `dst` is VEX.vvvv and `src` the ModRM.rm register, as `vexshiftdq`. -/
  | vexshifti (op : VShiftOp) (w : VShiftW) (dst src : XmmReg) (cnt : BitVec 8)
  | vexshifti256 (op : VShiftOp) (w : VShiftW) (dst src : XmmReg) (cnt : BitVec 8)
  /-- ⭐⭐⭐ V7 (D345) — VADDPS / VSUBPS / VMULPS (VEX 0F 58 / 5C / 59 /r): `vparithAll`'s binary32 lanes
  of `src1 op src`, rounded under MXCSR.RC; MXCSR's sticky flags are the OR over every lane (four at
  VEX.128, EIGHT at VEX.256).  Only `add`, `sub` and `mul` are taken (D345); `div` is refused.
  ⭐ D434 F1 (A): WIDENED BY `dbl`, the legacy `Op.vparith`'s own field, so VADDPD / VSUBPD / VMULPD (VEX 66 0F 58 / 5C /
  59 /r) are `vparithAll op true`: two binary64 lanes at VEX.128, four at VEX.256.  `div` stays refused at both.
  ⭐ D437 F5: `div` is now TAKEN at these two register forms (VDIVPS / VDIVPD, VEX 0F 5E, set AK2 on silicon); the memory
  forms `vexparithm` / `vexparithm256` still refuse it. -/
  | vexparith (op : VArithOp) (dbl : Bool) (dst src1 src : XmmReg)
  | vexparith256 (op : VArithOp) (dbl : Bool) (dst src1 src : XmmReg)
  /-- ⭐⭐ D434 F2 (A) — VADDSUBPS / VADDSUBPD (VEX F2 / 66 0F D0 /r): `vaddsubAll`, lane i `src1[i] - src[i]` for even i
  and `src1[i] + src[i]` for odd i, rounded under MXCSR.RC, LANE-OR flags; VEX.128 zeroes YMM 255:128. -/
  | vexaddsub (dbl : Bool) (dst src1 src : XmmReg)
  | vexaddsub256 (dbl : Bool) (dst src1 src : XmmReg)
  /-- ⭐⭐ D434 F3 (A) — VCOMISS / VCOMISD / VUCOMISS / VUCOMISD (VEX.LIG 0F 2F / 2E /r): the legacy `Op.vcomis` /
  `vcomism` rule at a VEX encoding, no vector register written (`Tests.AnchorsVexFp` proves each equals its legacy twin's
  step).  VEX.vvvv must be 1111b (decode trust). -/
  | vexcomis (ordered : Bool) (sz : Size) (dst src : XmmReg)
  | vexcomism (ordered : Bool) (sz : Size) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ D435 F2 (A) — FMA3 (VEX.66.0F38, W0 binary32 / W1 binary64 by `dbl`): lane `i` of `dst` becomes
  `SoftFloat.ffma` of `(x, y, z) = o.xyz dst src2 src3` with `k.lane i`'s signs, ROUNDED ONCE under MXCSR.RC, LANE-OR
  flags (`fmaAll`).  `dst` is operand 1, `src2` VEX.vvvv, `src3` ModRM.rm.  VEX.128 zeroes YMM 255:128; VEX.256 is the
  rule per 128-bit lane.  The memory forms read m128 / m256 (no alignment rule). -/
  | vexfma (k : FmaKind) (o : FmaOrd) (dbl : Bool) (dst src2 src3 : XmmReg)
  | vexfma256 (k : FmaKind) (o : FmaOrd) (dbl : Bool) (dst src2 src3 : XmmReg)
  | vexfmam (k : FmaKind) (o : FmaOrd) (dbl : Bool) (dst src2 : XmmReg) (ea : Ea)
  | vexfmam256 (k : FmaKind) (o : FmaOrd) (dbl : Bool) (dst src2 : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ D435 F2 (A) — the SCALAR FMA3 forms (`ss` / `sd`, VEX.LIG): the low lane only (`fmaLow`); `dst`'s bits
  127:w are KEPT and YMM 255:128 zeroed.  The memory form reads m32 / m64.  `maddsub` / `msubadd` are REFUSED: no scalar
  instruction exists. -/
  | vexfmas (k : FmaKind) (o : FmaOrd) (dbl : Bool) (dst src2 src3 : XmmReg)
  | vexfmasm (k : FmaKind) (o : FmaOrd) (dbl : Bool) (dst src2 : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ D436 F2 (A) — VCMPPS / VCMPPD at all 32 predicates (VEX 0F C2 /r ib, `p` = imm8 bits 4:0, SDM Vol. 2A Table 1-2):
  lane i of `dst` is all ones when `cmpHolds p (fcmp src1[i] src2[i])` and zero otherwise; IE on an SNaN, or a QNaN when
  `cmpSignals p`; DE on a denormal when no operand is a NaN; LANE-OR (`cmpAll`).  VEX.128 zeroes YMM 255:128; VEX.256 is
  the rule per 128-bit half.  The memory forms read m128 / m256 (no alignment rule).  x86isa refuses them (D436 §1). -/
  | vexcmp (dbl : Bool) (p : BitVec 5) (dst src1 src2 : XmmReg)
  | vexcmp256 (dbl : Bool) (p : BitVec 5) (dst src1 src2 : XmmReg)
  | vexcmpm (dbl : Bool) (p : BitVec 5) (dst src1 : XmmReg) (ea : Ea)
  | vexcmpm256 (dbl : Bool) (p : BitVec 5) (dst src1 : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ D436 F2 (A) — VCMPSS / VCMPSD (VEX.LIG): the low lane is `cmpLow` of SRC1 and SRC2, bits 127:w come from
  SRC1 (VEX.vvvv), NOT from the destination, and YMM 255:128 are zeroed.  The memory form reads m32 / m64. -/
  | vexcmps (dbl : Bool) (p : BitVec 5) (dst src1 src2 : XmmReg)
  | vexcmpsm (dbl : Bool) (p : BitVec 5) (dst src1 : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ D436 F3 (A) — the VEX packed conversions (VEX.vvvv 1111b): `cvtpkAll k` per 128-bit unit.  VEX.128 zeroes
  YMM 255:128 (a narrowing: 255:64).  VEX.256: same-width 256 → 256, widening 128 (or m128) → 256, narrowing 256 (or
  m256) → 127:0 with 255:128 zeroed.  No memory form states an alignment.  x86isa refuses them (D436 §1). -/
  | vexcvtpk (k : CvtKind) (dst src : XmmReg)
  | vexcvtpk256 (k : CvtKind) (dst src : XmmReg)
  | vexcvtpkm (k : CvtKind) (dst : XmmReg) (ea : Ea)
  | vexcvtpkm256 (k : CvtKind) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ D436 F4 (A) — VCVTSI2SD / VCVTSI2SS: the legacy lane rule (`cvtsi2Low`) with SRC1 (VEX.vvvv) in the
  destination's place, so bits 127:w come from SRC1, and YMM 255:128 zeroed.  VEX.W1 reads an int64. -/
  | vexcvtsi2 (dbl wide : Bool) (dst src1 : XmmReg) (src : GPR)
  /-- D436 F4 (A) — VCVTSD2SS (`vcvtsd2ssLow` with SRC1's bits 127:32), at a register or an m64. -/
  | vexcvtsd2ss (dst src1 src : XmmReg)
  | vexcvtsd2ssm (dst src1 : XmmReg) (ea : Ea)
  /-- D436 F4 (A) — VCVTSS2SD (`vcvt2sdLow` and `cvtss2sdFlags` with SRC1's bits 127:64), at a register. -/
  | vexcvtss2sd (dst src1 src : XmmReg)
  /-- D436 F4 (A) — VCVTTSD2SI / VCVTTSS2SI: the legacy truncation into a GPR, exactly (VEX.W the width; VEX.vvvv
  must be 1111b, decode trust).  `d436_vexcvtt2si_is_legacy` says it steps as `vcvtt2si`. -/
  | vexcvtt2si (dbl wide : Bool) (dst : GPR) (src : XmmReg)
  /-- ⭐⭐ V7 (D345) — VPMOVMSKB (VEX 66 0F D7 /r): the sign bit of each byte of `src` into the GPR `dst`,
  zero-extended to 64 bits; 16 bits at VEX.128, 32 at VEX.256 (bits 31:16 from the high lane).  No vector
  register is written.
  ⭐ D433 F2 (A): WIDENED BY A `VMovMskKind`, the legacy arm's own field, so VMOVMSKPS (VEX 0F 50 /r) and VMOVMSKPD
  (VEX 66 0F 50 /r) are the same reduction at 32- and 64-bit lanes.  The high lane's bits land at `128 / laneBits`
  (16 for `.b`, 4 for `.ps`, 2 for `.pd`), never at a fixed 16.  VEX.vvvv must be 1111b (decode trust). -/
  | vexmovmskb (k : VMovMskKind) (dst : GPR) (src : XmmReg)
  | vexmovmskb256 (k : VMovMskKind) (dst : GPR) (src : XmmReg)
  /-- ⭐⭐ V8c (D350) — THE VEX.256 MEMORY TWIN of a packed binary operation: `vexbin256`'s per-lane value
  with the 32 bytes at `ea` as the second source, bytes 15:0 the low lane's and 31:16 the high lane's.  No
  alignment check, as `vexbinm` (D342).  Taken for `VBinKind.vexSilMemTaken` (silicon-refereed, D350) and, since
  V9a (D353), `VBinKind.vexMemTaken` (differential). -/
  | vexbinm256 (k : VBinKind) (dst src1 : XmmReg) (ea : Ea)
  /-- ⭐⭐ V8c (D350), widened by `Size` in D425 (§3 fork 1 (A), D417's `VShiftOp` precedent) — VPBROADCASTB/W/D/Q
  (VEX 66 0F38 78 / 79 / 58 / 59 /r, VEX.vvvv = 1111b): every `sz` element of `dst` := the source's LOW `sz` element,
  from an xmm register or from the `sz.bytes` bytes at `ea` (no alignment check). VEX.128 zeroes bits 255:128; VEX.256
  fills both lanes. `bcast sz` is the 128-bit lane. Silicon-refereed (D350 for `.d`, D425 for `.b` `.w` `.q`).
  Widened by `fp` in D430 (§3 F2 (A), `vexbcast128m`'s precedent): VBROADCASTSS (VEX 66 0F38 18, `fp` at `.d`) and
  VBROADCASTSD (VEX.256 66 0F38 19, `fp` at `.q`) are VPBROADCASTD's / VPBROADCASTQ's bit function under the FP spelling,
  so `fp` is read only by the mnemonic. No encoding gives `fp` at `.b` or `.w`, or VBROADCASTSD at VEX.128. -/
  | vexbcast (fp : Bool) (sz : Size) (dst src : XmmReg)
  | vexbcast256 (fp : Bool) (sz : Size) (dst src : XmmReg)
  | vexbcastm (fp : Bool) (sz : Size) (dst : XmmReg) (ea : Ea)
  | vexbcastm256 (fp : Bool) (sz : Size) (dst : XmmReg) (ea : Ea)
  /-- ⭐ D425 — VBROADCASTI128 / VBROADCASTF128 (VEX.256.66.0F38.W0 5A / 1A /r, memory only; VEX.L = 0 is #UD): both
  128-bit lanes of `dst` := the 16 bytes at `ea`, no alignment check. One bit function at two opcodes; `fp` (the F
  spelling) is read only by the mnemonic, `vexins128`'s reason. Silicon-refereed (x86isa refuses both, D425 §6). -/
  | vexbcast128m (fp : Bool) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ V9b (D354) — THE VEX MEMORY FORMS OF THE SIX PACKED MOVES (`vmovdqa vmovdqu vmovaps vmovups
  vmovapd vmovupd`, SDM Vol. 2B), split load from store for D91's reason (no type that can spell a
  memory-to-memory move).  VEX.128 load: `dst[127:0] ← m128`, bits 255:128 ZEROED (`setXmmVex128`).
  VEX.256 load: the low lane from bytes 15:0 and the high lane from bytes 31:16 (`setYmm`).  Stores write
  16 or 32 bytes and no register.  ⛔ THE ALIGNMENT IS `VMovKind.aligned`'s, AT THE ACCESS'S OWN WIDTH:
  `dqa` `aps` `apd` raise #GP(0) unless the address is a multiple of 16 at VEX.128 and of **32** at VEX.256
  (`alignedVex`); the other three never fault on alignment.  x86isa does not implement either check (D91,
  re-read at P1 for D354), so the rule is carried by theorem, not by the differential. -/
  | vexload (k : VMovKind) (dst : XmmReg) (ea : Ea)
  | vexstore (k : VMovKind) (ea : Ea) (src : XmmReg)
  | vexload256 (k : VMovKind) (dst : XmmReg) (ea : Ea)
  | vexstore256 (k : VMovKind) (ea : Ea) (src : XmmReg)
  /-- ⭐⭐ D369 — VZEROUPPER (VEX.128 0F 77): bits 255:128 of YMM0–15 zeroed (sixteen in 64-bit mode), every
  other bit of state kept, no flag written (SDM Vol. 2C VZEROUPPER).  No operands.  VEX.L = 1 (`c5 fc 77`) is
  VZEROALL, a different instruction, and is not this constructor.  Differentially tested (x86isa `x86-vzeroupper`). -/
  | vexzeroupper

  /-- ⭐⭐ V10 (D361) — THE VEX MEMORY TWINS OF THE SILICON ROWS.  Each is its register twin with ModRM.rm read from
  `ea`, no alignment check (VEX Exception Type 4, `vexbinm`'s rule): VPSHUFB's memory operand is the CONTROL, and
  VPALIGNR's is the LOW half of the concatenation.  VEX.128 only for these two (the model has no VEX.256 register
  form of either).  Silicon-refereed: x86isa refuses all of them (D361 P1). -/
  | vexshufbm (dst src1 : XmmReg) (ea : Ea)
  | vexalignrm (dst src1 : XmmReg) (ea : Ea) (imm : BitVec 8)
  /-- ⭐⭐ V10 (D361) — VADDPS / VSUBPS / VMULPS with the second source from memory: 16 bytes at VEX.128, 32 at
  VEX.256 (bytes 31:16 the high lane's).  The SIMD flags are the OR over both lanes, as `vexparith256`'s. -/
  | vexparithm (op : VArithOp) (dbl : Bool) (dst src1 : XmmReg) (ea : Ea)
  | vexparithm256 (op : VArithOp) (dbl : Bool) (dst src1 : XmmReg) (ea : Ea)
  /-- ⭐⭐ V10 (D361), widened by D417 — the packed shifts with the COUNT from memory.  ⛔ The count operand is
  `xmm3/m128` AT BOTH LENGTHS (SDM Vol. 2B, PSRLW/PSLLW/PSRAW and their D/Q rows): 16 bytes at `ea`, of which
  bits 63:0 are the count, never 32 bytes. -/
  | vexshiftxm (op : VShiftOp) (w : VShiftW) (dst src1 : XmmReg) (ea : Ea)
  | vexshiftxm256 (op : VShiftOp) (w : VShiftW) (dst src1 : XmmReg) (ea : Ea)
  /-- ⭐ D371 — VEX `vmovd`/`vmovq` (VEX.128 only; VEX.L = 1 is #UD, SDM Vol. 2B MOVD/MOVQ): `vmovg`'s, `vmovgld`'s and
  `vmovgst`'s meanings with the VEX.128 write rule. An XMM destination is written through `setXmmVex128`, so YMM bits
  255:128 are ZEROED where the legacy forms leave them; a GPR destination is an ordinary write (`.d` zero-extends to
  64); the store writes `sz` bytes and no register. Silicon-refereed: x86isa refuses all eight encodings (D371 P1). -/
  | vexmovg (toXmm : Bool) (sz : Size) (x : XmmReg) (r : GPR)
  | vexmovgld (sz : Size) (dst : XmmReg) (ea : Ea)
  | vexmovgst (sz : Size) (ea : Ea) (src : XmmReg)
  /-- ⭐ D415 — VPINSRB/W/D/Q (VEX.128 NDS; SDM Vol. 2B, the PINSR* and PINSRW pages' VEX rows): `dst` := `src1` with
  lane `vlaneSel sz imm` replaced by `src` (a GPR or memory), written through `setXmmVex128` (YMM bits 255:128 ZEROED).
  Silicon-refereed: x86isa refuses every encoding (D415 P1). -/
  | vexinsr (sz : Size) (dst src1 : XmmReg) (src : Operand) (imm : BitVec 8)
  /-- ⭐ D415 — VPEXTRB/W/D/Q (VEX.128): `.vextr`'s meaning exactly (no vector register is written).  ⭐ D437 F8 (A): `ps`
  is VEXTRACTPS (VEX.128.66.0F3A 17 /r ib), VPEXTRD's bits, read only by the mnemonic. -/
  | vexextr (ps : Bool) (sz : Size) (dst : Operand) (src : XmmReg) (imm : BitVec 8)
  /-- ⭐ D375 — the VEX.256 128-bit lane insert and extract (SDM Vol. 2C, VINSERTI128/VINSERTF128,
  VEXTRACTI128/VEXTRACTF128; VEX.L = 0 is #UD). `imm[0]` selects the lane and `imm[7:1]` are ignored. An insert writes
  all 256 bits of `dst` (`src1` with that lane replaced); an extract to a register writes its lane through
  `setXmmVex128` (YMM bits 255:128 ZEROED); an extract to memory writes 16 bytes and no register. `fp` (the F spelling)
  is read only by the mnemonic: the two spellings are one function at two opcodes. Silicon-refereed: x86isa refuses all
  eight encodings (D375 P1). -/
  | vexins128 (fp : Bool) (dst src1 src : XmmReg) (imm : BitVec 8)
  | vexins128m (fp : Bool) (dst src1 : XmmReg) (ea : Ea) (imm : BitVec 8)
  | vexext128 (fp : Bool) (dst src : XmmReg) (imm : BitVec 8)
  | vexext128m (fp : Bool) (ea : Ea) (src : XmmReg) (imm : BitVec 8)
  /-- ⭐ D376 — the VEX.128 half-moves (SDM Vol. 2B, VMOVHPS/VMOVHPD/VMOVLPS/VMOVLPD; VEX.L = 1 is #UD). The load is
  three-operand: the 8 bytes at `ea` replace half `h` of `src1` (VEX.vvvv), the other half comes from `src1` (where the
  legacy form keeps its own destination's), and the result is written through `setXmmVex128` (YMM bits 255:128 ZEROED).
  The store writes half `h` of `src` to 8 bytes at `ea` and no register, as legacy `vstoreq`. `k` (ps/pd) is read only by
  the mnemonic, `vloadq`'s reason. Two constructors, `vloadq`/`vstoreq`'s reason: there is no register-to-register form
  (at mod=11 the opcode is `vmovhlps`/`vmovlhps`). Silicon-refereed: x86isa refuses all eight encodings (D376 P1). -/
  | vexloadq (h : VHalf) (k : VQuadKind) (dst src1 : XmmReg) (ea : Ea)
  | vexstoreq (h : VHalf) (k : VQuadKind) (ea : Ea) (src : XmmReg)
  /-- ⭐ D379 — VPABSB/W/D (SDM Vol. 2B PABSB/PABSW/PABSD, "VEX.128/VEX.256 encoded version"): each lane of the
  source replaced by its absolute value as an UNSIGNED result, so |−2^(w−1)| = 2^(w−1) (it wraps). VEX.128 writes
  through `setXmmVex128` (YMM bits 255:128 ZEROED); VEX.256 writes all 256 bits. Memory forms read m128/m256 with NO
  alignment check (VEX Exception Type 4). Unary, so no `vvvv` source. Silicon-refereed (D379 P1). -/
  | vexabs (w : VAbsW) (dst src : XmmReg)
  | vexabsm (w : VAbsW) (dst : XmmReg) (ea : Ea)
  | vexabs256 (w : VAbsW) (dst src : XmmReg)
  | vexabsm256 (w : VAbsW) (dst : XmmReg) (ea : Ea)
  /-- ⭐ D394 (wave G) — the VEX scalar floating-point forms (SDM Vol. 2B ADDSS … DIVSD, MOVSS/MOVSD, "VEX.128 encoded
  version"; VEX.L is ignored). Each is its legacy twin's meaning with `src1` (VEX.vvvv) in the legacy destination's
  place, written through `setXmmVex128`, so YMM bits 255:128 are ZEROED: `vexarith` is `varith`'s `varithLow` over
  `src1` and `src` (bits 127:sz FROM `src1`, MXCSR read and written as `varith` does), `vexarithm` the same with the
  m32/m64 second operand and NO alignment check; `vexmovs` takes the low lane from `src` and bits 127:sz from `src1`;
  `vexmovsld` loads the low lane and zeroes everything above it; `vexmovsst` stores `sz` bytes and writes no register.
  Separate from `vexmovgld`/`vexmovgst`, whose meanings the load and store share, because the AST is printed and
  assembled by the encoding cross-check. Silicon-refereed: x86isa refuses every VEX scalar-FP shape (D394 P1). -/
  | vexarith (op : VArithOp) (sz : Size) (dst src1 src : XmmReg)
  | vexarithm (op : VArithOp) (sz : Size) (dst src1 : XmmReg) (ea : Ea)
  | vexmovs (sz : Size) (dst src1 src : XmmReg)
  | vexmovsld (sz : Size) (dst : XmmReg) (ea : Ea)
  | vexmovsst (sz : Size) (ea : Ea) (src : XmmReg)
  /-- ⭐⭐ D432 (§4 F1 (A)) — `vldmxcsr m32` / `vstmxcsr m32` (`VEX.LZ.0F.WIG AE /2`, `/3`): `Op.mxcsr`'s meaning,
  `mxcsrMove`, the same #GP(0) and the same bit-17 refusal. VEX.L = 0 and VEX.vvvv = 1111b, so no register is named. Silicon-refereed:
  x86isa refuses both (D432 §1), and set AD's processors read them. -/
  | vmxcsr (store : Bool) (ea : Ea)
  /-- ⭐ D437 F3 — VZEROALL (VEX.256.0F.WIG 77): all 256 bits of YMM0–15 zeroed, every other bit of state kept, no flag
  written (SDM Vol. 2C VZEROALL).  `vexzeroupper`'s neighbour; x86isa refuses it (D437 §1), set AK1 reads it. -/
  | vzeroall
  /-- ⭐⭐ D437 F6 (A) — VHADDPS (VEX.NDS.128/256.F2.0F 7C /r): `Op.vhaddps`'s 128-bit rule with SRC1 (VEX.vvvv) in the
  destination's place, VEX.128 zeroing YMM 255:128; VEX.256 the same rule in each 128-bit half, the flags the OR over both.
  Register-only (the corpus reads `x,x,x` alone; no memory twin, F6). -/
  | vexhaddps (dst src1 src : XmmReg)
  | vexhaddps256 (dst src1 src : XmmReg)
  /-- ⭐ D437 F7 — VMOVHLPS (`d = .lo`, VEX.128.0F 12 /r, mod = 11): `dst[63:0] = src2[127:64]`, `dst[127:64] =
  src1[127:64]`; VMOVLHPS (`d = .hi`, VEX.128.0F 16 /r, mod = 11): `dst[63:0] = src1[63:0]`, `dst[127:64] = src2[63:0]`;
  YMM 255:128 zeroed.  The legacy `Op.vmovhl d` with SRC1 (VEX.vvvv) in the destination's place, `d` its meaning. -/
  | vexmovhl (d : VHalf) (dst src1 src2 : XmmReg)
  /-- ⭐ D437 F9 — VPTEST (VEX.128/256.66.0F38 17 /r, mod = 11): `Op.ptest`'s flags over all 128 (VEX.128) or 256
  (VEX.256) bits; no register written. -/
  | vexptest (dst src : XmmReg)
  | vexptest256 (dst src : XmmReg)
  /-- ⭐ D437 F11 — VPSRAVD / VPSRLVD / VPSLLVD (VEX.128/256.66.0F38.W0 46 / 45 / 47 /r): each dword of SRC1 shifted by the
  dword of `cnt` at its own position, the WHOLE count read (above 31: zero, or the sign fill for `sra`); VEX.128 zeroes
  YMM 255:128.  Dword lanes only (the qword forms have no demand). -/
  | vexshiftv (op : VShiftOp) (dst src1 cnt : XmmReg)
  | vexshiftv256 (op : VShiftOp) (dst src1 cnt : XmmReg)
  /-- ⭐⭐ D438 F2 — THE AVX2 GATHERS (VEX.128/256.66.0F38 90 / 91 / 92 / 93 /r, W the data width, a VSIB operand):
  VPGATHERDD/DQ/QD/QQ (`fp = false`) and VGATHERDPS/DPD/QPS/QPD (`fp = true`); `idxQ` a 64-bit index (`q·`), `dataQ` a
  64-bit element (`·q`, `·pd`).  `gatherRule` (D438 §12's kill-checked draft): each element whose MASK sign bit is set is
  read from memory, every other element of `dst` kept, the bits at and above n × width zeroed (VEX.128: 255:128), the mask
  zero at completion.  #UD (`illegalOperands`) unless `dst`, `mask` and the index are three distinct registers.  A fault
  mid-gather (completed elements kept, their mask bits cleared) is OUT OF SCOPE: this model has no page fault (D438 §2).
  Set AL referees it (x86isa refuses every form, D438 §1). -/
  | vgather (fp idxQ dataQ : Bool) (dst mask : XmmReg) (a : VEa)
  | vgather256 (fp idxQ dataQ : Bool) (dst mask : XmmReg) (a : VEa)
  /-- ⭐⭐ D441 (b2) — VROUNDSS / VROUNDSD (VEX.128, `src1` = VEX.vvvv): the low lane of `src` rounded as `Op.vround`, bits
  127:w from `src1`, YMM 255:128 zeroed; VROUNDPS / VROUNDPD at VEX.256: every lane of `src` rounded, all 256 bits written.
  The flags LANE-OR over both halves. The corpus reads these shapes alone (D441 §0). Set AN referees them. -/
  | vexrounds (dbl : Bool) (imm : BitVec 8) (dst src1 src : XmmReg)
  | vexround256 (dbl : Bool) (imm : BitVec 8) (dst src : XmmReg)
  /-- ⭐⭐ D441 (b3) — VMPSADBW (VEX.128 at imm8[2:0], YMM 255:128 zeroed; VEX.256 the high lane at imm8[5:3]),
  VPHMINPOSUW (VEX.128), VPERMILPD `xmm1, xmm2, imm8` (VEX.128.66.0F3A 05: qword i := `src`'s qword imm8[i]). Set AN
  referees them. -/
  | vexmpsadbw (imm : BitVec 8) (dst src1 src : XmmReg)
  | vexmpsadbw256 (imm : BitVec 8) (dst src1 src : XmmReg)
  | vexphminposuw (dst src : XmmReg)
  | vexpermilpdi (imm : BitVec 8) (dst src : XmmReg)
  /-- ⭐⭐ D449 (b3b) — VRCPPS / VRSQRTPS (`rsq`) `xmm1, xmm2` (VEX.128, YMM 255:128 zeroed) and `ymm1, ymm2` (VEX.256, all
  eight lanes): each binary32 lane through `Bound.rcpLane` / `Bound.rsqrtLane`. Tier T-BOUND: the processor's value is
  claimed only to satisfy `Bound.rcpWithin` / `Bound.rsqrtWithin`; the special cases and the frame are exact. Set AP
  referees them (x86isa refuses every form, D445 §1). -/
  | vexrcp (rsq : Bool) (dst src : XmmReg)
  | vexrcp256 (rsq : Bool) (dst src : XmmReg)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- V5 (D343) — `opOperands` over the nested VEX forms: V3's and V4's arms, verbatim. -/
def VexOp.operands : VexOp → List Operand
  -- V3: the VEX.128 register twins name no address.
  | .vexmov .. | .vexddup .. | .vexbin .. => []
  | .vexbinm _ _ _ ea | .vexbinm256 _ _ _ ea => [.mem ea]
  | .vexbcastm _ _ _ ea | .vexbcastm256 _ _ _ ea | .vexbcast128m _ _ ea => [.mem ea]
  | .vexbcast .. | .vexbcast256 .. => []
  -- V9b (D354): the move memory forms name their one address.
  | .vexload _ _ ea | .vexstore _ ea _ | .vexload256 _ _ ea | .vexstore256 _ ea _ => [.mem ea]
  | .vexddupm _ ea | .vexddupm256 _ ea => [.mem ea]
  -- V10 (D361): the silicon rows' memory twins name their address.
  | .vexshufbm _ _ ea | .vexalignrm _ _ ea _ | .vexparithm _ _ _ _ ea | .vexparithm256 _ _ _ _ ea => [.mem ea]
  -- D434: the VEX COMIS memory form names its address; addsub and the register COMIS have none.
  | .vexcomism _ _ _ ea => [.mem ea]
  | .vexaddsub .. | .vexaddsub256 .. | .vexcomis .. => []
  -- D435: the FMA memory forms name their address; the register forms none.
  | .vexfmam _ _ _ _ _ ea | .vexfmam256 _ _ _ _ _ ea | .vexfmasm _ _ _ _ _ ea => [.mem ea]
  | .vexfma .. | .vexfma256 .. | .vexfmas .. => []
  -- D436: the compare and conversion memory forms name their address; VCVTSI2S? its GPR source, VCVTT?2SI its GPR
  -- destination (as the legacy forms do); the register forms none.
  | .vexcmpm _ _ _ _ ea | .vexcmpm256 _ _ _ _ ea | .vexcmpsm _ _ _ _ ea => [.mem ea]
  | .vexcmp .. | .vexcmp256 .. | .vexcmps .. => []
  | .vexcvtpkm _ _ ea | .vexcvtpkm256 _ _ ea | .vexcvtsd2ssm _ _ ea => [.mem ea]
  | .vexcvtpk .. | .vexcvtpk256 .. | .vexcvtsd2ss .. | .vexcvtss2sd .. => []
  | .vexcvtsi2 _ _ _ _ r => [.reg r]
  | .vexcvtt2si _ _ r _ => [.reg r]
  | .vexshiftxm _ _ _ _ ea | .vexshiftxm256 _ _ _ _ ea => [.mem ea]
  -- D371: VEX movd/movq name their GPR or their address, as the legacy forms do.
  | .vexmovg _ _ _ r => [.reg r]
  -- D415: vpinsr names its source, vpextr its destination (a GPR or an address).
  | .vexinsr _ _ _ src _ => [src]
  | .vexextr _ _ dst _ _ => [dst]
  | .vexmovgld _ _ ea | .vexmovgst _ ea _ => [.mem ea]
  -- D394: the VEX scalar FP register forms name no address; the memory forms name theirs.
  | .vexarith .. | .vexmovs .. => []
  | .vexarithm _ _ _ _ ea | .vexmovsld _ _ ea | .vexmovsst _ ea _ => [.mem ea]
  -- D375: the lane insert/extract name their address (the register forms none).
  | .vexins128m _ _ _ ea _ | .vexext128m _ ea _ _ => [.mem ea]
  -- D376: the half-moves name their address.
  | .vexloadq _ _ _ _ ea | .vexstoreq _ _ ea _ => [.mem ea]
  -- D379: the abs memory forms name their address.
  | .vexabsm _ _ ea | .vexabsm256 _ _ ea => [.mem ea]
  | .vexabs .. | .vexabs256 .. => []
  | .vexins128 .. | .vexext128 .. => []
  | .vexaes .. | .vexclmul .. | .vexshufb .. | .vexalignr .. | .vexshiftdq .. | .vexshiftdq256 .. => []
  | .vexclmul256 .. => []
  -- V6: the VEX.256 register twins name no address.
  | .vexmov256 .. | .vexddup256 .. | .vexbin256 .. => []
  -- V7: the silicon-refereed VEX twins are register forms; none names an address.
  | .vexshufp .. | .vexshufp256 .. | .vexshiftx .. | .vexshiftx256 .. | .vexshifti .. | .vexshifti256 .. => []
  -- D428: the shuffle's memory forms name their address; vpalignr ymm names none.
  | .vexshufm _ _ ea _ | .vexshufm256 _ _ ea _ => [.mem ea]
  | .vexalignr256 .. => []
  -- D423: the `0F 70` group at VEX is register-only.
  | .vexshuf .. | .vexshuf256 .. => []
  -- D424: vpermq's memory form names its address; its register form and the blends name none.
  | .vexpermqm _ ea _ => [.mem ea]
  | .vexpermq .. | .vexblend .. | .vexblend256 .. => []
  | .vexpermdm _ _ _ ea => [.mem ea]
  | .vexpermd .. => []
  -- D426: vperm2's memory form names its address.
  | .vexperm2m _ _ _ ea _ => [.mem ea]
  | .vexperm2 .. => []
  -- D427: the extension moves' memory forms name their address.
  | .vexpmovxm _ _ _ ea | .vexpmovxm256 _ _ _ ea => [.mem ea]
  | .vexpmovx .. | .vexpmovx256 .. => []
  -- D429: the variable blends' register forms name none; D609: the blends' memory forms name their address.
  | .vexblendv .. | .vexblendv256 .. => []
  | .vexblendm _ _ _ _ ea _ | .vexblendvm _ _ _ _ ea _ => [.mem ea]
  | .vexparith .. | .vexparith256 .. | .vexmovmskb .. | .vexmovmskb256 .. => []
  -- D369: vzeroupper has no operand at all.
  | .vexzeroupper => []
  -- D437: VZEROALL, VHADDPS, VMOVHLPS/VMOVLHPS, VPTEST and the variable shifts are register-only (or operand-less).
  | .vzeroall | .vexhaddps .. | .vexhaddps256 .. | .vexmovhl .. | .vexptest .. | .vexptest256 .. => []
  | .vexshiftv .. | .vexshiftv256 .. => []
  -- D438: a VSIB address is not an `Ea`, so it names no `Operand` (no segment, no lock: `VEa`'s reason).
  | .vgather .. | .vgather256 .. => []
  | .vexrounds .. | .vexround256 .. => []
  | .vexmpsadbw .. | .vexmpsadbw256 .. | .vexphminposuw .. | .vexpermilpdi .. => []
  | .vexrcp .. | .vexrcp256 .. => []
  | .vmxcsr _ ea => [.mem ea]

/-- V5 (D343) — `Op.anyLocked` over the nested VEX forms: V3's and V4's arms, verbatim. -/
def VexOp.anyLocked : VexOp → Bool
  | .vexmov .. | .vexddup .. | .vexbin .. => false
  | .vexbinm _ _ _ ea | .vexbinm256 _ _ _ ea => ea.lock
  | .vexbcastm _ _ _ ea | .vexbcastm256 _ _ _ ea | .vexbcast128m _ _ ea => ea.lock
  | .vexbcast .. | .vexbcast256 .. => false
  | .vexload _ _ ea | .vexstore _ ea _ | .vexload256 _ _ ea | .vexstore256 _ ea _ => ea.lock
  | .vexddupm _ ea | .vexddupm256 _ ea => ea.lock
  | .vexshufbm _ _ ea | .vexalignrm _ _ ea _ | .vexparithm _ _ _ _ ea | .vexparithm256 _ _ _ _ ea => ea.lock
  | .vexcomism _ _ _ ea => ea.lock
  | .vexaddsub .. | .vexaddsub256 .. | .vexcomis .. => false
  | .vexfmam _ _ _ _ _ ea | .vexfmam256 _ _ _ _ _ ea | .vexfmasm _ _ _ _ _ ea => ea.lock
  | .vexfma .. | .vexfma256 .. | .vexfmas .. => false
  | .vexcmpm _ _ _ _ ea | .vexcmpm256 _ _ _ _ ea | .vexcmpsm _ _ _ _ ea => ea.lock
  | .vexcvtpkm _ _ ea | .vexcvtpkm256 _ _ ea | .vexcvtsd2ssm _ _ ea => ea.lock
  | .vexcmp .. | .vexcmp256 .. | .vexcmps .. | .vexcvtpk .. | .vexcvtpk256 .. | .vexcvtsd2ss .. | .vexcvtss2sd .. => false
  | .vexcvtsi2 .. | .vexcvtt2si .. => false
  | .vexshiftxm _ _ _ _ ea | .vexshiftxm256 _ _ _ _ ea => ea.lock
  | .vexmovg .. => false
  | .vexmovgld _ _ ea | .vexmovgst _ ea _ => ea.lock
  -- D415: `Operand.locked`'s meaning, inlined (it is defined below `Op`, which nests this type).
  | .vexinsr _ _ _ src _ => match src with | .mem e => e.lock | _ => false
  | .vexextr _ _ dst _ _ => match dst with | .mem e => e.lock | _ => false
  | .vexarith .. | .vexmovs .. => false
  | .vexarithm _ _ _ _ ea | .vexmovsld _ _ ea | .vexmovsst _ ea _ => ea.lock
  | .vexins128m _ _ _ ea _ | .vexext128m _ ea _ _ => ea.lock
  | .vexloadq _ _ _ _ ea | .vexstoreq _ _ ea _ => ea.lock
  | .vexabsm _ _ ea | .vexabsm256 _ _ ea => ea.lock
  | .vexabs .. | .vexabs256 .. => false
  | .vexins128 .. | .vexext128 .. => false
  | .vexaes .. | .vexclmul .. | .vexshufb .. | .vexalignr .. | .vexshiftdq .. | .vexshiftdq256 .. => false
  | .vexclmul256 .. => false
  | .vexmov256 .. | .vexddup256 .. | .vexbin256 .. => false
  | .vexshufp .. | .vexshufp256 .. | .vexshiftx .. | .vexshiftx256 .. | .vexshifti .. | .vexshifti256 .. => false
  | .vexshufm _ _ ea _ | .vexshufm256 _ _ ea _ => ea.lock
  | .vexalignr256 .. => false
  | .vexshuf .. | .vexshuf256 .. => false
  | .vexpermqm _ ea _ => ea.lock
  | .vexpermq .. | .vexblend .. | .vexblend256 .. => false
  | .vexpermdm _ _ _ ea => ea.lock
  | .vexpermd .. => false
  | .vmxcsr _ ea => ea.lock
  | .vexperm2m _ _ _ ea _ => ea.lock
  | .vexperm2 .. => false
  | .vexpmovxm _ _ _ ea | .vexpmovxm256 _ _ _ ea => ea.lock
  | .vexpmovx .. | .vexpmovx256 .. => false
  | .vexblendv .. | .vexblendv256 .. => false
  | .vexblendm _ _ _ _ ea _ | .vexblendvm _ _ _ _ ea _ => ea.lock
  | .vexparith .. | .vexparith256 .. | .vexmovmskb .. | .vexmovmskb256 .. => false
  | .vexzeroupper => false
  | .vzeroall | .vexhaddps .. | .vexhaddps256 .. | .vexmovhl .. | .vexptest .. | .vexptest256 .. => false
  | .vexshiftv .. | .vexshiftv256 .. => false
  | .vgather .. | .vgather256 .. => false
  | .vexrounds .. | .vexround256 .. => false
  | .vexmpsadbw .. | .vexmpsadbw256 .. | .vexphminposuw .. | .vexpermilpdi .. => false
  | .vexrcp .. | .vexrcp256 .. => false

/-- V5 (D343) — `Op.mnemonic` over the nested VEX forms: V3's and V4's arms, verbatim.
V3: every VEX.128 twin is its legacy spelling with a `v` in front. -/
def VexOp.mnemonic : VexOp → String
  | .vexmov k .. | .vexmov256 k .. => "v" ++ k.mnemonic
  | .vexload k .. | .vexstore k .. | .vexload256 k .. | .vexstore256 k .. => "v" ++ k.mnemonic
  | .vexddup .. | .vexddup256 .. | .vexddupm .. | .vexddupm256 .. => "vmovddup"
  | .vexbin k .. | .vexbinm k .. | .vexbin256 k .. | .vexbinm256 k .. => "v" ++ k.mnemonic
  -- D425: the element width chooses the letter (D350's `vpbroadcastd` is `.d`).
  -- D430: `fp` chooses the FP spelling at `.d` and `.q`; at `.b` and `.w` no encoding sets it, and the integer name stands.
  | .vexbcast fp sz .. | .vexbcast256 fp sz .. | .vexbcastm fp sz .. | .vexbcastm256 fp sz .. =>
      match fp, sz with
      | true, .d => "vbroadcastss" | true, .q => "vbroadcastsd"
      | _, .b => "vpbroadcastb" | _, .w => "vpbroadcastw" | _, .d => "vpbroadcastd" | _, .q => "vpbroadcastq"
  | .vexbcast128m fp .. => if fp then "vbroadcastf128" else "vbroadcasti128"
  | .vexaes k .. => k.vexMnemonic
  | .vexclmul .. | .vexclmul256 .. => "vpclmulqdq"
  | .vexshufb .. | .vexshufbm .. => "vpshufb"
  | .vexalignr .. | .vexalignrm .. | .vexalignr256 .. => "vpalignr"
  -- V7 (D345): the legacy spelling with a `v` in front, as V3's.
  | .vexshufp k .. | .vexshufp256 k .. => "v" ++ k.mnemonic
  -- D423: the legacy `0F 70` spelling with a `v` in front.
  | .vexshuf k .. | .vexshuf256 k .. | .vexshufm k .. | .vexshufm256 k .. => "v" ++ k.mnemonic
  -- D424: VEX-only, so the kind names the VEX spelling itself.
  | .vexpermq fp .. => if fp then "vpermpd" else "vpermq"
  | .vexpermqm .. => "vpermq"
  | .vexpermd fp .. | .vexpermdm fp .. => if fp then "vpermps" else "vpermd"
  | .vmxcsr st _ => if st then "vstmxcsr" else "vldmxcsr"
  | .vexblend k .. | .vexblend256 k .. | .vexblendm k .. => k.mnemonic
  -- D426: one function at two opcodes; `fp` chooses the spelling.
  | .vexperm2 fp .. | .vexperm2m fp .. => if fp then "vperm2f128" else "vperm2i128"
  -- D427: the legacy spelling with a `v` in front.
  | .vexpmovx sx k .. | .vexpmovx256 sx k .. | .vexpmovxm sx k .. | .vexpmovxm256 sx k .. => "v" ++ PmovKind.mnemonic sx k
  | .vexblendv k .. | .vexblendv256 k .. | .vexblendvm k .. => k.mnemonic
  | .vexshiftx op w .. | .vexshiftx256 op w .. | .vexshifti op w .. | .vexshifti256 op w .. => "v" ++ op.mnemonic w
  | .vexshiftxm op w .. | .vexshiftxm256 op w .. => "v" ++ op.mnemonic w
  | .vexparith op dbl .. | .vexparith256 op dbl .. | .vexparithm op dbl .. | .vexparithm256 op dbl .. =>
      "v" ++ op.mnemonicP dbl
  -- D434: the legacy spellings with a `v` in front.
  | .vexaddsub dbl .. | .vexaddsub256 dbl .. => if dbl then "vaddsubpd" else "vaddsubps"
  | .vexcomis o sz _ _ | .vexcomism o sz _ _ => (if o then "vcomis" else "vucomis") ++ (if sz == .q then "d" else "s")
  -- D435: `vf` + the kind + the digits + `p` or `s` + the format (60 spellings; `siliconTable` names each one).
  | .vexfma k o dbl .. | .vexfma256 k o dbl .. | .vexfmam k o dbl .. | .vexfmam256 k o dbl .. =>
      "vf" ++ k.mnemonic ++ o.digits ++ (if dbl then "pd" else "ps")
  | .vexfmas k o dbl .. | .vexfmasm k o dbl .. => "vf" ++ k.mnemonic ++ o.digits ++ (if dbl then "sd" else "ss")
  -- D436: `vcmp` + LLVM's predicate word + `p`/`s` + the format; the legacy conversion spellings with a `v` in front,
  -- VCVTSI2S? width-keyed as the legacy census key is (D257; D436 F6).
  | .vexcmp dbl p .. | .vexcmp256 dbl p .. | .vexcmpm dbl p .. | .vexcmpm256 dbl p .. =>
      "vcmp" ++ cmpWord p ++ (if dbl then "pd" else "ps")
  | .vexcmps dbl p .. | .vexcmpsm dbl p .. => "vcmp" ++ cmpWord p ++ (if dbl then "sd" else "ss")
  | .vexcvtpk k .. | .vexcvtpk256 k .. | .vexcvtpkm k .. | .vexcvtpkm256 k .. => "v" ++ k.mnemonic
  | .vexcvtsi2 dbl wide .. => "vcvtsi2" ++ (if dbl then "sd" else "ss") ++ (if wide then "q" else "l")
  | .vexcvtsd2ss .. | .vexcvtsd2ssm .. => "vcvtsd2ss"
  | .vexcvtss2sd .. => "vcvtss2sd"
  | .vexcvtt2si dbl .. => if dbl then "vcvttsd2si" else "vcvttss2si"
  -- D433: the legacy kind's spelling with a `v` in front (vpmovmskb, vmovmskps, vmovmskpd).
  | .vexmovmskb k .. | .vexmovmskb256 k .. => "v" ++ k.mnemonic
  | .vexshiftdq left .. | .vexshiftdq256 left .. => if left then "vpslldq" else "vpsrldq"
  | .vexzeroupper => "vzeroupper"
  -- D437: five literals and the variable-shift spellings (`vpsravd`, `vpsrlvd`, `vpsllvd`: the shift's legacy dword name
  -- with `v` in front and `v` before the `d`).
  | .vzeroall => "vzeroall"
  | .vexhaddps .. | .vexhaddps256 .. => "vhaddps"
  | .vexmovhl d .. => match d with | .lo => "vmovhlps" | .hi => "vmovlhps"
  | .vexptest .. | .vexptest256 .. => "vptest"
  | .vexshiftv op .. | .vexshiftv256 op .. =>
      match op with | .sll => "vpsllvd" | .srl => "vpsrlvd" | .sra => "vpsravd"
  -- D438: `vpgather` + the index letter + the element letter, or `vgather` + the index letter + `ps`/`pd`.
  | .vgather fp idxQ dataQ .. | .vgather256 fp idxQ dataQ .. =>
      if fp then "vgather" ++ (if idxQ then "q" else "d") ++ (if dataQ then "pd" else "ps")
      else "vpgather" ++ (if idxQ then "q" else "d") ++ (if dataQ then "q" else "d")
  -- D441: `v` + the legacy spelling.
  | .vexrounds dbl .. => "vrounds" ++ (if dbl then "d" else "s")
  | .vexround256 dbl .. => "vroundp" ++ (if dbl then "d" else "s")
  | .vexmpsadbw .. | .vexmpsadbw256 .. => "vmpsadbw"
  | .vexphminposuw .. => "vphminposuw"
  | .vexpermilpdi .. => "vpermilpd"
  | .vexrcp rsq .. | .vexrcp256 rsq .. => if rsq then "vrsqrtps" else "vrcpps"
  | .vexmovg _ sz .. | .vexmovgld sz .. | .vexmovgst sz .. => match sz with | .q => "vmovq" | _ => "vmovd"
  | .vexinsr sz .. => match sz with | .b => "vpinsrb" | .w => "vpinsrw" | .d => "vpinsrd" | .q => "vpinsrq"
  | .vexextr ps sz .. =>
      if ps then "vextractps" else match sz with | .b => "vpextrb" | .w => "vpextrw" | .d => "vpextrd" | .q => "vpextrq"
  -- D394: the scalar mnemonics, `v` before the legacy one; `vmovsd` here cannot collide with the string `movsd`.
  | .vexarith op sz .. | .vexarithm op sz .. => "v" ++ op.mnemonic sz
  | .vexmovs sz .. | .vexmovsld sz .. | .vexmovsst sz .. => match sz with | .q => "vmovsd" | _ => "vmovss"
  -- D375: four literals, not a concatenation (`quadMnemonic`'s reason).
  | .vexins128 fp .. | .vexins128m fp .. => if fp then "vinsertf128" else "vinserti128"
  | .vexext128 fp .. | .vexext128m fp .. => if fp then "vextractf128" else "vextracti128"
  -- D376: four literals, not "v" ++ `quadMnemonic` (a concatenation is a place for a name to drift from the table's).
  | .vexloadq h k .. | .vexstoreq h k .. =>
      match h, k with
      | .lo, .ps => "vmovlps" | .lo, .pd => "vmovlpd"
      | .hi, .ps => "vmovhps" | .hi, .pd => "vmovhpd"
  -- D379: three literals per width, `VAbsW.mnemonic`'s reason.
  | .vexabs w .. | .vexabsm w .. | .vexabs256 w .. | .vexabsm256 w .. =>
      match w with | .b => "vpabsb" | .w => "vpabsw" | .d => "vpabsd"

/-! ## ⭐⭐⭐ Z1-2 (D483): THE EVEX FORMS, nested under ONE `Op.evex` (D343's remedy) -/

/-- Z1-2 (D483): a vector register 0-31. `.lo r` is register r and `.hi r` is register 16 + r: two constructors over
`XmmReg`, so every 16-way match is reused and the inductive adds two constructors, not thirty-two. -/
inductive ZReg where
  | lo (r : XmmReg)
  | hi (r : XmmReg)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z1-2 (D483): an EVEX vector length (EVEX.L'L = 00, 01, 10). -/
inductive EvexLen where
  | l128 | l256 | l512
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z1-2 (D483): the four EVEX integer moves. Unmasked, the element size is read only by the mnemonic, so `vmovdqa32`
and `vmovdqa64` are one function (`vexins128`'s reason); under a mask it is the mask's granularity
(`EvexMovKind.evexElem`, read by Z2-3a's layer).
⭐ Z2-5b (D578): `dqu8` and `dqu16`, the byte and word moves, are `dqu32` at two more element sizes: the corpus writes
them only under a mask.
⭐ Z1-6 (D488): class A's family A3, the moves with VEX.256 rows (`vmovaps`, `vmovups`, `vmovntdq`), are three more
kinds of the same three arms: unmasked, a move does not read its element type either. `ntdq` is a STORE ONLY. -/
inductive EvexMovKind where
  | dqa32 | dqa64 | dqu32 | dqu64 | dqu8 | dqu16
  | aps | ups | ntdq
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The aligned kinds: a memory access at an address that is not a multiple of the length in bytes is #GP(0) (SDM Vol.
2B MOVDQA32, MOVAPS and MOVNTDQ, each at its EVEX.128/256/512 boundary of 16, 32 or 64 bytes). -/
def EvexMovKind.aligned : EvexMovKind → Bool
  | .dqa32 | .dqa64 | .aps | .ntdq => true
  | .dqu32 | .dqu64 | .dqu8 | .dqu16 | .ups => false

/-- Z1-6 (D488): the kinds with no register or load form (MOVNTDQ is `m, x` only). `stepEvex` HALTS `.mov` and `.load`
at one, as `VMovKind.storeOnly` does at VEX (D421). -/
def EvexMovKind.storeOnly : EvexMovKind → Bool
  | .ntdq => true
  | _ => false

def EvexMovKind.mnemonic : EvexMovKind → String
  | .dqa32 => "vmovdqa32" | .dqa64 => "vmovdqa64" | .dqu32 => "vmovdqu32" | .dqu64 => "vmovdqu64"
  | .dqu8 => "vmovdqu8" | .dqu16 => "vmovdqu16"
  | .aps => "vmovaps" | .ups => "vmovups" | .ntdq => "vmovntdq"

/-- Every `EvexMovKind`, so a consumer enumerates the type rather than a literal list. -/
def EvexMovKind.all : List EvexMovKind := [.dqa32, .dqa64, .dqu32, .dqu64, .dqu8, .dqu16, .aps, .ups, .ntdq]

/-- Z1-6 (D488): class A's move kinds (credited through `evexLaneTable`), as against class B's six (EVEX `siliconTable`
rows; `dqu8` and `dqu16` since D578). A kind in both places would be two credits for one instance; `Tests/AnchorsEvexMovA.lean` pins the split. -/
def EvexMovKind.classA : EvexMovKind → Bool
  | .aps | .ups | .ntdq => true
  | _ => false

/-- Z1-3 (D484): the eight EVEX logic spellings. The element size is read only by the mnemonic (unmasked, `vpxord` and
`vpxorq` are one function); each is its VEX kind's 128-bit function on every lane (`vbin`). -/
inductive EvexLogicKind where
  | xord | xorq | ord | orq | andd | andq | andnd | andnq
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The VEX kind whose 128-bit function each lane applies (`vbinApply`): `andn` keeps the SDM's (NOT src1) AND src2. -/
def EvexLogicKind.vbin : EvexLogicKind → VBinKind
  | .xord | .xorq => .xor | .ord | .orq => .or | .andd | .andq => .and | .andnd | .andnq => .andn

def EvexLogicKind.mnemonic : EvexLogicKind → String
  | .xord => "vpxord" | .xorq => "vpxorq" | .ord => "vpord" | .orq => "vporq"
  | .andd => "vpandd" | .andq => "vpandq" | .andnd => "vpandnd" | .andnq => "vpandnq"

/-- ⭐ Z1-4 (D485 §3.2): the `VBinKind`s the model computes at EVEX by lane reuse: class A's family A1 (56, set AV) and, since D595, `maxud` (set CM). The VEX.256
row is `vbinApply` per 128-bit lane, and EVEX.512 applies it to all four lanes. Every other kind halts at `EvexOp.bin`:
a kind EVEX does not encode (`psign*`, `phadd*`; `pcmpeq*`/`pcmpgt*`, whose EVEX forms write an opmask), and a kind left
to another step. Refereed by silicon (sets AV and CM); x86isa refuses every EVEX encoding (D485 P1). -/
def VBinKind.evexLane : VBinKind → Bool
  | .addb | .addw | .addd | .addq | .subb | .subw | .subd | .subq
  | .addsb | .addsw | .subsb | .subsw | .addusb | .addusw | .subusb | .subusw
  | .mullw | .mulhw | .mulhuw | .mulld | .mulhrsw | .maddwd | .maddubsw | .shufb
  | .unpcklb | .unpcklw | .unpckld | .unpcklq | .unpckhb | .unpckhw | .unpckhd | .unpckhq
  | .packsswb | .packssdw | .packuswb | .packusdw
  | .minsd | .maxsd | .minud | .maxud | .minsw | .maxsw | .minuw | .maxuw | .minub | .maxub
  | .sadbw | .avgb | .avgw
  | .andps | .andpd | .orps | .orpd | .xorps | .xorpd | .andnps | .andnpd => true
  | _ => false

/-- ⭐ Z1-8 (D490 §2.1): class A's family A5 with ONE source, each the VEX.256 row's own 128-bit function on every lane:
`shuf k imm` is `vshufApply k` (VPSHUFD, VPSHUFLW, VPSHUFHW, VMOVSHDUP, VMOVSLDUP; the last two do not read the imm8, as
at VEX), `ddup` is VMOVDDUP (each lane's low quadword in both halves, `vexddup256`'s rule), `abs w` is `vabsApply w`.
Every kind exists at every EVEX width, so no arm over it halts (D490 §2.2). -/
inductive EvexLane1 where
  | shuf (k : VShufKind) (imm : BitVec 8)
  | ddup
  | abs (w : VAbsW)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ⭐ Z1-8 (D490 §2.1): class A's family A5 with TWO sources and an imm8: `shufp k` (`vshufpApply k`, VSHUFPD's lane i at
imm8[2i+1:2i], `VShufpKind.laneSel`), `alignr` (`valignrApply`, each lane's own concatenation) and `clmul`
(`pclmulApply`). Every kind exists at every EVEX width (VPCLMULQDQ under its own CPUID bit). -/
inductive EvexLane2 where
  | shufp (k : VShufpKind)
  | alignr
  | clmul
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Literals, not a concatenation (`quadMnemonic`'s reason: the table theorems walk these inside a kernel `decide`). -/
def EvexLane1.mnemonic : EvexLane1 → String
  | .shuf .d _ => "vpshufd" | .shuf .lw _ => "vpshuflw" | .shuf .hw _ => "vpshufhw"
  | .shuf .shdup _ => "vmovshdup" | .shuf .sldup _ => "vmovsldup"
  | .ddup => "vmovddup"
  | .abs .b => "vpabsb" | .abs .w => "vpabsw" | .abs .d => "vpabsd"

def EvexLane2.mnemonic : EvexLane2 → String
  | .shufp .ps => "vshufps" | .shufp .pd => "vshufpd" | .alignr => "vpalignr" | .clmul => "vpclmulqdq"

/-- ⭐ Z1-9 (D492 §2.1): class A's family A6, the variable-index cross-lane permutes: output element i := the data's element
(idx.elem[i] mod n), n = len/w (`vpermvAux`). `d` is VPERMD and `ps` VPERMPS (w = 32; VEX.256 rows `vpermdApply`), `q` and
`pd` the variable VPERMQ and VPERMPD (w = 64), which are EVEX-only. None has an EVEX.128 form (#UD, D492 §2.1). -/
inductive EvexPermV where
  | d | ps | q | pd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Literals (`quadMnemonic`'s reason). -/
def EvexPermV.mnemonic : EvexPermV → String
  | .d => "vpermd" | .ps => "vpermps" | .q => "vpermq" | .pd => "vpermpd"

/-- The element width in bits: 32 for VPERMD/VPERMPS, 64 for VPERMQ/VPERMPD (the FP spellings move the same bits). -/
def EvexPermV.width : EvexPermV → Nat
  | .d | .ps => 32
  | .q | .pd => 64

/-- Literals: VPERMQ (`fp` false) and VPERMPD (`fp` true) by imm8. -/
def permiMnemonic (fp : Bool) : String := if fp then "vpermpd" else "vpermq"

/-- ⭐ Z3-C3 (D525): the 128-bit block moves' spellings beyond Z1-3's `i32x4` (VINSERTF32X4, VINSERTI64X2, VINSERTF64X2
and their extract and broadcast twins). Unmasked, neither the element size nor the integer/FP domain changes a bit, so
the spelling is read only by the mnemonic and the halt, and at EVEX.256 and .512 each arm IS its `i32x4` arm (the C3
reuse theorems, `X86/Theorems.lean`). `i32x4` is not a value here: that spelling keeps its Z1-3 constructors. -/
inductive EvexBlk128 where
  | f32x4 | i64x2 | f64x2
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The suffix after `vinsert`/`vextract`/`vbroadcast`. -/
def EvexBlk128.tag : EvexBlk128 → String
  | .f32x4 => "f32x4" | .i64x2 => "i64x2" | .f64x2 => "f64x2"

/-- Every `EvexBlk128`, so a consumer enumerates the type rather than a literal list. -/
def EvexBlk128.all : List EvexBlk128 := [.f32x4, .i64x2, .f64x2]

/-- ⭐ Z3-C3 (D525): the 256-bit-half moves' spellings (VINSERTI32X8 … VBROADCASTF64X4), EVEX.512 only: the encodings
exist at no other length, so the arms carry no `EvexLen`. Read only by the mnemonic. -/
inductive EvexBlk256 where
  | i32x8 | f32x8 | i64x4 | f64x4
  deriving DecidableEq, Repr, Inhabited, BEq

def EvexBlk256.tag : EvexBlk256 → String
  | .i32x8 => "i32x8" | .f32x8 => "f32x8" | .i64x4 => "i64x4" | .f64x4 => "f64x4"

def EvexBlk256.all : List EvexBlk256 := [.i32x8, .f32x8, .i64x4, .f64x4]

/-- ⭐ Z3-C3 (D525): the block shuffles' spellings (VSHUFI32X4, VSHUFF32X4, VSHUFI64X2, VSHUFF64X2), EVEX.256 and .512
(EVEX.128 is #UD). Unmasked, one function of the lane indices; read only by the mnemonic and the halt. -/
inductive EvexShuf128 where
  | i32x4 | f32x4 | i64x2 | f64x2
  deriving DecidableEq, Repr, Inhabited, BEq

def EvexShuf128.tag : EvexShuf128 → String
  | .i32x4 => "i32x4" | .f32x4 => "f32x4" | .i64x2 => "i64x2" | .f64x2 => "f64x2"

def EvexShuf128.all : List EvexShuf128 := [.i32x4, .f32x4, .i64x2, .f64x2]

/-- ⭐ Z3-C1 (D526): the VNNI dot products (AVX512_VNNI, CPUID 07H.0:ECX[11]), each adding to the DESTINATION's own dword
(the accumulator) mod 2^32, no saturation: VPDPWSSD (`wssd`, two SIGNED word products a dword) and VPDPBUSD (`busd`, four
products a dword of src1's bytes UNSIGNED and src2's SIGNED). The saturating spellings (VPDPWSSDS, VPDPBUSDS) and the
AVX-VNNI VEX encodings are not modelled (D526 §1: 0 instances in the corpus). -/
inductive EvexDpKind where
  | wssd | busd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Literals: the SDM's mnemonics. -/
def EvexDpKind.mnemonic : EvexDpKind → String
  | .wssd => "vpdpwssd" | .busd => "vpdpbusd"

/-- Every `EvexDpKind`, so a consumer enumerates the type rather than a literal list. -/
def EvexDpKind.all : List EvexDpKind := [.wssd, .busd]

/-- ⭐ Z3-C2 (D527): the one-table variable permutes beyond D492's: VPERMB (`b`, w = 8, AVX512_VBMI) and VPERMW (`w`,
w = 16, BW), each at EVEX.128, .256 and .512 — new instances of D492's `vpermvAux`, no new arithmetic. -/
inductive EvexPermBW where
  | b | w
  deriving DecidableEq, Repr, Inhabited, BEq

def EvexPermBW.mnemonic : EvexPermBW → String
  | .b => "vpermb" | .w => "vpermw"

/-- The element width in bits. -/
def EvexPermBW.width : EvexPermBW → Nat
  | .b => 8 | .w => 16

def EvexPermBW.all : List EvexPermBW := [.b, .w]

/-- ⭐ Z3-C2 (D527): the two-table permutes' element kinds, VPERMI2* and VPERMT2* (`b` VBMI, `w` BW, `d`/`q` F, `ps`/`pd`
F: the FP spellings move the same bits as `d`/`q` and are read only by the mnemonic). -/
inductive EvexPerm2 where
  | b | w | d | q | ps | pd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The suffix after `vpermi2`/`vpermt2`. -/
def EvexPerm2.tag : EvexPerm2 → String
  | .b => "b" | .w => "w" | .d => "d" | .q => "q" | .ps => "ps" | .pd => "pd"

/-- The element width in bits. -/
def EvexPerm2.width : EvexPerm2 → Nat
  | .b => 8 | .w => 16 | .d | .ps => 32 | .q | .pd => 64

def EvexPerm2.all : List EvexPerm2 := [.b, .w, .d, .q, .ps, .pd]

/-- ⭐ Z3-C5 (D529): VPTERNLOGD (`d`) and VPTERNLOGQ (`q`). WITHOUT A MASK THE ELEMENT WIDTH IS INVISIBLE: both compute the
same bits (`ternlogAux`); the width matters only to a writemask (`Op.evexk`) and to `{1toN}` (`Op.evexb`), which read it from the kind. -/
inductive EvexTernKind where
  | d | q
  deriving DecidableEq, Repr, Inhabited, BEq

def EvexTernKind.mnemonic : EvexTernKind → String
  | .d => "vpternlogd" | .q => "vpternlogq"

def EvexTernKind.all : List EvexTernKind := [.d, .q]

/-- ⭐ Z3-C6 (D531): the element width of a VBMI2 concatenating shift, VPSHLD*/VPSHRD* (`w` 16, `d` 32, `q` 64). No byte
form exists, as the scalar SHLD/SHRD have no 8-bit encoding. -/
inductive EvexShd where
  | w | d | q
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The suffix after `vpshld`/`vpshrd`. -/
def EvexShd.tag : EvexShd → String
  | .w => "w" | .d => "d" | .q => "q"

/-- The element width in bits. -/
def EvexShd.width : EvexShd → Nat
  | .w => 16 | .d => 32 | .q => 64

def EvexShd.all : List EvexShd := [.w, .d, .q]

/-- ⭐ Z3-C7 (D532): the element widths of an EVEX down-convert, VPMOV*/VPMOVS*/VPMOVUS* (the source's `wide` bits to the
destination's `narrow`). -/
inductive EvexDown where
  | wb | db | qb | dw | qw | qd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The suffix after `vpmov`/`vpmovs`/`vpmovus`. -/
def EvexDown.tag : EvexDown → String
  | .wb => "wb" | .db => "db" | .qb => "qb" | .dw => "dw" | .qw => "qw" | .qd => "qd"

/-- The source element width in bits. -/
def EvexDown.wide : EvexDown → Nat
  | .wb => 16 | .db | .dw => 32 | .qb | .qw | .qd => 64

/-- The destination element width in bits. -/
def EvexDown.narrow : EvexDown → Nat
  | .wb | .db | .qb => 8 | .dw | .qw => 16 | .qd => 32

def EvexDown.all : List EvexDown := [.wb, .db, .qb, .dw, .qw, .qd]

/-- ⭐ Z3-C7 (D532): how an element narrows: truncated (VPMOV*), signed-saturated (VPMOVS*), or read UNSIGNED and
unsigned-saturated (VPMOVUS*). -/
inductive EvexSat where
  | trunc | ssat | usat
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The infix after `vpmov`. -/
def EvexSat.tag : EvexSat → String
  | .trunc => "" | .ssat => "s" | .usat => "us"

def EvexSat.all : List EvexSat := [.trunc, .ssat, .usat]

/-- ⭐ Z3-C8 (D534): the element width of an immediate rotate, VPROLD/VPRORD (`d`, 32) and VPROLQ/VPRORQ (`q`, 64). No
word or byte form exists. -/
inductive EvexRot where
  | d | q
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The suffix after `vprol`/`vpror`. -/
def EvexRot.tag : EvexRot → String
  | .d => "d" | .q => "q"

/-- The element width in bits. -/
def EvexRot.width : EvexRot → Nat
  | .d => 32 | .q => 64

def EvexRot.all : List EvexRot := [.d, .q]

/-- ⭐ Z2-7 (D581): A VSIB ADDRESS AT EVEX: `VEa` (D438) with the index any of the 32 vector registers (EVEX.V′ is its bit 4).
For each element `j`: `base + sign_extend(index_j) × scale + disp`. Carried only by `EvexOp.gather` and `EvexOp.scatter`. As for
`VEa`, every corpus instance names a GPR base and no segment override, so neither a base-less nor a segmented form is
representable, and LOCK is #UD at decode. -/
structure ZVEa where
  base : GPR
  index : ZReg
  scale : Scale := .s1
  /-- The displacement, ALREADY scaled (EVEX's disp8 × N) and sign-extended to 64 bits by the decoder. -/
  disp : Val := 0
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ⭐⭐⭐ Z1-2 (D483): the EVEX forms, unmasked, unbroadcast and unrounded (a mask or a modifier is an `Op` around one of these, wave Z2's). Split
load from store for D91's reason. Refereed by silicon (set AT): x86isa refuses every EVEX encoding (D483 P1). -/
inductive EvexOp where
  /-- `vmovdq{a,u}{32,64}` between registers: dst's bits len−1:0 := src's, and dst's bits 511:len ZEROED. -/
  | mov (k : EvexMovKind) (len : EvexLen) (dst src : ZReg)
  /-- The load: dst's bits len−1:0 := the len/8 bytes at `ea`, bits 511:len zeroed. -/
  | load (k : EvexMovKind) (len : EvexLen) (dst : ZReg) (ea : Ea)
  /-- The store: the len/8 bytes at `ea` := src's bits len−1:0; no register is written. -/
  | store (k : EvexMovKind) (len : EvexLen) (ea : Ea) (src : ZReg)
  /-- Z1-3 (D484): `vpxord`… between registers: each lane := `vbinApply k.vbin` of src1's and src2's lanes, bits 511:len
  zeroed. `src1` is EVEX.vvvv (with V′). -/
  | logic (k : EvexLogicKind) (len : EvexLen) (dst src1 src2 : ZReg)
  /-- Z1-3 (D484): the same with src2 the len/8 bytes at `ea` (no alignment rule). -/
  | logicm (k : EvexLogicKind) (len : EvexLen) (dst src1 : ZReg) (ea : Ea)
  /-- Z1-3 (D484): `vinserti32x4` (EVEX.256 or .512; EVEX.128 is #UD): src1 with lane imm8[0] (256) or imm8[1:0] (512)
  replaced by the 128-bit source, bits 511:len zeroed. -/
  | ins32x4 (len : EvexLen) (dst src1 src : ZReg) (imm : BitVec 8)
  /-- Z1-3 (D484): the same with the 16 bytes at `ea` (no alignment rule). -/
  | ins32x4m (len : EvexLen) (dst src1 : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- Z1-3 (D484): `vextracti32x4` (source EVEX.256 or .512): lane imm8[0] / imm8[1:0] of src into an EVEX.128 write. -/
  | ext32x4 (len : EvexLen) (dst src : ZReg) (imm : BitVec 8)
  /-- Z1-3 (D484): the same lane to the 16 bytes at `ea`; no register is written. -/
  | ext32x4m (len : EvexLen) (ea : Ea) (src : ZReg) (imm : BitVec 8)
  /-- Z1-3 (D484): `vbroadcasti32x4` (EVEX.256 or .512, memory only): the 16 bytes at `ea` in every lane, 511:len zeroed. -/
  | bcast32x4 (len : EvexLen) (dst : ZReg) (ea : Ea)
  /-- Z1-4 (D485): a class-A binary kind between registers: each lane := `vbinApply k` of src1's and src2's lanes, bits
  511:len zeroed; `k.evexLane` false halts. `src1` is EVEX.vvvv (with V′). -/
  | bin (k : VBinKind) (len : EvexLen) (dst src1 src2 : ZReg)
  /-- Z1-4 (D485): the same with src2 the len/8 bytes at `ea` (no alignment rule). -/
  | binm (k : VBinKind) (len : EvexLen) (dst src1 : ZReg) (ea : Ea)
  /-- Z1-5 (D487): `vpsrlw`… by imm8 from a register: each lane := `vshiftApply op w` of src's lane, bits 511:len zeroed;
  `vshiftEncodable` false (VPSRAQ, class C) halts. `dst` is EVEX.vvvv (with V′): the imm forms are NDD. -/
  | shifti (op : VShiftOp) (w : VShiftW) (len : EvexLen) (dst src : ZReg) (imm : BitVec 8)
  /-- Z1-5 (D487): the same with the source the len/8 bytes at `ea` (EVEX-only; no alignment rule). -/
  | shiftim (op : VShiftOp) (w : VShiftW) (len : EvexLen) (dst : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- Z1-5 (D487): by ONE count, bits 63:0 of `cnt`, for every lane. `src1` is EVEX.vvvv (with V′). -/
  | shiftx (op : VShiftOp) (w : VShiftW) (len : EvexLen) (dst src1 cnt : ZReg)
  /-- Z1-5 (D487): the same with the count bits 63:0 of the 16 bytes at `ea` (16 at every width). -/
  | shiftxm (op : VShiftOp) (w : VShiftW) (len : EvexLen) (dst src1 : ZReg) (ea : Ea)
  /-- Z1-5 (D487): VPSRAVD/VPSLLVD/VPSRLVD: each lane := `vshiftvApply op` of src1's and src2's lanes. -/
  | shiftv (op : VShiftOp) (len : EvexLen) (dst src1 src2 : ZReg)
  /-- Z1-5 (D487): VPSLLDQ/VPSRLDQ: each 128-bit lane by imm8 bytes (`vshiftdqApply`). `dst` is EVEX.vvvv (with V′). -/
  | shiftdq (left : Bool) (len : EvexLen) (dst src : ZReg) (imm : BitVec 8)
  /-- Z1-5 (D487): the same from the len/8 bytes at `ea` (EVEX-only). -/
  | shiftdqm (left : Bool) (len : EvexLen) (dst : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- Z1-7 (D489): VPBROADCASTB/W/D/Q and VBROADCASTSS/SD from an xmm register 0-31: every `sz` element := `src`'s low
  element (`bcast sz`, the VEX row's own lane) on all len/128 lanes, bits 511:len zeroed; `bcastEncodable` false halts.
  `fp` is read only by the mnemonic (D430's reason). -/
  | bcast (fp : Bool) (sz : Size) (len : EvexLen) (dst src : ZReg)
  /-- Z1-7 (D489): the same from the `sz` bytes at `ea` (no alignment rule). -/
  | bcastm (fp : Bool) (sz : Size) (len : EvexLen) (dst : ZReg) (ea : Ea)
  /-- Z1-7 (D489): VPBROADCASTB/W/D/Q from a GPR (EVEX-only, EVEX.66.0F38 7A/7B/7C): the low `sz` bits of `src`, read as
  r32 for b, w and d and as r64 for q (EVEX.W1). No FP spelling exists. -/
  | bcastg (sz : Size) (len : EvexLen) (dst : ZReg) (src : GPR)
  /-- Z1-8 (D490): class A's family A5, one source: each lane := `k`'s 128-bit function of src's lane (`EvexLane1`),
  bits 511:len zeroed. -/
  | lane1 (k : EvexLane1) (len : EvexLen) (dst src : ZReg)
  /-- Z1-8 (D490): the same from memory: the len/8 bytes at `ea` (no alignment rule), except VMOVDDUP, whose lane i reads
  the 8 bytes at `ea + 16i` (`Cpu.readDdupEvex`; its EVEX.128 operand is m64). -/
  | lane1m (k : EvexLane1) (len : EvexLen) (dst : ZReg) (ea : Ea)
  /-- Z1-8 (D490): two sources and an imm8: each lane i := `k`'s function of src1's and src2's lane i (`EvexLane2`), bits
  511:len zeroed. `src1` is EVEX.vvvv (with V′), `src2` the ModRM.rm operand. -/
  | lane2 (k : EvexLane2) (len : EvexLen) (dst src1 src2 : ZReg) (imm : BitVec 8)
  /-- Z1-8 (D490): the same with src2 the len/8 bytes at `ea` (no alignment rule). -/
  | lane2m (k : EvexLane2) (len : EvexLen) (dst src1 : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- Z1-9 (D492): VPERMQ (`fp` false) and VPERMPD (`fp` true) by imm8: the VEX.256 row's `vpermqApply` on each 256-bit
  half with the one imm8 (an output qword never leaves its half), bits 511:len zeroed. EVEX.128 halts (#UD). -/
  | permi (fp : Bool) (len : EvexLen) (dst src : ZReg) (sel : BitVec 8)
  /-- Z1-9 (D492): the same from the len/8 bytes at `ea` (no alignment rule). -/
  | permim (fp : Bool) (len : EvexLen) (dst : ZReg) (ea : Ea) (sel : BitVec 8)
  /-- Z1-9 (D492): the variable-index permutes (`EvexPermV`): element i := `src`'s element (`idx`'s element i mod n),
  n = len/w (`vpermvAux`), bits 511:len zeroed. `idx` is EVEX.vvvv (with V′), `src` the ModRM.rm operand (the SDM's order).
  EVEX.128 halts (#UD). -/
  | permv (k : EvexPermV) (len : EvexLen) (dst idx src : ZReg)
  /-- Z1-9 (D492): the same with the data the len/8 bytes at `ea` (no alignment rule). -/
  | permvm (k : EvexPermV) (len : EvexLen) (dst idx : ZReg) (ea : Ea)
  /-- Z1-9 (D493): VPMOVSX (`sx` true) / VPMOVZX (`sx` false) at EVEX, all six `PmovKind`s at every length: element i (t
  bits) := the source's element i (f bits), extended, for the len/t elements of the length (`vpmovxAux512`), the source the
  register's low len·f/t bits; bits 511:len zeroed. NOT lane reuse: an output lane reads the source's elements in order. -/
  | pmovx (sx : Bool) (k : PmovKind) (len : EvexLen) (dst src : ZReg)
  /-- Z1-9 (D493): the same from the len·f/t/8 bytes at `ea` (2 to 32; no alignment rule; `pmovxReadEvex`). -/
  | pmovxm (sx : Bool) (k : PmovKind) (len : EvexLen) (dst : ZReg) (ea : Ea)
  /-- Z1-10 (D494): VADDP/VSUBP/VMULP S/D (`dbl`): each lane := `vparithAll op dbl rc` of src1's and src2's lanes, rounded
  under MXCSR.RC, MXCSR's flags the OR over every lane of the length; bits 511:len zeroed. `div` too, since D597.
  `src1` is EVEX.vvvv (with V′). -/
  | parith (op : VArithOp) (dbl : Bool) (len : EvexLen) (dst src1 src2 : ZReg)
  /-- Z1-10 (D494): the same with src2 the len/8 bytes at `ea` (no alignment rule). -/
  | parithm (op : VArithOp) (dbl : Bool) (len : EvexLen) (dst src1 : ZReg) (ea : Ea)
  /-- Z1-10 (D494): the 36 packed FMA3 kinds: each lane := `fmaAll k o dbl rc` of (dst, src2, src3)'s lanes, rounded once
  under MXCSR.RC, the flags the OR over every lane; bits 511:len zeroed. `dst` is operand 1, READ before it is written;
  `src2` is EVEX.vvvv (with V′), `src3` the ModRM.rm operand. -/
  | fma (k : FmaKind) (o : FmaOrd) (dbl : Bool) (len : EvexLen) (dst src2 src3 : ZReg)
  /-- Z1-10 (D494): the same with src3 the len/8 bytes at `ea` (no alignment rule). -/
  | fmam (k : FmaKind) (o : FmaOrd) (dbl : Bool) (len : EvexLen) (dst src2 : ZReg) (ea : Ea)
  /-- Z1-10 (D494): the 7 packed conversions (`cvtpkEvex`): same-width len → len, widening len/2 → len (the source's low
  len/2 bits), narrowing len → len/2; bits above the result zeroed; the flags the OR over every element. -/
  | cvtpk (k : CvtKind) (len : EvexLen) (dst src : ZReg)
  /-- Z1-10 (D494): the same from memory: len/8 bytes at `ea`, a widening's len/16 (`cvtReadEvex`; no alignment rule). -/
  | cvtpkm (k : CvtKind) (len : EvexLen) (dst : ZReg) (ea : Ea)
  /-- ⭐ Z3-C4 (D522): the EVEX.128 spellings of seven VEX.128-only moves, each its VEX twin's meaning with the vector
  register a `ZReg` (registers 0-31) and the vector write `setZmmEvex128` (bits 127:0 written, 511:128 zeroed; at
  registers 0-15 that IS `setXmmVex128`, so there each arm IS its twin by `rfl`). EVEX.128 only: none has a 256- or
  512-bit form. Refereed by silicon alone; x86isa refuses every EVEX encoding. `movg` ↔ `VexOp.vexmovg` (vmovd/vmovq
  between an xmm register and a GPR). -/
  | movg (toXmm : Bool) (sz : Size) (x : ZReg) (r : GPR)
  /-- Z3-C4 (D522): ↔ `VexOp.vexmovgld` (vmovd/vmovq from memory, zero-extended). -/
  | movgld (sz : Size) (dst : ZReg) (ea : Ea)
  /-- Z3-C4 (D522): ↔ `VexOp.vexmovgst` (vmovd/vmovq to memory; no register is written). -/
  | movgst (sz : Size) (ea : Ea) (src : ZReg)
  /-- Z3-C4 (D522): ↔ `VexOp.vexloadq` (vmovlps/vmovhps/vmovlpd/vmovhpd from m64, merged with `src1`). -/
  | loadq (h : VHalf) (k : VQuadKind) (dst src1 : ZReg) (ea : Ea)
  /-- Z3-C4 (D522): ↔ `VexOp.vexstoreq` (the same to m64; no register is written). -/
  | storeq (h : VHalf) (k : VQuadKind) (ea : Ea) (src : ZReg)
  /-- Z3-C4 (D522): ↔ `VexOp.vexextr` (VPEXTRB/W/D/Q and VEXTRACTPS to a GPR or memory). -/
  | extr (ps : Bool) (sz : Size) (dst : Operand) (src : ZReg) (imm : BitVec 8)
  /-- Z3-C4 (D522): ↔ `VexOp.vexinsr` (VPINSRB/W/D/Q from a GPR or memory into `src1`'s lane). -/
  | insr (sz : Size) (dst src1 : ZReg) (src : Operand) (imm : BitVec 8)
  /-- ⭐ Z3-C3 (D525): VINSERTF32X4 / VINSERTI64X2 / VINSERTF64X2: `ins32x4`'s meaning under another spelling (EVEX.256 or
  .512; EVEX.128 is #UD). At EVEX.256 and .512 it IS `ins32x4`, by `rfl` (`X86.C3.ins128_eq`). -/
  | ins128 (sp : EvexBlk128) (len : EvexLen) (dst src1 src : ZReg) (imm : BitVec 8)
  /-- Z3-C3 (D525): ↔ `ins32x4m` (the 16 bytes at `ea`, no alignment rule). -/
  | ins128m (sp : EvexBlk128) (len : EvexLen) (dst src1 : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- Z3-C3 (D525): ↔ `ext32x4` (VEXTRACTF32X4 / VEXTRACTI64X2 / VEXTRACTF64X2 into an EVEX.128 write). -/
  | ext128 (sp : EvexBlk128) (len : EvexLen) (dst src : ZReg) (imm : BitVec 8)
  /-- Z3-C3 (D525): ↔ `ext32x4m` (the lane to the 16 bytes at `ea`; no register is written). -/
  | ext128m (sp : EvexBlk128) (len : EvexLen) (ea : Ea) (src : ZReg) (imm : BitVec 8)
  /-- Z3-C3 (D525): ↔ `bcast32x4` (VBROADCASTF32X4 / VBROADCASTI64X2 / VBROADCASTF64X2, memory only). -/
  | bcast128 (sp : EvexBlk128) (len : EvexLen) (dst : ZReg) (ea : Ea)
  /-- ⭐ Z3-C3 (D525): VINSERTI32X8 … VINSERTF64X4 (EVEX.512 only): src1 with 256-bit half imm8[0] replaced by the
  256-bit source (`src`'s bits 255:0), all 512 bits written (`zhalf`/`zhalves`, X86/Evex.lean). -/
  | ins256 (sp : EvexBlk256) (dst src1 src : ZReg) (imm : BitVec 8)
  /-- Z3-C3 (D525): the same with the 32 bytes at `ea` (no alignment rule). -/
  | ins256m (sp : EvexBlk256) (dst src1 : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- Z3-C3 (D525): VEXTRACTI32X8 … VEXTRACTF64X4 (source EVEX.512): half imm8[0] of `src` into an EVEX.256 write (bits
  511:256 zeroed). -/
  | ext256 (sp : EvexBlk256) (dst src : ZReg) (imm : BitVec 8)
  /-- Z3-C3 (D525): the same half to the 32 bytes at `ea`; no register is written. -/
  | ext256m (sp : EvexBlk256) (ea : Ea) (src : ZReg) (imm : BitVec 8)
  /-- Z3-C3 (D525): VBROADCASTI32X8 … VBROADCASTF64X4 (memory only): the 32 bytes at `ea` in both halves. -/
  | bcast256 (sp : EvexBlk256) (dst : ZReg) (ea : Ea)
  /-- ⭐ Z3-C3 (D525): VSHUFI32X4 / VSHUFF32X4 / VSHUFI64X2 / VSHUFF64X2 (EVEX.256 or .512; EVEX.128 is #UD): output lane i
  := `shufLane` (src1 for the low half of the lanes, src2 for the high; the 128-bit lane the imm8 field names), bits
  511:len zeroed. `src1` is EVEX.vvvv (with V′), `src2` the ModRM.rm operand. -/
  | shuf128 (sp : EvexShuf128) (len : EvexLen) (dst src1 src2 : ZReg) (imm : BitVec 8)
  /-- Z3-C3 (D525): the same with src2 the len/8 bytes at `ea` (no alignment rule). -/
  | shuf128m (sp : EvexShuf128) (len : EvexLen) (dst src1 : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- ⭐ Z3-C1 (D526): VPDPWSSD / VPDPBUSD (EVEX.128, .256 and .512): each lane i := `dpLane k` of dst's, src1's and src2's
  lane i, bits 511:len zeroed. `dst` is operand 1, READ before it is written (the accumulator), as the FMA arms; `src1` is
  EVEX.vvvv (with V′), `src2` the ModRM.rm operand. -/
  | dp (k : EvexDpKind) (len : EvexLen) (dst src1 src2 : ZReg)
  /-- Z3-C1 (D526): the same with src2 the len/8 bytes at `ea` (no alignment rule; the `m32bcst` form is Z2's). -/
  | dpm (k : EvexDpKind) (len : EvexLen) (dst src1 : ZReg) (ea : Ea)
  /-- ⭐ Z3-C2 (D527): VPERMB / VPERMW (EVEX.128, .256 and .512): element i := `src`'s element (`idx`'s element i mod n),
  n = len/w (`vpermvAux`, D492's fold), bits 511:len zeroed. `idx` is EVEX.vvvv (with V′), `src` the ModRM.rm operand. -/
  | permbw (k : EvexPermBW) (len : EvexLen) (dst idx src : ZReg)
  /-- Z3-C2 (D527): the same with the data the len/8 bytes at `ea` (no alignment rule). -/
  | permbwm (k : EvexPermBW) (len : EvexLen) (dst idx : ZReg) (ea : Ea)
  /-- ⭐ Z3-C2 (D527): VPERMI2* (`t2` false) / VPERMT2* (`t2` true), every length: element i := element (j mod n) of table 1
  if j < n, else of table 2, j := the index's element i mod 2n, n = len/w (`vperm2Aux`), bits 511:len zeroed. I2: the
  index is DEST (overwritten), table 1 SRC1, table 2 SRC2. T2: the index is SRC1, table 1 DEST (overwritten), table 2
  SRC2. `dst` is READ before it is written; `src1` is EVEX.vvvv (with V′), `src2` the ModRM.rm operand. -/
  | perm2 (k : EvexPerm2) (t2 : Bool) (len : EvexLen) (dst src1 src2 : ZReg)
  /-- Z3-C2 (D527): the same with table 2 the len/8 bytes at `ea` (no alignment rule; the `{1toN}` form is Z2's). -/
  | perm2m (k : EvexPerm2) (t2 : Bool) (len : EvexLen) (dst src1 : ZReg) (ea : Ea)
  /-- ⭐ Z3-C5 (D529): VPTERNLOGD / VPTERNLOGQ (EVEX.128, .256 and .512): bit i := `imm`'s bit `4·dst[i] + 2·src1[i] +
  src2[i]` (`ternlogAux`), bits 511:len zeroed. `dst` is READ before it is written (the truth table's first input);
  `src1` is EVEX.vvvv (with V′), `src2` the ModRM.rm operand. -/
  | ternlog (k : EvexTernKind) (len : EvexLen) (dst src1 src2 : ZReg) (imm : BitVec 8)
  /-- Z3-C5 (D529): the same with src2 the len/8 bytes at `ea` (no alignment rule; the `{1toN}` form is Z2's). -/
  | ternlogm (k : EvexTernKind) (len : EvexLen) (dst src1 : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- ⭐ Z3-C6 (D531): VPSHLD* (`left`) / VPSHRD* (EVEX.128, .256 and .512): element j := `shdLane left w n` of src1's
  and src2's element j, w = `k.width`, n = imm8 mod w (`vlanes` on every lane), bits 511:len zeroed. `dst` is
  operand 1 and is NOT read (write-only); `src1` is EVEX.vvvv (with V′), `src2` the ModRM.rm operand. -/
  | shd (k : EvexShd) (left : Bool) (len : EvexLen) (dst src1 src2 : ZReg) (imm : BitVec 8)
  /-- Z3-C6 (D531): the same with src2 the len/8 bytes at `ea` (no alignment rule; the `{1toN}` form is Z2's). -/
  | shdm (k : EvexShd) (left : Bool) (len : EvexLen) (dst src1 : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- ⭐ Z3-C7 (D532): VPMOV*/VPMOVS*/VPMOVUS* to a REGISTER (EVEX.128, .256 and .512, `len` the SOURCE's length): the
  source's n = len/wide elements, each narrowed by `dnLane`, to the low n·narrow bits of `dst`, every bit above them zero
  (`vpmovdnAux`). `dst` is ModRM.rm and is NOT read; `src` is ModRM.reg (with R′). -/
  | pmovdn (k : EvexDown) (sat : EvexSat) (len : EvexLen) (dst src : ZReg)
  /-- Z3-C7 (D532): the same as a STORE: the n·narrow bits (2 to 32 bytes) at `ea`, nothing beyond (no alignment rule; the
  masked forms are Z2's). -/
  | pmovdnm (k : EvexDown) (sat : EvexSat) (len : EvexLen) (ea : Ea) (src : ZReg)
  /-- ⭐ Z3-C8 (D534): VPSRAVW/VPSRLVW/VPSLLVW (EVEX.128, .256 and .512): each lane := `vshiftvAt op 16` of src1's and
  src2's lanes (each word of src1 shifted by the WHOLE word of src2 at its position; above 15, 0 or the sign fill), bits
  511:len zeroed. `dst` is NOT read; `src1` is EVEX.vvvv (with V′), `src2` the ModRM.rm operand. No memory arm, as the
  dword `shiftv` has none. -/
  | shiftvw (op : VShiftOp) (len : EvexLen) (dst src1 src2 : ZReg)
  /-- ⭐ Z3-C8 (D534): VPROL* (`left`) / VPROR* by imm8 (EVEX.128, .256 and .512): each element of `src` := `rotLane left
  w (imm8 mod w)`, w = `k.width` (`vlanes1` on every lane), bits 511:len zeroed. `dst` is EVEX.vvvv (with V′) and is NOT
  read; `src` is the ModRM.rm operand (ModRM.reg is the /1 or /0 opcode extension). -/
  | prot (k : EvexRot) (left : Bool) (len : EvexLen) (dst src : ZReg) (imm : BitVec 8)
  /-- Z3-C8 (D534): the same with the source the len/8 bytes at `ea` (no alignment rule; the `{1toN}` form is Z2's). -/
  | protm (k : EvexRot) (left : Bool) (len : EvexLen) (dst : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- ⭐ Z3-C11a (D536): VPMULLQ (EVEX.128, .256 and .512): each quadword := the LOW 64 bits of src1's and src2's quadwords'
  product (`mullqLane`), bits 511:len zeroed. `dst` is NOT read; `src1` is EVEX.vvvv (with V′), `src2` the ModRM.rm
  operand. -/
  | mullq (len : EvexLen) (dst src1 src2 : ZReg)
  /-- Z3-C11a (D536): the same with src2 the len/8 bytes at `ea` (no alignment rule; `{1toN}` is Z2's). -/
  | mullqm (len : EvexLen) (dst src1 : ZReg) (ea : Ea)
  /-- ⭐ Z3-C11a (D536): VPMULTISHIFTQB (EVEX.128, .256 and .512): each quadword := `mshiftLane` of src1's (the CONTROL,
  EVEX.vvvv with V′) and src2's (the DATA, ModRM.rm) quadwords, bits 511:len zeroed; `dst` is NOT read. -/
  | mshift (len : EvexLen) (dst src1 src2 : ZReg)
  /-- Z3-C11a (D536): the same with the data the len/8 bytes at `ea` (no alignment rule; `{1toN}` is Z2's). -/
  | mshiftm (len : EvexLen) (dst src1 : ZReg) (ea : Ea)
  /-- ⭐ Z3-C11b (D537): VGF2P8AFFINEQB (EVEX.128, .256 and .512): each byte := `gfAffineByte` of its own quadword of `src2`
  (the MATRIX, ModRM.rm) over the byte of `src1` (EVEX.vvvv with V′) and `imm`, bits 511:len zeroed. `dst` is NOT read. -/
  | gfaff (len : EvexLen) (dst src1 src2 : ZReg) (imm : BitVec 8)
  /-- Z3-C11b (D537): the same with the matrix the len/8 bytes at `ea` (no alignment rule; `{1toN}` is Z2's). -/
  | gfaffm (len : EvexLen) (dst src1 : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- ⭐ Z3-C11c (D538): VPCONFLICTD (EVEX.128, .256 and .512): dword i := the bitmask of the EARLIER dwords j < i of the
  WHOLE source equal to it (`conflictVec`, never within a 128-bit lane), bits 511:len zeroed. Unary: `src` is ModRM.rm,
  EVEX.vvvv unused; `dst` is NOT read. -/
  | pconflict (len : EvexLen) (dst src : ZReg)
  /-- Z3-C11c (D538): the same with the source the len/8 bytes at `ea` (no alignment rule; `{1toN}` is Z2's). -/
  | pconflictm (len : EvexLen) (dst : ZReg) (ea : Ea)
  /-- ⭐ Z3-C11c (D538): VPLZCNTD (EVEX.128, .256 and .512): each dword := its count of leading zero bits, 32 for zero
  (`lzcnt32`), bits 511:len zeroed. Unary, as `pconflict`; `dst` is NOT read. -/
  | plzcnt (len : EvexLen) (dst src : ZReg)
  /-- Z3-C11c (D538): the same with the source the len/8 bytes at `ea` (no alignment rule; `{1toN}` is Z2's). -/
  | plzcntm (len : EvexLen) (dst : ZReg) (ea : Ea)
  /-- ⭐ Z3-C9 (D540): VALIGNQ (EVEX.128, .256 and .512): the 2k quadwords of `src2` (the LOW half, ModRM.rm) then `src1`
  (the HIGH half, EVEX.vvvv with V′), shifted right by `imm` mod k quadwords over the WHOLE concatenation (`alignqVec`,
  never within a 128-bit lane), k = len/64, bits 511:len zeroed; `dst` is NOT read. -/
  | palignq (len : EvexLen) (dst src1 src2 : ZReg) (imm : BitVec 8)
  /-- Z3-C9 (D540): the same with the low half the len/8 bytes at `ea` (no alignment rule; `{1toN}` is Z2's). -/
  | palignqm (len : EvexLen) (dst src1 : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- ⭐ Z3-C10a (D542): VRNDSCALEPD (EVEX.128, .256 and .512): each quadword of `src` (ModRM.rm) rounded to a multiple of 2^-M, M the scale imm8[7:4]. At
  scale 0 by VROUNDPD's lane (`roundLane true`, the direction imm8[1:0] or MXCSR.RC by imm8[2], the precision flag
  suppressed by imm8[3]); at any other since D596, by `rndscaleLane`. MXCSR's flags are the OR over every lane, bits 511:len zeroed. Unary
  (EVEX.vvvv reserved); `dst` is NOT read. -/
  | prndscale (len : EvexLen) (dst src : ZReg) (imm : BitVec 8)
  /-- Z3-C10a (D542): the same with the source the len/8 bytes at `ea` (no alignment rule; `{1toN}` is Z2's). -/
  | prndscalem (len : EvexLen) (dst : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- ⭐ D596: VRNDSCALEPS, the same rule on every doubleword (`rndscaleLane false`), at every scale. -/
  | prndscaleps (len : EvexLen) (dst src : ZReg) (imm : BitVec 8)
  /-- D596: the same with the source the len/8 bytes at `ea` (no alignment rule). -/
  | prndscalepsm (len : EvexLen) (dst : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- ⭐ D596: VREDUCEPD (`dbl`) and VREDUCEPS (EVEX.128, .256 and .512): each element of `src` (ModRM.rm) less its VRNDSCALE value at the same imm8, rounded once in the
  same direction (`reduceLane`); MXCSR's flags the OR over every element; bits 511:len zeroed. Unary (EVEX.vvvv reserved); `dst` is NOT read. -/
  | preduce (dbl : Bool) (len : EvexLen) (dst src : ZReg) (imm : BitVec 8)
  /-- D596: the same with the source the len/8 bytes at `ea` (no alignment rule). -/
  | preducem (dbl : Bool) (len : EvexLen) (dst : ZReg) (ea : Ea) (imm : BitVec 8)
  /-- ⭐ D596: VRANGEPD (`dbl`) and VRANGEPS (EVEX.128, .256 and .512): of `src1`'s (EVEX.vvvv) and `src2`'s (ModRM.rm) elements the one `imm[1:0]` names (minimum, maximum, or either by
  magnitude), under the sign `imm[3:2]` names (`rangeLane`); exact, so MXCSR.RC is not read; the flags are the OR over every element; bits 511:len zeroed; `dst` is NOT
  read. ⚠️ `imm` is imm8[3:0]: imm8[7:4] is reserved and the syntax cannot carry it. -/
  | prange (dbl : Bool) (len : EvexLen) (dst src1 src2 : ZReg) (imm : BitVec 4)
  /-- D596: the same with the second source the len/8 bytes at `ea` (no alignment rule). -/
  | prangem (dbl : Bool) (len : EvexLen) (dst src1 : ZReg) (ea : Ea) (imm : BitVec 4)
  /-- ⭐ D597: VSCALEFPD (`dbl`) and VSCALEFPS (EVEX.128, .256 and .512): each element of `src1` (EVEX.vvvv) times 2 to the FLOOR of `src2`'s (ModRM.rm), rounded once by
  MXCSR.RC (`scalefLane`); MXCSR's flags the OR over every element; bits 511:len zeroed; `dst` is NOT read. -/
  | pscalef (dbl : Bool) (len : EvexLen) (dst src1 src2 : ZReg)
  /-- D597: the same with the second source the len/8 bytes at `ea` (no alignment rule). -/
  | pscalefm (dbl : Bool) (len : EvexLen) (dst src1 : ZReg) (ea : Ea)
  /-- ⭐ Z2-8 (D584): VGETEXPPD (`dbl`) and VGETEXPPS (EVEX.128, .256 and .512): each element of `src` (ModRM.rm) gives
  floor(log2 |x|) as a value of its own width (`getexpLane`: ±0 to -∞, ±∞ to +∞, a NaN kept and quieted), exact, so MXCSR.RC
  is not read; MXCSR's flags are the OR over every element; bits 511:len zeroed. Unary (EVEX.vvvv reserved); `dst` is NOT
  read. -/
  | pgetexp (dbl : Bool) (len : EvexLen) (dst src : ZReg)
  /-- Z2-8 (D584): the same with the source the len/8 bytes at `ea` (no alignment rule). -/
  | pgetexpm (dbl : Bool) (len : EvexLen) (dst : ZReg) (ea : Ea)
  /-- ⭐ Z2-10 (D586): VMINPS/PD and VMAXPS/PD (`isMax`; `dbl` is PD) at EVEX.128, .256 and .512: each element by the VEX rows' lane
  (`SoftFloat.fmin`, `fmax`: `src1` where strictly less, or greater, else `src2`, so `src2` on a NaN or two zeros), IE on any NaN and DE,
  MXCSR's flags the OR over every element; bits 511:len zeroed. `src1` is EVEX.vvvv, `src2` ModRM.rm; `dst` is NOT read. -/
  | pminmax (isMax dbl : Bool) (len : EvexLen) (dst src1 src2 : ZReg)
  /-- Z2-10 (D586): the same with the second source the len/8 bytes at `ea` (no alignment rule). -/
  | pminmaxm (isMax dbl : Bool) (len : EvexLen) (dst src1 : ZReg) (ea : Ea)
  /-- ⭐ Z2-10 (D586): VGETMANTPS/PD: each element of `src` (ModRM.rm) gives its mantissa in the interval `imm[1:0]` names, signed as
  `imm[3:2]` says (`getmantLane`), exact, so MXCSR.RC is not read; the flags are the OR over every element; bits 511:len zeroed.
  Unary (EVEX.vvvv reserved); `dst` is NOT read. ⚠️ `imm` is imm8[3:0]: imm8[7:4] is reserved and the syntax cannot carry it. -/
  | pgetmant (dbl : Bool) (len : EvexLen) (dst src : ZReg) (imm : BitVec 4)
  /-- Z2-10 (D586): the same with the source the len/8 bytes at `ea` (no alignment rule). -/
  | pgetmantm (dbl : Bool) (len : EvexLen) (dst : ZReg) (ea : Ea) (imm : BitVec 4)
  /-- ⭐ Z3-C10b (D543): VRCP14PD/PS (`rsq = false`) and VRSQRT14PD/PS (`rsq = true`), binary64 (`dbl = true`) or
  binary32, EVEX.128/.256/.512, on the T-bound tier: every lane of `src` (ModRM.rm) through `X86.Bound14.lane14` (the
  SDM's special cases EXACT, the canonical value for a CLAIMED source, which the model claims of a processor only up to
  the strict 2^-14 bound); a lane in a HALTED region (a denormal source above the very-small row, VRCP14's underflow
  region) halts the step. No flag and no MXCSR bit moves; bits 511:len zeroed. Unary (EVEX.vvvv reserved); `dst` is NOT
  read. Register source only (the 31 are `z,z`; memory, `{1toN}` and masking are Z2's). -/
  | pbound14 (rsq dbl : Bool) (len : EvexLen) (dst src : ZReg)
  /-- ⭐⭐ Z2-7 (D581): THE EVEX GATHERS: VPGATHERDD/DQ/QD/QQ (`fp` false) and VGATHERDPS/DPD/QPS/QPD (`fp` true, read only by
  the mnemonic); `idxQ` a 64-bit index, `dataQ` a 64-bit element; `len` is EVEX.L′L, so n = len over the wider of the two
  widths. Exists ONLY under an opmask: `stepEvex` halts it (#UD), and `stepEvexMask` gives it its meaning
  (`stepEvexGather`). -/
  | gather (fp idxQ dataQ : Bool) (len : EvexLen) (dst : ZReg) (a : ZVEa)
  /-- ⭐⭐ Z2-7 (D581): THE SCATTERS: VPSCATTERDD/DQ/QD/QQ and VSCATTERDPS/DPD/QPS/QPD, `gather`'s parameters (no VEX form exists).
  Only under an opmask, as `gather` (`stepEvexScatter`). -/
  | scatter (fp idxQ dataQ : Bool) (len : EvexLen) (a : ZVEa) (src : ZReg)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z1-7 (D489): which (fp, element, length) broadcasts EXIST at EVEX: the FP spelling only at d (VBROADCASTSS) and q
(VBROADCASTSD), and VBROADCASTSD has no EVEX.128 form (#UD), as at VEX. -/
def bcastEncodable (fp : Bool) (sz : Size) (len : EvexLen) : Bool :=
  match fp, sz, len with
  | true, .q, .l128 => false
  | true, .d, _ => true
  | true, .q, _ => true
  | true, _, _ => false
  | false, _, _ => true

/-- Z1-7 (D489): the broadcasts' spelling, shared by the three arms. -/
def bcastMnemonic (fp : Bool) (sz : Size) : String :=
  match fp, sz with
  | true, .d => "vbroadcastss" | true, .q => "vbroadcastsd"
  | _, .b => "vpbroadcastb" | _, .w => "vpbroadcastw" | _, .d => "vpbroadcastd" | _, .q => "vpbroadcastq"

/-- Z2-7 (D581): the gathers' and scatters' spelling: `v` or `vp`, the operation, the index letter, the element letters. -/
def vsibMnemonic (scatter fp idxQ dataQ : Bool) : String :=
  (if fp then "v" else "vp") ++ (if scatter then "scatter" else "gather") ++ (if idxQ then "q" else "d") ++
    (if fp then (if dataQ then "pd" else "ps") else (if dataQ then "q" else "d"))

/-- Z1-2 (D483): `Op.operands` over the nested EVEX forms. -/
def EvexOp.operands : EvexOp → List Operand
  | .mov .. | .logic .. | .ins32x4 .. | .ext32x4 .. | .bin .. => []
  | .shifti .. | .shiftx .. | .shiftv .. | .shiftdq .. => []
  | .shiftim _ _ _ _ ea _ | .shiftxm _ _ _ _ _ ea | .shiftdqm _ _ _ ea _ => [.mem ea]
  | .bcast .. | .bcastg .. => []
  | .bcastm _ _ _ _ ea => [.mem ea]
  | .lane1 .. | .lane2 .. => []
  | .lane1m _ _ _ ea | .lane2m _ _ _ _ ea _ => [.mem ea]
  | .permi .. | .permv .. => []
  | .permim _ _ _ ea _ | .permvm _ _ _ _ ea => [.mem ea]
  | .pmovx .. => []
  | .pmovxm _ _ _ _ ea => [.mem ea]
  | .parith .. | .fma .. | .cvtpk .. => []
  | .parithm _ _ _ _ _ ea | .fmam _ _ _ _ _ _ ea | .cvtpkm _ _ _ ea => [.mem ea]
  | .load _ _ _ ea | .store _ _ ea _ => [.mem ea]
  | .logicm _ _ _ _ ea | .ins32x4m _ _ _ ea _ | .ext32x4m _ ea _ _ | .bcast32x4 _ _ ea | .binm _ _ _ _ ea => [.mem ea]
  -- Z3-C4 (D522): the VEX twins' operand lists (`VexOp.operands`).
  | .movg _ _ _ r => [.reg r]
  | .movgld _ _ ea | .movgst _ ea _ | .loadq _ _ _ _ ea | .storeq _ _ ea _ => [.mem ea]
  | .extr _ _ dst _ _ => [dst]
  | .insr _ _ _ src _ => [src]
  -- Z3-C3 (D525): the i32x4 arms' lists, and the same shapes for the halves and the shuffles.
  | .ins128 .. | .ext128 .. | .ins256 .. | .ext256 .. | .shuf128 .. => []
  | .ins128m _ _ _ _ ea _ | .ext128m _ _ ea _ _ | .bcast128 _ _ _ ea => [.mem ea]
  | .ins256m _ _ _ ea _ | .ext256m _ ea _ _ | .bcast256 _ _ ea | .shuf128m _ _ _ _ ea _ => [.mem ea]
  -- Z3-C1 (D526): `bin`'s and `binm`'s shapes.
  | .dp .. => []
  | .dpm _ _ _ _ ea => [.mem ea]
  -- Z3-C2 (D527).
  | .permbw .. | .perm2 .. => []
  | .permbwm _ _ _ _ ea | .perm2m _ _ _ _ _ ea => [.mem ea]
  -- Z3-C5 (D529).
  | .ternlog .. => []
  | .ternlogm _ _ _ _ ea _ => [.mem ea]
  -- Z3-C6 (D531).
  | .shd .. => []
  | .shdm _ _ _ _ _ ea _ => [.mem ea]
  -- Z3-C7 (D532).
  | .pmovdn .. => []
  | .pmovdnm _ _ _ ea _ => [.mem ea]
  -- Z3-C8 (D534).
  | .shiftvw .. | .prot .. => []
  | .protm _ _ _ _ ea _ => [.mem ea]
  -- Z3-C11a (D536).
  | .mullq .. | .mshift .. => []
  | .mullqm _ _ _ ea | .mshiftm _ _ _ ea => [.mem ea]
  -- Z3-C11b (D537).
  | .gfaff .. => []
  | .gfaffm _ _ _ ea _ => [.mem ea]
  -- Z3-C11c (D538).
  | .pconflict .. | .plzcnt .. => []
  | .pconflictm _ _ ea | .plzcntm _ _ ea => [.mem ea]
  -- Z3-C9 (D540).
  | .palignq .. => []
  | .palignqm _ _ _ ea _ => [.mem ea]
  -- Z3-C10a (D542).
  | .prndscale .. | .prndscaleps .. | .preduce .. | .prange .. | .pscalef .. => []
  | .pscalefm _ _ _ _ ea => [.mem ea]
  | .prndscalem _ _ ea _ | .prndscalepsm _ _ ea _ | .preducem _ _ _ ea _ | .prangem _ _ _ _ ea _ => [.mem ea]
  -- Z2-8 (D584).
  | .pgetexp .. => []
  | .pgetexpm _ _ _ ea => [.mem ea]
  -- Z2-10 (D586).
  | .pminmax .. | .pgetmant .. => []
  | .pminmaxm _ _ _ _ _ ea | .pgetmantm _ _ _ ea _ => [.mem ea]
  -- Z3-C10b (D543).
  | .pbound14 .. => []
  -- Z2-7 (D581): a `ZVEa` is not an `Operand` (a vector of addresses, no LOCK to report), as `VexOp.vgather`'s `VEa`.
  | .gather .. | .scatter .. => []

/-- Z1-2 (D483): `Op.anyLocked` over the nested EVEX forms. -/
def EvexOp.anyLocked : EvexOp → Bool
  | .mov .. | .logic .. | .ins32x4 .. | .ext32x4 .. | .bin .. => false
  | .shifti .. | .shiftx .. | .shiftv .. | .shiftdq .. => false
  | .shiftim _ _ _ _ ea _ | .shiftxm _ _ _ _ _ ea | .shiftdqm _ _ _ ea _ => ea.lock
  | .bcast .. | .bcastg .. => false
  | .bcastm _ _ _ _ ea => ea.lock
  | .lane1 .. | .lane2 .. => false
  | .lane1m _ _ _ ea | .lane2m _ _ _ _ ea _ => ea.lock
  | .permi .. | .permv .. => false
  | .permim _ _ _ ea _ | .permvm _ _ _ _ ea => ea.lock
  | .pmovx .. => false
  | .pmovxm _ _ _ _ ea => ea.lock
  | .parith .. | .fma .. | .cvtpk .. => false
  | .parithm _ _ _ _ _ ea | .fmam _ _ _ _ _ _ ea | .cvtpkm _ _ _ ea => ea.lock
  | .load _ _ _ ea | .store _ _ ea _ => ea.lock
  | .logicm _ _ _ _ ea | .ins32x4m _ _ _ ea _ | .ext32x4m _ ea _ _ | .bcast32x4 _ _ ea | .binm _ _ _ _ ea => ea.lock
  -- Z3-C4 (D522): the VEX twins' (`VexOp.anyLocked`).
  | .movg .. => false
  | .movgld _ _ ea | .movgst _ ea _ | .loadq _ _ _ _ ea | .storeq _ _ ea _ => ea.lock
  | .extr _ _ dst _ _ => match dst with | .mem e => e.lock | _ => false
  | .insr _ _ _ src _ => match src with | .mem e => e.lock | _ => false
  -- Z3-C3 (D525).
  | .ins128 .. | .ext128 .. | .ins256 .. | .ext256 .. | .shuf128 .. => false
  | .ins128m _ _ _ _ ea _ | .ext128m _ _ ea _ _ | .bcast128 _ _ _ ea => ea.lock
  | .ins256m _ _ _ ea _ | .ext256m _ ea _ _ | .bcast256 _ _ ea | .shuf128m _ _ _ _ ea _ => ea.lock
  -- Z3-C1 (D526).
  | .dp .. => false
  | .dpm _ _ _ _ ea => ea.lock
  -- Z3-C2 (D527).
  | .permbw .. | .perm2 .. => false
  | .permbwm _ _ _ _ ea | .perm2m _ _ _ _ _ ea => ea.lock
  -- Z3-C5 (D529).
  | .ternlog .. => false
  | .ternlogm _ _ _ _ ea _ => ea.lock
  -- Z3-C6 (D531).
  | .shd .. => false
  | .shdm _ _ _ _ _ ea _ => ea.lock
  -- Z3-C7 (D532).
  | .pmovdn .. => false
  | .pmovdnm _ _ _ ea _ => ea.lock
  -- Z3-C8 (D534).
  | .shiftvw .. | .prot .. => false
  | .protm _ _ _ _ ea _ => ea.lock
  -- Z3-C11a (D536).
  | .mullq .. | .mshift .. => false
  | .mullqm _ _ _ ea | .mshiftm _ _ _ ea => ea.lock
  -- Z3-C11b (D537).
  | .gfaff .. => false
  | .gfaffm _ _ _ ea _ => ea.lock
  -- Z3-C11c (D538).
  | .pconflict .. | .plzcnt .. => false
  | .pconflictm _ _ ea | .plzcntm _ _ ea => ea.lock
  -- Z3-C9 (D540).
  | .palignq .. => false
  | .palignqm _ _ _ ea _ => ea.lock
  -- Z3-C10a (D542).
  | .prndscale .. | .prndscaleps .. | .preduce .. | .prange .. | .pscalef .. => false
  | .pscalefm _ _ _ _ ea => ea.lock
  | .prndscalem _ _ ea _ | .prndscalepsm _ _ ea _ | .preducem _ _ _ ea _ | .prangem _ _ _ _ ea _ => ea.lock
  -- Z2-8 (D584).
  | .pgetexp .. => false
  | .pgetexpm _ _ _ ea => ea.lock
  -- Z2-10 (D586).
  | .pminmax .. | .pgetmant .. => false
  | .pminmaxm _ _ _ _ _ ea | .pgetmantm _ _ _ ea _ => ea.lock
  -- Z3-C10b (D543).
  | .pbound14 .. => false
  | .gather .. | .scatter .. => false

/-- Z1-2 (D483): `Op.mnemonic` over the nested EVEX forms. -/
def EvexOp.mnemonic : EvexOp → String
  | .mov k .. | .load k .. | .store k .. => k.mnemonic
  | .logic k .. | .logicm k .. => k.mnemonic
  | .ins32x4 .. | .ins32x4m .. => "vinserti32x4"
  | .ext32x4 .. | .ext32x4m .. => "vextracti32x4"
  | .bcast32x4 .. => "vbroadcasti32x4"
  | .bin k .. | .binm k .. => "v" ++ k.mnemonic
  | .shifti op w .. | .shiftim op w .. | .shiftx op w .. | .shiftxm op w .. => "v" ++ op.mnemonic w
  | .shiftv op .. => match op with | .sll => "vpsllvd" | .srl => "vpsrlvd" | .sra => "vpsravd"
  | .shiftdq left .. | .shiftdqm left .. => if left then "vpslldq" else "vpsrldq"
  | .bcast fp sz .. | .bcastm fp sz .. => bcastMnemonic fp sz
  | .bcastg sz .. => bcastMnemonic false sz
  | .lane1 k .. | .lane1m k .. => k.mnemonic
  | .lane2 k .. | .lane2m k .. => k.mnemonic
  | .permi fp .. | .permim fp .. => permiMnemonic fp
  | .permv k .. | .permvm k .. => k.mnemonic
  | .pmovx sx k .. | .pmovxm sx k .. => "v" ++ PmovKind.mnemonic sx k
  -- Z1-10 (D494): spelled as the VEX twins are (`vexparith256`, `vexfma256`, `vexcvtpk256`).
  | .parith op dbl .. | .parithm op dbl .. => "v" ++ op.mnemonicP dbl
  | .fma k o dbl .. | .fmam k o dbl .. => "vf" ++ k.mnemonic ++ o.digits ++ (if dbl then "pd" else "ps")
  | .cvtpk k .. | .cvtpkm k .. => "v" ++ k.mnemonic
  -- Z3-C4 (D522): spelled BY the VEX twin's own `VexOp.mnemonic` (the register is not read), so the two cannot drift.
  | .movg t sz _ r => (VexOp.vexmovg t sz .x0 r).mnemonic
  | .movgld sz .. | .movgst sz .. => (VexOp.vexmovgld sz .x0 {}).mnemonic
  | .loadq h k .. | .storeq h k .. => (VexOp.vexloadq h k .x0 .x0 {}).mnemonic
  | .extr ps sz dst _ imm => (VexOp.vexextr ps sz dst .x0 imm).mnemonic
  | .insr sz _ _ src imm => (VexOp.vexinsr sz .x0 .x0 src imm).mnemonic
  -- Z3-C3 (D525): the move and the spelling, as the SDM names them (`vinsertf32x4`, `vextracti32x8`, `vshuff64x2`, …).
  | .ins128 sp .. | .ins128m sp .. => "vinsert" ++ sp.tag
  | .ext128 sp .. | .ext128m sp .. => "vextract" ++ sp.tag
  | .bcast128 sp .. => "vbroadcast" ++ sp.tag
  | .ins256 sp .. | .ins256m sp .. => "vinsert" ++ sp.tag
  | .ext256 sp .. | .ext256m sp .. => "vextract" ++ sp.tag
  | .bcast256 sp .. => "vbroadcast" ++ sp.tag
  | .shuf128 sp .. | .shuf128m sp .. => "vshuf" ++ sp.tag
  -- Z3-C1 (D526).
  | .dp k .. | .dpm k .. => k.mnemonic
  -- Z3-C2 (D527).
  | .permbw k .. | .permbwm k .. => k.mnemonic
  | .perm2 k t2 .. | .perm2m k t2 .. => (if t2 then "vpermt2" else "vpermi2") ++ k.tag
  -- Z3-C5 (D529).
  | .ternlog k .. | .ternlogm k .. => k.mnemonic
  -- Z3-C6 (D531).
  | .shd k left .. | .shdm k left .. => (if left then "vpshld" else "vpshrd") ++ k.tag
  -- Z3-C7 (D532).
  | .pmovdn k sat .. | .pmovdnm k sat .. => "vpmov" ++ sat.tag ++ k.tag
  -- Z3-C8 (D534).
  | .shiftvw op .. => match op with | .sll => "vpsllvw" | .srl => "vpsrlvw" | .sra => "vpsravw"
  | .prot k left .. | .protm k left .. => (if left then "vprol" else "vpror") ++ k.tag
  -- Z3-C11a (D536).
  | .mullq .. | .mullqm .. => "vpmullq"
  | .mshift .. | .mshiftm .. => "vpmultishiftqb"
  -- Z3-C11b (D537).
  | .gfaff .. | .gfaffm .. => "vgf2p8affineqb"
  -- Z3-C11c (D538).
  | .pconflict .. | .pconflictm .. => "vpconflictd"
  | .plzcnt .. | .plzcntm .. => "vplzcntd"
  -- Z3-C9 (D540).
  | .palignq .. | .palignqm .. => "valignq"
  -- Z3-C10a (D542).
  | .prndscale .. | .prndscalem .. => "vrndscalepd"
  | .prndscaleps .. | .prndscalepsm .. => "vrndscaleps"
  | .preduce dbl .. | .preducem dbl .. => if dbl then "vreducepd" else "vreduceps"
  | .prange dbl .. | .prangem dbl .. => if dbl then "vrangepd" else "vrangeps"
  | .pscalef dbl .. | .pscalefm dbl .. => if dbl then "vscalefpd" else "vscalefps"
  -- Z2-8 (D584).
  | .pgetexp dbl .. | .pgetexpm dbl .. => if dbl then "vgetexppd" else "vgetexpps"
  -- Z2-10 (D586).
  | .pminmax isMax dbl .. | .pminmaxm isMax dbl .. => (if isMax then "vmaxp" else "vminp") ++ (if dbl then "d" else "s")
  | .pgetmant dbl .. | .pgetmantm dbl .. => if dbl then "vgetmantpd" else "vgetmantps"
  -- Z3-C10b (D543).
  | .pbound14 false true .. => "vrcp14pd"
  | .pbound14 false false .. => "vrcp14ps"
  | .pbound14 true true .. => "vrsqrt14pd"
  | .pbound14 true false .. => "vrsqrt14ps"
  -- Z2-7 (D581).
  | .gather fp idxQ dataQ .. => vsibMnemonic false fp idxQ dataQ
  | .scatter fp idxQ dataQ .. => vsibMnemonic true fp idxQ dataQ

/-- Z2-2 (D569): the binary opmask operations (SDM Vol. 2A KANDW, KANDNW, KORW, KXORW, KXNORW, KADDW and their b/d/q
widths). `andn` negates the FIRST source (Intel's second operand, VEX.vvvv); `add` is the sum mod 2^n. -/
inductive KBin where
  | and | andn | or | xor | xnor | add
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z2-2 (D569): `kunpck`'s three widths, named by the instruction (`kunpckbw`, `kunpckwd`, `kunpckdq`), so no value of
the type is an instruction the SDM does not define. -/
inductive KUnpck where
  | bw | wd | dq
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z2-2 (D569): the width of one half of a `kunpck` (each source contributes its low half's worth of bits). -/
def KUnpck.half : KUnpck → Size
  | .bw => .b
  | .wd => .w
  | .dq => .d

/-- ⭐⭐ Z2-1 (D567): THE OPMASK FORMS, nested under one `Op` constructor (`Op.kop`) as `VexOp` is (D343), so `Op` grows by
one.  F1's moves (`kmov{b,w,d,q}`, SDM Vol. 2A KMOVW/KMOVB/KMOVQ/KMOVD) and, since Z2-2 (D569), the logic, the shifts, the
unpacks and the flag tests; `sz` is the width the mnemonic names.  A k
destination takes the source's low `sz` bits ZERO-EXTENDED to 64; a GPR destination is written at 32 bits for b/w/d (so
bits 63:32 clear) and at 64 for q; a store writes `sz`/8 bytes.  x86isa implements none of these (D566 §2): set BU on
silicon is the moves' referee, and set BV the others'. -/
inductive KOp where
  /-- `kmov k1, k2` (VEX 0F 90, ModRM.mod = 11). -/
  | mov (sz : Size) (dst src : KReg)
  /-- `kmov k1, m` (VEX 0F 90, a memory source). -/
  | ld (sz : Size) (dst : KReg) (ea : Ea)
  /-- `kmov m, k1` (VEX 0F 91). -/
  | st (sz : Size) (ea : Ea) (src : KReg)
  /-- `kmov k1, r32/r64` (VEX 0F 92): r64 for q, r32 otherwise. -/
  | fromGpr (sz : Size) (dst : KReg) (src : GPR)
  /-- `kmov r32/r64, k1` (VEX 0F 93): r64 for q, r32 otherwise. -/
  | toGpr (sz : Size) (dst : GPR) (src : KReg)
  /-- Z2-2 (D569): `kand/kandn/kor/kxor/kxnor/kadd k1, k2, k3` (Intel order: `dst`, `src1` = VEX.vvvv, `src2` = ModRM.rm). -/
  | bin (f : KBin) (sz : Size) (dst src1 src2 : KReg)
  /-- Z2-2 (D569): `knot k1, k2`. -/
  | not (sz : Size) (dst src : KReg)
  /-- Z2-2 (D569): `kshiftl k1, k2, imm8`. -/
  | shl (sz : Size) (dst src : KReg) (imm : BitVec 8)
  /-- Z2-2 (D569): `kshiftr k1, k2, imm8` (logical). -/
  | shr (sz : Size) (dst src : KReg) (imm : BitVec 8)
  /-- Z2-2 (D569): `kunpckbw/wd/dq k1, k2, k3`: the low half from `src2`, the high half from `src1`. -/
  | unpck (u : KUnpck) (dst src1 src2 : KReg)
  /-- Z2-2 (D569): `kortest k1, k2`: flags only. -/
  | ortest (sz : Size) (src1 src2 : KReg)
  /-- Z2-2 (D569): `ktest k1, k2`: flags only. -/
  | test (sz : Size) (src1 src2 : KReg)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z2-1 (D567): the `Operand`s of an opmask form: its address, for the memory forms; none for the register forms (a k
register is another file, and a GPR operand here is named by `GPR`, as `vmovmsk`'s is). -/
def KOp.operands : KOp → List Operand
  | .ld _ _ ea | .st _ ea _ => [.mem ea]
  | .mov .. | .fromGpr .. | .toGpr .. => []
  | .bin .. | .not .. | .shl .. | .shr .. | .unpck .. | .ortest .. | .test .. => []

/-- Z2-1 (D567): does an operand carry a `lock`?  Only a memory form has one to carry (`lockable` refuses it: #UD). -/
def KOp.anyLocked : KOp → Bool
  | .ld _ _ ea | .st _ ea _ => ea.lock
  | .mov .. | .fromGpr .. | .toGpr .. => false
  | .bin .. | .not .. | .shl .. | .shr .. | .unpck .. | .ortest .. | .test .. => false

/-- Z2-2 (D569): the width letter an opmask mnemonic ends in. -/
def KOp.szSuffix : Size → String
  | .b => "b" | .w => "w" | .d => "d" | .q => "q"

/-- Z2-1 (D567): the mnemonic, by width. -/
def KOp.mnemonic : KOp → String
  | .mov sz .. | .ld sz .. | .st sz .. | .fromGpr sz .. | .toGpr sz .. => "kmov" ++ KOp.szSuffix sz
  | .bin f sz .. =>
      (match f with
       | .and => "kand" | .andn => "kandn" | .or => "kor" | .xor => "kxor" | .xnor => "kxnor" | .add => "kadd")
        ++ KOp.szSuffix sz
  | .not sz .. => "knot" ++ KOp.szSuffix sz
  | .shl sz .. => "kshiftl" ++ KOp.szSuffix sz
  | .shr sz .. => "kshiftr" ++ KOp.szSuffix sz
  | .unpck u .. => match u with | .bw => "kunpckbw" | .wd => "kunpckwd" | .dq => "kunpckdq"
  | .ortest sz .. => "kortest" ++ KOp.szSuffix sz
  | .test sz .. => "ktest" ++ KOp.szSuffix sz

/-- D642 (row 309, Stage 3a): floating-point memory operand width for `fld`/`fstp`. -/
inductive X87FpSize where
  | f32 | f64 | f80
  deriving DecidableEq, Repr, Inhabited, BEq

/-- D642 (row 309, Stage 3a): integer memory operand width for `fild`. -/
inductive X87IntSize where
  | i16 | i32 | i64
  deriving DecidableEq, Repr, Inhabited, BEq

/-- D642 (row 309, Stage 3a): the seven x87 constant-load forms. -/
inductive X87Const where
  | one | zero | pi | l2t | l2e | lg2 | ln2
  deriving DecidableEq, Repr, Inhabited, BEq

/-- D642 (row 309, Stage 3a): the eight condition codes of `fcmovCC` (SDM Vol. 2A FCMOVcc). -/
inductive X87Cc where
  | b | e | be | u | nb | ne | nbe | nu
  deriving DecidableEq, Repr, Inhabited, BEq

def X87Cc.name : X87Cc → String
  | .b => "b" | .e => "e" | .be => "be" | .u => "u"
  | .nb => "nb" | .ne => "ne" | .nbe => "nbe" | .nu => "nu"

/-- ⭐⭐ D642/D643 (row 309, Stages 3a & 3b): THE x87 X1 + X2 FORMS (moves, integer loads, constants,
exchanges, sign ops, conditional moves, and control-word/status-word/environment/examine/wait forms),
nested under one `Op` constructor (`Op.x87`) and stepped by `X87Op.stepX87` in `X86/X87Op.lean`. -/
inductive X87Op where
  -- X1 (D642)
  | fldSt (i : Fin 8)
  | fldMem (sz : X87FpSize) (ea : Ea)
  | fstpSt (i : Fin 8)
  | fstpMem80 (ea : Ea)
  | fild (sz : X87IntSize) (ea : Ea)
  | fldConst (c : X87Const)
  | fxch (i : Fin 8)
  | fcmov (cc : X87Cc) (i : Fin 8)
  | fabs
  | fchs
  -- X2 (D643)
  | fldcw (ea : Ea)
  | fnstcw (ea : Ea)
  | fnstswAx
  | fnstswMem (ea : Ea)
  | fxam
  | fnstenv (ea : Ea)
  | fldenv (ea : Ea)
  | fwait
  | fnclex
  | fninit
  deriving DecidableEq, Repr, Inhabited, BEq

def X87Op.operands : X87Op → List Operand
  | .fldMem _ ea | .fstpMem80 ea | .fild _ ea
  | .fldcw ea | .fnstcw ea | .fnstswMem ea | .fnstenv ea | .fldenv ea => [.mem ea]
  | .fldSt _ | .fstpSt _ | .fldConst _ | .fxch _ | .fcmov _ _ | .fabs | .fchs
  | .fnstswAx | .fxam | .fwait | .fnclex | .fninit => []

def X87Op.anyLocked : X87Op → Bool
  | .fldMem _ ea | .fstpMem80 ea | .fild _ ea
  | .fldcw ea | .fnstcw ea | .fnstswMem ea | .fnstenv ea | .fldenv ea => ea.lock
  | .fldSt _ | .fstpSt _ | .fldConst _ | .fxch _ | .fcmov _ _ | .fabs | .fchs
  | .fnstswAx | .fxam | .fwait | .fnclex | .fninit => false

def X87Op.writesMem : X87Op → Bool
  | .fstpMem80 _ | .fnstcw _ | .fnstswMem _ | .fnstenv _ => true
  | _ => false

/-- D643: true iff this x87 form checks for pending unmasked exceptions before executing
(SDM 325462-093US Vol. 1 §8.6 p. 8-31; Vol. 2A/2D per-form pages). The five `fn*` forms
(`fnstcw`, `fnstsw`, `fnstenv`, `fnclex`, `fninit`) never wait; all X1 forms plus `wait`,
`fxam`, `fldcw`, and `fldenv` wait on pre-existing pending unmasked exceptions. -/
def X87Op.isWaiting : X87Op → Bool
  | .fnstcw _ | .fnstswAx | .fnstswMem _ | .fnstenv _ | .fnclex | .fninit => false
  | _ => true

def X87Op.mnemonic : X87Op → String
  | .fldSt _ => "fld"
  | .fldMem .f32 _ => "flds"
  | .fldMem .f64 _ => "fldl"
  | .fldMem .f80 _ => "fldt"
  | .fstpSt _ => "fstp"
  | .fstpMem80 _ => "fstpt"
  | .fild .i16 _ => "filds"
  | .fild .i32 _ => "fildl"
  | .fild .i64 _ => "fildll"
  | .fldConst .one => "fld1"
  | .fldConst .zero => "fldz"
  | .fldConst .pi => "fldpi"
  | .fldConst .l2t => "fldl2t"
  | .fldConst .l2e => "fldl2e"
  | .fldConst .lg2 => "fldlg2"
  | .fldConst .ln2 => "fldln2"
  | .fxch _ => "fxch"
  | .fcmov cc _ => "fcmov" ++ cc.name
  | .fabs => "fabs"
  | .fchs => "fchs"
  | .fldcw _ => "fldcw"
  | .fnstcw _ => "fnstcw"
  | .fnstswAx | .fnstswMem _ => "fnstsw"
  | .fxam => "fxam"
  | .fnstenv _ => "fnstenv"
  | .fldenv _ => "fldenv"
  | .fwait => "wait"
  | .fnclex => "fnclex"
  | .fninit => "fninit"

/-- ⭐ Z2-4a (D573): the predicate of a compare into a mask. The first eight are imm8[2:0] of VPCMP[U]{B,W,D,Q} (SDM Vol. 2C,
VPCMPB/VPCMPUB: 0 EQ, 1 LT, 2 LE, 3 FALSE, 4 NEQ, 5 NLT, 6 NLE, 7 TRUE). `gt` is the named VPCMPGT{B,W,D,Q}: another opcode,
the same function as signed NLE, spelled `gt`. VPCMPEQ{B,W,D,Q} is `eq` signed, spelled the same as VPCMP{B,W,D,Q} at 0. -/
inductive CmpPred where
  | eq | lt | le | fls | neq | nlt | nle | tru | gt
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z2-4a (D573): the predicate as objdump spells it inside the mnemonic. -/
def CmpPred.name : CmpPred → String
  | .eq => "eq" | .lt => "lt" | .le => "le" | .fls => "false" | .neq => "neq" | .nlt => "nlt" | .nle => "nle"
  | .tru => "true" | .gt => "gt"

/-- ⭐⭐ Z2-4a (D573), Z2-9 (D585), Z2-11 (D588): THE RESULTS INTO A MASK (F2's families, the bit shuffle and the FP classes), nested under one `Op`
constructor (`Op.kcmp`) as `KOp` is. Element j (`w` bits) of the sources gives bit j of the k destination, for j < len/w; every bit at and above is
zero (SDM `DEST[MAX_KL-1:KL] ← 0`). Intel order: `dst`, `src1` (EVEX.vvvv), `src2` (ModRM.rm, or memory). x86isa
implements none of these (D481 §1): sets BX, CE and CG on silicon are the referee. -/
inductive KCmp where
  /-- `vpcmp[u]{b,w,d,q} k1, src1, src2` and the named `vpcmpeq*`/`vpcmpgt*`: `u` reads the elements unsigned. -/
  | pcmp (p : CmpPred) (u : Bool) (ew : Size) (len : EvexLen) (dst : KReg) (src1 src2 : ZReg)
  /-- The same with a memory second source (len/8 bytes). -/
  | pcmpm (p : CmpPred) (u : Bool) (ew : Size) (len : EvexLen) (dst : KReg) (src1 : ZReg) (ea : Ea)
  /-- `vptestm{b,w,d,q}` (`n` false: SRC1[j] AND SRC2[j] is nonzero) and `vptestnm{b,w,d,q}` (`n`: it is zero). -/
  | ptestm (n : Bool) (ew : Size) (len : EvexLen) (dst : KReg) (src1 src2 : ZReg)
  /-- The same with a memory second source (len/8 bytes). -/
  | ptestmm (n : Bool) (ew : Size) (len : EvexLen) (dst : KReg) (src1 : ZReg) (ea : Ea)
  /-- `vpmov{b,w,d,q}2m k1, src`: element j's sign bit. Register source only (the SDM defines no memory form), and the
  form takes no write mask. -/
  | pmov2m (ew : Size) (len : EvexLen) (dst : KReg) (src : ZReg)
  /-- ⭐ Z2-9 (D585): `vcmpp{s,d} k1, src1, src2, imm8`: predicate `p` (imm8[4:0], the VEX rows' 32) on each binary64 (`dbl`)
  or binary32 element; MXCSR's flags are the OR over every element of the length. `sae` (EVEX.b, at EVEX.512 only) writes
  no flag and takes no #XM. A write mask halts, not modelled (`stepKCmp`). -/
  | fcmp (dbl : Bool) (p : BitVec 5) (sae : Bool) (len : EvexLen) (dst : KReg) (src1 src2 : ZReg)
  /-- Z2-9 (D585): the same with a memory second source (len/8 bytes, no alignment rule); EVEX.b there is a broadcast. -/
  | fcmpm (dbl : Bool) (p : BitVec 5) (len : EvexLen) (dst : KReg) (src1 : ZReg) (ea : Ea)
  /-- ⭐ Z2-11 (D588): `vpshufbitqmb k1, src1, src2`: bit 8i + j is the bit of src1's quadword i that the low six bits of byte j of
  src2's quadword i name. One bit for each BYTE of the length; MXCSR is not read. -/
  | pshufbitqmb (len : EvexLen) (dst : KReg) (src1 src2 : ZReg)
  /-- Z2-11 (D588): the same with a memory second source (len/8 bytes). -/
  | pshufbitqmbm (len : EvexLen) (dst : KReg) (src1 : ZReg) (ea : Ea)
  /-- ⭐ Z2-11 (D588): `vfpclassp{s,d} k1, src, imm8`: bit j is the OR of element j's classes that imm8 names (`fpClassHolds`). It
  reads MXCSR.DAZ, writes no flag and raises no exception. -/
  | fpclass (dbl : Bool) (imm : BitVec 8) (len : EvexLen) (dst : KReg) (src : ZReg)
  /-- Z2-11 (D588): the same with a memory source (len/8 bytes); EVEX.b there is a broadcast, not modelled. -/
  | fpclassm (dbl : Bool) (imm : BitVec 8) (len : EvexLen) (dst : KReg) (ea : Ea)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z2-4a (D573): the `Operand`s of a compare into a mask: its address, for the memory forms. -/
def KCmp.operands : KCmp → List Operand
  | .pcmpm _ _ _ _ _ _ ea | .ptestmm _ _ _ _ _ ea | .fcmpm _ _ _ _ _ ea => [.mem ea]
  | .pshufbitqmbm _ _ _ ea | .fpclassm _ _ _ _ ea => [.mem ea]
  | .pcmp .. | .ptestm .. | .pmov2m .. | .fcmp .. | .pshufbitqmb .. | .fpclass .. => []

/-- Z2-4a (D573): does an operand carry a `lock`? Only a memory form has one to carry. -/
def KCmp.anyLocked : KCmp → Bool
  | .pcmpm _ _ _ _ _ _ ea | .ptestmm _ _ _ _ _ ea | .fcmpm _ _ _ _ _ ea => ea.lock
  | .pshufbitqmbm _ _ _ ea | .fpclassm _ _ _ _ ea => ea.lock
  | .pcmp .. | .ptestm .. | .pmov2m .. | .fcmp .. | .pshufbitqmb .. | .fpclass .. => false

/-- Z2-4a (D573): the mnemonic, as objdump spells it (`vpcmpltub`, `vpcmpgtw`, `vptestnmd`, `vpmovb2m`, `vcmpnlt_uqpd`). -/
def KCmp.mnemonic : KCmp → String
  | .pcmp p u ew .. | .pcmpm p u ew .. => "vpcmp" ++ p.name ++ (if u then "u" else "") ++ KOp.szSuffix ew
  | .ptestm n ew .. | .ptestmm n ew .. => (if n then "vptestnm" else "vptestm") ++ KOp.szSuffix ew
  | .pmov2m ew .. => "vpmov" ++ KOp.szSuffix ew ++ "2m"
  | .fcmp dbl p .. | .fcmpm dbl p .. => "vcmp" ++ cmpWord p ++ (if dbl then "pd" else "ps")
  | .pshufbitqmb .. | .pshufbitqmbm .. => "vpshufbitqmb"
  | .fpclass dbl .. | .fpclassm dbl .. => if dbl then "vfpclasspd" else "vfpclassps"

/-- ⭐ Z2-5a (D574): the six blends selected by a mask. `b`, `w`, `d`, `q` are VPBLENDM{B,W,D,Q} (opcodes 66 and 64); `ps`
and `pd` are VBLENDMPS and VBLENDMPD (opcode 65), which copy their elements bit for bit and raise no exception, so they
are `d` and `q` under another spelling. The spelling is what the census joins on (`CmpPred.gt`'s reason, D573 §6). -/
inductive BlendM where
  | b | w | d | q | ps | pd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z2-5a (D574): the element width a blend's mask bit selects. -/
def BlendM.ew : BlendM → Size
  | .b => .b | .w => .w | .d => .d | .q => .q | .ps => .d | .pd => .q

/-- Z2-5a (D574): the mnemonic, as objdump spells it. -/
def BlendM.mnemonic : BlendM → String
  | .b => "vpblendmb" | .w => "vpblendmw" | .d => "vpblendmd" | .q => "vpblendmq" | .ps => "vblendmps"
  | .pd => "vblendmpd"

/-- ⭐ Z2-13 (D593): the four compressions modelled. `d` and `q` are VPCOMPRESSD and VPCOMPRESSQ (opcode 8B), `ps` and `pd` VCOMPRESSPS and
VCOMPRESSPD (opcode 8A), the same bits under another spelling. The byte and word forms (AVX512_VBMI2) have no demand and no kind here. -/
inductive PackM where
  | d | q | ps | pd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z2-13 (D593): the element width, in bits. -/
def PackM.bits : PackM → Nat
  | .d | .ps => 32
  | .q | .pd => 64

/-- Z2-13 (D593): the mnemonic, as objdump spells it. -/
def PackM.mnemonic : PackM → String
  | .d => "vpcompressd" | .q => "vpcompressq" | .ps => "vcompressps" | .pd => "vcompresspd"

/-- ⭐⭐ Z2-5a (D574): A BLEND SELECTED BY A MASK (F5) AND A MASK INTO A VECTOR (F7), nested under one `Op` constructor
(`Op.ksel`) as `KOp` and `KCmp` are. Intel order: `dst`, `src1` (EVEX.vvvv), `src2` (ModRM.rm, or memory); the F7 forms'
source is a k register. Every write is through `setZmmEvex`, so bits 511:len of `dst` are zero. x86isa implements none
of these (D481 §1): set BY on silicon is the referee. -/
inductive KSel where
  /-- `vpblendm{b,w,d,q}` and `vblendmp{s,d}` `dst {k}{z}, src1, src2`: element j is SRC2's where bit j of the write mask
  is set (every element when there is none), else SRC1's, or zero under `{z}`. -/
  | blendm (k : BlendM) (len : EvexLen) (dst src1 src2 : ZReg)
  /-- The same with a memory second source (len/8 bytes). -/
  | blendmm (k : BlendM) (len : EvexLen) (dst src1 : ZReg) (ea : Ea)
  /-- `vpmovm2{b,w,d,q} dst, k`: element j is all ones where bit j of `src` is set, else zero. The form takes no write
  mask. -/
  | pmovm2 (ew : Size) (len : EvexLen) (dst : ZReg) (src : KReg)
  /-- `vpbroadcastmw2d` (`q` false: `src[15:0]` zero-extended into every doubleword) and `vpbroadcastmb2q` (`q`:
  `src[7:0]` zero-extended into every quadword). The form takes no write mask. -/
  | pbcstm (q : Bool) (len : EvexLen) (dst : ZReg) (src : KReg)
  /-- ⭐ Z2-13 (D593): `vpcompress{d,q}` and `vcompressp{s,d}` `dst {k}{z}, src`: the elements of `src` the write mask selects, packed to the
  bottom in order; above them `dst`'s own, or zero under `{z}`. With no write mask it copies. A register destination only. -/
  | compress (k : PackM) (len : EvexLen) (dst src : ZReg)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z2-5a (D574): the `Operand`s of a select: its address, for the memory form. -/
def KSel.operands : KSel → List Operand
  | .blendmm _ _ _ _ ea => [.mem ea]
  | .blendm .. | .pmovm2 .. | .pbcstm .. | .compress .. => []

/-- Z2-5a (D574): does an operand carry a `lock`? Only the memory form has one to carry. -/
def KSel.anyLocked : KSel → Bool
  | .blendmm _ _ _ _ ea => ea.lock
  | .blendm .. | .pmovm2 .. | .pbcstm .. | .compress .. => false

/-- Z2-5a (D574): the mnemonic, as objdump spells it (`vpblendmb`, `vblendmpd`, `vpmovm2d`, `vpbroadcastmw2d`). -/
def KSel.mnemonic : KSel → String
  | .blendm k .. | .blendmm k .. => k.mnemonic
  | .pmovm2 ew .. => "vpmovm2" ++ KOp.szSuffix ew
  | .pbcstm q .. => if q then "vpbroadcastmb2q" else "vpbroadcastmw2d"
  | .compress k .. => k.mnemonic

/-- ⭐ Z2-12 (D589): what EVEX.b means beside a write mask: `.bcst` the `{1toN}` broadcast of a memory form (`Op.evexb`), `.er rc` a register
form's embedded rounding (`Op.evexr`), `.sae` its suppress-all-exceptions (`Op.evexs`). -/
inductive EvexMod where
  | bcst | er (rc : BitVec 2) | sae
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ⭐⭐ Z2-13 (D592): AN EMBEDDED BROADCAST (`{1toN}`, EVEX.b on the memory source) in a result into a mask or in a select: the same form under
the same write mask, whose second source is the ONE element at the address in every element. -/
inductive KBcst where
  | cmp (wm : KReg) (c : KCmp)
  | sel (wm : KReg) (z : Bool) (c : KSel)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Z2-13 (D592): the operands are the form's own. -/
def KBcst.operands : KBcst → List Operand
  | .cmp _ c => c.operands
  | .sel _ _ c => c.operands

def KBcst.anyLocked : KBcst → Bool
  | .cmp _ c => c.anyLocked
  | .sel _ _ c => c.anyLocked

/-- Z2-13 (D592): the mnemonic is the form's own: objdump writes the broadcast in the operand. -/
def KBcst.mnemonic : KBcst → String
  | .cmp _ c => c.mnemonic
  | .sel _ _ c => c.mnemonic

/-- The P0 roster: TWENTY mnemonics, in the plan v1 §5 order.
`mov add sub and or xor cmp test shl shr lea inc dec neg not push pop jmp jcc call`. -/
inductive Op where
  | mov   (sz : Size) (dst src : Operand)
  | bin   (k : BinKind) (sz : Size) (dst src : Operand)
  | un    (k : UnKind) (sz : Size) (dst : Operand)
  | shift (k : ShiftKind) (sz : Size) (dst : Operand) (amt : ShiftAmt)
  | lea   (sz : Size) (dst : GPR) (ea : Ea)
  | push  (sz : Size) (src : Operand)
  | pop   (sz : Size) (dst : Operand)
  | jmp   (t : JmpTarget)
  | jcc   (c : Cc) (d : Val)
  /-- P1 BATCH 5: JRCXZ / JECXZ (SDM Vol. 2A, JCC).  The one branch whose
  condition is a REGISTER rather than a flag, and the only conditional jump with
  no rel32 encoding at all — `E3 cb`, rel8 only.

  `addr32` selects the operand the address-size prefix `0x67` selects: with it
  the instruction tests **ECX**, the low 32 bits, and is spelled `jecxz`;
  without it it tests the whole of **RCX** and is spelled `jrcxz`.  One
  constructor rather than two because they are one instruction with a prefix —
  which is what every other form in this AST already assumes about prefixes
  (the header: "prefixes are resolved"). -/
  | jcxz  (addr32 : Bool) (d : Val)
  /-- P1 BATCH 8: ROL/ROR/RCL/RCR (SDM Vol. 2A). -/
  | rot   (k : RotKind) (sz : Size) (dst : Operand) (amt : ShiftAmt)
  /-- P1 BATCH 9: BT/BTS/BTR/BTC.  `off` is an immediate or a register; the
  MEMORY-destination-with-REGISTER-offset shape was originally declined (D23) and
  was later modelled as signed bit-string addressing in D331 (`X86/Semantics.lean`). -/
  | bit   (k : BitKind) (sz : Size) (dst : Operand) (off : Operand)
  /-- P1 BATCH 6: SETcc (SDM Vol. 2A, SETcc).  Writes ONE BYTE — 1 or 0 — to an
  8-bit destination, register or memory.  "Flags Affected: None." -/
  | setcc (c : Cc) (dst : Operand)
  /-- P1 BATCH 6: CMOVcc (SDM Vol. 2A, CMOVcc).  The destination is always a
  REGISTER (`cmovcc r, r/m`); there is no memory-destination form.

  ⚠️ THE DESTINATION IS WRITTEN WHETHER OR NOT THE CONDITION HOLDS, and at width
  `d` that is observable rather than academic: a 32-bit write zero-extends (SDM
  Vol. 1 §3.4.1.1), so `cmovel %ecx, %eax` CLEARS the upper half of RAX even
  when ZF is clear and no data moves.  A model that skipped the write on a false
  condition is correct at w and q and wrong at d — this batch's planted hard
  half. -/
  | cmov  (c : Cc) (sz : Size) (dst : GPR) (src : Operand)
  | call  (t : JmpTarget)
  /-- P1 BATCH 10: MOVZX / MOVSX / MOVSXD (SDM Vol. 2A).  ⚠️ THE FIRST FORM IN
  THIS AST WITH TWO WIDTHS: the source is read at `ssz` and the destination is
  written at `dsz`, and `dsz` is what decides whether the write zero-extends
  (`.d`), preserves (`.w`), or replaces (`.q`) — SDM Vol. 1 §3.4.1.1.  Every
  other form here reads and writes at ONE width, and a model that kept one
  `Size` for both would be forced to guess which one this instruction means.

  The destination is always a REGISTER; there is no memory-destination form.
  `movslq` (Intel MOVSXD, opcode `63 /r`) is `.sign .q .d` — a different opcode
  from MOVSX but the same rule, so it is the same constructor. -/
  | movx  (k : MovxKind) (dsz ssz : Size) (dst : GPR) (src : Operand)
  /-- P1 BATCH 10: CBW/CWDE/CDQE and CWD/CDQ/CQO.  No operands: see
  `CextKind`. -/
  | cext  (k : CextKind)
  /-- P1 BATCH 10: XCHG (SDM Vol. 2A).  ⚠️ THE FIRST FORM THAT WRITES BOTH OF
  ITS OPERANDS, and at width `.d` that is observable in both of them at once:
  each write zero-extends, so `xchg %eax, %eax` — which the assembler must
  encode as `87 c0` because `90` is NOP — CLEARS the upper half of RAX while
  moving no data.

  ⛔ A MEMORY OPERAND WAS ORIGINALLY DECLINED in P1 (D25) for its implicit LOCK,
  and was un-declined in P2 batch 23 (D76): `step` executes `xchg` at memory and
  records its architectural atomicity (`Op.lockable`, `TRUSTBASE.md`). -/
  | xchg  (sz : Size) (a b : Operand)
  /-- P1 BATCH 10: BSWAP (SDM Vol. 2A).  ⛔ Widths `.b` and `.w` are DECLINED:
  "BSWAP ... with a 16-bit operand size ... is undefined" — the SDM does not say
  what the machine does, so neither does this model.  See D25. -/
  | bswap (sz : Size) (dst : GPR)
  /-- P1 BATCH 10: LOOP / LOOPE / LOOPNE (SDM Vol. 2A).  ⚠️ THE COUNTER IS
  DECREMENTED FIRST AND THE TEST IS ON THE DECREMENTED VALUE, and the write-back
  happens on BOTH paths — a `loop` that falls through has still decremented.
  A model that tested the OLD counter is wrong on exactly the pre-states where
  it holds 1 (fall through, not branch) and 0 (branch, not fall through).

  `addr32` selects the counter the address-size prefix `0x67` selects, exactly as
  it does for `jcxz`: with it the counter is **ECX** and the decrement is written
  back at 32 bits, which ZERO-EXTENDS and clears RCX's upper half (SDM Vol. 1
  §3.4.1.1); without it the counter is the whole of RCX.  "Flags Affected: None"
  — the counter moves, the flags do not, and ZF is an INPUT to two of the three.

  rel8 only: `E0`/`E1`/`E2 cb` have no rel32 encoding, the same gap `jcxz` has. -/
  | loop  (k : LoopKind) (addr32 : Bool) (d : Val)
  /-- P1 BATCH 10: CLC/STC/CMC/CLD/STD.  See `FlagOp`. -/
  | flagop (k : FlagOp)
  /-- ⭐ T1 of system mode (D636): PUSHFQ/POPFQ/CLI/STI.  See `SysFlagOp`. -/
  | sysflag (k : SysFlagOp)
  /-- ⭐ T2 of system mode (D637): RDTSC/RDTSCP/CPUID/XGETBV/RDRAND/RDSEED, whose results are draws.  See `EnvKind`. -/
  | env (k : EnvKind)
  /-- P1 BATCH 12: NOP (SDM Vol. 2A).  The operand is `some` for the multi-byte
  form `0F 1F /0`, which carries a ModR/M byte purely to be long — and which the
  SDM says "does not alter the content of a register and does not issue a memory
  operation".  It is carried in the AST rather than discarded because the
  DECODER produced it and a model that threw it away could not round-trip an
  encoding; nothing in `step` reads it. -/
  | nop   (dst : Option Operand)
  /-- V8a (D347): ENDBR64 (SDM Vol. 2A p. 3-288, `F3 0F 1E FA`): "This opcode is a NOP when CET indirect
  branch tracking is not enabled, on processors that do not support CET, and outside 64-bit mode."  Its one
  effect with IBT enabled is on the CET tracker MSRs, which this model does not carry, so on the state it does
  carry it is `nop`'s semantics.  Its own constructor so that it prints and encodes as itself. -/
  | endbr64
  /-- P1 BATCH 12: UD2 (SDM Vol. 2A): "Generates an invalid opcode exception."
  The one form in the roster so far whose whole meaning is a fault. -/
  | ud2
  /-- T0 of system mode (D635): INT3 (`CC`, SDM Vol. 2A, INT n/INTO/INT3/INT1): a TRAP. #BP is delivered with RIP
  past the instruction, so `step` moves RIP by the length before it halts, where `ud2` does not. -/
  | int3
  /-- T0 of system mode (D635): UD1 (`0F B9 /r`, SDM Vol. 2B, UD): "Raises an invalid opcode exception in all
  operating modes." A FAULT, as `ud2` is. The ModR/M operand sets the length and is never read, so a memory form
  at an address nothing maps still raises #UD and nothing else. -/
  | ud1   (src : Operand)
  /-- P1 BATCH 12: RET near, no immediate (`C3`).  Pops RIP.  The far return and
  the `RET imm16` form are NOT here — x86isa implements only the far return with
  immediate (`0xCA`), which is the complement of what this models. -/
  | ret
  /-- P1 BATCH 12: LEAVE (`C9`) — exactly `mov rsp, rbp` then `pop rbp`
  (SDM Vol. 2A, LEAVE). -/
  | leave
  /-- P1 BATCH 13: SARX / SHLX / SHRX (SDM Vol. 2A, "SARX/SHLX/SHRX — Shift
  Without Affecting Flags").  The SHIFT KIND is reused from `ShiftKind` because
  the value computed is the same function of the same three inputs; what is
  different is everything AROUND it.

  ⭐ THREE OPERANDS, AND NONE OF THEM IS THE OTHERS' — this is the first form in
  this AST that reads a source and writes a DIFFERENT destination while taking
  its count from a THIRD place.  `.shift` is a read-modify-write on one operand
  with the count in CL or an immediate; here `dst` is written, `src` is read,
  and `cnt` is any GPR.  A model that reused `.shift`'s shape would have had to
  pretend the destination and the source were the same register.

  ⛔ AND THE FLAGS ARE THE WHOLE POINT: "Flags Affected: None."  `.shift` at a
  non-zero masked count writes six flags and draws three oracle bits; this form
  writes none and draws none, at every count.  That is why it is a separate
  constructor and not a `Bool` on `.shift`: the two share a result and share
  nothing else.

  ⛔ Widths `.b` and `.w` HAVE NO ENCODING — VEX.W selects 32 or 64 bits and
  there is no 8- or 16-bit form — so `step` declines them rather than answering
  for bytes the machine cannot be asked about. -/
  | shiftx (k : ShiftKind) (sz : Size) (dst : GPR) (src : Operand) (cnt : GPR)
  /-- P1 BATCH 13: MOVBE (SDM Vol. 2A, MOVBE) — "Move Data After Swapping
  Bytes".  A load or a store that byte-reverses on the way through.

  ⛔ EXACTLY ONE OPERAND IS MEMORY, and that is an encoding fact rather than a
  convention: both encodings (`0F 38 F0 /r` and `0F 38 F1 /r`) take a ModR/M
  with a memory r/m, and `movbe r, r` does not exist.  `step` declines the
  register-to-register and immediate shapes instead of silently giving them the
  meaning of a byte-reversing `mov`.

  ⛔ Width `.b` has no encoding either — the byte form would be a no-op and
  Intel does not define one.  Widths w/l/q are the roster's `lqw`. -/
  | movbe (sz : Size) (dst src : Operand)
  /-- P1 BATCH 14: POPCNT / LZCNT / TZCNT / BSF / BSR / BLSI — see
  `BitCntKind`.  The destination is always a REGISTER (`r, r/m`); there is no
  memory-destination form for any of the six.

  ⛔ WIDTHS.  `.b` has no encoding for any of them.  `blsi` is VEX-encoded and
  VEX.W selects 32 or 64 only, so `.w` has no encoding for it either — the
  roster files it `lq` where the other five are `lqw`.  `step` declines what has
  no encoding rather than answering for it. -/
  | bitcnt (k : BitCntKind) (sz : Size) (dst : GPR) (src : Operand)
  /-- P1 BATCH 15: MOVS / STOS / LODS / CMPS / SCAS — see `StringOp`.  No
  operand field: the addresses are RSI and RDI and the accumulator is RAX, all
  by opcode.  All five exist at all four widths.

  ⚠️ THE POINTER UPDATE IS ALWAYS A FULL 64-BIT WRITE, whatever the operand
  width.  `movsb` advances the whole of RSI by one; it does not write RSI's low
  byte.  A model that routed the update through the ordinary width rule would
  be right at `.q`, right at `.d` by accident of zero-extension, and wrong at
  `.b` and `.w` — the two widths where `setReg` MERGES. -/
  | strop (k : StringOp) (sz : Size)
  /-- P1 BATCH 16: a string operation under a REPEAT PREFIX — see `RepPrefix`.

  ⭐ A SEPARATE CONSTRUCTOR RATHER THAN AN `Option RepPrefix` FIELD ON `.strop`.
  The field would have been the smaller diff and the worse one: it would have
  touched all twenty batch-15 vectors, every characterization lemma and both
  memory-destination gates, so a batch whose semantics reuse batch 15's
  UNCHANGED would have rewritten every line that mentions it.  Additive instead,
  for the reason batch 15 widened its window additively — nothing that already
  passed can be perturbed by a form that did not exist.

  The ITERATION is shared for real, not copied: `stringIter` is batch 15's body
  with the RIP write lifted out, and both constructors call it. -/
  | repstrop (r : RepPrefix) (k : StringOp) (sz : Size)
  /-- P1 BATCH 17: MUL / IMUL / DIV / IDIV in their ONE-OPERAND form — see
  `MulDivKind`.  All four exist at all four widths, and the destination is the
  `RDX:RAX` pair (`AH:AL` at `.b`) rather than anything the operand names.

  ⛔ THE TWO DIVISIONS FAULT ON THEIR OPERANDS.  `ud2` (batch 12) is the only
  other form in this model whose meaning is a fault, and its fault is a property
  of the OPCODE; these are the first whose refusal is a property of the VALUES,
  so the same instruction at the same width refuses in one pre-state and
  computes in the next.  Measured over the harness's own eighty-two pre-states
  before this constructor existed: `div` and `idiv` refuse in 51%–84% of them,
  depending on width and signedness, and both refusal causes — a zero divisor
  and a quotient too wide — are reached at every width. -/
  | muldiv (k : MulDivKind) (sz : Size) (src : Operand)
  /-- P1 BATCH 17: IMUL's TWO- and THREE-operand forms, which write a single
  register and no pair.

  ⭐ ONE CONSTRUCTOR, KEYED BY `imm`.  `imul r, r/m` is `dst := dst * src` and
  `imul $imm, r/m, r` is `dst := src * imm`: the destination, the width rule and
  the whole flag rule are identical, and the two differ in WHICH PAIR is
  multiplied — one expression.  `none` is the two-operand form.

  ⚠️ This is the opposite call from batch 16's, and deliberately so.  There a
  field on `.strop` would have touched twenty existing vectors and every lemma
  about them, so the batch added a constructor; here nothing exists yet to
  perturb, and a second constructor would have duplicated the CF/OF rule — the
  one part of IMUL a reader is likely to get wrong.

  ⛔ NO 8-BIT FORM EXISTS for either shape: `0F AF`, `6B` and `69` all take a
  16-, 32- or 64-bit operand, and the byte-wide multiply is the one-operand
  `F6 /5` above.  `imulrEncodable` is the table, and `step` declines `.b`. -/
  | imulr (sz : Size) (dst : GPR) (src : Operand) (imm : Option Val)
  /-- D330 (W1b): ADCX and ADOX (SDM Vol. 2A, ADCX and ADOX) — an add with carry
  that reads and writes ONE flag and leaves every other flag alone.  `ofChain =
  false` is ADCX, whose carry is CF; `true` is ADOX, whose carry is OF.

  ⭐ ONE CONSTRUCTOR, KEYED BY THE FLAG, because the two differ in exactly one
  thing — which flag is the carry — and the sum, the width rule and the operand
  shapes are identical.  It is NOT `.bin .adc`: ADC writes all six arithmetic
  flags, and these write one, which is the whole reason the instructions exist
  (two independent carry chains interleaved in one multiply loop).

  ⛔ THE DESTINATION IS A REGISTER BY THE ENCODING (`66/F3 0F 38 F6 /r` is
  `r, r/m`), and only widths `.d` and `.q` exist: there is no 8- or 16-bit form,
  so `step` declines them. -/
  | adx (ofChain : Bool) (sz : Size) (dst : GPR) (src : Operand)
  /-- D330 (W1b): MULX (SDM Vol. 2B, MULX) — the unsigned multiply of RDX (EDX
  at `.d`) by `src`, the high half to `hi` (ModRM.reg) and the low half to `lo`
  (VEX.vvvv).  "Flags Affected: None."

  ⚠️ BOTH DESTINATIONS ARE NAMED BY THE INSTRUCTION, unlike `.muldiv .mul`'s
  fixed RDX:RAX pair, and they may be the SAME register.  The SDM's operation
  writes DEST2 (low) and then DEST1 (high), and says that when the two are the
  same register the high half is the result; `step` writes them in that order.

  ⛔ Widths `.b` and `.w` have no encoding (VEX.W selects 32 or 64), so `step`
  declines them, as it does for `.shiftx`. -/
  | mulx (sz : Size) (hi lo : GPR) (src : Operand)
  /-- D334 (W1c): ANDN (SDM Vol. 2A, ANDN) — `dst := (NOT src1) AND src2`, `src1`
  the VEX.vvvv register and `src2` the r/m operand.  SF and ZF from the result,
  CF and OF cleared, AF and PF undefined.  ⛔ `.b`/`.w` have no encoding. -/
  | andn (sz : Size) (dst src1 : GPR) (src2 : Operand)
  /-- D334 (W1c): BEXTR (SDM Vol. 2A, BEXTR) — the bit field of `src` (r/m) that
  starts at `ctl[7:0]` and is `ctl[15:8]` long, `ctl` the VEX.vvvv register.
  ⚠️ Only the low 16 bits of `ctl` are read; a start at or beyond the width
  extracts nothing.  ZF from the result, CF and OF cleared, AF SF PF undefined. -/
  | bextr (sz : Size) (dst : GPR) (src : Operand) (ctl : GPR)
  /-- D334 (W1c): BZHI (SDM Vol. 2A, BZHI) — `src` (r/m) with every bit at or above
  `idx[7:0]` cleared, `idx` the VEX.vvvv register.  ⚠️ Only the index BYTE is
  read, and an index at or above the width clears nothing and sets CF (the SDM's
  Operation; D334 records the prose that reads otherwise). -/
  | bzhi (sz : Size) (dst : GPR) (src : Operand) (idx : GPR)
  /-- D334 (W1c): BLSMSK (`msk = true`) and BLSR (`msk = false`) (SDM Vol. 2A) —
  `(src − 1) XOR src` and `(src − 1) AND src`.  ONE CONSTRUCTOR for the pair, as
  `.adx` is for ADCX/ADOX: the shape, the width rule, CF (= the source is zero) and
  OF (cleared) are shared, and the result and ZF are what differ — BLSMSK clears ZF
  unconditionally.  The destination is the VEX.vvvv register.  `blsi` is the third
  of the family and stays `.bitcnt .blsi`, where it was modelled first. -/
  | blsx (msk : Bool) (sz : Size) (dst : GPR) (src : Operand)
  /-- D334 (W1c): PDEP (`ext = false`) and PEXT (`ext = true`) (SDM Vol. 2B) — the
  bits of `src1` (VEX.vvvv) deposited at, or gathered from, the set positions of
  `mask` (r/m).  "Flags Affected: None." -/
  | pbits (ext : Bool) (sz : Size) (dst src1 : GPR) (mask : Operand)
  /-- D334 (W1c): RORX (SDM Vol. 2B, RORX) — rotate `src` right by `imm` masked to
  the width (`imm AND 1FH` / `3FH`).  "Flags Affected: None": unlike ROR it writes
  no CF and no OF at any count. -/
  | rorx (sz : Size) (dst : GPR) (src : Operand) (imm : Val)
  /-- D334 (W1c): MOVNTI (SDM Vol. 2B, MOVNTI) — store `src` to `dst`, which the
  encoding (`0F C3 /r`) makes a MEMORY operand.  For this model's single-threaded,
  cache-free user-level state it is a plain store: the non-temporal hint and the
  weakly-ordered (write-combining) protocol it permits are out of the model's
  scope, which has no memory types and no other agent.  Widths `.d` and `.q`. -/
  | movnti (sz : Size) (dst : Operand) (src : GPR)
  /-- P1 BATCH 18: CMPXCHG — the first form in this model whose DESTINATION is
  decided by a comparison the instruction makes about its own operands.

  `cmpxchg dst, src` compares the ACCUMULATOR (AL/AX/EAX/RAX, by opcode, not by
  any operand) with `dst`.  Equal: `dst := src`.  Unequal: the accumulator takes
  `dst`, and `dst` is written back unchanged — the SDM's `DEST := DEST`, which
  is not a no-op at `.d`, where any register write zero-extends.

  ⚠️ THE ACCUMULATOR IS NOT AN OPERAND, so `dst` must not be RAX in a vector or
  the comparison is a tautology and the unequal branch is unreachable. -/
  | cmpxchg (sz : Size) (dst : Operand) (src : GPR)
  /-- P1 BATCH 18: XADD — the second form in this model that writes BOTH its
  operands (`xchg`, batch 10, was the first), and the first that writes both
  AND sets the flags.  `TEMP := SRC + DEST; SRC := DEST; DEST := TEMP`. -/
  | xadd (sz : Size) (dst : Operand) (src : GPR)
  /-- P1 BATCH 18: SHLD/SHRD.  `dst` is read and written, `src` is a REGISTER by
  the encoding (`0F A4 /r` is `r/m, r, imm8`), and the count is an immediate or
  CL exactly as the ordinary shifts' is — so `ShiftAmt` is reused rather than
  restated. -/
  | dshift (k : DShiftKind) (sz : Size) (dst : Operand) (src : GPR) (amt : ShiftAmt)
  /-- P1 BATCH 21: CMPXCHG8B — the only form in this model whose operands are a
  REGISTER PAIR, and the only one with no `Size` field at all.

  `cmpxchg8b m64` compares `EDX:EAX` with the eight bytes at `m64`.  Equal:
  `ZF := 1` and the memory takes `ECX:EBX`.  Unequal: `ZF := 0` and `EDX:EAX`
  takes the memory — two 32-bit register writes, which ZERO-EXTEND, so RDX's and
  RAX's upper halves are cleared on that branch.  D53's lesson arrives here as a
  RULE rather than as a surprise: every write in this instruction is 32 bits
  wide and none of them is a no-op.

  ⚠️ NO `Size` FIELD, because the width is not a choice: `0F C7 /1` is 64 bits
  of memory and 32-bit register halves, always.  Giving it a `Size` would invite
  `step` to branch on a width the encoding cannot express.

  ⛔ THE DESTINATION MUST BE MEMORY.  `0F C7 /1` with `mod = 11` is not
  `cmpxchg8b` on a register — it is #UD (the opcode's register form is
  `rdrand`/`rdseed` at other /r values).  `step` declines a non-memory operand
  rather than inventing a register-pair compare. -/
  | cmpxchg8b (dst : Operand)
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 2 — THE FIRST INSTRUCTION IN THIS MODEL THAT
  WRITES AN XMM REGISTER.

  `movdqa` and `movdqu` between two REGISTERS are one instruction here, and that
  is a modelling statement, not a shortcut: the alignment rule that separates
  them applies to a MEMORY operand ("when the source or destination operand is a
  memory operand, the operand must be aligned on a 16-byte boundary" — SDM
  Vol. 2B, MOVDQA), and between registers there is no address to be aligned. The
  same reasoning already collapses `sal` into `shl`.

  ⛔ THE MEMORY FORMS ARE NOT HERE, and their absence is deliberate rather than
  pending. They need a 128-bit memory path (`readMem`/`writeMem` are defined at
  `Size`, which stops at 64) AND they are where `movdqa` and `movdqu` STOP being
  the same instruction — an unaligned `movdqa` is #GP. That is a semantic
  question of its own and it gets its own batch rather than riding in on this
  one.

  ⚠️ `aligned` RECORDS WHICH OF THE TWO IT WAS, and it is deliberately inert
  here. `movdqa` is `66 0f 6f` and `movdqu` is `f3 0f 6f` — DIFFERENT OPCODES, so
  unlike `sal`/`shl` these are not one encoding under two spellings and the model
  must not print one name for the other. Between registers the flag changes
  nothing, and that is the SDM's own claim rather than an accident of this
  encoding — so it is stated as a theorem (`vmov_aligned_irrelevant`,
  Tests/Coverage.lean) instead of a comment. It becomes load-bearing on the day
  the memory forms arrive, which is the day the two stop agreeing. -/
  | vmov  (k : VMovKind) (dst src : XmmReg)
  /-- P2 VECTOR WAVE, BATCH 2 — the packed-integer binary operations between two
  XMM registers (SDM Vol. 2B). "Flags Affected: None" for every one of them: a
  packed operation writes no flag, which is the single most important thing to
  get right about them and the easiest to get wrong by analogy with `BinKind`. -/
  | vbin  (k : VBinKind) (dst src : XmmReg)
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 3 — THE MEMORY FORMS, and the point at which
  `movdqa` and `movdqu` STOP BEING THE SAME INSTRUCTION.

  `aligned` was inert in `vmov` because between two registers there is no address
  to align.  Here there is: `movdqa` requires the effective address to be a
  multiple of 16 and raises **#GP(0)** otherwise (SDM Vol. 2B, MOVDQA), while
  `movdqu` has no such requirement.  Same operands, same width, same data
  movement — and one of them faults.

  ⚠️ TWO CONSTRUCTORS RATHER THAN ONE WITH A `VOperand` PAIR, and the reason is
  the same one that made `wellFormed2` necessary for the GPR forms: an operand
  type admitting both `xmm` and `mem` on both sides can represent
  `movdqa (%rax), (%rbx)`, which no encoding produces, and the model would then
  need a well-formedness CHECK where it could instead have a type that cannot
  say it.  Splitting load from store makes the illegal state unrepresentable —
  strictly better than the shape `Op.mov` is stuck with. -/
  | vload  (k : VMovKind) (dst : XmmReg) (ea : Ea)
  | vstore (k : VMovKind) (ea : Ea) (src : XmmReg)
  /-- ⭐⭐ P2 BATCH 20 — `movhps`, THE HIGH-QUADWORD MOVE (SDM Vol. 2B, MOVHPS).
  `0f 16` loads, `0f 17` stores; 3,672 instructions of the assembly class.

  THE FORM IN ONE LINE: the memory operand is 64 bits and it is the register's
  HIGH quadword that moves. On a load `dst[127:64] ← m64` and **`dst[63:0] is
  PRESERVED`**; on a store `m64 ← src[127:64]`.

  ⭐⭐ P2 BATCH 36 WIDENED THIS PAIR FROM `movhps` TO ALL FOUR HALF-MOVES, and the
  two new fields are the two independent ways they differ: `VHalf` (which
  quadword is written, and therefore which is PRESERVED) and `VQuadKind` (the
  mandatory prefix, i.e. the spelling). `mod` selects the MNEMONIC here and not
  merely the operand shape — `0f 12` is four different mnemonics — which is why
  these are not the pure spelling change `movapd` was.

  ⛔ IT IS STILL DELIBERATELY NOT A `VMovKind`, and that is not a naming choice.
  That kind's entire content is `VMovKind.aligned` — the 16-byte #GP rule — and
  this form HAS no such rule: its memory operand is eight bytes, so SDM Exception
  Type 5 applies and no alignment is required. Giving it a `VMovKind` would force
  a fifth constructor whose `aligned` answer is meaningless, and a field whose
  value means nothing is read by someone eventually. ⚠️ MEASURED, not read off
  the manual: the oracle executes both directions at 16-, 8- AND 4-byte
  alignment, in a run where `pand 0x8(%rbx),%xmm0` REFUSES and
  `pand (%rbx),%xmm0` EXECUTES — so the harness demonstrably CAN see an
  alignment refusal, and its silence here is a reading rather than a blind spot.

  ⚠️ TWO CONSTRUCTORS, for exactly the reason `vload`/`vstore` are two: an
  operand pair admitting `mem` on both sides could spell `movhps (%rax),(%rbx)`,
  which no encoding produces. ⭐ AND THE ENCODING RETROACTIVELY JUSTIFIES IT:
  these four mnemonics have NO register-to-register form at all — at `mod=11`
  the same opcode is a DIFFERENT mnemonic (`movhlps`, `movlhps`) — so the absence
  of an `x,x` shape here is the encoding rather than a convenience.

  ⭐ THE PRESERVED HALF IS THE CONTENT. A model that CLEARS `dst[63:0]` instead of
  preserving it is bit-identical to this one wherever the low half is already
  zero — the mirror of the `movd`-into-XMM defect (D93), where the oracle merged
  what the SDM clears. Here the SDM preserves, so the wrong model is the one that
  zeroes, and it is caught only by a pre-state whose low quadword is non-zero. -/
  | vloadq  (h : VHalf) (k : VQuadKind) (dst : XmmReg) (ea : Ea)
  | vstoreq (h : VHalf) (k : VQuadKind) (ea : Ea) (src : XmmReg)
  /-- ⭐ D376 — `movntdqa` (SSE4.1, `66 0f 38 2a`, SDM Vol. 2B MOVNTDQA): the 16 bytes at `ea` into `dst`, through
  `setXmm` (a LEGACY write: YMM bits 255:128 PRESERVED); `ea` must be 16-byte aligned, else #GP(0), as `movdqa`. The
  non-temporal hint is not observable in this model's state. Its own constructor and not a `VMovKind`: `movntdqa` has
  no register or store form, and a kind would make those spellable (`vloadq`'s reason). Silicon-refereed: x86isa
  refuses the encoding (D376 P1). -/
  | vloadnt (dst : XmmReg) (ea : Ea)
  /-- ⭐ D379 — PABSB/W/D (SSSE3, `66 0f 38 1c/1d/1e`; SDM Vol. 2B): each lane of the source replaced by its absolute
  value as an UNSIGNED result (|−2^(w−1)| = 2^(w−1): it wraps, never saturates), through `setXmm` (a LEGACY write: YMM
  bits 255:128 PRESERVED). The memory form's m128 is 16-byte aligned or #GP(0), as every legacy SSE m128 here
  (`vbinm`). Two constructors, `vload`/`vstore`'s reason. Silicon-refereed: x86isa refuses all three (D379 P1). -/
  | vabs (w : VAbsW) (dst src : XmmReg)
  | vabsm (w : VAbsW) (dst : XmmReg) (ea : Ea)
  /-- ⭐ D427 — PMOVZX / PMOVSX (SSE4.1, 66 0F38 30-35 / 20-25 /r; SDM Vol. 2B): DEST element i := the source's element i,
  zero- (`sx = false`) or sign-extended from `k.fromBits` to `k.toBits` bits, 128/t elements, through `setXmm` (a LEGACY
  write: YMM bits 255:128 PRESERVED). The memory form reads exactly (elements × f) bits at `ea`, under 16 bytes, with
  NO alignment check (unlike `vabsm`'s m128). Silicon-refereed: x86isa refuses every form (D427 §6). -/
  | pmovx (sx : Bool) (k : PmovKind) (dst src : XmmReg)
  | pmovxm (sx : Bool) (k : PmovKind) (dst : XmmReg) (ea : Ea)
  /-- ⭐ D430 (§3 F3 (A)) — PBLENDW (legacy SSE4.1, 66 0F 3A 0E /r ib): word i of `dst` := `src`'s if imm8[i] is set, else
  `dst`'s own; `vblendApply .w` with `dst` as SRC1, through `setXmm` (a LEGACY write: YMM bits 255:128 PRESERVED; D430
  wrong rule (e) zeroes them). Register form only: the aligned m128 twin is not taken. Silicon-refereed (x86isa refuses
  both forms, D430 §6). -/
  | pblendw (dst src : XmmReg) (sel : BitVec 8)
  /-- ⭐⭐ P2 BATCH 36 — `movhlps` / `movlhps`, THE TWO CROSS HALF-MOVES.
  `0f 12` and `0f 16` at **mod=11**; 1,341 and 340 instructions.

  ⛔⛔ THESE ARE NOT THE REGISTER FORMS OF `vloadq`, AND THAT IS THE WHOLE POINT.
  The ModRM `mod` field selects the MNEMONIC here, not merely the operand shape:
  `0f 12` is `movlps` at memory and `movhlps` at a register, which are different
  instructions moving different halves. That is why `vloadq`/`vstoreq` have no
  `x,x` shape — its absence is the ENCODING and not a convenience.

  ⭐ ONE FIELD AND ONE RULE FOR BOTH, because they are duals: `d` is the half of
  the DESTINATION that is written, and the half READ is always the OPPOSITE one.
  `d = .lo` is `movhlps` (dst[63:0] ← src[127:64]); `d = .hi` is `movlhps`
  (dst[127:64] ← src[63:0]). Writing them as two constructors would be two copies
  of one rule that must agree.

  ⭐ THE PRESERVED HALF IS THE CONTENT, as it is for `vloadq`: each writes one
  half and leaves the other alone, so the plausible wrong model is the one that
  reads the destination's OWN half rather than the opposite one. -/
  | vmovhl (d : VHalf) (dst src : XmmReg)
  /-- ⭐⭐ P2 BATCH 36 — `movddup`, register source (`f2 0f 12`, mod=11). 506
  instructions.

  ⛔ IT IS THE ONE FORM OF THIS BATCH THAT PRESERVES NOTHING: both halves of the
  destination are written, and both get the SOURCE'S LOW quadword. So the
  plausible wrong model inverts for it — for every other form in the batch the
  mistake is ZEROING the half that should be preserved, and here it is
  PRESERVING a half that should be written. -/
  | vddupR (dst src : XmmReg)
  /-- ⭐⭐ P2 BATCH 36 — `movddup`, memory source (`f2 0f 12`, mod≠11).

  ⚠️ TWO CONSTRUCTORS AND NOT AN OPERAND, for `vload`/`vstore`'s reason: an
  operand type admitting either would let the model spell shapes no encoding
  produces. `movddup` is the only member of this batch with BOTH forms. -/
  | vddupM (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐ P2 BATCH 22 — `PREFETCHh` (SDM Vol. 2B). 466 instructions across
  `prefetchnta` (315) and `prefetcht0` (151).

  ⛔⛔ **THE FORM CHANGES NO ARCHITECTURAL STATE AT ALL**, and this constructor
  exists to say exactly that and nothing more: `step` advances RIP and touches
  nothing else. It does not read the memory it names, and PREFETCHh **does not
  fault** — not on an unmapped address, not on a misaligned one (SDM: it is a
  hint, and "prefetches from an illegal address are ignored").

  ⚠️⚠️ **SO THE HINT FIELD IS UNDISTINGUISHABLE BY ANY VECTOR THAT CAN EXIST**, and
  a wrong-model arm for it would be a FALSE ENTRY in the gate's own inventory —
  D91's rule, which cost this repository an arm that could never fire. The four
  spellings are held apart by the ENCODING gate (`scripts/check_encodings.py`
  assembles each `asm` and compares bytes), which is the instrument that can
  actually see a `/reg` field, not by the differential.

  ⚠️ The `Ea` is still carried and still reported by `Op.eas`, so the segment and
  lock walks see it: `lock prefetchnta` must be #UD, and `lockable` refusing it is
  what makes it so — the address is named by the instruction even though nothing
  reads it. -/
  | prefetch (hint : PrefetchHint) (ea : Ea)
  /-- ⭐⭐ P2 BATCH 23 — `PMOVMSKB` (SDM Vol. 2B). 453 instructions, and the LAST
  form in the measured residue that needs no new vocabulary.

  `dst[i] ← MSB(src.byte i)` for i in 0..15, and everything above bit 15 is zero.
  It is the first operation here that reads a vector register and writes a
  GENERAL-PURPOSE one while computing something — `vmovg` moves bits across the
  files, this one REDUCES them.

  ⭐⭐ **THERE IS NO `Size` FIELD, AND TWO INDEPENDENT SOURCES SAY THERE MUST NOT
  BE.** The SDM lists `PMOVMSKB r32, xmm` and `PMOVMSKB r64, xmm` as separate
  rows, which invites a width parameter:
  * **K** gives both `pmovmskb_r32_xmm.k` and `pmovmskb_r64_xmm.k` the SAME value —
    `concatenateMInt(mi(48,0), <16 bits>)` — so the two rows are one semantics;
  * **the assembler** goes further: `pmovmskb %xmm1,%eax` and `pmovmskb %xmm1,%rax`
    both assemble to `660fd7c1`, the identical bytes, because the result is
    zero-extended and REX.W buys nothing.
  ⇒ 🔑 A width field here would be a field no encoding can set and no semantics can
  read. The 32-bit write already zero-extends to 64 by SDM Vol. 1 §3.4.1.1, which
  `Cpu.setReg .d` implements — so the rule is INHERITED rather than restated. -/
  | vmovmsk (k : VMovMskKind) (dst : GPR) (src : XmmReg)
  /-- ⭐⭐⭐ P2 BATCH 32 — COMISS / COMISD / UCOMISS / UCOMISD, THE FIRST
  FLOATING-POINT INSTRUCTIONS IN THIS MODEL (SDM Vol. 2A, COMISS/COMISD and
  UCOMISS/UCOMISD).  2,256 instructions; sub-group A of the soft-float commission
  (`docs/SOFT-FLOAT-COMMISSION.md`, D139), the part that needs NO ROUNDING.

  They compare the LOW LANE of two XMM registers as IEEE-754 values and write the
  result to **EFLAGS**, touching no XMM register at all:

      UNORDERED  ZF PF CF := 1 1 1        GREATER  ZF PF CF := 0 0 0
      LESS       ZF PF CF := 0 0 1        EQUAL    ZF PF CF := 1 0 0
      OF, AF, SF := 0                     (every case)

  ⚠️ `sz` IS THE FORMAT, NOT AN OPERAND WIDTH: `.d` is binary32 (`comiss`) and
  `.q` is binary64 (`comisd`).  No other `Size` is encodable here.

  ⛔⛔ `ordered` DISTINGUISHES TWO ENCODINGS, TWO NAMES AND ONE FLAG.  `comis`
  (`0f 2f`) raises the invalid-operation flag, MXCSR.IE, on ANY NaN; `ucomis`
  (`0f 2e`) raises it only on a SIGNALLING NaN.  Both raise DE on a denormal
  when no operand is a NaN, and nothing else separates them: the EFLAGS are the
  same function.
  ⛔ UNTIL SUB-GROUP B0 THIS SAID THE TWO WERE ONE FUNCTION HERE (record 23),
  which was true of a record with no MXCSR in it.  B0 put MXCSR in the record and
  `step` reads `ordered` (`SoftFloat.preFlags`), so the sentence is replaced.
  ⚠️ x86isa dispatches COMIS as UCOMIS, so the differential cannot refute a model
  that confused them; `Tests.b0_comis_pins` does, against the SDM's rule and a
  processor's reading (D266). -/
  | vcomis (ordered : Bool) (sz : Size) (dst src : XmmReg)
  /-- ⭐ D357 — COMISS / COMISD / UCOMISS / UCOMISD with a MEMORY source (`m32`/`m64`): `vcomis`'s
  rule with the second operand read from memory. No XMM register is written, no alignment rule.
  ⚠️ The same x86isa limit as the register form: COMIS is dispatched as UCOMIS, so its IE on a
  quiet NaN is declared per vector (D266's class), never modelled away. -/
  | vcomism (ordered : Bool) (sz : Size) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ P2 BATCH 38 — MINSS / MINSD / MAXSS / MAXSD (SDM Vol. 2B), register
  source.  The LOW LANE of the destination becomes `SoftFloat.fmin` (or `fmax`)
  of the two low lanes, and **every bit above the lane is PRESERVED** — the legacy
  SSE rule (`DEST[MAXVL-1:32]` / `DEST[MAXVL-1:64]` "unmodified"), and the opposite
  of `movss`'s memory load.  No EFLAGS bit is written; MXCSR's IE and DE are
  (D266).

  ⚠️ `sz` IS THE FORMAT, as for `vcomis`: `.d` is binary32 (`minss`), `.q` is
  binary64 (`minsd`).  `isMax` picks the opcode byte (`0f 5d` / `0f 5f`).

  ⛔ THE RESULT IS NOT SYMMETRIC IN THE OPERANDS, and that is the rule's content:
  a NaN in either operand, or two zeros of either sign, return the SOURCE
  (SDM Vol. 2B, MINSD).  A model that returns "the smaller value" by any
  symmetric definition agrees with this one on every ordered pair of distinct
  values and differs exactly there. -/
  | vminmax (isMax : Bool) (sz : Size) (dst src : XmmReg)
  /-- P2 BATCH 38 — the same four at a MEMORY source (`m32` / `m64`).  ⚠️ NO
  ALIGNMENT CHECK: a scalar operand states none in the SDM, exactly as `vmovsld`,
  and the destination's upper bits are still PRESERVED — the memory load does not
  change the write rule, unlike `movss`, whose two source kinds have two rules. -/
  | vminmaxm (isMax : Bool) (sz : Size) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ P2 BATCH 39 — CVTSS2SD (SDM Vol. 2B), register source: the low
  binary32 lane of `src` becomes the low binary64 lane of `dst`
  (`SoftFloat.f32to64`), and **the upper 64 bits of `dst` are PRESERVED** — the
  legacy SSE rule (`DEST[MAXVL-1:64]` "unmodified").  No EFLAGS bit is written;
  MXCSR's IE (an SNaN) and DE are (D266).  Exact, so no rounding control is
  read; a signalling NaN is QUIETED. -/
  | vcvtss2sd (dst src : XmmReg)
  /-- ⭐⭐⭐ SUB-GROUP B4 — CVTSI2SS / CVTSI2SD at a general-purpose source
  (`f3/f2 0f 2a`): the source read as a signed int32 or int64 (`wide`, REX.W)
  into the low binary32 or binary64 lane (`dbl`) of `dst` under MXCSR.RC
  (`SoftFloat.i2f`), with the destination's bits above the lane PRESERVED.

  ⛔ THIS CONSTRUCTOR REPLACES BATCH 39's `vcvtsi2sd`, WHOSE DOCSTRING SAID
  "NO WIDTH FIELD … a width field would admit a form this model cannot state".
  That was true of batch 39 and is the exact claim B4 discharges: three of the
  four pairings ROUND, so they need MXCSR.RC, and `i2f` states them.  Only
  (int32 → binary64) is exact at every mode, which is why batch 39 could encode
  it with `toBinary64` and raise no flag.
  ⚠️ The census keys all four WITH the AT&T width suffix — `cvtsi2sdl`,
  `cvtsi2sdq`, `cvtsi2ssl`, `cvtsi2ssq` (D257 for the first) — although objdump
  drops the `l` at a register source. -/
  | vcvtsi2 (dbl wide : Bool) (dst : XmmReg) (src : GPR)
  /-- ⭐⭐⭐ P2 BATCH 39 — CVTSS2SD at a MEMORY source, which reads FOUR bytes
  (`m32`).  ⚠️ NO ALIGNMENT CHECK: a scalar operand states none, exactly as
  `vminmaxm`. -/
  | vcvtss2sdm (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ SUB-GROUP B4 — CVTSI2SS / CVTSI2SD at a MEMORY source, which reads
  EIGHT bytes when `wide` and FOUR otherwise.

  ⛔ BATCH 39 SERVED BOTH CONVERSIONS FROM ONE CONSTRUCTOR (`vcvt2sdm`) AND ITS
  STATED REASON WAS THAT "BOTH READ FOUR BYTES".  That reason DIES here: an
  int64 source reads `m64`, so the read width now varies with `wide` while
  `cvtss2sd`'s does not.  The split is mechanical, not stylistic — one
  constructor could no longer state its own operand size. -/
  | vcvtsi2m (dbl wide : Bool) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ P2 BATCH 40 — CVTTSD2SI / CVTTSS2SI (SDM Vol. 2A), register source:
  the low binary64 (`dbl`) or binary32 lane of `src`, TRUNCATED toward zero
  (`SoftFloat.truncToInt`), written to the general-purpose register `dst` as an
  int64 when `wide` (REX.W) and as an int32 otherwise.  That is an ordinary GPR
  write, so the int32 is zero-extended to 64 bits.  No EFLAGS bit is written;
  MXCSR's IE and PE are (D266).  MXCSR.RC is not read: the opcode fixes the
  rounding (sub-group A′).

  ⛔ `wide` IS A `Bool`, NOT A `Size`.  The SDM lists exactly two destination
  widths, and a `Size` field would admit 8- and 16-bit forms that no encoding
  produces and that `truncToInt` would still give an answer for. -/
  | vcvtt2si (dbl wide : Bool) (dst : GPR) (src : XmmReg)
  /-- ⭐⭐⭐ P2 BATCH 40 — the same truncations at a MEMORY source, which reads
  EIGHT bytes when `dbl` and FOUR otherwise.  ⚠️ NO ALIGNMENT CHECK: a scalar
  operand states none, exactly as `vcvtsi2m`. -/
  | vcvtt2sim (dbl wide : Bool) (dst : GPR) (ea : Ea)
  /-- ⭐⭐⭐ SUB-GROUP B6a — CVTSD2SI / CVTSS2SI (SDM Vol. 2A), register source: `vcvtt2si`'s sibling that ROUNDS
  under MXCSR.RC (`SoftFloat.cvtToInt`) where the `t` form truncates. The same destination rule (an int32 is
  zero-extended), and MXCSR's IE and PE (D288). -/
  | vcvt2si (dbl wide : Bool) (dst : GPR) (src : XmmReg)
  /-- ⭐⭐⭐ SUB-GROUP B6a — the same at a MEMORY source, eight bytes when `dbl` and four otherwise. ⚠️ NO ALIGNMENT
  CHECK: a scalar operand states none. -/
  | vcvt2sim (dbl wide : Bool) (dst : GPR) (ea : Ea)
  /-- ⭐⭐⭐ SUB-GROUP B1 — MULSS / MULSD (SDM Vol. 2B), register source, and the FIRST
  FORM HERE THAT READS MXCSR.RC.  The low lane of the destination becomes
  `SoftFloat.fmul` of the two low lanes, rounded under the mode in MXCSR bits 13–14,
  and **every bit above the lane is PRESERVED** (the legacy SSE rule, as `vminmax`).
  No EFLAGS bit is written; MXCSR's OE, UE, PE, IE and DE are (D266 §6).

  ⚠️ `sz` IS THE FORMAT, as for `vminmax`: `.d` is binary32 (`mulss`), `.q` is
  binary64 (`mulsd`).
  ⚖️ **SUB-GROUP B2 FOLDED THE OPERATION INTO A FIELD, as B1 said it would.**  This
  constructor read `vmul (sz) (dst src)` through batch 42; `VArithOp` above carries
  the reason and D268 §8 carries the fork.  The four operations differ ONLY in the
  `SoftFloat` call `varithLow` makes. -/
  | varith (op : VArithOp) (sz : Size) (dst src : XmmReg)
  /-- SUB-GROUP B1/B2 — the same at a MEMORY source (`m32` / `m64`).  ⚠️ NO
  ALIGNMENT CHECK: a scalar operand states none, exactly as `vminmaxm`. -/
  | varithm (op : VArithOp) (sz : Size) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ SUB-GROUP B6b — SQRTSS / SQRTSD (SDM Vol. 2B), register source: the low lane of `dst` becomes
  `SoftFloat.fsqrt` of `src`'s low lane, rounded under MXCSR.RC, binary32 at `.d` and binary64 at `.q`, and **every
  bit above the lane is PRESERVED**. MXCSR's IE, PE and DE (D291).
  ⚖️ **TWO CONSTRUCTORS, NOT A FIFTH `VArithOp` MEMBER**, for D273's reason: the fold's four operations take two
  operands and this one takes one. -/
  | vsqrt (sz : Size) (dst src : XmmReg)
  /-- SUB-GROUP B6b — the same at a MEMORY source (`m32` / `m64`). ⚠️ NO ALIGNMENT CHECK: a scalar operand states none. -/
  | vsqrtm (sz : Size) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ SUB-GROUP B7 — SQRTPS (SDM Vol. 2B), register source: every binary32 lane of `dst` becomes `SoftFloat.fsqrt`
  of the same lane of `src`, rounded under MXCSR.RC, with the flags ORed across lanes (D294, D295). -/
  | vsqrtps (dst src : XmmReg)
  /-- SUB-GROUP B7 — the same at a 16-byte-ALIGNED memory source (#GP otherwise), as `vparithm`. -/
  | vsqrtpsm (dst : XmmReg) (ea : Ea)
  /-- ⭐ D441 §13 — SQRTPD (SDM Vol. 2B), register source: each binary64 lane of `dst` becomes `SoftFloat.fsqrt` of the
  same lane of `src`, rounded under MXCSR.RC, the flags ORed across lanes; `vsqrtps`'s binary64 twin (`vsqrtpdAll`).
  Register form only: no demand reads the m128 form. -/
  | vsqrtpd (dst src : XmmReg)
  /-- ⭐⭐⭐ SUB-GROUP B7 — CVTPD2PS (SDM Vol. 2A), register source: the two binary64 lanes of `src`, each narrowed by
  `SoftFloat.f64to32` under MXCSR.RC, become the LOW two binary32 lanes of `dst`, and **bits 127:64 are ZEROED** (D294). -/
  | vcvtpd2ps (dst src : XmmReg)
  /-- SUB-GROUP B7 — the same at a 16-byte-ALIGNED memory source (#GP otherwise). -/
  | vcvtpd2psm (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ SUB-GROUP B3 — CVTSD2SS (SDM Vol. 2A), register source: the low binary64 lane of
  `src` becomes the low binary32 lane of `dst` (`SoftFloat.f64to32`), rounded under MXCSR.RC,
  and **bits 127:32 of `dst` are PRESERVED**.  No EFLAGS bit is written; MXCSR's OE, UE, PE, IE
  and DE are.

  ⚖️ **TWO CONSTRUCTORS, NOT A FIFTH `VArithOp` MEMBER (D273).**  The fold's premise is that the
  four operations differ ONLY in the `SoftFloat` call.  This one reads 64 bits and writes 32,
  ignores the destination's low lane, and takes one operand.  And `.varith .cvt .d` would spell
  `cvtss2sd`, a real and different instruction. -/
  | vcvtsd2ss (dst src : XmmReg)
  /-- SUB-GROUP B3 — the same at a MEMORY source (`m64`).  ⚠️ NO ALIGNMENT CHECK: a scalar
  operand states none, exactly as `varithm`. -/
  | vcvtsd2ssm (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ SUB-GROUP B5 — MULPS/MULPD/ADDPS/ADDPD/SUBPS/SUBPD/DIVPS/DIVPD (SDM Vol. 2B), register
  source: EVERY lane of the destination becomes the `VArithOp` of the two corresponding lanes, each
  rounded under MXCSR.RC by the SAME `SoftFloat` call the scalar form makes, and MXCSR's flags are the
  OR of the lanes' flags. No EFLAGS bit is written. `dbl` is the format: binary64 lanes (`pd`, two)
  or binary32 lanes (`ps`, four).

  ⚖️ **TWO NEW CONSTRUCTORS, NOT A `packed` FIELD ON `varith` (D282).**  `varith` is matched by every
  landed B1/B2 wrong-model arm, so a field there would move arms whose scores are on record; and the
  forms differ in more than the `SoftFloat` call — they write every lane, read an `m128`, and fault
  on a misaligned one, where the scalar form writes one lane and checks nothing.  Nor a `VBinKind`
  member: `vbin` computes its value and its flags in two calls with no rounding mode, and a rounding
  form's value and flags must come from ONE call (`varithLow`'s reason).
  LANE-OR and LANE-DE were read on silicon before this constructor existed (D281). -/
  | vparith (op : VArithOp) (dbl : Bool) (dst src : XmmReg)
  /-- ⭐⭐ D434 F2 (A) — ADDSUBPS / ADDSUBPD (F2 / 66 0F D0 /r), register form: `vaddsubAll` of `dst` and `src`, lane i
  subtracting for even i and adding for odd i; YMM 255:128 PRESERVED (legacy SSE). x86isa refuses it (D434 §1). -/
  | vaddsub (dbl : Bool) (dst src : XmmReg)
  /-- ⭐⭐⭐ D436 F2 (A) — CMPPS / CMPPD (`sc` false) and CMPSS / CMPSD (`sc` true) at predicates 0-7 (imm8 bits 2:0; the
  legacy encoding reserves 7:3), register source: `cmpAll` / `cmpLow` of `dst` and `src` at `p` zero-extended.  The packed
  form writes 127:0, the scalar form the low lane only (127:w KEPT); both keep YMM 255:128.  x86isa executes them, so
  they are part A's differential forms (D436 §1); `cmpps $8`-`$255` (no demand) are out of scope. -/
  | vcmp (sc dbl : Bool) (p : BitVec 3) (dst src : XmmReg)
  /-- D436 F2 (A) — the same at a memory source: m128 16-byte ALIGNED for the packed form (#GP otherwise), m32 / m64
  with no alignment rule for the scalar form. -/
  | vcmpm (sc dbl : Bool) (p : BitVec 3) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ D436 F3 (A) — the legacy packed conversions, register source: `cvtpkAll k` of `src`, YMM 255:128 KEPT (a
  narrowing zeroes 127:64).  `.pd2ps` steps exactly as the landed `vcvtpd2ps` (`d436_vcvtpk_pd2ps_is_landed`). -/
  | vcvtpk (k : CvtKind) (dst src : XmmReg)
  /-- D436 F3 (A) — the same at a memory source: a widening kind reads an m64 with no alignment rule; every other kind
  an m128, 16-byte ALIGNED (#GP otherwise), as `vcvtpd2psm`. -/
  | vcvtpkm (k : CvtKind) (dst : XmmReg) (ea : Ea)
  /-- SUB-GROUP B5 — the same at a MEMORY source (`m128`).  ⛔ ALIGNED: a legacy-SSE packed
  arithmetic operand not on a 16-byte boundary is #GP(0), exactly `vbinm`'s rule. -/
  | vparithm (op : VArithOp) (dbl : Bool) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 5 — MOVD / MOVQ ACROSS THE REGISTER FILES.
  Rank 4 and rank 8 of the measured demand list (3.05% and 2.05%), and the first
  instructions in this model whose two operands live in DIFFERENT REGISTER FILES.

  `toXmm` is the direction and `sz` is the width — `.d` spells `movd`, `.q`
  spells `movq`.  Both directions ZERO what they do not write, and at two
  different granularities, which is the whole content of the form:

  * **into XMM**: the destination's upper bits are ZEROED, not preserved — a
    32-bit `movd` clears bits 127:32 (SDM Vol. 2B, MOVD);
  * **out of XMM**: an ordinary GPR write, so `.d` zero-extends to 64 by the rule
    every other form in this model already obeys (SDM Vol. 1 §3.4.1.1).

  ⚠️ A model that PRESERVED the upper bits of the XMM destination is the obvious
  wrong one and is bit-identical to this one whenever the destination happened to
  be zero — which is why the pre-state XMM pattern being non-zero (batch 0) is
  what makes this form testable at all. -/
  | vmovg (toXmm : Bool) (sz : Size) (x : XmmReg) (r : GPR)
  /-- P2 VECTOR WAVE, BATCH 5 — `movq %xmm1, %xmm0` (`f3 0f 7e`), which is NOT
  `movdqa` at 64 bits: it moves the low quadword and **ZEROES the upper one**.
  objdump says so in its own disassembly comment (`xmm0 = xmm1[0],zero`).

  ⛔ It is a separate constructor from `vmov` rather than a width field on it,
  because `vmov` PRESERVES nothing and copies everything while this ZEROES half
  the destination — they are different functions, and one constructor with a
  width would invite the reading that `vmov` at 64 bits is this. -/
  | vmovq (dst src : XmmReg)
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 11 — MOVSS / MOVSD, AND THE FIRST FORM IN THIS
  MODEL WHOSE DESTINATION RULE DEPENDS ON WHERE ITS SOURCE LIVES.

  `movss`/`movsd` move ONE scalar — 32 or 64 bits — into the low lane of an XMM
  register. What happens to the REST of that register is not one rule (SDM
  Vol. 2B, MOVSS/MOVSD):

  * from a REGISTER, the upper bits are **PRESERVED** — `movss %xmm1,%xmm0`
    leaves 127:32 as they were, and objdump prints the merge in its own
    disassembly comment (`xmm0 = xmm1[0],xmm0[1,2,3]`);
  * from MEMORY, the upper bits are **ZEROED**.

  ⛔ THE SAME MNEMONIC, THE SAME WIDTH, THE SAME DESTINATION — AND TWO DIFFERENT
  FUNCTIONS, SELECTED BY THE SOURCE OPERAND'S KIND. Every other form in this
  model treats its source as a value; these read the *provenance* of the value.
  That is why they are three constructors and not one over a source operand
  type: a single constructor would have to branch on which case it was given,
  which is the branch this type removes (the `vload`/`vstore` argument, one step
  further — there the split made an illegal state unrepresentable, here it also
  makes two different SEMANTICS impossible to confuse).

  ⚠️ A MODEL THAT ALWAYS MERGED AND A MODEL THAT ALWAYS ZEROED ARE EACH
  BIT-IDENTICAL TO THIS ONE ON HALF THE FORMS, and both are indistinguishable
  from it at any pre-state whose destination XMM register is already zero. The
  vectors must therefore carry BOTH shapes at a NON-ZERO destination, and the
  arms in Main.lean plant exactly those two wrong models. -/
  | vmovs   (sz : Size) (dst src : XmmReg)
  /-- P2 VECTOR WAVE, BATCH 11 — `movss`/`movsd` from MEMORY: the low lane is
  loaded and the upper bits are ZEROED. See `Op.vmovs` for why this is a separate
  constructor rather than a source operand.

  ⚠️ NO ALIGNMENT REQUIREMENT. `movss`/`movsd` are SCALAR and the SDM states no
  alignment rule for them — unlike `movaps`/`movdqa`, whose #GP is the whole
  content of `VMovKind.aligned`. A reader who expects an `aligned` field here
  should expect its absence: there is nothing for it to say. -/
  | vmovsld (sz : Size) (dst : XmmReg) (ea : Ea)
  /-- P2 VECTOR WAVE, BATCH 11 — `movss`/`movsd` TO MEMORY: `sz` bytes of the low
  lane are stored and nothing is zeroed, because nothing else is written. The
  merge/zero question does not arise in this direction at all, which is why the
  store is one function rather than two. -/
  | vmovsst (sz : Size) (ea : Ea) (src : XmmReg)
  /-- ⭐ D356 — `movd`/`movq` FROM MEMORY (`66 0f 6e /r` at `.d`, `f3 0f 7e /r` at `.q`): `sz`
  bytes are loaded and bits 127:sz are ZEROED (SDM Vol. 2B MOVD/MOVQ), which is `vmovsld`'s
  meaning exactly. A separate constructor because the AST is printed and assembled by the
  encoding cross-check, and `movss (%rbx),%xmm0` is not these bytes. -/
  | vmovgld (sz : Size) (dst : XmmReg) (ea : Ea)
  /-- ⭐ D356 — `movd`/`movq` TO MEMORY (`66 0f 7e /r` at `.d`, `66 0f d6 /r` at `.q`): the low
  `sz` bytes are stored and no register is written — `vmovsst`'s meaning. Split from the load
  for D91's reason: no type can then spell a memory-to-memory move. -/
  | vmovgst (sz : Size) (ea : Ea) (src : XmmReg)
  /-- ⭐⭐ D402 — THE MMX MOVES (row 77 batch 1). `movd`/`movq` between an MMX register and a GPR
  (`NP 0F 6E /r` into MMX, `NP 0F 7E /r` out of it; REX.W selects `movq`). Into MMX, `.d` ZEROES
  bits 63:32 (SDM Vol. 2B MOVD; x86isa move-mmx.lisp:262). Out of MMX, an ordinary GPR write. -/
  | mmovg (toMm : Bool) (sz : Size) (m : MmReg) (r : GPR)
  /-- D402 — `movd`/`movq` from memory into MMX (`NP 0F 6E /r`, REX.W for `movq`): `sz` bytes,
  zero-extended to 64. -/
  | mmovgld (sz : Size) (dst : MmReg) (ea : Ea)
  /-- D402 — `movd`/`movq` from MMX to memory (`NP 0F 7E /r`): the low `sz` bytes are stored. -/
  | mmovgst (sz : Size) (ea : Ea) (src : MmReg)
  /-- D402 — `movq mm, mm` (`NP 0F 6F /r`, mod = 11): the whole register. -/
  | mmovq (dst src : MmReg)
  /-- D402 — `movq m64, mm` → `movq mm, m64` (`NP 0F 6F /r`): a quadword load. -/
  | mmovqld (dst : MmReg) (ea : Ea)
  /-- D402 — `movq mm, m64` (`NP 0F 7F /r`): a quadword store. -/
  | mmovqst (ea : Ea) (src : MmReg)
  /-- ⭐⭐ D436 F5 (A) — MOVDQ2Q `mm, xmm` (`toMm`, F2 0F D6, mod = 11): `m` ← `x`[63:0] through `setMm` (the x87
  transition).  MOVQ2DQ `xmm, mm` (F3 0F D6, mod = 11): `x`[63:0] ← `m`, `x`[127:64] ← 0, YMM 255:128 KEPT, and the
  transition by `mmxTouch` though no MMX register is written (silicon, D436 §12).  Register-only. -/
  | mmovx (toMm : Bool) (m : MmReg) (x : XmmReg)
  /-- ⭐ D437 F2 (A) — SFENCE / LFENCE / MFENCE / PAUSE (`HintKind`): RIP advances and nothing else changes.  No operand,
  so nothing to lock (`lock` is #UD: `lockable` is false and `anyLocked` reads nothing). -/
  | hintop (k : HintKind)
  /-- ⭐⭐ D437 F6 (A) — HADDPS `xmm1, xmm2` (F2 0F 7C /r, mod = 11): `d[31:0] = a[31:0] + a[63:32]`, `d[63:32] = a[95:64] +
  a[127:96]`, `d[95:64] = b[31:0] + b[63:32]`, `d[127:96] = b[95:64] + b[127:96]` (`a` the destination, `b` the source),
  the LOW element the FIRST addend (silicon, D437 §9), each the ADDSS rule under MXCSR.RC, the flags LANE-OR; YMM 255:128
  KEPT.  Register-only: the corpus reads no memory form (D437 §0), and x86isa refuses HADDPS (§1), so set AK2 referees it. -/
  | vhaddps (dst src : XmmReg)
  /-- ⭐⭐ D437 F9 — PTEST `xmm1, xmm2` (66 0F 38 17 /r, mod = 11): `ZF = (src AND dst) == 0`, `CF = (src AND NOT dst) ==
  0`, AF OF PF SF cleared; no register is written.  Register-only (the corpus's one shape); set AK1 referees it. -/
  | ptest (dst src : XmmReg)
  /-- ⭐⭐ D438 F4 — PCMPISTRI / PCMPESTRI / PCMPISTRM `xmm1, xmm2, imm8` (66 0F 3A 63 / 61 / 62 /r ib, mod = 11): D438
  F3 (A)'s demanded rule (`pcmpstrRule`) of `a` (the first operand) and `b`; the index to ECX (zero-extended) or the bit
  mask to XMM0 (YMM 255:128 kept); CF ZF SF OF written, AF PF cleared. An imm8 outside the subset halts `.unimplemented`.
  Set AM referees it (x86isa refuses every form, D438 §1). -/
  | pcmpstr (k : PcmpKind) (imm : BitVec 8) (a b : XmmReg)
  /-- D438 F4 — the same with an m128 second operand, which carries NO alignment rule (set AM: the unaligned m128 executes
  on both vendors, D438 §10). -/
  | pcmpstrm (k : PcmpKind) (imm : BitVec 8) (a : XmmReg) (ea : Ea)
  /-- ⭐⭐ D441 (b2) — ROUNDSS / ROUNDSD / ROUNDPS / ROUNDPD `xmm1, xmm2, imm8` (66 0F 3A 0A / 0B / 08 / 09 /r ib, mod = 11):
  each lane of `src` rounded to an integral value in its own format (`roundLane`, step (a)'s kill-checked draft), by
  imm8[1:0] or, at imm8[2] = 1, MXCSR.RC; IE for an SNaN, PE when inexact unless imm8[3]. A scalar form keeps bits 127:w of
  `dst`; every form keeps YMM 255:128. Set AN referees it (x86isa refuses every form, D441 §1). -/
  | vround (dbl packed : Bool) (imm : BitVec 8) (dst src : XmmReg)
  /-- ⭐⭐ D441 (b3) — MPSADBW `xmm1, xmm2, imm8` (66 0F 3A 42 /r ib, mod = 11): `mpsadbwLane` (step (a)'s draft) of `dst`
  and `src` at imm8[2:0]; YMM 255:128 kept. Set AN referees it. -/
  | mpsadbw (imm : BitVec 8) (dst src : XmmReg)
  /-- ⭐⭐ D441 (b3) — PHMINPOSUW `xmm1, xmm2` (66 0F 38 41 /r, mod = 11): `phminposuwRule` (step (a)'s draft) of `src`; YMM
  255:128 kept. Set AN referees it. -/
  | phminposuw (dst src : XmmReg)
  /-- ⭐⭐ D441 (b3) — PBLENDVB / BLENDVPS / BLENDVPD `xmm1, xmm2, <XMM0>` (66 0F 38 10 / 14 / 15 /r, mod = 11): the VEX
  rule `vblendvApply` with `dst` as SRC1 and XMM0 the mask; YMM 255:128 kept. Set AN referees the corpus's two. -/
  | vblendvx (k : VBlendvKind) (dst src : XmmReg)
  /-- ⭐⭐ D441 (b3) — XLATB (D7): AL := the byte at RBX + zero-extended AL (DS, base 0 in 64-bit mode); RAX 63:8 and the
  flags kept. Its address is not an `Ea` (AL is no index register), so it names no `Operand`. Set AN referees it. -/
  | xlat
  /-- ⭐⭐ D449 (b3b) — RCPPS / RCPSS / RSQRTPS / RSQRTSS `xmm1, xmm2` (NP 0F 53 / F3 0F 53 / NP 0F 52 / F3 0F 52 /r,
  mod = 11): each binary32 lane (`scalar`: lane 0 only, bits 127:32 of `dst` kept) through `Bound.rcpLane` /
  `Bound.rsqrtLane` (`rsq`); YMM 255:128 kept; no flag and no MXCSR bit moves. Tier T-BOUND (D449 §2). Set AP referees
  rcpps, rcpss and rsqrtps; RSQRTSS has no demand in the corpus, no coverage row and no silicon reading. -/
  | vrcp (rsq scalar : Bool) (dst src : XmmReg)
  /-- ⭐⭐ D404 BATCH d1 — a packed MMX binary operation between two MMX registers (`NP 0F xx /r`, mod = 11). Only the
  kinds `VBinKind.mmxTaken` names are given a meaning (`mmxApply`, including `punpckh*`/`pack*` via D404 d2/D409 and the
  silicon-refereed MMX kinds of D405/D407/D408/D414); every other kind is REFUSED. -/
  | mmbin (k : VBinKind) (dst src : MmReg)
  /-- D404 d1 — the same with an m64 source. MMX memory operands carry no alignment requirement. -/
  | mmbinm (k : VBinKind) (dst : MmReg) (ea : Ea)
  /-- ⭐⭐ D406 — an MMX packed shift by IMMEDIATE (`NP 0F 71/72/73 /2 /4 /6 ib`, mod = 11): psrlw psrld psrlq psraw psrad
  psllw pslld psllq. By D406 §2 it is `low64 (vshiftApply op w (zext a) imm8)`, exact because every lane of the low 64 bits
  reads only its own bits. A kind `vshiftEncodable` declines (byte shifts, psraq) is REFUSED, as for `vshifti`. -/
  | mmshifti (op : VShiftOp) (w : VShiftW) (dst : MmReg) (cnt : BitVec 8)
  /-- ⭐⭐ D416 — an MMX packed shift by a REGISTER count (`NP 0F D1-D3 / E1-E2 / F1-F3 /r`, mod = 11). The count is the WHOLE
  64-bit source, as `vshiftx` reads `xmm[63:0]`, so the result is `low64 (vshiftApply op w (zext a) src)` by D406 §2's lane
  argument. x86isa dispatches it (`X86-PS*-MM/M64-MMX`, D416 §6). -/
  | mmshiftx (op : VShiftOp) (w : VShiftW) (dst src : MmReg)
  /-- D416 — the same with an m64 count. MMX memory operands carry no alignment requirement. -/
  | mmshiftm (op : VShiftOp) (w : VShiftW) (dst : MmReg) (ea : Ea)
  /-- ⭐⭐ D407 — `pshufw mm, mm/m64, imm8` (`NP 0F 70 /r ib`): four words of the source selected by the immediate's four 2-bit
  fields. By D407 §2 it is `low64 (vshufApply .lw (zext src) sel)`: pshuflw's low quadword is exactly this permute. -/
  | mmpshufw (dst src : MmReg) (sel : BitVec 8)
  /-- D407 — the same with an m64 source (MMX memory operands carry no alignment requirement). -/
  | mmpshufwm (dst : MmReg) (ea : Ea) (sel : BitVec 8)
  /-- ⭐⭐ D411 — `pabsw mm, mm/m64` (`NP 0F 38 1D /r`): four words, each its absolute value as an UNSIGNED result. By D411 §2
  it is `low64 (vabsApply .w (zext src))`: each word lane reads only itself and |0| = 0. Only the word form is taken (D411's
  demand); `pabsb`/`pabsd` at `%mm` have no constructor. -/
  | mmabs (dst src : MmReg)
  /-- D411 — the same with an m64 source (MMX memory operands carry no alignment requirement). -/
  | mmabsm (dst : MmReg) (ea : Ea)
  /-- ⭐⭐ D411 — `pmovmskb r32/r64, mm` (`NP 0F D7 /r`): the sign bit of each of the source's eight bytes into bits 7:0 of
  the GPR, the rest zeroed. By D411 §2 it is `pmovmskbLane (zext src)`: a zero-extended byte is non-negative, so bits 15:8
  are 0. No MMX register is written, so the x87 touch is applied explicitly, as `mmovqst` does. -/
  | mmovmskb (dst : GPR) (src : MmReg)
  /-- ⭐⭐ D411 — `movntq m64, mm` (`NP 0F E7 /r`): `mmovqst`'s meaning (the non-temporal hint has no architectural effect
  here, as for `movnti`, D334); its own constructor so the encoding survives a round trip. -/
  | mmovntq (ea : Ea) (src : MmReg)
  /-- ⭐⭐ D432 (§4 F1 (A)) — `ldmxcsr m32` / `stmxcsr m32` (`NP 0F AE /2`, `/3`): `mxcsrMove`, the meaning both encodings
  share. A load takes the m32 into MXCSR whole: #GP(0) on bit 16 or 31:18, refused on bit 17 alone (D432 §9); a store writes MXCSR's
  four bytes. No alignment rule. `store` picks the direction, as x86isa's one function for both (`fp/mxcsr.lisp`). -/
  | mxcsr (store : Bool) (ea : Ea)
  /-- ⭐⭐ D412 — `pshufb mm, mm/m64` (`NP 0F 38 00 /r`): `mmxShufb`, a 64-bit definition of its own (3-bit indices; D412 §1). -/
  | mmpshufb (dst src : MmReg)
  /-- D412 — the same with an m64 source (the CONTROL bytes). -/
  | mmpshufbm (dst : MmReg) (ea : Ea)
  /-- ⭐⭐ D412 — `palignr mm, mm/m64, imm8` (`NP 0F 3A 0F /r ib`): `mmxAlignr`, the 128-bit DEST:SRC shifted right by imm8 bytes. -/
  | mmpalignr (dst src : MmReg) (imm : BitVec 8)
  /-- D412 — the same with an m64 source (the LOW half of the concatenation). -/
  | mmpalignrm (dst : MmReg) (ea : Ea) (imm : BitVec 8)
  /-- ⭐⭐ D415 — `pinsrw mm, r32/m16, imm8` (`NP 0F C4 /r ib`): word `imm[1:0]` of `dst` := `src[15:0]` (`mmxInsrw`); the
  x87 touch through `setMm`. Refereed by a processor (D415). -/
  | mmpinsrw (dst : MmReg) (src : Operand) (imm : BitVec 8)
  /-- ⭐⭐ D415 — `pextrw r32, mm, imm8` (`NP 0F C5 /r ib`, register only): word `imm[1:0]` of `src`, zero-extended into
  the GPR (`mmxExtrw`); no MMX register is written and the x87 touch still applies (as `mmovmskb`, D411). -/
  | mmpextrw (dst : GPR) (src : MmReg) (imm : BitVec 8)
  /-- ⭐ D410 — `emms` (`NP 0F 77`): every x87 tag becomes EMPTY (fpTag := FFFFH) and TOP := 0; the MMX registers are kept.
  It differs from `Mmxs.touch` in the tag word only. TOP := 0 is the processor's reading on two vendors (D410 §5), against
  x86isa's handler, which keeps TOP and stalls; the processor referees it (`hwprobe/mmx87_probe.c`). -/
  | emms
  /-- ⭐ D444 — HLT (`F4`) at CPL 3 is #GP(0) (SDM Vol. 2A HLT: "#GP(0) If the current privilege level is not 0"), and a
  user process runs at CPL 3: a FAULT, so no register, flag or byte changes and RIP stays at the HLT. At CPL 0 it waits for
  an interrupt, and the model stops with RIP past it (D636 §3). x86isa refuses
  it under both CR4 arms (D444 §1); the processor referees it (set AO, `hwprobe/hlt_probe.c`). -/
  | hlt
  /-- ⭐ D448 — RDSSPQ (`F3 REX.W 0F 1E /1`) with CET SHADOW STACKS OFF for the process, the environment this model DECLARES:
  a NOP, its destination unchanged (it is in the hint-NOP space; how glibc probes for shadow stacks). Refereed by silicon on
  both vendors (set AQ); x86isa refuses it (D447 §1). -/
  | rdssp (dst : GPR)
  /-- ⭐ D448 — INCSSPQ (`F3 REX.W 0F AE /5`) with shadow stacks OFF: #UD (SDM: CR4.CET or IA32_U_CET.SH_STK_EN is 0), a
  FAULT, so nothing changes. Silicon reads #UD on both vendors, a pre-CET processor included (set AQ). -/
  | incssp (src : GPR)
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 13 — THE PACKED SHIFTS AT AN IMMEDIATE COUNT
  (`66 0F 71/72/73 /r ib`), and the first operation in this model whose RESULT
  IS NOT A FUNCTION OF ITS OPERANDS LANE BY LANE: one count is applied to every
  lane, so the combinator `vlanes` — which pairs lane `i` of `a` with lane `i` of
  `b` — cannot express it and a unary one is introduced beside it.

  ⛔⛔ **THE COUNT SATURATES, IT DOES NOT WRAP** (SDM Vol. 2B, PSLLW: "if the
  value specified by the count operand is greater than 15 (for words), 31 (for
  doublewords), or 63 (for a quadword), then the destination operand is set to
  all 0s"; PSRAW/PSRAD: "each destination data element is filled with the initial
  value of the sign bit").  A model taking the count MODULO the lane width is the
  obvious wrong one and is bit-identical to this one on every in-range count —
  which is every count a casual vector table would contain.  Measured on the
  oracle before a line of this was written: 20 rows where the two models differ,
  and ACL2 x86isa agrees with the SDM on all 20. -/
  | vshifti (op : VShiftOp) (w : VShiftW) (dst : XmmReg) (cnt : BitVec 8)
  /-- P2 VECTOR WAVE, BATCH 13 — the packed shifts with the count in the LOW
  QUADWORD OF AN XMM REGISTER (`66 0F F1/D1/E1/F2/D2/E2/F3/D3 /r`).

  ⛔⛔ **THE COUNT IS ALL SIXTY-FOUR BITS, AND THAT IS THE WHOLE CONTENT OF THIS
  CONSTRUCTOR.**  It is a separate constructor from `vshifti` rather than a count
  OPERAND on one, for the reason `vload`/`vstore` are two: the shapes are two
  different opcodes and an operand type admitting both would represent forms no
  encoding produces.  But the semantic difference is real as well — an immediate
  count cannot exceed 255, and a register count reaching 2^32 is a case the
  immediate form CANNOT CONSTRUCT.

  ⚠️ A model reading only the count's low BYTE agrees with this one on every
  count below 256, and the corpus's own pre-state sweep produces counts far above
  that.  Measured on the oracle: at a count of 2^32 + 3 the low-byte model and
  this one differ on all eight encodable forms, and x86isa answers with this
  one. -/
  | vshiftx (op : VShiftOp) (w : VShiftW) (dst src : XmmReg)
  /-- P2 VECTOR WAVE, BATCH 13 — the packed shifts with the count loaded from
  MEMORY.  128 bits are addressed and the low quadword is the count, so this
  reuses `readMem128` exactly as `vload` does.

  ⛔⛔ **THIS DOCSTRING SAID "NO ALIGNMENT REQUIREMENT … its absence is the rule
  rather than an omission", AND IT WAS AN OMISSION** (P2 batch 14, D110).
  `psrlw xmm,m128` is SDM `Table 2-21, "Type 4 Class Exception Conditions"` — the
  same table as `pand` and as `movdqu` — and it is MOVDQU's entry that decides it:
  its operand *"may be unaligned to any alignment without causing a
  general-protection exception (#GP) to be generated"*. **An exemption is proof of
  the rule it exempts from**, and the shifts are not exempted. THE ADDRESS MUST BE
  16-BYTE ALIGNED, ELSE `#GP(0)`.

  ⛔⛔ **AND IT SURVIVED A GREEN RUN OF 78,584 CASES WITH A VECTOR POINTED
  STRAIGHT AT IT.** `psraw_m_disp` addressed `0x8(%rbx)` = 0x2008, unaligned, and
  was added in the same commit as this constructor. It passed at all 88
  pre-states — because x86isa implements the 16-byte rule in exactly one file of
  its tree and not in `pshift.lisp`, so **the model's missing check and the
  oracle's missing check are the same omission**. ⇒ 🔑 TWO DEFECTS THAT CANCEL
  SURVIVE EVERY GREEN RUN THAT COMPARES THEM TO EACH OTHER; a differential is
  blind to exactly the errors its two sides share, and nothing inside it can
  report that.

  ⚠️ AND THE SENTENCE IT CITED IS STILL TRUE WHERE IT WAS WRITTEN. `vmovsld` does
  state no alignment requirement: `movss`/`movsd` are SCALAR, a 4- or 8-byte
  operand in exception Type 5, with no 16-byte rule to break. What was wrong was
  carrying that sentence ACROSS a class boundary — from a scalar form to a
  128-bit one — because the two arms look alike.

  ⭐ IT IS BUILT RATHER THAN DECLINED, and the reason is measured: this shape is
  **305 of the group's 35,704 corpus instructions (0.85%)**, which is small — but
  the census counts by MNEMONIC and would have counted all 35,704 as covered
  either way, so declining it would have been an over-claim of exactly 0.85% that
  no gate in this repository could see. -/
  | vshiftm (op : VShiftOp) (w : VShiftW) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 13 — `pslldq` / `psrldq` (`66 0F 73 /7 ib`,
  `/3 ib`), WHICH ARE NOT PACKED AT ALL.

  ⛔ THEY SHIFT THE WHOLE 128-BIT REGISTER BY WHOLE BYTES, crossing every lane
  boundary — the one thing the word "packed" promises does not happen.  They wear
  a `p` prefix and sit at the same opcode byte as `psllq`/`psrlq`, distinguished
  only by the ModRM `/r` field, which is exactly why they are the two forms most
  likely to be modelled by analogy with their neighbours and be wrong.

  ⚠️ THE COUNT IS IN BYTES AND SATURATES AT 16, not at 128: `pslldq $0x14` zeroes
  the register (measured on the oracle, and objdump prints the all-`zero` shuffle
  comment itself).  There is no register or memory count shape — the SDM gives
  the immediate alone — and the corpus agrees: 0 of the 4,786 `pslldq`/`psrldq`
  instructions in it use anything but an immediate. -/
  | vshiftdq (left : Bool) (dst : XmmReg) (cnt : BitVec 8)
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 14 — THE PERMUTE GROUP, REGISTER SOURCE
  (`66/F2/F3 0F 70 /r ib`).

  ⚠️ **`dst` AND `src` ARE TWO REGISTERS AND THE DESTINATION IS NEVER READ**,
  which is a departure from every packed constructor before it: `vbin` and
  `vshifti`/`vshiftx` are read-modify-writes on `dst`.  A model that reused that
  shape — one register, permuted in place — is bit-identical to this one on every
  vector whose destination is its own source, and this repository has already
  paid for the register-field version of that mistake once (batch 5's
  `movdqa`, where every vector read xmm1 into xmm0 and a model ignoring the
  fields agreed on all of them).  `pshufd_x2x3` below is what forbids it. -/
  | vshuf  (k : VShufKind) (dst src : XmmReg) (sel : BitVec 8)
  /-- ⭐⭐ P2 VECTOR WAVE, BATCH 14 — THE PERMUTE GROUP, MEMORY SOURCE
  (`66/F2/F3 0F 70 /r ib` with a memory ModRM).

  ⛔⛔ **THE ADDRESS MUST BE 16-BYTE ALIGNED, ELSE `#GP(0)`** — and this is the
  rule `Op.vshiftm` was written WITHOUT, which was a defect and is repaired in
  this batch (D110).  The chain is the SDM's own, not a reading of one page:
  PSHUFD, PAND and MOVDQU are all `Table 2-21, "Type 4 Class Exception
  Conditions"`, and MOVDQU's entry states that its operand *"may be unaligned to
  any alignment without causing a general-protection exception (#GP) to be
  generated"*.  **An exemption is proof of the rule it exempts from**: Type 4
  carries a 16-byte `#GP` for every member not so exempted, and `pshufd` is not.

  ⚠️ **NO VECTOR CAN VALIDATE THIS, AND THAT IS MEASURED RATHER THAN ASSUMED.**
  ACL2 x86isa implements the check in exactly one file of its whole tree
  (`logical.lisp`, the legacy `pand`/`por`/`pxor`), so it REFUSES `pand
  8(%rbx),%xmm0` at all 88 pre-states and EXECUTES `pshufd 8(%rbx),%xmm0` at all
  88 — one exception class, two answers.  A vector here would be a one-sided
  refusal in every pre-state, which `classify` rightly calls `refusal` and counts
  UNEXPLAINED.  So the rule is a THEOREM (`vshufm_unaligned_faults`,
  `vshiftm_unaligned_faults`), exactly as D91 made `vload`'s, and the route by
  which it becomes differentially validatable is named and priced: the `vbin`
  memory shape, where the oracle DOES check. -/
  | vshufm (k : VShufKind) (dst : XmmReg) (ea : Ea) (sel : BitVec 8)
  /-- ⭐⭐⭐ P2 BATCH 37 — `SHUFPS`/`SHUFPD` between registers (`0F C6 /r ib`,
  `66 0F C6 /r ib`).  See `VShufpKind` for why this is not `Op.vshuf` at a new
  kind: these read BOTH operands, and `vshufApply` takes one source.

  ⚠️ THE DESTINATION IS READ AS WELL AS WRITTEN, which no other shuffle here does
  — `Op.vshuf`'s destination is overwritten without being consulted.  So a frame
  lemma or a wrong model that treats the destination as write-only is wrong for
  this constructor and right for that one. -/
  | vshufp  (k : VShufpKind) (dst src : XmmReg) (sel : BitVec 8)
  /-- ⭐⭐ P2 BATCH 37 — the same at a 128-bit MEMORY source, with the Type-4
  16-byte `#GP` every other 128-bit memory operand in this model carries (D110).
  ⚠️ The DESTINATION register is still read; only the SOURCE moves to memory. -/
  | vshufpm (k : VShufpKind) (dst : XmmReg) (ea : Ea) (sel : BitVec 8)
  /-- D336 (V1b): PSHUFB between registers (`66 0F 38 00 /r`, SDM Vol. 2B PSHUFB) —
  each result byte is the destination's ORIGINAL byte indexed by the low four bits
  of the source's matching control byte, or zero when that control byte's bit 7 is
  set.  ⚠️ The destination is the DATA and the source the CONTROL: the operand
  order is not symmetric.  x86isa refuses it; `hwprobe/` referees it (D336). -/
  | vshufb (dst src : XmmReg)
  /-- D336 (V1b): PSHUFB with a 128-bit memory control, Exception Type 4 — a
  misaligned address is `#GP(0)` (D110's rule, as `vshufm`). -/
  | vshufbm (dst : XmmReg) (ea : Ea)
  /-- D336 (V1b): PALIGNR between registers (`66 0F 3A 0F /r ib`, SDM Vol. 2B
  PALIGNR) — the 256-bit concatenation `DEST:SRC` shifted right by `imm × 8` bits,
  low 128 kept.  `imm` 16 returns the destination, ≥ 32 returns zero. -/
  | valignr (dst src : XmmReg) (imm : BitVec 8)
  /-- D336 (V1b): PALIGNR with a 128-bit memory source (the LOW half of the
  concatenation), Exception Type 4 alignment. -/
  | valignrm (dst : XmmReg) (ea : Ea) (imm : BitVec 8)
  /-- D336 (V1b): PINSRD (`.d`, `66 0F 3A 22 /r ib`) and PINSRQ (`.q`, `66 REX.W 0F 3A
  22 /r ib`) (SDM Vol. 2B PINSRB/PINSRD/PINSRQ) — the `sz`-bit `src` (a GPR or a
  memory operand) replaces lane `imm[1:0]` (`.d`) or `imm[0]` (`.q`) of `dst`;
  the other lanes keep their values.  Type 5: no alignment requirement.  D415: `.b` is
  PINSRB (`66 0F 3A 20`, lane `imm[3:0]`) and `.w` PINSRW (`66 0F C4`, lane `imm[2:0]`).
  An immediate `src`, and a high-byte register (no encoding names one here), are refused. -/
  | vinsr (sz : Size) (dst : XmmReg) (src : Operand) (imm : BitVec 8)
  /-- D336 (V1b): PEXTRD (`.d`, `66 0F 3A 16 /r ib`) and PEXTRQ (`.q`, `66 REX.W 0F 3A
  16 /r ib`) (SDM Vol. 2B PEXTRB/PEXTRD/PEXTRQ) — lane `imm[1:0]` (`.d`) or `imm[0]`
  (`.q`) of `src`.  At a register `.d` zero-extends to 64 bits (SDM Vol. 1
  §3.4.1.1), as every 32-bit GPR write in this model does.  D362: `dst` is an
  `Operand`, as `.vinsr`'s source is; at memory the lane is written to its
  `sz.bits / 8` bytes and nothing else (Type 5: no alignment requirement).  An
  immediate `dst` is refused.  D415: `.b` is PEXTRB (`66 0F 3A 14`) and `.w` PEXTRW (`66 0F C5`
  at a register, `66 0F 3A 15` at a register or m16: one instruction at two encodings); at a
  register their lane is ZERO-EXTENDED ("the upper bits of r32 or r64 are zeroed"), never
  merged as an 8- or 16-bit GPR write would merge it.  ⭐ D437 F8 (A): `ps` is EXTRACTPS (`66 0F 3A 17 /r ib`), PEXTRD's
  result bit for bit (the dword at imm8 1:0, imm8 7:2 ignored; a GPR zero-extended; m32 four bytes, no alignment), so
  it is read only by the mnemonic, `vexins128`'s `fp` reason; meaningful at `.d` alone (no encoding sets it elsewhere). -/
  | vextr (ps : Bool) (sz : Size) (dst : Operand) (src : XmmReg) (imm : BitVec 8)
  /-- D338 (V2): SHA256MSG1 / SHA256MSG2 / SHA256RNDS2 between registers (SDM Vol. 2B;
  `NP 0F 38 CC/CD/CB /r`) — `dst` is SRC1 and the destination, `src` is SRC2.
  ⚠️ The operand order is NOT symmetric for any kind, and `.rnds2` also reads XMM0
  (WK0 = XMM0[31:0], WK1 = XMM0[63:32]) — implicitly, so `dst` may itself be XMM0.
  No flag is written.  x86isa refuses all three; `hwprobe/` referees them (D338). -/
  | vsha (k : ShaKind) (dst src : XmmReg)
  /-- D338 (V2): the same with a 128-bit memory SRC2, Exception Type 4 — a misaligned
  address is `#GP(0)` (D110's rule, as `vshufbm`). -/
  | vsham (k : ShaKind) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 15 — THE PACKED BINARY GROUP AT A MEMORY SOURCE
  (`66 0F ..` with a memory ModRM), the second operand shape of the nineteen
  operations `Op.vbin` has carried since batches 5 and 7.

  ⛔⛔ **THIS BATCH ADDS NO CENSUS COVERAGE AND THAT IS THE POINT: IT REMOVES AN
  OVER-CLAIM.**  The census counts by MNEMONIC, so all 182,286 instructions of
  these nineteen are ALREADY counted as covered — including the **7,705** whose
  source is memory, which this model could not execute at all.  A gain of zero in
  the published number and a removal of 4.63% of a silent lie is exactly the
  trade `Op.vshiftm` made at 0.85% (D107), one order of magnitude up.

  ⭐⭐ **AND IT MAKES THE 16-BYTE `#GP` DIFFERENTIALLY VALIDATABLE FOR THE FIRST
  TIME IN THIS REPOSITORY.**  D91 recorded that no vector could test the rule
  because the oracle executes where this model faults; D110 found why — x86isa
  implements the check in exactly ONE file of its tree.  That file is
  `logical.lisp`, and it implements `pand`/`por`/`pxor`.  So at those three
  mnemonics an unaligned m128 is refused by BOTH models, `bothRefused` reports
  agreement, and the rule is finally carried by a RUN and not only by a theorem.
  ⚠️ At the other sixteen it is still theorem-only, and the split is not a
  judgement call: it is which x86isa source file implements the instruction.

  ⭐ THE SPLIT WAS PREDICTED BEFORE IT WAS MEASURED, from reading x86isa's files
  rather than from running it — `por 8(%rbx)` refuses at all 88 pre-states,
  `paddd`, `psubw` and `punpcklbw` at the same address execute at all 88. -/
  | vbinm (k : VBinKind) (dst : XmmReg) (ea : Ea)
  /-- ⭐⭐ V5 (D343) — every VEX.128 form, nested: see `VexOp`.  `vaes` (legacy SSE AES) stays
  here; it is not VEX-encoded. -/
  | vex (v : VexOp)
  /-- ⭐⭐⭐ Z1-2 (D483): every EVEX form, nested: see `EvexOp`. -/
  | evex (e : EvexOp)
  /-- ⭐⭐ Z4-B (D556): an EVEX form with EVEX.b set on its MEMORY SOURCE, the `{1toN}` spelling: ONE element of the
  row's broadcast width (`EvexOp.elem`, Z4-0) is read at the address and every element of the source is that value.
  A form whose row has no broadcast, or that has no memory source, is #UD (`stepEvexBcst`). -/
  | evexb (e : EvexOp)
  /-- ⭐⭐ Z4-R (D557): an EVEX form with EVEX.b set on a REGISTER form, the `{er}` spelling: `rc` (MXCSR.RC's encoding,
  00 nearest, 01 down, 10 up, 11 toward zero; EVEX.L'L) rounds the form in place of MXCSR.RC, and every exception is
  suppressed (SAE: no flag written, no #XM). A form that takes no embedded rounding is #UD (`stepEvexRnd`). -/
  | evexr (rc : BitVec 2) (e : EvexOp)
  /-- ⭐⭐ Z2-8 (D584): an EVEX form with EVEX.b set on a REGISTER form that takes no embedded rounding, the `{sae}` spelling:
  every exception is suppressed (no flag written, no #XM) and MXCSR.RC stays what it was. A form that takes no `{sae}` is
  #UD (`stepEvexSae`). -/
  | evexs (e : EvexOp)
  /-- ⭐⭐ Z2-3a (D571): an EVEX form under an opmask, the `{%k}` and `{%k}{z}` spellings: EVEX.aaa names `k` (never k0,
  which means unmasked) and EVEX.z is `z`. Element i of the destination takes the form's result where bit i of `k` is set,
  and otherwise keeps its old value (merge) or is zeroed (`z`), at the form's MASK width (`EvexOp.elem`, Z4-0). Stepped by
  `stepEvexMask` over `stepEvex`, which is not touched. -/
  | evexk (k : KReg) (z : Bool) (e : EvexOp)
  /-- ⭐⭐ Z2-12 (D589): an EVEX form under an opmask AND a modifier (`EvexMod`), as `{1to16}, … {%k}` or `{rn-sae}, … {%k}{z}`: the form's result
  under the modifier, then `evexk`'s select. Stepped by `stepEvexMaskMod` over the modifier's own step, none of which is touched. -/
  | evexkm (k : KReg) (z : Bool) (md : EvexMod) (e : EvexOp)
  /-- ⭐⭐ Z2-13 (D592): a broadcast in a result into a mask or in a select (`KBcst`), as `vptestmd (mem){1to8}, %ymm, %k`. Stepped by `stepKBcst`
  over `stepKCmp` and `stepKSel`, neither touched. -/
  | kbcst (f : KBcst)
  /-- ⭐⭐ Z2-1 (D567): an opmask form (`KOp`): the moves, the logic, the shifts, the unpacks and the flag tests. -/
  | kop (k : KOp)
  /-- ⭐⭐ D642 (row 309, Stage 3a): an x87 form (`X87Op`), stepped by `X87Op.stepX87`. -/
  | x87 (k : X87Op)
  /-- ⭐⭐ Z2-4a (D573): a result into a mask (`KCmp`) under write mask `wm` (k0: unmasked, EVEX.aaa = 0). -/
  | kcmp (wm : KReg) (c : KCmp)
  /-- ⭐⭐ Z2-5a (D574): a blend selected by a mask, or a mask into a vector (`KSel`), under write mask `wm` (k0: none,
  EVEX.aaa = 0) and `z` (EVEX.z, zero-masking). -/
  | ksel (wm : KReg) (z : Bool) (c : KSel)
  /-- ⭐⭐ V4 (D342) — AESENC / AESENCLAST between registers (legacy SSE, `66 0F 38 DC/DD /r`):
  `dst := round(dst, src)`, the destination the STATE and `src` the round key; bits 255:128 of
  the destination's YMM register are PRESERVED (`setXmm`).  No flag is written.  x86isa refuses
  both; `hwprobe/` referees them (D342).  Register form only. -/
  | vaes (k : AesKind) (dst src : XmmReg)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ⭐⭐ D404 d1 — the kinds given an MMX meaning: originally the differential lane-wise kinds and low unpacks
(MMX(a, b) = low64(XMM(zext a, zext b))), later extended with `punpckh*`/`pack*` (via `mmxApply`'s 64-bit placement,
D404 d2 / D409) and the silicon-refereed MMX kinds (D405, D407, D408, D414). -/
def VBinKind.mmxTaken : VBinKind → Bool
  | .addb | .addw | .addd | .subb | .subw | .subd
  | .xor | .and | .or | .andn
  | .cmpeqb | .cmpeqw | .cmpeqd | .cmpgtb | .cmpgtw | .cmpgtd
  | .unpcklb | .unpcklw | .unpckld => true
  -- ⭐ D404 d2: the high unpacks and the pack, through their own placement in `mmxApply`.
  | .unpckhb | .unpckhw | .unpckhd | .packuswb => true
  -- ⭐ D405: the MMX twins of the processor-refereed rows (lane-wise, so `mmxApply`'s default rule).
  | .mullw | .mulhw | .addsw | .subsw | .subusb | .subusw | .maddwd => true
  -- ⭐ D407: the MMX forms x86isa cannot execute either (no handler), refereed by a processor; lane-wise or per-quadword,
  -- so `mmxApply`'s default rule (low64 of the XMM function on zero-extended operands) is exact (D407 §2).
  | .maxsw | .sadbw | .avgb => true
  -- ⭐ D408: five more with no x86isa handler, lane-wise on words (pmaddubsw pairs two bytes inside its word), so the same
  -- default rule is exact (D408 §2). Refereed by a processor, `Tests.AnchorsMmxSilB`.
  | .minsw | .avgw | .mulhrsw | .maddubsw | .mulhuw => true
  -- ⭐ D409: the six MMX forms x86isa EXECUTES (a differential batch). The two packs take `packuswb`'s placement in
  -- `mmxApply` (D404 §5); the other four are lane-wise, so the default rule is exact.
  | .packssdw | .packsswb | .addusb | .addusw | .addsb | .subsb => true
  -- ⭐ D414: D411 §1's part C at %mm, refereed by a processor (`mk_mmxsil_rows.py --set-e`); lane-wise, so the default
  -- rule is exact (a zero-extended SRC lane is 0, and psign writes 0 there, above bit 63).
  | .minub | .maxub | .signw => true
  | _ => false

/-- ⭐ D409 — THE XMM GATE: the kinds whose legacy-SSE XMM forms (`Op.vbin`, `Op.vbinm`) are given a meaning; every other
kind is REFUSED there (`illegalOperands`). `vbinApply` computes every kind, and the coverage roster is a hand list, so
without this a kind added for its MMX form would silently give the model an XMM form no row lists and no referee has run.
The 60 kinds before D409, each with an XMM form a referee runs (the differential's `tableP0` rows or the processor's
`siliconTable` rows); D409's five were absent until D419.

⭐ D419 — D409's five joined, refereed by a processor (`mk_simda_rows.py --set-e`), making the list EXHAUSTIVE with no
`_ => false` arm (Lean rejects a redundant alternative). That is a stronger gate than the default it replaced: a kind
added later no longer falls silently to `false`, it is a missing case here, and the build stops until its author decides
whether its XMM form has a referee. Five later kinds return `false` here (`.shufb` D423, `.permilps` D431, `.cmpgtq`/
`.maxsb`/`.cmpeqq` D441), so `step_vbin_not_xmm_taken` is live again. The D409 differential vectors and mutant arm were
retired at D419 §8 when the gate had no member. -/
def VBinKind.xmmTaken : VBinKind → Bool
  -- D419: D409's five, refereed by silicon (`mk_simda_rows.py --set-e`, `Tests.AnchorsSimdE`).
  | .addsb | .addusb | .addusw | .subsb | .packsswb
  | .addb | .addw | .addd | .addq | .subb | .subw | .subd | .subq
  | .xor | .and | .or
  | .unpcklb | .unpcklw | .unpckld | .unpcklq | .unpckhb | .unpckhw | .unpckhd | .unpckhq
  | .unpcklps | .unpckhps | .unpcklpd | .unpckhpd
  | .cmpeqb | .cmpeqw | .cmpeqd | .cmpgtb | .cmpgtw | .cmpgtd
  | .packuswb
  | .andn | .andnps | .andnpd | .andps | .andpd | .orps | .orpd | .xorps | .xorpd
  | .minps | .maxps
  -- D437 F4 (A): MINPD / MAXPD, refereed by the differential (x86isa executes both under CR4_ON, D437 §1).
  | .minpd | .maxpd
  | .maddwd | .maddubsw | .mullw | .mulhrsw | .muludq
  | .addsw | .subusw | .subusb | .maxsw | .sadbw | .packssdw
  | .minsw | .mulhw | .mulhuw | .avgb
  | .mulld
  | .subsw | .avgw | .muldq
  -- D414: D411 §1's part C, refereed by silicon (`mk_simda_rows.py --set-d`).
  | .minub | .maxub | .minuw | .maxuw | .minsd | .maxsd | .minud | .maxud | .signb | .signw | .signd
  -- D420: refereed by silicon (`mk_simda_rows.py --set-f`).
  | .haddw | .haddd => true
  -- D431 (F3 (A)): PACKUSDW, refereed by silicon (`mk_vexsilac_rows.py`) at the register form AND the aligned m128 this
  -- gate also takes through `vbinm`.
  | .packusdw => true
  -- ⭐ D423: NOT at `%xmm`, by decision: legacy PSHUFB is `Op.vshufb`, so `vbin .shufb` would be a second spelling no
  -- encoding selects. The XMM gate has a member again, and this line is where its author had to say so (D419).
  | .shufb => false
  -- D431 (F2 (A)): VPERMILPS has no legacy encoding at all.
  | .permilps => false
  -- ⭐ D441: legacy PHADDSW is set AN's; legacy PCMPGTQ and PMAXSB have no demand and no row, so they are not taken.
  | .haddsw => true
  | .cmpgtq | .maxsb => false
  -- ⭐ D441 §13: legacy PCMPEQQ is REFUSED by x86isa under both CR4 settings and no demand asks for it, so it is not taken.
  | .cmpeqq => false

/-- ⭐⭐ V3 (D341, D339) — the packed binary kinds whose VEX.128 register twin is TAKEN:
integer add/sub, the bitwise group, and the integer compares.  Exactly the twins the
oracle executes (D339 measured the other VEX twins REFUSED), so the differential can
referee every one. -/
def VBinKind.vexTaken : VBinKind → Bool
  | .addb | .addw | .addd | .addq | .subb | .subw | .subd | .subq => true
  | .xor | .and | .or | .andn | .andnps | .andnpd => true
  | .andps | .andpd | .orps | .orpd | .xorps | .xorpd => true
  | .cmpeqb | .cmpeqw | .cmpeqd | .cmpgtb | .cmpgtw | .cmpgtd => true
  -- ⭐ D441 §13: VPCMPEQQ at VEX.128 and VEX.256, register form; x86isa executes both (and the VEX.128 m128, which no
  -- demand reads, so `vexMemTaken` does not list it).
  | .cmpeqq => true
  | _ => false

/-- ⭐⭐ V7 (D345) — the packed binary kinds whose VEX.128 and VEX.256 register twins are taken on
SILICON's word, not the oracle's: x86isa refuses all eight encodings (D345 P1), and `hwprobe/`
referees them.  Kept apart from `vexTaken`, which records what the DIFFERENTIAL tests.  Each is
lane-wise within 128 bits (the unpacks and PACKUSWB never cross a lane), so `vexbin256`'s per-lane
rule is the whole rule for them too.

⭐⭐ V8b (D348) adds four D335 kinds on the same word: x86isa refuses their eight register encodings
(D348 P1) and `hwprobe/` (`vexsilb`) referees them.  Each is lane-wise within 128 bits too: PMADDWD,
PMULHRSW and PMADDUBSW combine adjacent elements of one lane, and PACKSSDW packs each lane's two
sources into that lane (the SDM's VEX.256 pseudo-code), so `vexbin256`'s per-lane rule is theirs.
`vbinApply` already gives each its legacy function with `src1` in the destination's place, which is
where PMADDUBSW's UNSIGNED bytes and PACKSSDW's low words come from (SDM Vol. 2B). -/
def VBinKind.vexSilTaken : VBinKind → Bool
  | .unpcklb | .unpcklw | .unpckhw | .packuswb => true
  | .maddwd | .mulhrsw | .maddubsw | .packssdw => true
  -- ⭐⭐ D374: the remaining seven D335 kinds and D373's four, on the same word (x86isa refuses all their
  -- encodings, D374 P1; `hwprobe/` `vexsilg` referees them).  Each is element- or quadword-wise within a lane.
  | .addsw | .maxsw | .subusb | .sadbw | .mullw | .subusw | .muludq => true
  | .minsw | .avgb | .mulhw | .mulhuw => true
  -- ⭐⭐ D379: `vpmulld`, at VEX.128 and VEX.256 (x86isa refuses both, D379 P1; `vexsilj` referees them).
  | .mulld => true
  -- ⭐⭐ D384: wave E's three, at VEX.128 and VEX.256 (x86isa refuses all six, D384 P1; `vexsilk` referees them).
  | .subsw | .avgw | .muldq => true
  -- ⭐⭐ D393: wave F, the five unpacks D345 left, at VEX.128 and VEX.256 (x86isa refuses all ten, D393 P1; `vexsill`
  -- referees them).  Their lanes are the legacy ones (`vbinApply`'s `vunpack`), so nothing new is computed.
  | .unpckld | .unpcklq | .unpckhb | .unpckhd | .unpckhq => true
  -- D414: set D's VEX twins, refereed by silicon (`mk_vexsiln_rows.py`).
  | .minub | .maxub | .minuw | .maxuw | .minsd | .maxsd | .minud | .maxud | .signb | .signw | .signd => true
  -- ⭐ D420: VPHADDW/VPHADDD at VEX.128 and VEX.256, refereed by silicon (`mk_vexsilr_rows.py`). Each 128-bit lane is
  -- the legacy rule on the sources' same lane (SDM VPHADDW ymm), so `vexbin256`'s per-lane rule is the whole rule.
  | .haddw | .haddd => true
  -- ⭐ D422: the VEX twins of D419's five, refereed by silicon (`mk_vexsilt_rows.py`). VPACKSSWB at VEX.256 packs EACH
  -- lane's two sources into that lane (the SDM's pseudo-code), as VPACKUSWB and VPACKSSDW do, so the per-lane rule holds.
  | .addsb | .addusb | .addusw | .subsb | .packsswb => true
  -- ⭐ D423: VPSHUFB at VEX.256 (and a second VEX.128 spelling), refereed by silicon (`mk_vexsilu_rows.py`); each control
  -- byte indexes its own lane, so `vexbin256`'s per-lane rule is the whole rule.
  | .shufb => true
  -- ⭐ D428 (F2): the FP unpacks at VEX.128 and VEX.256, refereed by silicon (`mk_vexsilz_rows.py`); each lane interleaves
  -- its own halves (SDM VUNPCKLPS ymm), so the per-lane rule is the whole rule.
  | .unpcklps | .unpckhps | .unpcklpd | .unpckhpd => true
  -- ⭐ D431: VPERMILPS (variable) and VPACKUSDW at VEX.128 and VEX.256, refereed by silicon (`mk_vexsilac_rows.py`); each
  -- lane selects or packs only its own sources, so the per-lane rule is the whole rule.
  | .permilps | .packusdw => true
  -- ⭐ D437 F4 (A): VMINPS / VMINPD / VMAXPS / VMAXPD at VEX.128 and VEX.256, refereed by silicon (set AK2,
  -- `mk_resfp_rows.py`). Each lane is the legacy lane rule with SRC1 first; `vexbin`/`vexbin256` route them through
  -- `withSimd` (the flags LANE-OR, over both halves at VEX.256), as the legacy `vbin` does since D432.
  | .minps | .maxps | .minpd | .maxpd => true
  -- ⭐ D441: VPHADDSW (VEX.128, VEX.256), VPCMPGTQ and VPMAXSB (VEX.256), refereed by silicon (set AN, `mk_tail_rows.py`).
  -- VPCMPGTQ/VPMAXSB at VEX.128 apply the same lane rule through `setXmmVex128` and are not read on silicon.
  | .haddsw | .cmpgtq | .maxsb => true
  | _ => false

/-- ⭐ V4 (D342) — the packed binary kinds whose VEX MEMORY twins (`vexbinm`, and since V9a `vexbinm256`) are
taken on the DIFFERENTIAL's word. D342 took `vpxor`'s VEX.128 one alone; ⭐⭐ V9a (D353) takes all 26 kinds of
`vexTaken`, at VEX.128 and VEX.256: the oracle executes all 52 encodings (`oracle_availability.py`, 88 of 88).
Written as its own list rather than as `vexTaken`, so a kind added for its REGISTER twin does not silently gain
a memory twin nobody tested. -/
def VBinKind.vexMemTaken : VBinKind → Bool
  | .addb | .addw | .addd | .addq | .subb | .subw | .subd | .subq => true
  | .xor | .and | .or | .andn | .andnps | .andnpd => true
  | .andps | .andpd | .orps | .orpd | .xorps | .xorpd => true
  | .cmpeqb | .cmpeqw | .cmpeqd | .cmpgtb | .cmpgtw | .cmpgtd => true
  | _ => false

/-- ⭐⭐ V8c (D350) — the packed binary kinds whose VEX MEMORY twins (VEX.128 `vexbinm` and VEX.256 `vexbinm256`)
are taken on SILICON's word: x86isa refuses all eight encodings (D350 P1) while it executes `vpxor m,xmm` in the
same run, and `hwprobe/` (`vexsilc`) referees them, at aligned and odd offsets.  Kept apart from `vexMemTaken`,
which records what the DIFFERENTIAL tests. -/
def VBinKind.vexSilMemTaken : VBinKind → Bool
  | .maddwd | .mulhrsw | .maddubsw | .packssdw => true
  -- ⭐⭐ V10 (D361): the four V7 register kinds' memory twins, on the same word (x86isa refuses them, D361 P1).
  | .unpcklb | .unpcklw | .unpckhw | .packuswb => true
  -- ⭐⭐ D374: the same eleven kinds' memory twins, on the same word.
  | .addsw | .maxsw | .subusb | .sadbw | .mullw | .subusw | .muludq => true
  | .minsw | .avgb | .mulhw | .mulhuw => true
  -- ⭐⭐ D379: `vpmulld`'s memory twins, on the same word.
  | .mulld => true
  -- ⭐⭐ D384: wave E's memory twins, on the same word.
  | .subsw | .avgw | .muldq => true
  -- ⭐⭐ D393: wave F's memory twins, on the same word.
  | .unpckld | .unpcklq | .unpckhb | .unpckhd | .unpckhq => true
  -- D414: set D's VEX twins, refereed by silicon (`mk_vexsiln_rows.py`).
  | .minub | .maxub | .minuw | .maxuw | .minsd | .maxsd | .minud | .maxud | .signb | .signw | .signd => true
  -- D420: their memory twins, on the same word (set R's memory rows, aligned and odd offsets).
  | .haddw | .haddd => true
  -- D422: their memory twins, on the same word (set T's memory rows).
  | .addsb | .addusb | .addusw | .subsb | .packsswb => true
  -- D423: VPSHUFB's m256 (and m128) control, on the same word (set U's memory rows, aligned and odd offsets).
  | .shufb => true
  -- D428: the FP unpacks' memory twins, on the same word (set Z's memory rows).
  | .unpcklps | .unpckhps | .unpcklpd | .unpckhpd => true
  -- D431: VPERMILPS's memory twins (the control from memory), on the same word (set AC's memory rows). VPACKUSDW's are
  -- NOT taken: no demand, and set AC does not probe them.
  | .permilps => true
  | _ => false

/-- ⭐ V8c (D350), widened by D425 — the low `sz` element of `x` replicated into every `sz` element of 128 bits
(VPBROADCASTB/W/D/Q's lane). Written out per width rather than folded, so `.d` is V8c's `d ++ d ++ d ++ d` term
exactly (D425 prediction 5: AnchorsVexSilC's kernel reading must not move). -/
def bcast (sz : Size) (x : BitVec 64) : BitVec 128 :=
  match sz with
  | .b => let e := x.setWidth 8; let h := e ++ e ++ e ++ e; h ++ h ++ h ++ h
  | .w => let e := x.setWidth 16; let h := e ++ e ++ e ++ e; h ++ h
  | .d => let d := x.setWidth 32; d ++ d ++ d ++ d
  | .q => let e := x.setWidth 64; e ++ e

/-- P1 BATCH 14: which (kind, width) pairs of the bit-counting group EXIST.

⭐ Written as DATA beside the AST rather than as a chain of `halt` branches
inside `step`, so that "which forms this model declines, and why" is a table a
theorem can read — `Tests/Coverage.lean` asserts the exact set, and the six
declined pairs are declined by an encoding fact rather than by an omission
nobody re-checks.

`blsi` is VEX-encoded and VEX.W selects 32 or 64, so it has no 16-bit form; none
of the six has an 8-bit form. -/
def bitcntEncodable : BitCntKind → Size → Bool
  | .blsi, sz => sz == .d || sz == .q
  | _,     sz => sz != .b


/-- P1 BATCH 17: which widths IMUL's two- and three-operand shapes EXIST at,
written as data beside the AST for the reason `bitcntEncodable` is.

⚠️ IT LOOKS LIKE `bitcntEncodable` AND IT SAYS THE SAME KIND OF THING — a form
with no encoding — which is the resemblance batch 16 had to disclaim about
`repApplies`, where it did NOT.  Here the resemblance is real: `imul %cl` is a
one-operand `.muldiv` and `imulb %cl, %al` does not assemble at all. -/
def imulrEncodable (sz : Size) : Bool := sz != .b

/-- P1 BATCH 18: the double shifts have no 8-bit encoding.  `0F A4`/`A5`/`AC`/
`AD` take a 16-, 32- or 64-bit operand and there is no byte form at all — the
same shape of fact as `imulrEncodable`, written the same way. -/
def dshiftEncodable (sz : Size) : Bool := sz != .b

/-- P2 VECTOR WAVE, BATCH 11: the scalar moves exist at 32 and 64 bits ONLY.
`movss` is `f3 0f 10` and `movsd` is `f2 0f 10`; there is no byte or word form —
the prefix selects the width and only two prefixes are defined for this opcode.
Written as data beside the AST for the reason `bitcntEncodable` is: "which forms
this model declines, and why" is then a table a theorem can read
(`Tests/Coverage.lean`) rather than an omission nobody re-checks. -/
def vmovsEncodable (sz : Size) : Bool := sz == .d || sz == .q

/-- ⛔ P1 BATCH 18 — THE ONE PLACE THIS MODEL DECLINES TO ANSWER FOR A DOUBLE
SHIFT, AND WHY IT IS A REFUSAL RATHER THAN A GUESS OR AN OMISSION.

At `.w` a masked count above 16 leaves the DESTINATION undefined.  When that
destination is a REGISTER the model answers with the undefined-bit oracle, and
the machinery batch 14 built for `bsf`/`bsr` carries it: `declaredUndefGPRs`
names the register, `undefinedRegs` observes it move, and their EQUALITY is the
leak check.  There is no such channel for MEMORY.  `X86.undefinedLeaked` demands
that the two opposite oracle runs agree on every watched byte, and
`undefinableFields` in the comparator is a CLOSED list of flag and register
names whose own comment names the day a memory window reaches the undefined set
as the day it must be widened.

⇒ Rather than widen the model's strongest gate as a side effect of one batch,
this model REFUSES exactly the combination that would put an oracle bit into
memory: a memory destination, at `.w`, with a masked count above 16.  Every
other double shift — every width with a register destination, and `.w` in memory
with a count that is actually defined — is answered.  The refusal is a property
of (width, destination kind, count), so it is a theorem rather than a comment:
see `Tests/Coverage.lean`.  D52. -/
def dshiftMemUndefined (sz : Size) (dstIsMem : Bool) (n : Nat) : Bool :=
  dstIsMem && sz.bits < n

/-- A DECODED instruction: an operation plus its encoded length in bytes.  See
the header on why `len` is a datum and what it costs in trust. -/
structure Instr where
  op : Op
  /-- Encoded length in bytes, given beside the AST (assembled by clang for tests). -/
  len : Nat
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ⭐⭐ EVERY OPERAND AN `Op` NAMES, WITH NO WILDCARD ARM.

⛔ THE ABSENCE OF `| _ => []` IS THE WHOLE POINT, AND IT REPLACES A THEOREM.
The first version of this function had a wildcard and a companion theorem
comparing its answer against the ENCODED BYTES (`64`/`65` prefixes) over all
784 vectors — a real second source, and it worked.  It also cost **4 200 ms of
kernel time**, the second most expensive declaration in this module, measured:
the byte half alone is 7.9 s standalone against 0.4 s for the AST half, because
`String.toList` on 784 literals is what the kernel actually spends its time on.

⇒ THE CEILING REFUSED IT AND NAMED A CHEAPER BUILD, which is the recurring shape
in this repository ([[a-gate-that-refuses-names-a-cheaper-build]]).  Exhaustive,
the completeness question is answered by the COMPILER on every build rather than
by a sweep: a thirty-seventh `Op` constructor is a compile error here and forces
whoever adds it to say whether it can carry a segment.  That is strictly stronger
than the theorem it replaces — which could only have caught a constructor some
VECTOR already used — and it costs nothing.

⚠️ The byte-side check is not lost: `seg_findings` in `scripts/check_encodings.py`
gates it, where a `%fs:` in the AT&T text, a `64`/`65` prefix in the bytes, and
the `seg` field of the AST must agree — per vector and per SEGMENT — and where
reading a string costs microseconds. -/
def opOperands : Op → List Operand
  -- ⭐ THE VECTOR FORMS NAME NO `Operand`, and that is a statement rather than a
  -- gap: `Operand` is the GPR/memory/immediate vocabulary, and an XMM register
  -- is a different register FILE, not another value in this one. A register-only
  -- vector form has no effective address, so every consumer that walks operands
  -- — the segment gate, the lock gate — correctly sees nothing to check. The day
  -- the memory forms land, THIS is the line that has to grow, and the compiler
  -- will say so.
  | .vmov .. | .vbin .. | .vcomis .. => []
  -- ⭐ AND THE MEMORY FORMS DO NAME ONE.  `Operand.mem` is how every consumer of
  -- this walk — the segment gate, the lock gate — finds an effective address, so
  -- a vector load's address is reported here exactly as a scalar one is. That is
  -- what makes `lock movdqa` #UD for free: `lockable` does not list it.
  | .vload _ _ ea | .vstore _ ea _ => [.mem ea]
  | .vloadnt _ ea => [.mem ea]
  | .vabsm _ _ ea => [.mem ea]
  | .vabs .. => []
  | .pmovxm _ _ _ ea => [.mem ea]
  | .pmovx .. => []
  | .pblendw .. => []
  -- `movhps` names an address exactly as `vload`/`vstore` do, so the segment and
  -- lock gates see it with no new rule.
  | .vloadq _ _ _ ea | .vstoreq _ _ ea _ => [.mem ea]
  -- ⚠️ Two register files and no address: the cross moves name no `Ea` at all.
  | .vmovhl .. | .vddupR .. => []
  -- V3/V4: the VEX.128 forms, nested by V5 (D343) — see `VexOp.operands`.
  | .vex v => v.operands
  | .evex e => e.operands
  | .evexb e => e.operands
  | .evexr _ e => e.operands
  | .evexs e => e.operands
  | .evexk _ _ e => e.operands
  | .evexkm _ _ _ e => e.operands
  | .kbcst f => f.operands
  | .kop k => k.operands
  | .x87 k => k.operands
  | .kcmp _ c => c.operands
  | .ksel _ _ c => c.operands
  | .vaes .. => []
  | .vddupM _ ea => [.mem ea]
  -- ⚠️ NAMED even though nothing reads it — see `Op.prefetch`.
  | .prefetch _ ea => [.mem ea]
  -- No memory operand at all: two register files, no address.
  | .vmovmsk .. => []
  | .vmovsld _ _ ea | .vmovsst _ ea _ => [.mem ea]
  | .vmovgld _ _ ea | .vmovgst _ ea _ => [.mem ea]
  -- ⭐ The GPR half IS an `Operand`; the XMM half is not. Reporting what can be
  -- reported keeps the lock and segment walks exact.
  | .vmovg _ _ _ r => [.reg r]
  -- D402: the MMX moves name their GPR or their address, as the XMM ones do.
  | .mmovg _ _ _ r => [.reg r]
  | .mmovgld _ _ ea | .mmovgst _ ea _ | .mmovqld _ ea | .mmovqst ea _ => [.mem ea]
  | .mmovq .. => []
  | .mmbin .. => []
  | .mmbinm _ _ ea => [.mem ea]
  | .mmshifti .. => []
  | .mmshiftx .. => []
  | .mmshiftm _ _ _ ea => [.mem ea]
  | .mmpshufw .. => []
  | .mmpshufwm _ ea _ => [.mem ea]
  | .mmabs .. => []
  | .mmabsm _ ea => [.mem ea]
  | .mmovmskb .. => []   -- as `vmovmsk`: two register files, no address
  | .mmovntq ea _ => [.mem ea]
  | .mxcsr _ ea => [.mem ea]
  | .mmpshufb .. | .mmpalignr .. => []
  | .mmpshufbm _ ea | .mmpalignrm _ ea _ => [.mem ea]
  | .mmpinsrw _ src _ => [src]
  | .mmpextrw .. => []   -- as `mmovmskb`: two register files, no address
  | .emms => []
  | .hlt => []
  | .rdssp .. | .incssp .. => []
  | .vmovq .. => []
  | .vmovs .. => []
  -- ⭐ P2 BATCH 13.  The immediate and register count shapes name no `Operand`
  -- (the count is an `imm8` inside the opcode's ModRM, or an XMM register, and
  -- neither is in this vocabulary); the MEMORY shape names its address, so the
  -- lock and segment walks see it exactly as `vload`'s.
  | .vshifti .. | .vshiftx .. | .vshiftdq .. => []
  | .vshiftm _ _ _ ea => [.mem ea]
  -- P2 BATCH 14: the permute group, exactly as the shifts — the register source
  -- names no `Operand` (an XMM register is a different file), the memory source
  -- names its address so the lock and segment walks see it.
  | .vshuf .. => []
  | .vshufm _ _ ea _ => [.mem ea]
  | .vshufp .. => []
  | .vshufpm _ _ ea _ => [.mem ea]
  -- D336 (V1b): the register shapes name no `Operand`; a memory source names its
  -- address; PINSRD/Q's source IS an `Operand`; so is PEXTRD/Q's destination (D362).
  | .vshufb .. | .valignr .. => []
  | .vshufbm _ ea | .valignrm _ ea _ => [.mem ea]
  | .vinsr _ _ src _ => [src]
  | .vextr _ _ dst _ _ => [dst]
  -- D338 (V2): the register shape names no `Operand` (nor does the implicit XMM0);
  -- the memory SRC2 names its address.
  | .vsha .. => []
  | .vsham _ _ ea => [.mem ea]
  -- P2 BATCH 15: the packed binary group's memory SOURCE names its address.
  | .vbinm _ _ ea => [.mem ea]
  -- P2 BATCH 38: the scalar min/max memory SOURCE names its address.
  | .vminmax .. => []
  | .vminmaxm _ _ _ ea => [.mem ea]
  | .vcomism _ _ _ ea => [.mem ea]
  -- P2 BATCH 39: the int32 source IS an `Operand` (as `vmovg`'s); the XMM half is
  -- not, and the memory source names its address.
  | .vcvtss2sd .. => []
  | .vcvtsi2 _ _ _ r => [.reg r]
  | .vcvtss2sdm _ ea => [.mem ea]
  | .vcvtsi2m _ _ _ ea => [.mem ea]
  -- P2 BATCH 40: the GPR destination IS an `Operand` (as `vmovg`'s), and the
  -- memory source names its address.
  | .vcvtt2si _ _ r _ => [.reg r]
  | .vcvtt2sim _ _ r ea => [.reg r, .mem ea]
  | .vcvt2si _ _ r _ => [.reg r]
  | .vcvt2sim _ _ r ea => [.reg r, .mem ea]
  -- SUB-GROUP B1: the scalar multiply's memory SOURCE names its address.
  | .varith .. => []
  | .varithm _ _ _ ea => [.mem ea]
  | .vsqrt .. => []
  | .vsqrtm _ _ ea => [.mem ea]
  | .vsqrtps .. | .vsqrtpd .. | .vcvtpd2ps .. => []
  | .vsqrtpsm _ ea | .vcvtpd2psm _ ea => [.mem ea]
  -- SUB-GROUP B3: the narrowing conversion's memory SOURCE names its address.
  | .vcvtsd2ss .. => []
  | .vcvtsd2ssm _ ea => [.mem ea]
  -- SUB-GROUP B5: the packed arithmetic's memory SOURCE names its address.
  | .vparith .. => []
  | .vaddsub .. => []
  | .vparithm _ _ _ ea => [.mem ea]
  -- D436: the compare and conversion memory forms name their address; MOVQ2DQ / MOVDQ2Q name nothing.
  | .vcmp .. | .vcvtpk .. | .mmovx .. => []
  -- D437: the fences, HADDPS and PTEST name no memory (all register-only or operand-less).
  | .hintop .. | .vhaddps .. | .ptest .. => []
  -- D438: the string compare's m128 names its address.
  | .pcmpstr .. => []
  | .pcmpstrm _ _ _ ea => [.mem ea]
  -- D441: ROUND* at a register source names no memory.
  | .vround .. => []
  | .mpsadbw .. | .phminposuw .. | .vblendvx .. | .xlat => []
  | .vrcp .. => []
  | .vcmpm _ _ _ _ ea | .vcvtpkm _ _ ea => [.mem ea]
  | .mov _ dst src => [dst, src]
  | .bin _ _ dst src => [dst, src]
  | .un _ _ dst => [dst]
  | .shift _ _ dst _ => [dst]
  | .lea _ _ _ => []          -- its `Ea` is collected below, not as an operand
  | .push _ src => [src]
  | .pop _ dst => [dst]
  | .jmp t => (match t with | .rel _ => [] | .indirect o => [o])
  | .jcc _ _ => []
  | .jcxz _ _ => []
  | .rot _ _ dst _ => [dst]
  | .bit _ _ dst off => [dst, off]
  | .setcc _ dst => [dst]
  | .cmov _ _ _ src => [src]
  | .call t => (match t with | .rel _ => [] | .indirect o => [o])
  | .movx _ _ _ _ src => [src]
  | .cext _ => []
  | .xchg _ a b => [a, b]
  | .bswap _ _ => []
  | .loop _ _ _ => []
  | .flagop _ => []
  | .sysflag _ => []
  | .env _ => []
  | .nop dst => dst.toList
  | .endbr64 => []
  | .ud2 => []
  | .int3 => []
  | .ud1 src => [src]
  | .ret => []
  | .leave => []
  | .shiftx _ _ _ src _ => [src]
  | .movbe _ dst src => [dst, src]
  | .bitcnt _ _ _ src => [src]
  -- the string group addresses RSI/RDI by opcode: no operand field at all, and
  -- therefore no place a segment override could be recorded in this AST.
  | .strop _ _ => []
  | .repstrop _ _ _ => []
  | .muldiv _ _ src => [src]
  | .imulr _ _ src _ => [src]
  | .adx _ _ _ src => [src]
  | .mulx _ _ _ src => [src]
  | .andn _ _ _ src => [src]
  | .bextr _ _ src _ => [src]
  | .bzhi _ _ src _ => [src]
  | .blsx _ _ _ src => [src]
  | .pbits _ _ _ _ src => [src]
  | .rorx _ _ src _ => [src]
  | .movnti _ dst _ => [dst]
  | .cmpxchg _ dst _ => [dst]
  | .xadd _ dst _ => [dst]
  | .dshift _ _ dst _ _ => [dst]
  | .cmpxchg8b dst => [dst]

/-- The effective addresses an instruction names — every memory operand's, plus
`lea`'s, which is not an operand.  ONE walk, shared by the segment theorems in
`Tests/Coverage.lean` and by the LOCK well-formedness rule below, so a
constructor added to `opOperands` reaches both. -/
def Op.eas (o : Op) : List Ea :=
  (opOperands o).filterMap (fun x => match x with | .mem e => some e | _ => none)
    ++ (match o with | .lea _ _ e => [e] | _ => [])

/-- ⭐⭐ P2 ITEM 2: THE SDM'S LOCKABLE LIST, AS DATA.

SDM Vol. 2A, "LOCK — Assert LOCK# Signal Prefix": *"The LOCK prefix can be
prepended only to the following instructions and only to those forms of the
instructions where the destination operand is a memory operand: ADD, ADC, AND,
BTC, BTR, BTS, CMPXCHG, CMPXCHG8B, CMPXCHG16B, DEC, INC, NEG, NOT, OR, SBB, SUB,
XOR, XADD, and XCHG."*  Anything else raises #UD.

⛔ THE LIST IS TRANSCRIBED FROM THE MANUAL AND NOT INFERRED FROM WHAT THIS MODEL
HAPPENS TO IMPLEMENT.  `CMPXCHG16B` is on it and is not in this roster; `MOV` is
NOT on it and is in this roster and is the form a reader would most expect to be
lockable, because `lock movq %rax, (%rbx)` looks exactly like the atomic store
somebody wants.  A list derived from "the memory-destination forms we have"
would have quietly admitted `mov`, `shl`, `sar`, the whole shift group and every
`cmp`/`test` — every one of them a #UD on real silicon.

⚠️ `XCHG` IS ON THE LIST AND IS ALSO IMPLICITLY LOCKED: with a memory operand it
asserts LOCK whether or not the prefix is written (SDM Vol. 2A, XCHG).  So an
`xchg` at memory is lock-legal with the flag set OR clear, and both spellings
are the same instruction — which is why `Op.lockable` answers about the FORM and
`Instr` carries no separate "was the prefix written" bit for it. -/
def Op.lockable : Op → Bool
  -- The arithmetic and logic group, at a memory DESTINATION.  `cmp` and `test`
  -- are deliberately NOT here: they write no destination, so there is nothing
  -- to make atomic and the manual does not list them.
  | .bin k _ dst _ => dst.isMem && (match k with
      | .add | .adc | .and | .or | .sbb | .sub | .xor => true
      | .cmp | .test => false)
  | .un k _ dst => dst.isMem && (match k with
      | .inc | .dec | .neg | .not => true)
  -- BTC/BTR/BTS are lockable; plain BT is NOT — it writes nothing.
  | .bit k _ dst _ => dst.isMem && (match k with
      | .bts | .btr | .btc => true
      | .bt => false)
  | .cmpxchg _ dst _ => dst.isMem
  | .cmpxchg8b dst => dst.isMem
  | .xadd _ dst _ => dst.isMem
  | .xchg _ a b => a.isMem || b.isMem
  | _ => false

/-- Does this operand carry a `lock`?  ⭐ It exists so a characterization theorem
over a GENERAL operand can state P2 item 2's side condition without restating the
whole instruction — `(hl : o.locked = false)` rather than a copy of the `Op` the
theorem is already about, which would be a duplicate born in agreement. -/
def Operand.locked : Operand → Bool
  | .mem e => e.lock
  | _ => false

/-- Does any operand of this form carry a `lock`?

⭐⭐ THIS IS A SECOND TRAVERSAL AND NOT A CONVENIENCE, and the measurement is
why.  `lockIllegal` was first written as `o.eas.any Ea.lock` — three list passes
(`filterMap`, `++`, `any`) that `simp` unfolds symbolically at EVERY call site,
and `step`'s guard puts one at the head of every characterization theorem in
`X86/Theorems.lean`.  Measured: **733 ms against a 540 ms ceiling**, a module
that had never been near it.  One pass over `opOperands` costs what the `simp`
set can afford; `Op.eas` stays, unmarked, for the segment theorems that want the
addresses themselves. -/
def Op.anyLocked : Op → Bool
  -- No memory operand, so no `lock` prefix can be attached; `lock movdqa` is not
  -- a form the SDM lists and `lockable` refusing it is what makes it #UD.
  | .vmov .. | .vbin .. | .vcomis .. => false
  | .vload _ _ ea | .vstore _ ea _ => ea.lock
  | .vloadnt _ ea => ea.lock
  | .vabsm _ _ ea => ea.lock
  | .vabs .. => false
  | .pmovxm _ _ _ ea => ea.lock
  | .pmovx .. => false
  | .pblendw .. => false
  | .vloadq _ _ _ ea | .vstoreq _ _ ea _ => ea.lock
  | .vmovhl .. | .vddupR .. => false
  | .vex v => v.anyLocked
  | .evex e => e.anyLocked
  | .evexb e => e.anyLocked
  | .evexr _ e => e.anyLocked
  | .evexs e => e.anyLocked
  | .evexk _ _ e => e.anyLocked
  | .evexkm _ _ _ e => e.anyLocked
  | .kbcst f => f.anyLocked
  | .kop k => k.anyLocked
  | .x87 k => k.anyLocked
  | .kcmp _ c => c.anyLocked
  | .ksel _ _ c => c.anyLocked
  | .vaes .. => false
  | .vddupM _ ea => ea.lock
  | .prefetch _ ea => ea.lock
  | .vmovmsk .. => false
  | .vmovsld _ _ ea | .vmovsst _ ea _ => ea.lock
  | .vmovgld _ _ ea | .vmovgst _ ea _ => ea.lock
  | .mmovgld _ _ ea | .mmovgst _ ea _ | .mmovqld _ ea | .mmovqst ea _ => ea.lock
  | .mmovg .. | .mmovq .. => false
  | .mmbinm _ _ ea => ea.lock
  | .mmbin .. => false
  | .mmshifti .. => false
  | .mmshiftx .. => false
  | .mmshiftm _ _ _ ea => ea.lock
  | .mmpshufw .. => false
  | .mmpshufwm _ ea _ => ea.lock
  | .mmabs .. | .mmovmskb .. => false
  | .mmabsm _ ea | .mmovntq ea _ => ea.lock
  | .mxcsr _ ea => ea.lock
  | .mmpshufb .. | .mmpalignr .. => false
  | .mmpshufbm _ ea | .mmpalignrm _ ea _ => ea.lock
  | .mmpinsrw _ src _ => src.locked
  | .mmpextrw .. => false
  | .emms => false
  | .hlt => false
  | .rdssp .. | .incssp .. => false
  | .vmovg .. | .vmovq .. | .vmovs .. => false
  -- P2 BATCH 13: `lock psrad` is not a form the SDM lists, so `lockable`
  -- refusing it is what makes it #UD — the memory shape reports its `Ea` here
  -- for the same reason `vload` does.
  | .vshifti .. | .vshiftx .. | .vshiftdq .. => false
  | .vshiftm _ _ _ ea => ea.lock
  -- P2 BATCH 14: `lock pshufd` is not a form the SDM lists.
  | .vshuf .. => false
  | .vshufm _ _ ea _ => ea.lock
  -- P2 BATCH 37: `lock shufps` is not a form the SDM lists, as for `pshufd`.
  | .vshufp .. => false
  | .vshufpm _ _ ea _ => ea.lock
  -- D336 (V1b): no SDM lock form for any of the six.
  | .vshufb .. | .valignr .. => false
  | .vshufbm _ ea | .valignrm _ ea _ => ea.lock
  | .vinsr _ _ src _ => src.locked
  | .vextr _ _ dst _ _ => dst.locked
  -- D338 (V2): no SDM lock form for any SHA-NI instruction.
  | .vsha .. => false
  | .vsham _ _ ea => ea.lock
  -- P2 BATCH 15: `lock paddd` is not a form the SDM lists.
  | .vbinm _ _ ea => ea.lock
  -- P2 BATCH 38: `lock minsd` is not a form the SDM lists.
  | .vminmax .. => false
  | .vminmaxm _ _ _ ea => ea.lock
  | .vcomism _ _ _ ea => ea.lock
  -- P2 BATCH 39: `lock cvtss2sd` is not a form the SDM lists.
  | .vcvtss2sd .. | .vcvtsi2 .. => false
  | .vcvtss2sdm _ ea => ea.lock
  | .vcvtsi2m _ _ _ ea => ea.lock
  -- P2 BATCH 40: `lock cvttsd2si` is not a form the SDM lists.
  | .vcvtt2si .. => false
  | .vcvtt2sim _ _ _ ea => ea.lock
  | .vcvt2si .. => false
  | .vcvt2sim _ _ _ ea => ea.lock
  -- SUB-GROUP B1: `lock mulsd` is not a form the SDM lists.
  | .varith .. => false
  | .varithm _ _ _ ea => ea.lock
  | .vsqrt .. => false
  | .vsqrtm _ _ ea => ea.lock
  | .vsqrtps .. | .vsqrtpd .. | .vcvtpd2ps .. => false
  | .vsqrtpsm _ ea | .vcvtpd2psm _ ea => ea.lock
  -- SUB-GROUP B3: `lock cvtsd2ss` is not a form the SDM lists.
  | .vcvtsd2ss .. => false
  | .vcvtsd2ssm _ ea => ea.lock
  -- SUB-GROUP B5: `lock mulps` is not a form the SDM lists.
  | .vparith .. => false
  | .vaddsub .. => false
  | .vparithm _ _ _ ea => ea.lock
  | .vcmp .. | .vcvtpk .. | .mmovx .. => false
  | .hintop .. | .vhaddps .. | .ptest .. => false
  | .pcmpstr .. => false
  | .pcmpstrm _ _ _ ea => ea.lock
  | .vround .. => false
  | .mpsadbw .. | .phminposuw .. | .vblendvx .. | .xlat => false
  | .vrcp .. => false
  | .vcmpm _ _ _ _ ea | .vcvtpkm _ _ ea => ea.lock
  | .mov _ dst src => dst.locked || src.locked
  | .bin _ _ dst src => dst.locked || src.locked
  | .un _ _ dst => dst.locked
  | .shift _ _ dst _ => dst.locked
  | .lea _ _ e => e.lock
  | .push _ src => src.locked
  | .pop _ dst => dst.locked
  | .jmp t => (match t with | .rel _ => false | .indirect o => o.locked)
  | .jcc _ _ => false
  | .jcxz _ _ => false
  | .rot _ _ dst _ => dst.locked
  | .bit _ _ dst off => dst.locked || off.locked
  | .setcc _ dst => dst.locked
  | .cmov _ _ _ src => src.locked
  | .call t => (match t with | .rel _ => false | .indirect o => o.locked)
  | .movx _ _ _ _ src => src.locked
  | .cext _ => false
  | .xchg _ a b => a.locked || b.locked
  | .bswap _ _ => false
  | .loop _ _ _ => false
  | .flagop _ => false
  | .sysflag _ => false
  | .env _ => false
  | .nop dst => (dst.map Operand.locked).getD false
  | .endbr64 => false
  | .ud2 => false
  | .int3 => false
  | .ud1 src => src.locked
  | .ret => false
  | .leave => false
  | .shiftx _ _ _ src _ => src.locked
  | .movbe _ dst src => dst.locked || src.locked
  | .bitcnt _ _ _ src => src.locked
  | .strop _ _ => false
  | .repstrop _ _ _ => false
  | .muldiv _ _ src => src.locked
  | .imulr _ _ src _ => src.locked
  | .adx _ _ _ src => src.locked
  | .mulx _ _ _ src => src.locked
  | .andn _ _ _ src => src.locked
  | .bextr _ _ src _ => src.locked
  | .bzhi _ _ src _ => src.locked
  | .blsx _ _ _ src => src.locked
  | .pbits _ _ _ _ src => src.locked
  | .rorx _ _ src _ => src.locked
  | .movnti _ dst _ => dst.locked
  | .cmpxchg _ dst _ => dst.locked
  | .xadd _ dst _ => dst.locked
  | .dshift _ _ dst _ _ => dst.locked
  | .cmpxchg8b dst => dst.locked

/-- Z1-2 (D483)'s EVEX split, lifted by Z4-B (D556) so that `Op.evex` and `Op.evexb` share ONE walk over the 87 arms
(a second `cases e` would have doubled this proof's kernel cost for an identical goal). -/
theorem EvexOp.anyLocked_eq (e : EvexOp) : e.anyLocked = e.operands.any Operand.locked := by
  cases e <;> simp [EvexOp.anyLocked, EvexOp.operands, Operand.locked]

/-- Z2-1 (D567): `KOp.anyLocked` is the walk over `KOp.operands`, as `EvexOp.anyLocked_eq` is for EVEX. -/
theorem KOp.anyLocked_eq (k : KOp) : k.anyLocked = k.operands.any Operand.locked := by
  cases k <;> simp [KOp.anyLocked, KOp.operands, Operand.locked]

/-- D642 (row 309): `X87Op.anyLocked` is the walk over `X87Op.operands`. -/
theorem X87Op.anyLocked_eq (k : X87Op) : k.anyLocked = k.operands.any Operand.locked := by
  cases k <;> simp [X87Op.anyLocked, X87Op.operands, Operand.locked]

theorem KCmp.anyLocked_eq (c : KCmp) : c.anyLocked = c.operands.any Operand.locked := by
  cases c <;> simp [KCmp.anyLocked, KCmp.operands, Operand.locked]

theorem KSel.anyLocked_eq (c : KSel) : c.anyLocked = c.operands.any Operand.locked := by
  cases c <;> simp [KSel.anyLocked, KSel.operands, Operand.locked]

theorem KBcst.anyLocked_eq (f : KBcst) : f.anyLocked = f.operands.any Operand.locked := by
  cases f
  · exact KCmp.anyLocked_eq _
  · exact KSel.anyLocked_eq _

/-- ⛔⛔ AND THE DUPLICATE IS GATED BY THE COMPILER.  `anyLocked` above is a
SECOND walk over the same operand structure `opOperands` describes, written out
per constructor because that is what `simp` can reduce cheaply — and a second
copy of a 36-arm match is a duplicate born in agreement, which diverges on the
next constructor somebody adds to one and not the other.

This equation is the gate: it holds by `rfl` in every arm, so a divergence is a
BUILD FAILURE and not a drift.  ⚠️ `lea` is the one arm where the two genuinely
differ, and deliberately: its `Ea` is not an operand, so `opOperands` does not
carry it and `Op.eas` adds it separately. -/
theorem Op.anyLocked_eq (o : Op) :
    o.anyLocked = (match o with
                   | .lea _ _ e => e.lock
                   | _ => (opOperands o).any Operand.locked) := by
  cases o
  case jmp t | call t => cases t <;> simp [Op.anyLocked, opOperands, Operand.locked]
  case nop d => cases d <;> simp [Op.anyLocked, opOperands, Operand.locked]
  -- V5 (D343): the nested VEX forms, split one level down as `jmp`/`nop` are.
  case vex v => cases v <;> simp [Op.anyLocked, opOperands, VexOp.anyLocked, VexOp.operands, Operand.locked]
  -- Z1-2 (D483): the nested EVEX forms, the same split.
  case evex e => simpa [Op.anyLocked, opOperands] using EvexOp.anyLocked_eq e
  -- Z4-B (D556): the broadcast forms, by the same lemma.
  case evexb e => simpa [Op.anyLocked, opOperands] using EvexOp.anyLocked_eq e
  -- Z4-R (D557): the embedded-rounding forms, by the same lemma.
  case evexr _ e => simpa [Op.anyLocked, opOperands] using EvexOp.anyLocked_eq e
  -- Z2-8 (D584): the `{sae}` forms, by the same lemma.
  case evexs e => simpa [Op.anyLocked, opOperands] using EvexOp.anyLocked_eq e
  -- Z2-3a (D571): the masked forms, by the same lemma.
  case evexk _ _ e => simpa [Op.anyLocked, opOperands] using EvexOp.anyLocked_eq e
  case evexkm _ _ _ e => simpa [Op.anyLocked, opOperands] using EvexOp.anyLocked_eq e
  case kbcst f => simpa [Op.anyLocked, opOperands] using KBcst.anyLocked_eq f
  -- Z2-1 (D567): the opmask forms, by their own lemma.
  case kop k => simpa [Op.anyLocked, opOperands] using KOp.anyLocked_eq k
  -- D642 (row 309): the x87 forms, by their own lemma.
  case x87 k => simpa [Op.anyLocked, opOperands] using X87Op.anyLocked_eq k
  -- Z2-4a (D573): the results into a mask, by their own lemma.
  case kcmp _ c => simpa [Op.anyLocked, opOperands] using KCmp.anyLocked_eq c
  case ksel _ _ c => simpa [Op.anyLocked, opOperands] using KSel.anyLocked_eq c
  all_goals simp [Op.anyLocked, opOperands, Operand.locked]

/-- ⭐⭐ IS A `lock` FLAG SET ON A FORM THE SDM DOES NOT ALLOW IT ON?

This is the ONE thing about LOCK a post-decode model still has to decide, and it
is decidable here rather than at decode: `lock movq %rax, (%rbx)` is a
well-formed ENCODING that the decoder will hand over — the prefix is legal
bytes, the operands are legal operands — and it is #UD because MOV is not on the
manual's list.  `lock addq %rcx, %rax`, by contrast, cannot reach this AST at
all: the flag lives on an `Ea`, and there is no `Ea` in it.

⛔ SO THIS PREDICATE'S SUBJECT IS EXACTLY THE CASE THE TYPE CANNOT RULE OUT, and
the differential run compares it through the `refused` channel against x86isa's
own #UD. -/
def Op.lockIllegal (o : Op) : Bool := o.anyLocked && !o.lockable

@[simp] theorem Operand.locked_reg (r : GPR) (h8 : Bool) :
    (Operand.reg r h8).locked = false := rfl
@[simp] theorem Operand.locked_imm (v : Val) : (Operand.imm v).locked = false := rfl
@[simp] theorem Operand.locked_mem (e : Ea) : (Operand.mem e).locked = e.lock := rfl


/- ⭐ THE THREE DEFINITIONS ABOVE ARE `simp` DEFINITIONS, and that is what keeps
P2 item 2's guard from costing sixty-one theorems a hypothesis.

`step` now tests `lockIllegal` BEFORE its match, so every characterization
theorem acquires a side condition.  For the register-only forms — most of the
sixty-one — the condition is decidably FALSE by structure: no `Ea`, therefore no
`lock`, therefore no violation.  With the equation lemmas in the simp set,
`simp [step, h]` discharges it exactly as it discharged `wellFormed2` before,
and those theorems keep their statements unchanged.

⛔ THE MEMORY-OPERAND THEOREMS ARE A DIFFERENT CASE AND MUST NOT BE PAPERED OVER.
For `mov m,r` the condition is `ea.lock`, which is a real hypothesis: the
theorem was making a claim that is now FALSE for a locked operand, because a
locked `mov` is #UD.  Those theorems gain `(hl : ea.lock = false)` and say so —
narrowing a claim that had become too wide is the honest repair, and hiding it
behind a simp lemma would be the dishonest one. -/
attribute [simp] Op.anyLocked Op.lockable Op.lockIllegal VexOp.anyLocked

/-! ### The lock-guard's side condition, discharged per family

⭐ P2 ITEM 2.  `step` tests `lockIllegal` before its match, so a characterization
theorem written with `simp only` and a hand-listed lemma set — which is how the
oracle-drawing families are written, because their bodies do not survive a full
`simp` — cannot see that the condition is false.  These lemmas are the bridge:
one per family whose operand is a VARIABLE, stating the obvious fact in the form
`simp only` can use. -/

@[simp] theorem lockIllegal_bitcnt (k : BitCntKind) (sz : Size) (dst : GPR) (src : Operand)
    (h : src.locked = false) : (Op.bitcnt k sz dst src).lockIllegal = false := by
  cases src <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_muldiv (k : MulDivKind) (sz : Size) (src : Operand)
    (h : src.locked = false) : (Op.muldiv k sz src).lockIllegal = false := by
  cases src <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_imulr (sz : Size) (dst : GPR) (src : Operand) (imm : Option Val)
    (h : src.locked = false) : (Op.imulr sz dst src imm).lockIllegal = false := by
  cases src <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_adx (o : Bool) (sz : Size) (dst : GPR) (src : Operand)
    (h : src.locked = false) : (Op.adx o sz dst src).lockIllegal = false := by
  cases src <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_mulx (sz : Size) (hi lo : GPR) (src : Operand)
    (h : src.locked = false) : (Op.mulx sz hi lo src).lockIllegal = false := by
  cases src <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_andn (sz : Size) (dst src1 : GPR) (src : Operand)
    (h : src.locked = false) : (Op.andn sz dst src1 src).lockIllegal = false := by
  cases src <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_bextr (sz : Size) (dst : GPR) (src : Operand) (ctl : GPR)
    (h : src.locked = false) : (Op.bextr sz dst src ctl).lockIllegal = false := by
  cases src <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_bzhi (sz : Size) (dst : GPR) (src : Operand) (idx : GPR)
    (h : src.locked = false) : (Op.bzhi sz dst src idx).lockIllegal = false := by
  cases src <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_blsx (m : Bool) (sz : Size) (dst : GPR) (src : Operand)
    (h : src.locked = false) : (Op.blsx m sz dst src).lockIllegal = false := by
  cases src <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_pbits (e : Bool) (sz : Size) (dst src1 : GPR) (mask : Operand)
    (h : mask.locked = false) : (Op.pbits e sz dst src1 mask).lockIllegal = false := by
  cases mask <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_rorx (sz : Size) (dst : GPR) (src : Operand) (imm : Val)
    (h : src.locked = false) : (Op.rorx sz dst src imm).lockIllegal = false := by
  cases src <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_vinsr (sz : Size) (dst : XmmReg) (src : Operand) (imm : BitVec 8)
    (h : src.locked = false) : (Op.vinsr sz dst src imm).lockIllegal = false := by
  cases src <;> simp_all [Operand.locked, opOperands]

@[simp] theorem lockIllegal_dshift (k : DShiftKind) (sz : Size) (dst : Operand) (src : GPR)
    (amt : ShiftAmt) (h : dst.locked = false) :
    (Op.dshift k sz dst src amt).lockIllegal = false := by
  cases dst <;> simp_all [Operand.locked, opOperands]

/-- The mnemonic a disassembler prints, used by the coverage table and by the
differential harness's disagreement reports. -/
def Op.mnemonic : Op → String
  -- ⚠️ ALL FOUR SPELLINGS, because all four opcodes exist, and the kind is what
  -- names them. See `VMovKind`.
  | .vmov k .. => k.mnemonic
  | .vload k .. | .vstore k .. => k.mnemonic
  | .vloadnt .. => "movntdqa"
  | .vabs w .. | .vabsm w .. => w.mnemonic
  | .pmovx sx k .. | .pmovxm sx k .. => PmovKind.mnemonic sx k
  | .pblendw .. => "pblendw"
  -- ⚠️ THE SPELLING IS THE (half, prefix) PAIR, and both directions of a given
  -- pair print the same name: `0f 16` and `0f 17` are both `movhps`.
  | .vloadq h k _ _ | .vstoreq h k _ _ => quadMnemonic h k
  -- ⚠️ THE HALF NAMES THE MNEMONIC, and the two names are crossed relative to
  -- it: writing the LOW half is `movhlps`, because the SOURCE half is the high
  -- one and the mnemonic is named for the move, not for the destination.
  | .vmovhl d _ _ => match d with | .lo => "movhlps" | .hi => "movlhps"
  | .vddupR .. | .vddupM .. => "movddup"
  -- V3/V4: the VEX.128 forms, nested by V5 (D343) — see `VexOp.mnemonic`.
  | .vex v => v.mnemonic
  | .evex e => e.mnemonic
  | .evexb e => e.mnemonic
  | .evexr _ e => e.mnemonic
  | .evexs e => e.mnemonic
  | .evexk _ _ e => e.mnemonic
  | .evexkm _ _ _ e => e.mnemonic
  | .kbcst f => f.mnemonic
  | .kop k => k.mnemonic
  | .x87 k => k.mnemonic
  | .kcmp _ c => c.mnemonic
  | .ksel _ _ c => c.mnemonic
  | .vaes k .. => k.mnemonic
  -- ⚠️ FOUR MNEMONICS FROM TWO FIELDS, and neither may be dropped: `ordered`
  -- picks the opcode byte (`0f 2f` / `0f 2e`) and `sz` picks the format.
  | .vcomis o sz _ _ | .vcomism o sz _ _ =>
      (if o then "comis" else "ucomis") ++ (if sz == .q then "d" else "s")
  | .prefetch h _ => h.mnemonic
  | .vmovmsk k .. => k.mnemonic
  -- ⚠️ `movsd` COLLIDES WITH THE STRING INSTRUCTION `movsd` (MOVS m32, `a5`) in
  -- AT&T spelling, and they are unrelated: this one is `f2 0f 10`. The model
  -- does not carry the string form, so nothing here is ambiguous — but the day
  -- it does, these are two rows and not one, unlike `shl`/`sal`.
  | .vmovs sz .. | .vmovsld sz .. | .vmovsst sz .. =>
      match sz with | .q => "movsd" | _ => "movss"
  | .vmovg _ sz .. | .vmovgld sz .. | .vmovgst sz .. => match sz with | .q => "movq" | _ => "movd"
  | .mmovg _ sz .. | .mmovgld sz .. | .mmovgst sz .. => match sz with | .q => "movq" | _ => "movd"
  | .mmovq .. | .mmovqld .. | .mmovqst .. => "movq"
  | .mmbin k .. | .mmbinm k .. => k.mnemonic
  | .mmshifti op w .. | .mmshiftx op w .. | .mmshiftm op w .. => op.mnemonic w
  | .mmpshufw .. | .mmpshufwm .. => "pshufw"
  | .mmabs .. | .mmabsm .. => "pabsw"
  | .mmovmskb .. => "pmovmskb"
  | .mmovntq .. => "movntq"
  | .mxcsr st _ => if st then "stmxcsr" else "ldmxcsr"
  | .mmpshufb .. | .mmpshufbm .. => "pshufb"
  | .mmpalignr .. | .mmpalignrm .. => "palignr"
  | .mmpinsrw .. => "pinsrw"
  | .mmpextrw .. => "pextrw"
  | .emms => "emms"
  | .hlt => "hlt"
  | .rdssp .. => "rdsspq" | .incssp .. => "incsspq"
  -- ⭐ P2 BATCH 13.  All three count shapes print the SAME mnemonic — `psrad`
  -- names the operation and the lane, and the count's provenance is in the
  -- operands, not in the name.  That is the opposite of `movss`/`movsd`, where
  -- the shapes differ in SEMANTICS and share a name; here they share a name and
  -- share the semantics, differing only in where the count is read from.
  | .vshifti op w .. | .vshiftx op w .. | .vshiftm op w .. => op.mnemonic w
  | .vshiftdq left .. => if left then "pslldq" else "psrldq"
  -- ⭐ P2 BATCH 14.  Both operand shapes print the same mnemonic, for the reason
  -- the three shift shapes do: the mandatory prefix names the operation and the
  -- source's provenance is in the operands.
  | .vshuf k .. | .vshufm k .. => k.mnemonic
  | .vshufp k .. | .vshufpm k .. => k.mnemonic
  -- D336 (V1b): one mnemonic per family, the width spelled by the size at insert/extract.
  | .vshufb .. | .vshufbm .. => "pshufb"
  | .valignr .. | .valignrm .. => "palignr"
  | .vinsr sz .. => match sz with | .b => "pinsrb" | .w => "pinsrw" | .d => "pinsrd" | .q => "pinsrq"
  -- D437 F8: `ps` is the EXTRACTPS spelling of PEXTRD's bits.
  | .vextr ps sz .. =>
      if ps then "extractps" else match sz with | .b => "pextrb" | .w => "pextrw" | .d => "pextrd" | .q => "pextrq"
  -- D338 (V2): both shapes print the kind's name, as `vbin`/`vbinm` do.
  | .vsha k .. | .vsham k .. => k.mnemonic
  | .vmovq .. => "movq"
  -- ⭐ P2 BATCH 15: BOTH operand shapes read the SAME table, which is now a
  -- function beside the kind rather than a `match` inside this one.  A copy here
  -- for `vbinm` would be a duplicate that diverges the day a spelling is fixed
  -- in one of them and not the other (D106's shape, and it is not re-learned).
  | .vbin k .. | .vbinm k .. => k.mnemonic
  -- P2 BATCH 38: both operand shapes print one name, from two fields.
  | .vminmax mx sz .. | .vminmaxm mx sz .. =>
      (if mx then "max" else "min") ++ (if sz == .q then "sd" else "ss")
  -- P2 BATCH 39: the int32 conversion prints its CENSUS key at both shapes
  -- (D257): objdump drops the `l` at a register source, the key does not.
  | .vcvtss2sd .. | .vcvtss2sdm .. => "cvtss2sd"
  | .vcvtsi2 dbl wide .. | .vcvtsi2m dbl wide .. =>
      "cvtsi2" ++ (if dbl then "sd" else "ss") ++ (if wide then "q" else "l")
  -- P2 BATCH 40: ONE name for both destination widths, as objdump prints it and
  -- as the census keys it (D259's key has no width).
  | .vcvtt2si dbl .. | .vcvtt2sim dbl .. => if dbl then "cvttsd2si" else "cvttss2si"
  | .vcvt2si dbl .. | .vcvt2sim dbl .. => if dbl then "cvtsd2si" else "cvtss2si"
  -- SUB-GROUP B1: both operand shapes print one name.
  | .varith op sz .. | .varithm op sz .. => op.mnemonic sz
  | .vsqrt sz .. | .vsqrtm sz .. => if sz == .q then "sqrtsd" else "sqrtss"
  | .vsqrtps .. | .vsqrtpsm .. => "sqrtps"
  | .vsqrtpd .. => "sqrtpd"
  | .vcvtpd2ps .. | .vcvtpd2psm .. => "cvtpd2ps"
  -- SUB-GROUP B3: both operand shapes print one name.
  | .vcvtsd2ss .. | .vcvtsd2ssm .. => "cvtsd2ss"
  -- SUB-GROUP B5: both operand shapes print one name.
  | .vparith op dbl .. | .vparithm op dbl .. => op.mnemonicP dbl
  | .vaddsub dbl .. => if dbl then "addsubpd" else "addsubps"
  -- D436: `cmp` + LLVM's word for p (0-7) + `p`/`s` + the format (`cmpltps`, `cmpnlesd`); the conversion kind's spelling;
  -- MOVQ2DQ / MOVDQ2Q by direction.
  | .vcmp sc dbl p .. | .vcmpm sc dbl p .. =>
      "cmp" ++ cmpWord (p.setWidth 5) ++ (if sc then "s" else "p") ++ (if dbl then "d" else "s")
  | .vcvtpk k .. | .vcvtpkm k .. => k.mnemonic
  | .mmovx toMm .. => if toMm then "movdq2q" else "movq2dq"
  -- D437: the kind's spelling; the two literals.
  | .hintop k => k.mnemonic
  | .vhaddps .. => "haddps"
  | .ptest .. => "ptest"
  | .pcmpstr k .. | .pcmpstrm k .. => k.mnemonic
  | .vround dbl packed .. => "round" ++ (if packed then "p" else "s") ++ (if dbl then "d" else "s")
  | .mpsadbw .. => "mpsadbw"
  | .phminposuw .. => "phminposuw"
  | .vblendvx k .. => k.legacyMnemonic
  | .xlat => "xlatb"
  | .vrcp rsq scalar .. => (if rsq then "rsqrt" else "rcp") ++ (if scalar then "ss" else "ps")
  | .mov .. => "mov"
  | .bin k .. => match k with
    | .add => "add" | .sub => "sub" | .and => "and" | .or => "or"
    | .xor => "xor" | .cmp => "cmp" | .test => "test"
    | .adc => "adc" | .sbb => "sbb"
  | .un k .. => match k with
    | .inc => "inc" | .dec => "dec" | .neg => "neg" | .not => "not"
  | .shift k .. => match k with | .shl => "shl" | .shr => "shr" | .sar => "sar"
  | .lea .. => "lea"
  | .push .. => "push"
  | .pop .. => "pop"
  | .jmp .. => "jmp"
  | .jcc c _ => c.mnemonic
  | .jcxz a32 _ => if a32 then "jecxz" else "jrcxz"
  | .rot k .. => match k with
    | .rol => "rol" | .ror => "ror" | .rcl => "rcl" | .rcr => "rcr"
  | .bit k .. => match k with
    | .bt => "bt" | .bts => "bts" | .btr => "btr" | .btc => "btc"
  | .setcc c _ => "set" ++ (c.suffixes.headD "?")
  | .cmov c _ _ _ => "cmov" ++ (c.suffixes.headD "?")
  | .call .. => "call"
  | .movx k .. => match k with | .zero => "movzx" | .sign => "movsx"
  | .cext k => k.mnemonic
  | .xchg .. => "xchg"
  | .bswap .. => "bswap"
  -- `addr32` does NOT change the mnemonic: AT&T spells the prefixed form
  -- `addr32 loop`, a prefix printed beside the same name — unlike `jrcxz`/
  -- `jecxz`, which really are two mnemonics for one instruction.
  | .loop k .. => match k with
    | .loop => "loop" | .loope => "loope" | .loopne => "loopne"
  | .flagop k => k.mnemonic
  | .sysflag k => k.mnemonic
  | .env k => k.mnemonic
  -- AT&T prints the near return and LEAVE with the operand-size suffix even
  -- though neither has an operand; the roster files them under those names.
  | .nop _ => "nop"
  | .endbr64 => "endbr64"
  | .ud2 => "ud2"
  | .int3 => "int3"
  | .ud1 _ => "ud1"
  | .ret => "retq"
  | .leave => "leaveq"
  -- P1 BATCH 13.  The `x` suffix is the mnemonic, not a width: `shlx` is one
  -- instruction at two operand sizes, spelled `shlxl`/`shlxq` by AT&T exactly as
  -- `shl` is spelled `shll`/`shlq`.  The roster folds those widths, so these are
  -- the roster's own base names.
  | .shiftx k .. => match k with
    | .shl => "shlx" | .shr => "shrx" | .sar => "sarx"
  | .movbe .. => "movbe"
  | .bitcnt k .. => match k with
    | .popcnt => "popcnt" | .lzcnt => "lzcnt" | .tzcnt => "tzcnt"
    | .bsf => "bsf" | .bsr => "bsr" | .blsi => "blsi"
  | .strop k _ => k.mnemonic
  -- ⚠️ THE PREFIX IS THE MNEMONIC HERE, not the string op.  `p1/roster.tsv`
  -- files these eleven rows under their `prefix` column (`rep`, `repe`,
  -- `repne`, `repnz`, `repz`) with the string op in `base`, so a coverage claim
  -- keyed on `k.mnemonic` would name rows batch 15 already claims and leave
  -- these eleven unnamed.
  | .repstrop r _ _ => r.mnemonic
  | .muldiv k .. => k.mnemonic
  | .imulr .. => "imul"
  | .adx o .. => if o then "adox" else "adcx"
  | .mulx .. => "mulx"
  | .andn .. => "andn"
  | .bextr .. => "bextr"
  | .bzhi .. => "bzhi"
  | .blsx m .. => if m then "blsmsk" else "blsr"
  | .pbits e .. => if e then "pext" else "pdep"
  | .rorx .. => "rorx"
  | .movnti .. => "movnti"
  | .cmpxchg .. => "cmpxchg"
  | .xadd .. => "xadd"
  | .dshift k .. => k.mnemonic
  | .cmpxchg8b .. => "cmpxchg8b"

/-- The mnemonic NAMES this model implements, as data.  `Tests/Coverage.lean`
checks this list against `tableP0` in BOTH directions, so the coverage table and
this list cannot drift apart.

⛔⛔ THIS DOCSTRING USED TO SAY the check was against *"the set of `Op.mnemonic`
values"*, *"so the coverage table cannot drift from the AST"*.  IT IS NOT, AND
NO SUCH CHECK EXISTS.  The two theorems compare this list to `tableP0` — a
second hand-maintained list — and nothing anywhere quantifies over what
`Op.mnemonic` can PRODUCE.
⇒ AND THE CLAIM COULD NOT HAVE BEEN TRUE, because the condition families are
deliberately abstracted: this list names `jcc`, `setcc` and `cmovcc` as FORMS
while `Op.mnemonic` yields the ~48 condition spellings (`je`, `sete`, `cmovne`,
…).  A gate written to the docstring's words would report forty-eight
mismatches on its first run, every one of them intended.
⇒ 🔑 **A CLAIM FALSIFIED IN BULK BY DESIGN IS A CLAIM NOBODY WILL EVER TEST, AND
THE ONE REAL VIOLATION HIDES INSIDE THE NOISE OF THE INTENDED ONES.**  The real
violation is `movmskps` — `VMovMskKind` has two kinds, its sibling `pmovmskb` IS
a roster entry, and `movmskps` is not, so ONE constructor is both named-per-kind
and not.  `Tests/Coverage.lean`'s `kind_mnemonics_are_named_or_declared` now
gates the kind enums where a kind IS a roster entry, and carries that gap as a
DECLARED exception with its date rather than as an absence.

The first twenty are P0's roster; `adc` and `sbb` are P1 batch 2.  The name is
still `rosterP0` because every downstream reference is to "the roster this model
implements" and renaming it would touch more than it clarifies — but the COUNT
is `rosterSize` below, so the three theorems that assert it cannot fall out of
step with each other. -/
def rosterP0 : List String :=
  ["mov", "add", "sub", "and", "or", "xor", "cmp", "test", "shl", "shr",
   "lea", "inc", "dec", "neg", "not", "push", "pop", "jmp", "jcc", "call",
   "adc", "sbb", "jrcxz", "jecxz", "setcc", "cmovcc", "sar",
   "rol", "ror", "rcl", "rcr", "bt", "bts", "btr", "btc",
   -- P1 BATCH 10: the width-changing and two-destination moves.  `movzx` and
   -- `movsx` each stand for several AT&T spellings, as `setcc` and `cmovcc` do
   -- for thirty apiece; `movxSpellings` below is the table that says which, so
   -- the collapse is data a theorem can count rather than a claim in a comment.
   "movzx", "movsx", "cbtw", "cwtl", "cltq", "cwtd", "cltd", "cqto",
   "xchg", "bswap",
   -- P1 BATCH 10: the loop group and the flag-control singles.  `loope` and
   -- `loopne` each stand for two roster spellings (`loopz`, `loopnz`), as
   -- `setcc` stands for thirty; `loopSpellings` is the table that says which.
   "loop", "loope", "loopne",
   "clc", "stc", "cmc", "cld", "std",
   -- P1 BATCH 12: the near-free four of roster family 7.  `nop` covers all
   -- three of its roster shapes (bare `0x90` and the multi-byte `0F 1F /0` at a
   -- register and a memory operand) because they are one instruction.
   "nop",
   -- V8a (D347): ENDBR64, a NOP on this model's state (SDM Vol. 2A p. 3-288); the census's largest uncovered row.
   "endbr64",
   "ud2", "retq", "leaveq",
   -- T0 of system mode (D635): the trap and the second #UD.
   "int3", "ud1",
   -- T1 of system mode (D636): the flags image, and the interrupt flag.
   "pushfq", "popfq", "cli", "sti",
   -- T2 of system mode (D637): the three draws that x86isa runs too.
   "rdtsc", "cpuid", "rdrand",
   -- P1 BATCH 13: the flagless shifts and the byte-swapping move.  `sarx`,
   -- `shlx` and `shrx` are three names for ONE constructor (`.shiftx`, keyed by
   -- `ShiftKind`), as `shl`/`shr`/`sar` are for `.shift`; `movbe` is its own.
   "sarx", "shlx", "shrx", "movbe",
   -- P1 BATCH 14: the bit-counting group.  Six names for ONE constructor
   -- (`.bitcnt`, keyed by `BitCntKind`), as `shl`/`shr`/`sar` are for `.shift`.
   -- ⚠️ `lzcnt` and `blsi` are on this list only because batch 13 MEASURED the
   -- oracle instead of reading its catalogue, which had struck both off; see
   -- docs/DECISIONS.md D36.
   "popcnt", "lzcnt", "tzcnt", "bsf", "bsr", "blsi",
   -- P1 BATCH 15: the string group.  Five names for ONE constructor
   -- (`.strop`, keyed by `StringOp`).  ⚠️ `movs` here is the STRING move, not
   -- the sign-extending `movsb`/`movsw`/`movslq` of batch 10 — see
   -- `StringOp.mnemonic` for why the roster base name is the only thing that
   -- tells them apart.  The `rep`-prefixed forms of these same opcodes are NOT
   -- claimed here; they are loop control over this data movement and are their
   -- own batch.
   "movs", "stos", "lods", "cmps", "scas",
   -- P1 BATCH 16: the repeat prefixes over that same data movement.  Three
   -- names for ONE constructor (`.repstrop`, keyed by `RepPrefix`), and `repe`
   -- and `repne` each stand for two roster spellings (`repz`, `repnz`) exactly
   -- as `loope` and `loopne` do; `repSpellings` is the table that says which.
   -- ⚠️ These are the PREFIX names, not the string ops — the five base names
   -- above are batch 15's rows and these eleven are separate rows of the same
   -- file, which is why the count moves by eleven and not by five.
   "rep", "repe", "repne",
   -- P1 BATCH 17: the multiply-divide group.  `mul`, `div` and `idiv` are one
   -- constructor apiece within `.muldiv`; `imul` is the only mnemonic in this
   -- model spread over TWO constructors — `.muldiv .imul` for the one-operand
   -- form that writes RDX:RAX, and `.imulr` for the two- and three-operand
   -- forms that write one register.  ⚠️ They are ONE roster row each way round:
   -- the roster files `imul` once as a base name at six shapes, and this list
   -- names mnemonics, so `imul` appears here once.
   "mul", "imul", "div", "idiv",
   -- P1 BATCH 18: the compare-exchange pair and the double-precision shifts.
   -- `shld` and `shrd` are two names for ONE constructor (`.dshift`, keyed by
   -- `DShiftKind`), as `shl`/`shr`/`sar` are for `.shift`; `cmpxchg` and `xadd`
   -- are a constructor apiece, because what is hard about each is different —
   -- one has a conditional destination, the other has two.
   "cmpxchg", "xadd", "shld", "shrd",
   -- P1 BATCH 21: the eight-byte compare-exchange.  ONE row, one constructor,
   -- one operand shape — the last row of the initial P1 roster at batch 21:
   -- everything else outstanding then either had no encoding (`jecxz rel32`,
   -- `jrcxz rel32`), was refused by x86isa (the nine BMI mnemonics and `movnti`),
   -- or was declined then (D23's bit-string `m,r`, later modelled in D331; D25's
   -- `xchg` at memory, later modelled in D76).
   "cmpxchg8b",
   -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 2 — the first roster rows whose register file is
   -- not the general-purpose one.  `movdqa` and `movdqu` are TWO rows for ONE
   -- constructor (`Op.vmov`, distinguished by `aligned`) because they are two
   -- OPCODES — unlike `shl`/`sal`, which are one opcode under two spellings and
   -- are therefore one row.  The eleven packed operations are one row each.
   "movdqa", "movdqu",
   "paddb", "paddw", "paddd", "paddq",
   "psubb", "psubw", "psubd", "psubq",
   "pxor", "pand", "por",
   -- P2 VECTOR WAVE, BATCH 5: the cross-register-file moves.  `movq` is a roster
   -- name here in its SSE sense; the GPR `movq %rcx,%rax` is a spelling of `mov`
   -- and always has been, which is why the two do not collide.
   "movd", "movq",
   -- P2 VECTOR WAVE, BATCH 7: the unpack group, one roster row per mnemonic.
   "punpcklbw", "punpcklwd", "punpckldq", "punpcklqdq",
   "punpckhbw", "punpckhwd", "punpckhdq", "punpckhqdq",
   -- ⭐ P2 VECTOR WAVE, BATCH 11: the move family completed.  `movaps`/`movups`
   -- are two more ROWS for the SAME constructor (`Op.vmov`, now distinguished by
   -- `VMovKind`) for the reason `movdqa`/`movdqu` are two — they are distinct
   -- OPCODES, and a model that printed one name for the other would be wrong
   -- about what it decoded.  `movss`/`movsd` are one row each.
   "movaps", "movups", "movss", "movsd",
   -- ⭐⭐ P2 BATCH 35: the `pd` spellings of the two 128-bit moves.  `movapd` is
   -- `66 0f 28`/`66 0f 29` and `movupd` is `66 0f 10`/`66 0f 11`, so the `66` is
   -- a MANDATORY PREFIX selecting the mnemonic rather than an operand-size
   -- override.  Two more ROWS for the same constructor, on the `movdqa`/`movaps`
   -- rule: distinct opcodes, distinct printed names, and nothing this model can
   -- observe distinguishes the transfers.
   "movapd", "movupd",
   -- ⭐⭐ P2 BATCH 20: `movhps`, ONE row for BOTH directions — unlike
   -- `movdqa`/`movdqu` these are one mnemonic at two opcodes (`0f 16`/`0f 17`),
   -- so a disassembler prints the same name for each and the roster has one row.
   "movhps",
   -- ⭐⭐ P2 BATCH 36: the rest of the half-move family.  SIX rows, because the
   -- roster counts what a disassembler PRINTS and the ModRM `mod` field selects
   -- the MNEMONIC here — `0f 12` prints `movlps` at memory and `movhlps` at a
   -- register, which is a different instruction and not a different shape.
   "movhpd", "movlps", "movlpd", "movhlps", "movlhps", "movddup",
   -- ⭐⭐ P2 BATCH 22: TWO rows for one semantics — the roster counts what a
   -- disassembler PRINTS, and `0f 18` prints a name per `/reg` value.  Only the
   -- two with measured demand are modelled; see `PrefetchHint`.
   "prefetchnta", "prefetcht0",
   -- ⭐⭐ P2 BATCH 23: ONE row — the r32 and r64 spellings share an ENCODING, so a
   -- disassembler prints one name.  See `Op.vmovmsk`.
   "pmovmskb",
   -- ⭐⭐⭐ P2 BATCH 32: the FP compares.  FOUR rows for four printed names —
   -- `comis`/`ucomis` are distinct opcodes and the format suffix is part of the
   -- name.  This model gives all four the SAME state transition (the difference
   -- is an exception path it does not have, D2), and the roster counts NAMES a
   -- disassembler prints, not distinct semantics — which is why four rows is
   -- right here and would be wrong in a table keyed by behaviour.
   "comiss", "comisd", "ucomiss", "ucomisd",
   -- ⭐⭐⭐ P2 BATCH 38: min/max, SIX rows — four scalar names and the two packed
   -- binary32 ones.  `minpd`/`maxpd` carry no assembly-class demand and are not
   -- taken.
   "minss", "minsd", "maxss", "maxsd", "minps", "maxps",
   -- ⭐⭐⭐ P2 BATCH 39: the two EXACT widenings, TWO rows.  `cvtsi2sdl` is the
   -- census key for a 32-bit source at both shapes (D257).
   -- ⭐⭐⭐ B4 (D276) TAKES THE OTHER THREE PAIRINGS, which the fold made statable
   -- and which are now spelled by vectors.  ⚠️ The sentence that stood here said
   -- "the 64-bit source rounds and IS NOT TAKEN" — true until this batch, and the
   -- exact claim these three rows retire.  Unlike `cvtsi2sdl` they ROUND under
   -- MXCSR.RC and raise PE; `.exact` is the fidelity of the MODEL, not of the
   -- arithmetic (`mulsd` rounds and is `.exact` too).
   "cvtss2sd", "cvtsi2sdl", "cvtsi2sdq", "cvtsi2ssl", "cvtsi2ssq",
   -- ⭐⭐⭐ P2 BATCH 40: sub-group A′, the two TRUNCATIONS, TWO rows — each
   -- mnemonic is one census key at both destination widths (D259, D261).
   "cvttsd2si", "cvttss2si",
   -- ⭐⭐⭐ SUB-GROUP B1: the scalar multiply, TWO rows, and the first that round
   -- under MXCSR.RC.  (`mulps`/`mulpd` joined later in sub-group B5 below.)
   "mulss", "mulsd",
   -- ⭐⭐⭐ SUB-GROUP B2: add, subtract and divide, SIX rows, through B1's constructor since
   -- the fold (D270).  (`addps`/`subps`/`divps` and their `pd` forms joined later in sub-group B5 below.)
   "addss", "addsd", "subss", "subsd", "divss", "divsd",
   -- ⭐⭐⭐ SUB-GROUP B3: the narrowing conversion, ONE row, the first conversion that rounds
   -- under MXCSR.RC.  (`cvtpd2ps` joined later in sub-group B7 below.)
   "cvtsd2ss",
   -- ⭐⭐⭐ SUB-GROUP B5: the packed arithmetic, EIGHT rows, `vparith`/`vparithm` (D282, D283).
   -- Every lane rounded by the scalar form's own call; the flags ORed across lanes.
   "mulps", "mulpd", "addps", "addpd", "subps", "subpd", "divps", "divpd",
   -- ⭐⭐⭐ SUB-GROUP B6a: the rounding conversion to an integer, TWO rows, `vcvt2si`/`vcvt2sim` (D288, D289).
   "cvtsd2si", "cvtss2si",
   -- ⭐⭐⭐ SUB-GROUP B6b: the square roots, TWO rows, `vsqrt`/`vsqrtm` (D291, D292).
   "sqrtsd", "sqrtss",
   -- ⭐⭐⭐ SUB-GROUP B7: the packed narrowing, ONE row, `vcvtpd2ps`/`vcvtpd2psm` (D294, D295). ⛔ *Until D441 §13 this
   -- comment read "`sqrtps` has a shape and no row: no pre-state source avoids a declared-inexpressible divergence (D295
   -- §2)". D441 §13 made the divergence expressible (`KnownDivergence.anyLane`), so `sqrtps` has its row below.*
   "cvtpd2ps",
   -- ⭐ D441 §13: the packed square roots, TWO rows at `x,x`, `vsqrtps` (since D295) and `vsqrtpd`, refereed by the
   -- differential; x86isa's sign-less indefinite at ANY lane is declared lane-wise, at the derived states.
   "sqrtps", "sqrtpd",
   -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 13: the packed SHIFT group.  EIGHT rows for the
   -- eight encodable (operation, lane) pairs — `vshiftEncodable` is what says
   -- there are eight and not twelve, and `Tests/Coverage.lean` asserts that this
   -- list and that table name the same set, so a row added here without an
   -- encoding, or an encoding added without a row, is a kernel failure.
   --
   -- ⚠️ ONE ROW PER MNEMONIC, NOT PER COUNT SHAPE.  `psrad $3,%xmm0`,
   -- `psrad %xmm1,%xmm0` and `psrad (%rbx),%xmm0` are three ENCODINGS of one
   -- mnemonic — the roster counts what a disassembler prints, and it prints
   -- `psrad` for all three.  The shapes are backed by vectors and asserted per
   -- shape in the coverage theorems instead.
   "psllw", "pslld", "psllq",
   "psrlw", "psrld", "psrlq",
   "psraw", "psrad",
   -- and the two WHOLE-REGISTER byte shifts, which are not packed (`Op.vshiftdq`)
   "pslldq", "psrldq",
   -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 14: the permute group.  THREE rows for one
   -- opcode — `0F 70 /r ib` under three mandatory prefixes — because the roster
   -- counts what a disassembler PRINTS, and it prints three names.  That is the
   -- `movdqa`/`movdqu` rule, not the `shl`/`sal` one.
   --
   -- ⛔ `pshufw` IS ABSENT AND IS THE FOURTH PREFIX (none) OF THE SAME OPCODE.
   -- It is MMX-only and this model has no MMX register file; measured, 642 of
   -- 642 of the census's `asm` class are MMX-register forms.  A row here without
   -- a constructor would claim a form the model cannot execute.
   "pshufd", "pshuflw", "pshufhw",
   -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 17: the packed compares, six rows.  They are
   -- `VBinKind` members, so both operand shapes are covered by the constructors
   -- that already existed — but the ROSTER counts mnemonics a disassembler
   -- prints, and it prints six.
   --
   -- ⛔ THE GROUP WAS PICKED FROM A MEASUREMENT, NOT A RANK (D115): every other
   -- candidate in the residue at this size REFUSES on the oracle, including the
   -- whole saturating add/subtract family and both signed packs.
   "pcmpeqb", "pcmpeqw", "pcmpeqd", "pcmpgtb", "pcmpgtw", "pcmpgtd",
   -- ⭐ P2 VECTOR WAVE, BATCH 18: `packuswb`, the ONE member of the pack group the
   -- oracle can execute.  `packsswb` and `packssdw` refuse at every pre-state.
   "packuswb",
   -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 34: the bitwise complement, NINE rows.  They are
   -- `VBinKind` members, so both operand shapes come from the constructors that
   -- already existed — but the roster counts mnemonics a disassembler PRINTS, and
   -- these are nine distinct opcodes printing nine distinct names.
   --
   -- ⭐ THE GROUP WAS DERIVED, NOT RANKED (D157).  It is exactly the bitwise half
   -- of the SSE-legacy residue the soft-float commission does NOT cover: the 64
   -- unclaimed pairs the oracle EXECUTES, minus the commission's 40, leaves 24
   -- pairs / 11,040 instructions that need no rounding at all, and these nine are
   -- its bitwise members.  The partition is checked by reproducing the commission's
   -- published sub-group totals from the census (12/6,619 · 2/898 · 26/29,408 then;
   -- sub-group A's total counts what is UNCLAIMED, so it fell when batch 32 landed).
   "pandn", "andnps", "andnpd",
   "andps", "andpd", "orps", "orpd", "xorps", "xorpd",
   -- ⭐⭐ P2 BATCH 37 — the `ps`/`pd` unpack spellings and the dword sign-mask.
   -- The four unpacks are spellings of operations already here (held together by
   -- `unpack_aliases_are_their_integer_siblings`, held apart by their bytes);
   -- `movmskps` is a new KIND on `Op.vmovmsk`, the same reduction at 32-bit lanes.
   -- ⛔ ONE row for `movmskps` and not two: its r32 and r64 spellings assemble to
   -- the IDENTICAL bytes (`0f50c1`), measured on this mnemonic rather than
   -- inherited from `pmovmskb`'s.
   "unpcklps", "unpckhps", "unpcklpd", "unpckhpd",
   -- ⭐⭐⭐ P2 BATCH 37 — the two-source shuffles, 88% of the batch's demand and
   -- the only NEW SEMANTICS in it.  One row each, both operand shapes.
   "shufps", "shufpd",
   -- D330 (W1b): the ADX pair, one constructor (`.adx`, keyed by which flag
   -- carries).  ⚠️ `mulx` is implemented and is NOT here: this list is what the
   -- DIFFERENTIAL covers, and x86isa refuses `mulx`; it is `siliconTable`'s row
   -- (X86/Coverage.lean).
   "adcx", "adox",
   -- D432 part A: the MXCSR moves, refereed by the differential (the reserved-bit #GP by set AD's processors).
   "ldmxcsr", "stmxcsr",
   -- D436 part A: the legacy compares at predicates 0-7 (GENERATED rows) and CVTPS2PD, refereed by the differential.
   "cmpeqps", "cmpeqpd", "cmpeqss", "cmpeqsd", "cmpltps", "cmpltpd", "cmpltss", "cmpltsd",
   "cmpleps", "cmplepd", "cmpless", "cmplesd", "cmpunordps", "cmpunordpd", "cmpunordss", "cmpunordsd",
   "cmpneqps", "cmpneqpd", "cmpneqss", "cmpneqsd", "cmpnltps", "cmpnltpd", "cmpnltss", "cmpnltsd",
   "cmpnleps", "cmpnlepd", "cmpnless", "cmpnlesd", "cmpordps", "cmpordpd", "cmpordss", "cmpordsd",
   "cvtps2pd",
   -- D437 part A: the binary64 packed min/max, the two remaining prefetch hints, two fences and PAUSE (the differential).
   "minpd", "maxpd", "prefetcht1", "prefetcht2", "sfence", "lfence", "pause"]

/-- ⭐ EVERY ASSEMBLER SPELLING OF THE TWO WIDTH-CHANGING MOVES, for the same
reason `Cc.suffixes` exists: K's tree files `movzb`, `movzw`, `movsb`, `movsw`
and `movslq` as five separate base mnemonics, and this model has two
constructors.  A coverage claim over K's roster has to say which spellings a
constructor accounts for, and that is what this table is.

The width pair in the spelling reads SOURCE then DESTINATION (`movzbl` is
byte-to-long), which is the opposite order from the `Op.movx` argument list
(`dsz ssz`, destination first, as every other form in this AST writes its
destination first).  Both orders are conventional in their own place and this
sentence is the only thing that reconciles them. -/
def movxSpellings : MovxKind → List String
  | .zero => ["movzbw", "movzbl", "movzbq", "movzwl", "movzwq"]
  | .sign => ["movsbw", "movsbl", "movsbq", "movswl", "movswq", "movslq"]

/-- ⭐ EVERY ASSEMBLER SPELLING OF EACH LOOP PREDICATE, for the same reason
`Cc.suffixes` and `movxSpellings` exist: the roster files `loop`, `loope`,
`loopz`, `loopne` and `loopnz` as FIVE base mnemonics, and this model has three
constructors.  A coverage claim over that roster has to say which spellings a
constructor accounts for, and that is what this table is.

⚠️ AND THE COLLAPSE IS A FACT ABOUT THE MACHINE, NOT A CONVENIENCE: clang
assembles `loopz .+18` and `loope .+18` to the identical bytes `e1 10`, and
`loopnz`/`loopne` to `e0 10`.

⛔ THIS SENTENCE USED TO END BY NAMING A THEOREM — loop-synonyms-are-one-
encoding — AS LIVING IN Tests/Coverage.lean AND HOLDING THIS CLAIM "over the
vector table".  NO SUCH THEOREM WAS EVER WRITTEN.  It stood for five batches; P1 batch 16's
`scripts/check_citations.py` found it.  ⚠️ It could not have been written as
stated: there are no `loopz`/`loopnz` VECTORS and there must not be — a vector
per spelling is one instruction differentially tested twice — so a theorem
"over the vector table" had nothing to quantify over.  The claim is about an
ASSEMBLER, and it is now checked by one, in the `SYNONYMS` table of
`scripts/check_encodings.py`.  See docs/DECISIONS.md D48. -/
def loopSpellings : LoopKind → List String
  | .loop => ["loop"]
  | .loope => ["loope", "loopz"]
  | .loopne => ["loopne", "loopnz"]

def LoopKind.all : List LoopKind := [.loop, .loope, .loopne]

/-- The size of the implemented roster, named once.  Growing the roster changes
this and the three assertions in `Tests/Coverage.lean` follow — which is the
deliberate act that file's header asks for, rather than three separate numbers
drifting apart. -/
def rosterSize : Nat := rosterP0.length

end X86
