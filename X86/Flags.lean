/-
# X86.Flags — the flag rules, as pure functions of the operands

Plan v1 §4.2 asks that every flag rule be cited to SDM + ACL2 x86isa + K.  ⚠️
STATUS, STATED HONESTLY RATHER THAN CLAIMED: the citations below are to the SDM,
which is the source read directly for this file.  The x86isa and K cross-reads
are an OPEN P0 item; what discharges them is not a comment but the DIFFERENTIAL
RUN (plan v1 §4.3, and the P0 exit criterion), which compares this file's
predictions against x86isa's executable model on every form.  A comment claiming
a cross-read that did not happen is worth less than nothing, so this file does
not carry any.

THE UNDEFINED BITS ARE NOT COMPUTED HERE.  Every function in this file is a
TOTAL, PURE function of its arguments; where the SDM says a flag is undefined,
the corresponding argument is passed IN by the caller, which drew it from the
oracle (`Cpu.undefBit`).  That is what keeps the undefined bits greppable — the
complete list of places this model declines to commit is the list of
`undefBit` call sites in `X86/Semantics.lean` — and it keeps these functions
free of the state, so `decide` can evaluate them in an anchor test.

SDM sections read for this file:
* Vol. 1 §3.4.3.1 (the status flags, and PF being the parity of the LOW BYTE);
* Vol. 2A, entries ADD, SUB, INC, DEC, NEG, NOT, AND, OR, XOR, CMP, TEST, SHL,
  SHR ("Flags Affected" in each).

LANE. Personal lane, public sources only.
-/
import X86.SoftFloat
import X86.Syntax

namespace X86
namespace Flags

/-- SF, ZF and PF are the same function of the result for every instruction that
writes them.  PF is the parity of the LOW BYTE at every width. -/
def fromResult (sz : Size) (res : Val) (f : Flags) : Flags :=
  { f with
    sf := Value.msb sz res
    zf := Value.isZero sz res
    pf := Value.parity8 res }

/-- The auxiliary carry: the carry out of bit 3.  For both addition and
subtraction this is bit 4 of `a ⊕ b ⊕ result`, which is the standard identity
and holds because the low four bits of the sum are `a ⊕ b ⊕ carry_in` and the
carry into bit 4 is what distinguishes them. -/
def auxCarry (a b res : Val) : Bool := (a ^^^ b ^^^ res).getLsbD 4

/-! ### ADD (SDM Vol. 2A, ADD — "Flags Affected: The OF, SF, ZF, AF, CF, and PF
flags are set according to the result.") -/

def addResult (sz : Size) (a b : Val) : Val := Value.trunc sz (a + b)

/-- CF: the unsigned sum did not fit in `sz.bits` bits. -/
def addCF (sz : Size) (a b : Val) : Bool :=
  decide (2 ^ sz.bits ≤ Value.uval sz a + Value.uval sz b)

/-- OF: the two operands had the SAME sign and the result has the other one. -/
def addOF (sz : Size) (a b res : Val) : Bool :=
  (Value.msb sz a == Value.msb sz b) && (Value.msb sz res != Value.msb sz a)

def add (sz : Size) (a b : Val) (f : Flags) : Flags :=
  let res := addResult sz a b
  { fromResult sz res f with
    cf := addCF sz a b
    af := auxCarry a b res
    of := addOF sz a b res }

/-! ### SUB and CMP (SDM Vol. 2A, SUB and CMP; CMP is SUB with the result
discarded — "the result is discarded" is the entire difference). -/

def subResult (sz : Size) (a b : Val) : Val := Value.trunc sz (a - b)

/-- CF for subtraction is a BORROW: the unsigned minuend was smaller. -/
def subCF (sz : Size) (a b : Val) : Bool :=
  decide (Value.uval sz a < Value.uval sz b)

/-- OF: the operands had DIFFERENT signs and the result took the subtrahend's. -/
def subOF (sz : Size) (a b res : Val) : Bool :=
  (Value.msb sz a != Value.msb sz b) && (Value.msb sz res != Value.msb sz a)

def sub (sz : Size) (a b : Val) (f : Flags) : Flags :=
  let res := subResult sz a b
  { fromResult sz res f with
    cf := subCF sz a b
    af := auxCarry a b res
    of := subOF sz a b res }

/-! ### ADC and SBB — P1 BATCH 2

SDM Vol. 2A, ADC: "Adds the destination operand (first operand), the source
operand (second operand), and the carry (CF) flag … The OF, SF, ZF, AF, CF, and
PF flags are set according to the result."  SBB is the same sentence with
"Subtracts … and the carry flag" and CF as a BORROW.

⭐ WHAT MAKES THESE A NEW TEMPLATE AND NOT `add` WITH AN EXTRA ARGUMENT: the
RESULT depends on a flag.  Every P0 form computes its result from its operands
alone and writes flags afterwards; here CF flows in as well as out, so the same
(instruction, operands) has two different results depending on the incoming
state.  That is a different dependency graph, and it is why the differential
vectors below must sweep the flag seed rather than only the operand values.

⚠️ AF AND OF NEED NO NEW RULE, AND THAT IS A FACT ABOUT THE CARRY RECURRENCE
RATHER THAN A CONVENIENCE.  `auxCarry a b res` is bit 4 of `a ⊕ b ⊕ res`, and
`res`'s bit 4 is `a₄ ⊕ b₄ ⊕ c₄` whatever the carry INTO bit 0 was — so the
identity survives a carry-in unchanged.  `addOF`/`subOF` read only the three
sign bits and are likewise indifferent to where the low carry came from.  CF is
the one rule that genuinely changes, because it is the only one that has to
count past the top bit. -/

/-- The carry flag as a value to add.  Named rather than inlined so the three
places it appears cannot disagree. -/
def carryVal (cin : Bool) : Val := if cin then 1 else 0

def adcResult (sz : Size) (a b : Val) (cin : Bool) : Val :=
  Value.trunc sz (a + b + carryVal cin)

/-- CF: the unsigned sum of BOTH operands AND the carry did not fit.  This is
the one rule the carry-in really changes — `0xFF + 0x00` fits in eight bits and
`0xFF + 0x00 + 1` does not. -/
def adcCF (sz : Size) (a b : Val) (cin : Bool) : Bool :=
  decide (2 ^ sz.bits ≤ Value.uval sz a + Value.uval sz b + (if cin then 1 else 0))

def adc (sz : Size) (a b : Val) (cin : Bool) (f : Flags) : Flags :=
  let res := adcResult sz a b cin
  { fromResult sz res f with
    cf := adcCF sz a b cin
    af := auxCarry a b res
    of := addOF sz a b res }

def sbbResult (sz : Size) (a b : Val) (cin : Bool) : Val :=
  Value.trunc sz (a - b - carryVal cin)

/-- CF for SBB is a BORROW that includes the incoming one: `0x00 - 0x00` does
not borrow and `0x00 - 0x00 - 1` does. -/
def sbbCF (sz : Size) (a b : Val) (cin : Bool) : Bool :=
  decide (Value.uval sz a < Value.uval sz b + (if cin then 1 else 0))

def sbb (sz : Size) (a b : Val) (cin : Bool) (f : Flags) : Flags :=
  let res := sbbResult sz a b cin
  { fromResult sz res f with
    cf := sbbCF sz a b cin
    af := auxCarry a b res
    of := subOF sz a b res }

/-! ### The logic group: AND, OR, XOR, TEST

SDM Vol. 2A, AND: "The OF and CF flags are cleared; the SF, ZF, and PF flags are
set according to the result.  The state of the AF flag is undefined."  OR, XOR
and TEST carry the identical sentence.  `afUndef` is the oracle bit. -/

def logic (sz : Size) (res : Val) (afUndef : Bool) (f : Flags) : Flags :=
  { fromResult sz res f with
    cf := false
    of := false
    af := afUndef }

/-! ### INC and DEC

SDM Vol. 2A, INC: "The CF flag is not affected."  Everything else behaves as an
ADD of 1 — and the fact that CF is PRESERVED rather than computed is the entire
reason `inc` is not `add reg, 1`, and the classic source of a wrong model. -/

def inc (sz : Size) (a : Val) (f : Flags) : Flags :=
  let res := addResult sz a 1
  { fromResult sz res f with
    af := auxCarry a 1 res
    of := addOF sz a 1 res }
    -- cf deliberately untouched: it is carried through from `f`.

def dec (sz : Size) (a : Val) (f : Flags) : Flags :=
  let res := subResult sz a 1
  { fromResult sz res f with
    af := auxCarry a 1 res
    of := subOF sz a 1 res }

/-! ### NEG

SDM Vol. 2A, NEG: "The CF flag set to 0 if the source operand is 0; otherwise it
is set to 1.  The OF, SF, ZF, AF, and PF flags are set according to the result." -/

def neg (sz : Size) (a : Val) (f : Flags) : Flags :=
  let res := subResult sz 0 a
  { fromResult sz res f with
    cf := !Value.isZero sz a
    af := auxCarry 0 a res
    of := subOF sz 0 a res }

/-! ### SHL and SHR

SDM Vol. 2A, SHL/SHR — the three separate undefined regions, each its own oracle
bit:

1. "The CF flag contains the value of the last bit shifted out of the
   destination operand; it is UNDEFINED for SHL and SHR instructions where the
   count is greater than or equal to the size (in bits) of the destination
   operand."
2. "The OF flag is affected only on 1-bit shifts... otherwise it is UNDEFINED."
3. "The AF flag is UNDEFINED" (for a non-zero count).

And the rule that governs all three: "If the count is 0, the flags are NOT
affected."  A masked count of zero leaves every flag alone even though the
unmasked count was not zero — `shl rax, 64` masks to 0 and touches nothing.

⚠️ THE DRAW ORDER IS PART OF THE MODEL and is fixed here: CF, then OF, then AF.
It decides which oracle bit lands in which flag, so a differential harness that
seeds the oracle must use the same order to reproduce a run.  It is stated in
`Semantics.lean` at the call site and in TRUSTBASE.md. -/

/-- The count mask: 6 bits at 64-bit operand size, 5 bits otherwise
(SDM Vol. 2A, SHL/SHR, "Description"). -/
def shiftCount (sz : Size) (c : BitVec 8) : Nat :=
  match sz with
  | .q => c.toNat % 64
  | _  => c.toNat % 32

/-- The flags after a shift with a NON-ZERO masked count `n`.
`cfU`, `ofU`, `afU` are the three oracle bits, used only where the SDM says
undefined. -/
def shiftFlags (k : ShiftKind) (sz : Size) (a res : Val) (n : Nat)
    (cfU ofU afU : Bool) (f : Flags) : Flags :=
  let cf : Bool :=
    match k with
    -- ⭐ SAR's CF IS DEFINED WHERE SHL's AND SHR's IS NOT, and the SDM says so in
    -- as many words: the undefined clause names "SHL and SHR instructions where
    -- the count is greater than or equal to the size (in bits) of the destination
    -- operand".  SAR has no such clause, because shifting a value right by more
    -- than its width still has a well-defined answer — every vacated bit, and
    -- the last one out, is the SIGN.  So no oracle draw here.
    | .sar => if sz.bits ≤ n then Value.msb sz a else a.getLsbD (n - 1)
    | _ =>
      if sz.bits ≤ n then cfU
      else match k with
        | .shl => a.getLsbD (sz.bits - n) -- last bit shifted out of the top
        | .shr => a.getLsbD (n - 1)       -- last bit shifted out of the bottom
        | .sar => false                   -- unreachable: handled above
  let of : Bool :=
    if n = 1 then
      match k with
      | .shl => Value.msb sz res != cf    -- SDM: MSB(result) XOR CF
      | .shr => Value.msb sz a            -- SDM: the MSB of the ORIGINAL operand
      -- SDM: "the OF flag is cleared for SAR with a count of 1".  It is the one
      -- shift whose count-1 OF is a CONSTANT rather than a function of the data,
      -- because an arithmetic right shift cannot change the sign.
      | .sar => false
    else ofU
  { fromResult sz res f with cf := cf, af := afU, of := of }

/-! ### ROTATES — SDM Vol. 2A, RCL/RCR/ROL/ROR

⭐ THE COUNT IS REDUCED TWICE AND THE TWO REDUCTIONS ARE DIFFERENT.  First the
processor masks the count to 5 bits (6 at width q) exactly as the shifts do.
Then `rol`/`ror` reduce MODULO THE WIDTH, because a rotate by the width is the
identity — while `rcl`/`rcr` reduce **modulo the width PLUS ONE**, because the
value they rotate is the operand *and CF together*, a `w+1`-bit ring.

⚠️ AND THE FLAGS KEY OFF THE FIRST REDUCTION, NOT THE SECOND.  `rolb $8` has a
masked count of 8 and a reduced count of 0: the DATA does not move, and CF is
still written.  A model that tested the reduced count for "did anything happen"
would leave CF alone and be wrong on exactly those counts. -/

/-- The masked count, before the modular reduction — this is the one the flag
rules ask about. -/
def rotMasked (sz : Size) (c : BitVec 8) : Nat :=
  match sz with | .q => c.toNat % 64 | _ => c.toNat % 32

/-- The reduced count: modulo the width for `rol`/`ror`, modulo width+1 for
`rcl`/`rcr`. -/
def rotReduced (k : RotKind) (sz : Size) (n : Nat) : Nat :=
  match k with
  | .rol | .ror => n % sz.bits
  | .rcl | .rcr => n % (sz.bits + 1)

/-- The ROTATED VALUE.  `t` is the REDUCED count (`rotReduced`), so
`0 ≤ t < w` for `rol`/`ror` and `0 ≤ t ≤ w` for `rcl`/`rcr`.

Written as bit expressions rather than as the SDM's one-bit-at-a-time loop: the
loop is a specification, and a `while` in a definitional semantics would make
every characterization theorem an induction.  `rcl`/`rcr` rotate the `w+1`-bit
value `CF:DEST`, which is what the three disjuncts spell out — the operand
shifted, the incoming CF landing in the vacated position, and the bits that
wrapped past the carry. -/
def rotResult (k : RotKind) (sz : Size) (a : Val) (cf : Bool) (t : Nat) : Val :=
  let w := sz.bits
  let aw := Value.trunc sz a
  let cfb : Val := if cf then 1 else 0
  match k with
  | .rol => Value.trunc sz ((aw <<< t) ||| (aw >>> (w - t)))
  | .ror => Value.trunc sz ((aw >>> t) ||| (aw <<< (w - t)))
  | .rcl =>
      if t = 0 then aw
      else Value.trunc sz ((aw <<< t) ||| (cfb <<< (t - 1)) ||| (aw >>> (w + 1 - t)))
  | .rcr =>
      if t = 0 then aw
      else Value.trunc sz ((aw >>> t) ||| (cfb <<< (w - t)) ||| (aw <<< (w + 1 - t)))

/-- The flags after a rotate.

⚠️ ROTATES TOUCH ONLY CF AND OF (SDM Vol. 2A: "affect only the CF and OF
flags") — SF, ZF, PF and AF are left exactly as they were, which is the sharpest
difference from the shifts and the reason `Flags.fromResult` is not called here.

`n` is the MASKED count and `t` the reduced one; the two disagree exactly when a
rotate moves no data but still reports a carry. -/
def rotFlags (k : RotKind) (sz : Size) (a res : Val) (n t : Nat)
    (ofU : Bool) (f : Flags) : Flags :=
  let cf : Bool :=
    match k with
    -- SDM: "IF COUNT ≠ 0 THEN CF ← LSB/MSB(DEST)" — the MASKED count, so
    -- `rolb $8` writes CF although the data did not move.
    | .rol => if n = 0 then f.cf else res.getLsbD 0
    | .ror => if n = 0 then f.cf else Value.msb sz res
    -- `rcl`/`rcr` carry CF through the ring, so a reduced count of zero leaves
    -- it alone: the loop the SDM writes simply does not execute.
    | .rcl => if t = 0 then f.cf else (Value.trunc sz a).getLsbD (sz.bits - t)
    | .rcr => if t = 0 then f.cf else (Value.trunc sz a).getLsbD (t - 1)
  let of : Bool :=
    if n = 0 then f.of
    else if n = 1 then
      match k with
      | .rol => Value.msb sz res != cf
      | .ror => Value.msb sz res != res.getLsbD (sz.signBit - 1)
      -- ⭐ RCL's OF is computed AFTER the rotate and RCR's BEFORE it — the SDM
      -- writes RCR's `OF ← MSB(DEST) XOR CF` ABOVE its loop and RCL's BELOW.
      -- Same sentence, different line, different answer.
      | .rcl => Value.msb sz res != cf
      | .rcr => Value.msb sz (Value.trunc sz a) != f.cf
    else ofU
  { f with cf := cf, of := of }

/-! ### P1 BATCH 14 — the bit-counting group, whose six flag rules agree on
almost nothing

⛔ THE THREE ZF RULES ARE NOT THE SAME RULE.  This is where a model of this
group goes wrong, so each is written separately and named for what it reads:
* `popcnt` and `bsf`/`bsr` set ZF from the **SOURCE** ("ZF ← (SRC = 0)", SDM
  Vol. 2B POPCNT and Vol. 2A BSF/BSR).
* `lzcnt` and `tzcnt` set ZF from the **DESTINATION** ("ZF ← (DEST = 0)", SDM
  Vol. 2A LZCNT/TZCNT) — which is a DIFFERENT question: `lzcntq` of a source
  with its top bit set writes 0 and sets ZF, though the source is not zero.
* `blsi` sets ZF from its result, which is zero exactly when the source is, so
  for that one the two questions coincide.

⚠️ For `popcnt` the two coincide as well (the count is zero iff the source is),
which is what makes `lzcnt`/`tzcnt` the only place the distinction is visible —
and therefore the only place a differential run can catch it.  It is caught: see
`wrongLzcntZfFromSource` in `Main.lean`. -/

/-- POPCNT (SDM Vol. 2B): "OF, SF, ZF, AF, CF, PF ← 0; ZF ← (SRC = 0)".  The
only member of the group that leaves NO flag undefined. -/
def popcnt (sz : Size) (src : Val) (f : Flags) : Flags :=
  { f with
    cf := false, of := false, sf := false, af := false, pf := false
    zf := Value.isZero sz src }

/-- LZCNT and TZCNT (SDM Vol. 2A): "CF ← (SRC = 0); ZF ← (DEST = 0); OF, SF, PF
and AF are undefined."  ⚠️ ZF reads the DESTINATION — see the note above. -/
def bitCount (sz : Size) (src dest : Val) (pfU afU sfU ofU : Bool) (f : Flags) : Flags :=
  { f with
    cf := Value.isZero sz src
    zf := Value.isZero sz dest
    pf := pfU, af := afU, sf := sfU, of := ofU }

/-- BSF and BSR: ZF := (SRC = 0).  The other five are drawn.  The SDM called them
undefined until its edition 093US, which defines them (PF from the source, the other
four cleared) and says that some older processors leave them unmodified; AMD's manual
calls all five undefined, so ZF is the one flag that both promise (D346).  At a zero source the
DESTINATION is unmodified: `step` writes no register there (D346). -/
def bitScan (sz : Size) (src : Val) (cfU pfU afU sfU ofU : Bool) (f : Flags) : Flags :=
  { f with
    zf := Value.isZero sz src
    cf := cfU, pf := pfU, af := afU, sf := sfU, of := ofU }

/-- BLSI (SDM Vol. 2A): "SF ← temp<MSB>; ZF ← (temp = 0); CF ← (SRC ≠ 0);
OF ← 0; AF and PF are undefined."

⛔ CF IS THE INVERSE OF THE USUAL SENSE — set when the source is NON-zero, where
`lzcnt`/`tzcnt` set it when the source IS zero.  Two instructions in one batch
whose CF reads the same question and answers it in opposite directions. -/
def blsi (sz : Size) (src res : Val) (pfU afU : Bool) (f : Flags) : Flags :=
  { f with
    sf := Value.msb sz res
    zf := Value.isZero sz res
    cf := !(Value.isZero sz src)
    of := false
    pf := pfU, af := afU }

/-! ### D334 (W1c) — the BMI1/BMI2 flag rules

Each is the SDM's sentence for its instruction, and they disagree in the places a
shared helper would hide: BLSMSK clears ZF unconditionally where BLSR computes it;
BEXTR leaves SF undefined where ANDN computes it; BZHI's CF reads the INDEX, not the
source.  PDEP, PEXT, RORX and MOVNTI write no flag and have no function here. -/

/-- ANDN (SDM Vol. 2A): "SF and ZF are updated based on result. OF and CF flags are
cleared. AF and PF flags are undefined." -/
def andn (sz : Size) (res : Val) (pfU afU : Bool) (f : Flags) : Flags :=
  { f with
    sf := Value.msb sz res, zf := Value.isZero sz res
    cf := false, of := false
    pf := pfU, af := afU }

/-- BEXTR (SDM Vol. 2A): "ZF is updated based on the result. AF, SF, and PF are
undefined. All other flags are cleared." -/
def bextr (sz : Size) (res : Val) (pfU afU sfU : Bool) (f : Flags) : Flags :=
  { f with
    zf := Value.isZero sz res
    cf := false, of := false
    pf := pfU, af := afU, sf := sfU }

/-- BLSMSK (SDM Vol. 2A): `SF := temp[OperandSize−1]; ZF := 0; CF := (SRC = 0)`;
"ZF and OF flags are cleared. AF and PF flag are undefined."  ⛔ ZF IS CLEARED
WHATEVER THE RESULT — the mask always has bit 0 set, and the SDM writes the
constant rather than the test. -/
def blsmsk (sz : Size) (src res : Val) (pfU afU : Bool) (f : Flags) : Flags :=
  { f with
    sf := Value.msb sz res, zf := false
    cf := Value.isZero sz src, of := false
    pf := pfU, af := afU }

/-- BLSR (SDM Vol. 2A): "ZF and SF flags are updated based on the result. CF is set
if the source is zero. OF flag is cleared. AF and PF flags are undefined." -/
def blsr (sz : Size) (src res : Val) (pfU afU : Bool) (f : Flags) : Flags :=
  { f with
    sf := Value.msb sz res, zf := Value.isZero sz res
    cf := Value.isZero sz src, of := false
    pf := pfU, af := afU }

/-- BZHI (SDM Vol. 2A): `IF (N > OperandSize − 1) CF := 1 ELSE CF := 0`; "ZF and SF
flags are updated based on the result … OF flag is cleared. AF and PF flags are
undefined."  ⚠️ CF reads the INDEX `n` (the control's low byte), never the source. -/
def bzhi (sz : Size) (n : Nat) (res : Val) (pfU afU : Bool) (f : Flags) : Flags :=
  { f with
    sf := Value.msb sz res, zf := Value.isZero sz res
    cf := decide (sz.bits - 1 < n), of := false
    pf := pfU, af := afU }

/-! ### The multiply and divide flags (P1 BATCH 17) -/

/-- MUL and IMUL, all three operand shapes (SDM Vol. 2A, MUL / IMUL): "the CF
and OF flags are set … the SF, ZF, AF and PF flags are undefined".

⭐ ONE FUNCTION FOR BOTH MNEMONICS AND ALL FOUR SHAPES, because the SDM says the
same thing about the flags in all of them and only the PREDICATE behind `ovf`
differs — `Value.mulOverflow` for MUL, `Value.imulOverflow` for IMUL.  Passing
the answer in rather than the operands is what keeps the two rules in the file
that states them (`X86/Value.lean`) instead of duplicating the distinction here.

⛔ CF AND OF ARE ALWAYS EQUAL for this group.  That is not a simplification: the
SDM defines them by the same sentence.  It also means a defect that computes the
overflow wrongly moves BOTH bits, so a vector watching either one sees it. -/
def mulFlags (ovf : Bool) (sfU zfU afU pfU : Bool) (f : Flags) : Flags :=
  { f with
    cf := ovf, of := ovf
    sf := sfU, zf := zfU, af := afU, pf := pfU }

/-- ⭐ THE SIX ARITHMETIC FLAGS, ALL FROM THE ORACLE.  Named once and shared,
because two different SDM sentences ask for it — DIV/IDIV's "the CF, OF, SF, ZF,
AF and PF flags are undefined" and SHLD/SHRD's bad-parameters clause — and a
six-field record update copied into two definitions is a duplicate that agrees
today and diverges on whichever of the two is edited next.  DF is not among them
and is left alone, as it is by every arithmetic form. -/
def allSixUndef (cfU pfU afU zfU sfU ofU : Bool) (f : Flags) : Flags :=
  { f with cf := cfU, pf := pfU, af := afU, zf := zfU, sf := sfU, of := ofU }

/-- DIV and IDIV (SDM Vol. 2A, DIV / IDIV): "the CF, OF, SF, ZF, AF and PF flags
are undefined".

⛔⛔ ALL SIX ARITHMETIC FLAGS, AND THIS IS THE FIRST FORM IN THE MODEL THAT
DEFINES NONE OF THEM.  Every other undefined-flag form so far commits to at
least one bit — `bsf` promises ZF, `blsi` promises three.  A division promises
nothing at all, so there is no flag a differential run can use to tell a right
quotient from a wrong one; the ANSWER is in RAX and RDX and nowhere else.

⚠️ DF IS NOT AMONG THEM and is left alone, as it is by every arithmetic form. -/
def divFlags (cfU pfU afU zfU sfU ofU : Bool) (f : Flags) : Flags :=
  allSixUndef cfU pfU afU zfU sfU ofU f

/-! ### P1 BATCH 18 — the double-precision shift RESULT

⭐ ONE DEFINITION FOR BOTH DIRECTIONS, and the pair of shifts inside it is what
makes the operands' roles legible: the DESTINATION moves by `n`, the SOURCE
moves by `sz.bits - n` the other way, and the two are OR-ed.  Writing `shld` and
`shrd` as separate expressions would have duplicated the truncation discipline —
the part that is easy to get wrong at `.w` and `.d`, where a 64-bit `Val` holds
a narrower operand.

⚠️ IT LIVES IN THIS FILE AND NOT IN `X86/Value.lean`, WHERE ITS NEIGHBOURS ARE,
for the reason `Flags.rotResult` does: it is keyed by a `DShiftKind`, and the
kinds are declared in `X86/Syntax.lean`, which imports `Value` and is imported
by this file.  The alternative was a `Bool` parameter meaning "left", which is
the same information with the name taken off.

⚠️ `b` IS TRUNCATED BEFORE IT IS SHIFTED IN `shld` AND `a` BEFORE `shrd` SHIFTS
IT RIGHT, and neither truncation is optional: a right shift of an untruncated
64-bit `Val` brings the operand's *upper* bits — bits that are not part of the
`.w` or `.d` operand at all — into the result.  A model that truncated only at
the end would be right at `.q` and wrong at the two narrow widths, which is the
shape of nearly every width bug in this file.

⚠️ ONLY DEFINED FOR `1 ≤ n ≤ sz.bits`; `step` handles `n = 0` (no operation) and
`n > sz.bits` (the SDM's "bad parameters", where the whole result is undefined)
before it gets here.  At `n = sz.bits` — reachable only at `.w`, where the mask
allows 16 — the answer is the SOURCE, and that falls out of the definition
rather than needing a case: `a <<< 16` leaves nothing inside a 16-bit window and
`(trunc .w b) >>> 0` is all of `b`. -/
def dshiftRes (k : DShiftKind) (sz : Size) (a b : Val) (n : Nat) : Val :=
  match k with
  | .shld => Value.trunc sz ((a <<< n) ||| ((Value.trunc sz b) >>> (sz.bits - n)))
  | .shrd => Value.trunc sz (((Value.trunc sz a) >>> n) ||| (b <<< (sz.bits - n)))

/-! ### P1 BATCH 18 — the double-precision shifts, SHLD and SHRD

⭐ THE COUNT RULE IS THE ORDINARY SHIFTS' AND IS NOT RESTATED.  The SDM masks
`shld`/`shrd`'s count with the same 5 bits (6 at `.q`) it masks `shl`'s with, so
`Flags.shiftCount` is called rather than copied — a second masking function that
had to be kept equal to the first is a duplicate born in agreement, and this
file already carries one pair (`rotMasked`) that had to be justified as
DELIBERATELY different.

⛔ WHAT IS NOT THE ORDINARY SHIFTS' IS THE THIRD BRANCH.  `shl` has two cases,
count zero and count non-zero.  These have three, because the SDM adds "if the
count is greater than the operand size, the result is undefined" — and after the
5-bit mask that is reachable at `.w` and nowhere else.  The branch is
`dshiftBadFlags`, and the DESTINATION goes undefined with the flags; `step`
handles that half, since it is the only part that needs the oracle to hand out
more than a bit. -/

/-- The flags after a double shift with a count in `1 ... sz.bits`.

⚠️ CF IS THE LAST BIT SHIFTED OUT OF THE DESTINATION, and "out of" points the
opposite way for the two directions: `shld` moves the destination LEFT, so the
last bit to leave is the one at `sz.bits - n`; `shrd` moves it RIGHT, so it is
the one at `n - 1`.  The bit is read from the ORIGINAL destination, never from
the result — in the result that position holds an incoming SOURCE bit, and a
model that read it there would agree with this one exactly when the two operands
happen to match at one bit.

⚠️ OF IS DEFINED ONLY AT `n = 1` and is a SIGN CHANGE, which is `shl`'s rule
stated differently rather than the same expression: `shl`'s is `MSB(result) XOR
CF`, and here CF is not the bit that used to be the sign unless `n = 1`.  At
`n = 1` the two agree, which is the only place either is defined. -/
def dshiftFlags (k : DShiftKind) (sz : Size) (a res : Val) (n : Nat)
    (ofU afU : Bool) (f : Flags) : Flags :=
  let cf : Bool :=
    match k with
    | .shld => a.getLsbD (sz.bits - n)
    | .shrd => a.getLsbD (n - 1)
  let of : Bool :=
    if n = 1 then Value.msb sz a != Value.msb sz res else ofU
  { fromResult sz res f with cf := cf, af := afU, of := of }

/-- SHLD/SHRD with a masked count ABOVE the operand size (SDM Vol. 2A,
SHLD/SHRD): "If the count is greater than the operand size, the result is
undefined" — and the flags with it.  Pointwise the same rule as `divFlags`, and
delegating to the same definition rather than restating it is deliberate: two
copies of a six-field record update, maintained apart, is the duplicate that
diverges on the next ordinary edit. -/
def dshiftBadFlags (cfU pfU afU zfU sfU ofU : Bool) (f : Flags) : Flags :=
  allSixUndef cfU pfU afU zfU sfU ofU f


/-! ### ⭐⭐⭐ THE FP COMPARES — P2 BATCH 32 (SDM Vol. 2A, COMISS/COMISD,
UCOMISS/UCOMISD: "Flags Affected: The OF, SF, and AF flags are set to 0. The ZF,
PF, and CF flags are set according to the result.")

⛔ THIS RULE IS NOT `fromResult`, AND THE DIFFERENCE IS THE POINT.  Every other
flag writer in this file derives SF/ZF/PF from a RESULT VALUE — SF from its sign,
PF from the parity of its low byte.  A floating-point compare produces no result
value at all: it writes three flags directly from a four-way ORDERING, and PF
here is not a parity of anything.  Reusing `fromResult` would be the natural
mistake and would be wrong in all four cases.

⚠️ `PF = 1` MEANS UNORDERED, which is why the unordered case is not "ZF and CF
set": `1,1,1` is a combination no ordered outcome can produce, so a consumer can
test PF alone to ask "was there a NaN?". -/
def fcmpFlags (r : SoftFloat.FCmp) (f : Flags) : Flags :=
  let (zf, pf, cf) :=
    match r with
    | .unord => (true,  true,  true)
    | .gt    => (false, false, false)
    | .lt    => (false, false, true)
    | .eq    => (true,  false, false)
  { f with zf := zf, pf := pf, cf := cf, of := false, af := false, sf := false }

end Flags
end X86
