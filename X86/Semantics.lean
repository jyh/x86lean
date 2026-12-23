/-
# X86.Semantics — `step : Instr → Cpu → Cpu`

Plan v1 §3.0: a definitional, executable, SMALL-STEP OPERATIONAL semantics.
Each form is a TOTAL state transformer.  Totality is not achieved by inventing
behaviour: an instruction this model declines to give a meaning to sets `Cpu.ms`
and changes nothing else (the ACL2 x86isa model-state discipline).

WHAT MAKES IT AN INTERPRETER RATHER THAN A RELATION: `step` computes, so the
same definition that the theorems are about is the one the differential harness
RUNS against ACL2 x86isa (no hardware co-simulation has been run).  A relational or
axiomatic semantics could not be differentially tested at all, and a separate
executable "reference" would be a second model to keep honest.

WHERE HOARE LOGIC LIVES: on top, never underneath.  The characterization lemmas
in `X86/Theorems.lean` have the shape `step i s = { s with … }`, which is
exactly what a machine-code Hoare triple (Myreen's `SPEC`) or a big-step block
semantics consumes.  Every such rule is a THEOREM about `step`, so any logic
layered on it is sound by construction.

⚠️ THE ORACLE DRAW ORDER IS PART OF THE MODEL.  A shift with a non-zero masked
count draws exactly THREE bits, in the order CF, OF, AF, whether or not each is
needed; the logic group draws exactly ONE (AF).  Once an instruction's branch is
decided its draws are UNCONDITIONAL, so they never depend on WHICH flags are
undefined — but the draw COUNT does depend on operand values through that branch
(a masked count of zero draws nothing; BSF/BSR drew a further destination width
at a zero source until D346, which made the destination unmodified there).  What must never happen is a branch reading a bit
drawn in the same step: the two opposite-oracle runs that derive the undefined set
could then take different branches and report a difference of CONTROL as undefined
fields (D213).  *(This paragraph said fixing the count makes the cursor "a
deterministic function of the instruction stream" until 2026-09-12. That is false
across a stream — a later branch can read a register an earlier draw wrote — and
what holds is per instruction, the unit a differential case is. D213.)*

LANE. Personal lane, public sources only.  SDM read per instruction, cited at
each case.
-/
import X86.Flags
import X86.Vex
import X86.Evex
import X86.Bound
import X86.Bound14
import X86.EvexElem
import X86.Kop

namespace X86

/-- The EFFECTIVE ADDRESS — the offset within a segment — of a memory operand.
All arithmetic is `BitVec 64`, so it wraps at 2^64 exactly as 64-bit-mode
address computation does.  `nextRip` is the address of the FOLLOWING
instruction, which is what RIP-relative addressing is defined against (SDM
Vol. 2A §2.2.1.6).

⛔ NO SEGMENT BASE IS ADDED HERE.  This is the quantity `lea` writes, and the
separation is the whole content of P2 item 1's correctness risk: see
`Ea.addr`. -/
def Ea.offset (ea : Ea) (s : Cpu) (nextRip : BitVec 64) : Val :=
  if ea.ripRel then nextRip + ea.disp
  else
    let b := match ea.base with | some r => s.regs.get r | none => 0
    let i := match ea.index with | some r => s.regs.get r * ea.scale.toVal | none => 0
    b + i + ea.disp

/-- ⭐⭐ P2 ITEM 1: THE LINEAR ADDRESS A MEMORY ACCESS ACTUALLY USES — the
effective address plus the base of the segment the prefix selected (SDM Vol. 3A
§3.4, Figure 3-5).  In 64-bit mode only FS and GS have a base, so `Cpu.segBase`
is zero for every other case and this reduces to `Ea.offset` on every
instruction that carries no override — which is every vector this repository had
before this batch, and why not one of their results moves.

⛔⛔ AND THE POINT OF THERE BEING TWO FUNCTIONS IS `lea`, WHICH MUST NOT CALL
THIS ONE.  LEA computes the EFFECTIVE ADDRESS (SDM Vol. 2A, LEA), so a segment
prefix on a `lea` changes nothing; ACL2 x86isa agrees structurally — its
`x86-lea` uses `x86-effective-addr` and never calls `ea-to-la`, while every
memory read and write goes through `rme-size`/`wme-size`, which do.  Writing one
function and using it in both places is the defect this split exists to prevent,
and `leaq %fs:...` is a vector, so the differential run would see it.

⚠️ ONE DEPARTURE FROM x86isa, NAMED RATHER THAN LEFT TO BE FOUND: x86isa's
`ea-to-la` also requires the resulting LINEAR address to be canonical and faults
if it is not, for segmented and unsegmented accesses alike.  This model checks
canonicity on branch TARGETS (D9) and on one data address only — the byte a
bit-string BT/BTS/BTR/BTC touches (D331), whose register offset can carry it
anywhere in the address space — a pre-existing gap that this batch does not
widen and does not close.
⛔ THIS NOTE ONCE SAID the gap was unreachable here and that
`segmentedAddressesAreCanonical` would go red before the oracle did.  D413's first
run refuted it: a pre-state with a non-canonical rbp reached `leave`, whose pop
reads at rbp through NO `Ea` operand; x86isa refused it, this model executed
it, and the ORACLE went red first, because that theorem ranges over explicit
segmented operands only.  The gap is now bounded by TWO assertions in
`Tests/Coverage.lean`, each over the vector × pre-state cross product:
`segmentedAddressesAreCanonical` (the segmented `Ea` operands) and
`stackAddressesAreCanonical` (the implicit stack addresses of push, pop, call,
ret and leave, D413).  A route to a non-canonical data address that neither
covers is bounded by no assertion, and the oracle is then the first to see it
(arm B, a canonical check in the model: priced and deferred by D418). -/
def Ea.addr (ea : Ea) (s : Cpu) (nextRip : BitVec 64) : Val :=
  -- ⚠️ MATCHED, NOT `s.segBase ea.seg + ea.offset s nextRip`.  The two are equal
  -- (`addr_eq_segBase_add` below proves it), but the summed form puts a
  -- `BitVec 64` ADDITION on the path of EVERY memory access in the model,
  -- including the hundreds that carry no override — and a `+ 0` the kernel must
  -- still reduce is not free.  Written as a sum, this batch blew the heartbeat
  -- limit on three pre-existing `bsf`/`bsr` frame proofs that had never been
  -- near it, before it had added a single instruction.  Matched, the
  -- unsegmented path is byte-for-byte the old `Ea.addr` and reduces exactly as
  -- it did; the cost lands only where the feature is used.  D8's kernel-cost
  -- discipline, arriving as a design constraint rather than a ceiling.
  match ea.seg with
  | none => ea.offset s nextRip
  | some g => s.segBase (some g) + ea.offset s nextRip

@[simp] theorem Ea.addr_of_no_seg (ea : Ea) (s : Cpu) (nr : BitVec 64) (h : ea.seg = none) :
    ea.addr s nr = ea.offset s nr := by
  simp [Ea.addr, h]

/-- `Ea.offset` does not read the segment field, stated so the LEA theorem can
use it rather than relying on a defeq the reader has to reconstruct. -/
@[simp] theorem Ea.offset_set_seg (ea : Ea) (g : Option Seg) (s : Cpu) (nr : BitVec 64) :
    Ea.offset { ea with seg := g } s nr = Ea.offset ea s nr := rfl

/-- The summed form, as a THEOREM rather than the definition, so the reading in
SDM Vol. 3A Figure 3-5 — linear address = segment base + effective address — is
still stated somewhere and is checked, without being what the kernel reduces. -/
theorem Ea.addr_eq_segBase_add (ea : Ea) (s : Cpu) (nr : BitVec 64) :
    ea.addr s nr = s.segBase ea.seg + ea.offset s nr := by
  cases h : ea.seg <;> simp [Ea.addr, h]

/-- CANONICAL ADDRESS (SDM Vol. 1 §3.3.7.1).  In 64-bit mode only the low 48
bits of a linear address are implemented; bits 63:48 must be a sign extension of
bit 47.  A branch to a non-canonical target raises #GP(0) (SDM Vol. 2A, JMP and
CALL, "64-Bit Mode Exceptions").

⭐ THIS PREDICATE EXISTS BECAUSE THE DIFFERENTIAL RUN FOUND ITS ABSENCE.  The
first run against ACL2 x86isa produced 80 unexplained disagreements, every one
of them an indirect `jmp` or `call` to a non-canonical target: this model set
RIP to it, and x86isa raised #GP.  No anchor and no characterization theorem
could have caught that — the model was self-consistently wrong, which is exactly
the failure a second model is for. -/
def canonical (v : BitVec 64) : Bool :=
  -- bits 63:47 are all equal: shifting them down leaves all-zeros or all-ones
  (v >>> 47) == 0 || (v >>> 47) == 0x1FFFF

/-- ⭐ SIXTEEN-BYTE ALIGNMENT: the predicate `movdqa` faults on and `movdqu` does
not (SDM Vol. 2B, MOVDQA).  It lives beside `canonical` because they are the same
KIND of thing — a property of a computed address that decides whether the access
happens at all — and neither is a property of the `Cpu`. -/
def aligned16 (a : BitVec 64) : Bool := (a &&& 0xF) == 0

/-- ⭐⭐ V9b (D354) — the alignment a VEX packed move requires, AT ITS OWN WIDTH: 16 bytes at VEX.128,
32 at VEX.256 (SDM Vol. 2B, MOVDQA: "aligned on a 16 (VEX.128) / 32 (VEX.256)-byte boundary").  One
definition for both widths, so the 16 and the 32 cannot drift apart; `alignedVex false` is `aligned16`
(`alignedVex_false`, X86/Theorems.lean). -/
def alignedVex (wide : Bool) (a : BitVec 64) : Bool :=
  (a &&& (if wide then 0x1F else 0xF)) == 0

namespace Cpu

/-- Set RIP to a branch target, CHECKING that the target is canonical.

A non-canonical target HALTS this model rather than raising #GP, because
exceptions need the fault machinery that system mode brings and system mode is a
v0.x non-goal (plan v1 §1).  Halting is the honest answer: the model declines to
say what happens, which is different from — and much safer than — quietly
jumping somewhere impossible.

⚠️ NAMED GAP, since it is now the only unchecked RIP write: the FALL-THROUGH
`rip + len` is not checked.  x86isa checks it too (`:rip-increment-error`).  It
is unreachable in the P0 vectors (RIP is 0x400000 and instructions are short) so
the differential run has not exercised it, and an unexercised fix is a guess —
it is recorded in docs/DECISIONS.md as a P1 item rather than written blind. -/
def setRipChecked (s : Cpu) (v : BitVec 64) : Cpu :=
  if canonical v then { s with rip := v }
  else s.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)")

/-- Read an operand at width `sz`. -/
def readOperand (s : Cpu) (sz : Size) (nextRip : BitVec 64) : Operand → Val
  | .reg r h8 => s.getReg sz r h8
  | .mem ea => s.readMem sz (ea.addr s nextRip)
  | .imm v => Value.trunc sz v

/-- Write an operand at width `sz`.  An immediate destination cannot be
encoded, so it stops the model rather than being silently dropped. -/
def writeOperand (s : Cpu) (sz : Size) (nextRip : BitVec 64) : Operand → Val → Cpu
  | .reg r h8, v => s.setReg sz r v h8
  | .mem ea, v => s.writeMem sz (ea.addr s nextRip) v
  | .imm _, _ => s.halt (.illegalOperands "immediate destination")

/-- Draw `n` oracle bits at once, in order, as a list.  Used so a case can name
its draws positionally and the COUNT is visible at the call site. -/
def undefBits (s : Cpu) : Nat → List Bool × Cpu
  | 0 => ([], s)
  | n + 1 =>
    let (b, s₁) := s.undefBit
    let (bs, s₂) := s₁.undefBits n
    (b :: bs, s₂)

end Cpu

/-- Two memory operands cannot be encoded in one instruction: there is one
ModR/M byte (SDM Vol. 2A §2.1.5). -/
def wellFormed2 (dst src : Operand) : Bool := !(dst.isMem && src.isMem)

namespace Cpu

/-- The stack pointer, and the two stack primitives.  In 64-bit mode the stack
pointer moves by the OPERAND size (SDM Vol. 2A, PUSH: "in 64-bit mode the
default operand size is 64 bits"), which is why `sz` is threaded rather than
assumed. -/
def push (s : Cpu) (sz : Size) (v : Val) : Cpu :=
  let sp := s.regs.get .rsp - BitVec.ofNat 64 sz.bytes
  (s.writeMem sz sp v).setReg .q .rsp sp

def popValue (s : Cpu) (sz : Size) : Val × Cpu :=
  let sp := s.regs.get .rsp
  let v := s.readMem sz sp
  (v, s.setReg .q .rsp (sp + BitVec.ofNat 64 sz.bytes))

end Cpu

/-- ⭐ T1 of system mode (D636): PUSHFQ, POPFQ, CLI and STI (SDM Vol. 2A CLI; Vol. 2B POPF, PUSHF, STI).
* `pushfq` pushes the image, at every privilege level (outside virtual-8086 mode, which 64-bit mode does not have).
* `popfq` loads the seven flags and what `Sys.popf` says may be loaded. ⚠️ A value with TF (bit 8) or AC (bit 18) set is
  REFUSED and nothing moves: TF traps after the next instruction, and AC at ring 3 turns on alignment checks that no form
  here makes, so to go on would be wrong about every later step. x86isa goes on.
* `cli` and `sti` write IF when CPL ≤ IOPL, and are #GP(0), a fault, when not. LIMITS: CR4.PVI is taken as 0, and STI's
  inhibition of interrupts for one instruction is not represented, because this model has no interrupts. -/
def stepSysFlag (s : Cpu) (nr : BitVec 64) : SysFlagOp → Cpu
  | .pushfq => (s.push .q (rflagsImage s.flags s.sys)).setRip nr
  | .popfq =>
      let (v, s') := s.popValue .q
      if v.getLsbD 8 || v.getLsbD 18 then s.halt (.unimplemented "popfq: a value that sets TF or AC")
      else ({ s' with flags := Flags.ofImage v, sys := s.sys.popf v }).setRip nr
  | .cli =>
      if s.sys.cpl ≤ s.sys.iopl then ({ s with sys := { s.sys with if_ := false } }).setRip nr
      else s.halt (.byDesign "CLI at CPL > IOPL (#GP(0))")
  | .sti =>
      if s.sys.cpl ≤ s.sys.iopl then ({ s with sys := { s.sys with if_ := true } }).setRip nr
      else s.halt (.byDesign "STI at CPL > IOPL (#GP(0))")

/-- Write a fresh draw to the 32-bit view of `r`, so bits 63:32 become 0 as every 32-bit write makes them. -/
def Cpu.draw32 (s : Cpu) (r : GPR) : Cpu :=
  let (v, t) := s.undefVal 32
  t.setReg .d r v

/-- RDRAND's and RDSEED's result: CF is drawn, and the destination is a draw when CF is 1 and 0 when it is not. OF, SF, ZF, AF
and PF are cleared. Both draws happen whatever CF is, so the number of draws does not depend on a drawn bit (D226). -/
def Cpu.drawFlagged (s : Cpu) (sz : Size) (r : GPR) : Cpu :=
  let (c, t) := s.undefBit
  let (v, u) := t.undefVal sz.bits
  (u.setReg sz r (if c then v else 0)).setFlags
    { s.flags with cf := c, pf := false, af := false, zf := false, sf := false, of := false }

/-- ⭐ T2 of system mode (D637): the forms that read the world outside the state. What they read is a DRAW from the oracle, so a
theorem holds for every answer the machine could give; what is claimed is the frame. ⛔ So two `rdtsc` are not ordered, and two
`cpuid` of one leaf may differ: a proof that needs either takes it as a hypothesis about the oracle.
LIMITS: CR4.TSD = 0, CR4.OSXSAVE = 1, `cpuid` enabled at ring 3, and a processor that has each feature. -/
def stepEnv (s : Cpu) (nr : BitVec 64) : EnvKind → Cpu
  | .rdtsc => ((s.draw32 .rax).draw32 .rdx).setRip nr
  | .rdtscp => (((s.draw32 .rax).draw32 .rdx).draw32 .rcx).setRip nr
  | .cpuid => ((((s.draw32 .rax).draw32 .rbx).draw32 .rcx).draw32 .rdx).setRip nr
  -- it is ECX: bits 63:32 of RCX are ignored
  | .xgetbv =>
      let c : BitVec 32 := (s.regs.get .rcx).setWidth 32
      if c = 0 then ((s.draw32 .rax).draw32 .rdx).setRip nr
      else if c = 1 then s.halt (.unimplemented "xgetbv at ECX = 1 (XGETBV1)")
      else s.halt (.byDesign "XGETBV of a register that does not exist (#GP(0))")
  | .rdrand sz r | .rdseed sz r =>
      if sz = .b then s.halt (.illegalOperands "rdrand or rdseed at 8 bits")
      else (s.drawFlagged sz r).setRip nr

/-- ⭐⭐ D331: THE BYTE A BIT-STRING BT/BTS/BTR/BTC ADDRESSES — a memory bit base `ea`
with the register offset `r` at operand size `sz`.  The offset is SIGNED at `sz`, and the
byte is `EA + (offset SAR 3)` (SDM Vol. 2A §3.1.1.9, Table 3-2: `BitBase + offset DIV 8`,
DIV rounding toward negative infinity); the bit inside it is `offset AND 7`.  A function
rather than a `let` in `step` because the harness's ACL2 emitter must name the same byte:
the oracle's memory persists between cases, so a byte outside the watched windows that
the case reads has to be written into its pre-state explicitly. -/
def bitStringByte (s : Cpu) (sz : Size) (ea : Ea) (r : GPR) (h8 : Bool)
    (nr : BitVec 64) : BitVec 64 :=
  ea.addr s nr + (Value.sext sz (s.getReg sz r h8)).sshiftRight 3

/-- P1 BATCH 14: BSF and BSR, which differ in ONE expression.

⭐ THEY ARE ONE FUNCTION BECAUSE EVERYTHING THAT IS SUBTLE ABOUT THEM IS SHARED:
five undefined flags drawn in a fixed order, ZF from the SOURCE, and the
destination at a zero source (UNMODIFIED since D346; drawn from the oracle before it).  `rev` selects which index the non-zero
case reports.  Writing the two arms out separately would have duplicated the
undefined-destination branch — the one thing in this batch that had never been
written before — and a duplicate born in agreement diverges on the next edit.

⚠️ It is also what lets the characterization theorems reduce: a combined
`| .bsf | .bsr =>` arm inside `step`'s match compiles to a matcher that does NOT
unfold for either constructor, so `step_bsf_zf` could not be proved through it. -/
def bitScanStep (rev : Bool) (sz : Size) (dst : GPR) (a : Val)
    (nr : BitVec 64) (s : Cpu) : Cpu :=
  let (cfU, s) := s.undefBit
  let (pfU, s) := s.undefBit
  let (afU, s) := s.undefBit
  let (sfU, s) := s.undefBit
  let (ofU, s) := s.undefBit
  let s := s.setFlags (Flags.bitScan sz a cfU pfU afU sfU ofU s.flags)
  if Value.isZero sz a then
    -- ⭐ D346: the destination is UNMODIFIED — no write at all, so a 32-bit form does not
    -- zero-extend either.  SDM 253666-093US Vol. 2A BSF/BSR: "If the content of the source
    -- operand is zero, the destination operand is unmodified"; AMD APM Vol. 3 and x86isa
    -- (`(if (equal source 0) x86 …)`) agree.  Until D346 this arm drew `sz.bits` oracle bits,
    -- on the SDM's older "undefined" (D40).
    s.setRip nr
  else
    let idx := if rev then Value.bitScanReverse sz a else Value.bitScanForward sz a
    (s.setReg sz dst (BitVec.ofNat 64 idx)).setRip nr

/-- ⭐ P1 BATCH 16: ONE ITERATION OF A STRING OPERATION, WITHOUT THE RIP WRITE.

This is P1 batch 15's `.strop` body verbatim, with the single `setRip nr` at the
end of each arm lifted out to the caller.  It is factored rather than copied
because batch 16 needs the SAME five iterations under a repeat prefix, and a
second copy of five subtly-ordered arms — the access-before-update rule, the
`.q` pointer write against the `sz` data access, `cmps`'s reversed operand order
— is five chances for the two copies to drift.  ⚠️ The refactor is guarded: the
twenty batch-15 vectors and their characterization lemmas run against it
unchanged, so a slip here is a RED differential and not a silent regression.

⛔ IT DELIBERATELY DOES NOT TOUCH RIP.  Both callers write RIP exactly once and
explicitly, so "which address this instruction leaves behind" is a decision
visible at the call site rather than an absence to be inferred.  Batch 16 is the
first form in this model whose RIP is sometimes its OWN address, and an
implicit-fallthrough spelling of that would be indistinguishable from a
forgotten write. -/
def stringIter (k : StringOp) (sz : Size) (s : Cpu) : Cpu :=
  let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
  let d : BitVec 64 := if s.flags.df then 0 - step else step
  let si := s.regs.get .rsi
  let di := s.regs.get .rdi
  match k with
  | .movs =>
      let v := s.readMem sz si
      let s := s.writeMem sz di v
      ((s.setReg .q .rsi (si + d)).setReg .q .rdi (di + d))
  | .stos =>
      let v := s.getReg sz .rax
      let s := s.writeMem sz di v
      s.setReg .q .rdi (di + d)
  -- ⚠️ LODS WRITES THE ACCUMULATOR THROUGH THE ORDINARY WIDTH RULE, so
  -- `lodsl` ZERO-EXTENDS into RAX while `lodsw` and `lodsb` MERGE (SDM
  -- Vol. 1 §3.4.1.1).  This is the one place in the group where `setReg`'s
  -- width behaviour is wanted rather than bypassed.
  | .lods =>
      let v := s.readMem sz si
      let s := s.setReg sz .rax v
      s.setReg .q .rsi (si + d)
  -- ⛔ SOURCE MINUS DESTINATION: `[RSI] − [RDI]`, not the AT&T print order.
  | .cmps =>
      let a := s.readMem sz si
      let b := s.readMem sz di
      let s := s.setFlags (Flags.sub sz a b s.flags)
      ((s.setReg .q .rsi (si + d)).setReg .q .rdi (di + d))
  -- SCAS is `RAX − [RDI]`, and only RDI moves.
  | .scas =>
      let a := s.getReg sz .rax
      let b := s.readMem sz di
      let s := s.setFlags (Flags.sub sz a b s.flags)
      s.setReg .q .rdi (di + d)


/-! ### The double-width accumulator pair (P1 BATCH 17)

⭐ THE PAIR IS ADDRESSED THROUGH TWO FUNCTIONS AND NOT WRITTEN OUT AT FOUR CALL
SITES, because the `.b` asymmetry is the whole difficulty and it should exist in
exactly one place.  "byte → AX, word → DX:AX, doubleword → EDX:EAX, quadword →
RDX:RAX" (SDM Vol. 2A, MUL, Table 3-x): at three widths the high half is RDX and
at the fourth it is **AH, the high byte of the SAME register the low half is
in**.  Both functions are total and neither has a special case a caller can
forget. -/
namespace Cpu

/-- The HIGH half of the accumulator pair at this width: `AH` at `.b`, the
`sz`-wide view of RDX otherwise. -/
def mdHi (s : Cpu) (sz : Size) : Val :=
  match sz with
  | .b => s.getReg .b .rax true
  | _ => s.getReg sz .rdx

/-- Write the pair: `lo` to the accumulator, `hi` to AH at `.b` and to RDX
otherwise.  ⚠️ The two writes go to the SAME register at `.b`, which is why the
low half is written first and the high half merges into the result — the other
order would leave AL holding the low bits of the high half. -/
def setMdPair (s : Cpu) (sz : Size) (lo hi : Val) : Cpu :=
  match sz with
  | .b => (s.setReg .b .rax lo).setReg .b .rax hi true
  | _ => (s.setReg sz .rax lo).setReg sz .rdx hi

end Cpu

/-! ## The packed (SIMD) operations -/

/-- One lane of a packed operation, folded from the top down.  ⚠️ `n` is the lane
COUNT and is never written by a caller: `vlanes` derives it. -/
private def vlanesAux (w : Nat) (f : BitVec w → BitVec w → BitVec w)
    (a b : BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | n + 1 =>
      (vlanesAux w f a b n) |||
        (((f (a.extractLsb' (n * w) w) (b.extractLsb' (n * w) w)).setWidth 128) <<< (n * w))

/-- ⭐⭐ THE PACKED COMBINATOR.  A packed operation applies `f` to each aligned
`w`-bit lane INDEPENDENTLY: no carry, no borrow and no flag crosses a lane
boundary (SDM Vol. 2B, PADDB/PADDW/PADDD/PADDQ — "the instructions do not record
a carry").  That independence is the whole content of "packed", and writing it
as one combinator rather than eight open-coded loops is what makes it checkable.

⚠️ **THE LANE COUNT IS DERIVED FROM THE WIDTH, NOT WRITTEN BESIDE IT.**  A first
draft passed the count as an argument — `vlanes 32 (· + ·) a b 4` — which is a
width and a count side by side, i.e. two sources for one fact, and the wrong pair
is a silently truncated register rather than a type error. `128 / w` cannot
disagree with `w`. -/
def vlanes (w : Nat) (f : BitVec w → BitVec w → BitVec w) (a b : BitVec 128) : BitVec 128 :=
  vlanesAux w f a b (128 / w)

/-- One interleaved PAIR of an unpack, folded from the top down.  Each pair is
`2*w` bits: the DESTINATION's lane low, the SOURCE's lane high — which is the
order SDM Vol. 2B gives and the order objdump prints
(`xmm0 = xmm0[0],xmm1[0],xmm0[1],xmm1[1],…`). -/
private def vunpackAux (w base : Nat) (dst src : BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      (vunpackAux w base dst src i)
        ||| (((dst.extractLsb' ((base + i) * w) w).setWidth 128) <<< (2 * i * w))
        ||| (((src.extractLsb' ((base + i) * w) w).setWidth 128) <<< ((2 * i + 1) * w))

/-- ⭐⭐ THE UNPACK COMBINATOR.  `hi` chooses which half of each operand is
consumed, and — as with `vlanes` — the COUNT is DERIVED rather than passed: an
unpack at lane width `w` produces `128 / (2*w)` pairs and consumes exactly that
many lanes from each operand, so the count and the base cannot disagree with the
width. -/
def vunpack (w : Nat) (hi : Bool) (dst src : BitVec 128) : BitVec 128 :=
  let pairs := 128 / (2 * w)
  vunpackAux w (if hi then pairs else 0) dst src pairs

/-- One lane of a UNARY packed operation, folded from the top down.  ⚠️ `n` is
the lane COUNT and is never written by a caller: `vlanes1` derives it, for the
reason `vlanes` does. -/
private def vlanes1Aux (w : Nat) (f : BitVec w → BitVec w) (a : BitVec 128) :
    Nat → BitVec 128
  | 0 => 0
  | n + 1 =>
      (vlanes1Aux w f a n) |||
        (((f (a.extractLsb' (n * w) w)).setWidth 128) <<< (n * w))

/-- ⭐⭐ THE UNARY PACKED COMBINATOR, and the reason it is not `vlanes` with a
constant second operand.

A packed SHIFT applies ONE count to every lane.  `vlanes` pairs lane `i` of `a`
with lane `i` of `b`, so expressing a shift through it would mean broadcasting
the count into all sixteen lanes first — which is a `BitVec 128` the SDM never
mentions, is wrong at any lane width where the count does not fit, and would make
the saturation rule below apply per lane to a value that has already been
truncated.  The count is a Nat here and stays one. -/
def vlanes1 (w : Nat) (f : BitVec w → BitVec w) (a : BitVec 128) : BitVec 128 :=
  vlanes1Aux w f a (128 / w)

/-- ⭐ D379 — PABS's lane, over 128 bits, through `vlanes1` (the unary combinator): `|x|` as an UNSIGNED result. `-x`
in `BitVec` is two's-complement negation, so the minimum maps to itself, which is the SDM's "80H → 80H" (it wraps; a
saturating abs would give 7FH). -/
def vabsApply (w : VAbsW) (b : BitVec 128) : BitVec 128 :=
  vlanes1 w.bits (fun y => if y.msb then -y else y) b

/-- ⭐⭐⭐ ONE LANE OF A PACKED SHIFT — THE SATURATING COUNT RULE, WHICH IS THE
WHOLE CONTENT OF THE GROUP (SDM Vol. 2B, PSLLW/PSRLW/PSRAW and their D and Q
forms).

A count at or above the lane width does NOT wrap and does not shift:

  * a LOGICAL shift, either direction, sets the lane to **all 0s**;
  * an ARITHMETIC right shift fills the lane with **the initial value of its own
    sign bit** — all 1s for a negative lane, all 0s for a non-negative one.

⛔⛔ **THE GUARD IS NOT A CONVENIENCE AND IT IS NOT REDUNDANT.**  Lean's own
`BitVec` shifts already saturate this way, so the two right-shift branches would
be correct without it — and the LEFT one would not merely be slow, it would
CRASH.  `x <<< (4294967299 : Nat)` — the exact count `psllw %xmm1,%xmm0` reads
when the count register's low quadword is 2^32 + 3 — is `INTERNAL PANIC:
Nat.shiftl exponent is too big`, measured on this toolchain in BOTH TIERS: the
interpreter (`#eval`) and the KERNEL (`by decide`).  So the guard must
short-circuit BEFORE the shift, and it is the left shift alone that needs it,
which is exactly the asymmetry that would let a partial repair look complete:
every `psrl`/`psra` vector would pass while `psll` at a large register count
took down the build.  `scripts/shift_guard_redprobe.sh` plants the unguarded
spelling and requires the panic — it cannot be a Lean red arm, because a
declaration that panics kills the process rather than failing to elaborate.

⚠️ Written uniformly over the three operations even though two do not need it,
because the SDM states the rule for all three and the code is where a reader
looks for it.  A guard present only where it is load-bearing would read as an
optimisation rather than as the architecture. -/
def vshiftLane (op : VShiftOp) (w : Nat) (x : BitVec w) (cnt : Nat) : BitVec w :=
  if cnt ≥ w then
    match op with
    | .sll | .srl => 0
    -- all sign bits: `-1` is `allOnes` at every width this is called at.
    | .sra => if x.msb then -1 else 0
  else
    match op with
    | .sll => x <<< cnt
    | .srl => x >>> cnt
    | .sra => x.sshiftRight cnt

/-- The packed shifts.  ⚠️ NO FLAG IS WRITTEN — "Flags Affected: None" for every
entry in the group, as for `vbinApply`.

⚠️ THE LANE COUNT IS DERIVED FROM THE WIDTH by `vlanes1`, never written here. -/
def vshiftApply (op : VShiftOp) (w : VShiftW) (a : BitVec 128) (cnt : Nat) :
    BitVec 128 :=
  match w with
  | .w8  => vlanes1 8  (fun x => vshiftLane op 8  x cnt) a
  | .w16 => vlanes1 16 (fun x => vshiftLane op 16 x cnt) a
  | .w32 => vlanes1 32 (fun x => vshiftLane op 32 x cnt) a
  | .w64 => vlanes1 64 (fun x => vshiftLane op 64 x cnt) a

/-- ⭐⭐⭐ `pslldq` / `psrldq` — THE WHOLE-REGISTER BYTE SHIFT, which is not a
packed operation and does not go through `vlanes1` at all.

⛔ Routing it through the lane combinator would be a claim that the SDM defines
it lane-wise, which it does not: it crosses every lane boundary by construction.
That is the same reason `vbinApply` keeps `pxor`/`pand`/`por` out of `vlanes`.

⚠️ THE COUNT IS IN BYTES AND SATURATES AT 16, not at 128.  `pslldq $0x14` zeroes
the register.  The guard is load-bearing here for the same reason it is in
`vshiftLane`, one step weaker: an immediate count cannot exceed 255, so
`8 * cnt` cannot reach the panic — but without the guard a count of 16..255
would still be a shift of 128..2040 bits, which Lean's `BitVec` truncates to the
right answer by luck rather than by the rule being written down. -/
def vshiftdqApply (left : Bool) (a : BitVec 128) (cnt : Nat) : BitVec 128 :=
  if cnt > 15 then 0
  else if left then a <<< (8 * cnt) else a >>> (8 * cnt)

/-- One selected lane of a permute, folded from the top down.  `base` is the
lane index the group starts at — 0 for `pshufd` and `pshuflw`, 4 for `pshufhw` —
and it offsets BOTH the source lane read and the destination lane written, which
is what makes one recursion serve all three kinds. -/
private def vselectAux (w : Nat) (src : BitVec 128) (sel base : Nat) :
    Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      (vselectAux w src sel base i)
        ||| (((src.extractLsb' ((base + (sel >>> (2 * i)) % 4) * w) w).setWidth 128)
              <<< ((base + i) * w))

/-- ⭐⭐ THE PERMUTE COMBINATOR — and the count it folds over comes from a
DIFFERENT place than every other combinator here.

⛔⛔ **`vlanes` DERIVES ITS COUNT FROM THE LANE WIDTH (`128 / w`); THIS ONE
CANNOT, AND TAKING THE REFLEX WOULD BE WRONG FOR BOTH WORD FORMS.**  A permute's
count is a property of the SELECTOR: an 8-bit immediate holds exactly four 2-bit
fields, so exactly four lanes are written — four of four at `w = 32`, and four of
EIGHT at `w = 16`, where the other four are copied through untouched.  `128 / 16`
is 8 and would permute the whole register, silently destroying the half
`pshuflw`/`pshufhw` are defined to preserve.

⇒ The literal 4 here is `8 / 2` — the immediate's width over a field's width —
and it is written once, in the one place the selector is decoded. -/
def vselect (w : Nat) (src : BitVec 128) (sel base : Nat) : BitVec 128 :=
  vselectAux w src sel base 4

/-- The permute group (SDM Vol. 2B, PSHUFD/PSHUFLW/PSHUFHW).

⚠️ **NO ARGUMENT IS THE DESTINATION'S OLD VALUE.**  Every lane of the result comes
from `src`: the permuted ones by selection, the untouched quadword by a copy.
A model that preserved the destination's other half instead — the reflex from
`vmovs`'s merge rule — is bit-identical to this one on every vector whose
destination already holds its source.

⚠️ NO FLAG IS WRITTEN ("Flags Affected: None" for all three). -/
def vshufApply (k : VShufKind) (src : BitVec 128) (sel : BitVec 8) : BitVec 128 :=
  match k with
  | .d  => vselect 32 src sel.toNat 0
  -- ⭐ THE TWO WORD FORMS ARE A SELECTION **OR-ED WITH A COPY**, and the two
  -- halves are disjoint by construction: `vselect 16 … 0` writes only lanes 0-3
  -- (bits 63:0) and `vselect 16 … 4` only lanes 4-7 (bits 127:64), so the `|||`
  -- cannot collide with the quadword beside it.
  | .lw => vselect 16 src sel.toNat 0 ||| ((src >>> 64) <<< 64)
  | .hw => vselect 16 src sel.toNat 4 ||| ((src <<< 64) >>> 64)
  -- ⭐ D428: MOVSHDUP / MOVSLDUP, PSHUFD's function at a FIXED selector (F5H, A0H); `sel` is not read.
  | .shdup => vselect 32 src 0xf5 0
  | .sldup => vselect 32 src 0xa0 0

/-- ⭐⭐⭐ P2 BATCH 37 — `shufps`, folded lane by lane.  Lanes 0-1 are read from
`a` (the DESTINATION) and lanes 2-3 from `b` (the SOURCE); lane `i`'s 2-bit
selector is the immediate's field `i`, and it indexes the FOUR lanes of whichever
operand that lane reads.

⚠️ `if i < 2 then a else b` IS THE WHOLE TWO-SOURCE CONTENT, and it is the one
line a reader coming from `vselectAux` must not skim: that combinator has a single
`src` and this one switches operand at the halfway point.  Getting it backwards
produces a model that is bit-identical to this one whenever `a = b`. -/
private def vshufpsAux (a b : BitVec 128) (sel : Nat) : Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      let src := if i < 2 then a else b
      (vshufpsAux a b sel i)
        ||| (((src.extractLsb' (((sel >>> (2 * i)) % 4) * 32) 32).setWidth 128)
              <<< (i * 32))

/-- ⭐⭐ THE TWO-SOURCE SHUFFLE COMBINATOR.  `a` is the DESTINATION and `b` the
SOURCE at both operand shapes, the same convention `vbinApply`'s unpack arm uses.

⛔ THE FOUR IS THE IMMEDIATE'S FIELD COUNT (8 bits over 2), not `128 / w` —
`vselect`'s reason, restated because this combinator folds a different count for
each kind: `ps` writes four 32-bit lanes and `pd` writes two 64-bit ones, and
`pd` reads only the immediate's LOW TWO BITS.

⚠️ `shufpd` IS WRITTEN OUT RATHER THAN FOLDED.  Two lanes and two one-bit
selectors is a fold whose recursion would be longer than the thing it computes,
and a fold here would put a `%` and a shift on the kernel's path for no reuse. -/
def vshufpApply (k : VShufpKind) (a b : BitVec 128) (sel : BitVec 8) : BitVec 128 :=
  match k with
  | .ps => vshufpsAux a b sel.toNat 4
  | .pd =>
      ((a.extractLsb' ((sel.toNat % 2) * 64) 64).setWidth 128)
        ||| (((b.extractLsb' (((sel.toNat >>> 1) % 2) * 64) 64).setWidth 128) <<< 64)

/-- ⭐ D424 — VPERMQ's fold, from the top down: output quadword `i` is quadword `sel[2i+1:2i]` of the WHOLE 256-bit
`src`. The index ranges over all four quadwords; nothing here knows where one 128-bit lane ends. -/
def vpermqAux (src : BitVec 256) (sel : Nat) : Nat → BitVec 256
  | 0 => 0
  | i + 1 =>
      (vpermqAux src sel i)
        ||| (((src.extractLsb' (((sel >>> (2 * i)) % 4) * 64) 64).setWidth 256) <<< (i * 64))

/-- ⭐ D424 — VPERMQ (SDM Vol. 2C): `DEST.q[i] := SRC.q[imm8[2i+1:2i]]`, i = 0..3. The source is given as its two 128-bit
lanes and the result returned as its (low, high) lanes, for `setYmm`.

⛔ THIS IS NOT A 128-BIT FUNCTION APPLIED PER LANE, unlike every VEX.256 arm before it: an output quadword in the low
lane may come from the high lane and the reverse. A per-lane model (`SRC.q[2·lane + imm8 bit]`, D424 wrong rule (e))
agrees with this one whenever every 2-bit field selects within its own lane, so set V's imm8 values put every value 0-3
in every field. -/
def vpermqApply (lo hi : BitVec 128) (sel : BitVec 8) : BitVec 128 × BitVec 128 :=
  let r := vpermqAux (hi ++ lo) sel.toNat 4
  (r.setWidth 128, (r >>> 128).setWidth 128)

/-- ⭐ D431 — VPERMD's fold, from the top down: output dword `i` is dword `idx.d[i] & 7` of the WHOLE 256-bit `src`
(`vpermqAux`'s shape, at dwords and with the selectors in a register). -/
def vpermdAux (src idx : BitVec 256) : Nat → BitVec 256
  | 0 => 0
  | i + 1 =>
      (vpermdAux src idx i)
        ||| (((src.extractLsb' (((idx.extractLsb' (i * 32) 32).toNat % 8) * 32) 32).setWidth 256) <<< (i * 32))

/-- ⭐ D431 — VPERMD / VPERMPS (SDM Vol. 2C): `DEST.d[i] := SRC.d[IDX.d[i] & 7]`, i = 0..7, the indices and the source each
given as their two 128-bit lanes and the result returned as its (low, high) lanes, for `setYmm`. Like `vpermqApply`, NOT a
128-bit function per lane (D431 wrong rule (c) selects within each lane). -/
def vpermdApply (ilo ihi lo hi : BitVec 128) : BitVec 128 × BitVec 128 :=
  let r := vpermdAux (hi ++ lo) (ihi ++ ilo) 8
  (r.setWidth 128, (r >>> 128).setWidth 128)

/-- ⭐ D431 — VPERMILPS (variable)'s fold over one 128-bit lane, from the top down: dword `i` is `a`'s dword
`ctl.d[i] & 3`. -/
def vpermilAux (a ctl : BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      (vpermilAux a ctl i)
        ||| (((a.extractLsb' (((ctl.extractLsb' (i * 32) 32).toNat % 4) * 32) 32).setWidth 128) <<< (i * 32))

/-- ⭐ D431 — one 128-bit lane of VPERMILPS, the variable form (SDM Vol. 2C): `a` the data (VEX.vvvv), `ctl` the control. -/
def vpermilApply (a ctl : BitVec 128) : BitVec 128 := vpermilAux a ctl 4

/-- ⭐ D424 — the blend's fold, from the top down: element `i` (`w` bits) from `b` where bit `i` of `sel` is set, else
from `a`. -/
def vblendAux (w : Nat) (a b : BitVec 128) (sel : Nat) : Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      let src := if (sel >>> i) % 2 = 1 then b else a
      (vblendAux w a b sel i) ||| (((src.extractLsb' (i * w) w).setWidth 128) <<< (i * w))

/-- ⭐ D424 — one 128-bit lane of VPBLENDD / VPBLENDW (SDM Vol. 2C VPBLENDD; Vol. 2B PBLENDW): four dwords read imm8[3:0]
(imm8[7:4] is not read by this lane), eight words read imm8[7:0]. `a` is SRC1 (VEX.vvvv) and `b` SRC2; a SET bit takes
`b` (D424 wrong rule (g) inverts it). The VEX.256 high lane is this function at `VBlendKind.hiSel`. -/
def vblendApply (k : VBlendKind) (a b : BitVec 128) (sel : BitVec 8) : BitVec 128 :=
  match k with
  | .d => vblendAux 32 a b sel.toNat 4
  | .w => vblendAux 16 a b sel.toNat 8
  -- D430 (F4 (A)): VBLENDPS is VPBLENDD's bit function.
  | .ps => vblendAux 32 a b sel.toNat 4

/-- ⭐ D426 — one candidate lane of VPERM2I128, by a 2-bit selector: 0 is SRC1's low lane, 1 its high lane, 2 SRC2's low
lane and 3 its high lane (SDM Vol. 2C VPERM2I128, `SELECT4`). -/
def vperm2Pick (a0 a1 b0 b1 : BitVec 128) (k : Nat) : BitVec 128 :=
  if k % 4 = 0 then a0 else if k % 4 = 1 then a1 else if k % 4 = 2 then b0 else b1

/-- ⭐ D426 — VPERM2I128 / VPERM2F128 (SDM Vol. 2C): SRC1 as its lanes `a0 a1` and SRC2 as `b0 b1`; the result as its
(low, high) lanes for `setYmm`. The low lane is candidate imm8[1:0], or zero if imm8[3]; the high lane is candidate
imm8[5:4], or zero if imm8[7]. Bits 2 and 6 are read by neither (D426 set X asks both). -/
def vperm2Apply (a0 a1 b0 b1 : BitVec 128) (sel : BitVec 8) : BitVec 128 × BitVec 128 :=
  (if sel.getLsbD 3 then 0 else vperm2Pick a0 a1 b0 b1 sel.toNat,
   if sel.getLsbD 7 then 0 else vperm2Pick a0 a1 b0 b1 (sel.toNat >>> 4))

/-- ⭐ D427 — the extension fold, from the top down: destination element `i` (`t` bits) is source element `i` (`f` bits),
sign-extended if `sx` else zero-extended. -/
def vpmovxAux (sx : Bool) (f t : Nat) (src : BitVec 128) : Nat → BitVec 256
  | 0 => 0
  | i + 1 =>
      let e := src.extractLsb' (i * f) f
      let x : BitVec t := if sx then e.signExtend t else e.setWidth t
      (vpmovxAux sx f t src i) ||| ((x.setWidth 256) <<< (i * t))

/-- ⭐ D427 — PMOVZX / PMOVSX (SDM Vol. 2B): all 256/t destination elements from the source's low elements. A legacy or
VEX.128 form keeps the low 128 bits (128/t elements); VEX.256 keeps all 256, so its HIGH lane comes from the source's
later elements, never from a second application to the high lane. -/
def vpmovxApply (sx : Bool) (k : PmovKind) (src : BitVec 128) : BitVec 256 :=
  vpmovxAux sx k.fromBits k.toBits src (256 / k.toBits)

/-- ⭐ D429 — the variable blend's fold, from the top down: element `i` (`w` bits) from `b` if the TOP bit of `m`'s element
`i` is set, else from `a`. -/
def vblendvAux (w : Nat) (a b m : BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      let src := if m.getLsbD ((i + 1) * w - 1) then b else a
      (vblendvAux w a b m i) ||| (((src.extractLsb' (i * w) w).setWidth 128) <<< (i * w))

/-- ⭐ D429 — one 128-bit lane of VPBLENDVB / VBLENDVPS / VBLENDVPD (SDM Vol. 2C): `a` is SRC1, `b` SRC2 and `m` the MASK;
the element width is the kind's (wrong rule (e) reads the FP blends at byte granularity). -/
def vblendvApply (k : VBlendvKind) (a b m : BitVec 128) : BitVec 128 :=
  vblendvAux k.bits a b m (128 / k.bits)

/-- ⭐ D427 — the source a PMOVX memory form reads: exactly `bits` bits (16, 32, 64 or 128) at `a`, zero above. -/
def pmovxRead (s : Cpu) (a : BitVec 64) (bits : Nat) : BitVec 128 :=
  if bits = 16 then (s.readMem .w a).setWidth 128
  else if bits = 32 then (s.readMem .d a).setWidth 128
  else if bits = 64 then (s.readMem .q a).setWidth 128
  else s.readMem128 a

/-! ### D336 (V1b) — PSHUFB, PALIGNR, PINSRD/Q, PEXTRD/Q

x86isa refuses all six (`scripts/oracle_availability.py`), so each is refereed by a
processor (`hwprobe/mk_shuf_rows.py`, D336) and pinned to the same rows by `decide`
in `Tests/AnchorsShuf.lean`.  None writes a flag. -/

/-- One byte of PSHUFB, folded from the top down: control byte `i` of `ctl` either
zeroes result byte `i` (its bit 7) or selects byte `ctl[8i+3:8i]` of `a`, the
destination's ORIGINAL value.  ⚠️ Bits 6:4 of the control byte are ignored — the
index is taken `% 16`, never the whole low seven bits. -/
def vshufbAux (a ctl : BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      let c := ctl.extractLsb' (8 * i) 8
      (vshufbAux a ctl i)
        ||| (if c.msb then 0
             else ((a.extractLsb' (8 * (c.toNat % 16)) 8).setWidth 128) <<< (8 * i))

/-- PSHUFB (SDM Vol. 2B): sixteen bytes, each from `a` (the destination) by the
matching control byte of `ctl` (the source), or zero. -/
def vshufbApply (a ctl : BitVec 128) : BitVec 128 := vshufbAux a ctl 16

/-- PALIGNR (SDM Vol. 2B): `((DEST << 128) OR SRC) >> (imm × 8)`, low 128 bits.
⚠️ The guard is the rule, not an optimisation: at `imm ≥ 32` the whole 256-bit
concatenation has been shifted out and the result is zero. -/
def valignrApply (dst src : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  if imm.toNat > 31 then 0
  else ((((dst.setWidth 256) <<< 128) ||| src.setWidth 256) >>> (8 * imm.toNat)).setWidth 128

/-- The lane PINSR*/PEXTR* select: `imm[1:0]` at 32 bits, `imm[0]` at 64 — the
lane count is `128 / width`, and the imm8 bits above it are ignored. -/
def vlaneSel (sz : Size) (imm : BitVec 8) : Nat := imm.toNat % (128 / sz.bits)

/-- PINSRD/PINSRQ (SDM Vol. 2B): the `sz`-bit `v` replaces lane `vlaneSel sz imm`
of `dst`; every other bit of `dst` is kept. -/
def vinsrApply (sz : Size) (dst : BitVec 128) (v : Val) (imm : BitVec 8) : BitVec 128 :=
  let sh := sz.bits * vlaneSel sz imm
  let m : BitVec 128 := ((Value.trunc sz (BitVec.allOnes 64)).setWidth 128) <<< sh
  (dst &&& ~~~m) ||| (((Value.trunc sz v).setWidth 128) <<< sh)

/-- PEXTRD/PEXTRQ (SDM Vol. 2B): lane `vlaneSel sz imm` of `src`, zero above the
width (a GPR write then zero-extends a 32-bit lane by the ordinary rule; a memory
write stores `sz.bits / 8` bytes of it, D362). -/
def vextrApply (sz : Size) (src : BitVec 128) (imm : BitVec 8) : Val :=
  (src.extractLsb' (sz.bits * vlaneSel sz imm) sz.bits).setWidth 64

/-- ⭐ D415 — PINSRW at `%mm` (SDM Vol. 2B PINSRW, the 64-bit operand): word `imm[1:0]` of `dst` := `v[15:0]`, the
other three kept. `vinsrApply` on the zero-extended register with the select masked to the four words. -/
def mmxInsrw (dst : BitVec 64) (v : Val) (imm : BitVec 8) : BitVec 64 :=
  (vinsrApply .w (dst.setWidth 128) v (imm &&& 3)).setWidth 64

/-- ⭐ D415 — PEXTRW from `%mm`: word `imm[1:0]` of `src`, zero above. -/
def mmxExtrw (src : BitVec 64) (imm : BitVec 8) : Val :=
  vextrApply .w (src.setWidth 128) (imm &&& 3)

/-! ### D338 (V2) — SHA256MSG1, SHA256MSG2, SHA256RNDS2 (SHA-NI, legacy SSE)

x86isa refuses all three (`scripts/oracle_availability.py`, D338 prediction 1), so
each is refereed by a processor (`hwprobe/mk_sha_rows.py`, D338) and pinned to the
same rows by `decide` in `Tests/AnchorsSha.lean`.  None writes a flag.  The six
functions of FIPS 180-4 §4.1.2 are stated once, on 32-bit words, and every rule
below is built from them; dword `i` of a 128-bit value is bits `32i+31 : 32i`. -/

/-- FIPS 180-4 σ0 (the SDM's `σ0`): `ROR 7 ⊕ ROR 18 ⊕ SHR 3`. -/
def shaSig0 (w : BitVec 32) : BitVec 32 := w.rotateRight 7 ^^^ w.rotateRight 18 ^^^ (w >>> 3)
/-- FIPS 180-4 σ1: `ROR 17 ⊕ ROR 19 ⊕ SHR 10`. -/
def shaSig1 (w : BitVec 32) : BitVec 32 := w.rotateRight 17 ^^^ w.rotateRight 19 ^^^ (w >>> 10)
/-- FIPS 180-4 Σ0: `ROR 2 ⊕ ROR 13 ⊕ ROR 22`. -/
def shaSum0 (a : BitVec 32) : BitVec 32 := a.rotateRight 2 ^^^ a.rotateRight 13 ^^^ a.rotateRight 22
/-- FIPS 180-4 Σ1: `ROR 6 ⊕ ROR 11 ⊕ ROR 25`. -/
def shaSum1 (e : BitVec 32) : BitVec 32 := e.rotateRight 6 ^^^ e.rotateRight 11 ^^^ e.rotateRight 25
/-- FIPS 180-4 Ch: `(E ∧ F) ⊕ (¬E ∧ G)`. -/
def shaCh (e f g : BitVec 32) : BitVec 32 := (e &&& f) ^^^ (~~~e &&& g)
/-- FIPS 180-4 Maj: `(A ∧ B) ⊕ (A ∧ C) ⊕ (B ∧ C)`. -/
def shaMaj (a b c : BitVec 32) : BitVec 32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- Dword `i` of a 128-bit value. -/
def shaD (x : BitVec 128) (i : Nat) : BitVec 32 := x.extractLsb' (32 * i) 32

/-- Four dwords to a 128-bit value, HIGH first: `shaPack d3 d2 d1 d0` (the SDM's
`DEST[127:96] … DEST[31:0]` order). -/
def shaPack (d3 d2 d1 d0 : BitVec 32) : BitVec 128 :=
  (d3.setWidth 128 <<< 96) ||| (d2.setWidth 128 <<< 64) ||| (d1.setWidth 128 <<< 32) ||| d0.setWidth 128

/-- SHA256MSG1 (SDM Vol. 2B) on the dword `w4 = SRC2[31:0]`: `W3 + σ0(W4) : W2 + σ0(W3) :
W1 + σ0(W2) : W0 + σ0(W1)`, W3..W0 the dwords of SRC1.  Stated on `w4` so that "only
SRC2's LOW dword is read" is the TYPE of the argument, not a remark. -/
def sha256msg1W (src1 : BitVec 128) (w4 : BitVec 32) : BitVec 128 :=
  shaPack (shaD src1 3 + shaSig0 w4) (shaD src1 2 + shaSig0 (shaD src1 3))
    (shaD src1 1 + shaSig0 (shaD src1 2)) (shaD src1 0 + shaSig0 (shaD src1 1))

/-- SHA256MSG2 (SDM Vol. 2B) on `w14 = SRC2[95:64]`, `w15 = SRC2[127:96]`:
`W16 := SRC1[31:0] + σ1(W14)`, `W17 := SRC1[63:32] + σ1(W15)`, and ⚠️ `W18`, `W19`
from `W16`, `W17` — the serial chain the SDM's Operation states.  DEST = W19:W18:W17:W16. -/
def sha256msg2W (src1 : BitVec 128) (w14 w15 : BitVec 32) : BitVec 128 :=
  let w16 := shaD src1 0 + shaSig1 w14
  let w17 := shaD src1 1 + shaSig1 w15
  shaPack (shaD src1 3 + shaSig1 w17) (shaD src1 2 + shaSig1 w16) w17 w16

/-- One FIPS 180-4 round on `(A, B, C, D, E, F, G, H)` with the word `wk` (= K[t] + W[t]):
`T1 := H + Σ1(E) + Ch(E,F,G) + wk`, `T2 := Σ0(A) + Maj(A,B,C)`, and the state shifts to
`(T1+T2, A, B, C, D+T1, E, F, G)`. -/
def shaRound (st : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
    (wk : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (a, b, c, d, e, f, g, h) := st
  let t1 := h + shaSum1 e + shaCh e f g + wk
  let t2 := shaSum0 a + shaMaj a b c
  (t1 + t2, a, b, c, d + t1, e, f, g)

/-- SHA256RNDS2 (SDM Vol. 2B) on `wk0 = XMM0[31:0]`, `wk1 = XMM0[63:32]`: A B E F from
SRC2 (`[127:96] [95:64] [63:32] [31:0]`), C D G H from SRC1 (the same positions), two
rounds, DEST := A₂ : B₂ : E₂ : F₂.  ⚠️ Stated on the two words, so "XMM0's high
quadword is not read" is the TYPE again. -/
def sha256rnds2W (src1 src2 : BitVec 128) (wk0 wk1 : BitVec 32) : BitVec 128 :=
  let s0 := (shaD src2 3, shaD src2 2, shaD src1 3, shaD src1 2,
             shaD src2 1, shaD src2 0, shaD src1 1, shaD src1 0)
  let (a, b, _, _, e, f, _, _) := shaRound (shaRound s0 wk0) wk1
  shaPack a b e f

/-- The three kinds on the WHOLE operands — SRC1 (the destination's value), SRC2, and
XMM0 — each reading only the dwords its rule names. -/
def shaApply (k : ShaKind) (src1 src2 xmm0 : BitVec 128) : BitVec 128 :=
  match k with
  | .msg1 => sha256msg1W src1 (shaD src2 0)
  | .msg2 => sha256msg2W src1 (shaD src2 2) (shaD src2 3)
  | .rnds2 => sha256rnds2W src1 src2 (shaD xmm0 0) (shaD xmm0 1)

/-! ### D342 (V4) — the AES round and the carry-less product

x86isa refuses AESENC, AESENCLAST and PCLMULQDQ (and their VEX forms); `hwprobe/mk_aes_rows.py`
referees them (D342) and `Tests/AnchorsAes.lean` pins this model to the same rows.  The state is
FIPS-197's column-major 4×4 matrix: byte `r + 4c` (bits 8(r+4c)+7 : 8(r+4c)) is s[r][c]. -/

/-- FIPS-197 Figure 7, the S-box, as a TABLE — GENERATED by `hwprobe/mk_aes_rows.py`'s derivation
(the GF(2^8) inverse, then the affine map), never typed; `Tests/AnchorsAes.lean` holds the model
to FIPS-197 Appendix B round by round. -/
def aesSbox : List (BitVec 8) := [
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16 ]

/-- Byte `i` of a 128-bit value. -/
def aesByte (v : BitVec 128) (i : Nat) : BitVec 8 := v.extractLsb' (8 * i) 8

/-- The 128-bit value whose byte `i` is `f i`. -/
def aesOfBytes (f : Nat → BitVec 8) : BitVec 128 :=
  (List.range 16).foldl (fun acc i => acc ||| ((f i).setWidth 128 <<< (8 * i))) 0

/-- ShiftRows (FIPS-197 §5.1.2): s'[r][c] = s[r][(c + r) mod 4]. -/
def aesShiftRows (v : BitVec 128) : BitVec 128 :=
  aesOfBytes fun i => aesByte v (i % 4 + 4 * ((i / 4 + i % 4) % 4))

/-- SubBytes (FIPS-197 §5.1.1): every byte through the S-box. -/
def aesSubBytes (v : BitVec 128) : BitVec 128 :=
  aesOfBytes fun i => aesSbox.getD (aesByte v i).toNat 0

/-- Multiplication by x in GF(2^8) mod x^8 + x^4 + x^3 + x + 1 (FIPS-197 §4.2.1). -/
def aesXtime (b : BitVec 8) : BitVec 8 := (b <<< 1) ^^^ (if b.msb then 0x1b else 0)

/-- MixColumns (FIPS-197 §5.1.3): each column times {03}x³ + {01}x² + {01}x + {02}, i.e.
s'[r][c] = 2·s[r][c] ⊕ 3·s[r+1][c] ⊕ s[r+2][c] ⊕ s[r+3][c] (rows mod 4). -/
def aesMixColumns (v : BitVec 128) : BitVec 128 :=
  aesOfBytes fun i =>
    let a := fun k => aesByte v (4 * (i / 4) + (i % 4 + k) % 4)
    aesXtime (a 0) ^^^ (aesXtime (a 1) ^^^ a 1) ^^^ a 2 ^^^ a 3

/-- One AES encryption round (SDM Vol. 2A AESENC / AESENCLAST): ShiftRows, SubBytes, then
MixColumns unless `last`, then the round key XORed in. -/
def aesRound (last : Bool) (state key : BitVec 128) : BitVec 128 :=
  let s := aesSubBytes (aesShiftRows state)
  (if last then s else aesMixColumns s) ^^^ key

/-- The carry-less product of two 64-bit values: bit 127 is always 0. -/
def clmul64 (a b : BitVec 64) : BitVec 128 :=
  (List.range 64).foldl
    (fun acc i => if b.getLsbD i then acc ^^^ (a.setWidth 128 <<< i) else acc) 0

/-- PCLMULQDQ (SDM Vol. 2B): `src1`'s quadword imm8[0] times `src2`'s quadword imm8[4]; every other
bit of imm8 is ignored. -/
def pclmulApply (src1 src2 : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  clmul64 (if imm.getLsbD 0 then (src1 >>> 64).setWidth 64 else src1.setWidth 64)
    (if imm.getLsbD 4 then (src2 >>> 64).setWidth 64 else src2.setWidth 64)

/-- One saturated byte of `packuswb`, folded from the top down.  ⚠️ The source
lane is read SIGNED and the result lane is UNSIGNED, which is the asymmetry the
instruction is named for: a negative word becomes 0, not 255. -/
private def vpackusAux (src : BitVec 128) (base : Nat) : Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      let w := src.extractLsb' ((i) * 16) 16
      let b : BitVec 8 :=
        if w.msb then 0                       -- negative saturates DOWN to 0
        else if 255 < w.toNat then 255        -- and above 255 UP to 255
        else w.setWidth 8
      (vpackusAux src base i) ||| ((b.setWidth 128) <<< ((base + i) * 8))

/-- ⭐⭐ `packuswb`'s combinator.  The DESTINATION's eight words become the low
eight bytes and the SOURCE's the high eight — the order the SDM gives and the one
objdump's own comment shows. -/
def vpackus (dst src : BitVec 128) : BitVec 128 :=
  vpackusAux dst 0 8 ||| vpackusAux src 8 8

/-! ### D335 (V1a) — the packed-integer arithmetic x86isa refuses, refereed by silicon

Every helper below is the SDM Vol. 2B Operation of one instruction, read at the lane width the rule
names.  ⚠️ A pair-reading rule (`pmaddwd` reads two words per dword, `pmaddubsw` two bytes per word,
`psadbw` eight bytes per quadword, `pmuludq` the low dword of each quadword) IS lane-wise at the WIDER
width — lane `i` of the result depends only on lane `i` of each operand there — so it goes through
`vlanes` at that width rather than a new fold.  `packssdw` NARROWS, as `packuswb` does, and gets its
own fold for `vpackus`'s reason. -/

/-- SaturateToSignedWord of a value held sign-extended in 32 bits (SDM Vol. 2B, PACKSSDW/PADDSW/PMADDUBSW):
below −32768 gives 8000H, above 32767 gives 7FFFH, else the low word. -/
def ssatW (v : BitVec 32) : BitVec 16 :=
  if v.slt (0xFFFF8000 : BitVec 32) then 0x8000
  else if (0x00007FFF : BitVec 32).slt v then 0x7FFF
  else v.setWidth 16

/-- One dword of `pmaddwd`: two SIGNED word products ADDED, mod 2^32 — no saturation; the one overflowing
case (all four words 8000H) wraps to 80000000H, as the SDM says. -/
def vmaddwdLane (x y : BitVec 32) : BitVec 32 :=
  (x.extractLsb' 0 16).signExtend 32 * (y.extractLsb' 0 16).signExtend 32
    + (x.extractLsb' 16 16).signExtend 32 * (y.extractLsb' 16 16).signExtend 32

/-- One word of `pmaddubsw`: the DESTINATION's two bytes UNSIGNED (`setWidth`), the SOURCE's two SIGNED
(`signExtend`), the pair summed and signed-saturated.  ⛔ The asymmetry is the instruction. -/
def vmaddubswLane (x y : BitVec 16) : BitVec 16 :=
  ssatW ((x.extractLsb' 0 8).setWidth 32 * (y.extractLsb' 0 8).signExtend 32
    + (x.extractLsb' 8 8).setWidth 32 * (y.extractLsb' 8 8).signExtend 32)

/-- ⭐ Z3-C1 (D526): one dword of VPDPBUSD's products, before the accumulator: the FOUR products of `x`'s bytes UNSIGNED
(`setWidth`, src1) and `y`'s bytes SIGNED (`signExtend`, src2), summed mod 2^32 — no saturation (SDM Vol. 2C VPDPBUSD).
Each product is exact in 32 bits (255 × −128 to 255 × 127). ⛔ NOT `vmaddubswLane` twice: that one SATURATES each pair
to 16 bits (D495 §2), which a pair of 255 × 127 products exceeds. -/
def vdpbusdLane (x y : BitVec 32) : BitVec 32 :=
  (x.extractLsb' 0 8).setWidth 32 * (y.extractLsb' 0 8).signExtend 32
    + (x.extractLsb' 8 8).setWidth 32 * (y.extractLsb' 8 8).signExtend 32
    + (x.extractLsb' 16 8).setWidth 32 * (y.extractLsb' 16 8).signExtend 32
    + (x.extractLsb' 24 8).setWidth 32 * (y.extractLsb' 24 8).signExtend 32

/-- One word of `pmulhrsw`: `TEMP := ((x*y) >> 14) + 1; result := TEMP[16:1]`, the product SIGNED 32-bit.
⚠️ The shift may be logical: bits 16:1 of the result read product bits 30:14 and a carry upward, which an
arithmetic and a logical shift agree on. -/
def vmulhrswLane (x y : BitVec 16) : BitVec 16 :=
  (((x.signExtend 32 * y.signExtend 32) >>> 14) + 1).extractLsb' 1 16

/-- One quadword of `psadbw`: the sum of the eight unsigned byte differences' absolute values, in the low
word; the 48 bits above it are ZERO by construction (the sum is at most 8 × 255 = 7F8H). -/
def vsadLane (x y : BitVec 64) : BitVec 64 :=
  (List.range 8).foldl (fun acc i =>
    let p := (x.extractLsb' (8 * i) 8).toNat
    let q := (y.extractLsb' (8 * i) 8).toNat
    acc + BitVec.ofNat 64 (if q ≤ p then p - q else q - p)) 0

/-- One signed-saturated word of `packssdw`, folded from the top down (`vpackusAux`'s shape). -/
private def vpackssAux (src : BitVec 128) (base : Nat) : Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      (vpackssAux src base i) ||| (((ssatW (src.extractLsb' (i * 32) 32)).setWidth 128) <<< ((base + i) * 16))

/-- `packssdw`: the DESTINATION's four dwords become the LOW four words, the SOURCE's the high four. -/
def vpackss (dst src : BitVec 128) : BitVec 128 :=
  vpackssAux dst 0 4 ||| vpackssAux src 4 4

/-- ⭐ D431 — SaturateSignedDwordToUnsignedWord (SDM Vol. 2B, PACKUSDW): a negative dword gives 0, one above FFFFH gives
FFFFH, else its low word. The second test is unsigned, and is reached only with the sign bit clear. -/
def usatDW (v : BitVec 32) : BitVec 16 :=
  if v.msb then 0
  else if (0xFFFF : BitVec 32).ult v then 0xFFFF
  else v.setWidth 16

/-- One unsigned-saturated word of `packusdw`, folded from the top down (`vpackssAux`'s shape). -/
private def vpackusdAux (src : BitVec 128) (base : Nat) : Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      (vpackusdAux src base i) ||| (((usatDW (src.extractLsb' (i * 32) 32)).setWidth 128) <<< ((base + i) * 16))

/-- ⭐ D431 — `packusdw`: the DESTINATION's (SRC1's) four dwords become the LOW four words, the SOURCE's the high four,
each saturated UNSIGNED (D431 wrong rule (f) is `vpackss`'s signed saturation). -/
def vpackusd (dst src : BitVec 128) : BitVec 128 :=
  vpackusdAux dst 0 4 ||| vpackusdAux src 4 4

/-- ⭐ D409 — SaturateSignedWordToSignedByte (SDM Vol. 2B, PACKSSWB/PADDSB/PSUBSB), `ssatW` at bytes: a value held
sign-extended in 16 bits below −128 gives 80H, above 127 gives 7FH, else the low byte. -/
def ssatB (v : BitVec 16) : BitVec 8 :=
  if v.slt (0xFF80 : BitVec 16) then 0x80
  else if (0x007F : BitVec 16).slt v then 0x7F
  else v.setWidth 8

/-- One signed-saturated byte of `packsswb`, folded from the top down (`vpackssAux` at bytes). -/
private def vpacksswbAux (src : BitVec 128) (base : Nat) : Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      (vpacksswbAux src base i) ||| (((ssatB (src.extractLsb' (i * 16) 16)).setWidth 128) <<< ((base + i) * 8))

/-- ⭐ D409 — `packsswb`: the DESTINATION's eight words become the LOW eight bytes, the SOURCE's the high eight
(`vpackus`'s order), each SIGNED-saturated to a SIGNED byte. ⛔ `packuswb` saturates the same words to UNSIGNED bytes;
the two agree only on words in 0..127. -/
def vpacksswb (dst src : BitVec 128) : BitVec 128 :=
  vpacksswbAux dst 0 8 ||| vpacksswbAux src 8 8

/-- One horizontal sum of `phaddw`/`phaddd`, folded from the top down (`vpackssAux`'s shape): result element `base + i`
is `src`'s elements `2i` and `2i + 1` summed in their own width (wrapping). -/
private def vhaddAux (w : Nat) (src : BitVec 128) (base : Nat) : Nat → BitVec 128
  | 0 => 0
  | i + 1 =>
      (vhaddAux w src base i) |||
        (((src.extractLsb' (2 * i * w) w + src.extractLsb' ((2 * i + 1) * w) w).setWidth 128) <<< ((base + i) * w))

/-- ⭐ D420 — PHADDW (`w` = 16) and PHADDD (`w` = 32), SDM Vol. 2B: the DESTINATION's adjacent pairs summed become the LOW
half, the SOURCE's the high half (`vpackss`'s order), each sum wrapping in the element's width. The pair count per operand
is DERIVED, `64 / w`, as `vlanes` derives its lane count. -/
def vhadd (w : Nat) (dst src : BitVec 128) : BitVec 128 :=
  vhaddAux w dst 0 (64 / w) ||| vhaddAux w src (64 / w) (64 / w)

/-- ⭐ D441 — PHADDSW (SDM Vol. 2B): PHADDW's pairing (DEST's four adjacent word pairs to the low four words, SRC's to the
high four) with each sum SIGNED-SATURATED to [−32768, 32767]. Moved VERBATIM from step (a)'s draft (D441 §6). -/
def phaddswRule (d s : BitVec 128) : BitVec 128 :=
  let sw (x : BitVec 128) (i : Nat) : Int := ((x >>> (16 * i)).setWidth 16).toInt
  let sat (v : Int) : BitVec 128 := BitVec.ofInt 16 (max (-32768) (min 32767 v)) |>.setWidth 128
  (List.range 8).foldl (fun acc i =>
    let src := if i < 4 then d else s
    let j := i % 4
    acc ||| (sat (sw src (2 * j) + sw src (2 * j + 1)) <<< (16 * i))) 0

/-- The packed binary operations.  ⚠️ NO FLAG IS WRITTEN BY ANY OF THEM — SDM
Vol. 2B gives "Flags Affected: None" for every entry here, and the easiest way to
get a packed operation wrong is to reach for `BinKind`'s flag machinery by
analogy.  `step`'s arm below writes XMM and RIP and nothing else. -/
def vbinApply (k : VBinKind) (a b : BitVec 128) : BitVec 128 :=
  match k with
  -- The bitwise trio: lane-independent, so they do not go through `vlanes` at
  -- all.  Routing them through a one-lane call would be a claim that the SDM
  -- defines them lane-wise, which it does not.
  -- ⭐ P2 BATCH 34.  The `ps`/`pd` spellings are the SAME function at another
  -- opcode, so they join the arm rather than copying it: nine new kinds, three
  -- new arms.  A second `a &&& b` under another name would diverge the day one
  -- of them is corrected ([[feedback-a-duplicate-born-in-agreement]]).
  | .xor | .xorps | .xorpd => a ^^^ b
  | .and | .andps | .andpd => a &&& b
  | .or  | .orps  | .orpd  => a ||| b
  -- ⛔⛔ THE DESTINATION IS COMPLEMENTED, NOT THE SOURCE (SDM Vol. 2B, PANDN:
  -- `DEST ← (NOT DEST) AND SRC`), and `a` is the destination at both operand
  -- shapes.  `a &&& (~~~b)` is the model the mnemonic suggests and it is a
  -- different function wherever the operands differ — planted as
  -- `wrongAndnComplementsSource`.  ⭐ K agrees independently: `pandn_xmm_xmm.k`
  -- is `andMInt(negMInt(DEST), SRC)`.
  | .andn | .andnps | .andnpd => (~~~a) &&& b
  | .addb => vlanes 8  (· + ·) a b
  | .addw => vlanes 16 (· + ·) a b
  | .addd => vlanes 32 (· + ·) a b
  | .addq => vlanes 64 (· + ·) a b
  | .subb => vlanes 8  (· - ·) a b
  | .subw => vlanes 16 (· - ·) a b
  | .subd => vlanes 32 (· - ·) a b
  | .subq => vlanes 64 (· - ·) a b
  -- ⭐ THE UNPACKS: `a` is the DESTINATION and takes the low half of each pair.
  | .unpcklb => vunpack 8  false a b
  | .unpcklw => vunpack 16 false a b
  -- ⭐ P2 BATCH 37: the `ps`/`pd` spellings JOIN the arm they are identical to,
  -- rather than copying it — batch 34's rule, and for its reason: a second
  -- `vunpack 32 false a b` under another name would diverge the day one of them
  -- is corrected.  `unpcklps` IS `punpckldq` at 32-bit lanes and `unpcklpd` IS
  -- `punpcklqdq` at 64, decided on K's leaf sequence (the TEXT of two of the four
  -- differs, by pure re-association) and confirmed by LLVM's disassembler.
  | .unpckld | .unpcklps => vunpack 32 false a b
  | .unpcklq | .unpcklpd => vunpack 64 false a b
  | .unpckhb => vunpack 8  true  a b
  | .unpckhw => vunpack 16 true  a b
  | .unpckhd | .unpckhps => vunpack 32 true  a b
  | .unpckhq | .unpckhpd => vunpack 64 true  a b
  -- ⭐⭐⭐ P2 BATCH 17 — THE PACKED COMPARES.  A lane becomes ALL ONES or all
  -- zeros; `-1` is `allOnes` at every width `vlanes` is called at here, exactly
  -- as it is in `vshiftLane`'s sign-fill arm.
  --
  -- ⛔ `slt`/`sle` ARE THE SIGNED COMPARISONS AND `<` ON `BitVec` IS NOT.  Lean's
  -- `<` on `BitVec` is UNSIGNED, so writing `a < b` here would compile, would be
  -- bit-identical to this on every lane whose operands are both non-negative, and
  -- would be wrong exactly where the SDM's word `signed` is doing work.  The
  -- planted `unsigned` arm is that model, and it agrees with this one at 61 of 88
  -- pre-states for `pcmpgtb %xmm1,%xmm0` — so 27 states carry the whole rule.
  | .cmpeqb => vlanes 8  (fun x y => if x == y then -1 else 0) a b
  | .cmpeqw => vlanes 16 (fun x y => if x == y then -1 else 0) a b
  | .cmpeqd => vlanes 32 (fun x y => if x == y then -1 else 0) a b
  -- ⚠️ `y.slt x`, not `x.sgt y`: the SDM's `DEST > SRC` with `a` the destination.
  | .cmpgtb => vlanes 8  (fun x y => if y.slt x then -1 else 0) a b
  | .cmpgtw => vlanes 16 (fun x y => if y.slt x then -1 else 0) a b
  | .cmpgtd => vlanes 32 (fun x y => if y.slt x then -1 else 0) a b
  -- ⭐⭐⭐ P2 BATCH 18 — `packuswb`.  ⛔ NOT `vlanes`: this is the first operation
  -- here that NARROWS, so lane `i` of the result is not a function of lane `i` of
  -- the operands, and the combinator that pairs them cannot express it.
  | .packuswb => vpackus a b
  -- ⭐⭐ P2 BATCH 38 — MINPS / MAXPS: four binary32 lanes, `a`'s lane first.
  -- The carrier is 64 bits and the lane 32, so the lane is widened in and the
  -- result truncated out; `SoftFloat` masks to the format and never reads above it.
  | .minps => vlanes 32 (fun x y => (SoftFloat.fmin SoftFloat.binary32
                            (x.setWidth 64) (y.setWidth 64)).setWidth 32) a b
  | .maxps => vlanes 32 (fun x y => (SoftFloat.fmax SoftFloat.binary32
                            (x.setWidth 64) (y.setWidth 64)).setWidth 32) a b
  -- ⭐ D437 F4 (A) — MINPD / MAXPD: two binary64 lanes, `a`'s lane first (MINSD's rule per lane).
  | .minpd => vlanes 64 (fun x y => SoftFloat.fmin SoftFloat.binary64 x y) a b
  | .maxpd => vlanes 64 (fun x y => SoftFloat.fmax SoftFloat.binary64 x y) a b
  -- ⭐⭐ D335 (V1a) — refereed by silicon (`hwprobe/mk_simda_rows.py`), never by a vector.
  | .maddwd   => vlanes 32 vmaddwdLane a b
  | .maddubsw => vlanes 16 vmaddubswLane a b
  | .mullw    => vlanes 16 (· * ·) a b
  -- ⭐ D379: the dword twin, the low 32 bits of each product (`*` on `BitVec 32` is mod 2^32).
  | .mulld    => vlanes 32 (· * ·) a b
  | .mulhrsw  => vlanes 16 vmulhrswLane a b
  -- the EVEN dwords, UNSIGNED, full 64-bit product: the low dword of each quadword lane
  | .muludq   => vlanes 64 (fun x y => (x.setWidth 32).setWidth 64 * (y.setWidth 32).setWidth 64) a b
  | .addsw    => vlanes 16 (fun x y => ssatW (x.signExtend 32 + y.signExtend 32)) a b
  -- ⚠️ `<` on `BitVec` is UNSIGNED, which is exactly the comparison `psubus*` makes.
  | .subusw   => vlanes 16 (fun x y => if x < y then 0 else x - y) a b
  | .subusb   => vlanes 8  (fun x y => if x < y then 0 else x - y) a b
  -- ⛔ SIGNED: `slt`, not `<` (batch 17's trap).  `DEST > SRC` keeps DEST, else SRC.
  | .maxsw    => vlanes 16 (fun x y => if y.slt x then x else y) a b
  | .sadbw    => vlanes 64 vsadLane a b
  | .packssdw => vpackss a b
  -- ⭐ D373 — refereed by silicon (`mk_simda_rows.py --set-b`).  ⛔ `slt` again:
  -- `DEST < SRC` (SIGNED) keeps DEST, else SRC.
  | .minsw    => vlanes 16 (fun x y => if x.slt y then x else y) a b
  -- bits 31:16 of the 32-bit product; the two differ ONLY in how a word is widened.
  | .mulhw    => vlanes 16 (fun x y => (x.signExtend 32 * y.signExtend 32).extractLsb' 16 16) a b
  | .mulhuw   => vlanes 16 (fun x y => (x.setWidth 32 * y.setWidth 32).extractLsb' 16 16) a b
  -- the sum in 9 bits, so FFH + FFH + 1 does not wrap before the shift.
  | .avgb     => vlanes 8 (fun x y => (x.setWidth 9 + y.setWidth 9 + 1).extractLsb' 1 8) a b
  -- ⭐ D384 (wave E) — refereed by silicon (`mk_simda_rows.py --set-c`, `mk_vexsilk_rows.py`).  Each sits beside
  -- the kind it mirrors: `addsw` with the sum turned to a difference, `avgb` at 16 bits (the sum in 17), and
  -- `muludq` with each even dword SIGN-extended instead of zero-extended.
  | .subsw    => vlanes 16 (fun x y => ssatW (x.signExtend 32 - y.signExtend 32)) a b
  | .avgw     => vlanes 16 (fun x y => (x.setWidth 17 + y.setWidth 17 + 1).extractLsb' 1 16) a b
  | .muldq    => vlanes 64 (fun x y => (x.setWidth 32).signExtend 64 * (y.setWidth 32).signExtend 64) a b
  -- ⭐ D409 — refereed by the differential at `%mm`; their XMM forms by a processor since D419 (`Tests.AnchorsSimdE`).
  -- Each sits beside the kind it mirrors: `packssdw` at bytes; `subus*` with the sum, whose unsigned overflow is exactly
  -- `x + y < x` mod 2^w (and then the lane is all ones, FFH/FFFFH); `addsw`/`subsw` at bytes through `ssatB`.
  | .packsswb => vpacksswb a b
  | .addusb   => vlanes 8  (fun x y => if x + y < x then -1 else x + y) a b
  | .addusw   => vlanes 16 (fun x y => if x + y < x then -1 else x + y) a b
  | .addsb    => vlanes 8  (fun x y => ssatB (x.signExtend 16 + y.signExtend 16)) a b
  | .subsb    => vlanes 8  (fun x y => ssatB (x.signExtend 16 - y.signExtend 16)) a b
  -- ⭐ D414 — D411 §1's part C, refereed by silicon (`mk_simda_rows.py --set-d`). ⛔ `ult` for the unsigned kinds and
  -- `slt` for the signed, in `minsw`/`maxsw`'s form (a tie gives the same value either way). `sign*` negate in the
  -- lane's own width (two's complement, so 80H stays 80H), zero where SRC is zero, and keep DEST where SRC is positive.
  | .minub    => vlanes 8  (fun x y => if x.ult y then x else y) a b
  | .maxub    => vlanes 8  (fun x y => if y.ult x then x else y) a b
  | .minuw    => vlanes 16 (fun x y => if x.ult y then x else y) a b
  | .maxuw    => vlanes 16 (fun x y => if y.ult x then x else y) a b
  | .minsd    => vlanes 32 (fun x y => if x.slt y then x else y) a b
  | .maxsd    => vlanes 32 (fun x y => if y.slt x then x else y) a b
  | .minud    => vlanes 32 (fun x y => if x.ult y then x else y) a b
  | .maxud    => vlanes 32 (fun x y => if y.ult x then x else y) a b
  | .signb    => vlanes 8  (fun x y => if y.slt 0 then -x else if y = 0 then 0 else x) a b
  | .signw    => vlanes 16 (fun x y => if y.slt 0 then -x else if y = 0 then 0 else x) a b
  | .signd    => vlanes 32 (fun x y => if y.slt 0 then -x else if y = 0 then 0 else x) a b
  -- ⭐ D420 — horizontal, refereed by silicon (`mk_simda_rows.py --set-f`, `mk_vexsilr_rows.py`).
  | .haddw    => vhadd 16 a b
  | .haddd    => vhadd 32 a b
  -- ⭐ D441 — refereed by silicon (set AN). PHADDSW's rule is step (a)'s draft, moved verbatim (`phaddswRule`).
  | .haddsw   => phaddswRule a b
  | .cmpgtq   => vlanes 64 (fun x y => if y.slt x then -1 else 0) a b
  | .maxsb    => vlanes 8 (fun x y => if y.slt x then x else y) a b
  -- ⭐ D441 §13 — VPCMPEQQ, refereed by the differential at VEX.128 and VEX.256 (`vexTaken`); `cmpeqd`'s rule at 64.
  | .cmpeqq   => vlanes 64 (fun x y => if x == y then -1 else 0) a b
  -- ⭐ D423 — PSHUFB's function as a kind (VEX only: `vexSilTaken`), the data `a` and the control `b`.
  | .shufb    => vshufbApply a b
  -- D431: `a` the data and `b` the control; `a` SRC1's dwords packed first.
  | .permilps => vpermilApply a b
  | .packusdw => vpackusd a b


/-- ⭐⭐ D412 — MMX PSHUFB (`NP 0F 38 00 /r`) at 64 bits, from the SDM: DEST byte i := 0 if bit 7 of SRC byte i is set, else
DEST's ORIGINAL byte numbered (SRC byte i AND 7). NOT `vshufbApply` on zero-extended operands, which indexes with 4 bits
(D412 §1). -/
def mmxShufb (d s : BitVec 64) : BitVec 64 :=
  (List.range 8).foldl (fun acc i =>
    let c := (s >>> (8 * i)).setWidth 8
    let b : BitVec 8 := if c.getLsbD 7 then 0 else (d >>> (8 * (c &&& 7).toNat)).setWidth 8
    acc ||| (b.setWidth 64 <<< (8 * i))) 0

/-- ⭐⭐ D412 — MMX PALIGNR (`NP 0F 3A 0F /r ib`) at 64 bits, from the SDM: the 128-bit DEST:SRC (DEST high) shifted right by
imm8 bytes, the low 64 bits kept; 0 when imm8 ≥ 16. NOT `valignrApply` on zero-extended operands (D412 §1). -/
def mmxAlignr (d s : BitVec 64) (imm : BitVec 8) : BitVec 64 :=
  if imm.toNat ≥ 16 then 0 else ((d ++ s) >>> (8 * imm.toNat)).setWidth 64

/-- ⭐⭐ D404 — THE 64-BIT MEANING OF A PACKED MMX KIND, in one place. For the lane-wise kinds and the low unpacks it is
the XMM function on zero-extended operands, low 64 bits kept (D404 §1). ⛔ For the high unpacks and the pack that rule
reads or writes the WRONG HALF, so each has its own placement (D404 §5), and the arithmetic is still `vbinApply`'s:
* `punpckh*` is the low unpack of each operand's upper 32 bits;
* `packuswb` keeps the destination's four saturated bytes (r[31:0]) and moves the source's (r[95:64]) to 63:32.
⭐ D409: `packsswb` (four signed bytes a side) and `packssdw` (two signed words a side) narrow the same way, so the
destination's half is r[31:0] and the source's r[95:64] for them too; they join the arm. -/
def mmxApply (k : VBinKind) (a b : BitVec 64) : BitVec 64 :=
  let z (v : BitVec 64) : BitVec 128 := v.setWidth 128
  match k with
  | .unpckhb => (vbinApply .unpcklb (z (a >>> 32)) (z (b >>> 32))).setWidth 64
  | .unpckhw => (vbinApply .unpcklw (z (a >>> 32)) (z (b >>> 32))).setWidth 64
  | .unpckhd => (vbinApply .unpckld (z (a >>> 32)) (z (b >>> 32))).setWidth 64
  | .packuswb | .packsswb | .packssdw =>
      let r := vbinApply k (z a) (z b)
      ((r.setWidth 32).setWidth 64) ||| (((r >>> 64).setWidth 32).setWidth 64 <<< 32)
  | _ => (vbinApply k (z a) (z b)).setWidth 64

/-- ⭐⭐ P2 BATCH 38 — THE SCALAR MIN/MAX WRITE (SDM Vol. 2B, MINSS/MINSD/MAXSS/
MAXSD): the destination's low lane becomes `fmin`/`fmax` of `d`'s low lane and
`b`, and every bit above the lane is KEPT.  ONE function for both operand shapes,
so the register and memory forms cannot come to disagree about the write rule;
they differ only in where `b` is read. -/
def vminmaxLow (isMax : Bool) (sz : Size) (d : BitVec 128) (b : BitVec 64) : BitVec 128 :=
  let f := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32
  let n := sz.bits
  let r := (if isMax then SoftFloat.fmax else SoftFloat.fmin) f (d.setWidth 64) b
  ((d >>> n) <<< n) ||| ((r.setWidth n).setWidth 128)

/-- ⭐⭐ P2 BATCH 39 — THE CONVERSION WRITE (SDM Vol. 2B, CVTSS2SD/CVTSI2SD): the
destination's low 64 bits become the binary64 of `b`'s low 32 bits — read as a
binary32 or, when `fromInt`, as a signed int32 — and the upper 64 bits are KEPT.
ONE function for every operand shape, as `vminmaxLow`: the forms differ only in
where `b` is read. -/
def vcvt2sdLow (d : BitVec 128) (b : BitVec 64) : BitVec 128 :=
  ((d >>> 64) <<< 64) ||| (SoftFloat.f32to64 b).setWidth 128

/-- ⭐⭐ SUB-GROUP B4 — THE INTEGER CONVERSION's LANE RULE, one function for every
operand shape (as `vcvt2sdLow` was): `b` read as a signed int32 or int64 (`wide`)
into the low binary64 (`dbl`) or binary32 lane of `d` under MXCSR.RC, with every
bit above the lane PRESERVED — the legacy SSE rule.

⚠️ THE LANE WIDTH VARIES WITH `dbl` AND THE SOURCE WIDTH WITH `wide`, and they are
INDEPENDENT: all four pairings are real encodings.  The binary32 lane write is
`vcvtsd2ssLow`'s, bit for bit.

The flags come out of the SAME call as the value, so a result and its flags cannot
disagree about the rounding — `varith`'s reason, and why this returns a pair where
`vcvt2sdLow` returns a value.  ⛔ Batch 39's int path raised nothing and needed no
pair; three of B4's four pairings ROUND. -/
def cvtsi2Low (dbl wide : Bool) (rc : Nat) (d : BitVec 128) (b : BitVec 64) :
    BitVec 128 × BitVec 32 :=
  let (r, fl) := SoftFloat.i2f (if dbl then SoftFloat.binary64 else SoftFloat.binary32) wide rc b
  if dbl then (((d >>> 64) <<< 64) ||| r.setWidth 128, fl)
  else (((d >>> 32) <<< 32) ||| ((r.setWidth 32).setWidth 128), fl)

/-- ⭐⭐ P2 BATCH 40 — THE TRUNCATION's LANE RULE, one function for both operand
shapes (as `vcvt2sdLow`): `b`'s low binary64 (`dbl`) or binary32 lane, truncated
to an int64 (`wide`) or an int32.  The forms differ only in where `b` is read. -/
def cvttLane (dbl wide : Bool) (b : BitVec 64) : BitVec 64 :=
  SoftFloat.truncToInt (if dbl then SoftFloat.binary64 else SoftFloat.binary32)
    (if wide then 64 else 32) b

/-- ⭐⭐⭐ SUB-GROUP B1/B2 — THE SCALAR FP ARITHMETIC WRITE AND ITS FLAGS, ONE PAIR (SDM
Vol. 2B, ADDS?/SUBS?/MULS?/DIVS?): the destination's low lane becomes the chosen
`SoftFloat` operation of `d`'s low lane and `b` under the rounding mode `rc` (MXCSR bits
13–14), and every bit above the lane is KEPT.  The flags come out of the same call, so a
result and its flags cannot disagree about the rounding; the register and memory forms
differ only in where `b` is read.

⚠️ **THE OPERATION IS THE ONLY THING THAT VARIES**, which is the whole content of D268 §8's
fold: the format, the rounding mode, the lane-preserving write and the flag path are one
piece of code for all four.  ⛔ `sub` dispatches to `faddsub` with its `sub` flag rather
than negating `b` here — a NaN's sign must survive, and negating at this level would change
what a SNaN propagates. -/
def varithCall (op : VArithOp) (f : SoftFloat.Fmt) (rc : Nat) (a b : BitVec 64)
    : BitVec 64 × BitVec 32 :=
  match op with
  | .add => SoftFloat.faddsub f rc false a b
  | .sub => SoftFloat.faddsub f rc true  a b
  | .mul => SoftFloat.fmul    f rc       a b
  | .div => SoftFloat.fdiv    f rc       a b

def varithLow (op : VArithOp) (sz : Size) (rc : Nat) (d : BitVec 128) (b : BitVec 64)
    : BitVec 128 × BitVec 32 :=
  let f := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32
  let n := sz.bits
  let (r, fl) := varithCall op f rc (d.setWidth 64) b
  (((d >>> n) <<< n) ||| ((r.setWidth n).setWidth 128), fl)

/-- ⭐⭐⭐ SUB-GROUP B6b — SQRTSS / SQRTSD's WRITE AND ITS FLAGS, ONE PAIR (D291): the low lane of `d` becomes
`SoftFloat.fsqrt` of `b`'s low lane under `rc`, and every bit above the lane is KEPT, as `varithLow` keeps it. -/
def vsqrtLow (sz : Size) (rc : Nat) (d : BitVec 128) (b : BitVec 64) : BitVec 128 × BitVec 32 :=
  let n := sz.bits
  let (r, fl) := SoftFloat.fsqrt (if sz == .q then SoftFloat.binary64 else SoftFloat.binary32) rc b
  (((d >>> n) <<< n) ||| ((r.setWidth n).setWidth 128), fl)

/-- ⭐⭐⭐ SUB-GROUP B5 — THE PACKED FP ARITHMETIC WRITE AND ITS FLAGS, ONE PAIR (SDM Vol. 2B,
ADDP?/SUBP?/MULP?/DIVP?): lane `i` of the result is `varithCall` of lane `i` of `a` and of `b`, rounded
under `rc`, and the flags are the OR of the lanes' flags (LANE-OR, read on silicon before this
existed: D281).  ⚠️ **THE SCALAR FORM'S OWN CALL, PER LANE** — `varithCall` is factored out of
`varithLow` so the two cannot come to disagree about any operation.  A binary32 lane is widened into
the 64-bit carrier with its neighbour's bits above it; `SoftFloat` masks to the format and never
reads above it (batch 38's `minps` rests on the same fact). -/
def vparithAll (op : VArithOp) (dbl : Bool) (rc : Nat) (a b : BitVec 128)
    : BitVec 128 × BitVec 32 :=
  let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
  let w := if dbl then 64 else 32
  (List.range (128 / w)).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let p := varithCall op f rc ((a >>> (w * i)).setWidth 64) ((b >>> (w * i)).setWidth 64)
    (acc.1 ||| (((p.1.setWidth w).setWidth 128) <<< (w * i)), acc.2 ||| p.2)) (0, 0)

/-- ⭐⭐ D434 F2 (A) — ADDSUBPS / ADDSUBPD's WRITE AND ITS FLAGS (SDM Vol. 2A): lane i is `varithCall` of lane i of `a` and of
`b`, SUBTRACTING for even i and ADDING for odd i, rounded under `rc`; the flags are the OR of the lanes' (LANE-OR), each
lane's from the ONE operation it performs (set AF's arm (h) refuses flags taken from both).  `vparithAll`'s fold with the
operation chosen per lane, so the two cannot come to disagree about a lane's arithmetic. -/
def vaddsubAll (dbl : Bool) (rc : Nat) (a b : BitVec 128) : BitVec 128 × BitVec 32 :=
  let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
  let w := if dbl then 64 else 32
  (List.range (128 / w)).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let p := varithCall (if i % 2 == 0 then .sub else .add) f rc ((a >>> (w * i)).setWidth 64) ((b >>> (w * i)).setWidth 64)
    (acc.1 ||| (((p.1.setWidth w).setWidth 128) <<< (w * i)), acc.2 ||| p.2)) (0, 0)

/-! ### ⭐⭐ D437 — THE CHEAP RESIDUE: no new arithmetic (each lane is a landed lane function), four new shapes. -/

/-- ⭐⭐ D437 F6 (A) — HADDPS's WRITE AND ITS FLAGS (SDM Vol. 2A HADDPS): result lane `i` is the ADDSS rule (`varithCall
.add` at binary32 under `rc`) of the ADJACENT pair `2j`, `2j + 1` of `a` (lanes 0, 1) or `b` (lanes 2, 3), `j = i % 2`,
the LOW element the FIRST addend: which NaN a two-NaN pair returns is decided by that order, and silicon decided it (D437
§9: set AK2's nine two-NaN rows on Intel and AMD; the high-first order is its arm (f)).  The flags are LANE-OR. -/
def vhaddpsAll (rc : Nat) (a b : BitVec 128) : BitVec 128 × BitVec 32 :=
  (List.range 4).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let v := if i < 2 then a else b
    let j := 2 * (i % 2)
    let p := varithCall .add SoftFloat.binary32 rc ((v >>> (32 * j)).setWidth 64) ((v >>> (32 * (j + 1))).setWidth 64)
    (acc.1 ||| (((p.1.setWidth 32).setWidth 128) <<< (32 * i)), acc.2 ||| p.2)) (0, 0)

/-- ⭐ D437 F7 — VMOVHLPS (`.lo`) / VMOVLHPS (`.hi`) on 128 bits: `.lo` gives `s2[127:64]` low and `s1[127:64]` high; `.hi`
gives `s1[63:0]` low and `s2[63:0]` high.  The legacy `vmovhl d` is this with `s1` its own destination. -/
def vmovhlApply (d : VHalf) (s1 s2 : BitVec 128) : BitVec 128 :=
  match d with
  | .lo => ((((s1 >>> 64).setWidth 64).setWidth 128) <<< 64) ||| (((s2 >>> 64).setWidth 64).setWidth 128)
  | .hi => (((s2.setWidth 64).setWidth 128) <<< 64) ||| ((s1.setWidth 64).setWidth 128)

/-- ⭐ D437 F9 — PTEST's flags (SDM Vol. 2B PTEST): ZF and CF as computed by the caller (`z` = `(src AND dst) = 0`, `c` =
`(src AND NOT dst) = 0`, over all 128 or 256 bits), AF, OF, PF and SF cleared, DF kept. -/
def ptestFlags (z c : Bool) (f : Flags) : Flags :=
  { f with zf := z, cf := c, af := false, of := false, pf := false, sf := false }

/-- ⭐ D438 F3 (A), moved VERBATIM from step (a)'s draft (D438 §8). An implicit length (`pcmpistr*`): the index of the first zero byte, 16 when there is none. -/
def pcmpImplicitLen (x : BitVec 128) : Nat :=
  ((List.range 16).find? fun i => (x >>> (8 * i)).setWidth 8 == 0).getD 16

/-- An explicit length (`pcmpestr*`): |EAX| or |EDX| (|RAX|, |RDX| under REX.W), saturated at 16 bytes. -/
def pcmpExplicitLen (r : BitVec 64) (w : Bool) : Nat :=
  let v : Int := if w then r.toInt else (r.setWidth 32).toInt
  min 16 v.natAbs

/-- The result of one string compare: IntRes2, the least-significant index (16 when none) and CF ZF SF OF. -/
structure PcmpRes where
  res : BitVec 16
  idx : Nat
  cf : Bool
  zf : Bool
  sf : Bool
  of : Bool

/-- ⭐ D438 F3 (A) — THE DEMANDED STRING-COMPARE RULE (SDM Vol. 2 PCMPxSTRx, §4.1's imm8): byte formats (imm8 1:0 = 0
or 2), `equal any` (3:2 = 0) and `equal each` (3:2 = 2), every polarity (5:4), the least-significant index and the
bit-mask output (6 = 0). `a` is the first operand (the register), `b` the second (register or m128); IntRes1 is indexed by
`b`'s element. `none` for every other imm8: no instance in the corpus reads one (D438 §0). -/
def pcmpstrRule (imm : BitVec 8) (a b : BitVec 128) (la lb : Nat) : Option PcmpRes :=
  let fmt := imm.toNat % 4
  let agg := imm.toNat / 4 % 4
  let pol := imm.toNat / 16 % 4
  let out := imm.toNat / 64 % 2
  if !(fmt == 0 || fmt == 2) || !(agg == 0 || agg == 2) || out != 0 then none else
  let byte (x : BitVec 128) (i : Nat) : BitVec 8 := (x >>> (8 * i)).setWidth 8
  let hit (j : Nat) : Bool :=
    if agg == 0 then j < lb && (List.range la).any fun i => byte a i == byte b j
    else
      let va := decide (j < la)
      let vb := decide (j < lb)
      if va && vb then byte a j == byte b j else (!va && !vb)
  let r1 : BitVec 16 :=
    (List.range 16).foldl (fun acc j => if hit j then acc ||| ((1 : BitVec 16) <<< j) else acc) 0
  let r2 : BitVec 16 :=
    if pol == 1 then ~~~r1
    else if pol == 3 then r1 ^^^ (((1 : BitVec 16) <<< lb) - 1)
    else r1
  let idx := ((List.range 16).find? fun j => r2.getLsbD j).getD 16
  some { res := r2, idx := idx, cf := r2 != 0, zf := decide (lb < 16), sf := decide (la < 16), of := r2.getLsbD 0 }

/-- ⭐ D438 F4 — ONE STRING COMPARE's effect on the state: the lengths (implicit, or EAX and EDX at PCMPESTRI), the rule,
CF ZF SF OF written and AF PF cleared (DF kept), then the index to ECX (a 32-bit write: RCX's upper half cleared) or the bit
mask to XMM0. An imm8 outside D438 F3 (A)'s subset halts, naming it. No MXCSR effect: the comparisons are integer. -/
def pcmpstrStep (k : PcmpKind) (imm : BitVec 8) (a b : BitVec 128) (s : Cpu) (nr : BitVec 64) : Cpu :=
  let (la, lb) := if k == .estri then (pcmpExplicitLen (s.getReg .q .rax) false, pcmpExplicitLen (s.getReg .q .rdx) false)
    else (pcmpImplicitLen a, pcmpImplicitLen b)
  match pcmpstrRule imm a b la lb with
  | none => s.halt (.unimplemented s!"{k.mnemonic} imm8 {imm.toNat}: outside D438 F3 (A)'s demanded subset")
  | some r =>
    let s := s.setFlags { s.flags with cf := r.cf, zf := r.zf, sf := r.sf, of := r.of, af := false, pf := false }
    if k == .istrm then (s.setXmm .x0 (r.res.setWidth 128)).setRip nr
    else (s.setReg .d .rcx (BitVec.ofNat 64 r.idx)).setRip nr

/-- ⭐ D441 F1 — ONE LANE OF ROUNDSS/SD/PS/PD (SDM Vol. 2B), on the BIT PATTERN: `dbl` picks binary64 (else binary32 in
the low 32 bits), `mode` is imm8[1:0] or MXCSR.RC (0 nearest-even, 1 down, 2 up, 3 toward zero). Returns the lane and
the MXCSR flags it raises: IE (bit 0) for an SNaN source, whose QNaN is the result; PE (bit 5) when the result differs
from the source. ±0, ±∞, a QNaN and any value already integral pass unchanged, raising nothing. Moved VERBATIM from step
(a)'s draft (D441 §6: 0 of 10,576 against an exact-rational textbook). -/
def roundLane (dbl : Bool) (mode : Nat) (x : BitVec 64) : BitVec 64 × BitVec 32 :=
  let w := if dbl then 64 else 32
  let m := if dbl then 52 else 23
  let bias := if dbl then 1023 else 127
  let emax := if dbl then 2047 else 255
  let v := x.toNat % 2 ^ w
  let neg := v / 2 ^ (w - 1) % 2 == 1
  let e := v / 2 ^ m % (emax + 1)
  let f := v % 2 ^ m
  let mag := v % 2 ^ (w - 1)
  let sgn := if neg then 2 ^ (w - 1) else 0
  let one := bias * 2 ^ m
  if e == emax then
    if f != 0 && f / 2 ^ (m - 1) == 0 then (BitVec.ofNat 64 (v + 2 ^ (m - 1)), 1) else (BitVec.ofNat 64 v, 0)
  else if mag == 0 || e ≥ bias + m then (BitVec.ofNat 64 v, 0)
  else if e < bias then
    let up := match mode with
      | 0 => e == bias - 1 && f != 0
      | 1 => neg
      | 2 => !neg
      | _ => false
    (BitVec.ofNat 64 (sgn + (if up then one else 0)), 0x20)
  else
    let k := m - (e - bias)
    let fr := mag % 2 ^ k
    if fr == 0 then (BitVec.ofNat 64 v, 0) else
    let tr := mag - fr
    let half := 2 ^ (k - 1)
    let up := match mode with
      | 0 => fr > half || (fr == half && tr / 2 ^ k % 2 == 1)
      | 1 => neg
      | 2 => !neg
      | _ => false
    (BitVec.ofNat 64 (sgn + tr + (if up then 2 ^ k else 0)), 0x20)

/-- D441 — the flags a ROUND* form raises: PE dropped when imm8[3] suppresses it. -/
def roundFlags (imm : BitVec 8) (fl : BitVec 32) : BitVec 32 := if imm.getLsbD 3 then fl &&& ~~~0x20#32 else fl

/-- ⭐ Z3-C10a (D542): VRNDSCALEPD at scale 0 over the first `k` quadwords (k = len/64; SDM Vol. 2C, Operation, with
M = 0): every lane VROUNDPD's (`roundLane true mode`), the flags the OR over EVERY lane; the quadwords at and above k
are 0. -/
def rndscaleVec (k mode : Nat) (v : BitVec 512) : BitVec 512 × BitVec 32 :=
  (List.range k).foldl (fun (acc : BitVec 512 × BitVec 32) j =>
    let r := roundLane true mode ((v >>> (64 * j)).setWidth 64)
    (acc.1 ||| (r.1.setWidth 512 <<< (64 * j)), acc.2 ||| r.2)) (0#512, 0#32)

/-- ⭐ Z2-8 (D584) — ONE LANE OF VGETEXPPS/PD (SDM Vol. 2C), on the BIT PATTERN: `dbl` picks binary64 (else binary32 in the low
32 bits). floor(log2 |x|) as a value of the same width, and the MXCSR flags it raises: IE (bit 0) for an SNaN source, whose QNaN
is the result with its SIGN KEPT (the Operation text clears the sign before its NaN test; both vendors keep it, set CD); DE
(bit 1) for a denormal, whose exponent is the one after normalising. ±∞ gives +∞ and ±0 gives -∞, raising nothing. The answer is
assembled from integers: the exponent is `up - down`, and its magnitude (below 2^11) is exact in either width. -/
def getexpLane (dbl : Bool) (x : BitVec 64) : BitVec 64 × BitVec 32 :=
  let w := if dbl then 64 else 32
  let m := if dbl then 52 else 23
  let bias := if dbl then 1023 else 127
  let emax := if dbl then 2047 else 255
  let v := x.toNat % 2 ^ w
  let e := v / 2 ^ m % (emax + 1)
  let f := v % 2 ^ m
  if e == emax then
    if f == 0 then (BitVec.ofNat 64 (emax * 2 ^ m), 0)
    else if f / 2 ^ (m - 1) == 0 then (BitVec.ofNat 64 (v + 2 ^ (m - 1)), 1) else (BitVec.ofNat 64 v, 0)
  else if e == 0 && f == 0 then (BitVec.ofNat 64 (2 ^ (w - 1) + emax * 2 ^ m), 0)
  else
    let up := if e == 0 then Nat.log2 f + 1 else e + m
    let down := bias + m
    let k := if up < down then down - up else up - down
    let j := Nat.log2 k
    let mag := if k == 0 then 0 else (bias + j) * 2 ^ m + (k - 2 ^ j) * 2 ^ (m - j)
    (BitVec.ofNat 64 ((if up < down then 2 ^ (w - 1) else 0) + mag), if e == 0 then 2 else 0)

/-- ⭐ Z2-8 (D584): VGETEXPPS/PD over the first `n` elements (n = len / width), the flags the OR over EVERY element; the bits
above them are 0. -/
def getexpVec (dbl : Bool) (n : Nat) (v : BitVec 512) : BitVec 512 × BitVec 32 :=
  let w := if dbl then 64 else 32
  (List.range n).foldl (fun (acc : BitVec 512 × BitVec 32) j =>
    let r := getexpLane dbl ((v >>> (w * j)).setWidth 64)
    (acc.1 ||| (r.1.setWidth 512 <<< (w * j)), acc.2 ||| r.2)) (0#512, 0#32)

/-- ⭐ Z2-10 (D586) — ONE LANE OF VGETMANTPS/PD (SDM Vol. 2C), on the BIT PATTERN: `dbl` picks binary64 (else binary32 in the low 32
bits). `imm[1:0]` is the interval and `imm[3:2]` the sign control (SC). For |x| = 1.f × 2^e the answer keeps the fraction f and takes the
exponent 0 or -1 (`down`): interval 0 [1, 2) takes 0; 1 [1/2, 2) takes -1 at an odd e; 2 [1/2, 1) takes -1; 3 [3/4, 3/2) takes -1 from 1.5
up, f's top bit. A denormal is normalised first (`sh`, its top set bit moved to the implicit place) and raises DE (bit 1). The sign is the
source's, or + under SC[0]. A NaN is quieted with its sign kept, IE (bit 0) for an SNaN; a zero or an infinity gives ±1.0 at EVERY interval;
a negative nonzero source under SC[1], -∞ and a denormal included, gives the QNaN indefinite and IE alone (set CF, both vendors). The bias
is odd in both widths, so e is odd exactly where the biased exponent is even. -/
def getmantLane (dbl : Bool) (imm : BitVec 4) (x : BitVec 64) : BitVec 64 × BitVec 32 :=
  let w := if dbl then 64 else 32
  let m := if dbl then 52 else 23
  let bias := if dbl then 1023 else 127
  let emax := if dbl then 2047 else 255
  let v := x.toNat % 2 ^ w
  let neg := v / 2 ^ (w - 1) == 1
  let e := v / 2 ^ m % (emax + 1)
  let f := v % 2 ^ m
  if e == emax && f != 0 then
    if f / 2 ^ (m - 1) == 0 then (BitVec.ofNat 64 (v + 2 ^ (m - 1)), 1) else (BitVec.ofNat 64 v, 0)
  else if neg && imm.getLsbD 3 && (e != 0 || f != 0) then (BitVec.ofNat 64 (2 ^ (w - 1) + emax * 2 ^ m + 2 ^ (m - 1)), 1)
  else
    let s := if neg && !imm.getLsbD 2 then 2 ^ (w - 1) else 0
    if e == emax || (e == 0 && f == 0) then (BitVec.ofNat 64 (s + bias * 2 ^ m), 0)
    else
      let sh := if e == 0 then m - Nat.log2 f else 0
      let g := f * 2 ^ sh % 2 ^ m
      let odd := (if e == 0 then 1 + sh else e) % 2 == 0
      let down := if imm.getLsbD 1 then (if imm.getLsbD 0 then g / 2 ^ (m - 1) else 1) else if imm.getLsbD 0 && odd then 1 else 0
      (BitVec.ofNat 64 (s + (bias - down) * 2 ^ m + g), if e == 0 then 2 else 0)

/-- ⭐ Z2-10 (D586): VGETMANTPS/PD over the first `n` elements (n = len / width), the flags the OR over EVERY element; the bits above
them are 0. -/
def getmantVec (dbl : Bool) (imm : BitVec 4) (n : Nat) (v : BitVec 512) : BitVec 512 × BitVec 32 :=
  let w := if dbl then 64 else 32
  (List.range n).foldl (fun (acc : BitVec 512 × BitVec 32) j =>
    let r := getmantLane dbl imm ((v >>> (w * j)).setWidth 64)
    (acc.1 ||| (r.1.setWidth 512 <<< (w * j)), acc.2 ||| r.2)) (0#512, 0#32)

/-- ⭐ Z2-10 (D586): VMINPS/PD and VMAXPS/PD over the first `n` elements: the VEX arms' value (`SoftFloat.fmin`, `fmax`, `a`'s element
first) and their flags (`preFlags` with a QNaN signalling, `vminmaxFlags`' rule), the flags the OR over EVERY element; the bits above
them are 0. -/
def minmaxVec (isMax dbl : Bool) (n : Nat) (a b : BitVec 512) : BitVec 512 × BitVec 32 :=
  let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
  let w := if dbl then 64 else 32
  (List.range n).foldl (fun (acc : BitVec 512 × BitVec 32) j =>
    let x := (a >>> (w * j)).setWidth 64
    let y := (b >>> (w * j)).setWidth 64
    let r := if isMax then SoftFloat.fmax f x y else SoftFloat.fmin f x y
    (acc.1 ||| ((r.setWidth w).setWidth 512 <<< (w * j)), acc.2 ||| SoftFloat.preFlags f true x y)) (0#512, 0#32)

/-- ⭐ D596 — ONE LANE OF VRNDSCALEPS/PD (SDM Vol. 2C), on the BIT PATTERN: `dbl` picks binary64 (else binary32 in the low 32 bits), `M` is imm8[7:4] and `mode` the direction
(0 nearest-even, 1 down, 2 up, 3 toward zero). The source rounded to a multiple of the quantum 2^-M, whose exponent field is `q` = bias - M, with its sign kept; IE (bit 0) for an SNaN,
whose QNaN is the result, PE (bit 5) where the result is not the source, no DE. `roundLane` is this at M = 0. ⚠️ At `k = m` the kept part is ONE quantum and its parity is the
integer's, 1: the exponent field's low bit, which `roundLane` reads there, is odd only where the bias less M is. -/
def rndscaleLane (dbl : Bool) (M mode : Nat) (x : BitVec 64) : BitVec 64 × BitVec 32 :=
  let w := if dbl then 64 else 32
  let m := if dbl then 52 else 23
  let bias := if dbl then 1023 else 127
  let emax := if dbl then 2047 else 255
  let v := x.toNat % 2 ^ w
  let neg := v / 2 ^ (w - 1) == 1
  let e := v / 2 ^ m % (emax + 1)
  let f := v % 2 ^ m
  let mag := v % 2 ^ (w - 1)
  let sgn := if neg then 2 ^ (w - 1) else 0
  let q := bias - M
  if e == emax then
    if f != 0 && f / 2 ^ (m - 1) == 0 then (BitVec.ofNat 64 (v + 2 ^ (m - 1)), 1) else (BitVec.ofNat 64 v, 0)
  else if mag == 0 || e ≥ q + m then (BitVec.ofNat 64 v, 0)
  else if e < q then
    let up := match mode with
      | 0 => e == q - 1 && f != 0
      | 1 => neg
      | 2 => !neg
      | _ => false
    (BitVec.ofNat 64 (sgn + (if up then q * 2 ^ m else 0)), 0x20)
  else
    let k := m - (e - q)
    let fr := mag % 2 ^ k
    if fr == 0 then (BitVec.ofNat 64 v, 0) else
    let tr := mag - fr
    let half := 2 ^ (k - 1)
    let up := match mode with
      | 0 => fr > half || (fr == half && (k == m || tr / 2 ^ k % 2 == 1))
      | 1 => neg
      | 2 => !neg
      | _ => false
    (BitVec.ofNat 64 (sgn + tr + (if up then 2 ^ k else 0)), 0x20)

/-- ⭐ D596 — ONE LANE OF VREDUCEPS/PD (SDM Vol. 2C): the source less its VRNDSCALE value at the same scale and direction, by the soft float's one subtraction (ADDPS's rule), rounded in that
direction; so an exact zero is +0, or -0 rounding down. ±∞ gives +0; a NaN is quieted, IE for an SNaN. ⭐ PE is the SUBTRACTION's, not the rounding's, and there is no DE: silicon's answer (set
CN, D596 §5), where the pseudocode's handing SPE to ROUND reads the other way. -/
def reduceLane (dbl : Bool) (M mode : Nat) (x : BitVec 64) : BitVec 64 × BitVec 32 :=
  let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
  let r := rndscaleLane dbl M mode x
  if f.isNaN x then r
  else if f.isInf x then (0, 0)
  else
    let d := SoftFloat.faddsub f mode true x r.1
    (d.1, d.2 &&& 0x20#32)

/-- ⭐ D596 — ONE LANE OF VRANGEPS/PD (SDM Vol. 2C): `imm[0]` picks the maximum over the minimum, `imm[1]` compares by magnitude, `imm[3:2]` is the result's sign: `a`'s, the chosen one's, clear, set.
`lt` is an order on (magnitude, sign), so of +0 and -0, and of two equal magnitudes of opposite signs, the negative one is the smaller. An SNaN is returned quieted, `a`'s first, with
IE and its own sign; a QNaN gives the other operand, two give `a`, and both then take the sign control (silicon, set CN). DE for a denormal when neither is a NaN. -/
def rangeLane (dbl : Bool) (imm : BitVec 4) (a b : BitVec 64) : BitVec 64 × BitVec 32 :=
  let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
  let lane : BitVec 64 := (1 <<< f.w) - 1
  let quiet : BitVec 64 := 1 <<< (f.mw - 1)
  let sb : BitVec 64 := 1 <<< (f.ew + f.mw)
  if f.isSNaN a then ((a ||| quiet) &&& lane, 1)
  else if f.isSNaN b then ((b ||| quiet) &&& lane, 1)
  else
    let ma := f.mag a
    let mb := f.mag b
    let lt := if imm.getLsbD 1 then ma.ult mb || (ma == mb && f.sign a && !f.sign b)
      else if f.sign a != f.sign b then f.sign a
      else if f.sign a then mb.ult ma else ma.ult mb
    let t := if f.isNaN b then a else if f.isNaN a then b else if lt == imm.getLsbD 0 then b else a
    let s := if imm.getLsbD 3 then (if imm.getLsbD 2 then sb else 0) else (if imm.getLsbD 2 then t else a) &&& sb
    (f.mag t ||| s, SoftFloat.preFlags f false a b)

/-- D597 — the floor of a finite `b` as an exponent, CLAMPED to ±8192 from 2^12 up: there the scaled result is already past either end of both formats. -/
def floorExp (f : SoftFloat.Fmt) (b : BitVec 64) : Int :=
  let e := (f.expo b).toNat
  let bias := SoftFloat.bias f
  let neg := f.sign b
  if f.isZero b then 0
  else if e < bias then (if neg then -1 else 0)
  else if e ≥ bias + 12 then (if neg then -8192 else 8192)
  else
    let m := (f.mant b).toNat + 2 ^ f.mw
    let c := 2 ^ (f.mw - (e - bias))
    let q : Int := (m / c : Nat)
    if neg then (if m % c == 0 then -q else -q - 1) else q

/-- ⭐ D597 — ONE LANE OF VSCALEFPS/PD (SDM Vol. 2C): `a` × 2^floor(`b`), rounded once (`SoftFloat.roundPack`: UE judged at an unbounded exponent, OE, PE). The table of special
cases: a NaN `a` is quieted, but a QNaN gives +∞ against +∞ and +0 against -∞; else a NaN `b` is quieted; ∞ × 2^-∞ and 0 × 2^+∞ are invalid (IE, the QNaN indefinite); any other `a`
against ±∞ is ±∞ or ±0 with `a`'s sign. IE for an SNaN in either. ⭐ DE is for a denormal `a` ALONE: a denormal `b` raises nothing on either vendor (set CO, D597 §5). -/
def scalefLane (dbl : Bool) (rc : Nat) (a b : BitVec 64) : BitVec 64 × BitVec 32 :=
  let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
  let lane : BitVec 64 := (1 <<< f.w) - 1
  let quiet : BitVec 64 := 1 <<< (f.mw - 1)
  let infE : BitVec 64 := ((1 <<< f.ew) - 1) <<< f.mw
  let sb : BitVec 64 := 1 <<< (f.ew + f.mw)
  let snan : BitVec 32 := if f.isSNaN a || f.isSNaN b then 1 else 0
  if f.isNaN a then
    if f.isInf b && !f.isSNaN a then (if f.sign b then 0 else infE, 0) else ((a ||| quiet) &&& lane, snan)
  else if f.isNaN b then ((b ||| quiet) &&& lane, snan)
  else
    let de : BitVec 32 := if f.isDenormal a then 2 else 0
    if f.isInf b then
      if (if f.sign b then f.isInf a else f.isZero a) then (sb ||| infE ||| quiet, 1)
      else (if f.sign b then a &&& sb else a &&& sb ||| infE, de)
    else if f.isInf a || f.isZero a then (a &&& lane, de)
    else
      let (m, e) := SoftFloat.sig f a
      let (r, fl) := SoftFloat.roundPack f rc (f.sign a) m (e + floorExp f b)
      (r, fl ||| de)

/-- ⭐ D596 — `g` on each of the first `n` elements, `w` bits wide, the flags the OR over EVERY element; the bits above them are 0. -/
def elemVec (w n : Nat) (g : Nat → BitVec 64 × BitVec 32) : BitVec 512 × BitVec 32 :=
  (List.range n).foldl (fun (acc : BitVec 512 × BitVec 32) j =>
    let r := g j
    (acc.1 ||| ((r.1.setWidth w).setWidth 512 <<< (w * j)), acc.2 ||| r.2)) (0#512, 0#32)

/-- D596 — element `j` of a vector of `w`-bit elements, in the low bits of 64 (a lane function masks the rest). -/
def elemAt (w : Nat) (v : BitVec 512) (j : Nat) : BitVec 64 := (v >>> (w * j)).setWidth 64

/-- D441 — every lane of a 128-bit half rounded (`w` = 64 or 32), the flags LANE-OR. -/
def roundPacked (dbl : Bool) (mode : Nat) (x : BitVec 128) : BitVec 128 × BitVec 32 :=
  let w := if dbl then 64 else 32
  (List.range (128 / w)).foldl (fun (acc : BitVec 128 × BitVec 32) j =>
    let r := roundLane dbl mode ((x >>> (w * j)).setWidth 64)
    (acc.1 ||| (((r.1.setWidth w).setWidth 128) <<< (w * j)), acc.2 ||| r.2)) (0, 0)

/-- ⭐ D441 — MPSADBW on 128 bits (SDM Vol. 2B): `sel` is imm8[2:0] (VEX.256's high lane passes imm8[5:3]); word i (0..7)
is Σ_{k<4} |a[o + i + k] − b[4·blk + k]| over unsigned bytes, o = 4·sel[2], blk = sel[1:0]. Moved VERBATIM from step (a)'s
draft (D441 §6). -/
def mpsadbwLane (sel : Nat) (a b : BitVec 128) : BitVec 128 :=
  let byte (x : BitVec 128) (i : Nat) : Nat := ((x >>> (8 * i)).setWidth 8).toNat
  let o := 4 * (sel / 4 % 2)
  let blk := 4 * (sel % 4)
  (List.range 8).foldl (fun acc i =>
    let sad := (List.range 4).foldl (fun t k =>
      let p := byte a (o + i + k)
      let q := byte b (blk + k)
      t + (if p ≥ q then p - q else q - p)) 0
    acc ||| (BitVec.ofNat 128 sad <<< (16 * i))) 0

/-- ⭐ D441 — PHMINPOSUW (SDM Vol. 2B): bits 15:0 the minimum unsigned word of `x`, bits 18:16 its LOWEST index, the rest 0.
Moved VERBATIM from step (a)'s draft (D441 §6). -/
def phminposuwRule (x : BitVec 128) : BitVec 128 :=
  let wd (i : Nat) : Nat := ((x >>> (16 * i)).setWidth 16).toNat
  let best := (List.range 8).foldl (fun (b : Nat × Nat) i => if wd i < b.1 then (wd i, i) else b) (wd 0, 0)
  BitVec.ofNat 128 (best.1 + best.2 * 65536)

/-- ⭐ D441 — VPERMILPD with an imm8 (VEX.128): qword i := `x`'s qword imm8[i]. -/
def permilpdImm (imm : BitVec 8) (x : BitVec 128) : BitVec 128 :=
  let q (i : Nat) : BitVec 128 := ((x >>> (64 * (if imm.getLsbD i then 1 else 0))).setWidth 64).setWidth 128
  q 0 ||| (q 1 <<< 64)

/-- D441 — the low lane of `src` rounded, bits 127:w from `up` (the legacy destination, or VEX's SRC1). -/
def roundScalar (dbl : Bool) (mode : Nat) (up src : BitVec 128) : BitVec 128 × BitVec 32 :=
  let w := if dbl then 64 else 32
  let r := roundLane dbl mode (src.setWidth 64)
  let mask : BitVec 128 := ((1 : BitVec 128) <<< w) - 1
  ((up &&& ~~~mask) ||| ((r.1.setWidth w).setWidth 128), r.2)

/-- ⭐ D438 F2 — THE GATHER RULE (SDM VPGATHERDD/DQ, VGATHERDPD/QPD/DPS), moved from step (a)'s draft (D438 §12) with ONE
change: `disp` arrives as `VEa.disp`, already sign-extended to 64 bits, so the draft's `disp.signExtend 64` is `disp`
(D438 §15).  `n` = the vector length over the wider of the data and index widths; for each element `j` from the lowest
whose MASK element has its SIGN bit set, the data element at `base + sign_extend(index_j) × scale + disp` replaces
destination element `j`; every other element is kept; the bits at and above `n × data width` are zeroed; the mask is zero
at completion.  `rd a k` reads `k` bytes at `a`. -/
def gatherRule (dataQ idxQ l256 : Bool) (dst mask idx : BitVec 256) (rd : BitVec 64 → Nat → BitVec 64)
    (base : BitVec 64) (scale : Nat) (disp : BitVec 64) : BitVec 256 × BitVec 256 :=
  let wd := if dataQ then 64 else 32
  let wi := if idxQ then 64 else 32
  let n := (if l256 then 256 else 128) / (if dataQ || idxQ then 64 else 32)
  let keep : BitVec 256 := dst &&& (((1 : BitVec 256) <<< (n * wd)) - 1)
  let out := (List.range n).foldl (fun (acc : BitVec 256) j =>
    if mask.getLsbD (wd * j + wd - 1) then
      let ix : BitVec 64 := ((idx >>> (wi * j)).setWidth wi).signExtend 64
      let a := base + ix * BitVec.ofNat 64 scale + disp
      let lane : BitVec 256 := ((1 : BitVec 256) <<< wd) - 1
      (acc &&& ~~~(lane <<< (wd * j))) ||| (((rd a (wd / 8)).setWidth 256) <<< (wd * j))
    else acc) keep
  (out, 0)

/-- D654 (row 388): why a kind that `xmmTaken` does not name stops at `%xmm`. PCMPGTQ, PMAXSB and PCMPEQQ are instructions, and this model does not
have them. For the other two there is no instruction that this tree could mean: `vpermilps` has no legacy form, and `pshufb` is `Op.vshufb`. -/
def VBinKind.xmmStop (k : VBinKind) : MsErr :=
  match k with
  | .cmpgtq | .maxsb | .cmpeqq => .unimplemented s!"xmm {k.mnemonic}"
  | _ => .illegalOperands s!"xmm {k.mnemonic}"

/-- D654: the same for `mmxTaken`. The eight named are MMX instructions that this model does not have; `pshufb` is `Op.mmpshufb`, and no other
kind that `mmxTaken` leaves out has an MMX encoding. -/
def VBinKind.mmxStop (k : VBinKind) : MsErr :=
  match k with
  | .addq | .subq | .muludq | .signb | .signd | .haddw | .haddd | .haddsw => .unimplemented s!"mmx {k.mnemonic}"
  | _ => .illegalOperands s!"mmx {k.mnemonic}"

/-- D654: why an EVEX shift that `vshiftEncodable` leaves out stops. There is no packed byte shift; VPSRAQ is an instruction, class C of D487 §2.2,
and this model does not have it. -/
def evexShiftStop (w : VShiftW) : MsErr :=
  if w == .w8 then .illegalOperands "there is no packed byte shift" else .unimplemented "VPSRAQ is class C (D487 §2.2), not modelled"

/-- ⭐ D438 F2 — ONE GATHER's effect on the state: #UD (`illegalOperands`) unless the destination, the mask and the index
are three distinct registers; else `gatherRule` over the three whole YMM registers, `readMem` (4 or 8 bytes) for `rd` and
the base register's value for `base`, and the destination and the mask written whole through `setYmm`.  VEX.128's zeroing
of 255:128 is the rule's own (its result is zero at and above n × width, and the mask is zero).  No flag, no MXCSR effect,
no memory written.  A masked-off element's address is never formed, so it cannot be read (set AL's 30 WILD rows, D438 §14). -/
def gatherStep (l256 idxQ dataQ : Bool) (dst mask : XmmReg) (a : VEa) (s : Cpu) (nr : BitVec 64) : Cpu :=
  if dst == mask || dst == a.index || mask == a.index then
    s.halt (.illegalOperands "a gather's destination, mask and index must be three distinct registers (#UD)")
  else
    let ymm (r : XmmReg) : BitVec 256 := ((s.getYmmHi r).setWidth 256 <<< 128) ||| (s.getXmm r).setWidth 256
    let r := gatherRule dataQ idxQ l256 (ymm dst) (ymm mask) (ymm a.index)
      (fun ad k => s.readMem (if k == 8 then .q else .d) ad) (s.getReg .q a.base) a.scale.toVal.toNat a.disp
    ((s.setYmm dst (r.1.setWidth 128) ((r.1 >>> 128).setWidth 128)).setYmm mask (r.2.setWidth 128)
      ((r.2 >>> 128).setWidth 128)).setRip nr

/-- ⭐ D437 F11 — VPSRAVD / VPSRLVD / VPSLLVD on 128 bits: dword `i` of `a` shifted by the WHOLE dword `i` of `c`
(`vshiftLane` at 32, whose guard gives 0, or the sign fill for `sra`, above 31). -/
def vshiftvApply (op : VShiftOp) (a c : BitVec 128) : BitVec 128 :=
  (List.range 4).foldl (fun (acc : BitVec 128) i =>
    acc ||| (((vshiftLane op 32 ((a >>> (32 * i)).setWidth 32) ((c >>> (32 * i)).setWidth 32).toNat).setWidth 128)
      <<< (32 * i))) 0

/-- ⭐ Z3-C8 (D534): `vshiftvApply` with the element width a parameter: element `i` of `a` (w bits) shifted by the WHOLE
element `i` of `c` (`vshiftLane op w`, whose guard gives 0, or the sign fill for `sra`, at a count of w or more), for
the 128/w elements of a lane. At w = 16 it is VPSRAVW/VPSRLVW/VPSLLVW (SDM Vol. 2C); `C8.vshiftvAt_32` states that at
w = 32 it IS `vshiftvApply`, so the dword and word rows are one function at two widths. -/
def vshiftvAt (op : VShiftOp) (w : Nat) (a c : BitVec 128) : BitVec 128 :=
  (List.range (128 / w)).foldl (fun (acc : BitVec 128) i =>
    acc ||| (((vshiftLane op w ((a >>> (w * i)).setWidth w) ((c >>> (w * i)).setWidth w).toNat).setWidth 128)
      <<< (w * i))) 0

/-- ⭐⭐⭐ D435 F2 (A) — FMA3's PACKED WRITE AND ITS FLAGS (SDM Vol. 1 §14.5.2; Vol. 2 VFMADD… … VFMSUBADD…): lane `i`
of the result is `SoftFloat.ffma` of `(x, y, z) = o.xyz` of lane `i` of the three operands, with `k.lane i`'s signs,
ROUNDED ONCE under `rc`; the flags are the OR of the lanes' (LANE-OR, `vparithAll`'s fold).  The order is applied ONCE, here,
for every lane and every form.  ⚠️ At VEX.256 the high 128 bits are a second call with `i` from 0: each half holds an
even number of lanes, so a lane's parity (which decides the alternating kinds) is the same either way. -/
def fmaAll (k : FmaKind) (o : FmaOrd) (dbl : Bool) (rc : Nat) (p1 p2 p3 : BitVec 128) : BitVec 128 × BitVec 32 :=
  let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
  let w := if dbl then 64 else 32
  (List.range (128 / w)).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let (x, y, z) := o.xyz ((p1 >>> (w * i)).setWidth 64) ((p2 >>> (w * i)).setWidth 64) ((p3 >>> (w * i)).setWidth 64)
    let (np, nz) := k.lane i
    let p := SoftFloat.ffma f rc np nz x y z
    (acc.1 ||| (((p.1.setWidth w).setWidth 128) <<< (w * i)), acc.2 ||| p.2)) (0, 0)

/-- ⭐⭐⭐ D435 F2 (A) — FMA3's SCALAR WRITE AND ITS FLAGS: the low lane of the result is `SoftFloat.ffma` of `o.xyz` of the
three low lanes, and bits 127:w are operand 1's (the destination's), KEPT (Vol. 2 VFMADD132SD…: "Bits 127:64 of the
destination are unchanged"). -/
def fmaLow (k : FmaKind) (o : FmaOrd) (dbl : Bool) (rc : Nat) (p1 p2 p3 : BitVec 128) : BitVec 128 × BitVec 32 :=
  let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
  let w := if dbl then 64 else 32
  let (x, y, z) := o.xyz (p1.setWidth 64) (p2.setWidth 64) (p3.setWidth 64)
  let (np, nz) := k.lane 0
  let (r, fl) := SoftFloat.ffma f rc np nz x y z
  (((p1 >>> w) <<< w) ||| ((r.setWidth w).setWidth 128), fl)

/-- ⭐⭐⭐ SUB-GROUP B7 — SQRTPS's WRITE AND ITS FLAGS (D295): lane `i` of the result is `SoftFloat.fsqrt` of lane `i` of
`b` (binary32, four lanes), and the flags are the OR of the lanes' (LANE-OR, read on silicon: D294). -/
def vsqrtpsAll (rc : Nat) (b : BitVec 128) : BitVec 128 × BitVec 32 :=
  (List.range 4).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let p := SoftFloat.fsqrt SoftFloat.binary32 rc ((b >>> (32 * i)).setWidth 64)
    (acc.1 ||| (((p.1.setWidth 32).setWidth 128) <<< (32 * i)), acc.2 ||| p.2)) (0, 0)

/-- ⭐ D441 §13 — SQRTPD's WRITE AND ITS FLAGS: `vsqrtpsAll` at binary64, two lanes, each `SoftFloat.fsqrt` (SQRTSD's own
call), the flags LANE-OR. -/
def vsqrtpdAll (rc : Nat) (b : BitVec 128) : BitVec 128 × BitVec 32 :=
  (List.range 2).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let p := SoftFloat.fsqrt SoftFloat.binary64 rc ((b >>> (64 * i)).setWidth 64)
    (acc.1 ||| ((p.1.setWidth 128) <<< (64 * i)), acc.2 ||| p.2)) (0, 0)

/-- ⭐⭐⭐ SUB-GROUP B7 — CVTPD2PS's WRITE AND ITS FLAGS (D295): the two binary64 lanes of `b`, each by
`SoftFloat.f64to32` (CVTSD2SS's own call), become the low two binary32 lanes; bits 127:64 are ZERO. -/
def vcvtpd2psAll (rc : Nat) (b : BitVec 128) : BitVec 128 × BitVec 32 :=
  (List.range 2).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let p := SoftFloat.f64to32 rc ((b >>> (64 * i)).setWidth 64)
    (acc.1 ||| (((p.1.setWidth 32).setWidth 128) <<< (32 * i)), acc.2 ||| p.2)) (0, 0)

/-- MXCSR.RC, bits 13–14, as the `Nat` `SoftFloat.roundPack` reads (0 nearest · 1 down · 2 up ·
3 toward zero, SDM Vol. 1 §10.2.3). -/
def mxcsrRC (m : BitVec 32) : Nat := ((m >>> 13) &&& 3#32).toNat

/-- D441 — the rounding mode of a ROUND* form: MXCSR.RC when imm8[2] is set, else imm8[1:0]. -/
def roundMode (imm : BitVec 8) (mx : BitVec 32) : Nat := if imm.getLsbD 2 then mxcsrRC mx else imm.toNat % 4

/-- ⭐⭐⭐ SUB-GROUP B3 — CVTSD2SS's WRITE AND ITS FLAGS, ONE PAIR (SDM Vol. 2A): the low binary32
lane of the destination becomes `SoftFloat.f64to32` of `b`, rounded under `rc`, and **every bit
above bit 31 is KEPT** (legacy SSE: `DEST[MAXVL-1:32]` unmodified). The destination's old low lane
is not an input.  The register and memory forms differ only in where `b` is read. -/
def vcvtsd2ssLow (rc : Nat) (d : BitVec 128) (b : BitVec 64) : BitVec 128 × BitVec 32 :=
  let (r, fl) := SoftFloat.f64to32 rc b
  (((d >>> 32) <<< 32) ||| ((r.setWidth 32).setWidth 128), fl)

/-! ### ⭐⭐⭐ SUB-GROUP B0 — THE FLAGS EACH LANDED FP FORM RAISES (D266).
Each function reads exactly the operands its value rule reads, so a form's flags and
its result cannot come to disagree about which lane they looked at. -/

/-- MINSS/MINSD/MAXSS/MAXSD: IE on any NaN, DE on a denormal (SDM Vol. 2B). -/
def vminmaxFlags (sz : Size) (d : BitVec 128) (b : BitVec 64) : BitVec 32 :=
  SoftFloat.preFlags (if sz == .q then SoftFloat.binary64 else SoftFloat.binary32) true
    (d.setWidth 64) b

-- ⚠️ AN EQUALITY TEST, NOT A MATCH: a wildcard match over `VBinKind`'s many
-- constructors cost 197 ku here (D266 §9), the same mechanism as K4's `RC` inductive.
def VBinKind.isMinMax (k : VBinKind) : Bool := k == .minps || k == .maxps || k == .minpd || k == .maxpd

/-- ⭐ D437 F4 — the min/max kinds whose VEX.256 MEMORY twin is taken: VMINPS and VMINPD at m256, the corpus's two memory
shapes and the only ones set AK2 probes (`mk_resfp_rows.py`'s `x_vmin*256_m`). Not `vexSilMemTaken`, which would also
take the VEX.128 m128 twin and VMAX's, neither of which any processor has read here (D431's rule for VPACKUSDW).  An
equality test, `isMinMax`'s reason. -/
def VBinKind.vexMinM256 (k : VBinKind) : Bool := k == .minps || k == .minpd

/-- MINPS/MAXPS: `vminmaxFlags`' rule ORed over the four binary32 lanes; ⭐ D437 F4: MINPD/MAXPD the same over the two
binary64 lanes. Every other packed kind raises nothing ("Flags Affected: None", and no SIMD exception). -/
def vbinFlags (k : VBinKind) (a b : BitVec 128) : BitVec 32 :=
  if k.isMinMax then
    if k == .minpd || k == .maxpd then
      (List.range 2).foldl (fun acc i => acc ||| SoftFloat.preFlags SoftFloat.binary64 true
        ((a >>> (64 * i)).setWidth 64) ((b >>> (64 * i)).setWidth 64)) 0#32
    else
    (List.range 4).foldl (fun acc i => acc ||| SoftFloat.preFlags SoftFloat.binary32 true
      ((a >>> (32 * i)).setWidth 64) ((b >>> (32 * i)).setWidth 64)) 0#32
  else 0#32

/-- CVTSS2SD: IE on an SNaN, DE on a denormal (D258).
⛔ ITS `fromInt` ARM IS GONE: batch 39 could answer `0` there because int32 into
binary64 is EXACT, and B4 makes three inexact pairings statable.  The integer
conversion's flags now come from `cvtsi2Low`'s own call to `SoftFloat.i2f`. -/
def cvtss2sdFlags (b : BitVec 64) : BitVec 32 :=
  SoftFloat.preFlags SoftFloat.binary32 false b b

/-- ⭐⭐ SUB-GROUP B6a — CVTSD2SI / CVTSS2SI's LANE RULE AND ITS FLAGS, ONE PAIR (D288): `b`'s low binary64 (`dbl`)
or binary32 lane rounded under `rc` to an int64 (`wide`) or an int32. The forms differ only in where `b` is read. -/
def cvt2siLow (dbl wide : Bool) (rc : Nat) (b : BitVec 64) : BitVec 64 × BitVec 32 :=
  SoftFloat.cvtToInt (if dbl then SoftFloat.binary64 else SoftFloat.binary32) (if wide then 64 else 32) rc b

/-- CVTTSD2SI / CVTTSS2SI: IE or PE, on `cvttLane`'s own split. -/
def cvttFlags (dbl wide : Bool) (b : BitVec 64) : BitVec 32 :=
  SoftFloat.truncFlags (if dbl then SoftFloat.binary64 else SoftFloat.binary32)
    (if wide then 64 else 32) b

/-! ### ⭐⭐⭐ D436 — THE COMPARES, THE PACKED CONVERSIONS: no new arithmetic, one new rule (the predicate table). -/

/-- ⭐⭐⭐ D436 F1 (A) — SDM TABLE 3-1 BY ITS STRUCTURE: does predicate `p` (imm8 bits 4:0) hold for the outcome `r`?
Bits 1:0 choose a base relation (0 {eq} · 1 {lt} · 2 {lt, eq} · 3 {unordered}); bit 2 complements it; bit 3 toggles
the unordered column.  Checked against LLVM's 32 spellings (0 disagreements) and on silicon at every predicate (D436 §2,
§9); bit 4 does not enter, it decides signalling only. -/
def cmpHolds (p : BitVec 5) (r : SoftFloat.FCmp) : Bool :=
  let base :=
    if p.getLsbD 1 then (if p.getLsbD 0 then r == .unord else (r == .lt || r == .eq))
    else (if p.getLsbD 0 then r == .lt else r == .eq)
  let t := if p.getLsbD 2 then !base else base
  if p.getLsbD 3 && r == .unord then !t else t

/-- ⭐⭐ D436 F1 (A) — does predicate `p` SIGNAL on a QNaN (raise IE)?  When bits 1:0 are 1 or 2 (LT, LE and their
complements), and imm8 bit 4 toggles that. -/
def cmpSignals (p : BitVec 5) : Bool := (p.getLsbD 0 != p.getLsbD 1) != p.getLsbD 4

/-- One lane of a compare: the mask (all ones or zero) and the flags (`preFlags` with the predicate's signalling). -/
def cmpLane (f : SoftFloat.Fmt) (w : Nat) (p : BitVec 5) (x y : BitVec 64) : BitVec 128 × BitVec 32 :=
  ((if cmpHolds p (SoftFloat.fcmp f x y) then ((1 : BitVec 128) <<< w) - 1 else 0),
   SoftFloat.preFlags f (cmpSignals p) x y)

/-- ⭐⭐⭐ D436 F2 (A) — THE PACKED COMPARE'S WRITE AND ITS FLAGS: lane `i` is `cmpLane` of lane `i` of `a` and `b`
(binary64 lanes when `dbl`, else binary32), the flags the OR of the lanes' (LANE-OR). -/
def cmpAll (dbl : Bool) (p : BitVec 5) (a b : BitVec 128) : BitVec 128 × BitVec 32 :=
  let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
  let w := if dbl then 64 else 32
  (List.range (128 / w)).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let q := cmpLane f w p ((a >>> (w * i)).setWidth 64) ((b >>> (w * i)).setWidth 64)
    (acc.1 ||| (q.1 <<< (w * i)), acc.2 ||| q.2)) (0, 0)

/-- ⭐⭐⭐ D436 F2 (A) — THE SCALAR COMPARE'S WRITE AND ITS FLAGS: the low lane is `cmpLane` of `d`'s low lane and `b`,
and bits 127:w are `d`'s, KEPT.  The legacy form passes the destination as `d`; the VEX form passes SRC1. -/
def cmpLow (dbl : Bool) (p : BitVec 5) (d : BitVec 128) (b : BitVec 64) : BitVec 128 × BitVec 32 :=
  let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
  let w := if dbl then 64 else 32
  let q := cmpLane f w p (d.setWidth 64) b
  (((d >>> w) <<< w) ||| q.1, q.2)

/-- ⭐⭐⭐ D436 F3 (A) — ONE LANE OF A PACKED CONVERSION, each through the function its scalar twin is refereed by:
`i2f` (CVTSI2S?), `cvtToInt` (CVTS?2SI: IE and the indefinite, PE, no DE), `truncToInt` + `truncFlags` (CVTTS?2SI),
`f32to64` + `cvtss2sdFlags` (CVTSS2SD: IE on an SNaN, DE on a denormal, exact), `f64to32` (CVTSD2SS). -/
def CvtKind.lane (k : CvtKind) (rc : Nat) (x : BitVec 64) : BitVec 64 × BitVec 32 :=
  match k with
  | .dq2ps => SoftFloat.i2f SoftFloat.binary32 false rc x
  | .ps2dq => SoftFloat.cvtToInt SoftFloat.binary32 32 rc x
  | .tps2dq => (SoftFloat.truncToInt SoftFloat.binary32 32 x, SoftFloat.truncFlags SoftFloat.binary32 32 x)
  | .dq2pd => SoftFloat.i2f SoftFloat.binary64 false rc x
  | .tpd2dq => (SoftFloat.truncToInt SoftFloat.binary64 32 x, SoftFloat.truncFlags SoftFloat.binary64 32 x)
  | .ps2pd => (SoftFloat.f32to64 x, cvtss2sdFlags x)
  | .pd2ps => SoftFloat.f64to32 rc x

/-- ⭐⭐⭐ D436 F3 (A) — THE PACKED CONVERSION OF ONE 128-BIT UNIT: lane `i` of `b` (32-bit lanes, or 64-bit for a
narrowing kind) by `k.lane` into lane `i` of the result (64-bit lanes for a widening kind, else 32-bit); two lanes when
the widths differ, so a widening reads bits 63:0 only and a narrowing leaves bits 127:64 ZERO.  LANE-OR flags.
`.pd2ps` is `vcvtpd2psAll` (`cvtpkAll_pd2ps`). -/
def cvtpkAll (k : CvtKind) (rc : Nat) (b : BitVec 128) : BitVec 128 × BitVec 32 :=
  let sw := if k.narrows then 64 else 32
  let dw := if k.widens then 64 else 32
  (List.range (if k.widens || k.narrows then 2 else 4)).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let p := k.lane rc ((b >>> (sw * i)).setWidth 64)
    (acc.1 ||| (((p.1.setWidth dw).setWidth 128) <<< (dw * i)), acc.2 ||| p.2)) (0, 0)

/-- ⭐⭐ D436 F3 (A) — VEX.256's GEOMETRY over `cvtpkAll`: the source is `lo` (bits 127:0) and `hi` (255:128) and the
result is (bits 127:0, bits 255:128, flags).  Same-width: each half alone.  Widening: the 128-bit source's two
quadwords (`hi` is not read).  Narrowing: both halves into bits 127:0, bits 255:128 zero. -/
def cvtpk256 (k : CvtKind) (rc : Nat) (lo hi : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 32 :=
  if k.widens then
    let a := cvtpkAll k rc lo
    let b := cvtpkAll k rc (lo >>> 64)
    (a.1, b.1, a.2 ||| b.2)
  else if k.narrows then
    let a := cvtpkAll k rc lo
    let b := cvtpkAll k rc hi
    (a.1 ||| (b.1 <<< 64), 0, a.2 ||| b.2)
  else
    let a := cvtpkAll k rc lo
    let b := cvtpkAll k rc hi
    (a.1, b.1, a.2 ||| b.2)

/-- ⭐ D436 F3 (A): the legacy `.pd2ps` kind IS the landed CVTPD2PS function, so no landed site is re-keyed. -/
theorem cvtpkAll_pd2ps (rc : Nat) (b : BitVec 128) : cvtpkAll .pd2ps rc b = vcvtpd2psAll rc b := rfl

/-- V7 (D345) — the sign bit of each of the sixteen bytes of `v`, at bits 15:0: the legacy `vmovmsk`
arm's fold, with its lane width at `VMovMskKind.b`'s 8.  `Tests.AnchorsVexSil` proves the legacy
`pmovmskb` writes exactly this, so the VEX twins share its arithmetic rather than restate it. -/
def pmovmskbLane (v : BitVec 128) : Val :=
  (List.range (128 / 8)).foldl
    (fun acc i => acc ||| (((v >>> (8 * i + (8 - 1))) &&& 1).setWidth 64 <<< i)) 0

/-- ⭐ D433 F2 (A) — the legacy `vmovmsk` arm's fold at ANY kind: bit i is the sign bit of lane i of `v`, lane width
`k.laneBits`, `128 / k.laneBits` lanes.  The VEX twins of all three kinds compute through it, and
`Tests.AnchorsVexSil` proves the legacy arm writes exactly this at every kind, so the two encodings share one rule.
`pmovmskbLane` is this at `.b` (`movmskLane_b`); the MMX arm keeps it. -/
def movmskLane (k : VMovMskKind) (v : BitVec 128) : Val :=
  (List.range (128 / k.laneBits)).foldl
    (fun acc i => acc ||| (((v >>> (k.laneBits * i + (k.laneBits - 1))) &&& 1).setWidth 64 <<< i)) 0

theorem movmskLane_b (v : BitVec 128) : movmskLane .b v = pmovmskbLane v := rfl

/-- ⭐⭐ D432 (§3, §4 F1 (A), F2 (A′) of §9) — THE MXCSR MOVE, the meaning `ldmxcsr`/`stmxcsr` and their VEX forms share.
A LOAD takes the m32 at `a` into MXCSR whole, and is #GP(0) when the value sets a bit outside MXCSR_MASK. The #GP halts
from the UNCHANGED state, as every #GP in this model does. The load raises no SIMD exception itself, even with a flag set
under a clear mask (SDM Vol. 2B, LDMXCSR). A STORE writes MXCSR's four bytes at `a`. Neither has an alignment rule.
⭐⭐ THE MASK IS A VENDOR FACT (D432 §9, set AD's first run): Intel reads 0x0000FFFF and AMD 0x0002FFFF, bit 17 being the
APM's MM, present iff CPUID 8000_0001h ECX[7] (MisAlignSse). So the model claims what both vendors do — #GP on bit 16
and on bits 31:18 — and CLAIMS NEITHER when bit 17 is the only reserved bit: it refuses (`unimplemented`), because the
answer is the processor's, and with MM set AMD also stops faulting misaligned SSE accesses, which nothing here models.
That is the undefined flags' treatment (D334: draw, claim neither) for a case no oracle can draw.
⛔ x86isa loads all 32 bits with no #GP (`instructions/fp/mxcsr.lisp:54` at c8897a34): a declared divergence at the
derived states (D432 F5), refereed by set AD's processors. -/
def mxcsrMove (store : Bool) (s : Cpu) (a nr : BitVec 64) : Cpu :=
  if store then (s.writeMem .d a (s.mxcsr.setWidth 64)).setRip nr
  else
    let v := (s.readMem .d a).setWidth 32
    if v &&& 0xFFFD0000#32 != 0#32 then
      s.halt (.byDesign "ldmxcsr of a value with a bit of 31:18 or bit 16 set, reserved on every vendor (#GP(0))")
    else if v &&& 0x00020000#32 != 0#32 then
      s.halt (.unimplemented "ldmxcsr of a value whose only reserved bit is 17: #GP(0) on Intel, AMD's MM where \
CPUID 8000_0001h ECX[7] (MisAlignSse) is set; vendor-dependent, not modelled (D432 §9)")
    else ({ s with mxcsr := v } : Cpu).setRip nr

/-- Z1-3 (D484): lane k (bits 128k+127:128k) of a 512-bit value. -/
def zlane (v : BitVec 512) (k : Nat) : BitVec 128 := v.extractLsb' (128 * k) 128

/-- Z1-3 (D484): a 512-bit value from its four lanes, lane 0 lowest. -/
def zlanes (f : Nat → BitVec 128) : BitVec 512 := (f 3 ++ f 2) ++ (f 1 ++ f 0)

/-- ⭐ D629: the lanes of the LENGTH, zero above them: what an EVEX write of `zlanes f` keeps (`setZmmEvex_zlanesTo`, X86/Theorems.lean), without computing
the lanes that the write drops. -/
def zlanesTo (len : EvexLen) (f : Nat → BitVec 128) : BitVec 512 :=
  match len with
  | .l128 => (f 0).setWidth 512
  | .l256 => (f 1 ++ f 0).setWidth 512
  | .l512 => zlanes f

/-- Z1-3 (D484): the lane an EVEX insert or extract selects: imm8[0] at EVEX.256, imm8[1:0] at EVEX.512. -/
def zlaneIdx (len : EvexLen) (imm : BitVec 8) : Nat := if len == .l256 then imm.toNat % 2 else imm.toNat % 4

/-- ⭐ Z3-C3 (D525): output lane i of a block shuffle (SDM Vol. 2C VSHUFF32x4/VSHUFI32x4): at EVEX.256 lane 0 is src1's
lane imm8[0] and lane 1 is src2's lane imm8[1]; at EVEX.512 lanes 0-1 are src1's lanes imm8[1:0] and imm8[3:2] and lanes
2-3 are src2's lanes imm8[5:4] and imm8[7:6]. One function of the lane index; lanes above the length are computed and then
zeroed by the setter. -/
def shufLane (len : EvexLen) (a b : BitVec 512) (imm : BitVec 8) (i : Nat) : BitVec 128 :=
  if len == .l256 then zlane (if i == 0 then a else b) ((imm.toNat >>> i) % 2)
  else zlane (if i < 2 then a else b) ((imm.toNat >>> (2 * i)) % 4)

/-- ⭐ Z3-C1 (D526): a VNNI dot product's 128-bit lane: the accumulator `d` plus the products of `a` (src1) and `b`
(src2), dword by dword, mod 2^32. **VPDPWSSD IS A COMPOSITION OF TWO Z1-4 ROWS** — `vpaddd` of the accumulator and
`vpmaddwd` of the sources (D495 §2: VPMADDWD's one overflow, all four words 8000H, wraps to 80000000H, the residue
VPDPWSSD's unsaturated sum has) — so the reuse is this definition (`X86.C1.dpLane_wssd`). VPDPBUSD is `vpaddd` of the
accumulator and the new `vdpbusdLane`. -/
def dpLane : EvexDpKind → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128
  | .wssd, d, a, b => vbinApply .addd d (vbinApply .maddwd a b)
  | .busd, d, a, b => vbinApply .addd d (vlanes 32 vdpbusdLane a b)

/-- ⭐ Z1-8 (D490 §2.1): class A's family A5, one source: the VEX.256 row's own 128-bit function of one lane
(`vexshuf256`, `vexddup256`, `vexabs256`). -/
def evexLane1Apply : EvexLane1 → BitVec 128 → BitVec 128
  | .shuf k imm, x => vshufApply k x imm
  | .ddup, x => let lo := (x.setWidth 64).setWidth 128; (lo <<< 64) ||| lo
  | .abs w, x => vabsApply w x

/-- ⭐ Z1-8 (D490 §2.1): two sources and an imm8, lane `i` (`vexshufp256`, `vexalignr256`, `vexclmul256`). The one rule
that is not lane reuse is VSHUFPD's selector, `k.laneSel i` (imm8[2i+1:2i]). -/
def evexLane2Apply : EvexLane2 → Nat → BitVec 128 → BitVec 128 → BitVec 8 → BitVec 128
  | .shufp k, i, a, b, imm => vshufpApply k a b (k.laneSel i imm)
  | .alignr, _, a, b, imm => valignrApply a b imm
  | .clmul, _, a, b, imm => pclmulApply a b imm

/-- ⭐ Z1-9 (D492 §2.1): VPERMQ/VPERMPD by imm8 at EVEX: the VEX.256 row's own `vpermqApply` on EACH 256-bit half with the
one imm8 (SDM Vol. 2C VPERMQ, the EVEX imm8 control forms: an output qword never leaves its half). At EVEX.256 the high
half is computed and the setter discards it. -/
def evexPermqApply (a : BitVec 512) (sel : BitVec 8) : BitVec 512 :=
  let p := vpermqApply (zlane a 0) (zlane a 1) sel
  let q := vpermqApply (zlane a 2) (zlane a 3) sel
  zlanes fun i => if i == 0 then p.1 else if i == 1 then p.2 else if i == 2 then q.1 else q.2

/-- ⭐ Z1-9 (D492 §2.1) — the variable-index permute's fold, from the top down: output element `i` (of `w` bits) is element
`idx.elem[i] mod n` of the WHOLE `src` (`vpermdAux`'s shape over 512 bits, with the element width and count as
parameters). n = len/w: the SDM's EVEX Operation sections read SRC1[2:0] (VPERMD at 256), [3:0] (at 512), [1:0] (the
variable VPERMQ at 256) and [2:0] (at 512). The ONE new arithmetic of family A6 (D492 P4). -/
def vpermvAux (w n : Nat) (src idx : BitVec 512) : Nat → BitVec 512
  | 0 => 0
  | i + 1 =>
      (vpermvAux w n src idx i)
        ||| (((src.extractLsb' (((idx.extractLsb' (i * w) w).toNat % n) * w) w).setWidth 512) <<< (i * w))

/-- ⭐ Z3-C2 (D527) — the two-table permute's fold, from the top down, `vpermvAux`'s shape: output element `i` (of `w` bits)
is, with j := `idx.elem[i]` mod 2n, element j of `t1` if j < n and element j − n of `t2` otherwise (SDM Vol. 2C VPERMI2*/
VPERMT2*: the index's bit log2(n) chooses the table, the bits below it the element, the bits above it are ignored). The
ONE new arithmetic of family C2 (D527 §2). -/
def vperm2Aux (w n : Nat) (idx t1 t2 : BitVec 512) : Nat → BitVec 512
  | 0 => 0
  | i + 1 =>
      let j := (idx.extractLsb' (i * w) w).toNat % (2 * n)
      let e := if j < n then t1.extractLsb' (j * w) w else t2.extractLsb' ((j - n) * w) w
      (vperm2Aux w n idx t1 t2 i) ||| ((e.setWidth 512) <<< (i * w))

/-- ⭐ Z3-C5 (D529): VPTERNLOG's truth table over three 512-bit values: bit i is `imm`'s bit `4·a[i] + 2·b[i] + c[i]` (`a`
DEST, `b` SRC1, `c` SRC2; SDM Vol. 2C VPTERNLOGD/VPTERNLOGQ). Written as the OR, over the eight minterms m, of `fill (imm's
bit m)` and the minterm (each operand where m's bit is 1, its complement where 0), so the kernel reduces 512-bit
`and`/`or`/`not` and never a bit loop; `C5.ternlogAux_getLsbD` is the per-bit statement. -/
def ternlogAux (imm : BitVec 8) (a b c : BitVec 512) : BitVec 512 :=
  let t (m : Nat) (x : BitVec 512) : BitVec 512 := BitVec.fill 512 (imm.getLsbD m) &&& x
  t 0 (~~~a &&& ~~~b &&& ~~~c) ||| t 1 (~~~a &&& ~~~b &&& c) ||| t 2 (~~~a &&& b &&& ~~~c) ||| t 3 (~~~a &&& b &&& c) |||
  t 4 (a &&& ~~~b &&& ~~~c) ||| t 5 (a &&& ~~~b &&& c) ||| t 6 (a &&& b &&& ~~~c) ||| t 7 (a &&& b &&& c)

/-- ⭐ Z3-C6 (D531): one element of a VBMI2 concatenating shift, the SDM's text as written (SDM Vol. 2C VPSHLD/VPSHRD,
Operation): VPSHLD (`left`) is the HIGH half of `concat(SRC2, SRC3) << n`, VPSHRD the LOW half of `concat(SRC3, SRC2) >>
n`, `concat` with its first operand high, SRC2 the vvvv element `a` and SRC3 the r/m element `b`. The caller passes n =
imm8 mod w, so n < w and at n = 0 both return `a`. `C6.shdLane_left`/`shdLane_right` state the or-of-shifts reading
(the scalar SHLD/SHRD result's spelling, `Flags.dshiftRes`, whose count rule and flags are the scalar instruction's). -/
def shdLane (left : Bool) (w n : Nat) (a b : BitVec w) : BitVec w :=
  if left then ((a ++ b) <<< n).extractLsb' w w else ((b ++ a) >>> n).extractLsb' 0 w

/-- ⭐ Z3-C8 (D534): one element of an immediate rotate, VPROLD/VPROLQ (`left`) or VPRORD/VPRORQ (SDM Vol. 2C, Operation:
`COUNT ← imm8 MOD w; DEST ← SRC1 << COUNT | SRC1 >> (w − COUNT)` and the mirror), as Lean's own `BitVec.rotateLeft` /
`rotateRight`, whose definitions reduce the count mod w and are that text (`BitVec.rotateLeft_def`). `C8.rotLane_left` /
`_right` state the SDM's or-of-shifts reading for every width and count. -/
def rotLane (left : Bool) (w n : Nat) (x : BitVec w) : BitVec w :=
  if left then x.rotateLeft n else x.rotateRight n

/-- ⭐ Z3-C11a (D536): one quadword of VPMULLQ, the LOW 64 bits of the 64×64 product (SDM Vol. 2C VPMULLQ: `TMP[127:0] ←
SRC1 * SRC2; DEST ← TMP[63:0]`). Lean's `BitVec` product is the product mod 2^64, which is that quadword;
`C11a.mullqLane_toNat` states it. -/
def mullqLane (a b : BitVec 64) : BitVec 64 := a * b

/-- ⭐ Z3-C11a (D536): one byte of VPMULTISHIFTQB: the eight bits of the data quadword starting at bit `c mod 64`, taken
cyclically (the low byte of the data rotated right by `c mod 64`). `C11a.mshiftByte_bit` states the SDM's text bit by
bit: bit k is the data's bit `(c mod 64 + k) mod 64`. -/
def mshiftByte (c : Nat) (data : BitVec 64) : BitVec 8 := (data.rotateRight (c % 64)).setWidth 8

/-- ⭐ Z3-C11a (D536): one quadword of VPMULTISHIFTQB (SDM Vol. 2C, Operation): byte j := `mshiftByte` of the control
quadword's byte j (the SDM masks it to 6 bits; `mshiftByte` reduces it mod 64) over the data quadword. -/
def mshiftLane (ctl data : BitVec 64) : BitVec 64 :=
  (List.range 8).foldl (fun (acc : BitVec 64) j =>
    acc ||| ((mshiftByte ((ctl >>> (8 * j)).setWidth 8).toNat data).setWidth 64 <<< (8 * j))) 0

/-- Z3-C11b (D537): the SDM's `parity(x)`, 1 iff `x` has an odd number of 1 bits, as a fold of XOR over the 8 bits. -/
def gfParity8 (y : BitVec 8) : Bool :=
  (List.range 8).foldl (fun acc i => acc ^^ y.getLsbD i) false

/-- ⭐ Z3-C11b (D537): the SDM's `affine_byte(tsrc2qw, src1byte, imm8)` (SDM Vol. 2B GF2P8AFFINEQB, Operation), as written:
`retbyte.bit[i] ← parity(tsrc2qw.byte[7-i] AND src1byte) XOR imm8.bit[i]`. Matrix ROW i is the quadword's byte 7 − i.
`C11b.gfAffine_identity` states that the identity matrix 0x0102040810204080 with imm8 0 returns every byte. -/
def gfAffineByte (a : BitVec 64) (x imm : BitVec 8) : BitVec 8 :=
  (List.range 8).foldl (fun (acc : BitVec 8) i =>
    let row : BitVec 8 := (a >>> (8 * (7 - i))).setWidth 8
    acc ||| ((BitVec.ofBool (gfParity8 (row &&& x) ^^ imm.getLsbD i)).setWidth 8 <<< i)) 0

/-- D629: the byte `b` in every byte of a quadword. -/
def gfRep8 (b : BitVec 8) : BitVec 64 :=
  let r := b.setWidth 64
  let r := r ||| (r <<< 8)
  let r := r ||| (r <<< 16)
  r ||| (r <<< 32)

/-- D629: the parity of each byte of `y`, in bit 0 of that byte, and zero in the other bits. -/
def gfPar8 (y : BitVec 64) : BitVec 64 :=
  let y := y ^^^ (y >>> 4)
  let y := y ^^^ (y >>> 2)
  (y ^^^ (y >>> 1)) &&& 0x0101010101010101#64

/-- ⭐ Z3-C11b (D537), D629: one quadword of VGF2P8AFFINEQB, all eight bytes together: for each bit i, the matrix's row i in every byte, ANDed with the source `x`
(SRC1), its parities placed at bit i; then the immediate XORed into every byte. The SAME quadword `a` of the matrix (SRC2) serves every byte (the SDM's `tsrc2 ←
SRC2.qword[j]`; the `{1toN}` arm is Z2's). `C11b.gfAffineLane_byte` states the manual's text: byte j of this is `gfAffineByte` of byte j of `x`. -/
def gfAffineLane (imm : BitVec 8) (x a : BitVec 64) : BitVec 64 :=
  (List.range 8).foldl (fun (acc : BitVec 64) i =>
    acc ||| (gfPar8 (gfRep8 ((a >>> (8 * (7 - i))).setWidth 8) &&& x) <<< i)) 0 ^^^ gfRep8 imm

/-- Z3-C11c (D538): dword `i` of a 512-bit vector. -/
def dwordAt (v : BitVec 512) (i : Nat) : BitVec 32 := v.extractLsb' (32 * i) 32

/-- ⭐ Z3-C11c (D538): one dword of VPCONFLICTD (SDM Vol. 2C, Operation): bit j (j < i) := dword j of the WHOLE source
equals dword i (`FOR k := 0 TO j-1`); bits i..31 are 0 (`DEST[i+31:i+j] := 0`). -/
def conflictDword (v : BitVec 512) (i : Nat) : BitVec 32 :=
  (List.range i).foldl (fun (m : BitVec 32) j => if dwordAt v j == dwordAt v i then m ||| (1#32 <<< j) else m) 0#32

/-- ⭐ Z3-C11c (D538): VPCONFLICTD over the first `k` dwords (k = len/32): the comparison runs over the whole vector,
never within a 128-bit lane; the dwords at and above k are 0. `C11c.conflictVec_distinct`: k distinct dwords give 0. -/
def conflictVec (k : Nat) (v : BitVec 512) : BitVec 512 :=
  (List.range k).foldl (fun (acc : BitVec 512) i => acc ||| ((conflictDword v i).setWidth 512 <<< (32 * i))) 0#512

/-- ⭐ Z3-C11c (D538): one dword of VPLZCNTD, the SDM's loop as written: count the zero bits from bit 31 down to the first
one, 32 for zero. `C11c.lzcnt32_pow`: 2^n gives 31 − n. -/
def lzcnt32 (x : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 ((List.range 32).foldl (fun (acc : Nat × Bool) i =>
    if acc.2 then acc else if x.getLsbD (31 - i) then (acc.1, true) else (acc.1 + 1, false)) (0, false)).1

/-- Z3-C9 (D540): quadword `i` of a 512-bit vector (`dwordAt`'s shape). -/
def qwordAt (v : BitVec 512) (i : Nat) : BitVec 64 := v.extractLsb' (64 * i) 64

/-- ⭐ Z3-C9 (D540): VALIGNQ over k quadwords (k = len/64; SDM Vol. 2C VALIGND/VALIGNQ, Operation): `tmp := SRC1 : SRC2`
(`lo`'s k quadwords first, then `hi`'s), `tmp >>= 64·sh`, `DEST := tmp[64k-1:0]`, so quadword i := element `i + sh mod k`
of the 2k-quadword concatenation, one shift over the WHOLE vector; the quadwords at and above k are 0.
`C9.qwordAt_alignqVec` states every quadword for every k ≤ 8 and every shift. -/
def alignqVec (k sh : Nat) (hi lo : BitVec 512) : BitVec 512 :=
  (List.range k).foldl (fun (acc : BitVec 512) i =>
    let j := i + sh % k
    let e := if j < k then qwordAt lo j else qwordAt hi (j - k)
    acc ||| (e.setWidth 512 <<< (64 * i))) 0#512

/-- ⭐ Z3-C7 (D532): one element of an EVEX down-convert, `f` bits to `t` (SDM Vol. 2C VPMOVWB/VPMOVSWB/VPMOVUSWB and its
five siblings, Operation): TruncateFToT; SaturateSignedFToT (below −2^(t−1) gives the minimum, above 2^(t−1)−1 the
maximum); SaturateUnsignedFToT, the source read UNSIGNED (above 2^t−1 gives all ones). ⛔ The unsigned rule is not
packusdw's `usatDW`, which reads its source SIGNED. `C7.dnLane_ssat_dw`/`_wb` are packssdw's and packsswb's rules. -/
def dnLane (sat : EvexSat) (f t : Nat) (x : BitVec f) : BitVec t :=
  match sat with
  | .trunc => x.setWidth t
  | .ssat =>
      if x.slt (BitVec.ofInt f (-(2 ^ (t - 1) : Int))) then BitVec.ofInt t (-(2 ^ (t - 1) : Int))
      else if (BitVec.ofNat f (2 ^ (t - 1) - 1)).slt x then BitVec.ofNat t (2 ^ (t - 1) - 1)
      else x.setWidth t
  | .usat => if 2 ^ t - 1 < x.toNat then BitVec.allOnes t else x.setWidth t

/-- ⭐ Z3-C7 (D532) — the down-convert fold, from the top down (`vpmovxAux512`'s shape): element `i` of the source (`f`
bits) through `dnLane` to bits `t·i` of the result; every bit above `t·n` is 0. -/
def vpmovdnAux (sat : EvexSat) (f t : Nat) (src : BitVec 512) : Nat → BitVec 512
  | 0 => 0
  | i + 1 =>
      (vpmovdnAux sat f t src i) ||| (((dnLane sat f t (src.extractLsb' (i * f) f)).setWidth 512) <<< (i * t))

/-- Z3-C7 (D532): a down-convert's STORE, the low `nb` bytes of `v` at `a` (nb = n·t/8 ∈ {2, 4, 8, 16, 32}), nothing
beyond. -/
def writeDown (s : Cpu) (nb : Nat) (a : BitVec 64) (v : BitVec 512) : Cpu :=
  if nb == 2 then s.writeMem .w a (v.setWidth 64)
  else if nb == 4 then s.writeMem .d a (v.setWidth 64)
  else if nb == 8 then s.writeMem .q a (v.setWidth 64)
  else if nb == 16 then s.writeMem128 a (v.extractLsb' 0 128)
  else s.writeEvex .l256 a v

/-- Z1-9 (D492 §2.1): the element count of a variable permute at a length: len/w (EVEX.128 has no form and halts first). -/
def permvCount (k : EvexPermV) (len : EvexLen) : Nat := (if len == .l512 then 512 else 256) / k.width

/-- Z1-9 (D493 §2.1): an EVEX length in bits. -/
def EvexLen.bits : EvexLen → Nat
  | .l128 => 128 | .l256 => 256 | .l512 => 512

/-- ⭐ Z1-9 (D493 §2.1) — the widening fold over a 512-bit source and a 512-bit output, from the top down: element `i` (`t`
bits) is the source's element `i` (`f` bits), sign-extended if `sx` else zero-extended (`vpmovxAux`'s shape, D427, at 512
bits). The ONE new arithmetic of family A7 (D493 P4): EVEX.128 and EVEX.256 run it at n = 128/t and 256/t, EVEX.512 at
512/t, whose source is 256 bits for bw, wd and dq, which no VEX form reads. -/
def vpmovxAux512 (sx : Bool) (f t : Nat) (src : BitVec 512) : Nat → BitVec 512
  | 0 => 0
  | i + 1 =>
      let e := src.extractLsb' (i * f) f
      let x : BitVec t := if sx then e.signExtend t else e.setWidth t
      (vpmovxAux512 sx f t src i) ||| ((x.setWidth 512) <<< (i * t))

/-- Z1-9 (D493 §2.1): a widening move's memory source at EVEX, the `bits` = len·f/t bits at `a` (16 to 256): `pmovxRead`
(D427) up to 128 bits, and the 32 bytes `readEvex .l256` reads at 256 (bw, wd and dq at EVEX.512). No alignment rule. -/
def pmovxReadEvex (s : Cpu) (a : BitVec 64) (bits : Nat) : BitVec 512 :=
  if bits = 256 then s.readEvex .l256 a else (pmovxRead s a bits).setWidth 512

/-- ⭐ Z1-10 (D494 §2.1): class A's family A8, lane reuse WITH FLAGS: the VEX.256 row's own per-128-bit-lane function
(`vparithAll`, `fmaAll`) on each of the `u` = len/128 lanes of the length, lane 0 lowest, and MXCSR's sticky flags the OR
over those `u` lanes only. A lane above the length is neither in the result nor in the flags. -/
def evexLanesFl (u : Nat) (f : Nat → BitVec 128 × BitVec 32) : BitVec 512 × BitVec 32 :=
  (List.range u).foldl (fun (acc : BitVec 512 × BitVec 32) i =>
    let p := f i
    (acc.1 ||| ((p.1.setWidth 512) <<< (128 * i)), acc.2 ||| p.2)) (0, 0)

/-- ⭐ Z1-10 (D494 §2.1) — the packed conversions' GEOMETRY at EVEX: `cvtpk256`'s over one, two or four 128-bit units
(`u` = len/128), each unit by `cvtpkAll`. A same-width kind maps unit i to unit i. A widening kind's unit i comes from the
source's quadword i (bits 64i+63:64i, so a len/2-bit source). A narrowing kind's unit i lands in bits 64i+63:64i (a
len/2-bit result). The flags are the OR over the `u` units. The ONE new arithmetic of family A8 (D494 P4). -/
def cvtpkEvex (k : CvtKind) (rc : Nat) (u : Nat) (src : BitVec 512) : BitVec 512 × BitVec 32 :=
  (List.range u).foldl (fun (acc : BitVec 512 × BitVec 32) i =>
    let x : BitVec 128 := if k.widens then (src >>> (64 * i)).setWidth 128 else zlane src i
    let p := cvtpkAll k rc x
    let r : BitVec 512 :=
      if k.narrows then ((p.1.setWidth 64).setWidth 512) <<< (64 * i) else (p.1.setWidth 512) <<< (128 * i)
    (acc.1 ||| r, acc.2 ||| p.2)) (0, 0)

/-- Z1-10 (D494 §2.1): a packed conversion's memory source at EVEX: the len/8 bytes at `a` (`readEvex`), and a widening
kind's len/16 (32 bytes at EVEX.512, 16 at EVEX.256, 8 at EVEX.128). No alignment rule. -/
def cvtReadEvex (s : Cpu) (k : CvtKind) (len : EvexLen) (a : BitVec 64) : BitVec 512 :=
  if !k.widens then s.readEvex len a
  else match len with
    | .l512 => s.readEvex .l256 a
    | .l256 => s.readEvex .l128 a
    | .l128 => (s.readMem .q a).setWidth 512

/-- ⭐⭐⭐ Z1-2 (D483) — `step` over the nested EVEX forms (`Op.evex`). Each arm reads through `getZmm`/`readEvex` and
writes through `setZmmEvex`/`writeEvex` (`X86/Evex.lean`), so the zeroing of bits 511:len is the setter's, never an
arm's. ⛔ THE ALIGNMENT IS `EvexMovKind.aligned`'s, AT THE ACCESS'S OWN LENGTH: a `dqa` load or store at an address
that is not a multiple of 16, 32 or 64 bytes halts with #GP(0), checked before anything is written. Refereed by set
AT (silicon); x86isa refuses every EVEX encoding (D483 P1). `@[simp]` for `stepVex`'s reason. -/
@[simp] def stepEvex (e : EvexOp) (s : Cpu) (nr : BitVec 64) : Cpu :=
  match e with
  | .mov k len dst src =>
      -- Z1-6 (D488): MOVNTDQ has no register form.
      if k.storeOnly then s.halt (.illegalOperands s!"{k.mnemonic} is a store only (D488 §2.1)") else
      (s.setZmmEvex len dst (s.getZmm src)).setRip nr
  | .load k len dst ea =>
      if k.storeOnly then s.halt (.illegalOperands s!"{k.mnemonic} is a store only (D488 §2.1)") else
      let a := ea.addr s nr
      if k.aligned && !alignedEvex len a then
        s.halt (.byDesign "an aligned EVEX move at an address that is not a multiple of its length (#GP(0))")
      else (s.setZmmEvex len dst (s.readEvex len a)).setRip nr
  | .store k len ea src =>
      let a := ea.addr s nr
      if k.aligned && !alignedEvex len a then
        s.halt (.byDesign "an aligned EVEX move at an address that is not a multiple of its length (#GP(0))")
      else (s.writeEvex len a (s.getZmm src)).setRip nr
  -- ⭐ Z1-3 (D484): the logic ops are `vbinApply` of their VEX kind on every lane (lanes above len are computed and then
  -- zeroed by the setter); the 128-bit-lane moves move lanes; none has an alignment rule; EVEX.128 is #UD for the three
  -- 32x4 forms.
  | .logic k len dst src1 src2 =>
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (zlanesTo len fun i => vbinApply k.vbin (zlane a i) (zlane b i))).setRip nr
  | .logicm k len dst src1 ea =>
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => vbinApply k.vbin (zlane a i) (zlane b i))).setRip nr
  | .ins32x4 len dst src1 src imm =>
      if len == .l128 then s.halt (.illegalOperands "vinserti32x4 has no EVEX.128 form (#UD)") else
      let a := s.getZmm src1
      let v := (s.getZmm src).extractLsb' 0 128
      (s.setZmmEvex len dst (zlanesTo len fun i => if i == zlaneIdx len imm then v else zlane a i)).setRip nr
  | .ins32x4m len dst src1 ea imm =>
      if len == .l128 then s.halt (.illegalOperands "vinserti32x4 has no EVEX.128 form (#UD)") else
      let a := s.getZmm src1
      let v := s.readMem128 (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => if i == zlaneIdx len imm then v else zlane a i)).setRip nr
  | .ext32x4 len dst src imm =>
      if len == .l128 then s.halt (.illegalOperands "vextracti32x4 has no EVEX.128 form (#UD)") else
      (s.setZmmEvex .l128 dst ((zlane (s.getZmm src) (zlaneIdx len imm)).setWidth 512)).setRip nr
  | .ext32x4m len ea src imm =>
      if len == .l128 then s.halt (.illegalOperands "vextracti32x4 has no EVEX.128 form (#UD)") else
      (s.writeMem128 (ea.addr s nr) (zlane (s.getZmm src) (zlaneIdx len imm))).setRip nr
  | .bcast32x4 len dst ea =>
      if len == .l128 then s.halt (.illegalOperands "vbroadcasti32x4 has no EVEX.128 form (#UD)") else
      let m := s.readMem128 (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun _ => m)).setRip nr
  -- ⭐ Z1-4 (D485): class A's family A1. Each lane is `vbinApply k`, the VEX.256 row's own 128-bit function (`vexbin256`),
  -- on all len/128 lanes; the setter zeroes bits 511:len. No A1 kind is `isMinMax`, so no arm here reads or writes MXCSR.
  | .bin k len dst src1 src2 =>
      if !k.evexLane then s.halt (.unimplemented s!"v{k.mnemonic}: no EVEX register-file form modelled (D485 §3.2)") else
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (zlanesTo len fun i => vbinApply k (zlane a i) (zlane b i))).setRip nr
  | .binm k len dst src1 ea =>
      if !k.evexLane then s.halt (.unimplemented s!"v{k.mnemonic}: no EVEX register-file form modelled (D485 §3.2)") else
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => vbinApply k (zlane a i) (zlane b i))).setRip nr
  -- ⭐ Z1-5 (D487): class A's family A2, the shifts. Each lane is the VEX.256 row's own 128-bit helper (`vshiftApply`,
  -- `vshiftvApply`, `vshiftdqApply`) on all len/128 lanes; the setter zeroes bits 511:len. The xmm/m128 count is ONE count,
  -- bits 63:0, for every lane (16 bytes read at every width). VPSRAQ (`vshiftEncodable` false) halts: it is class C.
  | .shifti op w len dst src imm =>
      if !(vshiftEncodable op w) then s.halt (evexShiftStop w) else
      let a := s.getZmm src
      (s.setZmmEvex len dst (zlanesTo len fun i => vshiftApply op w (zlane a i) imm.toNat)).setRip nr
  | .shiftim op w len dst ea imm =>
      if !(vshiftEncodable op w) then s.halt (evexShiftStop w) else
      let a := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => vshiftApply op w (zlane a i) imm.toNat)).setRip nr
  | .shiftx op w len dst src1 cnt =>
      if !(vshiftEncodable op w) then s.halt (evexShiftStop w) else
      let a := s.getZmm src1
      let c := ((s.getZmm cnt).setWidth 64).toNat
      (s.setZmmEvex len dst (zlanesTo len fun i => vshiftApply op w (zlane a i) c)).setRip nr
  | .shiftxm op w len dst src1 ea =>
      if !(vshiftEncodable op w) then s.halt (evexShiftStop w) else
      let a := s.getZmm src1
      let c := ((s.readMem128 (ea.addr s nr)).setWidth 64).toNat
      (s.setZmmEvex len dst (zlanesTo len fun i => vshiftApply op w (zlane a i) c)).setRip nr
  | .shiftv op len dst src1 src2 =>
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (zlanesTo len fun i => vshiftvApply op (zlane a i) (zlane b i))).setRip nr
  | .shiftdq left len dst src imm =>
      let a := s.getZmm src
      (s.setZmmEvex len dst (zlanesTo len fun i => vshiftdqApply left (zlane a i) imm.toNat)).setRip nr
  | .shiftdqm left len dst ea imm =>
      let a := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => vshiftdqApply left (zlane a i) imm.toNat)).setRip nr
  -- ⭐ Z1-7 (D489): class A's family A4, the broadcasts. Every lane is the VEX row's own `bcast sz` of the source's low
  -- element (an xmm register 0-31, the `sz` bytes at `ea`, or, EVEX-only, a GPR's low bits); the setter zeroes 511:len.
  | .bcast fp sz len dst src =>
      if !(bcastEncodable fp sz len) then s.halt (.illegalOperands "no such EVEX broadcast (D489 §2.2)") else
      let b := bcast sz ((s.getZmm src).setWidth 64)
      (s.setZmmEvex len dst (zlanesTo len fun _ => b)).setRip nr
  | .bcastm fp sz len dst ea =>
      if !(bcastEncodable fp sz len) then s.halt (.illegalOperands "no such EVEX broadcast (D489 §2.2)") else
      let b := bcast sz (s.readMem sz (ea.addr s nr))
      (s.setZmmEvex len dst (zlanesTo len fun _ => b)).setRip nr
  | .bcastg sz len dst src =>
      let b := bcast sz (s.getReg (if sz == .q then .q else .d) src)
      (s.setZmmEvex len dst (zlanesTo len fun _ => b)).setRip nr
  -- ⭐ Z1-8 (D490): class A's family A5. Each lane is the VEX.256 row's own 128-bit function on all len/128 lanes, with the
  -- one imm8 (VSHUFPD's lane i at imm8[2i+1:2i], `VShufpKind.laneSel`); the setter zeroes 511:len. No guard: every kind
  -- exists at every width. VMOVDDUP's memory source reads each lane's low quadword (`readDdupEvex`).
  | .lane1 k len dst src =>
      let a := s.getZmm src
      (s.setZmmEvex len dst (zlanesTo len fun i => evexLane1Apply k (zlane a i))).setRip nr
  | .lane1m k len dst ea =>
      let a := ea.addr s nr
      let v := if k == .ddup then s.readDdupEvex len a else s.readEvex len a
      (s.setZmmEvex len dst (zlanesTo len fun i => evexLane1Apply k (zlane v i))).setRip nr
  | .lane2 k len dst src1 src2 imm =>
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (zlanesTo len fun i => evexLane2Apply k i (zlane a i) (zlane b i) imm)).setRip nr
  | .lane2m k len dst src1 ea imm =>
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => evexLane2Apply k i (zlane a i) (zlane b i) imm)).setRip nr
  -- ⭐ Z1-9 (D492): class A's family A6, the cross-lane permutes. None of the four has an EVEX.128 form (#UD). The imm8 forms
  -- are `vpermqApply` on each 256-bit half; the variable forms `vpermvAux` over len/w elements, the index from EVEX.vvvv
  -- (`idx`) and the data from ModRM.rm (`src` or the len/8 bytes at `ea`). The setter zeroes 511:len.
  | .permi fp len dst src sel =>
      if len == .l128 then s.halt (.illegalOperands s!"{permiMnemonic fp} has no EVEX.128 form (#UD)") else
      (s.setZmmEvex len dst (evexPermqApply (s.getZmm src) sel)).setRip nr
  | .permim fp len dst ea sel =>
      if len == .l128 then s.halt (.illegalOperands s!"{permiMnemonic fp} has no EVEX.128 form (#UD)") else
      (s.setZmmEvex len dst (evexPermqApply (s.readEvex len (ea.addr s nr)) sel)).setRip nr
  | .permv k len dst idx src =>
      if len == .l128 then s.halt (.illegalOperands s!"{k.mnemonic} has no EVEX.128 form (#UD)") else
      let n := permvCount k len
      (s.setZmmEvex len dst (vpermvAux k.width n (s.getZmm src) (s.getZmm idx) n)).setRip nr
  | .permvm k len dst idx ea =>
      if len == .l128 then s.halt (.illegalOperands s!"{k.mnemonic} has no EVEX.128 form (#UD)") else
      let n := permvCount k len
      (s.setZmmEvex len dst (vpermvAux k.width n (s.readEvex len (ea.addr s nr)) (s.getZmm idx) n)).setRip nr
  -- ⭐ Z1-9 (D493): class A's family A7, the widening moves, all 12 kinds at every length: `vpmovxAux512` over the len/t
  -- elements of the source's low len·f/t bits (a register, or `pmovxReadEvex`). NOT lane reuse. The setter zeroes 511:len.
  | .pmovx sx k len dst src =>
      (s.setZmmEvex len dst (vpmovxAux512 sx k.fromBits k.toBits (s.getZmm src) (len.bits / k.toBits))).setRip nr
  | .pmovxm sx k len dst ea =>
      let v := pmovxReadEvex s (ea.addr s nr) (len.bits * k.fromBits / k.toBits)
      (s.setZmmEvex len dst (vpmovxAux512 sx k.fromBits k.toBits v (len.bits / k.toBits))).setRip nr
  -- ⭐ Z1-10 (D494): class A's family A8. The arithmetic and FMA3 arms are the VEX.256 rows' own lane functions on all
  -- len/128 lanes (lane reuse; `div` too since D597, set CO), MXCSR.RC read and the flags the OR over those lanes, through `withSimd` (an unmasked
  -- exception and DAZ/FTZ refuse, D266/D432). The conversions run `cvtpkEvex`. The setter zeroes bits 511:len.
  | .parith op dbl len dst src1 src2 =>
      let rc := mxcsrRC s.mxcsr
      let a := s.getZmm src1
      let b := s.getZmm src2
      let p := evexLanesFl (len.bits / 128) fun i => vparithAll op dbl rc (zlane a i) (zlane b i)
      s.withSimd p.2 fun s => (s.setZmmEvex len dst p.1).setRip nr
  | .parithm op dbl len dst src1 ea =>
      let rc := mxcsrRC s.mxcsr
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      let p := evexLanesFl (len.bits / 128) fun i => vparithAll op dbl rc (zlane a i) (zlane b i)
      s.withSimd p.2 fun s => (s.setZmmEvex len dst p.1).setRip nr
  | .fma k o dbl len dst src2 src3 =>
      let rc := mxcsrRC s.mxcsr
      let d := s.getZmm dst
      let b := s.getZmm src2
      let c := s.getZmm src3
      let p := evexLanesFl (len.bits / 128) fun i => fmaAll k o dbl rc (zlane d i) (zlane b i) (zlane c i)
      s.withSimd p.2 fun s => (s.setZmmEvex len dst p.1).setRip nr
  | .fmam k o dbl len dst src2 ea =>
      let rc := mxcsrRC s.mxcsr
      let d := s.getZmm dst
      let b := s.getZmm src2
      let c := s.readEvex len (ea.addr s nr)
      let p := evexLanesFl (len.bits / 128) fun i => fmaAll k o dbl rc (zlane d i) (zlane b i) (zlane c i)
      s.withSimd p.2 fun s => (s.setZmmEvex len dst p.1).setRip nr
  | .cvtpk k len dst src =>
      let p := cvtpkEvex k (mxcsrRC s.mxcsr) (len.bits / 128) (s.getZmm src)
      s.withSimd p.2 fun s => (s.setZmmEvex len dst p.1).setRip nr
  | .cvtpkm k len dst ea =>
      let p := cvtpkEvex k (mxcsrRC s.mxcsr) (len.bits / 128) (cvtReadEvex s k len (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setZmmEvex len dst p.1).setRip nr
  -- ⭐ Z3-C4 (D522): the seven VEX.128 twins' formulas (`stepVex`'s D371, D415 and quad-move arms), VERBATIM but for
  -- the register: `getXmm` is `getXmmZ` and `setXmmVex128` is `setZmmEvex128` (the EVEX.128 write, `setZmmEvex128_eq`).
  -- At registers 0-15 each arm IS its twin, by `rfl` (the C4 reuse theorems, `X86/Theorems.lean`).
  | .movg toXmm sz x r =>
      if toXmm then
        (s.setZmmEvex128 x ((s.getReg sz r).setWidth 128)).setRip nr
      else
        (s.setReg sz r ((s.getXmmZ x).setWidth 64)).setRip nr
  | .movgld sz dst ea =>
      let a := ea.addr s nr
      (s.setZmmEvex128 dst (((s.readMem sz a).setWidth sz.bits).setWidth 128)).setRip nr
  | .movgst sz ea src =>
      let a := ea.addr s nr
      (s.writeMem sz a ((s.getXmmZ src).setWidth 64)).setRip nr
  | .insr sz dst src1 src imm =>
      if src.isImm then s.halt (.illegalOperands "vpinsr* with an immediate source")
      else match src with
      | .reg _ true => s.halt (.illegalOperands "vpinsr*'s source is r32/r64 or memory, never a high-byte register")
      | _ => (s.setZmmEvex128 dst (vinsrApply sz (s.getXmmZ src1) (s.readOperand sz nr src) imm)).setRip nr
  | .extr _ sz dst src imm =>
      if dst.isImm then s.halt (.illegalOperands "vpextr* with an immediate destination")
      else match dst with
      | .reg _ true => s.halt (.illegalOperands "vpextr*'s destination is r32/r64 or memory, never a high-byte register")
      | .reg r false => (s.setReg (match sz with | .q => .q | _ => .d) r (vextrApply sz (s.getXmmZ src) imm)).setRip nr
      | _ => (s.writeOperand sz nr dst (vextrApply sz (s.getXmmZ src) imm)).setRip nr
  | .loadq h _ dst src1 ea =>
      let m := (s.readMem .q (ea.addr s nr)).setWidth 128
      match h with
      | .hi => (s.setZmmEvex128 dst ((m <<< 64) ||| ((s.getXmmZ src1).setWidth 64).setWidth 128)).setRip nr
      | .lo => (s.setZmmEvex128 dst (((((s.getXmmZ src1) >>> 64).setWidth 64).setWidth 128 <<< 64) ||| m)).setRip nr
  | .storeq h _ ea src =>
      let a := ea.addr s nr
      match h with
      | .hi => (s.writeMem .q a (((s.getXmmZ src) >>> 64).setWidth 64)).setRip nr
      | .lo => (s.writeMem .q a ((s.getXmmZ src).setWidth 64)).setRip nr
  -- ⭐ Z3-C3 (D525): the 128-bit block arms under their other spellings: the i32x4 arms' formulas VERBATIM, the halt
  -- naming the instruction's own spelling. At EVEX.256 and .512 each IS its i32x4 arm, by `rfl` (`X86.C3`, Theorems).
  | .ins128 sp len dst src1 src imm =>
      if len == .l128 then s.halt (.illegalOperands s!"vinsert{sp.tag} has no EVEX.128 form (#UD)") else
      let a := s.getZmm src1
      let v := (s.getZmm src).extractLsb' 0 128
      (s.setZmmEvex len dst (zlanesTo len fun i => if i == zlaneIdx len imm then v else zlane a i)).setRip nr
  | .ins128m sp len dst src1 ea imm =>
      if len == .l128 then s.halt (.illegalOperands s!"vinsert{sp.tag} has no EVEX.128 form (#UD)") else
      let a := s.getZmm src1
      let v := s.readMem128 (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => if i == zlaneIdx len imm then v else zlane a i)).setRip nr
  | .ext128 sp len dst src imm =>
      if len == .l128 then s.halt (.illegalOperands s!"vextract{sp.tag} has no EVEX.128 form (#UD)") else
      (s.setZmmEvex .l128 dst ((zlane (s.getZmm src) (zlaneIdx len imm)).setWidth 512)).setRip nr
  | .ext128m sp len ea src imm =>
      if len == .l128 then s.halt (.illegalOperands s!"vextract{sp.tag} has no EVEX.128 form (#UD)") else
      (s.writeMem128 (ea.addr s nr) (zlane (s.getZmm src) (zlaneIdx len imm))).setRip nr
  | .bcast128 sp len dst ea =>
      if len == .l128 then s.halt (.illegalOperands s!"vbroadcast{sp.tag} has no EVEX.128 form (#UD)") else
      let m := s.readMem128 (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun _ => m)).setRip nr
  -- ⭐ Z3-C3 (D525): the same moves on a 256-bit half, EVEX.512 only (no length to check): the insert and the broadcast
  -- write all 512 bits, the extract is an EVEX.256 write (bits 511:256 zeroed) or 32 bytes of memory. No alignment rule.
  | .ins256 _ dst src1 src imm =>
      let a := s.getZmm src1
      let v := (s.getZmm src).extractLsb' 0 256
      (s.setZmmEvex .l512 dst (zhalves fun i => if i == zhalfIdx imm then v else zhalf a i)).setRip nr
  | .ins256m _ dst src1 ea imm =>
      let a := s.getZmm src1
      let v := (s.readEvex .l256 (ea.addr s nr)).extractLsb' 0 256
      (s.setZmmEvex .l512 dst (zhalves fun i => if i == zhalfIdx imm then v else zhalf a i)).setRip nr
  | .ext256 _ dst src imm =>
      (s.setZmmEvex .l256 dst ((zhalf (s.getZmm src) (zhalfIdx imm)).setWidth 512)).setRip nr
  | .ext256m _ ea src imm =>
      (s.writeEvex .l256 (ea.addr s nr) ((zhalf (s.getZmm src) (zhalfIdx imm)).setWidth 512)).setRip nr
  | .bcast256 _ dst ea =>
      let m := (s.readEvex .l256 (ea.addr s nr)).extractLsb' 0 256
      (s.setZmmEvex .l512 dst (zhalves fun _ => m)).setRip nr
  -- ⭐ Z3-C3 (D525): the block shuffles, `shufLane` on every lane; EVEX.128 is #UD; no alignment rule.
  | .shuf128 sp len dst src1 src2 imm =>
      if len == .l128 then s.halt (.illegalOperands s!"vshuf{sp.tag} has no EVEX.128 form (#UD)") else
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (zlanesTo len fun i => shufLane len a b imm i)).setRip nr
  | .shuf128m sp len dst src1 ea imm =>
      if len == .l128 then s.halt (.illegalOperands s!"vshuf{sp.tag} has no EVEX.128 form (#UD)") else
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => shufLane len a b imm i)).setRip nr
  -- ⭐ Z3-C1 (D526): the VNNI dot products, `dpLane k` on every lane; the setter zeroes bits 511:len. `dst` is READ
  -- before it is written (the accumulator), as the FMA arms. No flag, no MXCSR, no alignment rule; every length exists.
  | .dp k len dst src1 src2 =>
      let d := s.getZmm dst
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (zlanesTo len fun i => dpLane k (zlane d i) (zlane a i) (zlane b i))).setRip nr
  | .dpm k len dst src1 ea =>
      let d := s.getZmm dst
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => dpLane k (zlane d i) (zlane a i) (zlane b i))).setRip nr
  -- ⭐ Z3-C2 (D527): VPERMB/VPERMW, D492's fold at widths 8 and 16 and at EVEX.128 too (n = len/w); the setter zeroes bits
  -- 511:len. No alignment rule.
  | .permbw k len dst idx src =>
      let n := len.bits / k.width
      (s.setZmmEvex len dst (vpermvAux k.width n (s.getZmm src) (s.getZmm idx) n)).setRip nr
  | .permbwm k len dst idx ea =>
      let n := len.bits / k.width
      (s.setZmmEvex len dst (vpermvAux k.width n (s.readEvex len (ea.addr s nr)) (s.getZmm idx) n)).setRip nr
  -- ⭐ Z3-C2 (D527): VPERMI2*/VPERMT2*, `vperm2Aux` over n = len/w elements a table; `dst` is READ first (I2: the index;
  -- T2: table 1). No alignment rule.
  | .perm2 k t2 len dst src1 src2 =>
      let n := len.bits / k.width
      let d := s.getZmm dst
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (if t2 then vperm2Aux k.width n a d b n else vperm2Aux k.width n d a b n)).setRip nr
  | .perm2m k t2 len dst src1 ea =>
      let n := len.bits / k.width
      let d := s.getZmm dst
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (if t2 then vperm2Aux k.width n a d b n else vperm2Aux k.width n d a b n)).setRip nr
  -- ⭐ Z3-C5 (D529): the bitwise ternary logic, `ternlogAux imm dst src1 src2` over all 512 bits; the setter zeroes bits
  -- 511:len. `dst` is READ before it is written (the truth table's first input). The kind (d/q) is not read: without a
  -- mask the element width is invisible. No flag, no MXCSR, no alignment rule; every length exists.
  | .ternlog _ len dst src1 src2 imm =>
      (s.setZmmEvex len dst (ternlogAux imm (s.getZmm dst) (s.getZmm src1) (s.getZmm src2))).setRip nr
  | .ternlogm _ len dst src1 ea imm =>
      (s.setZmmEvex len dst (ternlogAux imm (s.getZmm dst) (s.getZmm src1) (s.readEvex len (ea.addr s nr)))).setRip nr
  -- ⭐ Z3-C6 (D531): the concatenating shifts, `shdLane left w (imm8 mod w)` on every element of every lane (`vlanes`; an
  -- element never crosses a 128-bit lane); the setter zeroes bits 511:len. `dst` is NOT read (operand 1 is write-only).
  -- No flag, no MXCSR, no alignment rule; every length exists.
  | .shd k left len dst src1 src2 imm =>
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (zlanesTo len fun i =>
        vlanes k.width (shdLane left k.width (imm.toNat % k.width)) (zlane a i) (zlane b i))).setRip nr
  | .shdm k left len dst src1 ea imm =>
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i =>
        vlanes k.width (shdLane left k.width (imm.toNat % k.width)) (zlane a i) (zlane b i))).setRip nr
  -- ⭐ Z3-C7 (D532): the down-converts, `vpmovdnAux` over n = len/wide source elements. To a register: all 512 bits are
  -- written, every bit above n·narrow zero (DEST[MAXVL-1:VL·t/f] := 0); `dst` is not read. To memory: n·narrow bits and
  -- nothing beyond. No flag, no MXCSR, no alignment rule.
  | .pmovdn k sat len dst src =>
      let n := len.bits / k.wide
      (s.setZmmEvex .l512 dst (vpmovdnAux sat k.wide k.narrow (s.getZmm src) n)).setRip nr
  | .pmovdnm k sat len ea src =>
      let n := len.bits / k.wide
      (writeDown s (n * k.narrow / 8) (ea.addr s nr) (vpmovdnAux sat k.wide k.narrow (s.getZmm src) n)).setRip nr
  -- ⭐ Z3-C8 (D534): the variable word shifts, `vshiftvAt op 16` on every lane (an element never crosses a 128-bit lane),
  -- and the immediate rotates, `rotLane left w (imm8 mod w)` on every element of every lane; the setter zeroes bits
  -- 511:len. `dst` is NOT read. No flag, no MXCSR, no alignment rule; every length exists.
  | .shiftvw op len dst src1 src2 =>
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (zlanesTo len fun i => vshiftvAt op 16 (zlane a i) (zlane b i))).setRip nr
  | .prot k left len dst src imm =>
      let a := s.getZmm src
      (s.setZmmEvex len dst (zlanesTo len fun i =>
        vlanes1 k.width (rotLane left k.width (imm.toNat % k.width)) (zlane a i))).setRip nr
  | .protm k left len dst ea imm =>
      let a := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i =>
        vlanes1 k.width (rotLane left k.width (imm.toNat % k.width)) (zlane a i))).setRip nr
  -- ⭐ Z3-C11a (D536): the quadword low multiply and the multishift, `vlanes 64` on every lane (a quadword never crosses a
  -- 128-bit lane); the setter zeroes bits 511:len; `dst` is NOT read. No flag, no MXCSR, no alignment rule.
  | .mullq len dst src1 src2 =>
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (zlanesTo len fun i => vlanes 64 mullqLane (zlane a i) (zlane b i))).setRip nr
  | .mullqm len dst src1 ea =>
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => vlanes 64 mullqLane (zlane a i) (zlane b i))).setRip nr
  | .mshift len dst src1 src2 =>
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (zlanesTo len fun i => vlanes 64 mshiftLane (zlane a i) (zlane b i))).setRip nr
  | .mshiftm len dst src1 ea =>
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => vlanes 64 mshiftLane (zlane a i) (zlane b i))).setRip nr
  -- ⭐ Z3-C11b (D537): the GF(2) affine transform, `vlanes 64` on every lane (src1 the bytes, src2 the matrix quadword);
  -- the setter zeroes bits 511:len; `dst` is NOT read. No flag, no MXCSR, no alignment rule.
  | .gfaff len dst src1 src2 imm =>
      let a := s.getZmm src1
      let b := s.getZmm src2
      (s.setZmmEvex len dst (zlanesTo len fun i => vlanes 64 (gfAffineLane imm) (zlane a i) (zlane b i))).setRip nr
  | .gfaffm len dst src1 ea imm =>
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => vlanes 64 (gfAffineLane imm) (zlane a i) (zlane b i))).setRip nr
  -- ⭐ Z3-C11c (D538): the conflict over len/32 dwords of the WHOLE source (no `zlanes`: it crosses lanes), the count
  -- `vlanes1 32` on every lane; the setter zeroes bits 511:len; `dst` is NOT read. No flag, no MXCSR, no alignment rule.
  | .pconflict len dst src =>
      (s.setZmmEvex len dst (conflictVec (len.bits / 32) (s.getZmm src))).setRip nr
  | .pconflictm len dst ea =>
      (s.setZmmEvex len dst (conflictVec (len.bits / 32) (s.readEvex len (ea.addr s nr)))).setRip nr
  | .plzcnt len dst src =>
      let a := s.getZmm src
      (s.setZmmEvex len dst (zlanesTo len fun i => vlanes1 32 lzcnt32 (zlane a i))).setRip nr
  | .plzcntm len dst ea =>
      let a := s.readEvex len (ea.addr s nr)
      (s.setZmmEvex len dst (zlanesTo len fun i => vlanes1 32 lzcnt32 (zlane a i))).setRip nr
  -- ⭐ Z3-C9 (D540): the alignment over len/64 quadwords of the WHOLE concatenation (no `zlanes`: it crosses lanes), src1
  -- the HIGH half and src2 (or memory) the LOW, the shift `imm mod k`; the setter zeroes bits 511:len; `dst` is NOT read.
  -- No flag, no MXCSR, no alignment rule.
  | .palignq len dst src1 src2 imm =>
      (s.setZmmEvex len dst
        (alignqVec (len.bits / 64) (imm.toNat % (len.bits / 64)) (s.getZmm src1) (s.getZmm src2))).setRip nr
  | .palignqm len dst src1 ea imm =>
      (s.setZmmEvex len dst
        (alignqVec (len.bits / 64) (imm.toNat % (len.bits / 64)) (s.getZmm src1) (s.readEvex len (ea.addr s nr)))).setRip nr
  -- ⭐ Z3-C10a (D542): VRNDSCALEPD at scale 0, VROUNDPD's lane on every quadword of the length (the direction by
  -- `roundMode`, PE dropped by `roundFlags` under imm8[3]); the flags enter `withSimd` (its DAZ/FTZ refusal and #XM);
  -- the setter zeroes bits 511:len; `dst` is NOT read. ⭐ D596: at a nonzero scale by `rndscaleLane`, and VRNDSCALEPS at every scale.
  | .prndscale len dst src imm =>
      if imm.toNat / 16 = 0 then
        let r := rndscaleVec (len.bits / 64) (roundMode imm s.mxcsr) (s.getZmm src)
        s.withSimd (roundFlags imm r.2) fun s => (s.setZmmEvex len dst r.1).setRip nr
      else
        let v := s.getZmm src
        let r := elemVec 64 (len.bits / 64) fun j => rndscaleLane true (imm.toNat / 16) (roundMode imm s.mxcsr) (elemAt 64 v j)
        s.withSimd (roundFlags imm r.2) fun s => (s.setZmmEvex len dst r.1).setRip nr
  | .prndscalem len dst ea imm =>
      if imm.toNat / 16 = 0 then
        let r := rndscaleVec (len.bits / 64) (roundMode imm s.mxcsr) (s.readEvex len (ea.addr s nr))
        s.withSimd (roundFlags imm r.2) fun s => (s.setZmmEvex len dst r.1).setRip nr
      else
        let v := s.readEvex len (ea.addr s nr)
        let r := elemVec 64 (len.bits / 64) fun j => rndscaleLane true (imm.toNat / 16) (roundMode imm s.mxcsr) (elemAt 64 v j)
        s.withSimd (roundFlags imm r.2) fun s => (s.setZmmEvex len dst r.1).setRip nr
  | .prndscaleps len dst src imm =>
      let v := s.getZmm src
      let r := elemVec 32 (len.bits / 32) fun j => rndscaleLane false (imm.toNat / 16) (roundMode imm s.mxcsr) (elemAt 32 v j)
      s.withSimd (roundFlags imm r.2) fun s => (s.setZmmEvex len dst r.1).setRip nr
  | .prndscalepsm len dst ea imm =>
      let v := s.readEvex len (ea.addr s nr)
      let r := elemVec 32 (len.bits / 32) fun j => rndscaleLane false (imm.toNat / 16) (roundMode imm s.mxcsr) (elemAt 32 v j)
      s.withSimd (roundFlags imm r.2) fun s => (s.setZmmEvex len dst r.1).setRip nr
  -- ⭐ D596: what VRNDSCALE takes off, and VRANGE; the flags enter `withSimd` (its DAZ/FTZ refusal and #XM); the setter zeroes bits 511:len; `dst` is NOT read.
  | .preduce dbl len dst src imm =>
      let w := if dbl then 64 else 32
      let v := s.getZmm src
      let r := elemVec w (len.bits / w) fun j => reduceLane dbl (imm.toNat / 16) (roundMode imm s.mxcsr) (elemAt w v j)
      s.withSimd (roundFlags imm r.2) fun s => (s.setZmmEvex len dst r.1).setRip nr
  | .preducem dbl len dst ea imm =>
      let w := if dbl then 64 else 32
      let v := s.readEvex len (ea.addr s nr)
      let r := elemVec w (len.bits / w) fun j => reduceLane dbl (imm.toNat / 16) (roundMode imm s.mxcsr) (elemAt w v j)
      s.withSimd (roundFlags imm r.2) fun s => (s.setZmmEvex len dst r.1).setRip nr
  | .prange dbl len dst src1 src2 imm =>
      let w := if dbl then 64 else 32
      let a := s.getZmm src1
      let b := s.getZmm src2
      let r := elemVec w (len.bits / w) fun j => rangeLane dbl imm (elemAt w a j) (elemAt w b j)
      s.withSimd r.2 fun s => (s.setZmmEvex len dst r.1).setRip nr
  | .prangem dbl len dst src1 ea imm =>
      let w := if dbl then 64 else 32
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      let r := elemVec w (len.bits / w) fun j => rangeLane dbl imm (elemAt w a j) (elemAt w b j)
      s.withSimd r.2 fun s => (s.setZmmEvex len dst r.1).setRip nr
  -- ⭐ D597: scaling by a power of two, under MXCSR.RC; the flags enter `withSimd`; the setter zeroes bits 511:len; `dst` is NOT read.
  | .pscalef dbl len dst src1 src2 =>
      let w := if dbl then 64 else 32
      let a := s.getZmm src1
      let b := s.getZmm src2
      let r := elemVec w (len.bits / w) fun j => scalefLane dbl (mxcsrRC s.mxcsr) (elemAt w a j) (elemAt w b j)
      s.withSimd r.2 fun s => (s.setZmmEvex len dst r.1).setRip nr
  | .pscalefm dbl len dst src1 ea =>
      let w := if dbl then 64 else 32
      let a := s.getZmm src1
      let b := s.readEvex len (ea.addr s nr)
      let r := elemVec w (len.bits / w) fun j => scalefLane dbl (mxcsrRC s.mxcsr) (elemAt w a j) (elemAt w b j)
      s.withSimd r.2 fun s => (s.setZmmEvex len dst r.1).setRip nr
  -- ⭐ Z2-8 (D584): the exponent of every element, exact (MXCSR.RC is not read); the flags enter `withSimd` (its DAZ/FTZ
  -- refusal and #XM); the setter zeroes bits 511:len; `dst` is NOT read. No alignment rule.
  | .pgetexp dbl len dst src =>
      let r := getexpVec dbl (len.bits / (if dbl then 64 else 32)) (s.getZmm src)
      s.withSimd r.2 fun s => (s.setZmmEvex len dst r.1).setRip nr
  | .pgetexpm dbl len dst ea =>
      let r := getexpVec dbl (len.bits / (if dbl then 64 else 32)) (s.readEvex len (ea.addr s nr))
      s.withSimd r.2 fun s => (s.setZmmEvex len dst r.1).setRip nr
  -- ⭐ Z2-10 (D586): min and max by the VEX rows' lane, and the mantissa of every element, exact; the flags enter `withSimd` (its
  -- DAZ/FTZ refusal and #XM); the setter zeroes bits 511:len; `dst` is NOT read. No alignment rule.
  | .pminmax isMax dbl len dst src1 src2 =>
      let r := minmaxVec isMax dbl (len.bits / (if dbl then 64 else 32)) (s.getZmm src1) (s.getZmm src2)
      s.withSimd r.2 fun s => (s.setZmmEvex len dst r.1).setRip nr
  | .pminmaxm isMax dbl len dst src1 ea =>
      let r := minmaxVec isMax dbl (len.bits / (if dbl then 64 else 32)) (s.getZmm src1) (s.readEvex len (ea.addr s nr))
      s.withSimd r.2 fun s => (s.setZmmEvex len dst r.1).setRip nr
  | .pgetmant dbl len dst src imm =>
      let r := getmantVec dbl imm (len.bits / (if dbl then 64 else 32)) (s.getZmm src)
      s.withSimd r.2 fun s => (s.setZmmEvex len dst r.1).setRip nr
  | .pgetmantm dbl len dst ea imm =>
      let r := getmantVec dbl imm (len.bits / (if dbl then 64 else 32)) (s.readEvex len (ea.addr s nr))
      s.withSimd r.2 fun s => (s.setZmmEvex len dst r.1).setRip nr
  -- ⭐ Z3-C10b (D543): VRCP14PD/PS and VRSQRT14PD/PS on the T-bound tier: every lane of the length through `lane14`
  -- (EXACT special cases, the canonical value for a CLAIMED source); a lane in a HALTED region (a denormal source above
  -- the very-small row, VRCP14's underflow region) halts the step. No flag moves (`withSimd 0` keeps its DAZ/FTZ
  -- refusal, D432); the setter zeroes bits 511:len; `dst` is NOT read.
  | .pbound14 rsq dbl len dst src =>
      match X86.Bound14.bound14Vec rsq dbl (len.bits / (if dbl then 64 else 32)) (s.getZmm src).toNat with
      | some r => s.withSimd 0 fun s => (s.setZmmEvex len dst (BitVec.ofNat 512 r)).setRip nr
      | none => s.halt (.unimplemented
          "vrcp14/vrsqrt14 of a denormal source or in VRCP14's underflow region: not modelled (D543 §2)")
  -- ⭐ Z2-7 (D581): a gather or scatter exists only under an opmask: EVEX.aaa = 0 is #UD (set CC reads it on each name).
  -- Their meaning is `stepEvexMask`'s.
  | .gather .. | .scatter .. =>
      s.halt (.illegalOperands "an EVEX gather or scatter with no opmask, EVEX.aaa = 0 (#UD)")

/-- ⭐⭐ Z4-B (D556): the broadcast source. ONE element of `w` bits at `a` (32 or 64: EVEX's m32bcst and m64bcst),
replicated across all 512 bits. A width that is neither reads as zero; `stepEvexBcst` never passes one (`EvexOp.elem`'s
broadcast column holds 32 and 64 only, which `scripts/check_evex_elem.py` reads). -/
def bcastEvexView (s : Cpu) (w : Nat) (a : BitVec 64) : BitVec 512 :=
  if w = 32 then (BitVec.replicate 16 ((s.readMem .d a).setWidth 32)).setWidth 512
  else if w = 64 then (BitVec.replicate 8 (s.readMem .q a)).setWidth 512
  else 0

/-- Z4-B (D556): the address of a form's one memory operand, read off `EvexOp.operands` (never a second list). -/
def EvexOp.memEa? (e : EvexOp) : Option Ea :=
  match e.operands with
  | [.mem ea] => some ea
  | _ => none

/-- Z2-2 (D569): `KBin`'s operation on two 64-bit k values (the caller truncates to the width). `andn` is (NOT a) AND b,
with `a` the first source (SDM KANDNW); `add` truncated to n bits is the sum mod 2^n. -/
def kbinApply : KBin → BitVec 64 → BitVec 64 → BitVec 64
  | .and, a, b => a &&& b
  | .andn, a, b => ~~~a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .xnor, a, b => ~~~(a ^^^ b)
  | .add, a, b => a + b

/-- ⭐⭐ Z2-1 (D567) — `step` over `KOp`, THE OPMASK FORMS: the moves (SDM Vol. 2A KMOVW/KMOVB/KMOVQ/KMOVD) and, since Z2-2
(D569), the logic, the shifts, the unpacks and the flag tests. A k destination takes
the source's low `sz` bits zero-extended to 64 (`Value.trunc`). A GPR destination is written at 32 bits for b/w/d, which
clears bits 63:32 (`setReg .d`), and at 64 for q. A GPR source is read at its low `sz` bits. A store writes `sz`/8
bytes. Refereed by silicon alone (sets BU and BV): x86isa implements no K entry (D566 §2). -/
def stepKOp (k : KOp) (s : Cpu) (nr : BitVec 64) : Cpu :=
  match k with
  | .mov sz dst src => (s.setK dst (Value.trunc sz (s.getK src))).setRip nr
  | .ld sz dst ea => (s.setK dst (Value.trunc sz (s.readMem sz (ea.addr s nr)))).setRip nr
  | .st sz ea src => (s.writeMem sz (ea.addr s nr) (Value.trunc sz (s.getK src))).setRip nr
  | .fromGpr sz dst src => (s.setK dst (Value.trunc sz (s.getReg .q src))).setRip nr
  | .toGpr sz dst src =>
      let v := Value.trunc sz (s.getK src)
      (match sz with
       | .q => s.setReg .q dst v
       | _ => s.setReg .d dst v).setRip nr
  -- Z2-2 (D569): the logic and flags. Every k result is truncated to `sz` (dst[63:n] := 0); the shifts zero at count ≥ n.
  | .bin f sz dst src1 src2 => (s.setK dst (Value.trunc sz (kbinApply f (s.getK src1) (s.getK src2)))).setRip nr
  | .not sz dst src => (s.setK dst (Value.trunc sz (~~~(s.getK src)))).setRip nr
  | .shl sz dst src imm =>
      (s.setK dst (if imm.toNat ≤ sz.bits - 1 then Value.trunc sz (s.getK src <<< imm.toNat) else 0)).setRip nr
  | .shr sz dst src imm =>
      (s.setK dst (if imm.toNat ≤ sz.bits - 1 then Value.trunc sz (s.getK src) >>> imm.toNat else 0)).setRip nr
  | .unpck u dst src1 src2 =>
      (s.setK dst ((Value.trunc u.half (s.getK src1) <<< u.half.bits) ||| Value.trunc u.half (s.getK src2))).setRip nr
  | .ortest sz src1 src2 =>
      let t := Value.trunc sz (s.getK src1 ||| s.getK src2)
      (s.setFlags (ptestFlags (t == 0) (t == sz.mask) s.flags)).setRip nr
  | .test sz src1 src2 =>
      (s.setFlags (ptestFlags (Value.trunc sz (s.getK src1 &&& s.getK src2) == 0)
        (Value.trunc sz (~~~(s.getK src1) &&& s.getK src2) == 0) s.flags)).setRip nr

/-- ⭐⭐⭐ Z4-B (D556) — `step` over `Op.evexb`, THE BROADCAST FORMS. The form is stepped by `stepEvex`, unchanged, on a
VIEW of memory in which the 64 bytes at the source address hold the broadcast element replicated (`bcastEvexView`). The
arm reads its source through its own reader (`readEvex` at the length it asks for: `len`, or `len/2` for a widening
conversion), so every element it reads is the one element at `a`. The view is then dropped: the result's memory is the
input's, because a broadcast form is a load (the SDM gives no `{1toN}` to a store, and `check_evex_elem.py` reads on the
model that no row with a broadcast width writes memory).

WHY A VIEW AND NOT A READER PARAMETER: `stepEvex` is unfolded by 22 proofs in `X86/Theorems.lean` and by every EVEX
anchor's kernel check. A view leaves all of them untouched (no proof changes, no existing unit's kernel cost moves).

WHAT IT RELIES ON: memory is total (`Mem`, no fault), so reading the view where the instruction reads one element cannot
add a fault the processor would not take; and the address is computed from registers the view does not change.
⛔ A row with no broadcast width, or a form with no memory source, is #UD (EVEX.b on a memory form that does not
broadcast is reserved). -/
def stepEvexBcst (e : EvexOp) (s : Cpu) (nr : BitVec 64) : Cpu :=
  match e.elem.bcast, e.memEa? with
  | some w, some ea =>
      let a := ea.addr s nr
      { stepEvex e (s.writeEvex .l512 a (bcastEvexView s w a)) nr with mem := s.mem }
  | _, _ => s.halt (.illegalOperands s!"{e.mnemonic}: EVEX.b on a form with no broadcast or no memory source (#UD)")

/-- ⭐ Z4-R (D557): the forms that take EMBEDDED ROUNDING, `{er}`: A8's REGISTER arms at EVEX.512 whose SDM form lists
`{er}`. All four arithmetic ops, VSCALEF (D597), all 36 FMA3 kinds, and the conversions `dq2ps`,
`ps2dq` and `pd2ps`. `tps2dq`, `tpd2dq` and `ps2pd` take `{sae}` only (Z4-S) and `dq2pd` neither. A third source reads
this: `hwprobe/mk_evexer_anchors.py` asks clang's assembler for `{rn-sae}` on every A8 register kind at every length,
and `Tests/AnchorsEvexEr.lean`'s `d557_erOk_is_clangs` states its answer by `decide`. -/
def EvexOp.erOk : EvexOp → Bool
  | .parith _ _ .l512 _ _ _ => true
  | .pscalef _ .l512 _ _ _ => true
  | .fma _ _ _ .l512 _ _ _ => true
  | .cvtpk .dq2ps .l512 _ _ | .cvtpk .ps2dq .l512 _ _ | .cvtpk .pd2ps .l512 _ _ => true
  | _ => false

/-- Z4-R (D557): the MXCSR an `{er}` form runs under. RC (bits 14:13) is `rc`, the six exception masks (bits 12:7) are
set, and every other bit is kept: DAZ and FTZ, which `withSimd` still refuses, and the sticky flags. -/
def mxcsrErView (mx : BitVec 32) (rc : BitVec 2) : BitVec 32 :=
  ((mx &&& ~~~0x6000#32) ||| (rc.setWidth 32 <<< 13)) ||| 0x1F80#32

/-- ⭐⭐⭐ Z4-R (D557) — `step` over `Op.evexr`, THE EMBEDDED-ROUNDING FORMS. The form is stepped by `stepEvex`, unchanged,
on a VIEW of MXCSR (`mxcsrErView`): its rounding control is the instruction's, and every exception is masked. The view is
then dropped: the result's MXCSR is the input's, so no sticky flag is written (SAE). The SDM's "suppress all exceptions"
is "as if every exception were masked, with the flags not updated", and with every mask set `withSimd`'s #XM branch cannot
be taken.

WHY A VIEW: `stepEvex` is unfolded by 22 proofs in `X86/Theorems.lean` and by every EVEX anchor's kernel check, and an RC
parameter would have changed all of them. WHAT IT RELIES ON, read at the tree: every A8 arm reads RC only through
`mxcsrRC s.mxcsr` and writes MXCSR only through `withSimd`; DAZ and FTZ are kept in the view, so a flush mode still
refuses; an A8 register form writes no memory. ⛔ A form that takes no embedded rounding (`EvexOp.erOk`) is #UD. -/
def stepEvexRnd (rc : BitVec 2) (e : EvexOp) (s : Cpu) (nr : BitVec 64) : Cpu :=
  if e.erOk then { stepEvex e { s with mxcsr := mxcsrErView s.mxcsr rc } nr with mxcsr := s.mxcsr }
  else s.halt (.illegalOperands s!"{e.mnemonic}: EVEX.b on a register form that takes no embedded rounding (#UD)")

/-- ⭐ Z2-8 (D584): the forms that take `{sae}` ALONE: a register form at EVEX.512 whose SDM form lists `{sae}` and no `{er}`.
VGETEXPPS/PD; the conversions `ps2pd`, `tps2dq` and `tpd2dq`; and VRNDSCALEPD.
A third source reads this: `hwprobe/mk_evexsae_anchors.py` asks clang's assembler for `{sae}` on every MXCSR register arm at every
length, and `Tests/AnchorsEvexSae.lean`'s `d584_saeOk_is_clangs` states its answer by `decide`. ⭐ Z2-10 (D586): and VMINPS/PD, VMAXPS/PD
and VGETMANTPS/PD, whose certificate is `Tests/AnchorsEvexMm.lean`'s `d586_saeOk_is_clangs`. ⭐ D596: and VRNDSCALEPS, VREDUCEPS/PD and VRANGEPS/PD, every `{sae}` form of
which set CN runs (clang assembles each; `Tests/AnchorsEvexRs.lean`). -/
def EvexOp.saeOk : EvexOp → Bool
  | .pgetexp _ .l512 _ _ => true
  | .prndscaleps .l512 _ _ _ | .preduce _ .l512 _ _ _ | .prange _ .l512 _ _ _ _ => true
  | .pminmax _ _ .l512 _ _ _ | .pgetmant _ .l512 _ _ _ => true
  | .cvtpk .ps2pd .l512 _ _ | .cvtpk .tps2dq .l512 _ _ | .cvtpk .tpd2dq .l512 _ _ => true
  | .prndscale .l512 _ _ _ => true
  | _ => false

/-- Z2-8 (D584): the MXCSR a `{sae}` form runs under: the six exception masks (bits 12:7) set and every other bit kept, RC among
them, which is the one difference from `mxcsrErView`. -/
def mxcsrSaeView (mx : BitVec 32) : BitVec 32 := mx ||| 0x1F80#32

/-- ⭐⭐ Z2-8 (D584) — `step` over `Op.evexs`, THE `{sae}` FORMS, by D557's method: the form is stepped by `stepEvex`, unchanged, on
a VIEW of MXCSR (`mxcsrSaeView`), and the input's MXCSR is restored, so no sticky flag is written; with every mask set `withSimd`'s
#XM branch cannot be taken. DAZ and FTZ are kept in the view, so a flush mode still refuses. ⛔ A form that takes no `{sae}`
(`EvexOp.saeOk`) is #UD. -/
def stepEvexSae (e : EvexOp) (s : Cpu) (nr : BitVec 64) : Cpu :=
  if e.saeOk then { stepEvex e { s with mxcsr := mxcsrSaeView s.mxcsr } nr with mxcsr := s.mxcsr }
  else s.halt (.illegalOperands s!"{e.mnemonic}: EVEX.b on a register form that takes no suppress-all-exceptions (#UD)")

/-- ⭐ Z2-3a (D571): the bits an opmask selects. Bit j of the result is bit (j / w) of `m` for j below `n * w`, and 0
above: element i (`w` bits) is all ones where bit i of `m` is set. -/
def elemMask (w n : Nat) (m : BitVec 64) : BitVec 512 :=
  (List.range n).foldl
    (fun acc i => if m.getLsbD i then acc ||| ((BitVec.allOnes 512 >>> (512 - w)) <<< (i * w)) else acc) 0

/-- ⭐⭐ Z2-3a (D571): THE OPMASK SELECT. Element i (`w` bits) of the low `len` bits is `new`'s where bit i of `m` is set,
and otherwise `old`'s (merge-masking) or zero (`z`, zero-masking). Bits of `m` at or above len/w are not read. Above
bit len−1 the value is `old`'s or zero, and the caller's `setZmmEvex len` drops it: that write keeps bits len−1:0 and
zeroes 511:len, as every EVEX write does (`DEST[MAXVL-1:VL] ← 0`). -/
def maskSelect (w : Nat) (len : EvexLen) (m : BitVec 64) (z : Bool) (old new : BitVec 512) : BitVec 512 :=
  let M := elemMask w (len.bits / w) m
  (new &&& M) ||| (if z then 0 else old &&& ~~~M)

/-- ⭐ Z2-4a (D573): element `j` (`w` bits) of a 512-bit value, as a natural number. -/
def kcElem (w j : Nat) (v : BitVec 512) : Nat := (v >>> (j * w)).toNat % 2 ^ w

/-- ⭐ Z2-4a (D573): the predicate on two `w`-bit elements, read unsigned (`u`) or signed. The signed order is the unsigned
order of each element with its top bit flipped (`bias`). `gt` (VPCMPGT) is signed whatever `u` says, and `stepKCmp` refuses it with `u`. -/
def cmpPredHolds (p : CmpPred) (u : Bool) (w a b : Nat) : Bool :=
  let bias := fun (x : Nat) => (x + 2 ^ (w - 1)) % 2 ^ w
  let x := if u then a else bias a
  let y := if u then b else bias b
  match p with
  | .eq => a == b | .lt => decide (x < y) | .le => decide (x ≤ y) | .fls => false | .neq => a != b
  | .nlt => !decide (x < y) | .nle => !decide (x ≤ y) | .tru => true | .gt => decide (bias b < bias a)

/-- ⭐ Z2-4a (D573): the bits of a result into a mask. Bit j, for j < n, is `f j` ANDed with bit j of the write mask `m`;
every bit at and above n is zero (SDM `DEST[MAX_KL-1:KL] ← 0`). -/
def kcmpBits (n : Nat) (m : BitVec 64) (f : Nat → Bool) : BitVec 64 :=
  (List.range n).foldl (fun acc j => if f j && m.getLsbD j then acc ||| (1#64 <<< j) else acc) 0

/-- ⭐⭐ Z2-9 (D585): VCMPPS/PD INTO A MASK over the first `n` elements (n = len / width). Bit j is the truth of the VEX rows' lane
(`cmpLane`, D436, whose mask is all ones or zero: its bit 0 is read) on element j of the two sources; every bit at and above n
is zero; the flags are the OR over EVERY element. -/
def fcmpMask (dbl : Bool) (p : BitVec 5) (n : Nat) (a b : BitVec 512) : BitVec 64 × BitVec 32 :=
  let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
  let w := if dbl then 64 else 32
  (List.range n).foldl (fun (acc : BitVec 64 × BitVec 32) j =>
    let q := cmpLane f w p ((a >>> (w * j)).setWidth 64) ((b >>> (w * j)).setWidth 64)
    (if q.1.getLsbD 0 then acc.1 ||| (1#64 <<< j) else acc.1, acc.2 ||| q.2)) (0#64, 0#32)

/-- ⭐ Z2-11 (D588): VPSHUFBITQMB's value over the first `n` bits (n = len / 8): bit j is the bit of `a`'s quadword j / 8 that the low
six bits of `b`'s byte j name, ANDed with bit j of the write mask `m` (SDM Vol. 2C, `SRC1.qword[i].bit[SRC2.qword[i].byte[j] & 0x3F]`). -/
def shufBitMask (n : Nat) (m : BitVec 64) (a b : BitVec 512) : BitVec 64 :=
  kcmpBits n m fun j => a.getLsbD (64 * (j / 8) + kcElem 8 j b % 64)

/-- ⭐ Z2-11 (D588): VFPCLASS on one element `x` (binary64 for `dbl`, else binary32, as a natural number): is it in a class `imm` names?
The SDM's `CheckFPClass` (Vol. 2C): QNaN (bit 0), +0 (1), −0 (2), +∞ (3), −∞ (4), denormal (5), negative finite (6), SNaN (7). Under
`daz` (MXCSR.DAZ) a denormal is the zero of its sign. -/
def fpClassHolds (dbl daz : Bool) (imm : BitVec 8) (x : Nat) : Bool :=
  let mb := if dbl then 52 else 23
  let eb := if dbl then 11 else 8
  let ex := x / 2 ^ mb % 2 ^ eb
  let man := x % 2 ^ mb
  let neg := x / 2 ^ (mb + eb) % 2 == 1
  let ones := ex == 2 ^ eb - 1
  let zeros := ex == 0
  let mz := man == 0 || (zeros && daz)
  let quiet := decide (2 ^ (mb - 1) ≤ man)
  (imm.getLsbD 0 && (ones && !mz && quiet)) || (imm.getLsbD 1 && (!neg && zeros && mz)) ||
  (imm.getLsbD 2 && (neg && zeros && mz)) || (imm.getLsbD 3 && (!neg && ones && mz)) ||
  (imm.getLsbD 4 && (neg && ones && mz)) || (imm.getLsbD 5 && (zeros && !mz)) ||
  (imm.getLsbD 6 && (neg && !ones && !(zeros && mz))) || (imm.getLsbD 7 && (ones && !mz && !quiet))

/-- ⭐⭐⭐ Z2-4a (D573) — `step` over `Op.kcmp`, THE RESULTS INTO A MASK. The write mask is k0's all ones when `wm` is k0
(EVEX.aaa = 0 is unmasked), else `wm`'s value; all 64 bits of `dst` are written. `pmov2m` under a write mask halts #UD:
the form takes none, as `stepEvexMask` halts for a form whose mask column is `none`. ⛔ `pcmp .gt` read unsigned is refused (D628):
VPCMPGT is signed alone, and the unsigned greater-than is `nle`. Refereed by silicon alone (set BX, and
set CE for the FP compares): x86isa implements no EVEX form (D481 §1).

⭐ Z2-9 (D585), THE FP COMPARES (`fcmp`, `fcmpm`): the flags enter `withSimd`, so a flush mode still refuses and an unmasked
exception halts (#XM). Under `{sae}` the flags handed to it are 0: the same mask, MXCSR unchanged, no #XM. ⛔ A WRITE MASK HALTS,
named: the flags must then come from the selected elements only (row 286), which no silicon row here reads. ⛔ `{sae}` at a length
below EVEX.512 names no encoding (EVEX.b on a register form makes the length 512, D584 §5) and is refused, as `EvexOp.saeOk` does.

⭐ Z2-11 (D588), THE BIT SHUFFLE AND THE FP CLASSES (`pshufbitqmb`, `fpclass` and their memory forms; set CG). Neither raises a flag, so a write
mask is the plain AND. VFPCLASS does NOT enter `withSimd`: it has no exception to raise, and the one flush bit it obeys, MXCSR.DAZ, is
part of its rule and was read on silicon, so it answers where an arithmetic form halts. MXCSR.FTZ does not touch it. -/
def stepKCmp (wm : KReg) (c : KCmp) (s : Cpu) (nr : BitVec 64) : Cpu :=
  let m : BitVec 64 := if wm = .k0 then BitVec.allOnes 64 else s.getK wm
  let go (ew : Size) (len : EvexLen) (dst : KReg) (f : Nat → Nat → Nat → Bool) (a b : BitVec 512) : Cpu :=
    (s.setK dst (kcmpBits (len.bits / ew.bits) m fun j => f ew.bits (kcElem ew.bits j a) (kcElem ew.bits j b))).setRip nr
  match c with
  | .pcmp p u ew len dst src1 src2 =>
      if p = .gt ∧ u = true then s.halt (.illegalOperands s!"{c.mnemonic}: VPCMPGT is signed alone, so this names no instruction")
      else go ew len dst (fun wb x y => cmpPredHolds p u wb x y) (s.getZmm src1) (s.getZmm src2)
  | .pcmpm p u ew len dst src1 ea =>
      if p = .gt ∧ u = true then s.halt (.illegalOperands s!"{c.mnemonic}: VPCMPGT is signed alone, so this names no instruction")
      else go ew len dst (fun wb x y => cmpPredHolds p u wb x y) (s.getZmm src1) (s.readEvex len (ea.addr s nr))
  | .ptestm n ew len dst src1 src2 =>
      go ew len dst (fun _ x y => (x &&& y != 0) != n) (s.getZmm src1) (s.getZmm src2)
  | .ptestmm n ew len dst src1 ea =>
      go ew len dst (fun _ x y => (x &&& y != 0) != n) (s.getZmm src1) (s.readEvex len (ea.addr s nr))
  | .pmov2m ew len dst src =>
      if wm = .k0 then go ew len dst (fun wb x _ => decide (2 ^ (wb - 1) ≤ x)) (s.getZmm src) 0
      else s.halt (.illegalOperands s!"{c.mnemonic}: an opmask on a form that takes none (#UD)")
  | .fcmp dbl p sae len dst src1 src2 =>
      if wm = .k0 then
        if sae && len != .l512 then
          s.halt (.illegalOperands s!"{c.mnemonic}: suppress-all-exceptions below EVEX.512 names no encoding")
        else
          let r := fcmpMask dbl p (len.bits / (if dbl then 64 else 32)) (s.getZmm src1) (s.getZmm src2)
          s.withSimd (if sae then 0 else r.2) fun s => (s.setK dst r.1).setRip nr
      else s.halt (.unimplemented s!"{c.mnemonic} under a write mask: its flags are the selected elements', not modelled (D585 §1)")
  | .fcmpm dbl p len dst src1 ea =>
      if wm = .k0 then
        let r := fcmpMask dbl p (len.bits / (if dbl then 64 else 32)) (s.getZmm src1) (s.readEvex len (ea.addr s nr))
        s.withSimd r.2 fun s => (s.setK dst r.1).setRip nr
      else s.halt (.unimplemented s!"{c.mnemonic} under a write mask: its flags are the selected elements', not modelled (D585 §1)")
  | .pshufbitqmb len dst src1 src2 => (s.setK dst (shufBitMask (len.bits / 8) m (s.getZmm src1) (s.getZmm src2))).setRip nr
  | .pshufbitqmbm len dst src1 ea =>
      (s.setK dst (shufBitMask (len.bits / 8) m (s.getZmm src1) (s.readEvex len (ea.addr s nr)))).setRip nr
  | .fpclass dbl imm len dst src =>
      go (if dbl then .q else .d) len dst (fun _ x _ => fpClassHolds dbl (s.mxcsr.getLsbD 6) imm x) (s.getZmm src) 0
  | .fpclassm dbl imm len dst ea =>
      go (if dbl then .q else .d) len dst (fun _ x _ => fpClassHolds dbl (s.mxcsr.getLsbD 6) imm x) (s.readEvex len (ea.addr s nr)) 0

/-- ⭐ Z2-5a (D574): VPBROADCASTM*'s value: the low `f` bits of `m`, zero-extended, in each of `n` elements of `w` bits. -/
def bcstmBits (w f n : Nat) (m : BitVec 64) : BitVec 512 :=
  let e := BitVec.ofNat 512 (m.toNat % 2 ^ f)
  (List.range n).foldl (fun acc j => acc ||| (e <<< (j * w))) 0

/-- ⭐ Z2-13 (D593): the compression's value over `n` elements of `w` bits. The SDM's loop: `acc.2` elements are packed so far, and element j, where bit
j of `m` is set, goes on top of them. Above the packed ones are `old`'s elements at their own places, or zero (`z`). Bits of `m` at and above n are not read. -/
def compressBits (w n : Nat) (m : BitVec 64) (z : Bool) (old src : BitVec 512) : BitVec 512 :=
  let r := (List.range n).foldl (fun (acc : BitVec 512 × Nat) j =>
    if m.getLsbD j then (acc.1 ||| (BitVec.ofNat 512 (kcElem w j src) <<< (w * acc.2)), acc.2 + 1) else acc) (0, 0)
  r.1 ||| (if z then 0 else (old >>> (w * r.2)) <<< (w * r.2))

/-- ⭐⭐⭐ Z2-5a (D574) — `step` over `Op.ksel`, A BLEND SELECTED BY A MASK AND A MASK INTO A VECTOR. Every write is through
`setZmmEvex len`, so bits 511:len of the destination are zero (`DEST[MAXVL-1:VL] ← 0`).
- **The blend** is `maskSelect` with SRC1 as the old value and SRC2 as the new one, at the kind's element width: the
  SDM's `IF k1[j] OR *no writemask* THEN DEST[j] ← SRC2[j] ELSE IF *merging-masking* THEN DEST[j] ← SRC1[j] ELSE
  DEST[j] ← 0`. The mask is all ones when `wm` is k0 (EVEX.aaa = 0: no write mask, so the blend copies SRC2), else `wm`'s
  value. ⛔ #UD: `z` with `wm` = k0, by decode trust (XED refuses the encoding: `XED_ERROR_BAD_EVEX_Z_NO_MASKING`, "EVEX.Z!=0
  when EVEX.aaa==0"; clang cannot assemble it, so no silicon row reads it).
- **VPMOVM2*** is `elemMask` over `src` (element j all ones where bit j is set), and **VPBROADCASTM*** is `bcstmBits`.
  ⛔ #UD: a write mask or `z` on either, as `stepKCmp` halts `pmov2m` (the forms take none).
- **The compressions** (Z2-13, D593) are `compressBits` over `src`, `dst`'s value before the step kept above the packed elements; the same two mask
  cases as a blend's, `z` with k0 halted by the same decode trust. No flag, no MXCSR bit.
Refereed by silicon alone (set BY; the compressions by set CK): x86isa implements no EVEX form (D481 §1). -/
def stepKSel (wm : KReg) (z : Bool) (c : KSel) (s : Cpu) (nr : BitVec 64) : Cpu :=
  let blend (k : BlendM) (len : EvexLen) (dst : ZReg) (a b : BitVec 512) : Cpu :=
    if wm = .k0 ∧ z = true then
      s.halt (.illegalOperands s!"{c.mnemonic}: EVEX.z with EVEX.aaa = 0 is not an encoding (#UD, XED BAD_EVEX_Z_NO_MASKING)")
    else
      let m : BitVec 64 := if wm = .k0 then BitVec.allOnes 64 else s.getK wm
      (s.setZmmEvex len dst (maskSelect k.ew.bits len m z a b)).setRip nr
  let unmasked (len : EvexLen) (dst : ZReg) (v : BitVec 512) : Cpu :=
    if wm = .k0 ∧ z = false then (s.setZmmEvex len dst v).setRip nr
    else s.halt (.illegalOperands s!"{c.mnemonic}: an opmask on a form that takes none (#UD)")
  match c with
  | .blendm k len dst src1 src2 => blend k len dst (s.getZmm src1) (s.getZmm src2)
  | .blendmm k len dst src1 ea => blend k len dst (s.getZmm src1) (s.readEvex len (ea.addr s nr))
  | .pmovm2 ew len dst src => unmasked len dst (elemMask ew.bits (len.bits / ew.bits) (s.getK src))
  | .pbcstm q len dst src =>
      unmasked len dst (bcstmBits (if q then 64 else 32) (if q then 8 else 16) (len.bits / if q then 64 else 32)
        (s.getK src))
  | .compress k len dst src =>
      if wm = .k0 ∧ z = true then
        s.halt (.illegalOperands s!"{c.mnemonic}: EVEX.z with EVEX.aaa = 0 is not an encoding (#UD, XED BAD_EVEX_Z_NO_MASKING)")
      else
        let m : BitVec 64 := if wm = .k0 then BitVec.allOnes 64 else s.getK wm
        (s.setZmmEvex len dst (compressBits k.bits (len.bits / k.bits) m z (s.getZmm dst) (s.getZmm src))).setRip nr

/-- Z2-13 (D592): the broadcast element's width and address, for the forms that take `{1toN}` and are modelled: an integer compare or test of a
doubleword or quadword element with a memory source. -/
def KCmp.bcst? : KCmp → Option (Nat × Ea)
  | .pcmpm _ _ ew _ _ _ ea | .ptestmm _ ew _ _ _ ea =>
      match ew with
      | .d => some (32, ea)
      | .q => some (64, ea)
      | _ => none
  | _ => none

/-- Z2-13 (D592): the same for a select: a doubleword or quadword blend with a memory source. -/
def KSel.bcst? : KSel → Option (Nat × Ea)
  | .blendmm k _ _ _ ea =>
      match k.ew with
      | .d => some (32, ea)
      | .q => some (64, ea)
      | _ => none
  | _ => none

/-- Z2-13 (D592): why a compare with EVEX.b on a memory form is not stepped: `{1toN}` on an FP compare or class test is an encoding this model does not
have; on every other form left out, EVEX.b is reserved. -/
def KCmp.bcstHalt (c : KCmp) : MsErr :=
  match c with
  | .fcmpm .. | .fpclassm .. => .unimplemented s!"{c.mnemonic} with an embedded broadcast: not modelled (D592 §2)"
  | _ => .illegalOperands s!"{c.mnemonic}: EVEX.b on a form with no broadcast or no memory source (#UD)"

/-- ⭐⭐⭐ Z2-13 (D592) — `step` over `Op.kbcst`, A BROADCAST IN A RESULT INTO A MASK OR IN A SELECT. `stepEvexBcst`'s way (D556): the form is stepped by
`stepKCmp` or `stepKSel`, unchanged and under its own write mask, on a VIEW of memory in which the 64 bytes at the address hold the one element
replicated (`bcastEvexView`); the view is then dropped, because neither step writes memory.

WHAT IT RELIES ON: memory is total (`Mem`, no fault), so the view's 64 bytes add no fault to the element's 4 or 8; and the address is computed from
registers the view does not change. Refereed by silicon alone (set CJ: every mnemonic it steps, with and without a write mask). -/
def stepKBcst (f : KBcst) (s : Cpu) (nr : BitVec 64) : Cpu :=
  let view (w : Nat) (ea : Ea) : Cpu := s.writeEvex .l512 (ea.addr s nr) (bcastEvexView s w (ea.addr s nr))
  match f with
  | .cmp wm c =>
      match c.bcst? with
      | some (w, ea) => { stepKCmp wm c (view w ea) nr with mem := s.mem }
      | none => s.halt c.bcstHalt
  | .sel wm z c =>
      match c.bcst? with
      | some (w, ea) => { stepKSel wm z c (view w ea) nr with mem := s.mem }
      | none => s.halt (.illegalOperands s!"{c.mnemonic}: EVEX.b on a form with no broadcast or no memory source (#UD)")

/-- ⭐ Z2-7 (D581): how many elements a gather or scatter has: the vector length over the WIDER of its index and data widths. -/
def vsibCount (idxQ dataQ : Bool) (len : EvexLen) : Nat := len.bits / (if idxQ || dataQ then 64 else 32)

/-- ⭐ Z2-7 (D581): element `j`'s address: base + sign_extend(index_j) × scale + disp, mod 2^64 (SDM Vol. 2A, "Vector SIB"). -/
def ZVEa.addr (a : ZVEa) (idxQ : Bool) (s : Cpu) (j : Nat) : BitVec 64 :=
  let ix : BitVec 64 :=
    if idxQ then ((s.getZmm a.index) >>> (64 * j)).setWidth 64
    else (((s.getZmm a.index) >>> (32 * j)).setWidth 32).signExtend 64
  s.getReg .q a.base + ix * a.scale.toVal + a.disp

/-- ⭐⭐⭐ Z2-7 (D581) — ONE EVEX GATHER under opmask `k` (SDM Vol. 2C VPGATHERDD/DQ, VPGATHERQD/QQ, VGATHERDPS/DPD, VGATHERQPS/QPD).
Element j < n (`vsibCount`) is the 4 or 8 bytes at its address where bit j of `k` is set, and the destination's own old
element where it is clear; every bit at and above n × the data width is zero, whatever `k` holds; then all 64 bits of `k`
are zero. An unselected element's address is never formed, so it cannot be read. No flag, no MXCSR bit, no alignment
rule, no memory written.
⛔ #UD: `{z}`, and a destination that is the index register, whatever `k` holds. Refereed by silicon alone (set CC): x86isa
implements no EVEX form (D481 §1).
⛔ NOT SAID: a page fault midway. The processor completes the lower elements, clears their bits of `k` and delivers the
fault; restarted, it ends in this function's state (set CC's RESUME rows). Memory is total here, so there is no midway. -/
def stepEvexGather (k : KReg) (z idxQ dataQ : Bool) (len : EvexLen) (dst : ZReg) (a : ZVEa) (s : Cpu) (nr : BitVec 64) : Cpu :=
  if z then s.halt (.illegalOperands "an EVEX gather with zeroing-masking (#UD)")
  else if dst = a.index then s.halt (.illegalOperands "an EVEX gather whose destination is its index register (#UD)")
  else
    let w := if dataQ then 64 else 32
    let m := s.getK k
    let old := s.getZmm dst
    let elem (j : Nat) : BitVec 64 :=
      if m.getLsbD j then s.readMem (if dataQ then .q else .d) (a.addr idxQ s j)
      else ((old >>> (w * j)).setWidth w).setWidth 64
    let v := (List.range (vsibCount idxQ dataQ len)).foldl (fun acc j => acc ||| ((elem j).setWidth 512 <<< (w * j))) (0 : BitVec 512)
    ((s.setZmmEvex len dst v).setK k 0).setRip nr

/-- ⭐⭐⭐ Z2-7 (D581) — ONE SCATTER under opmask `k` (SDM Vol. 2C VPSCATTERDD/DQ/QD/QQ, VSCATTERDPS/DPD/QPS/QPD). For j from 0 up to
n − 1, where bit j of `k` is set, data element j of `src` is written to the 4 or 8 bytes at its address, so where two
overlap the HIGHER element's bytes remain (the SDM orders overlapping writes from the lowest element). Then all 64 bits
of `k` are zero. Every address and element is read from the input state. No vector register, flag or MXCSR bit moves,
and no alignment rule applies. A source that is the index register is allowed (set CC reads it).
⛔ #UD: `{z}`. Refereed by silicon alone (set CC). ⛔ NOT SAID: a page fault midway, as `stepEvexGather`. -/
def stepEvexScatter (k : KReg) (z idxQ dataQ : Bool) (len : EvexLen) (a : ZVEa) (src : ZReg) (s : Cpu) (nr : BitVec 64) : Cpu :=
  if z then s.halt (.illegalOperands "a scatter with zeroing-masking (#UD)")
  else
    let w := if dataQ then 64 else 32
    let t := (List.range (vsibCount idxQ dataQ len)).foldl (fun t j =>
      if (s.getK k).getLsbD j then
        t.writeMem (if dataQ then .q else .d) (a.addr idxQ s j) (((s.getZmm src) >>> (w * j)).setWidth 64)
      else t) s
    (t.setK k 0).setRip nr

/-- Z2-3b (D579 §7): the same move with no alignment rule. `vmovntdq` has none, and takes no opmask. -/
def EvexMovKind.unaligned : EvexMovKind → EvexMovKind
  | .dqa32 => .dqu32 | .dqa64 => .dqu64 | .aps => .ups
  | k => k

/-- ⭐⭐ Z2-3b (D579 §7): THE ALIGNMENT RULE UNDER AN OPMASK. An aligned move whose mask selects NO element of its length
accesses no memory, so there is no address to misalign: it is its unaligned twin. One selected element, at any position,
keeps the rule. Bits of `m` at or above len/w select nothing. Every other form is itself.
⚠️ The rule first written was the opposite (#GP whatever the mask holds), and no vector or anchor said otherwise: set CA
refuted it on three processors, Intel and AMD, and its HIMIS and LASTMIS rows tell this rule from its neighbours. -/
def EvexOp.maskAlign (w : Nat) (m : BitVec 64) (e : EvexOp) : EvexOp :=
  let selectsNone (len : EvexLen) : Bool := elemMask w (len.bits / w) m == 0
  match e with
  | .load k len dst ea => if selectsNone len then .load k.unaligned len dst ea else e
  | .store k len ea src => if selectsNone len then .store k.unaligned len ea src else e
  | _ => e

/-- Z2-13 (D594): the packed operations of which +0 op +0 is exact, so raises nothing, in both formats and under every rounding mode
(`X86.Z33.zeros_are_silent`). Division is not one of them: 0 / 0 is an invalid operation. -/
def VArithOp.silentOnZeros : VArithOp → Bool
  | .add | .sub | .mul => true
  | .div => false

/-- ⭐⭐ Z2-13 (D594): VADD, VSUB or VMUL (PS or PD) UNDER A WRITE MASK `m`, on the sources' values `a` and `b`. Both are ANDed with the element mask first
(`elemMask`, which `maskSelect` uses), so a masked-off element computes +0 op +0 and raises nothing: the flags the lanes OR are the selected elements',
and an unmasked exception halts (#XM) for a selected element only. Then `maskSelect` against the destination's old value. The rounding control is
MXCSR's, and DAZ and FTZ refuse, as in `stepEvex`'s own arm. Refereed by silicon alone (set CL). -/
def stepEvexFpMask (op : VArithOp) (dbl : Bool) (len : EvexLen) (dst : ZReg) (a b : BitVec 512) (z : Bool) (m : BitVec 64) (s : Cpu)
    (nr : BitVec 64) : Cpu :=
  let w := if dbl then 64 else 32
  let M := elemMask w (len.bits / w) m
  let p := evexLanesFl (len.bits / 128) fun i => vparithAll op dbl (mxcsrRC s.mxcsr) (zlane (a &&& M) i) (zlane (b &&& M) i)
  s.withSimd p.2 fun s => (s.setZmmEvex len dst (maskSelect w len m z (s.getZmm dst) p.1)).setRip nr

/-- ⭐⭐⭐ Z2-3a (D571) — `step` over `Op.evexk`, THE MASKED FORMS. The form is stepped by `stepEvex`, unchanged (an aligned
move that selects nothing as its unaligned twin, `EvexOp.maskAlign`, D579 §7); then its
destination register (`EvexOp.dstZ?`, at the length its write uses) is rewritten by `maskSelect` against the register's
value BEFORE the step, at the form's mask width (`EvexOp.elem`, Z4-0), under `k`.

WHY A SELECT AFTER THE STEP: `stepEvex` is unfolded by the proofs in `X86/Theorems.lean` and by every EVEX anchor's
kernel check, so a mask parameter would change all of them (D556's and D557's reason). WHAT IT RELIES ON: memory is
total (`Mem`, no fault), so a masked-off element's load adds no fault (D556's assumption, unchanged); and each arm that
`dstZ?` names makes exactly ONE vector-register write, to that register at that length (`scripts/check_evex_mask.py`
reads this off every arm, D1), so every value the arm reads, its destination's included, comes from the input state,
and `old` is the SDM's DEST before the instruction.
⛔ #UD: a form that takes no opmask (`elem.mask = none`), and `k0` (EVEX.aaa = 0 means unmasked, so it is not an
encoding of a masked form). ⭐ Z2-13 (D594): add, subtract and multiply, PS and PD, are `stepEvexFpMask`'s. ⛔ NOT MODELLED, named: every other MXCSR
arm (`EvexOp.mxcsr`: a masked-off element must raise nothing and set no flag, which a select after `withSimd` cannot undo; Z2-3c) and a form with no vector-register
destination other than a move's store (the extracts and the narrowing moves to memory: no masked one is in the corpus).

⭐⭐⭐ Z2-3b (D579) — A MASKED STORE (`EvexOp.store` under an opmask, merge only). The move is stepped the same way, so an
aligned kind is #GP at a misaligned address exactly when an element is selected. Then the len/8 bytes at its address are
written again as `maskSelect` of the bytes there BEFORE the step (`old`) and the source register
(`new`): element i is the register's where bit i of the opmask is set, and memory's own where it is clear. It relies on
the store arm making exactly ONE memory write, `writeEvex len` of `src` at `ea.addr s nr` (`scripts/check_evex_mask.py`,
D4). ⛔ #UD: `{z}`, which the SDM gives no memory destination. ⛔ NOT SAID: the processor suppresses the page fault of a
masked-off element; memory is total here, so there is none to suppress (silicon reads it, set CA's guard rows).

⭐⭐⭐ Z2-7 (D581) — THE GATHERS AND SCATTERS are branches of their own (`stepEvexGather`, `stepEvexScatter`): the opmask is an
OUTPUT as well as an input, and each element has its own address, so neither is a select after a step. -/
def stepEvexMask (k : KReg) (z : Bool) (e : EvexOp) (s : Cpu) (nr : BitVec 64) : Cpu :=
  match e.elem.mask, k with
  | none, _ => s.halt (.illegalOperands s!"{e.mnemonic}: an opmask on a form that takes none (#UD)")
  | some _, .k0 => s.halt (.illegalOperands s!"{e.mnemonic}: EVEX.aaa = 0 is unmasked, so k0 is not a mask (#UD)")
  | some w, _ =>
      if e.mxcsr then
        let no := s.halt (.unimplemented s!"{e.mnemonic}: this MXCSR form under an opmask is not modelled (D571; D594 models vadd/vsub/vmul only)")
        match e with
        | .parith op dbl len dst a b =>
            if op.silentOnZeros then stepEvexFpMask op dbl len dst (s.getZmm a) (s.getZmm b) z (s.getK k) s nr else no
        | .parithm op dbl len dst a ea =>
            if op.silentOnZeros then stepEvexFpMask op dbl len dst (s.getZmm a) (s.readEvex len (ea.addr s nr)) z (s.getK k) s nr else no
        | _ => no
      else match e.dstZ? with
        | none => match e with
          | .store _ len ea src =>
              if z then
                s.halt (.illegalOperands s!"{e.mnemonic}: zeroing-masking on a memory destination (#UD)")
              else
                let a := ea.addr s nr
                let s' := stepEvex (e.maskAlign w (s.getK k)) s nr
                if s'.ms.isSome then s'
                else s'.writeEvex len a (maskSelect w len (s.getK k) false (s.readEvex len a) (s.getZmm src))
          | .gather _ idxQ dataQ len dst a => stepEvexGather k z idxQ dataQ len dst a s nr
          | .scatter _ idxQ dataQ len a src => stepEvexScatter k z idxQ dataQ len a src s nr
          | _ =>
              s.halt (.unimplemented s!"{e.mnemonic}: an opmask on a form with no vector-register destination is not modelled (D579)")
        | some (len, r) =>
            let s' := stepEvex (e.maskAlign w (s.getK k)) s nr
            if s'.ms.isSome then s'
            else s'.setZmmEvex len r (maskSelect w len (s.getK k) z (s.getZmm r) (s'.getZmm r))

/-- Z2-12 (D589): the step of a form under a modifier alone: the three steps that exist, unchanged. -/
def stepEvexMod : EvexMod → EvexOp → Cpu → BitVec 64 → Cpu
  | .bcst => stepEvexBcst
  | .er rc => stepEvexRnd rc
  | .sae => stepEvexSae

/-- Z2-12 (D589): does the form still write its own flags under this modifier? Rounding and `{sae}` suppress them all. -/
def EvexMod.keepsFlags : EvexMod → Bool
  | .bcst => true
  | .er _ | .sae => false

/-- ⭐ Z2-12 (D589 §7): what a merge keeps of the destination's old value. A NARROWING conversion's result is len/2 bits and every bit above it is zero, masked
or not (SDM VCVTPD2PS, VCVTTPD2DQ: `DEST[MAXVL-1:VL/2] ← 0`), so only the low half of its old value can stay; of every other form with a vector destination
(`dstZ?`) the result fills the length its write uses. `stepEvex`'s arm writes `len` bits with the upper half zero, so `dstZ?` alone does not say this: the first
kernel pass over set CH's rows refuted the model at both such mnemonics. ⛔ Every form is named and there is no default (D628): a new form does not compile
until somebody says what its merge keeps. -/
def EvexOp.keptOld (e : EvexOp) (len : EvexLen) (old : BitVec 512) : BitVec 512 :=
  match e with
  | .cvtpk k .. | .cvtpkm k .. => if k.narrows then (old.setWidth (len.bits / 2)).setWidth 512 else old
  | .mov .. | .load .. | .store .. | .logic .. | .logicm .. | .ins32x4 .. | .ins32x4m .. | .ext32x4 .. | .ext32x4m .. | .bcast32x4 .. | .bin ..
  | .binm .. | .shifti .. | .shiftim .. | .shiftx .. | .shiftxm .. | .shiftv .. | .shiftdq .. | .shiftdqm .. | .bcast .. | .bcastm .. | .bcastg ..
  | .lane1 .. | .lane1m .. | .lane2 .. | .lane2m .. | .permi .. | .permim .. | .permv .. | .permvm .. | .pmovx .. | .pmovxm .. | .parith ..
  | .parithm .. | .fma .. | .fmam .. | .movg .. | .movgld .. | .movgst .. | .loadq .. | .storeq .. | .extr .. | .insr .. | .ins128 .. | .ins128m ..
  | .ext128 .. | .ext128m .. | .bcast128 .. | .ins256 .. | .ins256m .. | .ext256 .. | .ext256m .. | .bcast256 .. | .shuf128 .. | .shuf128m ..
  | .dp .. | .dpm .. | .permbw .. | .permbwm .. | .perm2 .. | .perm2m .. | .ternlog .. | .ternlogm .. | .shd .. | .shdm .. | .pmovdn .. | .pmovdnm ..
  | .shiftvw .. | .prot .. | .protm .. | .mullq .. | .mullqm .. | .mshift .. | .mshiftm .. | .gfaff .. | .gfaffm .. | .pconflict .. | .pconflictm ..
  | .plzcnt .. | .plzcntm .. | .palignq .. | .palignqm .. | .prndscale .. | .prndscalem .. | .prndscaleps .. | .prndscalepsm .. | .preduce ..
  | .preducem .. | .prange .. | .prangem .. | .pscalef .. | .pscalefm .. | .pgetexp .. | .pgetexpm .. | .pminmax .. | .pminmaxm .. | .pgetmant ..
  | .pgetmantm .. | .pbound14 .. | .gather .. | .scatter .. => old

/-- ⭐⭐⭐ Z2-12 (D589) — `step` over `Op.evexkm`, A MODIFIER UNDER A WRITE MASK. The form is stepped under its modifier (`stepEvexMod`), then element i
of the destination is that result's where bit i of `k` is set, and otherwise the old one (merge, `EvexOp.keptOld`) or zero (`z`): `stepEvexMask`'s select, at
the same table width. Refereed by silicon alone (set CH, every mnemonic the three unmasked modifier tables credit, merge and zero).

WHY THE SELECT IS ENOUGH HERE: a masked-off element must raise nothing. Under `.er` and `.sae` no element raises anything, so there is no flag to
undo; a broadcast form that raises no flag has none either. ⛔ A BROADCAST FORM THAT DOES RAISE FLAGS HALTS, named: they would have to come from the
selected elements only (Z2-3c's question, D571). ⛔ #UD as `stepEvexMask`: a form that takes no mask, or k0. A form that does not take the modifier is
refused by the modifier's own step, and that halt is the result. -/
def stepEvexMaskMod (k : KReg) (z : Bool) (md : EvexMod) (e : EvexOp) (s : Cpu) (nr : BitVec 64) : Cpu :=
  match e.elem.mask, k with
  | none, _ => s.halt (.illegalOperands s!"{e.mnemonic}: an opmask on a form that takes none (#UD)")
  | some _, .k0 => s.halt (.illegalOperands s!"{e.mnemonic}: EVEX.aaa = 0 is unmasked, so k0 is not a mask (#UD)")
  | some w, _ =>
      if md.keepsFlags && e.mxcsr then
        s.halt (.unimplemented s!"{e.mnemonic}: a broadcast MXCSR form under an opmask is not modelled (Z2-3c, D589)")
      else match e.dstZ? with
        | none => s.halt (.unimplemented s!"{e.mnemonic}: a modifier and an opmask on a form with no vector-register destination (D589)")
        | some (len, r) =>
            let s' := stepEvexMod md e s nr
            if s'.ms.isSome then s'
            else s'.setZmmEvex len r (maskSelect w len (s.getK k) z (e.keptOld len (s.getZmm r)) (s'.getZmm r))

/-- ⭐⭐ V5 (D343) — `step` over the nested VEX forms (`Op.vex`): V3's and V4's arms, VERBATIM,
moved out of `step`'s match and nothing else.  `nr` is `step`'s next-instruction address and the
lock guard has already run in `step`, so no arm here re-checks it.

⭐ `@[simp]`, so `simp [step]` sees through the nesting exactly as it saw the arms in place: every
theorem about a VEX form keeps its proof, and only its statement gains the `.vex` wrap. -/
@[simp] def stepVex (v : VexOp) (s : Cpu) (nr : BitVec 64) : Cpu :=
  match v with
  -- ⭐⭐⭐ V3 (D341) — THE VEX.128 REGISTER TWINS.  Each computes exactly the legacy
  -- form's 128-bit value and writes it through `setXmmVex128`, which zeroes bits
  -- 255:128 of the destination's YMM register (SDM Vol. 1 §14.1.2).  That setter is
  -- the whole difference from the legacy arm, by construction.
  -- ⭐ D421: a store-only kind has no register form (`VMovKind.storeOnly`), at either length.
  | .vexmov k dst src =>
      if k.storeOnly || k.loadOnly then s.halt (.illegalOperands s!"v{k.mnemonic} has no register form")
      else (s.setXmmVex128 dst (s.getXmm src)).setRip nr
  | .vexddup dst src =>
      let lo := ((s.getXmm src).setWidth 64).setWidth 128
      (s.setXmmVex128 dst ((lo <<< 64) ||| lo)).setRip nr
  -- ⭐ D437 F4: the float kinds (VMIN/VMAX) enter `withSimd` with `vbinFlags` of SRC1 and SRC2, as the legacy `vbin`
  -- does (D432 §12); every other kind raises nothing and is written exactly as before.
  | .vexbin k dst src1 src =>
      if k.vexTaken || k.vexSilTaken then
        if k.isMinMax then
          s.withSimd (vbinFlags k (s.getXmm src1) (s.getXmm src)) fun s =>
            (s.setXmmVex128 dst (vbinApply k (s.getXmm src1) (s.getXmm src))).setRip nr
        else (s.setXmmVex128 dst (vbinApply k (s.getXmm src1) (s.getXmm src))).setRip nr
      else s.halt (.unimplemented s!"v{k.mnemonic}: a VEX twin not taken (D339)")
  -- ⭐⭐ V4 (D342) — the VEX.128 memory twin: `vexbin`'s value with the m128 at `ea` as the
  -- second source, and NO alignment check (VEX Exception Type 4; `vbinm` keeps the legacy #GP).
  | .vexbinm k dst src1 ea =>
      if k.vexMemTaken || k.vexSilMemTaken then
        let a := ea.addr s nr
        (s.setXmmVex128 dst (vbinApply k (s.getXmm src1) (s.readMem128 a))).setRip nr
      else s.halt (.unimplemented s!"v{k.mnemonic} m128: a VEX memory twin not taken (D342)")
  -- ⭐⭐ V4 (D342) — AES-NI, VPCLMULQDQ and the VEX shuffles.  x86isa refuses all nine;
  -- `hwprobe/` referees them.  The legacy AES form writes through `setXmm` (bits 255:128
  -- PRESERVED); every VEX form through `setXmmVex128` (ZEROED).  None writes a flag.
  | .vexaes k dst src1 src =>
      (s.setXmmVex128 dst (aesRound k.last (s.getXmm src1) (s.getXmm src))).setRip nr
  | .vexclmul dst src1 src imm =>
      (s.setXmmVex128 dst (pclmulApply (s.getXmm src1) (s.getXmm src) imm)).setRip nr
  -- ⭐ D446 — VPCLMULQDQ at VEX.256: the VEX.128 product on each lane, one imm8, both halves written.
  | .vexclmul256 dst src1 src imm =>
      (s.setYmm dst (pclmulApply (s.getXmm src1) (s.getXmm src) imm)
                    (pclmulApply (s.getYmmHi src1) (s.getYmmHi src) imm)).setRip nr
  | .vexshufb dst src1 src =>
      (s.setXmmVex128 dst (vshufbApply (s.getXmm src1) (s.getXmm src))).setRip nr
  | .vexalignr dst src1 src imm =>
      (s.setXmmVex128 dst (valignrApply (s.getXmm src1) (s.getXmm src) imm)).setRip nr
  | .vexshiftdq left dst src cnt =>
      (s.setXmmVex128 dst (vshiftdqApply left (s.getXmm src) cnt.toNat)).setRip nr
  -- ⭐ D430 — the VEX.256 byte shifts: the VEX.128 function on each lane, one count.
  | .vexshiftdq256 left dst src cnt =>
      (s.setYmm dst (vshiftdqApply left (s.getXmm src) cnt.toNat)
                    (vshiftdqApply left (s.getYmmHi src) cnt.toNat)).setRip nr
  -- ⭐⭐ D369 — VZEROUPPER: every upper half to zero, the low halves and everything else kept. Z1-0 (D481): at MAXVL = 512
  -- "upper" is bits 511:128 of ZMM0-15, so `zhi` is cleared too; ZMM16-31 are not touched (SDM Vol. 2C VZEROUPPER).
  | .vexzeroupper =>
      ({ s with xmm := { s.xmm with hi := {}, zhi := {} } }).setRip nr
  -- ⭐ D437 F3 — VZEROALL: all 256 bits of every YMM register to zero, everything else kept. Z1-0 (D481): bits MAXVL−1:0 of
  -- ZMM0-15 are zeroed and ZMM16-31 are KEPT (SDM Vol. 2C VZEROALL), so `zext` survives the reset.
  | .vzeroall =>
      ({ s with xmm := { zext := s.xmm.zext } }).setRip nr
  -- ⭐⭐ D437 F6 (A) — VHADDPS: `vhaddpsAll` with SRC1 for the legacy destination; VEX.256 per 128-bit half, LANE-OR over both.
  | .vexhaddps dst src1 src =>
      let p := vhaddpsAll (mxcsrRC s.mxcsr) (s.getXmm src1) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexhaddps256 dst src1 src =>
      let rc := mxcsrRC s.mxcsr
      let plo := vhaddpsAll rc (s.getXmm src1) (s.getXmm src)
      let phi := vhaddpsAll rc (s.getYmmHi src1) (s.getYmmHi src)
      s.withSimd (plo.2 ||| phi.2) fun s => (s.setYmm dst plo.1 phi.1).setRip nr
  -- ⭐ D437 F7 — VMOVHLPS / VMOVLHPS: `vmovhlApply`, YMM 255:128 zeroed.
  | .vexmovhl d dst src1 src2 =>
      (s.setXmmVex128 dst (vmovhlApply d (s.getXmm src1) (s.getXmm src2))).setRip nr
  -- ⭐ D437 F9 — VPTEST: PTEST's flags over 128 bits, or over both halves at VEX.256; no register written.
  | .vexptest dst src =>
      let d := s.getXmm dst
      let x := s.getXmm src
      (s.setFlags (ptestFlags ((x &&& d) == 0) ((x &&& ~~~d) == 0) s.flags)).setRip nr
  | .vexptest256 dst src =>
      let d := s.getXmm dst
      let x := s.getXmm src
      let dh := s.getYmmHi dst
      let xh := s.getYmmHi src
      (s.setFlags (ptestFlags ((x &&& d) == 0 && (xh &&& dh) == 0)
                              ((x &&& ~~~d) == 0 && (xh &&& ~~~dh) == 0) s.flags)).setRip nr
  -- ⭐ D437 F11 — the variable dword shifts: `vshiftvApply`, VEX.128 zeroing 255:128, VEX.256 per half.
  | .vexshiftv op dst src1 cnt =>
      (s.setXmmVex128 dst (vshiftvApply op (s.getXmm src1) (s.getXmm cnt))).setRip nr
  | .vexshiftv256 op dst src1 cnt =>
      (s.setYmm dst (vshiftvApply op (s.getXmm src1) (s.getXmm cnt))
                    (vshiftvApply op (s.getYmmHi src1) (s.getYmmHi cnt))).setRip nr
  -- ⭐⭐ D438 F2 — THE GATHERS, through `gatherStep`; `fp` chooses only the spelling.
  | .vgather _ idxQ dataQ dst mask a => gatherStep false idxQ dataQ dst mask a s nr
  | .vgather256 _ idxQ dataQ dst mask a => gatherStep true idxQ dataQ dst mask a s nr
  -- ⭐⭐ D441 (b2) — VROUNDSS/SD (SRC1's upper bits, YMM 255:128 zeroed) and VROUNDPS/PD at VEX.256 (each half, flags LANE-OR).
  | .vexrounds dbl imm dst src1 src =>
      let p := roundScalar dbl (roundMode imm s.mxcsr) (s.getXmm src1) (s.getXmm src)
      s.withSimd (roundFlags imm p.2) fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexround256 dbl imm dst src =>
      let mode := roundMode imm s.mxcsr
      let lo := roundPacked dbl mode (s.getXmm src)
      let hi := roundPacked dbl mode (s.getYmmHi src)
      s.withSimd (roundFlags imm (lo.2 ||| hi.2)) fun s => (s.setYmm dst lo.1 hi.1).setRip nr
  -- ⭐⭐ D441 (b3) — VMPSADBW (VEX.256's high lane at imm8[5:3]), VPHMINPOSUW, VPERMILPD imm8.
  | .vexmpsadbw imm dst src1 src =>
      (s.setXmmVex128 dst (mpsadbwLane (imm.toNat % 8) (s.getXmm src1) (s.getXmm src))).setRip nr
  | .vexmpsadbw256 imm dst src1 src =>
      (s.setYmm dst (mpsadbwLane (imm.toNat % 8) (s.getXmm src1) (s.getXmm src))
                    (mpsadbwLane (imm.toNat / 8 % 8) (s.getYmmHi src1) (s.getYmmHi src))).setRip nr
  | .vexphminposuw dst src => (s.setXmmVex128 dst (phminposuwRule (s.getXmm src))).setRip nr
  | .vexpermilpdi imm dst src => (s.setXmmVex128 dst (permilpdImm imm (s.getXmm src))).setRip nr
  -- ⭐⭐ D449 (b3b) — VRCPPS / VRSQRTPS, T-BOUND: every binary32 lane through the lane function (`Bound.boundPacked`);
  -- VEX.128 zeroes YMM 255:128, VEX.256 computes both halves. No flag and no MXCSR bit moves.
  | .vexrcp rsq dst src => (s.setXmmVex128 dst (Bound.boundPacked rsq (s.getXmm src))).setRip nr
  | .vexrcp256 rsq dst src =>
      (s.setYmm dst (Bound.boundPacked rsq (s.getXmm src)) (Bound.boundPacked rsq (s.getYmmHi src))).setRip nr
  -- ⭐⭐⭐ V6 (D344) — THE VEX.256 REGISTER TWINS.  Each lane is the VEX.128 twin's 128-bit
  -- function, applied to the low halves (`getXmm`) and to the high halves (`getYmmHi`)
  -- separately, and both are written through `setYmm`.  That the high lane uses the SAME
  -- function as the low one is the lane rule, by construction.
  | .vexmov256 k dst src =>
      if k.storeOnly || k.loadOnly then s.halt (.illegalOperands s!"v{k.mnemonic} has no register form")
      else (s.setYmm dst (s.getXmm src) (s.getYmmHi src)).setRip nr
  | .vexddup256 dst src =>
      let dup := fun (x : BitVec 128) => let lo := (x.setWidth 64).setWidth 128; (lo <<< 64) ||| lo
      (s.setYmm dst (dup (s.getXmm src)) (dup (s.getYmmHi src))).setRip nr
  -- ⭐ D437 F4: the float kinds' flags are the OR over BOTH halves (`vexparith256`'s rule).
  | .vexbin256 k dst src1 src =>
      if k.vexTaken || k.vexSilTaken then
        if k.isMinMax then
          s.withSimd (vbinFlags k (s.getXmm src1) (s.getXmm src) ||| vbinFlags k (s.getYmmHi src1) (s.getYmmHi src))
            fun s => (s.setYmm dst (vbinApply k (s.getXmm src1) (s.getXmm src))
                                   (vbinApply k (s.getYmmHi src1) (s.getYmmHi src))).setRip nr
        else
        (s.setYmm dst (vbinApply k (s.getXmm src1) (s.getXmm src))
                      (vbinApply k (s.getYmmHi src1) (s.getYmmHi src))).setRip nr
      else s.halt (.unimplemented s!"v{k.mnemonic} ymm: a VEX.256 twin not taken (D344)")
  -- ⭐⭐⭐ V7 (D345) — THE SILICON-REFEREED VEX TWINS.  Each VEX.128 arm is its legacy twin's 128-bit
  -- function with `src1` (VEX.vvvv) in the legacy destination's place, written through
  -- `setXmmVex128`; each VEX.256 arm applies that SAME function to the low and the high halves and
  -- writes through `setYmm`.  No arm here has arithmetic of its own (D345 prediction 3).
  -- ⭐ D428: widened by `VShufpKind`; the high lane reads `k.hiSel sel` (VSHUFPD's imm8[3:2]).
  | .vexshufp k dst src1 src sel =>
      (s.setXmmVex128 dst (vshufpApply k (s.getXmm src1) (s.getXmm src) sel)).setRip nr
  | .vexshufp256 k dst src1 src sel =>
      (s.setYmm dst (vshufpApply k (s.getXmm src1) (s.getXmm src) sel)
                    (vshufpApply k (s.getYmmHi src1) (s.getYmmHi src) (k.hiSel sel))).setRip nr
  -- ⭐ D423 — the `0F 70` group at VEX: the legacy function on `src`, VEX.128 zeroing 255:128, VEX.256 per lane with the
  -- same imm8.
  | .vexshuf k dst src sel =>
      (s.setXmmVex128 dst (vshufApply k (s.getXmm src) sel)).setRip nr
  | .vexshuf256 k dst src sel =>
      (s.setYmm dst (vshufApply k (s.getXmm src) sel) (vshufApply k (s.getYmmHi src) sel)).setRip nr
  -- ⭐ D428 — the memory forms: the 16 (32) bytes at `ea`, no alignment check.
  | .vexshufm k dst ea sel =>
      (s.setXmmVex128 dst (vshufApply k (s.readMem128 (ea.addr s nr)) sel)).setRip nr
  | .vexshufm256 k dst ea sel =>
      let a := ea.addr s nr
      (s.setYmm dst (vshufApply k (s.readMem128 a) sel) (vshufApply k (s.readMem128 (a + 16)) sel)).setRip nr
  -- ⭐ D428 — VPALIGNR ymm: each lane's own concatenation, one imm8.
  | .vexalignr256 dst src1 src imm =>
      (s.setYmm dst (valignrApply (s.getXmm src1) (s.getXmm src) imm)
                    (valignrApply (s.getYmmHi src1) (s.getYmmHi src) imm)).setRip nr
  -- ⭐ D424 — VPERMQ, the first ACROSS-lane arm: both source lanes go into ONE function and both result lanes come out.
  -- The memory form reads the 32 bytes at `a` as `vexbinm256` does (bytes 15:0 low, 31:16 high), no alignment check.
  -- ⭐ D437 F10: `fp` (VPERMPD) is the spelling only.
  | .vexpermq _ dst src sel =>
      let r := vpermqApply (s.getXmm src) (s.getYmmHi src) sel
      (s.setYmm dst r.1 r.2).setRip nr
  | .vexpermqm dst ea sel =>
      let a := ea.addr s nr
      let r := vpermqApply (s.readMem128 a) (s.readMem128 (a + 16)) sel
      (s.setYmm dst r.1 r.2).setRip nr
  -- ⭐ D431 — VPERMD / VPERMPS: across lanes, the indices in VEX.vvvv; the memory form reads 32 bytes, no alignment check.
  | .vexpermd _ dst idx src =>
      let r := vpermdApply (s.getXmm idx) (s.getYmmHi idx) (s.getXmm src) (s.getYmmHi src)
      (s.setYmm dst r.1 r.2).setRip nr
  | .vexpermdm _ dst idx ea =>
      let a := ea.addr s nr
      let r := vpermdApply (s.getXmm idx) (s.getYmmHi idx) (s.readMem128 a) (s.readMem128 (a + 16))
      (s.setYmm dst r.1 r.2).setRip nr
  -- ⭐ D424 — VPBLENDD / VPBLENDW: VEX.128 zeroing 255:128; VEX.256 per lane, the high lane at `k.hiSel sel`.
  | .vexblend k dst src1 src sel =>
      (s.setXmmVex128 dst (vblendApply k (s.getXmm src1) (s.getXmm src) sel)).setRip nr
  | .vexblend256 k dst src1 src sel =>
      (s.setYmm dst (vblendApply k (s.getXmm src1) (s.getXmm src) sel)
                    (vblendApply k (s.getYmmHi src1) (s.getYmmHi src) (k.hiSel sel))).setRip nr
  -- ⭐ D426 — VPERM2I128/F128: a lane select from both sources' four lanes; the memory form reads SRC2's 32 bytes as
  -- `vexbinm256` does (never 16, D426 wrong rule (e)), no alignment check.
  | .vexperm2 _ dst src1 src sel =>
      let r := vperm2Apply (s.getXmm src1) (s.getYmmHi src1) (s.getXmm src) (s.getYmmHi src) sel
      (s.setYmm dst r.1 r.2).setRip nr
  | .vexperm2m _ dst src1 ea sel =>
      let a := ea.addr s nr
      let r := vperm2Apply (s.getXmm src1) (s.getYmmHi src1) (s.readMem128 a) (s.readMem128 (a + 16)) sel
      (s.setYmm dst r.1 r.2).setRip nr
  -- ⭐ D427 — VPMOVZX/VPMOVSX: one 256-bit function of the source's low elements; VEX.128 keeps its low lane (bits
  -- 255:128 zeroed), VEX.256 both lanes. A memory form reads (elements × f) bits: 128·f/t at VEX.128, 256·f/t at VEX.256.
  | .vexpmovx sx k dst src =>
      (s.setXmmVex128 dst ((vpmovxApply sx k (s.getXmm src)).setWidth 128)).setRip nr
  | .vexpmovx256 sx k dst src =>
      let r := vpmovxApply sx k (s.getXmm src)
      (s.setYmm dst (r.setWidth 128) ((r >>> 128).setWidth 128)).setRip nr
  | .vexpmovxm sx k dst ea =>
      let r := vpmovxApply sx k (pmovxRead s (ea.addr s nr) (128 * k.fromBits / k.toBits))
      (s.setXmmVex128 dst (r.setWidth 128)).setRip nr
  | .vexpmovxm256 sx k dst ea =>
      let r := vpmovxApply sx k (pmovxRead s (ea.addr s nr) (256 * k.fromBits / k.toBits))
      (s.setYmm dst (r.setWidth 128) ((r >>> 128).setWidth 128)).setRip nr
  -- ⭐ D429 — the variable blends: the mask register's element top bits select; per lane at VEX.256.
  | .vexblendv k dst src1 src msk =>
      (s.setXmmVex128 dst (vblendvApply k (s.getXmm src1) (s.getXmm src) (s.getXmm msk))).setRip nr
  | .vexblendv256 k dst src1 src msk =>
      (s.setYmm dst (vblendvApply k (s.getXmm src1) (s.getXmm src) (s.getXmm msk))
                    (vblendvApply k (s.getYmmHi src1) (s.getYmmHi src) (s.getYmmHi msk))).setRip nr
  -- ⭐ D609 — the blends from memory: the same two functions, SRC2 the 16 or 32 bytes at `ea`, no alignment check.
  | .vexblendm k y dst src1 ea sel =>
      let a := ea.addr s nr
      let lo := vblendApply k (s.getXmm src1) (s.readMem128 a) sel
      if y then (s.setYmm dst lo (vblendApply k (s.getYmmHi src1) (s.readMem128 (a + 16)) (k.hiSel sel))).setRip nr
      else (s.setXmmVex128 dst lo).setRip nr
  | .vexblendvm k y dst src1 ea msk =>
      let a := ea.addr s nr
      let lo := vblendvApply k (s.getXmm src1) (s.readMem128 a) (s.getXmm msk)
      if y then (s.setYmm dst lo (vblendvApply k (s.getYmmHi src1) (s.readMem128 (a + 16)) (s.getYmmHi msk))).setRip nr
      else (s.setXmmVex128 dst lo).setRip nr
  -- ⚠️ ONE COUNT FOR BOTH LANES: the count register's low 64 bits, read from its XMM half even at
  -- VEX.256 (`getXmm cnt`, never `getYmmHi cnt`).
  | .vexshiftx op w dst src1 cnt =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands "there is no packed byte shift, and no psraq outside AVX-512")
      else
        let c := ((s.getXmm cnt).setWidth 64).toNat
        (s.setXmmVex128 dst (vshiftApply op w (s.getXmm src1) c)).setRip nr
  | .vexshiftx256 op w dst src1 cnt =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands "there is no packed byte shift, and no psraq outside AVX-512")
      else
        let c := ((s.getXmm cnt).setWidth 64).toNat
        (s.setYmm dst (vshiftApply op w (s.getXmm src1) c)
                      (vshiftApply op w (s.getYmmHi src1) c)).setRip nr
  | .vexshifti op w dst src cnt =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands "there is no packed byte shift, and no psraq outside AVX-512")
      else (s.setXmmVex128 dst (vshiftApply op w (s.getXmm src) cnt.toNat)).setRip nr
  | .vexshifti256 op w dst src cnt =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands "there is no packed byte shift, and no psraq outside AVX-512")
      else
        (s.setYmm dst (vshiftApply op w (s.getXmm src) cnt.toNat)
                      (vshiftApply op w (s.getYmmHi src) cnt.toNat)).setRip nr
  -- ⚠️ THE FLAGS ARE THE OR OVER BOTH LANES at VEX.256: `withSimd` sees `plo.2 ||| phi.2`, so a flag
  -- raised in the high lane alone is raised (D345 wrong rule (b) drops it).
  -- ⭐ D437 F5: `div` is TAKEN at the register forms (VDIVPS / VDIVPD, set AK2 on silicon): `vparithAll .div`, the
  -- landed legacy lanes. The memory forms keep their refusal below (no corpus shape, no row).
  | .vexparith op dbl dst src1 src =>
      let p := vparithAll op dbl (mxcsrRC s.mxcsr) (s.getXmm src1) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexparith256 op dbl dst src1 src =>
      let rc := mxcsrRC s.mxcsr
      let plo := vparithAll op dbl rc (s.getXmm src1) (s.getXmm src)
      let phi := vparithAll op dbl rc (s.getYmmHi src1) (s.getYmmHi src)
      s.withSimd (plo.2 ||| phi.2) fun s => (s.setYmm dst plo.1 phi.1).setRip nr
  -- The legacy `vmovmsk k` fold, per lane (`movmskLane`); at VEX.256 the high lane's bits land at `128 / laneBits`
  -- (31:16 for `.b`, 7:4 for `.ps`, 3:2 for `.pd`; D433 F2 (A)).  `.d`, as the legacy arm: the 32-bit write
  -- zero-extends to 64 (SDM Vol. 1 §3.4.1.1).  VEX.128 reads the low 128 bits only.
  | .vexmovmskb k dst src =>
      (s.setReg .d dst (movmskLane k (s.getXmm src))).setRip nr
  | .vexmovmskb256 k dst src =>
      (s.setReg .d dst (movmskLane k (s.getXmm src) ||| (movmskLane k (s.getYmmHi src) <<< (128 / k.laneBits)))).setRip nr
  -- ⭐⭐ V8c (D350) — the VEX.256 memory twin and VPBROADCASTD, silicon-refereed.  The memory twin is `vexbin256`'s
  -- per-lane rule with `readMem128` at `a` (the low lane) and at `a + 16` (the high lane); no alignment check.
  -- ⭐ D437 F4: VMINPS / VMINPD at m256 (`vexMinM256`), the flags the OR over both halves, as `vexbin256`.
  | .vexbinm256 k dst src1 ea =>
      if k.vexMemTaken || k.vexSilMemTaken then
        let a := ea.addr s nr
        (s.setYmm dst (vbinApply k (s.getXmm src1) (s.readMem128 a))
                      (vbinApply k (s.getYmmHi src1) (s.readMem128 (a + 16)))).setRip nr
      else if k.vexMinM256 then
        let a := ea.addr s nr
        let lo := s.readMem128 a
        let hi := s.readMem128 (a + 16)
        s.withSimd (vbinFlags k (s.getXmm src1) lo ||| vbinFlags k (s.getYmmHi src1) hi) fun s =>
          (s.setYmm dst (vbinApply k (s.getXmm src1) lo) (vbinApply k (s.getYmmHi src1) hi)).setRip nr
      else s.halt (.unimplemented s!"v{k.mnemonic} m256: a VEX.256 memory twin not taken (D350)")
  -- ⭐ D425: the element width is `sz` (V8c's VPBROADCASTD is `.d`); a memory source reads `sz.bytes` bytes.
  -- D430: `fp` (VBROADCASTSS/SD) is the spelling only; the bit function is the integer broadcast's.
  | .vexbcast _ sz dst src =>
      (s.setXmmVex128 dst (bcast sz ((s.getXmm src).setWidth 64))).setRip nr
  | .vexbcast256 _ sz dst src =>
      let b := bcast sz ((s.getXmm src).setWidth 64)
      (s.setYmm dst b b).setRip nr
  | .vexbcastm _ sz dst ea =>
      (s.setXmmVex128 dst (bcast sz (s.readMem sz (ea.addr s nr)))).setRip nr
  | .vexbcastm256 _ sz dst ea =>
      let b := bcast sz (s.readMem sz (ea.addr s nr))
      (s.setYmm dst b b).setRip nr
  -- ⭐ D425 — VBROADCASTI128/F128: the 16 bytes at `ea` into BOTH lanes (never 32 bytes, D425 wrong rule (e)).
  | .vexbcast128m _ dst ea =>
      let b := s.readMem128 (ea.addr s nr)
      (s.setYmm dst b b).setRip nr
  -- ⭐⭐⭐ V9b (D354) — THE MOVE MEMORY FORMS.  The value rule is the register twin's with memory on
  -- one side; the alignment rule is `vload`'s at the access's own width (`alignedVex`), checked on the
  -- linear address `Ea.addr` produces.  A VEX.256 access is two 128-bit accesses at `a` and `a + 16`,
  -- the composition `vexbinm256` already uses.
  | .vexddupm dst ea =>
      let lo := (s.readMem .q (ea.addr s nr)).setWidth 128
      (s.setXmmVex128 dst ((lo <<< 64) ||| lo)).setRip nr
  | .vexddupm256 dst ea =>
      let a := ea.addr s nr
      let dup := fun (q : BitVec 64) => let lo := q.setWidth 128; (lo <<< 64) ||| lo
      (s.setYmm dst (dup (s.readMem .q a)) (dup (s.readMem .q (a + 16)))).setRip nr
  | .vexload k dst ea =>
      if k.storeOnly then s.halt (.illegalOperands s!"v{k.mnemonic} has no load form") else
      let a := ea.addr s nr
      if k.aligned && !alignedVex false a then
        s.halt (.byDesign "an aligned VEX.128 move at an address that is not 16-byte aligned (#GP(0))")
      else (s.setXmmVex128 dst (s.readMem128 a)).setRip nr
  | .vexstore k ea src =>
      let a := ea.addr s nr
      if k.aligned && !alignedVex false a then
        s.halt (.byDesign "an aligned VEX.128 move at an address that is not 16-byte aligned (#GP(0))")
      -- ⭐ D428: a load-only kind has no store form (`VMovKind.loadOnly`; every such kind is unaligned).
      else if k.loadOnly then s.halt (.illegalOperands s!"v{k.mnemonic} has no store form")
      else (s.writeMem128 a (s.getXmm src)).setRip nr
  | .vexload256 k dst ea =>
      if k.storeOnly then s.halt (.illegalOperands s!"v{k.mnemonic} has no load form") else
      let a := ea.addr s nr
      if k.aligned && !alignedVex true a then
        s.halt (.byDesign "an aligned VEX.256 move at an address that is not 32-byte aligned (#GP(0))")
      else (s.setYmm dst (s.readMem128 a) (s.readMem128 (a + 16))).setRip nr
  | .vexstore256 k ea src =>
      let a := ea.addr s nr
      if k.aligned && !alignedVex true a then
        s.halt (.byDesign "an aligned VEX.256 move at an address that is not 32-byte aligned (#GP(0))")
      else if k.loadOnly then s.halt (.illegalOperands s!"v{k.mnemonic} has no store form")
      else ((s.writeMem128 a (s.getXmm src)).writeMem128 (a + 16) (s.getYmmHi src)).setRip nr
  -- ⭐⭐ V10 (D361) — the VEX memory twins of the silicon rows: each arm is its register twin's with ModRM.rm read from
  -- memory (`readMem128` at `a`, and at `a + 16` for a VEX.256 high lane), no alignment check.  No arithmetic of its own.
  | .vexshufbm dst src1 ea =>
      (s.setXmmVex128 dst (vshufbApply (s.getXmm src1) (s.readMem128 (ea.addr s nr)))).setRip nr
  | .vexalignrm dst src1 ea imm =>
      (s.setXmmVex128 dst (valignrApply (s.getXmm src1) (s.readMem128 (ea.addr s nr)) imm)).setRip nr
  | .vexparithm op dbl dst src1 ea =>
      if op == .div then s.halt (.unimplemented "vdivps/vdivpd m128: a VEX memory twin not taken (D361, D434)") else
      let p := vparithAll op dbl (mxcsrRC s.mxcsr) (s.getXmm src1) (s.readMem128 (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexparithm256 op dbl dst src1 ea =>
      if op == .div then s.halt (.unimplemented "vdivps/vdivpd m256: a VEX.256 memory twin not taken (D361, D434)") else
      let a := ea.addr s nr
      let rc := mxcsrRC s.mxcsr
      let plo := vparithAll op dbl rc (s.getXmm src1) (s.readMem128 a)
      let phi := vparithAll op dbl rc (s.getYmmHi src1) (s.readMem128 (a + 16))
      s.withSimd (plo.2 ||| phi.2) fun s => (s.setYmm dst plo.1 phi.1).setRip nr
  -- ⭐ D434 F2 (A): VADDSUBPS / VADDSUBPD, `vexparith`'s writes of `vaddsubAll` (VEX.128 zeroes YMM 255:128; VEX.256 is the
  -- same rule per 128-bit lane, the flags the OR over both, as `vexparith256`'s).
  | .vexaddsub dbl dst src1 src =>
      let p := vaddsubAll dbl (mxcsrRC s.mxcsr) (s.getXmm src1) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexaddsub256 dbl dst src1 src =>
      let rc := mxcsrRC s.mxcsr
      let plo := vaddsubAll dbl rc (s.getXmm src1) (s.getXmm src)
      let phi := vaddsubAll dbl rc (s.getYmmHi src1) (s.getYmmHi src)
      s.withSimd (plo.2 ||| phi.2) fun s => (s.setYmm dst plo.1 phi.1).setRip nr
  -- ⭐ D434 F3 (A): VCOMISS / VCOMISD / VUCOMISS / VUCOMISD, the legacy `vcomis` / `vcomism` bodies VERBATIM (no vector
  -- register is written, so VEX.LIG changes nothing); `Tests.AnchorsVexFp` proves each arm equals its legacy twin's step.
  | .vexcomis ordered sz dst src =>
      let f  := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32
      let a  := (s.getXmm dst).setWidth 64
      let b  := (s.getXmm src).setWidth 64
      s.withSimd (SoftFloat.preFlags f ordered a b) fun s =>
        (s.setFlags (Flags.fcmpFlags (SoftFloat.fcmp f a b) s.flags)).setRip nr
  | .vexcomism ordered sz dst ea =>
      let f  := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32
      let a  := (s.getXmm dst).setWidth 64
      let b  := s.readMem sz (ea.addr s nr)
      s.withSimd (SoftFloat.preFlags f ordered a b) fun s =>
        (s.setFlags (Flags.fcmpFlags (SoftFloat.fcmp f a b) s.flags)).setRip nr
  -- ⭐ D435 F2 (A): FMA3.  `dst` is operand 1, READ before it is written; `src2` VEX.vvvv; `src3` or the address ModRM.rm.
  -- VEX.128 zeroes YMM 255:128 (`setXmmVex128`); VEX.256 is `fmaAll` per 128-bit half, the flags the OR over both.
  | .vexfma k o dbl dst src2 src3 =>
      let p := fmaAll k o dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.getXmm src2) (s.getXmm src3)
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexfma256 k o dbl dst src2 src3 =>
      let rc := mxcsrRC s.mxcsr
      let plo := fmaAll k o dbl rc (s.getXmm dst) (s.getXmm src2) (s.getXmm src3)
      let phi := fmaAll k o dbl rc (s.getYmmHi dst) (s.getYmmHi src2) (s.getYmmHi src3)
      s.withSimd (plo.2 ||| phi.2) fun s => (s.setYmm dst plo.1 phi.1).setRip nr
  | .vexfmam k o dbl dst src2 ea =>
      let p := fmaAll k o dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.getXmm src2) (s.readMem128 (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexfmam256 k o dbl dst src2 ea =>
      let a := ea.addr s nr
      let rc := mxcsrRC s.mxcsr
      let plo := fmaAll k o dbl rc (s.getXmm dst) (s.getXmm src2) (s.readMem128 a)
      let phi := fmaAll k o dbl rc (s.getYmmHi dst) (s.getYmmHi src2) (s.readMem128 (a + 16))
      s.withSimd (plo.2 ||| phi.2) fun s => (s.setYmm dst plo.1 phi.1).setRip nr
  -- The scalar forms: the low lane, `dst`'s bits 127:w kept, YMM 255:128 zeroed; the memory form reads m32 / m64.
  | .vexfmas k o dbl dst src2 src3 =>
      if k.alt then s.halt (.illegalOperands "vfmaddsub/vfmsubadd have no scalar form (D435 F2)") else
      let p := fmaLow k o dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.getXmm src2) (s.getXmm src3)
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexfmasm k o dbl dst src2 ea =>
      if k.alt then s.halt (.illegalOperands "vfmaddsub/vfmsubadd have no scalar form (D435 F2)") else
      let m := (s.readMem (if dbl then .q else .d) (ea.addr s nr)).setWidth 128
      let p := fmaLow k o dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.getXmm src2) m
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  -- ⭐ D436 F2 (A): the VEX compares.  SRC1 is VEX.vvvv; VEX.128 zeroes YMM 255:128; VEX.256 is `cmpAll` per half; no
  -- memory form states an alignment.  The scalar form takes bits 127:w from SRC1, not from the destination.
  | .vexcmp dbl p dst src1 src2 =>
      let r := cmpAll dbl p (s.getXmm src1) (s.getXmm src2)
      s.withSimd r.2 fun s => (s.setXmmVex128 dst r.1).setRip nr
  | .vexcmp256 dbl p dst src1 src2 =>
      let lo := cmpAll dbl p (s.getXmm src1) (s.getXmm src2)
      let hi := cmpAll dbl p (s.getYmmHi src1) (s.getYmmHi src2)
      s.withSimd (lo.2 ||| hi.2) fun s => (s.setYmm dst lo.1 hi.1).setRip nr
  | .vexcmpm dbl p dst src1 ea =>
      let r := cmpAll dbl p (s.getXmm src1) (s.readMem128 (ea.addr s nr))
      s.withSimd r.2 fun s => (s.setXmmVex128 dst r.1).setRip nr
  | .vexcmpm256 dbl p dst src1 ea =>
      let a := ea.addr s nr
      let lo := cmpAll dbl p (s.getXmm src1) (s.readMem128 a)
      let hi := cmpAll dbl p (s.getYmmHi src1) (s.readMem128 (a + 16))
      s.withSimd (lo.2 ||| hi.2) fun s => (s.setYmm dst lo.1 hi.1).setRip nr
  | .vexcmps dbl p dst src1 src2 =>
      let r := cmpLow dbl p (s.getXmm src1) ((s.getXmm src2).setWidth 64)
      s.withSimd r.2 fun s => (s.setXmmVex128 dst r.1).setRip nr
  | .vexcmpsm dbl p dst src1 ea =>
      let r := cmpLow dbl p (s.getXmm src1) (s.readMem (if dbl then .q else .d) (ea.addr s nr))
      s.withSimd r.2 fun s => (s.setXmmVex128 dst r.1).setRip nr
  -- ⭐ D436 F3 (A): the VEX packed conversions, `cvtpkAll` at VEX.128 and `cvtpk256`'s geometry at VEX.256.  A widening
  -- VEX.128 memory form reads an m64, a widening VEX.256 one an m128; every other reads the whole vector.
  | .vexcvtpk k dst src =>
      let r := cvtpkAll k (mxcsrRC s.mxcsr) (s.getXmm src)
      s.withSimd r.2 fun s => (s.setXmmVex128 dst r.1).setRip nr
  | .vexcvtpk256 k dst src =>
      let r := cvtpk256 k (mxcsrRC s.mxcsr) (s.getXmm src) (s.getYmmHi src)
      s.withSimd r.2.2 fun s => (s.setYmm dst r.1 r.2.1).setRip nr
  | .vexcvtpkm k dst ea =>
      let a := ea.addr s nr
      let b := if k.widens then (s.readMem .q a).setWidth 128 else s.readMem128 a
      let r := cvtpkAll k (mxcsrRC s.mxcsr) b
      s.withSimd r.2 fun s => (s.setXmmVex128 dst r.1).setRip nr
  | .vexcvtpkm256 k dst ea =>
      let a := ea.addr s nr
      let r := cvtpk256 k (mxcsrRC s.mxcsr) (s.readMem128 a) (if k.widens then 0 else s.readMem128 (a + 16))
      s.withSimd r.2.2 fun s => (s.setYmm dst r.1 r.2.1).setRip nr
  -- ⭐ D436 F4 (A): the VEX scalar conversions, each through its legacy lane function with SRC1 in the destination's
  -- place (bits 127:w from SRC1) and YMM 255:128 zeroed; VCVTT?2SI is the legacy form exactly.
  | .vexcvtsi2 dbl wide dst src1 src =>
      let p := cvtsi2Low dbl wide (mxcsrRC s.mxcsr) (s.getXmm src1) (s.getReg (if wide then .q else .d) src)
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexcvtsd2ss dst src1 src =>
      let p := vcvtsd2ssLow (mxcsrRC s.mxcsr) (s.getXmm src1) ((s.getXmm src).setWidth 64)
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexcvtsd2ssm dst src1 ea =>
      let p := vcvtsd2ssLow (mxcsrRC s.mxcsr) (s.getXmm src1) (s.readMem .q (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexcvtss2sd dst src1 src =>
      let b := (s.getXmm src).setWidth 64
      let v := vcvt2sdLow (s.getXmm src1) b
      s.withSimd (cvtss2sdFlags b) fun s => (s.setXmmVex128 dst v).setRip nr
  | .vexcvtt2si dbl wide dst src =>
      let b := (s.getXmm src).setWidth 64
      s.withSimd (cvttFlags dbl wide b) fun s =>
        (s.setReg (if wide then .q else .d) dst (cvttLane dbl wide b)).setRip nr
  -- ⚠️ THE COUNT IS THE LOW 64 BITS OF THE m128 AT `a`, at BOTH lengths (D361 wrong rule (c) reads all 128).
  | .vexshiftxm op w dst src1 ea =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands "there is no packed byte shift, and no psraq outside AVX-512")
      else
        let c := ((s.readMem128 (ea.addr s nr)).setWidth 64).toNat
        (s.setXmmVex128 dst (vshiftApply op w (s.getXmm src1) c)).setRip nr
  | .vexshiftxm256 op w dst src1 ea =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands "there is no packed byte shift, and no psraq outside AVX-512")
      else
        let c := ((s.readMem128 (ea.addr s nr)).setWidth 64).toNat
        (s.setYmm dst (vshiftApply op w (s.getXmm src1) c)
                      (vshiftApply op w (s.getYmmHi src1) c)).setRip nr
  -- ⭐ D371 — VEX `vmovd`/`vmovq`: `vmovg`'s, `vmovgld`'s and `vmovgst`'s formulas with an XMM destination written
  -- through `setXmmVex128` (YMM bits 255:128 ZEROED). The GPR write and the store are the legacy ones exactly.
  | .vexmovg toXmm sz x r =>
      if toXmm then
        (s.setXmmVex128 x ((s.getReg sz r).setWidth 128)).setRip nr
      else
        (s.setReg sz r ((s.getXmm x).setWidth 64)).setRip nr
  | .vexmovgld sz dst ea =>
      let a := ea.addr s nr
      (s.setXmmVex128 dst (((s.readMem sz a).setWidth sz.bits).setWidth 128)).setRip nr
  | .vexmovgst sz ea src =>
      let a := ea.addr s nr
      (s.writeMem sz a ((s.getXmm src).setWidth 64)).setRip nr
  -- ⭐ D415 — VPINSR*: the legacy insert with `src1` in the destination's place, written through `setXmmVex128`;
  -- VPEXTR*: the legacy extract exactly.
  | .vexinsr sz dst src1 src imm =>
      if src.isImm then s.halt (.illegalOperands "vpinsr* with an immediate source")
      else match src with
      | .reg _ true => s.halt (.illegalOperands "vpinsr*'s source is r32/r64 or memory, never a high-byte register")
      | _ => (s.setXmmVex128 dst (vinsrApply sz (s.getXmm src1) (s.readOperand sz nr src) imm)).setRip nr
  -- D437 F8: `ps` (VEXTRACTPS) is the spelling only.
  | .vexextr _ sz dst src imm =>
      if dst.isImm then s.halt (.illegalOperands "vpextr* with an immediate destination")
      else match dst with
      | .reg _ true => s.halt (.illegalOperands "vpextr*'s destination is r32/r64 or memory, never a high-byte register")
      | .reg r false => (s.setReg (match sz with | .q => .q | _ => .d) r (vextrApply sz (s.getXmm src) imm)).setRip nr
      | _ => (s.writeOperand sz nr dst (vextrApply sz (s.getXmm src) imm)).setRip nr
  -- ⭐⭐ D394 (wave G) — the VEX scalar floating-point forms. Each arm is its legacy twin's (`varith`, `varithm`, `vmovs`,
  -- `vmovsld`, `vmovsst`) with `src1` in the legacy destination's place and `setXmmVex128` in place of `setXmm`, so bits
  -- 127:sz come FROM `src1` and YMM bits 255:128 are ZEROED. No arm here has arithmetic of its own: the rounding and the
  -- MXCSR flags are `varithLow`'s, through `withSimd`, exactly as the legacy arms reach them.
  | .vexarith op sz dst src1 src =>
      let p := varithLow op sz (mxcsrRC s.mxcsr) (s.getXmm src1) ((s.getXmm src).setWidth 64)
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexarithm op sz dst src1 ea =>
      let p := varithLow op sz (mxcsrRC s.mxcsr) (s.getXmm src1) (s.readMem sz (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setXmmVex128 dst p.1).setRip nr
  | .vexmovs sz dst src1 src =>
      let n := sz.bits
      let keep := ((s.getXmm src1) >>> n) <<< n
      let low  := ((s.getXmm src).setWidth n).setWidth 128
      (s.setXmmVex128 dst (keep ||| low)).setRip nr
  | .vexmovsld sz dst ea =>
      let a := ea.addr s nr
      (s.setXmmVex128 dst (((s.readMem sz a).setWidth sz.bits).setWidth 128)).setRip nr
  | .vexmovsst sz ea src =>
      let a := ea.addr s nr
      (s.writeMem sz a ((s.getXmm src).setWidth 64)).setRip nr
  -- ⭐ D375 — the VEX.256 lane insert/extract. Lane 0 is `getXmm`, lane 1 `getYmmHi`; `imm[0]` selects.
  | .vexins128 _ dst src1 src imm =>
      let v := s.getXmm src
      (if imm.getLsbD 0 then s.setYmm dst (s.getXmm src1) v
       else s.setYmm dst v (s.getYmmHi src1)).setRip nr
  | .vexins128m _ dst src1 ea imm =>
      let v := s.readMem128 (ea.addr s nr)
      (if imm.getLsbD 0 then s.setYmm dst (s.getXmm src1) v
       else s.setYmm dst v (s.getYmmHi src1)).setRip nr
  | .vexext128 _ dst src imm =>
      (s.setXmmVex128 dst (if imm.getLsbD 0 then s.getYmmHi src else s.getXmm src)).setRip nr
  | .vexext128m _ ea src imm =>
      (s.writeMem128 (ea.addr s nr) (if imm.getLsbD 0 then s.getYmmHi src else s.getXmm src)).setRip nr
  -- ⭐ D376 — the VEX.128 half-moves: legacy `vloadq`'s merge with SRC1 where the legacy form keeps its own
  -- destination, written through `setXmmVex128` (YMM bits 255:128 ZEROED); the store is legacy `vstoreq`'s. No
  -- alignment branch (VEX Exception Type 5, as the legacy forms have none).
  | .vexloadq h _ dst src1 ea =>
      let m := (s.readMem .q (ea.addr s nr)).setWidth 128
      match h with
      | .hi => (s.setXmmVex128 dst ((m <<< 64) ||| ((s.getXmm src1).setWidth 64).setWidth 128)).setRip nr
      | .lo => (s.setXmmVex128 dst (((((s.getXmm src1) >>> 64).setWidth 64).setWidth 128 <<< 64) ||| m)).setRip nr
  | .vexstoreq h _ ea src =>
      let a := ea.addr s nr
      match h with
      | .hi => (s.writeMem .q a (((s.getXmm src) >>> 64).setWidth 64)).setRip nr
      | .lo => (s.writeMem .q a ((s.getXmm src).setWidth 64)).setRip nr
  -- ⭐ D379 — VPABS*: VEX.128 zeroes YMM bits 255:128; VEX.256 applies the lane rule to both halves; no alignment branch.
  | .vexabs w dst src => (s.setXmmVex128 dst (vabsApply w (s.getXmm src))).setRip nr
  | .vexabsm w dst ea => (s.setXmmVex128 dst (vabsApply w (s.readMem128 (ea.addr s nr)))).setRip nr
  | .vexabs256 w dst src =>
      (s.setYmm dst (vabsApply w (s.getXmm src)) (vabsApply w (s.getYmmHi src))).setRip nr
  | .vexabsm256 w dst ea =>
      let a := ea.addr s nr
      (s.setYmm dst (vabsApply w (s.readMem128 a)) (vabsApply w (s.readMem128 (a + 16)))).setRip nr
  -- ⭐ D432 — VLDMXCSR / VSTMXCSR: the legacy forms' meaning (`mxcsrMove`); a VEX encoding changes nothing here.
  | .vmxcsr st ea => mxcsrMove st s (ea.addr s nr) nr

/-- The small-step transition.  A stopped model does not move. -/
def step (i : Instr) (s : Cpu) : Cpu :=
  if s.stopped then s else
  -- ⭐⭐ P2 ITEM 2: THE LOCK WELL-FORMEDNESS RULE, CHECKED ONCE AND BEFORE THE
  -- MATCH.  A `lock` on a form the SDM does not list is #UD on real silicon
  -- (SDM Vol. 2A, "LOCK"), and it is `byDesign` rather than `unimplemented`
  -- here for the reason batch 12 recorded for `ud2`: the instruction is fully
  -- modelled, and what it is modelled as is a FAULT.  Filing it under
  -- `unimplemented` would put a covered form in the `T-absent` tier and make
  -- the fidelity table lie in the one direction it exists to prevent.
  --
  -- ⚠️ BEFORE THE MATCH, not inside each case: there are nineteen lockable
  -- forms and a check per case is nineteen chances to forget one, which is
  -- exactly the shape D29 found in the selftest's two drifting lists.  One
  -- check, over the operand walk every other consumer of the AST already uses.
  if i.op.lockIllegal then
    s.halt (.byDesign "lock prefix on a form the SDM does not permit it on (#UD)")
  else
  -- the address of the NEXT instruction: what RIP-relative addressing and every
  -- relative branch are defined against.
  let nr : BitVec 64 := s.rip + BitVec.ofNat 64 i.len
  match i.op with

  -- ⭐⭐⭐ MOVDQA / MOVDQU, register to register — THE FIRST INSTRUCTION IN THIS
  -- MODEL THAT WRITES AN XMM REGISTER.  Until this arm existed, `Cpu.xmm` was a
  -- channel every differential case reported and no instruction could move, so
  -- the comparator was watching sixteen constants and agreeing about them (D85
  -- said so in as many words).  This is the line that makes that claim non-vacuous.
  --
  -- ⚠️ `aligned` IS IGNORED HERE, ON PURPOSE.  Between two registers there is no
  -- address, so the rule that separates MOVDQA from MOVDQU has nothing to apply
  -- to (SDM Vol. 2B, MOVDQA: the alignment requirement is stated of a MEMORY
  -- operand).  This is a claim about the architecture, so it is a theorem —
  -- `vmov_aligned_irrelevant` — and not this comment.
  -- ⭐ D421: a store-only kind (`movntdq`, `movntps`) has no register form, so it halts (`VMovKind.storeOnly`).
  | .vmov k dst src =>
      if k.storeOnly || k.loadOnly then s.halt (.illegalOperands s!"{k.mnemonic} has no register form")
      else (s.setXmm dst (s.getXmm src)).setRip nr

  -- PADD* / PSUB* / PXOR / PAND / POR (SDM Vol. 2B).  DEST := DEST op SRC, and
  -- "Flags Affected: None" — the flags are not read and not written.
  -- ⭐ D409 (updated D419/D423/D431/D441): a kind `xmmTaken` does not name has no XMM meaning here (currently `.shufb`, `.permilps`, `.cmpgtq`, `.maxsb`, `.cmpeqq`), so it halts.
  | .vbin k dst src =>
      if !k.xmmTaken then s.halt k.xmmStop
      else
      let go := fun (s : Cpu) => (s.setXmm dst (vbinApply k (s.getXmm dst) (s.getXmm src))).setRip nr
      -- ⭐ D432 §12: ONLY THE FLOAT KINDS (min/max) ENTER `withSimd`, whose DAZ/FTZ refusal (F3 (B)) is for an arm that
      -- computes a float. An integer kind raises nothing (`vbinFlags` = 0) and MXCSR's flush bits cannot touch it.
      if k.isMinMax then s.withSimd (vbinFlags k (s.getXmm dst) (s.getXmm src)) go else go s

  -- ⭐⭐⭐ MOVDQA / MOVDQU AT MEMORY — the forms where `aligned` finally bites.
  --
  -- ⛔ AN UNALIGNED `movdqa` IS #GP(0) (SDM Vol. 2B, MOVDQA), and this model
  -- HALTS on it with `byDesign` rather than `unimplemented`.  The distinction is
  -- D34's and it decides a coverage TIER: `unimplemented` means "this model
  -- cannot say", which would file a fully-modelled form under `T-absent`;
  -- `byDesign` means "this model says: it faults", which is the true claim here
  -- and is exactly what `lockIllegal` already does one screen up for a `lock` on
  -- a form the SDM does not permit it on.
  --
  -- ⚠️ THE ALIGNMENT IS CHECKED ON THE LINEAR ADDRESS `Ea.addr` PRODUCES, not on
  -- the displacement or on the base register.  With a segment base in play those
  -- differ, and it is the address the machine actually accesses that hardware
  -- checks.
  | .vload k dst ea =>
      if k.storeOnly then s.halt (.illegalOperands s!"{k.mnemonic} has no load form") else
      let a := ea.addr s nr
      if k.aligned && !aligned16 a then
        s.halt (.byDesign "an aligned 128-bit move at an address that is not 16-byte aligned (#GP(0))")
      else (s.setXmm dst (s.readMem128 a)).setRip nr
  -- ⭐ D376 — `movntdqa`: `movdqa`'s aligned load (the non-temporal hint is not state), a LEGACY write through `setXmm`.
  | .vloadnt dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then
        s.halt (.byDesign "movntdqa at an address that is not 16-byte aligned (#GP(0))")
      else (s.setXmm dst (s.readMem128 a)).setRip nr
  -- ⭐ D379 — PABS*: a LEGACY write through `setXmm`; the m128 form keeps `vbinm`'s 16-byte #GP.
  | .vabs w dst src => (s.setXmm dst (vabsApply w (s.getXmm src))).setRip nr
  | .vabsm w dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then
        s.halt (.byDesign "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else (s.setXmm dst (vabsApply w (s.readMem128 a))).setRip nr
  -- ⭐ D427 — PMOVZX/PMOVSX: a LEGACY write through `setXmm`; the memory form reads 128·f/t bits, NO alignment check.
  | .pmovx sx k dst src => (s.setXmm dst ((vpmovxApply sx k (s.getXmm src)).setWidth 128)).setRip nr
  -- ⭐ D430 — PBLENDW: a LEGACY write through `setXmm`; DEST is also SRC1.
  | .pblendw dst src sel => (s.setXmm dst (vblendApply .w (s.getXmm dst) (s.getXmm src) sel)).setRip nr
  | .pmovxm sx k dst ea =>
      let r := vpmovxApply sx k (pmovxRead s (ea.addr s nr) (128 * k.fromBits / k.toBits))
      (s.setXmm dst (r.setWidth 128)).setRip nr

  -- ⭐⭐ MOVHPS (SDM Vol. 2B) — the HIGH quadword moves and the LOW one is UNTOUCHED.
  --
  -- ⛔ NO ALIGNMENT BRANCH, and its absence is the rule rather than an omission:
  -- the memory operand is 8 bytes (Exception Type 5), so there is no 16-byte
  -- requirement to check.  D110 is the reason this sentence is not left to a
  -- comment — there, `NO ALIGNMENT CHECK … the absence is the rule` was written
  -- about a group that DID have one.  Here it is measured on the oracle at three
  -- alignments with a two-sided control, and K's rules carry no check either.
  --
  -- ⚠️ COMPOSED FROM `readMem .q` / `writeMem .q`, the same 64-bit path
  -- `readMem128` is built from, rather than a new primitive — a second route to
  -- the same bytes is a place for the two to disagree.
  -- ⚠️ THE SPELLING IS DISCARDED, and it must be: `VQuadKind` is the prefix byte
  -- and the prefix selects only the NAME.  A `step` that branched on it would be
  -- modelling the disassembler.  The halves are held apart by `check_encodings.py`,
  -- which is the instrument that can see a prefix.
  | .vloadq h _ dst ea =>
      let a := ea.addr s nr
      let m := (s.readMem .q a).setWidth 128
      match h with
      -- high ← m64; low ← the destination's own low quadword, PRESERVED.
      | .hi => (s.setXmm dst ((m <<< 64) ||| ((s.getXmm dst).setWidth 64).setWidth 128)).setRip nr
      -- low ← m64; high ← the destination's own high quadword, PRESERVED.
      | .lo => (s.setXmm dst (((((s.getXmm dst) >>> 64).setWidth 64).setWidth 128 <<< 64) ||| m)).setRip nr
  | .vstoreq h _ ea src =>
      let a := ea.addr s nr
      match h with
      | .hi => (s.writeMem .q a (((s.getXmm src) >>> 64).setWidth 64)).setRip nr
      | .lo => (s.writeMem .q a ((s.getXmm src).setWidth 64)).setRip nr

  -- ⭐⭐ MOVHLPS / MOVLHPS (SDM Vol. 2B) — ONE RULE, because they are duals: `d`
  -- is the half of the DESTINATION written, and the half READ is the OPPOSITE.
  -- ⚠️ CONFIRMED ON K, not read off the manual: `movhlps R1,R2` is
  -- `R2[0,192) ++ R1[128,192)` and `movlhps R1,R2` is
  -- `R2[0,128) ++ R1[192,256) ++ R2[192,256)` — MSB-indexed, so `[128,192)` is
  -- the xmm HIGH quadword and `[192,256)` the low.
  | .vmovhl d dst src =>
      let cur := s.getXmm dst
      let sv  := s.getXmm src
      match d with
      -- movhlps: dst[63:0] ← src[127:64]; dst[127:64] PRESERVED.
      | .lo => (s.setXmm dst ((((cur >>> 64).setWidth 64).setWidth 128 <<< 64)
                              ||| ((sv >>> 64).setWidth 64).setWidth 128)).setRip nr
      -- movlhps: dst[127:64] ← src[63:0]; dst[63:0] PRESERVED.
      | .hi => (s.setXmm dst ((((sv.setWidth 64).setWidth 128) <<< 64)
                              ||| (cur.setWidth 64).setWidth 128)).setRip nr

  -- ⭐⭐ MOVDDUP (SDM Vol. 2B) — BOTH halves receive the source's LOW quadword,
  -- so this is the one form of the batch that PRESERVES NOTHING.
  | .vddupR dst src =>
      let lo := ((s.getXmm src).setWidth 64).setWidth 128
      (s.setXmm dst ((lo <<< 64) ||| lo)).setRip nr
  -- V3/V4, nested by V5 (D343): the VEX.128 forms, through `stepVex`.
  | .vex v => stepVex v s nr
  -- Z1-2 (D483): the EVEX forms, through `stepEvex`.
  | .evex e => stepEvex e s nr
  -- Z4-B (D556): EVEX.b on the memory source, through `stepEvexBcst`.
  | .evexb e => stepEvexBcst e s nr
  -- Z4-R (D557): embedded rounding on a register form, through `stepEvexRnd`.
  | .evexr rc e => stepEvexRnd rc e s nr
  | .evexs e => stepEvexSae e s nr
  -- Z2-3a (D571): an opmask on the form, through `stepEvexMask`.
  | .evexk k z e => stepEvexMask k z e s nr
  -- Z2-12 (D589): a modifier under an opmask, through `stepEvexMaskMod`.
  | .evexkm k z md e => stepEvexMaskMod k z md e s nr
  -- Z2-13 (D592): a broadcast in a result into a mask or in a select, through `stepKBcst`.
  | .kbcst f => stepKBcst f s nr
  -- Z2-1 (D567), Z2-2 (D569): the opmask forms, through `stepKOp`.
  | .kop k => stepKOp k s nr
  -- Z2-4a (D573): a result into a mask, through `stepKCmp`.
  | .kcmp wm c => stepKCmp wm c s nr
  -- Z2-5a (D574): a blend selected by a mask, or a mask into a vector, through `stepKSel`.
  | .ksel wm z c => stepKSel wm z c s nr
  -- ⭐⭐ V4 (D342) — legacy AES-NI.  x86isa refuses it; `hwprobe/` referees it.  It writes
  -- through `setXmm` (bits 255:128 PRESERVED).  No flag is written.
  | .vaes k dst src =>
      (s.setXmm dst (aesRound k.last (s.getXmm dst) (s.getXmm src))).setRip nr
  | .vddupM dst ea =>
      let a := ea.addr s nr
      -- ⚠️ `readMem .q`, the same 64-bit path the half-moves use: a second route
      -- to the same bytes is a place for the two to disagree.
      let m := (s.readMem .q a).setWidth 128
      (s.setXmm dst ((m <<< 64) ||| m)).setRip nr

  -- ⭐⭐ PREFETCHh (SDM Vol. 2B) — ADVANCE RIP AND DO NOTHING ELSE.
  --
  -- ⛔ THE ADDRESS IS NOT COMPUTED HERE, and that is deliberate rather than an
  -- omission: nothing reads it, PREFETCHh does not fault, and computing an
  -- effective address that no branch consumes would be a `let` a reader mistakes
  -- for an access.  `Op.eas` still REPORTS the `Ea` so the segment and lock gates
  -- see it — being named and being read are different things.
  --
  -- ⚠️ THE HINT IS DISCARDED, and it must be: it is architecturally invisible, so
  -- a `step` that branched on it would be modelling the cache.
  | .prefetch _ _ => s.setRip nr

  -- ⭐⭐ PMOVMSKB (SDM Vol. 2B) — the sign bit of each of sixteen bytes, gathered.
  --
  -- ⚠️ WRITTEN AS A FOLD rather than as N `|||` terms so the LANE COUNT is
  -- derived from the width, as `vlanes` derives it — a literal repeated in the
  -- body is a place for a typo no type can catch.
  --
  -- ⭐⭐ P2 BATCH 37 TOOK THAT COMMENT UP ON ITS OWN WARNING.  The body said
  -- `List.range 16` and `8 * i + 7`, so the sixteen and the eight were literals
  -- in exactly the position the sentence above calls a hazard — harmless while
  -- there was ONE kind, and the second kind is the change that would have paid
  -- for it.  Both now come from `VMovMskKind.laneBits`, which is the kind's whole
  -- semantic content: `pmovmskb` reduces 16 byte lanes, `movmskps` 4 dword lanes,
  -- and NOTHING ELSE about the two forms differs.
  --   result bit i  =  src bit (w * i + (w - 1)),  for i < 128 / w
  -- ⚠️ DECIDED ON K BEFORE IT WAS WRITTEN, not derived from the SDM's prose:
  -- `movmskps_r32_xmm.k` is `concatenateMInt(mi(60,0), <bits 128,160,192,224 of
  -- the 256-bit parent>)`.  K indexes the YMM parent big-endian, so those four
  -- are little-endian xmm bits 127, 95, 63 and 31 — the sign of each dword lane,
  -- lane 0 landing in result bit 0 — and `pmovmskb`'s sixteen are 127, 119, …, 7
  -- under the same reading, which is what the pre-batch-37 body computed.
  --
  -- ⚠️ `.d` AND NOT `.q`: the 32-bit write zero-extends to 64 by SDM Vol. 1
  -- §3.4.1.1, which `setReg` already implements, so the upper bits are cleared by
  -- the RULE THIS MODEL ALREADY HAS rather than by a special case here.  That is
  -- also why `Op.vmovmsk` carries no width — see its docstring, where batch 37
  -- re-measured the claim for `movmskps` instead of inheriting it.
  | .vmovmsk k dst src =>
      let v := s.getXmm src
      let w := k.laneBits
      let mask : Val :=
        (List.range (128 / w)).foldl
          (fun acc i => acc ||| (((v >>> (w * i + (w - 1))) &&& 1).setWidth 64 <<< i)) 0
      (s.setReg .d dst mask).setRip nr

  -- ⭐⭐⭐ COMISS / COMISD / UCOMISS / UCOMISD (SDM Vol. 2A) — P2 BATCH 32, and
  -- THE FIRST FLOATING-POINT SEMANTICS IN THIS MODEL.  Sub-group A of the
  -- soft-float commission: an ordering, so no rounding (its flags are MXCSR's, D266).
  --
  -- ⛔ IT WRITES ONLY FLAGS, EFLAGS AND MXCSR's.  No XMM register changes, nor any GPR
  -- or memory byte — a model that also wrote the destination would be
  -- bit-identical here whenever the value written happened to equal what was
  -- there, which is why `wrongComisWritesDst` is a selftest arm.
  --
  -- ⚠️ THE LOW LANE ONLY, at the FORMAT's width: `.q` reads 64 bits (binary64),
  -- `.d` reads 32 (binary32).  `setWidth 64` truncates the 128-bit register to
  -- the carrier `SoftFloat` expects; the bits above the format are never read,
  -- because `Fmt.mag`/`Fmt.sign` mask to `ew + mw`.
  --
  -- ⭐⭐ `ordered` IS READ, AND ONLY BY THE FLAGS (D266).  `comis` and `ucomis`
  -- differ only in WHICH NaN signals the invalid-operation exception: COMIS on any
  -- NaN, UCOMIS on an SNaN.  Until MXCSR joined the record they were one function
  -- on the compared state (record 23 said so); now IE tells them apart.  x86isa
  -- runs COMIS as UCOMIS, so that difference is an oracle divergence (D266 §1).
  | .vcomis ordered sz dst src =>
      let f  := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32
      let a  := (s.getXmm dst).setWidth 64
      let b  := (s.getXmm src).setWidth 64
      s.withSimd (SoftFloat.preFlags f ordered a b) fun s =>
        (s.setFlags (Flags.fcmpFlags (SoftFloat.fcmp f a b) s.flags)).setRip nr
  -- ⭐ D357 — the same rule with the second operand read from memory (`vminmaxm`'s shape).
  | .vcomism ordered sz dst ea =>
      let f  := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32
      let a  := (s.getXmm dst).setWidth 64
      let b  := s.readMem sz (ea.addr s nr)
      s.withSimd (SoftFloat.preFlags f ordered a b) fun s =>
        (s.setFlags (Flags.fcmpFlags (SoftFloat.fcmp f a b) s.flags)).setRip nr

  -- ⭐⭐⭐ MINSS / MINSD / MAXSS / MAXSD (SDM Vol. 2B) — P2 BATCH 38.  The low
  -- lane only; bits above it are preserved; no flag is written — the SDM's
  -- Operation writes DEST alone, and x86isa's writes the XMM register, MXCSR and
  -- RIP (`x86-adds?/subs?/muls?/divs?/maxs?/mins?-Op/En-RM`).
  -- ⚠️ NO ALIGNMENT CHECK at the memory form: a scalar operand has none.
  | .vminmax mx sz dst src =>
      let b := (s.getXmm src).setWidth 64
      s.withSimd (vminmaxFlags sz (s.getXmm dst) b) fun s =>
        (s.setXmm dst (vminmaxLow mx sz (s.getXmm dst) b)).setRip nr
  | .vminmaxm mx sz dst ea =>
      let b := s.readMem sz (ea.addr s nr)
      s.withSimd (vminmaxFlags sz (s.getXmm dst) b) fun s =>
        (s.setXmm dst (vminmaxLow mx sz (s.getXmm dst) b)).setRip nr

  -- ⭐⭐⭐ CVTSS2SD / CVTSI2SD at a 32-bit source (SDM Vol. 2B) — P2 BATCH 39.
  -- The low binary64 lane only; bits above it are preserved; no flag is written
  -- — x86isa's `x86-cvts?2s?-Op/En-RM` and `x86-cvtsi2s?-Op/En-RM` write the XMM
  -- register (`!xmmi-size 8`, which keeps the rest), MXCSR and RIP.
  -- ⚠️ NO ALIGNMENT CHECK at the memory form: a scalar operand has none.
  | .vcvtss2sd dst src =>
      let b := (s.getXmm src).setWidth 64
      s.withSimd (cvtss2sdFlags b) fun s =>
        (s.setXmm dst (vcvt2sdLow (s.getXmm dst) b)).setRip nr
  | .vcvtss2sdm dst ea =>
      let b := s.readMem .d (ea.addr s nr)
      s.withSimd (cvtss2sdFlags b) fun s =>
        (s.setXmm dst (vcvt2sdLow (s.getXmm dst) b)).setRip nr
  -- ⭐⭐⭐ CVTSI2SS / CVTSI2SD (SDM Vol. 2B) — SUB-GROUP B4.  The source GPR is read
  -- at its own width (REX.W), the memory form reads EIGHT bytes when `wide` and FOUR
  -- otherwise, and the flags ride out of the same call as the value.
  -- ⚠️ THE REGISTER FORM NOW GOES THROUGH `withSimd` WHERE BATCH 39 WROTE DIRECTLY:
  -- that is not a behaviour change at the landed pairing, because `withSimd_zero`
  -- (X86/State.lean) rewrites `withSimd 0` to the bare continuation.
  | .vcvtsi2 dbl wide dst src =>
      let p := cvtsi2Low dbl wide (mxcsrRC s.mxcsr) (s.getXmm dst)
                 (s.getReg (if wide then .q else .d) src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vcvtsi2m dbl wide dst ea =>
      let b := s.readMem (if wide then .q else .d) (ea.addr s nr)
      let p := cvtsi2Low dbl wide (mxcsrRC s.mxcsr) (s.getXmm dst) b
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr

  -- ⭐⭐⭐ CVTTSD2SI / CVTTSS2SI (SDM Vol. 2A) — P2 BATCH 40, sub-group A′.
  -- The low lane, truncated toward zero, into a GPR of the REX.W width; an int32
  -- is zero-extended by `setReg .d`, as every 32-bit GPR write here is.  No flag
  -- is written — x86isa's `x86-cvts?2si/cvtts?2si-Op/En-RM` writes the GPR, MXCSR
  -- and RIP.  ⚠️ NO ALIGNMENT CHECK at the memory form: a scalar operand has none.
  | .vcvtt2si dbl wide dst src =>
      let b := (s.getXmm src).setWidth 64
      s.withSimd (cvttFlags dbl wide b) fun s =>
        (s.setReg (if wide then .q else .d) dst (cvttLane dbl wide b)).setRip nr
  | .vcvtt2sim dbl wide dst ea =>
      let b := s.readMem (if dbl then .q else .d) (ea.addr s nr)
      s.withSimd (cvttFlags dbl wide b) fun s =>
        (s.setReg (if wide then .q else .d) dst (cvttLane dbl wide b)).setRip nr

  -- ⭐⭐⭐ CVTSD2SI / CVTSS2SI (SDM Vol. 2A) — SUB-GROUP B6a. The truncation's shape with MXCSR.RC read: the low
  -- lane ROUNDED, into a GPR of the REX.W width. No EFLAGS bit is written. ⚠️ NO ALIGNMENT CHECK at the memory form.
  | .vcvt2si dbl wide dst src =>
      let p := cvt2siLow dbl wide (mxcsrRC s.mxcsr) ((s.getXmm src).setWidth 64)
      s.withSimd p.2 fun s => (s.setReg (if wide then .q else .d) dst p.1).setRip nr
  | .vcvt2sim dbl wide dst ea =>
      let p := cvt2siLow dbl wide (mxcsrRC s.mxcsr) (s.readMem (if dbl then .q else .d) (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setReg (if wide then .q else .d) dst p.1).setRip nr

  -- ⭐⭐⭐ MULSS / MULSD (SDM Vol. 2B) — SUB-GROUP B1, the first form that ROUNDS
  -- under MXCSR.RC.  The low lane only; bits above it are preserved; no EFLAGS bit
  -- is written — x86isa's `x86-adds?/subs?/muls?/divs?/maxs?/mins?-Op/En-RM` writes
  -- the XMM register, MXCSR and RIP.  ⚠️ NO ALIGNMENT CHECK at the memory form.
  | .varith op sz dst src =>
      let p := varithLow op sz (mxcsrRC s.mxcsr) (s.getXmm dst) ((s.getXmm src).setWidth 64)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .varithm op sz dst ea =>
      let p := varithLow op sz (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem sz (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr

  -- ⭐⭐⭐ SQRTSS / SQRTSD (SDM Vol. 2B) — SUB-GROUP B6b. The low lane only; bits above it are preserved; no EFLAGS
  -- bit is written. ⚠️ NO ALIGNMENT CHECK at the memory form.
  | .vsqrt sz dst src =>
      let p := vsqrtLow sz (mxcsrRC s.mxcsr) (s.getXmm dst) ((s.getXmm src).setWidth 64)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vsqrtm sz dst ea =>
      let p := vsqrtLow sz (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem sz (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr

  -- ⭐⭐⭐ MULPS/MULPD/ADDPS/ADDPD/SUBPS/SUBPD/DIVPS/DIVPD (SDM Vol. 2B) — SUB-GROUP B5.  EVERY lane is
  -- written; no EFLAGS bit is.  The memory form reads `m128` and is #GP(0) off a 16-byte boundary,
  -- halted `byDesign` exactly as `vbinm` is.
  | .vparith op dbl dst src =>
      let p := vparithAll op dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  -- ⭐ D434 F2 (A): ADDSUBPS / ADDSUBPD, the legacy register form: `vparith`'s write (YMM 255:128 kept) of `vaddsubAll`.
  | .vaddsub dbl dst src =>
      let p := vaddsubAll dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vparithm op dbl dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then
        s.halt (.byDesign
          "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else
        let p := vparithAll op dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem128 a)
        s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr

  -- ⭐⭐⭐ SQRTPS / CVTPD2PS (SDM Vol. 2B / 2A) — SUB-GROUP B7. The whole destination is written; the memory forms carry
  -- the Type-4 alignment fault, as `vparithm`.
  | .vsqrtps dst src =>
      let p := vsqrtpsAll (mxcsrRC s.mxcsr) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vsqrtpsm dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then
        s.halt (.byDesign
          "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else
        let p := vsqrtpsAll (mxcsrRC s.mxcsr) (s.readMem128 a)
        s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  -- ⭐ D441 §13 — SQRTPD, register form: the whole destination written, as `vsqrtps`.
  | .vsqrtpd dst src =>
      let p := vsqrtpdAll (mxcsrRC s.mxcsr) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vcvtpd2ps dst src =>
      let p := vcvtpd2psAll (mxcsrRC s.mxcsr) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vcvtpd2psm dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then
        s.halt (.byDesign
          "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else
        let p := vcvtpd2psAll (mxcsrRC s.mxcsr) (s.readMem128 a)
        s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  -- ⭐⭐⭐ D436 F2 (A): CMPPS/CMPPD/CMPSS/CMPSD at predicates 0-7 (`p` zero-extended to the VEX field).  The packed form
  -- writes 127:0 and its m128 is ALIGNED; the scalar form keeps 127:w and reads m32/m64 unaligned; YMM 255:128 kept.
  | .vcmp sc dbl p dst src =>
      let r := if sc then cmpLow dbl (p.setWidth 5) (s.getXmm dst) ((s.getXmm src).setWidth 64)
               else cmpAll dbl (p.setWidth 5) (s.getXmm dst) (s.getXmm src)
      s.withSimd r.2 fun s => (s.setXmm dst r.1).setRip nr
  | .vcmpm sc dbl p dst ea =>
      let a := ea.addr s nr
      if sc then
        let r := cmpLow dbl (p.setWidth 5) (s.getXmm dst) (s.readMem (if dbl then .q else .d) a)
        s.withSimd r.2 fun s => (s.setXmm dst r.1).setRip nr
      else if !aligned16 a then
        s.halt (.byDesign
          "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else
        let r := cmpAll dbl (p.setWidth 5) (s.getXmm dst) (s.readMem128 a)
        s.withSimd r.2 fun s => (s.setXmm dst r.1).setRip nr
  -- ⭐⭐⭐ D436 F3 (A): the legacy packed conversions, YMM 255:128 kept.  A widening kind reads an m64 with no alignment
  -- rule; every other kind an ALIGNED m128, as `vcvtpd2psm`.
  | .vcvtpk k dst src =>
      let p := cvtpkAll k (mxcsrRC s.mxcsr) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vcvtpkm k dst ea =>
      let a := ea.addr s nr
      if k.widens then
        let p := cvtpkAll k (mxcsrRC s.mxcsr) ((s.readMem .q a).setWidth 128)
        s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
      else if !aligned16 a then
        s.halt (.byDesign
          "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else
        let p := cvtpkAll k (mxcsrRC s.mxcsr) (s.readMem128 a)
        s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr

  -- ⭐⭐⭐ CVTSD2SS (SDM Vol. 2A) — SUB-GROUP B3, the first CONVERSION that rounds under
  -- MXCSR.RC.  The low binary32 lane only; bits 127:32 are preserved; no EFLAGS bit is
  -- written.  ⚠️ NO ALIGNMENT CHECK at the memory form, which reads `m64`.
  | .vcvtsd2ss dst src =>
      let p := vcvtsd2ssLow (mxcsrRC s.mxcsr) (s.getXmm dst) ((s.getXmm src).setWidth 64)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vcvtsd2ssm dst ea =>
      let p := vcvtsd2ssLow (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem .q (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr

  -- ⭐⭐⭐ MOVD / MOVQ ACROSS THE REGISTER FILES (SDM Vol. 2B, MOVD/MOVQ).
  --
  -- ⚠️ BOTH DIRECTIONS ZERO WHAT THEY DO NOT WRITE, at two different
  -- granularities, and neither zeroing is optional:
  --   * into XMM, bits above the written width are CLEARED — `movd %ecx,%xmm0`
  --     leaves 127:32 zero, it does not merge into whatever was there;
  --   * out of XMM, the GPR write is an ordinary one, so `.d` zero-extends to 64
  --     by the same rule as every other form here (SDM Vol. 1 §3.4.1.1), which
  --     `Cpu.setReg` already implements — there is no special case for it.
  | .vmovg toXmm sz x r =>
      if toXmm then
        (s.setXmm x ((s.getReg sz r).setWidth 128)).setRip nr
      else
        (s.setReg sz r ((s.getXmm x).setWidth 64)).setRip nr

  -- ⭐ `movq %xmm1, %xmm0` — the LOW QUADWORD, with the upper one ZEROED.  This
  -- is the form that is NOT `movdqa` at a narrower width: `vmov` copies 128 bits
  -- and preserves nothing because there is nothing left over; this one has 64
  -- bits left over and CLEARS them.
  | .vmovq dst src =>
      (s.setXmm dst (((s.getXmm src).setWidth 64).setWidth 128)).setRip nr

  -- ⭐⭐⭐ MOVSS / MOVSD BETWEEN REGISTERS — THE MERGE (SDM Vol. 2B, MOVSS/MOVSD).
  --
  -- ⛔ THE UPPER BITS ARE PRESERVED, and this is the ONE arm in the vector wave
  -- where that is true.  Every other XMM write here either fills all 128 bits
  -- (`vmov`, `vbin`) or ZEROES what it does not write (`vmovg`, `vmovq`) — so
  -- the reflex built by five batches is exactly the wrong one, and reaching for
  -- `setWidth` (which zero-extends) is how this form gets written wrong.
  --
  -- The low `n` bits of `dst` are cleared and replaced; `>>> n <<< n` is the
  -- clear, and the source's low lane is truncated and zero-extended into place
  -- so the `|||` cannot disturb the half it must preserve.
  | .vmovs sz dst src =>
      let n := sz.bits
      let keep := ((s.getXmm dst) >>> n) <<< n
      let low  := ((s.getXmm src).setWidth n).setWidth 128
      (s.setXmm dst (keep ||| low)).setRip nr

  -- ⭐⭐⭐ MOVSS / MOVSD FROM MEMORY — THE ZERO-EXTEND, and the same mnemonic as
  -- the arm above.  The SDM gives MOVSS two separate operation clauses selected
  -- by the source operand's KIND, and this is the second one: bits above the
  -- loaded lane are CLEARED, not preserved.
  --
  -- ⚠️ NO ALIGNMENT CHECK, unlike `vload`.  A scalar move states no alignment
  -- requirement in the SDM, so there is no `#GP` branch to write — its absence
  -- is the rule, not an omission (`Op.vmovsld`).
  | .vmovsld sz dst ea =>
      let a := ea.addr s nr
      (s.setXmm dst (((s.readMem sz a).setWidth sz.bits).setWidth 128)).setRip nr

  -- MOVSS / MOVSD TO MEMORY: `sz` bytes of the low lane.  `writeMem` is the same
  -- `Size`-indexed path every scalar store uses; the only vector-specific step is
  -- taking the low quadword out of the XMM register.
  | .vmovsst sz ea src =>
      let a := ea.addr s nr
      (s.writeMem sz a ((s.getXmm src).setWidth 64)).setRip nr

  -- ⭐ D356 — MOVD / MOVQ FROM AND TO MEMORY: `vmovsld`'s and `vmovsst`'s formulas, spelled
  -- `movd`/`movq`. The load ZEROES bits 127:sz (SDM Vol. 2B MOVD/MOVQ; legacy SSE, so the
  -- YMM bits above 127 are untouched, as `setXmm` leaves them). ⛔ x86isa MERGES at `66 0f 6e`
  -- (D93, reached through memory): that is declared per vector, never modelled.
  | .vmovgld sz dst ea =>
      let a := ea.addr s nr
      (s.setXmm dst (((s.readMem sz a).setWidth sz.bits).setWidth 128)).setRip nr
  | .vmovgst sz ea src =>
      let a := ea.addr s nr
      (s.writeMem sz a ((s.getXmm src).setWidth 64)).setRip nr

  -- ⭐⭐ D402 — THE MMX MOVES. Every MMX write goes through `setMm`, which applies the x87 side
  -- effect (tag := 0, TOP := 0), so no form here can forget it. The STORES write no MMX register and
  -- still apply it (`mmxTouch`): that is x86isa's own documented rule ("all MMX instructions except
  -- EMMS"), which its two store `def-inst`s do not follow. Silicon decided in favor of `mmxTouch` (D403).
  --   * into MMX, `.d` ZEROES bits 63:32 (SDM Vol. 2B MOVD), which `setWidth 64` of a 32-bit
  --     value is; out of MMX, the GPR write is the ordinary one (`.d` zero-extends to 64).
  | .mmovg toMm sz m r =>
      if toMm then
        (s.setMm m ((s.getReg sz r).setWidth 64)).setRip nr
      else
        ((s.setReg sz r ((s.getMm m).setWidth 64)).mmxTouch).setRip nr
  | .mmovgld sz dst ea =>
      let a := ea.addr s nr
      (s.setMm dst ((s.readMem sz a).setWidth 64)).setRip nr
  | .mmovgst sz ea src =>
      let a := ea.addr s nr
      ((s.writeMem sz a (s.getMm src)).mmxTouch).setRip nr
  | .mmovq dst src =>
      (s.setMm dst (s.getMm src)).setRip nr
  | .mmovqld dst ea =>
      let a := ea.addr s nr
      (s.setMm dst (s.readMem .q a)).setRip nr
  | .mmovqst ea src =>
      let a := ea.addr s nr
      ((s.writeMem .q a (s.getMm src)).mmxTouch).setRip nr
  -- ⭐⭐ D436 F5 (A): MOVDQ2Q writes the MMX register through `setMm` (the transition); MOVQ2DQ only READS one, so the
  -- transition is `mmxTouch` (read on silicon, D436 §12), and the XMM write is the legacy one (YMM 255:128 kept).
  | .mmovx toMm m x =>
      if toMm then (s.setMm m ((s.getXmm x).setWidth 64)).setRip nr
      else ((s.setXmm x ((s.getMm m).setWidth 128)).mmxTouch).setRip nr
  -- ⭐ D437 F2 (A): the fences and PAUSE change nothing a single-threaded model holds; RIP advances.
  | .hintop _ => s.setRip nr
  -- ⭐⭐ D437 F6 (A): HADDPS, `vhaddpsAll` of the destination and the source, under MXCSR.RC and through `withSimd`; the
  -- legacy write keeps YMM 255:128.
  | .vhaddps dst src =>
      let p := vhaddpsAll (mxcsrRC s.mxcsr) (s.getXmm dst) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  -- ⭐ D437 F9: PTEST writes the flags and nothing else.
  | .ptest dst src =>
      let d := s.getXmm dst
      let x := s.getXmm src
      (s.setFlags (ptestFlags ((x &&& d) == 0) ((x &&& ~~~d) == 0) s.flags)).setRip nr
  -- ⭐⭐ D438 F4: the string compares, through `pcmpstrStep`; the m128 carries NO alignment rule (D438 §10).
  | .pcmpstr k imm a b => pcmpstrStep k imm (s.getXmm a) (s.getXmm b) s nr
  | .pcmpstrm k imm a ea => pcmpstrStep k imm (s.getXmm a) (s.readMem128 (ea.addr s nr)) s nr
  -- ⭐⭐ D441 (b2): ROUND* (legacy), through `roundLane`; `setXmm` keeps YMM 255:128.
  | .vround dbl packed imm dst src =>
      let mode := roundMode imm s.mxcsr
      let p := if packed then roundPacked dbl mode (s.getXmm src) else roundScalar dbl mode (s.getXmm dst) (s.getXmm src)
      s.withSimd (roundFlags imm p.2) fun s => (s.setXmm dst p.1).setRip nr
  -- ⭐⭐ D441 (b3) — MPSADBW, PHMINPOSUW, the legacy blends (XMM0 the mask), XLATB; `setXmm` keeps YMM 255:128.
  | .mpsadbw imm dst src => (s.setXmm dst (mpsadbwLane (imm.toNat % 8) (s.getXmm dst) (s.getXmm src))).setRip nr
  | .phminposuw dst src => (s.setXmm dst (phminposuwRule (s.getXmm src))).setRip nr
  | .vblendvx k dst src => (s.setXmm dst (vblendvApply k (s.getXmm dst) (s.getXmm src) (s.getXmm .x0))).setRip nr
  | .xlat => (s.setReg .b .rax (s.readMem .b (s.getReg .q .rbx + (s.getReg .q .rax &&& 0xff)))).setRip nr
  -- ⭐⭐ D449 (b3b) — RCPPS / RCPSS / RSQRTPS (/ RSQRTSS), T-BOUND: the lanes through `Bound.boundPacked` (or lane 0 through
  -- `Bound.boundScalar`, bits 127:32 of the destination kept); `setXmm` keeps YMM 255:128. No flag and no MXCSR bit moves.
  | .vrcp rsq scalar dst src =>
      (s.setXmm dst (if scalar then Bound.boundScalar rsq (s.getXmm dst) (s.getXmm src)
                     else Bound.boundPacked rsq (s.getXmm src))).setRip nr

  -- ⭐⭐ D404 d1 (extended D404 d2 / D405–D414) — PACKED MMX BINARY OPERATIONS via `mmxApply`: low 64 bits of the
  -- zero-extended XMM function for lane-wise kinds and low unpacks, and 64-bit lane placement for `punpckh*`/`pack*`.
  -- Every kind `mmxTaken` does not name halts.
  | .mmbin k dst src =>
      if !k.mmxTaken then s.halt k.mmxStop
      else (s.setMm dst (mmxApply k (s.getMm dst) (s.getMm src))).setRip nr
  | .mmbinm k dst ea =>
      if !k.mmxTaken then s.halt k.mmxStop
      else
        let a := ea.addr s nr
        (s.setMm dst (mmxApply k (s.getMm dst) (s.readMem .q a))).setRip nr
  -- ⭐⭐ D406 — the MMX packed shifts by immediate: the XMM shift on the ZERO-EXTENDED register, low 64 bits kept (D406 §2:
  -- each lane reads only itself, so no bit above 63 reaches the result). Written through `setMm`, so the x87 touch is the
  -- one x86isa's `mmx-instruction-updates` makes (pshift.lisp:261).
  -- ⭐ D410 — EMMS: the tag word := FFFFH (all empty) and TOP := 0; the MMX registers kept. It differs from `Mmxs.touch`
  -- (tag 0, all valid; TOP 0) in the tag word only. ⛔ TOP := 0 is SILICON's word (hwprobe run 46404610508: AMD EPYC and
  -- Intel Core read TOP 0 after EMMS from TOP 7); x86isa's `x86-emms` keeps TOP (and never advances RIP), and D410 §1
  -- first read the EMMS page, which names no TOP, the same way.
  | .emms =>
      ({ s with mmx := { s.mmx with fpTag := 0xFFFF, fpTop := 0 } }).setRip nr
  -- ⭐ D444 — HLT at CPL 3: #GP(0), a FAULT (RIP stays, nothing changes); refereed by silicon (set AO). It asks for CPL 0
  -- and not for CPL ≤ IOPL. At CPL 0 the processor waits, with RIP past the HLT (D636 §3; the manual, and x86isa's text).
  | .hlt =>
      if s.sys.cpl = 0 then (s.setRip nr).halt (.byDesign "HLT at CPL 0: the processor waits for an interrupt")
      else s.halt (.byDesign "HLT outside CPL 0 (#GP(0))")
  -- ⭐ D448 — the CET pair with shadow stacks OFF (the declared environment), refereed by silicon (set AQ).
  | .rdssp _ => s.setRip nr
  | .incssp _ => s.halt (.byDesign "INCSSP with shadow stacks off (#UD)")
  | .mmshifti op w dst cnt =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands
          "there is no packed byte shift, and no psraq outside AVX-512")
      else
        (s.setMm dst ((vshiftApply op w ((s.getMm dst).setWidth 128) cnt.toNat).setWidth 64)).setRip nr
  -- ⭐⭐ D416 — the MMX packed shifts by a REGISTER or m64 count: D406's rule with the WHOLE 64-bit source as the count (the SDM's
  -- COUNT := SRC; `vshiftx` reads xmm[63:0] the same way). No alignment requirement at m64, as `mmbinm`. x86isa's handler is
  -- `X86-PS*-MM/M64-MMX` (D416 §6), whose macro calls `mmx-instruction-updates` once: the touch through `setMm`.
  | .mmshiftx op w dst src =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands
          "there is no packed byte shift, and no psraq outside AVX-512")
      else
        (s.setMm dst ((vshiftApply op w ((s.getMm dst).setWidth 128) (s.getMm src).toNat).setWidth 64)).setRip nr
  | .mmshiftm op w dst ea =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands
          "there is no packed byte shift, and no psraq outside AVX-512")
      else
        let a := ea.addr s nr
        (s.setMm dst ((vshiftApply op w ((s.getMm dst).setWidth 128) (s.readMem .q a).toNat).setWidth 64)).setRip nr
  -- ⭐⭐ D407 — pshufw: pshuflw's low quadword on the zero-extended source (D407 §2). The destination is not read.
  | .mmpshufw dst src sel =>
      (s.setMm dst ((vshufApply .lw ((s.getMm src).setWidth 128) sel).setWidth 64)).setRip nr
  | .mmpshufwm dst ea sel =>
      let a := ea.addr s nr
      (s.setMm dst ((vshufApply .lw ((s.readMem .q a).setWidth 128) sel).setWidth 64)).setRip nr
  -- ⭐⭐ D411 — pabsw: the XMM pabsw on the zero-extended source, low 64 bits kept (D411 §2). The destination is not read.
  | .mmabs dst src =>
      (s.setMm dst ((vabsApply .w ((s.getMm src).setWidth 128)).setWidth 64)).setRip nr
  | .mmabsm dst ea =>
      let a := ea.addr s nr
      (s.setMm dst ((vabsApply .w ((s.readMem .q a).setWidth 128)).setWidth 64)).setRip nr
  -- ⭐⭐ D411 — pmovmskb at `%mm`: the legacy byte-mask fold on the zero-extended source (D411 §2), a 32-bit GPR write
  -- (bits 63:32 zeroed). No MMX register is written, so the x87 touch is applied as `mmovqst` applies it; the processor
  -- referees that (D411 prediction 3).
  | .mmovmskb dst src =>
      ((s.setReg .d dst (pmovmskbLane ((s.getMm src).setWidth 128))).mmxTouch).setRip nr
  -- ⭐⭐ D412 — pshufb and palignr at `%mm`: their own 64-bit definitions (D412 §1), DEST read in both.
  | .mmpshufb dst src => (s.setMm dst (mmxShufb (s.getMm dst) (s.getMm src))).setRip nr
  | .mmpshufbm dst ea =>
      let a := ea.addr s nr
      (s.setMm dst (mmxShufb (s.getMm dst) (s.readMem .q a))).setRip nr
  | .mmpalignr dst src imm => (s.setMm dst (mmxAlignr (s.getMm dst) (s.getMm src) imm)).setRip nr
  | .mmpalignrm dst ea imm =>
      let a := ea.addr s nr
      (s.setMm dst (mmxAlignr (s.getMm dst) (s.readMem .q a) imm)).setRip nr
  -- ⭐⭐ D415 — pinsrw and pextrw at `%mm` (D415 §1): the four-word select; pinsrw writes `%mm` (the touch by `setMm`),
  -- pextrw a GPR at 32 bits (zero-extended) with the touch applied as `mmovmskb` applies it.
  | .mmpinsrw dst src imm =>
      if src.isImm then s.halt (.illegalOperands "pinsrw with an immediate source")
      else match src with
      | .reg _ true => s.halt (.illegalOperands "pinsrw's source is r32 or m16, never a high-byte register")
      | _ => (s.setMm dst (mmxInsrw (s.getMm dst) (s.readOperand .w nr src) imm)).setRip nr
  | .mmpextrw dst src imm => ((s.setReg .d dst (mmxExtrw (s.getMm src) imm)).mmxTouch).setRip nr
  -- ⭐⭐ D411 — movntq: `mmovqst`'s meaning (the non-temporal hint has no architectural effect here).
  | .mmovntq ea src =>
      let a := ea.addr s nr
      ((s.writeMem .q a (s.getMm src)).mmxTouch).setRip nr
  -- ⭐⭐ D432 — LDMXCSR / STMXCSR: `mxcsrMove`, shared with the VEX forms.
  | .mxcsr st ea => mxcsrMove st s (ea.addr s nr) nr

  -- ⭐⭐⭐ THE PACKED SHIFTS (SDM Vol. 2B), all three count shapes.  DEST is
  -- shifted lane-wise by ONE count; "Flags Affected: None".
  --
  -- ⛔ THE UNENCODABLE PAIRS ARE REFUSED HERE, in the shape `bitcnt` uses: a
  -- form with no encoding is `illegalOperands`, not a silent fallthrough, so the
  -- fidelity table cannot file a form this model has no opcode for as covered.
  -- `vshiftEncodable` is the table and `Tests/Coverage.lean` asserts its exact
  -- declined set.
  | .vshifti op w dst cnt =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands
          "there is no packed byte shift, and no psraq outside AVX-512")
      else
        (s.setXmm dst (vshiftApply op w (s.getXmm dst) cnt.toNat)).setRip nr

  -- ⚠️ `.toNat` OF THE LOW QUADWORD, NOT OF A TRUNCATED BYTE.  The count is all
  -- sixty-four bits (SDM Vol. 2B: "COUNT ← SRC[63:0]"), which is why
  -- `vshiftLane`'s guard has to survive a Nat of that size rather than merely be
  -- correct on small ones.
  | .vshiftx op w dst src =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands
          "there is no packed byte shift, and no psraq outside AVX-512")
      else
        let cnt := ((s.getXmm src).setWidth 64).toNat
        (s.setXmm dst (vshiftApply op w (s.getXmm dst) cnt)).setRip nr

  -- ⛔⛔ P2 BATCH 14 (D110) — THIS ARM HAD NO ALIGNMENT CHECK AND THE COMMENT
  -- HERE SAID THE ABSENCE WAS THE RULE.  It was a defect.  `psrlw xmm,m128` is
  -- SDM `Table 2-21, "Type 4 Class Exception Conditions"` — the same table as
  -- `pand` and as `movdqu`, and it is MOVDQU's entry that decides it: its
  -- operand *"may be unaligned to any alignment without causing a
  -- general-protection exception (#GP) to be generated"*.  An exemption is proof
  -- of the rule it exempts from, and the shifts are not exempted.
  --
  -- ⛔⛔ AND THE DEFECT WAS NOT INVISIBLE FOR WANT OF A VECTOR.  `psraw_m_disp`
  -- addressed `0x8(%rbx)` = 0x2008 — UNALIGNED — was added in the same commit as
  -- this arm, and PASSED at all 88 pre-states.  x86isa implements the 16-byte
  -- rule in one file of its tree and not in `pshift.lisp`, so the differential
  -- compared a model that should have faulted against an oracle that also does
  -- not fault.  ⇒ 🔑 TWO DEFECTS THAT CANCEL SURVIVE EVERY GREEN RUN THAT
  -- COMPARES THEM TO EACH OTHER, and a differential is blind to exactly the
  -- errors its two sides share.  The rule is a theorem
  -- (`vshiftm_unaligned_faults`) because nothing in the run could reach it.
  | .vshiftm op w dst ea =>
      if !(vshiftEncodable op w) then
        s.halt (.illegalOperands
          "there is no packed byte shift, and no psraq outside AVX-512")
      else
        let a := ea.addr s nr
        if !aligned16 a then
          s.halt (.byDesign
            "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
        else
          let cnt := ((s.readMem128 a).setWidth 64).toNat
          (s.setXmm dst (vshiftApply op w (s.getXmm dst) cnt)).setRip nr

  -- ⭐ `pslldq` / `psrldq`: the WHOLE REGISTER, by BYTES.  No lane width, no
  -- encodability table — both forms exist and the only count shape is the
  -- immediate.
  | .vshiftdq left dst cnt =>
      (s.setXmm dst (vshiftdqApply left (s.getXmm dst) cnt.toNat)).setRip nr

  -- ⭐⭐⭐ P2 BATCH 14 — THE PERMUTE GROUP.  ⚠️ `s.getXmm src`, NEVER `s.getXmm
  -- dst`: the destination's old value is not read, at either shape.
  | .vshuf k dst src sel =>
      (s.setXmm dst (vshufApply k (s.getXmm src) sel)).setRip nr

  -- ⛔ AND THE SAME 16-BYTE `#GP` THE SHIFT ARM NOW CARRIES.  `Op.vshufm`'s
  -- docstring has the SDM chain; this is the branch it names.
  | .vshufm k dst ea sel =>
      let a := ea.addr s nr
      if !aligned16 a then
        s.halt (.byDesign
          "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else (s.setXmm dst (vshufApply k (s.readMem128 a) sel)).setRip nr

  -- ⭐⭐⭐ P2 BATCH 37 — THE TWO-SOURCE SHUFFLES.  ⚠️ THE DESTINATION IS READ:
  -- `s.getXmm dst` appears as the FIRST argument, and it is not decoration —
  -- lanes 0-1 of the result come from it.  Every other shuffle arm above
  -- overwrites its destination without consulting it.
  | .vshufp k dst src sel =>
      (s.setXmm dst (vshufpApply k (s.getXmm dst) (s.getXmm src) sel)).setRip nr

  -- ⛔ AND THE SAME 16-BYTE `#GP` (D110).  ⚠️ The MEMORY operand is the SOURCE,
  -- so the destination register is still read for lanes 0-1.
  | .vshufpm k dst ea sel =>
      let a := ea.addr s nr
      if !aligned16 a then
        s.halt (.byDesign
          "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else (s.setXmm dst (vshufpApply k (s.getXmm dst) (s.readMem128 a) sel)).setRip nr

  -- ⭐ D336 (V1b): PSHUFB, PALIGNR, PINSRD/Q, PEXTRD/Q.  x86isa refuses all six;
  -- `hwprobe/` referees them.  ⚠️ PSHUFB and PALIGNR READ THE DESTINATION
  -- (`s.getXmm dst` is an argument); their m128 shapes carry the Type-4 16-byte
  -- `#GP` (D110).  PINSRD/Q's m32/m64 is Type 5 and has no alignment check.
  | .vshufb dst src =>
      (s.setXmm dst (vshufbApply (s.getXmm dst) (s.getXmm src))).setRip nr
  | .vshufbm dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then
        s.halt (.byDesign
          "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else (s.setXmm dst (vshufbApply (s.getXmm dst) (s.readMem128 a))).setRip nr
  | .valignr dst src imm =>
      (s.setXmm dst (valignrApply (s.getXmm dst) (s.getXmm src) imm)).setRip nr
  | .valignrm dst ea imm =>
      let a := ea.addr s nr
      if !aligned16 a then
        s.halt (.byDesign
          "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else (s.setXmm dst (valignrApply (s.getXmm dst) (s.readMem128 a) imm)).setRip nr
  -- ⭐ D415: every width (pinsrb/pinsrw/pinsrd/pinsrq). The source is r32/r64 or memory: a high-byte register names no
  -- encoding of these instructions, so it is refused, as an immediate is.
  | .vinsr sz dst src imm =>
      if src.isImm then s.halt (.illegalOperands "pinsr* with an immediate source")
      else match src with
      | .reg _ true => s.halt (.illegalOperands "pinsr*'s source is r32/r64 or memory, never a high-byte register")
      | _ => (s.setXmm dst (vinsrApply sz (s.getXmm dst) (s.readOperand sz nr src) imm)).setRip nr
  -- ⭐ D415: every width. At a register the lane is written at 32 bits (64 for `.q`), so a narrow lane ZERO-EXTENDS
  -- ("the upper bits of r32 or r64 are zeroed"); at memory it is written at its own width.
  -- D437 F8: `ps` (EXTRACTPS) is the spelling only.
  | .vextr _ sz dst src imm =>
      if dst.isImm then s.halt (.illegalOperands "pextr* with an immediate destination")
      else match dst with
      | .reg _ true => s.halt (.illegalOperands "pextr*'s destination is r32/r64 or memory, never a high-byte register")
      | .reg r false => (s.setReg (match sz with | .q => .q | _ => .d) r (vextrApply sz (s.getXmm src) imm)).setRip nr
      | _ => (s.writeOperand sz nr dst (vextrApply sz (s.getXmm src) imm)).setRip nr

  -- ⭐ D338 (V2): SHA256MSG1, SHA256MSG2, SHA256RNDS2.  x86isa refuses all three;
  -- `hwprobe/` referees them.  ⚠️ ALL THREE READ THE DESTINATION (SRC1), and RNDS2
  -- reads XMM0 as well — read here BEFORE the write, so `dst = .x0` reads the old
  -- value as the SDM's Operation does.  The m128 shape carries the Type-4 16-byte `#GP`.
  | .vsha k dst src =>
      (s.setXmm dst (shaApply k (s.getXmm dst) (s.getXmm src) (s.getXmm .x0))).setRip nr
  | .vsham k dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then
        s.halt (.byDesign
          "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else (s.setXmm dst (shaApply k (s.getXmm dst) (s.readMem128 a) (s.getXmm .x0))).setRip nr

  -- ⭐⭐⭐ P2 BATCH 15 — THE PACKED BINARY GROUP AT A MEMORY SOURCE.
  --
  -- ⚠️ THE OPERAND ORDER IS `dst` THEN `mem`, AND IT IS NOT SYMMETRIC.  Eleven of
  -- the nineteen operations commute, and the eight that do not — `psub*` and the
  -- eight unpacks — would be silently wrong the other way round: `vbinApply`'s
  -- unpack arm takes `a` as the DESTINATION, whose lane goes LOW in each pair.
  -- Measured against the oracle at all 88 pre-states before this line was
  -- written, at every one of the nineteen.
  --
  -- ⛔ AND THE SAME 16-BYTE `#GP` AS `vshufm` AND `vshiftm` (D110).  Here it is
  -- the first such branch in this repository that a RUN can check: x86isa
  -- implements the rule for `pand`/`por`/`pxor` (`logical.lisp`), so at those
  -- three an unaligned address makes BOTH models refuse and `bothRefused` reports
  -- agreement.  At the remaining kinds here the oracle still executes (D478 later
  -- added six FP memory forms where x86isa also refuses unaligned).
  | .vbinm k dst ea =>
      let a := ea.addr s nr
      if !k.xmmTaken then s.halt k.xmmStop
      else if !aligned16 a then
        s.halt (.byDesign
          "a Type-4 128-bit memory operand at an address that is not 16-byte aligned (#GP(0))")
      else
        let b := s.readMem128 a
        let go := fun (s : Cpu) => (s.setXmm dst (vbinApply k (s.getXmm dst) b)).setRip nr
        -- ⭐ D432 §12: as `vbin`, only the float kinds enter `withSimd`.
        if k.isMinMax then s.withSimd (vbinFlags k (s.getXmm dst) b) go else go s

  | .vstore k ea src =>
      let a := ea.addr s nr
      if k.aligned && !aligned16 a then
        s.halt (.byDesign "an aligned 128-bit move at an address that is not 16-byte aligned (#GP(0))")
      -- ⭐ D428: a load-only kind has no store form (`VMovKind.loadOnly`).
      else if k.loadOnly then s.halt (.illegalOperands s!"{k.mnemonic} has no store form")
      else (s.writeMem128 a (s.getXmm src)).setRip nr

  -- MOV (SDM Vol. 2A, MOV): "Flags Affected: None."
  | .mov sz dst src =>
      if !wellFormed2 dst src then s.halt (.illegalOperands "mov: two memory operands")
      else
        let v := s.readOperand sz nr src
        (s.writeOperand sz nr dst v).setRip nr

  -- ADD SUB AND OR XOR CMP TEST (SDM Vol. 2A, each entry's "Flags Affected").
  | .bin k sz dst src =>
      if !wellFormed2 dst src then s.halt (.illegalOperands "two memory operands")
      else
        let a := s.readOperand sz nr dst
        let b := s.readOperand sz nr src
        match k with
        | .add =>
            let res := Flags.addResult sz a b
            let s := s.setFlags (Flags.add sz a b s.flags)
            (s.writeOperand sz nr dst res).setRip nr
        | .sub =>
            let res := Flags.subResult sz a b
            let s := s.setFlags (Flags.sub sz a b s.flags)
            (s.writeOperand sz nr dst res).setRip nr
        -- ADC / SBB (SDM Vol. 2A).  ⚠️ The carry is read from the INCOMING
        -- flags, before any of them are written: `s.flags.cf`, not the flags of
        -- the state being built.  Reading it after would make the instruction
        -- depend on its own output.
        | .adc =>
            let cin := s.flags.cf
            let res := Flags.adcResult sz a b cin
            let s := s.setFlags (Flags.adc sz a b cin s.flags)
            (s.writeOperand sz nr dst res).setRip nr
        | .sbb =>
            let cin := s.flags.cf
            let res := Flags.sbbResult sz a b cin
            let s := s.setFlags (Flags.sbb sz a b cin s.flags)
            (s.writeOperand sz nr dst res).setRip nr
        -- CMP is SUB with the result DISCARDED (SDM Vol. 2A, CMP).
        | .cmp =>
            (s.setFlags (Flags.sub sz a b s.flags)).setRip nr
        | .and =>
            let res := Value.trunc sz (a &&& b)
            let (afU, s) := s.undefBit          -- SDM: "the AF flag is undefined"
            let s := s.setFlags (Flags.logic sz res afU s.flags)
            (s.writeOperand sz nr dst res).setRip nr
        | .or =>
            let res := Value.trunc sz (a ||| b)
            let (afU, s) := s.undefBit
            let s := s.setFlags (Flags.logic sz res afU s.flags)
            (s.writeOperand sz nr dst res).setRip nr
        | .xor =>
            let res := Value.trunc sz (a ^^^ b)
            let (afU, s) := s.undefBit
            let s := s.setFlags (Flags.logic sz res afU s.flags)
            (s.writeOperand sz nr dst res).setRip nr
        -- TEST is AND with the result DISCARDED (SDM Vol. 2A, TEST).
        | .test =>
            let res := Value.trunc sz (a &&& b)
            let (afU, s) := s.undefBit
            (s.setFlags (Flags.logic sz res afU s.flags)).setRip nr

  -- INC DEC NEG NOT (SDM Vol. 2A; note INC/DEC do NOT touch CF, and NOT touches
  -- no flag at all).
  | .un k sz dst =>
      let a := s.readOperand sz nr dst
      match k with
      | .inc =>
          let res := Flags.addResult sz a 1
          let s := s.setFlags (Flags.inc sz a s.flags)
          (s.writeOperand sz nr dst res).setRip nr
      | .dec =>
          let res := Flags.subResult sz a 1
          let s := s.setFlags (Flags.dec sz a s.flags)
          (s.writeOperand sz nr dst res).setRip nr
      | .neg =>
          let res := Flags.subResult sz 0 a
          let s := s.setFlags (Flags.neg sz a s.flags)
          (s.writeOperand sz nr dst res).setRip nr
      | .not =>
          -- SDM Vol. 2A, NOT: "Flags Affected: None."
          let res := Value.trunc sz (~~~a)
          (s.writeOperand sz nr dst res).setRip nr

  -- SHL SHR (SDM Vol. 2A).  Count 0 (AFTER masking) affects no flag.
  | .shift k sz dst amt =>
      let cnt : BitVec 8 :=
        match amt with
        | .imm8 v => v
        | .cl => (s.getReg .b .rcx).setWidth 8
      let n := Flags.shiftCount sz cnt
      let a := s.readOperand sz nr dst
      let res : Val :=
        match k with
        | .shl => Value.trunc sz (a <<< n)
        | .shr => (Value.trunc sz a) >>> n
        -- SAR (SDM Vol. 2A, SAL/SAR/SHL/SHR): the vacated bits take the SIGN.
        | .sar => Value.sar sz a n
      if n = 0 then
        -- "If the count is 0, the flags are not affected."  The destination is
        -- still written back (the instruction is a read-modify-write), with the
        -- value it already had.
        (s.writeOperand sz nr dst res).setRip nr
      else
        -- THREE draws, in the fixed order CF, OF, AF.  See the file header.
        let (cfU, s) := s.undefBit
        let (ofU, s) := s.undefBit
        let (afU, s) := s.undefBit
        let s := s.setFlags (Flags.shiftFlags k sz a res n cfU ofU afU s.flags)
        (s.writeOperand sz nr dst res).setRip nr

  -- ROL ROR RCL RCR (SDM Vol. 2A).  ONE oracle draw (OF) whenever the masked
  -- count is non-zero, drawn whether or not it is needed — the same discipline
  -- the shifts follow, and for the same reason: the cursor must be a function
  -- of the instruction stream alone.  A masked count of zero touches nothing.
  | .rot k sz dst amt =>
      let cnt : BitVec 8 :=
        match amt with
        | .imm8 v => v
        | .cl => (s.getReg .b .rcx).setWidth 8
      let n := Flags.rotMasked sz cnt
      let t := Flags.rotReduced k sz n
      let a := s.readOperand sz nr dst
      let res := Flags.rotResult k sz a s.flags.cf t
      if n = 0 then
        (s.writeOperand sz nr dst res).setRip nr
      else
        let (ofU, s) := s.undefBit
        let s := s.setFlags (Flags.rotFlags k sz a res n t ofU s.flags)
        (s.writeOperand sz nr dst res).setRip nr

  -- BT / BTS / BTR / BTC (SDM Vol. 2A).  ⚠️ ZF IS THE ONLY ARITHMETIC FLAG THAT
  -- SURVIVES: "the ZF flag is unaffected... the OF, SF, AF and PF flags are
  -- undefined".  Four oracle draws, in the fixed order PF, AF, SF, OF.
  --
  -- ⭐⭐ THE BIT STRING (D331, reversing D23's decline): a MEMORY base with a
  -- REGISTER offset is not a bit inside the addressed operand.  The offset is a
  -- SIGNED integer of the operand size, and the bit is bit `offset AND 7` of the
  -- byte at `EA + (offset SAR 3)` (SDM Vol. 2A §3.1.1.9 and Table 3-2: bit
  -- `offset MOD 8` of the byte at `BitBase + offset DIV 8`, DIV rounding toward
  -- negative infinity).  ONE BYTE is read and, for BTS/BTR/BTC, written back.
  -- The SDM lets the processor access the operand-size unit that contains it;
  -- that changes which addresses must be accessible and never the result, and
  -- the only access condition this model has is canonicity, checked on the byte
  -- it touches.  ⛔ The `abs` in x86isa's bit number is WRONG for a negative
  -- offset (D331; declared in `knownDivergences`, per state).
  | .bit k sz (.mem ea) (.reg r h8) =>
      let o := s.getReg sz r h8
      let ba := bitStringByte s sz ea r h8 nr
      if !canonical ba then
        s.halt (.unimplemented "non-canonical bit-string byte address (#GP(0) in hardware)")
      else
        let a := s.readMem .b ba
        let n := o.toNat % 8
        let bit := a.getLsbD n
        let res : Val :=
          match k with
          | .bt  => a
          | .bts => Value.trunc .b (a ||| (BitVec.ofNat 64 1 <<< n))
          | .btr => Value.trunc .b (a &&& ~~~(BitVec.ofNat 64 1 <<< n))
          | .btc => Value.trunc .b (a ^^^ (BitVec.ofNat 64 1 <<< n))
        let (pfU, s) := s.undefBit
        let (afU, s) := s.undefBit
        let (sfU, s) := s.undefBit
        let (ofU, s) := s.undefBit
        let s := s.setFlags { s.flags with
          cf := bit, pf := pfU, af := afU, sf := sfU, of := ofU }
        match k with
        | .bt => s.setRip nr
        | _ => (s.writeMem .b ba res).setRip nr
  -- Every other operand pair takes the offset MODULO the operand width, which is
  -- what the SDM specifies for a register destination and for an immediate
  -- offset.
  | .bit k sz dst off =>
      let a := s.readOperand sz nr dst
      let n := (s.readOperand sz nr off).toNat % sz.bits
      let bit := a.getLsbD n
      let res : Val :=
        match k with
        | .bt  => a
        | .bts => Value.trunc sz (a ||| (BitVec.ofNat 64 1 <<< n))
        | .btr => Value.trunc sz (a &&& ~~~(BitVec.ofNat 64 1 <<< n))
        | .btc => Value.trunc sz (a ^^^ (BitVec.ofNat 64 1 <<< n))
      let (pfU, s) := s.undefBit
      let (afU, s) := s.undefBit
      let (sfU, s) := s.undefBit
      let (ofU, s) := s.undefBit
      let s := s.setFlags { s.flags with
        cf := bit, pf := pfU, af := afU, sf := sfU, of := ofU }
      match k with
      -- BT writes nothing, exactly as `cmp` does.
      | .bt => s.setRip nr
      | _ => (s.writeOperand sz nr dst res).setRip nr

  -- LEA (SDM Vol. 2A, LEA): computes the effective address and writes it under
  -- the ordinary register-width rules, so `lea eax, [...]` zero-extends.
  -- "Flags Affected: None."
  | .lea sz dst ea =>
      -- ⛔ `Ea.offset`, NOT `Ea.addr`: LEA writes the effective address and no
      -- segment base is added to it (SDM Vol. 2A, LEA).  P2 item 1.
      ((s.setReg sz dst (ea.offset s nr)).setRip nr)

  -- PUSH POP (SDM Vol. 2A).  "Flags Affected: None."
  | .push sz src =>
      -- the value is read BEFORE RSP moves, so `push rsp` pushes the OLD RSP.
      let v := s.readOperand sz nr src
      (s.push sz v).setRip nr
  | .pop sz dst =>
      -- RSP is incremented BEFORE the destination's effective address is
      -- computed (SDM Vol. 2A, POP: the address is computed after the
      -- increment), and a `pop rsp` therefore ends with the LOADED value.
      let (v, s) := s.popValue sz
      (s.writeOperand sz nr dst v).setRip nr

  -- JMP Jcc CALL (SDM Vol. 2A).  "Flags Affected: None" for all three.
  | .jmp t =>
      match t with
      | .rel d => s.setRipChecked (nr + d)
      | .indirect o => s.setRipChecked (s.readOperand .q nr o)
  | .jcc c d =>
      if c.eval s.flags then s.setRipChecked (nr + d) else s.setRip nr
  -- JRCXZ / JECXZ (SDM Vol. 2A, JCC).  ⚠️ THE ONLY BRANCH WHOSE CONDITION IS A
  -- REGISTER, and the width of the register it reads is what the address-size
  -- prefix selects: `jecxz` tests ECX — the LOW 32 BITS — and `jrcxz` tests all
  -- of RCX.  A model that read the same width for both is wrong exactly when
  -- RCX's upper half is non-zero and its lower half is zero, which is one point
  -- in the state space and is this batch's planted hard half.
  -- "Flags Affected: None."
  | .jcxz addr32 d =>
      let c := if addr32 then Value.trunc .d (s.regs.get .rcx) else s.regs.get .rcx
      if c == 0 then s.setRipChecked (nr + d) else s.setRip nr
  -- SETcc (SDM Vol. 2A, SETcc): ONE BYTE, 1 or 0.  "Flags Affected: None."
  | .setcc c dst =>
      (s.writeOperand .b nr dst (if c.eval s.flags then 1 else 0)).setRip nr

  -- CMOVcc (SDM Vol. 2A, CMOVcc).  ⚠️ THE WRITE IS UNCONDITIONAL; only the
  -- VALUE is conditional.  On a false condition the destination is rewritten
  -- with what it already held — which is a no-op at widths w and q and is NOT
  -- one at width d, where the write zero-extends and clears the upper half
  -- (SDM Vol. 1 §3.4.1.1).  Writing this as "if the condition holds, move" is
  -- the natural mistake and it is wrong on exactly the 32-bit forms.
  | .cmov c sz dst src =>
      let v := if c.eval s.flags then s.readOperand sz nr src else s.getReg sz dst
      ((s.setReg sz dst v).setRip nr)

  -- ══ P1 BATCH 10 ═══════════════════════════════════════════════════════
  -- The width-changing and two-destination moves.  NOT ONE OF THEM TOUCHES A
  -- FLAG (SDM Vol. 2A: "Flags Affected: None" on every entry in this block), so
  -- there is not one oracle draw in the whole batch — which makes every
  -- disagreement it can produce a DATA-path disagreement.

  -- MOVZX / MOVSX / MOVSXD (SDM Vol. 2A).  Read at `ssz`, extend to 64, write
  -- at `dsz` under the ordinary register-width rules.  The write is what makes
  -- `movzbl` clear the upper half of RAX and `movzbw` preserve it: the
  -- extension is the same computation in both, and `setReg dsz` is the only
  -- thing that differs.
  | .movx k dsz ssz dst src =>
      let v := s.readOperand ssz nr src
      let e := match k with
        | .zero => Value.zext ssz v
        | .sign => Value.sext ssz v
      ((s.setReg dsz dst e).setRip nr)

  -- CBW/CWDE/CDQE and CWD/CDQ/CQO (SDM Vol. 2A).  ⚠️ THE SECOND TRIO IS THE
  -- FIRST THING IN THIS MODEL TO WRITE A REGISTER OTHER THAN THE ONE ITS
  -- OPERANDS NAME: it fills rDX with the accumulator's sign and leaves the
  -- accumulator alone.  And `cltd`'s write is 32 bits wide, so it CLEARS
  -- RDX's upper half — invisible unless the pre-state put something there,
  -- which is why `mkPre` now gives RDX a value (docs/DECISIONS.md D26).
  | .cext k =>
      let a := s.regs.get .rax
      match k with
      | .cbw  => ((s.setReg .w .rax (Value.sext .b a)).setRip nr)
      | .cwde => ((s.setReg .d .rax (Value.sext .w a)).setRip nr)
      | .cdqe => ((s.setReg .q .rax (Value.sext .d a)).setRip nr)
      | .cwd  => ((s.setReg .w .rdx (if Value.msb .w a then Size.mask .w else 0)).setRip nr)
      | .cdq  => ((s.setReg .d .rdx (if Value.msb .d a then Size.mask .d else 0)).setRip nr)
      | .cqo  => ((s.setReg .q .rdx (if Value.msb .q a then Size.mask .q else 0)).setRip nr)

  -- XCHG (SDM Vol. 2A).  ⚠️ BOTH VALUES ARE READ BEFORE EITHER IS WRITTEN.
  -- With two distinct registers the order does not matter; with the SAME
  -- register twice it is the difference between a swap and a clobber.
  --
  -- ⛔ READING FIRST DOES NOT SETTLE THE ADDRESS (D676).  This said that it did,
  -- for a memory operand whose base is the other operand.  `writeOperand` forms
  -- the address again, from the state it is given, so the memory is written
  -- while the registers are still the old ones, whichever operand it is.
  --
  -- ⭐⭐ P2 ITEM 2 UN-DECLINED THE MEMORY FORMS, AND THE CHANGE IS ONE DELETED
  -- BRANCH.  D25 refused `xchg` at memory because its implicit LOCK is an
  -- atomicity claim and the model had no vocabulary to make it.  `Ea.lock` is
  -- that vocabulary: the model now RECORDS that the access is architecturally
  -- atomic and states, in `TRUSTBASE.md`, that atomicity has no observable
  -- consequence in a single-threaded step semantics and is carried rather than
  -- verified.  ⛔ The distinction that matters: the model no longer says
  -- "I cannot describe this instruction"; it says "here is the instruction, and
  -- here is the property of it I am not checking."  Two DIFFERENT roster rows
  -- (`xchg m,r` and `xchg r,m`) came back in D76, and no others — the four `bt`-family
  -- `m,r` rows beside them had been declined for signed BIT-STRING addressing (D23)
  -- and were later modelled separately in D331.
  --
  -- ⚠️ NO `lock` FLAG IS REQUIRED ON THE `Ea`.  With a memory operand `xchg`
  -- asserts LOCK whether or not the prefix is written (SDM Vol. 2A, XCHG), so
  -- both spellings are the same instruction and `Op.lockable` answers true for
  -- either.  An immediate still cannot be a destination at all.
  | .xchg sz a b =>
      if a.isImm || b.isImm then
        s.halt (.illegalOperands "xchg: immediate operand")
      else if !wellFormed2 a b then
        s.halt (.illegalOperands "xchg: two memory operands")
      else
        let va := s.readOperand sz nr a
        let vb := s.readOperand sz nr b
        -- ⛔ D676: THE MEMORY OPERAND IS WRITTEN FIRST. Its address belongs to the state before the instruction, and `writeOperand`
        -- forms it from the state that it is given: with the register first, `xchg %rbx, (%rbx)` read here as (reg, mem) stored at the
        -- address that it had just loaded.
        match b with
        | .mem _ => (((s.writeOperand sz nr b va).writeOperand sz nr a vb).setRip nr)
        | _ => (((s.writeOperand sz nr a vb).writeOperand sz nr b va).setRip nr)

  -- BSWAP (SDM Vol. 2A).  ⛔ "the result of BSWAP with a 16-bit operand size is
  -- undefined" — so this model REFUSES `.b` and `.w` rather than answering.
  -- The undefined-bit oracle is the wrong instrument here: it says "this model
  -- declines to commit to these BITS", and what the SDM declines to define is
  -- the whole RESULT.  D25.
  | .bswap sz dst =>
      match sz with
      | .d | .q => ((s.setReg sz dst (Value.bswap sz (s.getReg sz dst))).setRip nr)
      | _ => s.halt (.unimplemented "bswap at a 16-bit or 8-bit operand size (SDM: undefined)")

  -- ══ P1 BATCH 11 ═══════════════════════════════════════════════════════
  -- The loop group and the flag-control singles.  Between them they are the
  -- batch's whole shape: the loops write a REGISTER and read a flag but write
  -- none, and the flag-control singles write ONE FLAG BIT and nothing else.

  -- LOOP / LOOPE / LOOPNE (SDM Vol. 2A, LOOP/LOOPcc).  "Flags Affected: None."
  --
  -- ⚠️ THE ORDER IS DECREMENT, THEN TEST, AND THE WRITE-BACK IS UNCONDITIONAL.
  -- ACL2 x86isa's `x86-loop` writes the decremented counter on BOTH the taken
  -- and the not-taken path, and its branch condition reads the DECREMENTED
  -- value; the SDM says the same ("Each time the LOOP instruction is executed,
  -- the count register is decremented, then checked for 0").  A model that
  -- tested the incoming counter is wrong at exactly two points — a counter of 1
  -- (which must FALL THROUGH after decrementing to 0) and a counter of 0 (which
  -- must BRANCH, having wrapped to all-ones) — and right everywhere else.
  --
  -- ⚠️ AND `addr32` IS A WIDTH ON BOTH THE READ AND THE WRITE.  With the prefix
  -- the counter is ECX, the decrement wraps at 32 bits, and the write-back
  -- zero-extends and clears RCX's upper half.  Reading ECX but writing RCX — or
  -- writing 32 bits but wrapping at 64 — are both invisible unless the upper
  -- half is non-zero AND the low half is at its boundary.
  | .loop k addr32 d =>
      let sz : Size := if addr32 then .d else .q
      -- ZF is read from the INCOMING flags; nothing here writes a flag, but the
      -- counter write-back is sequenced first below, so naming it now is what
      -- makes the independence explicit rather than accidental.
      let zf := s.flags.zf
      let cnt := s.getReg sz .rcx
      let cnt' := Value.trunc sz (cnt - 1)
      -- the write-back happens on BOTH paths, so it is sequenced before the test
      let s := s.setReg sz .rcx cnt'
      let taken :=
        match k with
        | .loop   => cnt' != 0
        | .loope  => cnt' != 0 && zf
        | .loopne => cnt' != 0 && !zf
      if taken then s.setRipChecked (nr + d) else s.setRip nr

  -- CLC / STC / CMC / CLD / STD (SDM Vol. 2A).  Each writes ONE flag; "all
  -- other flags are unaffected" (ACL2 x86isa `x86-cmc/clc/stc/cld/std` says the
  -- same, one `!flgi` per opcode).  ⭐ `cld` and `std` are the ONLY writers of
  -- `df` in this model, and `df` is the one flag the comparator has been
  -- diffing since P0 with nothing able to move it.  D27.
  | .flagop k =>
      let f := s.flags
      let f := match k with
        | .clc => { f with cf := false }
        | .stc => { f with cf := true }
        | .cmc => { f with cf := !f.cf }
        | .cld => { f with df := false }
        | .std => { f with df := true }
      (s.setFlags f).setRip nr
  | .sysflag k => stepSysFlag s nr k
  | .env k => stepEnv s nr k

  -- ── P1 BATCH 12 ───────────────────────────────────────────────────────────
  -- NOP (SDM Vol. 2A).  "Flags Affected: None", no register altered, and — for
  -- the multi-byte form — "does not issue a memory operation".  ⚠️ THE OPERAND
  -- IS DELIBERATELY NOT READ.  `nop (%rbx)` must not fault, must not touch the
  -- watched window, and must not depend on what the window holds; reading it
  -- "harmlessly" would still be wrong, because a read from an unmapped page is
  -- a fault in hardware and the whole point of the form is that it is inert.
  | .nop _ => s.setRip nr
  -- ENDBR64 (D347): a NOP on every piece of state this model carries (SDM Vol. 2A p. 3-288).
  | .endbr64 => s.setRip nr

  -- UD2 (SDM Vol. 2A): "Generates an invalid opcode exception."  ⭐ THIS IS THE
  -- ONE HALT THAT IS A MODELLED ANSWER RATHER THAN A DECLINED ONE, which is why
  -- it carries `byDesign` and not `unimplemented`: the record's `refused=1` says
  -- the same thing x86isa's `#UD` fault says, and the two models AGREE.
  | .ud2 => s.halt (.byDesign "ud2: #UD is the instruction's meaning")
  -- T0 of system mode (D635). UD1 is a FAULT, as UD2 is: RIP stays at the instruction, and its ModR/M operand is
  -- never read. INT3 is a TRAP: #BP is delivered with RIP past it (SDM Vol. 3A 6.5, "Trap"), so RIP moves first.
  -- ⚠️ x86isa refuses both, and `bothRefused` compares nothing after a refusal, so the differential cannot see this
  -- difference; silicon's saved RIP can (D635 P2).
  | .ud1 _ => s.halt (.byDesign "ud1: #UD is the instruction's meaning")
  | .int3 => (s.setRip nr).halt (.byDesign "int3: #BP, a trap, delivered with RIP past it")

  -- RET near (SDM Vol. 2A, RET).  "Flags Affected: None."
  --
  -- ⚠️ THE CANONICAL CHECK COMES FIRST, AND RSP DOES NOT MOVE IF IT FAILS —
  -- the same discipline `call` was forced into by its first differential run.
  -- x86isa raises #GP(0) on the target before committing the pop, so a refused
  -- `retq` that had already incremented RSP would disagree on `rsp` as well as
  -- on `rip`, and the disagreement on `rsp` is the one that says the ORDER is
  -- observable rather than an implementation detail.
  | .ret =>
      let sp := s.regs.get .rsp
      let tgt := s.readMem .q sp
      if canonical tgt then
        { s.setReg .q .rsp (sp + 8) with rip := tgt }
      else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")

  -- LEAVE (SDM Vol. 2A): "Set RSP to RBP, then POP RBP."  Written as those two
  -- steps in that order rather than as one closed form, because the order is
  -- the instruction: the POP reads from the NEW RSP (that is, from RBP), and a
  -- model that popped first would read the caller's stack instead of the
  -- frame's.  "Flags Affected: None."
  | .leave =>
      let s := s.setReg .q .rsp (s.regs.get .rbp)
      let (v, s) := s.popValue .q
      (s.setReg .q .rbp v).setRip nr

  -- ══ P1 BATCH 13 ═══════════════════════════════════════════════════════
  -- The flagless shifts and the byte-swapping move.  Both are forms whose
  -- RESULT this model already knew how to compute — `Flags.shiftCount` and the
  -- three shift expressions came from batches 7/8, `Value.byteRev` from batch
  -- 10 — and whose content is entirely in what they do NOT do.

  -- SARX / SHLX / SHRX (SDM Vol. 2A).  "Flags Affected: None."
  --
  -- ⭐ THE SAME COUNT MASK AS `.shift`, AND IT IS THE SAME SENTENCE OF THE SDM:
  -- "the count is masked to 5 bits (or 6 bits with a 64-bit operand)".  So
  -- `Flags.shiftCount` is called here rather than re-derived — a second copy of
  -- the mask would be a second place for the 5/6 split to be wrong, and the
  -- split is the part of a shift that is easy to get wrong.
  --
  -- ⚠️ THE COUNT IS READ AT WIDTH `.b` AND NOT AT `sz`, and that is not a
  -- shortcut: the mask keeps at most six bits, and the low six bits of a
  -- register are the low six bits of its low byte whatever the operand size.
  -- Reading the count at `sz` would be equally correct and would say something
  -- false about where the count comes from — the count register's width is not
  -- the operand's width.
  --
  -- ⛔ AND THERE IS NO `n = 0` BRANCH, unlike `.shift`.  `.shift` needs one
  -- because "if the count is 0, the flags are not affected"; this form affects
  -- no flags at any count, so a zero count is an ordinary case that copies the
  -- source to the destination — and the destination write still ZERO-EXTENDS at
  -- `.d`, so `shlxl` with a count of zero is observably not a no-op.
  | .shiftx k sz dst src cnt =>
      match sz with
      | .d | .q =>
          let n := Flags.shiftCount sz ((s.getReg .b cnt).setWidth 8)
          let a := s.readOperand sz nr src
          let res : Val :=
            match k with
            | .shl => Value.trunc sz (a <<< n)
            | .shr => (Value.trunc sz a) >>> n
            | .sar => Value.sar sz a n
          (s.setReg sz dst res).setRip nr
      | _ => s.halt (.illegalOperands
          "sarx/shlx/shrx at an 8- or 16-bit operand size (VEX.W selects 32 or 64 only)")

  -- MOVBE (SDM Vol. 2A).  "Flags Affected: None."
  --
  -- ⚠️ THE REVERSAL IS AT THE OPERAND WIDTH, NOT AT 64 BITS.  `movbew` reverses
  -- TWO bytes, `movbel` four, `movbeq` eight — and the destination write then
  -- applies the ordinary width rule on top, so `movbel` zero-extends and
  -- `movbew` merges (SDM Vol. 1 §3.4.1.1).  A model that reversed eight bytes
  -- and truncated would be wrong at both narrow widths and right at `.q`.
  --
  -- ⛔ EXACTLY ONE MEMORY OPERAND.  Both encodings put the memory operand in
  -- ModR/M's r/m field, so `movbe r, r` has no encoding; declining is the same
  -- refusal `wellFormed2` makes for two memory operands, one direction further.
  | .movbe sz dst src =>
      if !(dst.isMem != src.isMem) || dst.isImm || src.isImm then
        s.halt (.illegalOperands "movbe requires exactly one memory operand")
      else match sz with
      | .w | .d | .q =>
          let a := s.readOperand sz nr src
          (s.writeOperand sz nr dst (Value.bswap sz a)).setRip nr
      | .b => s.halt (.illegalOperands "movbe at an 8-bit operand size (no encoding)")

  -- POPCNT (SDM Vol. 2B) · LZCNT/TZCNT · BSF/BSR · BLSI (SDM Vol. 2A).
  --
  -- ⭐⭐ D346 (2026-10-17): BSF AND BSR AT A ZERO SOURCE LEAVE THE DESTINATION
  -- UNMODIFIED.  SDM 253666-093US Vol. 2A, read at the source: "If the content of
  -- the source operand is zero, the destination operand is unmodified." AMD's APM
  -- says the same, and x86isa writes no register there.  From batch 14 until D346
  -- this arm DREW the destination (D40), on the older SDM's "undefined"; that
  -- reason was the source this model follows, and the source changed.  Writing
  -- nothing is now the stated rule, not an invention.
  --
  -- ⚠️ THE ZERO SOURCE IS REACHABLE, not hypothetical: `adversarial` contains 0,
  -- so every `bsf`/`bsr` vector runs this branch at one pre-state in eleven.
  --
  -- ⚠️ THE FIVE FLAG DRAWS HAPPEN BEFORE THE BRANCH, unconditionally, so that
  -- the flags always read the same five positions of the stream whichever way
  -- the source falls.  ⭐ Since D346 the total is FIVE at every source (the zero
  -- source no longer draws a destination).  Until then it was data-dependent, and
  -- the weaker fact below was the one that mattered: the cursor depends on the
  -- SOURCE, never on the oracle's own BITS, so the two opposite-oracle runs
  -- that derive the undefined set always take the same branch and end at the
  -- same position (`cursor_independent_of_bits`, `Tests/Nonvacuity.lean`).
  | .bitcnt k sz dst src =>
      if !(bitcntEncodable k sz) then
        s.halt (.illegalOperands
          "the bit-counting group has no 8-bit form, and blsi has no 16-bit form")
      else
        let a := s.readOperand sz nr src
        match k with
        | .popcnt =>
            let res : Val := BitVec.ofNat 64 (Value.popCount sz a)
            ((s.setFlags (Flags.popcnt sz a s.flags)).setReg sz dst res).setRip nr
        | .lzcnt =>
            let res : Val := BitVec.ofNat 64 (Value.clz sz a)
            let (pfU, s) := s.undefBit
            let (afU, s) := s.undefBit
            let (sfU, s) := s.undefBit
            let (ofU, s) := s.undefBit
            ((s.setFlags (Flags.bitCount sz a res pfU afU sfU ofU s.flags)).setReg
              sz dst res).setRip nr
        | .tzcnt =>
            let res : Val := BitVec.ofNat 64 (Value.ctz sz a)
            let (pfU, s) := s.undefBit
            let (afU, s) := s.undefBit
            let (sfU, s) := s.undefBit
            let (ofU, s) := s.undefBit
            ((s.setFlags (Flags.bitCount sz a res pfU afU sfU ofU s.flags)).setReg
              sz dst res).setRip nr
        | .bsf => bitScanStep false sz dst a nr s
        | .bsr => bitScanStep true sz dst a nr s
        | .blsi =>
            let res := Value.blsi sz a
            let (pfU, s) := s.undefBit
            let (afU, s) := s.undefBit
            ((s.setFlags (Flags.blsi sz a res pfU afU s.flags)).setReg sz dst res).setRip nr

  -- MOVS / STOS / LODS / CMPS / SCAS (SDM Vol. 2A/2B).  See `StringOp`.
  --
  -- ⭐ THE DELTA IS THE WHOLE GROUP'S SHARED CONTENT, and it is the first thing
  -- in this model that READS DF.  "If the DF flag is 0, the pointer is
  -- incremented; if the DF flag is 1, it is decremented" — by the OPERAND
  -- WIDTH, not by a fixed eight.  ⚠️ DF was a dead bit in this repository for
  -- ten batches (D27) and is written by `cld`/`std` since batch 11; this is
  -- where it finally changes an ANSWER rather than a field of the output.
  --
  -- ⛔ THE ACCESS HAPPENS AT THE CURRENT POINTER AND THE UPDATE COMES AFTER.
  -- Measured, not assumed: with DF set, the oracle's `movsq` still WROTE at
  -- RDI's original 0x2000 and only then left RDI at 0x1ff8.  A model that
  -- decremented first would touch the eight bytes below on every backward step
  -- and agree with this one on every forward one.
  --
  -- ⚠️ THE POINTER WRITE IS `.q` AND THE DATA ACCESS IS `sz`; the two widths in
  -- each line are different on purpose.  See the note on the constructor.
  --
  -- "Flags Affected: None" for MOVS, STOS and LODS.  CMPS and SCAS set all six
  -- arithmetic flags and leave NONE undefined — the whole group draws nothing
  -- from the oracle, which is why every row of it is `T-exact`.
  | .strop k sz => (stringIter k sz s).setRip nr

  -- ⭐⭐ P1 BATCH 16: THE REPEAT PREFIXES (SDM Vol. 2B, REP/REPE/REPZ/REPNE/
  -- REPNZ).  ONE ITERATION PER `step`, and the loop-back is a RIP that does not
  -- move.
  --
  -- ⛔⛔ COUNT EXHAUSTION DOES NOT ADVANCE RIP, AND THIS IS THE ONE THING HERE
  -- THAT IS NOT WHAT IT LOOKS LIKE.  The obvious model — and the SDM's own
  -- pseudocode read as a single step — decrements RCX, notices it has reached
  -- zero, and falls through to the next instruction.  x86isa does not: measured,
  -- `rep movsq` with RCX = 1 performs the copy, leaves RCX = 0, and leaves RIP
  -- AT THE INSTRUCTION.  It takes one FURTHER step, which finds RCX already
  -- zero, to move past it.  So the count is tested only ON ENTRY, and the
  -- SDM's loop is decomposed with its `while` test at the TOP.
  --
  -- ⚠️ A MODEL THAT ADVANCED ON THE DECREMENT REACHING ZERO IS RIGHT EVERYWHERE
  -- EXCEPT RCX = 1.  It agrees on every RCX = 0 case (no iteration at all) and
  -- on every RCX ≥ 2 case (the count does not reach zero), so exactly one value
  -- of one register separates the two models — and `adversarial` contains 1, so
  -- the pre-states reach it.  `wrongRepAdvanceOnCountZero` in Main.lean is that
  -- model, and it is caught.  Had the sweep skipped 1, this whole branch would
  -- have been green and wrong, which is D43 in the shape it takes when the
  -- state DOES happen to express the difference.
  --
  -- THE ZF PREDICATE READS THE FLAGS THE ITERATION JUST WROTE (`RepPrefix.
  -- terminates` on `s'.flags.zf`, not `s.flags.zf`).  `repe cmpsq` on differing
  -- operands ended the repeat in the same step it made the comparison.
  --
  -- ⚠️ AND THE COUNT WRITE IS `.q`, like the pointer writes beside it: `rep
  -- movsb` decrements the whole of RCX.  Measured at RCX = 0x1_0000_0001, which
  -- became 0x1_0000_0000 — a value whose low half alone would have wrapped.
  --
  -- "Flags Affected: None" for the prefix itself; the flags are whatever the
  -- iteration left, and on the RCX = 0 path they are untouched.
  | .repstrop r k sz =>
      if !repApplies r k then
        s.halt (.unimplemented "repeat prefix not filed for this string op")
      else
        let cx := s.regs.get .rcx
        -- RCX = 0 ON ENTRY: no iteration at all.  No memory access, no flag
        -- write, no pointer move, and RCX is NOT decremented — it does not wrap
        -- to all-ones.  This is the only path that always advances.
        if cx == 0 then s.setRip nr
        else
          let s' := (stringIter k sz s).setReg .q .rcx (cx - 1)
          s'.setRip (if r.terminates s'.flags.zf then nr else s.rip)

  | .call t =>
      match t with
      | .rel d =>
          -- ⚠️ THE CHECK COMES FIRST.  x86isa raises #GP(0) BEFORE the return
          -- address is pushed, so a refused call must not have pushed either —
          -- the first run disagreed on `rsp` and on the stack window as well as
          -- on `rip`, which is what says the ordering is observable and not a
          -- detail.
          if canonical (nr + d) then (s.push .q nr).setRip (nr + d)
          else s.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)")
      | .indirect o =>
          -- the target is read BEFORE the return address is pushed, so a
          -- `call [rsp]` reads the pre-push stack.
          let tgt := s.readOperand .q nr o
          if canonical tgt then (s.push .q nr).setRip tgt
          else s.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)")

  -- MUL · IMUL · DIV · IDIV, the ONE-OPERAND forms (SDM Vol. 2A).  See
  -- `MulDivKind` and `Cpu.setMdPair`.
  --
  -- ⛔⛔ THE TWO DIVISIONS ARE THE FIRST FORMS IN THIS MODEL WHOSE REFUSAL IS A
  -- FUNCTION OF THE OPERANDS.  `ud2` (batch 12) refuses because of what it IS;
  -- `divq %rcx` refuses because of what RDX, RAX and RCX happen to hold, so the
  -- same vector refuses at one pre-state and divides at the next.  The refusal
  -- carries `byDesign` for `ud2`'s reason: #DE is the instruction's meaning
  -- here, not a gap in the roster, and filing it as `unimplemented` would put a
  -- covered form in the `T-absent` tier.
  --
  -- ⚠️ AND THE FAULT IS DECIDED BEFORE ANYTHING IS WRITTEN.  `Value.divPairU`
  -- and `Value.divPairS` return `Option`, so there is no path on which a
  -- quotient exists and the fault has not been considered; a `halt` beside the
  -- arithmetic could be forgotten, and this cannot.  Measured against x86isa on
  -- all eighty-two pre-states at four widths and both signednesses — 656 cases,
  -- 656 agreements, before this constructor was written — the oracle refuses on
  -- exactly the operand pairs the SDM's two sentences name.
  --
  -- ⚠️ THE UNDEFINED DRAWS HAPPEN ONLY ON THE NON-FAULTING PATH, so a division's
  -- consumption of the oracle depends on its OPERANDS.  That is `bsf`'s
  -- situation from batch 14 and it obeys the same weaker property that matters:
  -- the cursor depends on the operands, never on the oracle's own BITS, so the
  -- two opposite-oracle runs that derive the undefined set take the same branch.
  | .muldiv k sz src =>
      let a := s.readOperand sz nr src
      let lo := s.getReg sz .rax
      match k with
      | .mul =>
          let (l, h) := Value.mulPair sz lo a
          let ovf := Value.mulOverflow sz lo a
          let (sfU, s) := s.undefBit
          let (zfU, s) := s.undefBit
          let (afU, s) := s.undefBit
          let (pfU, s) := s.undefBit
          ((s.setFlags (Flags.mulFlags ovf sfU zfU afU pfU s.flags)).setMdPair sz l h).setRip nr
      | .imul =>
          let (l, h) := Value.imulPair sz lo a
          let ovf := Value.imulOverflow sz lo a
          let (sfU, s) := s.undefBit
          let (zfU, s) := s.undefBit
          let (afU, s) := s.undefBit
          let (pfU, s) := s.undefBit
          ((s.setFlags (Flags.mulFlags ovf sfU zfU afU pfU s.flags)).setMdPair sz l h).setRip nr
      | .div =>
          match Value.divPairU sz (s.mdHi sz) lo a with
          | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
          | some (q, r) =>
              let (cfU, s) := s.undefBit
              let (pfU, s) := s.undefBit
              let (afU, s) := s.undefBit
              let (zfU, s) := s.undefBit
              let (sfU, s) := s.undefBit
              let (ofU, s) := s.undefBit
              ((s.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s.flags)).setMdPair
                sz q r).setRip nr
      | .idiv =>
          match Value.divPairS sz (s.mdHi sz) lo a with
          | none => s.halt (.byDesign "idiv: #DE is the instruction's meaning at this divisor")
          | some (q, r) =>
              let (cfU, s) := s.undefBit
              let (pfU, s) := s.undefBit
              let (afU, s) := s.undefBit
              let (zfU, s) := s.undefBit
              let (sfU, s) := s.undefBit
              let (ofU, s) := s.undefBit
              ((s.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s.flags)).setMdPair
                sz q r).setRip nr

  -- IMUL, the TWO- and THREE-operand forms (SDM Vol. 2A, IMUL).  One register
  -- destination, no pair, and the SAME CF/OF rule as the one-operand form —
  -- which is why `Value.imulOverflow` is shared rather than restated.
  --
  -- ⚠️ THE THREE-OPERAND FORM DOES NOT READ ITS DESTINATION.  `imul $7, %rcx,
  -- %rax` is `rax := rcx * 7`; a model that multiplied the destination in would
  -- agree with this one only where RAX already held the immediate.
  | .imulr sz dst src imm =>
      if !(imulrEncodable sz) then
        s.halt (.illegalOperands
          "imul's two- and three-operand forms have no 8-bit encoding")
      else
        let b := s.readOperand sz nr src
        let (x, y) := match imm with
          | none => (s.getReg sz dst, b)
          | some i => (b, Value.trunc sz i)
        let (l, _) := Value.imulPair sz x y
        let ovf := Value.imulOverflow sz x y
        let (sfU, s) := s.undefBit
        let (zfU, s) := s.undefBit
        let (afU, s) := s.undefBit
        let (pfU, s) := s.undefBit
        ((s.setFlags (Flags.mulFlags ovf sfU zfU afU pfU s.flags)).setReg sz dst l).setRip nr

  -- ADCX / ADOX (SDM Vol. 2A, ADCX and ADOX), D330.  ADCX: "DEST := DEST + SRC +
  -- CF", "CF is updated based on the result.  OF, SF, ZF, AF and PF flags are
  -- unmodified."  ADOX is the same sentence with OF in both places.
  --
  -- ⭐ THE SUM AND THE CARRY-OUT ARE ADC'S, SHARED RATHER THAN RESTATED
  -- (`Flags.adcResult`, `Flags.adcCF`): the arithmetic is identical and only the
  -- flag that carries it differs.  ⚠️ The carry is read from the INCOMING flags,
  -- exactly as `.bin .adc` reads it.
  --
  -- ⛔ NOTHING IS DRAWN FROM THE UNDEFINED-BIT ORACLE: every flag is either the
  -- one carry or unmodified, so the form is `T-exact`.
  | .adx o sz dst src =>
      match sz with
      | .d | .q =>
          let a := s.getReg sz dst
          let b := s.readOperand sz nr src
          let cin := if o then s.flags.of else s.flags.cf
          let res := Flags.adcResult sz a b cin
          let cout := Flags.adcCF sz a b cin
          let f := if o then { s.flags with of := cout } else { s.flags with cf := cout }
          ((s.setFlags f).setReg sz dst res).setRip nr
      | _ => s.halt (.illegalOperands
          "adcx/adox at an 8- or 16-bit operand size (no encoding exists)")

  -- MULX (SDM Vol. 2B, MULX), D330.  "DEST2 := (SRC1 * SRC2)[OperandSize-1:0];
  -- DEST1 := (SRC1 * SRC2)[2*OperandSize-1:OperandSize]", SRC1 being RDX (EDX at
  -- 32 bits) and DEST2 the VEX.vvvv register.  "Flags Affected: None."
  --
  -- ⚠️ THE ORDER OF THE TWO WRITES IS THE SDM's, AND IT IS OBSERVABLE: when `hi`
  -- and `lo` are the same register the second write wins, and the SDM says the
  -- high half is what that register holds.  ⚠️ Both reads (RDX and `src`) happen
  -- before either write, so a source addressed through a destination reads the
  -- pre-state.  At `.d` both writes zero-extend (SDM Vol. 1 §3.4.1.1).
  | .mulx sz hi lo src =>
      match sz with
      | .d | .q =>
          let b := s.readOperand sz nr src
          let (l, h) := Value.mulPair sz (s.getReg sz .rdx) b
          ((s.setReg sz lo l).setReg sz hi h).setRip nr
      | _ => s.halt (.illegalOperands
          "mulx at an 8- or 16-bit operand size (VEX.W selects 32 or 64 only)")

  -- ══ D334 (W1c): ANDN, BEXTR, BZHI, BLSMSK/BLSR, PDEP/PEXT, RORX, MOVNTI ══
  -- x86isa refuses every one; `hwprobe/` referees them on a processor and
  -- `Tests/AnchorsBmi.lean` pins this model to the same rows.  ⚠️ Every source is
  -- read BEFORE the destination is written, so a source that names the destination
  -- reads the pre-state.  ⚠️ The undefined flags are drawn in a FIXED order — PF,
  -- AF (and SF for BEXTR) — exactly as `.bitcnt .blsi` draws them, so the oracle
  -- cursor depends on the form alone.  At `.d` the register write zero-extends.
  | .andn sz dst src1 src2 =>
      match sz with
      | .d | .q =>
          let res := Value.andn sz (s.getReg sz src1) (s.readOperand sz nr src2)
          let (pfU, s) := s.undefBit
          let (afU, s) := s.undefBit
          ((s.setFlags (Flags.andn sz res pfU afU s.flags)).setReg sz dst res).setRip nr
      | _ => s.halt (.illegalOperands "andn at an 8- or 16-bit operand size (no encoding)")
  | .bextr sz dst src ctl =>
      match sz with
      | .d | .q =>
          let res := Value.bextr sz (s.readOperand sz nr src) (s.getReg sz ctl)
          let (pfU, s) := s.undefBit
          let (afU, s) := s.undefBit
          let (sfU, s) := s.undefBit
          ((s.setFlags (Flags.bextr sz res pfU afU sfU s.flags)).setReg sz dst res).setRip nr
      | _ => s.halt (.illegalOperands "bextr at an 8- or 16-bit operand size (no encoding)")
  | .bzhi sz dst src idx =>
      match sz with
      | .d | .q =>
          let c := s.getReg sz idx
          let res := Value.bzhi sz (s.readOperand sz nr src) c
          let (pfU, s) := s.undefBit
          let (afU, s) := s.undefBit
          ((s.setFlags (Flags.bzhi sz (Value.bzhiIndex c) res pfU afU s.flags)).setReg
            sz dst res).setRip nr
      | _ => s.halt (.illegalOperands "bzhi at an 8- or 16-bit operand size (no encoding)")
  | .blsx m sz dst src =>
      match sz with
      | .d | .q =>
          let a := s.readOperand sz nr src
          let res := if m then Value.blsmsk sz a else Value.blsr sz a
          let (pfU, s) := s.undefBit
          let (afU, s) := s.undefBit
          let f := if m then Flags.blsmsk sz a res pfU afU s.flags
                   else Flags.blsr sz a res pfU afU s.flags
          ((s.setFlags f).setReg sz dst res).setRip nr
      | _ => s.halt (.illegalOperands "blsmsk/blsr at an 8- or 16-bit operand size (no encoding)")
  -- PDEP / PEXT / RORX: "Flags Affected: None", and nothing is drawn.
  | .pbits e sz dst src1 mask =>
      match sz with
      | .d | .q =>
          let v := s.getReg sz src1
          let mk := s.readOperand sz nr mask
          (s.setReg sz dst (if e then Value.pext sz v mk else Value.pdep sz v mk)).setRip nr
      | _ => s.halt (.illegalOperands "pdep/pext at an 8- or 16-bit operand size (no encoding)")
  | .rorx sz dst src imm =>
      match sz with
      | .d | .q => (s.setReg sz dst (Value.rorx sz (s.readOperand sz nr src) imm)).setRip nr
      | _ => s.halt (.illegalOperands "rorx at an 8- or 16-bit operand size (no encoding)")
  -- MOVNTI (SDM Vol. 2B): `DEST := SRC`, a plain store in this model.  The
  -- non-temporal hint and the weak (write-combining) ordering it permits have no
  -- counterpart in a single-threaded state without memory types (D334).
  | .movnti sz dst src =>
      if !dst.isMem then
        s.halt (.illegalOperands "movnti requires a memory destination (0F C3 /r)")
      else match sz with
      | .d | .q => (s.writeOperand sz nr dst (s.getReg sz src)).setRip nr
      | _ => s.halt (.illegalOperands "movnti at an 8- or 16-bit operand size (no encoding)")

  -- ══ P1 BATCH 18 ═══════════════════════════════════════════════════════
  -- The compare-exchange pair and the double-precision shifts.

  -- CMPXCHG (SDM Vol. 2A).  ⭐ THE FIRST FORM IN THIS MODEL WHOSE DESTINATION IS
  -- CHOSEN BY A COMPARISON IT MAKES ITSELF, and the comparison is against a
  -- register that is not an operand: the accumulator, AL/AX/EAX/RAX by opcode.
  --
  -- ⚠️ THE FLAGS ARE THE COMPARISON'S, IN FULL AND WITH NOTHING UNDEFINED.  The
  -- SDM's pseudo-code writes only ZF, and the "Flags Affected" paragraph then
  -- says "the ZF flag is set if the values ... are equal; otherwise it is
  -- cleared.  The CF, PF, AF, SF and OF flags are set according to the results
  -- of the comparison operation" — so this is `Flags.sub` of the accumulator
  -- against the destination, exactly `cmp`, and NOT a hand-written ZF.  Measured
  -- on the oracle before this constructor existed: `cmpxchg` draws nothing from
  -- x86isa's undefined generator at any width or shape, in all eighty-two
  -- pre-states.
  --
  -- ⛔⛔ AND THE UNEQUAL BRANCH DOES **NOT** WRITE THE DESTINATION, THOUGH THE
  -- SDM'S PSEUDO-CODE SAYS `DEST := TEMP`.  This model wrote it, as the
  -- pseudo-code reads, and the differential run refused: EIGHTY disagreements,
  -- every one of them `cmpxchg_r_l`, every one of them RCX's upper half.  A
  -- 32-bit register write ZERO-EXTENDS in 64-bit mode, so writing the
  -- destination back with the value it already had is not the no-op the line
  -- looks like — it clears bits 63:32.
  --
  -- ⭐ TWO INDEPENDENT PUBLIC MODELS SAY OTHERWISE, AND ONE OF THEM IS EVIDENCE
  -- ABOUT SILICON.  ACL2 x86isa's `x86-cmpxchg` takes the else branch as
  -- `(!rgfi-size reg/mem-size *rax* reg/mem …)` and nothing else — no write to
  -- the destination at all.  K's `CMPXCHGL-R32-R32`, which was LEARNED BY
  -- EXECUTION rather than read off the manual, is explicit in the same
  -- direction: on the unequal branch the accumulator becomes
  -- `concatenateMInt(mi(32,0), R2[32:64])` — zero-extended — while the
  -- destination becomes `getParentValue(R2, RSMap)`, the FULL 64-bit parent
  -- value, unchanged.  Both halves of that rule are visible at `.d` and at no
  -- other width, which is why one vector out of seven found it.
  --
  -- ⇒ THE SDM'S `DEST := TEMP` DESCRIBES THE MEMORY WRITE-BACK, the one that
  -- matters under LOCK and for a read-only page, and applying it literally to a
  -- register destination invents a zero-extension no processor performs.  This
  -- model does not model LOCK or page protection, so it writes nothing on this
  -- branch and says so.  D53.
  | .cmpxchg sz dst src =>
      if dst.isImm then s.halt (.illegalOperands "cmpxchg: immediate destination")
      else
        let acc := s.getReg sz .rax
        let tmp := s.readOperand sz nr dst
        let s := s.setFlags (Flags.sub sz acc tmp s.flags)
        if Value.trunc sz acc == Value.trunc sz tmp then
          (s.writeOperand sz nr dst (s.getReg sz src)).setRip nr
        else
          ((s.setReg sz .rax tmp)).setRip nr

  -- ══ P1 BATCH 21 ═══════════════════════════════════════════════════════
  -- CMPXCHG8B (SDM Vol. 2A).  The eight-byte compare-exchange, and the LAST
  -- claimable row of the roster.
  --
  --   IF EDX:EAX = DEST  THEN ZF := 1; DEST := ECX:EBX
  --                      ELSE ZF := 0; EDX:EAX := DEST
  --
  -- ⭐ THE FLAG RULE IS MEASURED, NOT READ.  The SDM says ZF is set by the
  -- comparison and "the CF, PF, AF, SF, and OF flags are unaffected" — which is
  -- the opposite of `cmpxchg` three declarations above, whose flags are the
  -- whole comparison.  Two forms in one family with opposite flag rules is
  -- exactly the place a reader assumes rather than checks, so it was measured
  -- against the oracle BEFORE this constructor existed: over all eighty-two
  -- pre-states, with flag seeds sweeping from all-clear to all-set, `cmpxchg8b`
  -- moves ZF ALONE, while `cmpxchg` at the same shape in the same run moves all
  -- six.  The control is what makes the first reading mean something — a form
  -- that changed no flag at all would look identical if the harness had stopped
  -- watching flags.
  --
  -- ⚠️ AND `Flags.sub` IS NOT THE RULE HERE, though it is for `cmpxchg`.  ZF is
  -- set by an EQUALITY, not by a subtraction whose other five flags happen to be
  -- discarded: the two agree on ZF and the second would be a false description
  -- of what this instruction computes.
  --
  -- ⛔ EVERY REGISTER WRITE ON THE UNEQUAL BRANCH IS THIRTY-TWO BITS AND NONE IS
  -- A NO-OP.  `EDX:EAX := DEST` clears bits 63:32 of both RDX and RAX, so a
  -- state whose RDX already held the right low half is still changed. This is
  -- D53's rule arriving as a design constraint rather than as eighty
  -- disagreements: measured on the oracle at pre-state 13, RDX comes back
  -- `ffffffff00000000` on the EQUAL branch (untouched) and zero-extended on
  -- every other one.
  | .cmpxchg8b dst =>
      if !dst.isMem then
        s.halt (.illegalOperands "cmpxchg8b: memory destination required")
      else
        let tmp := s.readOperand .q nr dst
        -- EDX:EAX, assembled from the two 32-bit halves.  ⚠️ `getReg .d` is the
        -- 32-bit view, so this is EDX and EAX rather than RDX and RAX; writing
        -- it with `.q` would compare the wrong 128 bits of state.
        let acc := (s.getReg .d .rdx) <<< 32 ||| s.getReg .d .rax
        if tmp == acc then
          let src := (s.getReg .d .rcx) <<< 32 ||| s.getReg .d .rbx
          ((s.writeOperand .q nr dst src).setFlags { s.flags with zf := true }).setRip nr
        else
          let s := s.setReg .d .rdx (tmp >>> 32)
          let s := s.setReg .d .rax tmp
          (s.setFlags { s.flags with zf := false }).setRip nr

  -- XADD (SDM Vol. 2A).  `TEMP := SRC + DEST; SRC := DEST; DEST := TEMP`.
  --
  -- ⚠️ THE ORDER MATTERS FOR TWO SHAPES (D676, D677).  `xadd %rax, %rax` names the
  -- same register twice, and the two writes disagree about what the answer is: SRC
  -- first and DEST second is what the pseudo-code says, and the sum stays.  With a
  -- memory destination whose address names SRC the pseudo-code's DEST is the place
  -- that was read, so there the memory is written first.
  --
  -- ⭐ THE FLAGS ARE THE ADDITION'S, complete — `xadd` is the second form in
  -- this model to write both operands and the FIRST to write flags while doing
  -- it (`xchg`, batch 10, writes none at all).
  | .xadd sz dst src =>
      if dst.isImm then s.halt (.illegalOperands "xadd: immediate destination")
      else
        let a := s.readOperand sz nr dst
        let b := s.getReg sz src
        let res := Flags.addResult sz a b
        let s := s.setFlags (Flags.add sz a b s.flags)
        -- ⛔ D676: a memory destination is written BEFORE the source register, for the address is the old state's: `xadd %rbx, (%rbx)`
        -- stored its sum at the quadword that it had just read. x86isa stores at the old RBX (asked, D676).
        match dst with
        | .mem _ => ((s.writeOperand sz nr dst res).setReg sz src a).setRip nr
        | _ => ((s.setReg sz src a).writeOperand sz nr dst res).setRip nr

  -- SHLD / SHRD (SDM Vol. 2A).  THREE BRANCHES, and the third is why this batch
  -- is not the shift group again.
  --
  --   count = 0            no operation at all, and NO FLAG IS TOUCHED
  --   1 ≤ count ≤ size     the double shift, with AF undefined and OF undefined
  --                        unless the count is 1
  --   count > size         "the result is undefined" — the DESTINATION and all
  --                        six arithmetic flags, reachable at `.w` alone
  --
  -- ⛔⛔ THE COUNT-ZERO BRANCH **DOES** WRITE THE DESTINATION, THOUGH THE SDM
  -- SAYS "IF COUNT = 0 THEN no operation".  This model took the manual at its
  -- word and wrote nothing; the differential run answered with FIFTY-ONE
  -- disagreements, every one of them at `.d`, every one of them the destination
  -- register's upper half.  A 32-bit register write zero-extends, so "write the
  -- value it already had" is observable at exactly one width — and it happens.
  --
  -- ⭐ K's SEMANTICS CALLS THIS AN INTEL BUG IN SO MANY WORDS.  Its
  -- `SHLDL-R32-R32` rule for a masked count of zero is
  -- `setParentValue(concatenateMInt(mi(32,0), MIdest), R) // Intel Bug`, and K's
  -- rules were LEARNED BY EXECUTION on real hardware rather than read off the
  -- manual.  ACL2 x86isa agrees with it.  ⚠️ AND `.shift` IN THIS VERY FILE
  -- ALREADY KNEW: its count-zero branch writes the unchanged value back, with a
  -- comment saying the instruction is a read-modify-write.  The first draft of
  -- this branch departed from the code beside it on the strength of SDM prose,
  -- and the prose was the thing that was wrong.  D54.
  --
  -- ⛔ THE REFUSAL IS THE ONE THING THIS BATCH DECLINES.  See
  -- `dshiftMemUndefined` for why an undefined value in MEMORY is refused rather
  -- than answered, and docs/DECISIONS.md D52.
  | .dshift k sz dst src amt =>
      if !(dshiftEncodable sz) then
        s.halt (.illegalOperands "shld/shrd have no 8-bit encoding")
      else if dst.isImm then
        s.halt (.illegalOperands "shld/shrd: immediate destination")
      else
        let cnt : BitVec 8 :=
          match amt with
          | .imm8 v => v
          | .cl => (s.getReg .b .rcx).setWidth 8
        let n := Flags.shiftCount sz cnt
        let a := s.readOperand sz nr dst
        if dshiftMemUndefined sz dst.isMem n then
          s.halt (.unimplemented
            "shld/shrd: an undefined RESULT in memory (16-bit operand, count > 16)")
        else if n = 0 then
          -- The write-back with the unchanged value, and NO FLAG: see D54.
          (s.writeOperand sz nr dst a).setRip nr
        else if sz.bits < n then
          -- THE BAD-PARAMETERS BRANCH.  SEVEN draws: the six flags in the fixed
          -- order CF, PF, AF, ZF, SF, OF — `divFlags`' order, because it is the
          -- same six — and then the destination's `sz.bits` bits.  The order is
          -- part of the model exactly as the shifts' three draws are.
          let (cfU, s) := s.undefBit
          let (pfU, s) := s.undefBit
          let (afU, s) := s.undefBit
          let (zfU, s) := s.undefBit
          let (sfU, s) := s.undefBit
          let (ofU, s) := s.undefBit
          let (u, s) := s.undefVal sz.bits
          ((s.setFlags (Flags.dshiftBadFlags cfU pfU afU zfU sfU ofU s.flags)).writeOperand
            sz nr dst u).setRip nr
        else
          let b := s.getReg sz src
          let res := Flags.dshiftRes k sz a b n
          -- TWO draws, in the fixed order OF, AF.
          let (ofU, s) := s.undefBit
          let (afU, s) := s.undefBit
          let s := s.setFlags (Flags.dshiftFlags k sz a res n ofU afU s.flags)
          (s.writeOperand sz nr dst res).setRip nr

/-- Run `n` steps of a straight-line list of decoded instructions, taking each
in order.  P0 does not fetch-and-decode from memory (that is P4's Lean decoder);
this is the shape the differential harness drives. -/
def run (is : List Instr) (s : Cpu) : Cpu := is.foldl (fun s i => step i s) s

@[simp] theorem run_nil (s : Cpu) : run [] s = s := rfl
@[simp] theorem run_cons (i : Instr) (is : List Instr) (s : Cpu) :
    run (i :: is) s = run is (step i s) := rfl

/-- A stopped model does not move: the property that makes `Cpu.ms` a real
halt rather than a flag nobody honours. -/
@[simp] theorem step_stopped (i : Instr) (s : Cpu) (h : s.stopped = true) :
    step i s = s := by simp [step, h]

end X86
