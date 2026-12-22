/-
# Tests.FlagsKept — D656 (row 381 c): 21 constructors leave the flags alone, for every state and every operand

Four files of pins read their expected values from a processor and never compare the flags: the MMX forms
(`AnchorsMmxSil` and its siblings), the MXCSR moves (`AnchorsMxcsr`), MOVMSK (`AnchorsMovmsk`) and the MMX moves
(`AnchorsMmxMov`). A step that set or cleared a flag passed all of them. The manual's "Flags Affected" of each of these
instructions is None (325462-093US, Vol. 2A to 2C).

The statements cover every operand, so a stop is covered as well: a halt leaves the flags as they were.

LANE. Personal lane, public sources only.
-/
import X86

namespace X86.Tests.FlagsKept
open X86

private theorem mxcsrMove_flags (store : Bool) (s : Cpu) (a nr : BitVec 64) :
    (mxcsrMove store s a nr).flags = s.flags := by
  cases store with
  | true =>
    simp [mxcsrMove, Cpu.setRip, Cpu.writeMem]
  | false =>
    simp only [mxcsrMove, Bool.false_eq_true, ↓reduceIte]
    split
    · unfold Cpu.halt; split <;> rfl
    · split
      · unfold Cpu.halt; split <;> rfl
      · rfl

/-! ### `hwprobe/mk_mmxsil_anchors.py`: 14 constructors -/

theorem mmbin_keeps_the_flags (k : VBinKind) (dst src : MmReg) (len : Nat) (s : Cpu) :
    (step ⟨.mmbin k dst src, len⟩ { s with ms := none }).flags = s.flags := by
  by_cases ht : k.mmxTaken = true
  · simp [step, Cpu.stopped, ht, Cpu.setMm, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]
  · simp [step, Cpu.stopped, ht, Cpu.halt, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmbinm_keeps_the_flags (k : VBinKind) (dst : MmReg) (ea : Ea) (len : Nat) (s : Cpu) :
    (step ⟨.mmbinm k dst ea, len⟩ { s with ms := none }).flags = s.flags := by
  cases hl : ea.lock with
  | true => simp [step, Cpu.stopped, hl, Cpu.halt, Op.lockIllegal, Op.anyLocked, Op.lockable]
  | false =>
    by_cases ht : k.mmxTaken = true
    · simp [step, Cpu.stopped, hl, ht, Cpu.setMm, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]
    · simp [step, Cpu.stopped, hl, ht, Cpu.halt, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmpshufw_keeps_the_flags (dst src : MmReg) (sel : BitVec 8) (len : Nat) (s : Cpu) :
    (step ⟨.mmpshufw dst src sel, len⟩ { s with ms := none }).flags = s.flags := by
  simp [step, Cpu.stopped, Cpu.setMm, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmpshufwm_keeps_the_flags (dst : MmReg) (ea : Ea) (sel : BitVec 8) (len : Nat) (s : Cpu) :
    (step ⟨.mmpshufwm dst ea sel, len⟩ { s with ms := none }).flags = s.flags := by
  cases hl : ea.lock with
  | true => simp [step, Cpu.stopped, hl, Cpu.halt, Op.lockIllegal, Op.anyLocked, Op.lockable]
  | false => simp [step, Cpu.stopped, hl, Cpu.setMm, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmabs_keeps_the_flags (dst src : MmReg) (len : Nat) (s : Cpu) :
    (step ⟨.mmabs dst src, len⟩ { s with ms := none }).flags = s.flags := by
  simp [step, Cpu.stopped, Cpu.setMm, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmabsm_keeps_the_flags (dst : MmReg) (ea : Ea) (len : Nat) (s : Cpu) :
    (step ⟨.mmabsm dst ea, len⟩ { s with ms := none }).flags = s.flags := by
  cases hl : ea.lock with
  | true => simp [step, Cpu.stopped, hl, Cpu.halt, Op.lockIllegal, Op.anyLocked, Op.lockable]
  | false => simp [step, Cpu.stopped, hl, Cpu.setMm, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmovmskb_keeps_the_flags (dst : GPR) (src : MmReg) (len : Nat) (s : Cpu) :
    (step ⟨.mmovmskb dst src, len⟩ { s with ms := none }).flags = s.flags := by
  simp [step, Cpu.stopped, Cpu.mmxTouch, Cpu.setReg, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmovntq_keeps_the_flags (ea : Ea) (src : MmReg) (len : Nat) (s : Cpu) :
    (step ⟨.mmovntq ea src, len⟩ { s with ms := none }).flags = s.flags := by
  cases hl : ea.lock with
  | true => simp [step, Cpu.stopped, hl, Cpu.halt, Op.lockIllegal, Op.anyLocked, Op.lockable]
  | false => simp [step, Cpu.stopped, hl, Cpu.mmxTouch, Cpu.writeMem, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmpshufb_keeps_the_flags (dst src : MmReg) (len : Nat) (s : Cpu) :
    (step ⟨.mmpshufb dst src, len⟩ { s with ms := none }).flags = s.flags := by
  simp [step, Cpu.stopped, Cpu.setMm, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmpshufbm_keeps_the_flags (dst : MmReg) (ea : Ea) (len : Nat) (s : Cpu) :
    (step ⟨.mmpshufbm dst ea, len⟩ { s with ms := none }).flags = s.flags := by
  cases hl : ea.lock with
  | true => simp [step, Cpu.stopped, hl, Cpu.halt, Op.lockIllegal, Op.anyLocked, Op.lockable]
  | false => simp [step, Cpu.stopped, hl, Cpu.setMm, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmpinsrw_keeps_the_flags (dst : MmReg) (src : Operand) (imm : BitVec 8) (len : Nat) (s : Cpu) :
    (step ⟨.mmpinsrw dst src imm, len⟩ { s with ms := none }).flags = s.flags := by
  cases src with
  | imm v =>
    simp [step, Cpu.stopped, Operand.locked, Operand.isImm, Cpu.halt, Op.lockIllegal, Op.anyLocked, Op.lockable]
  | reg r h8 =>
    cases h8 <;>
      simp [step, Cpu.stopped, Operand.locked, Operand.isImm, Cpu.halt, Cpu.setMm, Cpu.setRip,
            Op.lockIllegal, Op.anyLocked, Op.lockable]
  | mem ea =>
    cases hl : ea.lock with
    | true =>
      simp [step, Cpu.stopped, hl, Operand.locked, Cpu.halt, Op.lockIllegal, Op.anyLocked, Op.lockable]
    | false =>
      simp [step, Cpu.stopped, hl, Operand.locked, Operand.isImm, Cpu.setMm, Cpu.setRip,
            Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmpextrw_keeps_the_flags (dst : GPR) (src : MmReg) (imm : BitVec 8) (len : Nat) (s : Cpu) :
    (step ⟨.mmpextrw dst src imm, len⟩ { s with ms := none }).flags = s.flags := by
  simp [step, Cpu.stopped, Cpu.mmxTouch, Cpu.setReg, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmpalignr_keeps_the_flags (dst src : MmReg) (imm : BitVec 8) (len : Nat) (s : Cpu) :
    (step ⟨.mmpalignr dst src imm, len⟩ { s with ms := none }).flags = s.flags := by
  simp [step, Cpu.stopped, Cpu.setMm, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmpalignrm_keeps_the_flags (dst : MmReg) (ea : Ea) (imm : BitVec 8) (len : Nat) (s : Cpu) :
    (step ⟨.mmpalignrm dst ea imm, len⟩ { s with ms := none }).flags = s.flags := by
  cases hl : ea.lock with
  | true => simp [step, Cpu.stopped, hl, Cpu.halt, Op.lockIllegal, Op.anyLocked, Op.lockable]
  | false => simp [step, Cpu.stopped, hl, Cpu.setMm, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

/-! ### `hwprobe/mk_mxcsr_anchors.py`: 2 constructors -/

theorem mxcsr_keeps_the_flags (store : Bool) (ea : Ea) (len : Nat) (s : Cpu) :
    (step ⟨.mxcsr store ea, len⟩ { s with ms := none }).flags = s.flags := by
  cases hl : ea.lock with
  | true => simp [step, Cpu.stopped, hl, Cpu.halt, Op.lockIllegal, Op.anyLocked, Op.lockable]
  | false =>
    simp only [step, Cpu.stopped, hl, Op.lockIllegal, Op.anyLocked, Op.lockable, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact mxcsrMove_flags store { s with ms := none } _ _

theorem vmxcsr_keeps_the_flags (store : Bool) (ea : Ea) (len : Nat) (s : Cpu) :
    (step ⟨.vex (.vmxcsr store ea), len⟩ { s with ms := none }).flags = s.flags := by
  cases hl : ea.lock with
  | true => simp [step, Cpu.stopped, hl, Cpu.halt, Op.lockIllegal, Op.anyLocked, VexOp.anyLocked, Op.lockable]
  | false =>
    simp only [step, Cpu.stopped, hl, stepVex, Op.lockIllegal, Op.anyLocked, VexOp.anyLocked, Op.lockable,
               Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact mxcsrMove_flags store { s with ms := none } _ _

/-! ### `hwprobe/mk_movmsk_anchors.py`: 3 constructors -/

theorem vmovmsk_keeps_the_flags (k : VMovMskKind) (dst : GPR) (src : XmmReg) (len : Nat) (s : Cpu) :
    (step ⟨.vmovmsk k dst src, len⟩ { s with ms := none }).flags = s.flags := by
  simp [step, Cpu.stopped, Cpu.setReg, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem vexmovmskb_keeps_the_flags (k : VMovMskKind) (dst : GPR) (src : XmmReg) (len : Nat) (s : Cpu) :
    (step ⟨.vex (.vexmovmskb k dst src), len⟩ { s with ms := none }).flags = s.flags := by
  simp [step, Cpu.stopped, stepVex, Cpu.setReg, Cpu.setRip, Op.lockIllegal, Op.anyLocked, VexOp.anyLocked, Op.lockable]

theorem vexmovmskb256_keeps_the_flags (k : VMovMskKind) (dst : GPR) (src : XmmReg) (len : Nat) (s : Cpu) :
    (step ⟨.vex (.vexmovmskb256 k dst src), len⟩ { s with ms := none }).flags = s.flags := by
  simp [step, Cpu.stopped, stepVex, Cpu.setReg, Cpu.setRip, Op.lockIllegal, Op.anyLocked, VexOp.anyLocked, Op.lockable]

/-! ### `hwprobe/mk_mmxmov_anchors.py`: 2 constructors -/

theorem mmovx_keeps_the_flags (toMm : Bool) (m : MmReg) (x : XmmReg) (len : Nat) (s : Cpu) :
    (step ⟨.mmovx toMm m x, len⟩ { s with ms := none }).flags = s.flags := by
  cases toMm <;>
    simp [step, Cpu.stopped, Cpu.setMm, Cpu.setXmm, Cpu.mmxTouch, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

theorem mmovq_keeps_the_flags (dst src : MmReg) (len : Nat) (s : Cpu) :
    (step ⟨.mmovq dst src, len⟩ { s with ms := none }).flags = s.flags := by
  simp [step, Cpu.stopped, Cpu.setMm, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable]

end X86.Tests.FlagsKept
