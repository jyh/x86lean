/-
# Tests.LeakParts — D723 (row 469): the leak check compares every field, and each of its parts is seen to fire

`undefinedLeakedBy` (`X86/Serialize.lean`) runs a step under the all-zero and the all-one oracle and asks that the two
runs agree wherever the model does not declare a bit undefined. Until D723 it left out the opmask registers and the two
segment bases, and one of its nine parts had a wrong step that showed it firing.

`silent_check_fixes_the_state` is the population: it names no field that is compared, so a field that joins `Cpu` and
not the check turns it red. The plants are the other half: a check that never fires would satisfy the first theorem's
neighbours in the differential for ever.

Not asked here: which FLAGS differ (they are derived, and swept by `x86lean-diff undefined-column`), and memory outside
the watched windows.

LANE. Personal lane, public sources only.
-/
import X86.Serialize

namespace X86.Tests.LeakParts
open X86

-- `==` on these is the derived one; the theorem below needs that it means equality.
deriving instance ReflBEq, LawfulBEq for YmmHi, ZmmHi, ZmmExt, Xmms, Mmxs, Sys, KMasks, MsErr

/-! ### The population -/

/-- ⭐ When the check is silent, the two runs are ONE state but for the general registers, the flags, the memory and the
oracle's bits. The first and the third have a part of the check each (below); the flags are derived. -/
theorem silent_check_fixes_the_state (f : Instr → Cpu → Cpu) (i : Instr) (s : Cpu) (ws : List Window)
    (h : undefinedLeakedBy f i s ws = false) :
    let a := f i { s with oracle := zeroOracle }
    let b := f i { s with oracle := onesOracle }
    a = { b with regs := a.regs, flags := a.flags, mem := a.mem, oracle := { b.oracle with bits := a.oracle.bits } } := by
  intro a b
  have h' : undefinedLeakedBy f i s ws = false := h
  simp only [undefinedLeakedBy, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h'
  -- each part by what it says and not by its place, so that a part taken out breaks only what rests on it
  have hx : a.xmm = b.xmm := by simp only [a, b, h']
  have hc : a.mxcsr = b.mxcsr := by simp only [a, b, h']
  have hm : a.mmx = b.mmx := by simp only [a, b, h']
  have hy : a.sys = b.sys := by simp only [a, b, h']
  have hk : a.kmask = b.kmask := by simp only [a, b, h']
  have hf : a.fsBase = b.fsBase := by simp only [a, b, h']
  have hg : a.gsBase = b.gsBase := by simp only [a, b, h']
  have hr : a.rip = b.rip := by simp only [a, b, h']
  have ho : a.oracle.cursor = b.oracle.cursor := by simp only [a, b, h']
  have hs : (match a.ms, b.ms with | none, none => true | some x, some y => x == y | _, _ => false) = true := by
    simp only [a, b, h']
  have hs' : a.ms = b.ms := by
    revert hs
    cases a.ms <;> cases b.ms <;> simp
  have ho' : a.oracle = { b.oracle with bits := a.oracle.bits } := by
    show Oracle.mk a.oracle.bits a.oracle.cursor = Oracle.mk a.oracle.bits b.oracle.cursor
    exact congrArg _ ho
  show Cpu.mk a.regs a.rip a.flags a.mem a.fsBase a.gsBase a.xmm a.mxcsr a.mmx a.kmask a.sys a.oracle a.ms
    = Cpu.mk a.regs b.rip a.flags a.mem b.fsBase b.gsBase b.xmm b.mxcsr b.mmx b.kmask b.sys { b.oracle with bits := a.oracle.bits } b.ms
  rw [← ho', ← hs', ← hr, ← hf, ← hg, ← hx, ← hc, ← hm, ← hk, ← hy]

/-! ### A plant for each part -/

/-- `step`, and then `w` if the next oracle bit is 1: one drawn bit reaches whatever `w` writes. -/
def leakInto (w : Cpu → Cpu) (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  if s.oracle.bits s.oracle.cursor then w t else t

/-- The check over NOP, from the zero state, with one watched byte. NOP draws nothing and declares nothing. -/
def fires (w : Cpu → Cpu) : Bool := undefinedLeakedBy (leakInto w) ⟨.nop none, 1⟩ {} [⟨0x100, 1⟩]

/-- The control: the same step with no change is not reported. -/
theorem no_change_is_silent : fires id = false := by decide +kernel

theorem leak_into_xmm_fires : fires (fun t => { t with xmm := { t.xmm with xmm15 := 1 } }) = true := by decide +kernel
theorem leak_into_mxcsr_fires : fires (fun t => { t with mxcsr := t.mxcsr ^^^ 1 }) = true := by decide +kernel
theorem leak_into_mmx_fires : fires (fun t => { t with mmx := { t.mmx with mm7 := 1 } }) = true := by decide +kernel
theorem leak_into_sys_fires : fires (fun t => { t with sys := { t.sys with id := true } }) = true := by decide +kernel
theorem leak_into_kmask_fires : fires (fun t => { t with kmask := { t.kmask with k7 := 1 } }) = true := by decide +kernel
theorem leak_into_fsBase_fires : fires (fun t => { t with fsBase := 1 }) = true := by decide +kernel
theorem leak_into_gsBase_fires : fires (fun t => { t with gsBase := 1 }) = true := by decide +kernel
theorem leak_into_a_register_fires : fires (fun t => { t with regs := { t.regs with r15 := 1 } }) = true := by decide +kernel
theorem leak_into_rip_fires : fires (fun t => { t with rip := t.rip + 1 }) = true := by decide +kernel
theorem leak_into_the_cursor_fires :
    fires (fun t => { t with oracle := { t.oracle with cursor := t.oracle.cursor + 1 } }) = true := by decide +kernel
theorem leak_into_the_stop_fires : fires (fun t => { t with ms := some (.unimplemented "") }) = true := by decide +kernel
theorem leak_into_memory_fires : fires (fun t => { t with mem := t.mem.write 0x100 1 }) = true := by decide +kernel

/-- The registers, the other way round: RDTSC declares the low halves of RAX and RDX, and a step that leaves both alone is
reported. -/
theorem a_declared_register_that_stays_is_reported :
    undefinedLeakedBy (fun _ s => s) ⟨.env .rdtsc, 2⟩ {} [] = true := by decide +kernel

/-! ### D720's two gaps -/

/-- A register that is drawn whole goes by its own name. -/
theorem a_whole_register_has_its_own_name (r : GPR) : partName r 64 = r.name .q := by
  simp [partName]

theorem rdrand_and_rdseed_name_the_whole_register (r : GPR) (len : Nat) (s : Cpu) :
    declaredUndefRegs ⟨.env (.rdrand .q r), len⟩ s = [r.name .q]
      ∧ declaredUndefRegs ⟨.env (.rdseed .q r), len⟩ s = [r.name .q] := by
  cases r <;> exact ⟨rfl, rfl⟩

/-- XGETBV declares the low halves of RAX and RDX where RCX leaves 0 by 2^32, and nothing elsewhere. -/
theorem xgetbv_declares_at_ecx_zero (len : Nat) (s : Cpu) :
    declaredUndefRegs ⟨.env .xgetbv, len⟩ s = if (s.regs.get .rcx).toNat % 2 ^ 32 = 0 then ["rax.lo32", "rdx.lo32"] else [] := by
  have e : ((s.regs.get .rcx).setWidth 32 = (0 : BitVec 32)) ↔ (s.regs.get .rcx).toNat % 2 ^ 32 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_setWidth]; rfl
  by_cases h : (s.regs.get .rcx).toNat % 2 ^ 32 = 0
  · rw [if_pos h]
    simp only [declaredUndefRegs, declaredUndefParts, if_pos (e.mpr h)]
    decide
  · rw [if_neg h]
    simp only [declaredUndefRegs, declaredUndefParts, if_neg (fun k => h (e.mp k))]
    decide

/-- XGETBV declares registers exactly where it does not stop, from every live state: the statement has no number of either side. -/
theorem xgetbv_declares_where_it_does_not_stop (len : Nat) (s : Cpu) :
    declaredUndefRegs ⟨.env .xgetbv, len⟩ { s with ms := none } ≠ []
      ↔ (step ⟨.env .xgetbv, len⟩ { s with ms := none }).ms = none := by
  rw [xgetbv_declares_at_ecx_zero]
  have e : ((s.regs.get .rcx).setWidth 32 = (0 : BitVec 32)) ↔ (s.regs.get .rcx).toNat % 2 ^ 32 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_setWidth]; rfl
  by_cases h : (s.regs.get .rcx).toNat % 2 ^ 32 = 0
  · have h2 := e.mpr h
    simp [h, step, stepEnv, Cpu.stopped, h2, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.draw32, Cpu.setRip]
  · have h2 : ¬ (s.regs.get .rcx).setWidth 32 = 0#32 := fun k => h (e.mp k)
    by_cases h1 : (s.regs.get .rcx).setWidth 32 = 1#32 <;>
      simp [h, step, stepEnv, Cpu.stopped, h2, h1, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.halt]

end X86.Tests.LeakParts
