/-
# X86.Kop — access to the opmask registers k0-7 (Z2-1, D567)

`Cpu.getK` and `Cpu.setK` read and write one opmask register (`Cpu.kmask`, Z2-0's state, D566), and their lemmas say a
write is read back and touches nothing else.  The forms that use them are `KOp` (`X86/Syntax.lean`), stepped by `stepKOp`
(`X86/Semantics.lean`).

⭐ A NEW MODULE, for `X86/Evex.lean`'s reason: new state access and its lemmas are priced as a new unit.

LANE. Personal lane, public sources only.  See CLAUDE.md.
-/
import X86.State

namespace X86

namespace Cpu

/-- Z2-1 (D567): read opmask register `k`, all 64 bits. -/
def getK (s : Cpu) (k : KReg) : BitVec 64 := s.kmask.get k

/-- Z2-1 (D567): write opmask register `k`, all 64 bits. -/
def setK (s : Cpu) (k : KReg) (v : BitVec 64) : Cpu := { s with kmask := s.kmask.set k v }

/-- Z2-1 (D567): a write is read back. -/
@[simp] theorem getK_setK_same (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).getK k = v :=
  KMasks.get_set_same _ _ _

/-- Z2-1 (D567): a write to one opmask register leaves every other one alone. -/
theorem getK_setK_other (s : Cpu) (k j : KReg) (v : BitVec 64) (h : j ≠ k) : (s.setK k v).getK j = s.getK j :=
  KMasks.get_set_other _ _ _ _ h

/-- Z2-1 (D567): an opmask write leaves the registers, flags, memory, vector file, RIP and model state alone. -/
@[simp] theorem setK_regs (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).regs = s.regs := rfl
@[simp] theorem setK_flags (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).flags = s.flags := rfl
@[simp] theorem setK_mem (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).mem = s.mem := rfl
@[simp] theorem setK_xmm (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).xmm = s.xmm := rfl
@[simp] theorem setK_rip (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).rip = s.rip := rfl
@[simp] theorem setK_ms (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).ms = s.ms := rfl
@[simp] theorem setK_mxcsr (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).mxcsr = s.mxcsr := rfl
@[simp] theorem setK_mmx (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).mmx = s.mmx := rfl
@[simp] theorem setK_x87 (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).x87 = s.x87 := rfl
@[simp] theorem setK_fsBase (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).fsBase = s.fsBase := rfl
@[simp] theorem setK_gsBase (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).gsBase = s.gsBase := rfl
@[simp] theorem setK_oracle (s : Cpu) (k : KReg) (v : BitVec 64) : (s.setK k v).oracle = s.oracle := rfl

end Cpu

end X86
