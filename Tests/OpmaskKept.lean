/-
# Tests.OpmaskKept — D809 (row 591): which forms can write an opmask register

No record of the differential carries `Cpu.kmask`, for x86isa has no opmask instruction, and of the pins only those of
the forms that read or write a mask compare it. In the other constructors nothing looked at k0 to k7, so a step that
changed one of them passed every check.

`step_keeps_opmask` is said of the whole of `step`: a form that `writesOpmask` does not name leaves all eight as they
were, at every operand, length and state. A stop is covered, because a halt leaves them alone. A new constructor falls
under the theorem without being named, and its proof fails if the form writes a mask. `listed_forms_write` is the other
side: each shape on the list has an instruction that does change one, so the list is not longer than it need be.

Not said here: WHAT a listed form writes, and that it leaves the other seven alone. The pins of sets BU, BV, BX, CC and
their kin compare all eight for those.

LANE. Personal lane, public sources only.
-/
import X86.Semantics

namespace X86.Tests.OpmaskKept
open X86

/-- The forms that write an opmask register: the k moves, logic, shifts and unpacks with a k destination, the compares and
tests into a mask (a broadcast source included), and the gathers and scatters, which clear their mask as they go. -/
def writesOpmask : Op → Bool
  | .kop (.st ..) | .kop (.toGpr ..) | .kop (.ortest ..) | .kop (.test ..) => false
  | .kop _ | .kcmp .. | .kbcst (.cmp ..) => true
  | .evexk _ _ (.gather ..) | .evexk _ _ (.scatter ..) => true
  | _ => false

theorem halt_k (s : Cpu) (e : MsErr) : (s.halt e).kmask = s.kmask := by unfold Cpu.halt; split <;> rfl
theorem withSimd_k (s : Cpu) (fl : BitVec 32) (k : Cpu → Cpu) (hk : ∀ t, (k t).kmask = t.kmask) :
    (s.withSimd fl k).kmask = s.kmask := by
  unfold Cpu.withSimd
  split
  · exact halt_k s _
  · split
    · exact halt_k s _
    · exact hk _
theorem writeOperand_k (s : Cpu) (sz : Size) (nr : BitVec 64) (d : Operand) (v : Val) :
    (s.writeOperand sz nr d v).kmask = s.kmask := by
  cases d <;> first | rfl | exact halt_k _ _
theorem setRipChecked_k (s : Cpu) (v : BitVec 64) : (s.setRipChecked v).kmask = s.kmask := by
  unfold Cpu.setRipChecked; split <;> first | rfl | exact halt_k _ _
theorem setZmmEvex_k (s : Cpu) (len : EvexLen) (r : ZReg) (v : BitVec 512) : (s.setZmmEvex len r v).kmask = s.kmask := by
  cases r <;> cases len <;> rfl
theorem setZmmEvex128_k (s : Cpu) (r : ZReg) (v : BitVec 128) : (s.setZmmEvex128 r v).kmask = s.kmask := by cases r <;> rfl
theorem writeEvex_k (s : Cpu) (len : EvexLen) (a : BitVec 64) (v : BitVec 512) : (s.writeEvex len a v).kmask = s.kmask := by
  cases len <;> rfl

theorem setRip_k (s : Cpu) (v : BitVec 64) : (s.setRip v).kmask = s.kmask := rfl
theorem setReg_k (s : Cpu) (sz : Size) (r : GPR) (v : Val) (h : Bool) : (s.setReg sz r v h).kmask = s.kmask := by
  unfold Cpu.setReg; repeat' split
  all_goals rfl
theorem setFlags_k (s : Cpu) (g : Flags) : (s.setFlags g).kmask = s.kmask := rfl
theorem setXmm_k (s : Cpu) (r : XmmReg) (v : BitVec 128) : (s.setXmm r v).kmask = s.kmask := rfl
theorem setYmm_k (s : Cpu) (r : XmmReg) (a b : BitVec 128) : (s.setYmm r a b).kmask = s.kmask := rfl
theorem setXmmVex_k (s : Cpu) (r : XmmReg) (v : BitVec 128) : (s.setXmmVex128 r v).kmask = s.kmask := rfl
theorem writeMem_k (s : Cpu) (sz : Size) (a : BitVec 64) (v : Val) : (s.writeMem sz a v).kmask = s.kmask := rfl
theorem writeMem128_k (s : Cpu) (a : BitVec 64) (v : BitVec 128) : (s.writeMem128 a v).kmask = s.kmask := rfl
theorem mxcsrMove_k (st : Bool) (s : Cpu) (a nr : BitVec 64) : (mxcsrMove st s a nr).kmask = s.kmask := by
  unfold mxcsrMove; dsimp only; repeat' split
  all_goals first | rfl | exact halt_k _ _
theorem writeDown_k (s : Cpu) (nb : Nat) (a : BitVec 64) (v : BitVec 512) : (writeDown s nb a v).kmask = s.kmask := by
  unfold writeDown; repeat' split
  all_goals first | rfl | exact writeEvex_k _ _ _ _
theorem undefBit_k (s : Cpu) : s.undefBit.2.kmask = s.kmask := rfl
theorem undefVal_k (s : Cpu) (n : Nat) : (s.undefVal n).2.kmask = s.kmask := rfl
theorem popValue_k (s : Cpu) (sz : Size) : (s.popValue sz).2.kmask = s.kmask := rfl
theorem setMdPair_k (s : Cpu) (sz : Size) (lo hi : Val) : (s.setMdPair sz lo hi).kmask = s.kmask := by cases sz <;> rfl
theorem bitScan_k (rev : Bool) (sz : Size) (d : GPR) (a : Val) (nr : BitVec 64) (s : Cpu) :
    (bitScanStep rev sz d a nr s).kmask = s.kmask := by unfold bitScanStep; dsimp only; split <;> simp only [setRip_k, setReg_k, setFlags_k, undefBit_k]
theorem stringIter_k (k : StringOp) (sz : Size) (s : Cpu) : (stringIter k sz s).kmask = s.kmask := by
  cases k <;> (unfold stringIter; simp only [setReg_k, setFlags_k, writeMem_k])
theorem sysFlag_k (s : Cpu) (nr : BitVec 64) (k : SysFlagOp) : (stepSysFlag s nr k).kmask = s.kmask := by
  cases k <;> (unfold stepSysFlag; dsimp only; repeat' split) <;> first | rfl | exact halt_k _ _
theorem draw32_k (s : Cpu) (r : GPR) : (s.draw32 r).kmask = s.kmask := by unfold Cpu.draw32; exact setReg_k _ _ _ _ _
theorem drawFlagged_k (s : Cpu) (sz : Size) (r : GPR) : (s.drawFlagged sz r).kmask = s.kmask := by
  unfold Cpu.drawFlagged; dsimp only; simp only [setReg_k, setFlags_k]; rfl
theorem env_k (s : Cpu) (nr : BitVec 64) (k : EnvKind) : (stepEnv s nr k).kmask = s.kmask := by
  cases k <;> (unfold stepEnv; dsimp only; repeat' split) <;> simp only [setRip_k, draw32_k, drawFlagged_k, halt_k]
macro "peel" : tactic => `(tactic| simp only [setYmm_k, setXmmVex_k, mxcsrMove_k, undefBit_k, undefVal_k, popValue_k, setMdPair_k, bitScan_k, stringIter_k, sysFlag_k, env_k, setRip_k, setRipChecked_k, setFlags_k, setReg_k, setXmm_k, writeMem_k, writeMem128_k, setZmmEvex_k, setZmmEvex128_k,
  writeEvex_k, writeOperand_k, writeDown_k, halt_k, withSimd_k, implies_true])
macro "leaf" : tactic => `(tactic| first
  | with_reducible rfl
  | contradiction
  | (peel; done)
  | (peel; rfl)
  | rfl)
macro "leaves" : tactic => `(tactic| (dsimp only; first | leaf | ((repeat' split) <;> leaf)))

theorem pcmpstr_k (k : PcmpKind) (imm : BitVec 8) (a b : BitVec 128) (s : Cpu) (nr : BitVec 64) :
    (pcmpstrStep k imm a b s nr).kmask = s.kmask := by unfold pcmpstrStep; leaves
theorem gatherStep_k (y idxQ dataQ : Bool) (dst mask : XmmReg) (a : VEa) (s : Cpu) (nr : BitVec 64) :
    (gatherStep y idxQ dataQ dst mask a s nr).kmask = s.kmask := by
  unfold gatherStep; dsimp only; (repeat' split) <;> first | exact halt_k _ _ | rfl
set_option maxHeartbeats 400000 in
theorem stepVex_k (v : VexOp) (s : Cpu) (nr : BitVec 64) : (stepVex v s nr).kmask = s.kmask := by
  cases v
  all_goals (unfold stepVex; first | (dsimp only; first | exact pcmpstr_k _ _ _ _ _ _ | with_reducible exact mxcsrMove_k _ _ _ _ | with_reducible exact gatherStep_k _ _ _ _ _ _ _ _) | leaves)
set_option maxHeartbeats 1000000 in
theorem stepEvex_k (e : EvexOp) (s : Cpu) (nr : BitVec 64) : (stepEvex e s nr).kmask = s.kmask := by
  cases e
  all_goals (unfold stepEvex; dsimp only; first | peel | ((repeat' split) <;> peel))
theorem stepEvexBcst_k (e : EvexOp) (s : Cpu) (nr : BitVec 64) : (stepEvexBcst e s nr).kmask = s.kmask := by
  unfold stepEvexBcst; split
  · exact (stepEvex_k _ _ _).trans (writeEvex_k _ _ _ _)
  · exact halt_k _ _
theorem stepEvexRnd_k (rc : BitVec 2) (e : EvexOp) (s : Cpu) (nr : BitVec 64) : (stepEvexRnd rc e s nr).kmask = s.kmask := by
  unfold stepEvexRnd; split
  · exact stepEvex_k _ _ _
  · exact halt_k _ _
theorem stepEvexSae_k (e : EvexOp) (s : Cpu) (nr : BitVec 64) : (stepEvexSae e s nr).kmask = s.kmask := by
  unfold stepEvexSae; split
  · exact stepEvex_k _ _ _
  · exact halt_k _ _
theorem stepEvexMod_k (md : EvexMod) (e : EvexOp) (s : Cpu) (nr : BitVec 64) : (stepEvexMod md e s nr).kmask = s.kmask := by
  cases md
  · exact stepEvexBcst_k _ _ _
  · exact stepEvexRnd_k _ _ _ _
  · exact stepEvexSae_k _ _ _
theorem fpMask_k (op dbl len dst a b z m) (s : Cpu) (nr : BitVec 64) :
    (stepEvexFpMask op dbl len dst a b z m s nr).kmask = s.kmask := by
  unfold stepEvexFpMask; exact withSimd_k _ _ _ (fun _ => setZmmEvex_k _ _ _ _)
theorem stepEvexMask_k (k : KReg) (z : Bool) (e : EvexOp) (s : Cpu) (nr : BitVec 64) (h : writesOpmask (.evexk k z e) = false) :
    (stepEvexMask k z e s nr).kmask = s.kmask := by
  unfold stepEvexMask
  dsimp only
  repeat' split
  all_goals first
    | exact halt_k _ _
    | exact fpMask_k _ _ _ _ _ _ _ _ _ _
    | exact stepEvex_k _ _ _
    | exact (writeEvex_k _ _ _ _).trans (stepEvex_k _ _ _)
    | exact (setZmmEvex_k _ _ _ _).trans (stepEvex_k _ _ _)
    | (simp [writesOpmask] at h)
theorem stepEvexMaskMod_k (k : KReg) (z : Bool) (md : EvexMod) (e : EvexOp) (s : Cpu) (nr : BitVec 64) :
    (stepEvexMaskMod k z md e s nr).kmask = s.kmask := by
  unfold stepEvexMaskMod
  dsimp only
  repeat' split
  all_goals first
    | exact halt_k _ _
    | exact stepEvexMod_k _ _ _ _
    | exact (setZmmEvex_k _ _ _ _).trans (stepEvexMod_k _ _ _ _)
theorem stepKSel_k (wm : KReg) (z : Bool) (c : KSel) (s : Cpu) (nr : BitVec 64) : (stepKSel wm z c s nr).kmask = s.kmask := by
  cases c <;> (unfold stepKSel; leaves)

theorem stepKBcst_k (f : KBcst) (s : Cpu) (nr : BitVec 64) (h : writesOpmask (.kbcst f) = false) :
    (stepKBcst f s nr).kmask = s.kmask := by
  cases f with
  | cmp => simp [writesOpmask] at h
  | sel wm z c =>
    unfold stepKBcst; dsimp only; split
    · exact (stepKSel_k _ _ _ _ _).trans (writeEvex_k _ _ _ _)
    · exact halt_k _ _

theorem stepKOp_k (k : KOp) (s : Cpu) (nr : BitVec 64) (h : writesOpmask (.kop k) = false) : (stepKOp k s nr).kmask = s.kmask := by
  cases k <;> first | rfl | (unfold stepKOp; dsimp only; split <;> rfl) | (exact absurd h (by simp [writesOpmask]; done))

set_option maxHeartbeats 2000000 in
/-- Every form but the ones `writesOpmask` names leaves k0 to k7 alone, at every operand, length and state. -/
theorem step_keeps_opmask (op : Op) (len : Nat) (s : Cpu) (h : writesOpmask op = false) :
    (step ⟨op, len⟩ s).kmask = s.kmask := by
  unfold step
  split
  · rfl
  rename_i h0
  split
  · exact halt_k _ _
  rename_i h1
  clear h0 h1
  cases op
  case vex v => exact stepVex_k v s _
  case evex e => exact stepEvex_k e s _
  case evexb e => exact stepEvexBcst_k e s _
  case evexr rc e => exact stepEvexRnd_k rc e s _
  case evexs e => exact stepEvexSae_k e s _
  case evexk k z e => exact stepEvexMask_k k z e s _ h
  case evexkm k z md e => exact stepEvexMaskMod_k k z md e s _
  case kbcst f => exact stepKBcst_k f s _ h
  case kop k => exact stepKOp_k k s _ h
  case ksel wm z c => exact stepKSel_k wm z c s _
  case kcmp => simp [writesOpmask] at h
  all_goals (first | (dsimp only; exact pcmpstr_k _ _ _ _ _ _) | leaves)

/-- A use: KORTEST reads two masks and writes the flags. -/
theorem kortest_keeps_opmask (sz : Size) (a b : KReg) (len : Nat) (s : Cpu) :
    (step ⟨.kop (.ortest sz a b), len⟩ s).kmask = s.kmask := step_keeps_opmask _ _ _ rfl

/-- One instruction for each shape on the list. From k0 = 2, k1 = 1 and the rest of the machine at rest each of them is a
listed form, does not stop, and leaves the masks other than it found them. -/
theorem listed_forms_write :
    ([.kop (.mov .q .k1 .k0), .kop (.ld .b .k1 { base := some .rbx }), .kop (.fromGpr .b .k1 .rax),
      .kop (.bin .and .q .k1 .k0 .k0), .kop (.not .q .k1 .k1), .kop (.shl .q .k1 .k1 1), .kop (.shr .q .k1 .k1 1),
      .kop (.unpck .bw .k1 .k0 .k0), .kcmp .k0 (.pcmp .eq false .b .l128 .k2 (.lo .x1) (.lo .x2)),
      .kbcst (.cmp .k0 (.pcmpm .eq false .d .l128 .k2 (.lo .x1) { base := some .rbx })),
      .evexk .k1 false (.gather false false false .l128 (.lo .x2) { base := .rbx, index := .lo .x1, scale := .s1, disp := 0 }),
      .evexk .k1 false (.scatter false false false .l128 { base := .rbx, index := .lo .x1, scale := .s1, disp := 0 } (.lo .x2))]
      : List Op).all (fun op =>
        let s : Cpu := { kmask := { k0 := 2, k1 := 1 } }
        let t := step ⟨op, 6⟩ s
        writesOpmask op && t.ms.isNone && t.kmask != s.kmask) = true := by decide

end X86.Tests.OpmaskKept
