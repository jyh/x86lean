import Tests.Numbers
/-! LAB (D716, P2): instances of the rules of Tests/Numbers.lean that speak of every state or input. The program evaluates each in the model with a number moved; the proofs are left out, for the control runs them. -/
namespace X86.Tests.NumbersInst
open X86 X86.Tests.Numbers
def st : Cpu := (((simd 0x1F80).setXmm .x0 0x0F1E2D3C4B5A69788796A5B4C3D2E1F0).setXmm .x1 0x3FF40000000000003FF4000000000000).setXmm .x2 0x00FF10EE21DD32CC43BB54AA65997688
theorem i_vzeroall : XmmReg.all.all (fun r => (step ⟨.vex .vzeroall, 3⟩ st).getZmm (.lo r) == 0) = true := sorry
theorem i_conflict : (step ⟨.evex (.pconflictm .l512 (.lo .x3) {}), 6⟩ st).getZmm (.lo .x3) = conflictVec 16 0 := sorry
-- 1.5 is exact at scale 1 (a multiple of a half) and rounds to 2 at scale 0
theorem i_rnd : (step ⟨.evex (.prndscale .l128 (.lo .x3) (.lo .x1) 0x10), 7⟩ (st.setXmm .x1 0x3FF80000000000003FF8000000000000)).getXmm .x3 = 0x3FF80000000000003FF8000000000000 := sorry
theorem i_rndm : ((step ⟨.evex (.prndscalem .l128 (.lo .x3) {} 0x10), 7⟩ (st.writeMem .q 0 0x3FF8000000000000)).getXmm .x3).setWidth 64 = 0x3FF8000000000000 := sorry
def mp (i : BitVec 8) : BitVec 128 := (step ⟨.mpsadbw i .x0 .x2, 6⟩ st).getXmm .x0
theorem i_mpsadbw : (List.range 256).all (fun n => mp (BitVec.ofNat 8 n) == mp (BitVec.ofNat 8 n &&& 7)) = true := sorry
def vm (i : BitVec 8) : BitVec 128 := (step ⟨.vex (.vexmpsadbw i .x3 .x0 .x2), 6⟩ st).getXmm .x3
theorem i_vmpsadbw : (List.range 256).all (fun n => vm (BitVec.ofNat 8 n) == vm (BitVec.ofNat 8 n &&& 7)) = true := sorry
def st2 : Cpu := (st.setYmm .x0 0x0F1E2D3C4B5A69788796A5B4C3D2E1F0 0x1032547698BADCFE0123456789ABCDEF).setYmm .x2 0x00FF10EE21DD32CC43BB54AA65997688 0x13579BDF02468ACE0F1E2D3C4B5A6978
def vm2 (i : BitVec 8) : BitVec 512 := (step ⟨.vex (.vexmpsadbw256 i .x3 .x0 .x2), 6⟩ st2).getZmm (.lo .x3)
theorem i_vmpsadbw256 : (List.range 256).all (fun n => vm2 (BitVec.ofNat 8 n) == vm2 (BitVec.ofNat 8 n &&& 63)) = true := sorry
theorem i_bextr : [0x10F00, 0xABCD0804, 0x100000803, 0xFF0100].all (fun c => Value.bextr .q 0x123456789ABCDEF0 c == Value.bextr .q 0x123456789ABCDEF0 (c &&& 0xFFFF)) = true := sorry
theorem i_adc : [Size.b, .w, .d, .q].all (fun z => [0, 1, 2, 3].all fun (k : Nat) => [false, true].all fun c =>
    let a := BitVec.ofNat 64 (2 ^ z.bits - k); Flags.adcCF z a 0 c == decide (2 ^ z.bits ≤ Value.uval z a + c.toNat)) = true := sorry
theorem i_aligned : (List.range 130).all (fun n => aligned16 (BitVec.ofNat 64 n) == decide (n % 16 = 0)
    && [(EvexLen.l128, 16), (.l256, 32), (.l512, 64)].all fun (l, k) => alignedEvex l (BitVec.ofNat 64 n) == decide (n % k = 0)) = true := sorry
theorem i_draw32 : (st.draw32 .rax).oracle.cursor = 32 := sorry
theorem i_xgetbv : [2, 3, 0x80000000, 0x80000001].all (fun c => (step ⟨.env .xgetbv, 3⟩ { st with regs := { rcx := c } }).ms.isSome) = true := sorry
def pc (i : BitVec 8) : Option (BitVec 16 × Nat × Bool) := (pcmpstrRule i 0x0F1E2D3C4B5A69788796A5B4C3D2E100 0x00FF10EE21DD32CC43BB54AA6599D200 16 16).map fun r => (r.res, r.idx, r.cf)
theorem i_pcmp : (List.range 256).all (fun n => let i := BitVec.ofNat 8 n; pc i == pc (i &&& 0x7F) && (pc i).isNone == (i.getLsbD 0 || i.getLsbD 2 || i.getLsbD 6)) = true := sorry
end X86.Tests.NumbersInst
