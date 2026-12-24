import X86
/-! D716 (row 461): the numbers of the model that no pin, no case and no gate asked (D713), each held by the manual's rule, said without the model's own number.

A statement here asks its own gap and no more. Where it says that the bits above a field are not read, or has a function of the model on both sides, the rest of
that function is held by the pins (D722 has the list). `pcmpstr_refuses` is no rule of the manual: it says which part of it the model has.

Where a rule can be said over every input it is said so. The last section has values, worked out by hand from the manual.
A lab copy of the model with one number moved at a time fails each of them: 138 of 138 (`paris/r458-moved-numbers`, Tests/NumbersInst.lean). D713's table has six gaps more since
D721 and D722; one of them is `pcmpstr_ignores_bit_7`'s, and near rows of the probe or a vector hold the other five.
LANE. Personal lane, public sources only: Intel SDM Vol. 2 (each instruction's own page) and FIPS 197. -/
namespace X86.Tests.Numbers
open X86

/-! ## The AES S-box, from its definition (FIPS 197 §5.1.1) -/

/-- Times x in GF(2^8), modulo x^8 + x^4 + x^3 + x + 1 (FIPS 197 §4.2). -/
def xtime (a : BitVec 8) : BitVec 8 := (a <<< 1) ^^^ (if a.getLsbD 7 then 0x1B else 0)

/-- The product in GF(2^8), by the bits of `b`, the lowest first. -/
def gfTimes : Nat → BitVec 8 → BitVec 8 → BitVec 8
  | 0, _, _ => 0
  | n + 1, a, b => (if b.getLsbD 0 then a else 0) ^^^ gfTimes n (xtime a) (b >>> 1)

/-- The affine map: b_i + b_(i+4) + b_(i+5) + b_(i+6) + b_(i+7) + c_i, the indices modulo 8 and c = 0x63. -/
def affine (b : BitVec 8) : BitVec 8 := b ^^^ b.rotateLeft 1 ^^^ b.rotateLeft 2 ^^^ b.rotateLeft 3 ^^^ b.rotateLeft 4 ^^^ 0x63

/-- Its inverse; `affine_unaffine` says that it is one. -/
def unaffine (y : BitVec 8) : BitVec 8 := y.rotateLeft 1 ^^^ y.rotateLeft 3 ^^^ y.rotateLeft 6 ^^^ 0x05

set_option maxRecDepth 20000 in
theorem affine_unaffine : (List.range 256).all (fun n => affine (unaffine (BitVec.ofNat 8 n)) == BitVec.ofNat 8 n) = true := by decide

set_option maxRecDepth 20000 in
/-- Entry x of the table is the affine map of x's inverse, and 0 stands for its own. -/
theorem aesSbox_fips197 : aesSbox.length = 256 ∧ (List.range 256).all (fun n =>
    let b := unaffine (aesSbox.getD n 0)
    if n = 0 then b == 0 else gfTimes 8 (BitVec.ofNat 8 n) b == 1) = true := by decide

/-! ## Rules over every input -/

variable {s : Cpu} {len : Nat}
attribute [local simp] Cpu.stopped Cpu.setRip

theorem step_vzeroall (h : Live s) :
    step ⟨.vex .vzeroall, len⟩ s = { s with xmm := { zext := s.xmm.zext }, rip := s.rip + BitVec.ofNat 64 len } := by
  simp [step, stepVex, h]

set_option maxRecDepth 20000 in
/-- SDM Vol. 2C, VZEROALL: all sixteen registers, bits MAXVL-1:0. -/
theorem vzeroall_clears (h : Live s) (r : XmmReg) : (step ⟨.vex .vzeroall, len⟩ s).getZmm (.lo r) = 0 := by
  rw [step_vzeroall h]; cases r <;> exact (by decide : (0#256 ++ 0#128 ++ 0#128 : BitVec 512) = 0)

theorem vzeroall_keeps_the_upper_sixteen (h : Live s) (r : XmmReg) : (step ⟨.vex .vzeroall, len⟩ s).getZmm (.hi r) = s.getZmm (.hi r) := by
  rw [step_vzeroall h]; rfl

theorem low3 (i : BitVec 8) : (i &&& 7).toNat % 8 = i.toNat % 8 := by revert i; decide
theorem low6 (i : BitVec 8) : (i &&& 63).toNat % 8 = i.toNat % 8 ∧ (i &&& 63).toNat / 8 % 8 = i.toNat / 8 % 8 := by revert i; decide

/-- SDM Vol. 2B, MPSADBW: no bit of imm8 above bit 2 is read. -/
theorem mpsadbw_reads_three_bits (imm : BitVec 8) (dst src : XmmReg) :
    step ⟨.mpsadbw imm dst src, len⟩ s = step ⟨.mpsadbw (imm &&& 7) dst src, len⟩ s := by
  simp only [step, low3]; rfl

theorem vmpsadbw_reads_three_bits (imm : BitVec 8) (dst a b : XmmReg) :
    step ⟨.vex (.vexmpsadbw imm dst a b), len⟩ s = step ⟨.vex (.vexmpsadbw (imm &&& 7) dst a b), len⟩ s := by
  simp only [step, stepVex, low3]; rfl

/-- VMPSADBW at 256 bits: no bit of imm8 above bit 5 is read. Which lane takes which three bits is held by the pins of Tests.AnchorsTail. -/
theorem vmpsadbw256_reads_six_bits (imm : BitVec 8) (dst a b : XmmReg) :
    step ⟨.vex (.vexmpsadbw256 imm dst a b), len⟩ s = step ⟨.vex (.vexmpsadbw256 (imm &&& 63) dst a b), len⟩ s := by
  simp only [step, stepVex, low6]; rfl

/-- `Value.bextr`, the rule of BEXTR (SDM Vol. 2A): no bit of the control above bit 15 is read. Which byte is START and which is LEN is held by the pins of Tests.AnchorsBmi. -/
theorem bextr_reads_sixteen_bits (sz : Size) (v ctl : Val) : Value.bextr sz v ctl = Value.bextr sz v (ctl &&& 0xFFFF) := by
  have h : (ctl &&& 0xFFFF).toNat = ctl.toNat % 65536 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod ctl.toNat 16
  have h1 : ctl.toNat % 65536 % 256 = ctl.toNat % 256 := by omega
  have h2 : ctl.toNat % 65536 / 256 % 256 = ctl.toNat / 256 % 256 := by omega
  simp only [Value.bextr, h, h1, h2]

/-- `Flags.adcCF`, the rule of ADC's CF: the sum of the two operands and the carry reaches 2^n. -/
theorem adcCF_is_the_carry (sz : Size) (a b : Val) (cin : Bool) :
    Flags.adcCF sz a b cin = true ↔ 2 ^ sz.bits ≤ Value.uval sz a + Value.uval sz b + cin.toNat := by
  cases cin <;> simp [Flags.adcCF]

theorem aligned16_is_mod (a : BitVec 64) : aligned16 a = decide (a.toNat % 16 = 0) := by
  have h : a.toNat &&& 15 = a.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod a.toNat 4
  rw [Bool.eq_iff_iff]; simp [aligned16, ← BitVec.toNat_inj, h]

theorem alignedEvex_is_mod (len : EvexLen) (a : BitVec 64) : alignedEvex len a = decide (a.toNat % (len.bits / 8) = 0) := by
  have h4 : a.toNat &&& 15 = a.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod a.toNat 4
  have h5 : a.toNat &&& 31 = a.toNat % 32 := Nat.and_two_pow_sub_one_eq_mod a.toNat 5
  have h6 : a.toNat &&& 63 = a.toNat % 64 := Nat.and_two_pow_sub_one_eq_mod a.toNat 6
  rw [Bool.eq_iff_iff]; cases len <;> simp [alignedEvex, EvexLen.bits, ← BitVec.toNat_inj, h4, h5, h6]

/-- The draw behind a 32-bit register of RDTSC and its kin spends 32 undefined bits, no more and no fewer. -/
theorem draw32_spends_32 (r : GPR) : (s.draw32 r).oracle.cursor = s.oracle.cursor + 32 := by
  simp [Cpu.draw32, Cpu.undefVal, Cpu.setReg]

/-- XGETBV stops at every ECX above 1, for the model has no register there. That bits 63:32 of RCX are not read is in the statement. -/
theorem xgetbv_above_one_stops (h : Live s) (hc : 1 < (s.regs.get .rcx).toNat % 2 ^ 32) :
    (step ⟨.env .xgetbv, len⟩ s).ms ≠ none := by
  have h0 : (s.regs.get .rcx).setWidth 32 ≠ 0#32 := by intro e; have := congrArg BitVec.toNat e; simp at this; omega
  have h1 : (s.regs.get .rcx).setWidth 32 ≠ 1#32 := by intro e; have := congrArg BitVec.toNat e; simp at this; omega
  simp [step, stepEnv, h, h0, h1, Cpu.halt]

/-- VPCONFLICTD from memory is the rule over all 4, 8 or 16 doublewords of the length. That the rule reads the highest one is held by D722's rows. -/
theorem vpconflictd_mem_counts (h : Live s) (n : EvexLen) (dst : ZReg) (ea : Ea) (hl : ea.lock = false) :
    step ⟨.evex (.pconflictm n dst ea), len⟩ s =
      let nr := s.rip + BitVec.ofNat 64 len
      (s.setZmmEvex n dst (conflictVec (match n with | .l128 => 4 | .l256 => 8 | .l512 => 16) (s.readEvex n (ea.addr s nr)))).setRip nr := by
  cases n <;> simp [step, stepEvex, Op.lockIllegal, Op.anyLocked, EvexOp.anyLocked, Op.lockable, h, hl, EvexLen.bits]

/-- The scale 0 is no case of its own: `rndscaleVec`, the vector rule at scale 0, is `rndscaleLane` at scale 0 in each quadword. -/
theorem rndscaleVec_is_scale_0 (k mode : Nat) (v : BitVec 512) :
    rndscaleVec k mode v = elemVec 64 k fun j => rndscaleLane true 0 mode (elemAt 64 v j) := by
  simp [rndscaleVec, elemVec, elemAt, C10a.rndscaleLane_zero]

/-- SDM Vol. 2C, VRNDSCALEPD: the scale is imm8[7:4], at every imm8. -/
theorem vrndscalepd_scale (h : Live s) (n : EvexLen) (dst src : ZReg) (imm : BitVec 8) :
    step ⟨.evex (.prndscale n dst src imm), len⟩ s =
      let r := elemVec 64 (match n with | .l128 => 2 | .l256 => 4 | .l512 => 8) fun j =>
        rndscaleLane true (imm >>> 4).toNat (roundMode imm s.mxcsr) (elemAt 64 (s.getZmm src) j)
      s.withSimd (roundFlags imm r.2) fun s => (s.setZmmEvex n dst r.1).setRip (s.rip + BitVec.ofNat 64 len) := by
  have hi : (imm >>> 4).toNat = imm.toNat / 16 := by simp [Nat.shiftRight_eq_div_pow]
  rw [hi]; by_cases h0 : imm.toNat / 16 = 0 <;> cases n <;> simp [step, stepEvex, Op.lockIllegal, Op.anyLocked, EvexOp.anyLocked, Op.lockable, h, EvexLen.bits, h0, rndscaleVec_is_scale_0] <;> rfl

theorem vrndscalepd_mem_scale (h : Live s) (n : EvexLen) (dst : ZReg) (ea : Ea) (hl : ea.lock = false) (imm : BitVec 8) :
    step ⟨.evex (.prndscalem n dst ea imm), len⟩ s =
      let nr := s.rip + BitVec.ofNat 64 len
      let r := elemVec 64 (match n with | .l128 => 2 | .l256 => 4 | .l512 => 8) fun j =>
        rndscaleLane true (imm >>> 4).toNat (roundMode imm s.mxcsr) (elemAt 64 (s.readEvex n (ea.addr s nr)) j)
      s.withSimd (roundFlags imm r.2) fun s => (s.setZmmEvex n dst r.1).setRip nr := by
  have hi : (imm >>> 4).toNat = imm.toNat / 16 := by simp [Nat.shiftRight_eq_div_pow]
  rw [hi]; by_cases h0 : imm.toNat / 16 = 0 <;> cases n <;> simp [step, stepEvex, Op.lockIllegal, Op.anyLocked, EvexOp.anyLocked, Op.lockable, h, hl, EvexLen.bits, h0, rndscaleVec_is_scale_0]

/-- SDM Vol. 2B, §4.1, of both values of imm8[7]: "This bit currently has no defined effect, should be 0." `pcmpstrRule` reads nothing of it. (Where
the model has no rule the step halts, and its message names the whole imm8.) -/
theorem pcmpstr_ignores_bit_7 (imm : BitVec 8) (a b : BitVec 128) (la lb : Nat) :
    pcmpstrRule imm a b la lb = pcmpstrRule (imm &&& 0x7F) a b la lb := by
  have h : ∀ i : BitVec 8, (i &&& 0x7F).toNat % 4 = i.toNat % 4 ∧ (i &&& 0x7F).toNat / 4 % 4 = i.toNat / 4 % 4
      ∧ (i &&& 0x7F).toNat / 16 % 4 = i.toNat / 16 % 4 ∧ (i &&& 0x7F).toNat / 64 % 2 = i.toNat / 64 % 2 := by decide
  obtain ⟨h1, h2, h3, h4⟩ := h imm
  simp only [pcmpstrRule, h1, h2, h3, h4]

/-- Where `pcmpstrRule` has an answer: bytes (imm8[0] = 0), equal any or equal each (imm8[2] = 0), the least index or the bit mask (imm8[6] = 0). It refuses all else. -/
theorem pcmpstr_refuses (imm : BitVec 8) (a b : BitVec 128) (la lb : Nat) :
    (pcmpstrRule imm a b la lb).isNone = (imm.getLsbD 0 || imm.getLsbD 2 || imm.getLsbD 6) := by
  have h : ∀ i : BitVec 8, (!(i.toNat % 4 == 0 || i.toNat % 4 == 2) || !(i.toNat / 4 % 4 == 0 || i.toNat / 4 % 4 == 2) || i.toNat / 64 % 2 != 0)
      = (i.getLsbD 0 || i.getLsbD 2 || i.getLsbD 6) := by decide
  rw [← h imm]
  cases c : (!(imm.toNat % 4 == 0 || imm.toNat % 4 == 2) || !(imm.toNat / 4 % 4 == 0 || imm.toNat / 4 % 4 == 2) || imm.toNat / 64 % 2 != 0) <;>
    simp only [pcmpstrRule, c] <;> rfl

/-! ## Values, by hand from the manual -/

set_option maxRecDepth 20000 in
/-- Two SNaNs whose highest payload bit is set (the bit under the quiet bit, SDM Vol. 1 §4.8.3.4), one in each format: the lane rules of ROUND, VRNDSCALE (at scale 3),
VGETEXP and VGETMANT (at imm8[3:0] = 0) quiet each and raise IE; the quiet bit is set and the payload stays. -/
theorem snan_high_payload :
    ((List.range 4).all (fun m => roundLane false m 0x7FA00000 == (0x7FE00000, 1) && roundLane true m 0xFFF4000000000001 == (0xFFFC000000000001, 1)
      && rndscaleLane false 3 m 0x7FA00000 == (0x7FE00000, 1) && rndscaleLane true 3 m 0xFFF4000000000001 == (0xFFFC000000000001, 1))
    && getexpLane false 0x7FA00000 == (0x7FE00000, 1) && getexpLane true 0xFFF4000000000001 == (0xFFFC000000000001, 1)
    && getmantLane false 0 0x7FA00000 == (0x7FE00000, 1) && getmantLane true 0 0xFFF4000000000001 == (0xFFFC000000000001, 1)) = true := by decide

set_option maxRecDepth 20000 in
/-- SDM Vol. 2C, VPBROADCASTM: the mask's low byte (or word), zero-extended, in each element; an even mask, and one whose low byte is 0. Said of `bcstmBits`, which writes the elements;
the width that `stepKSel` gives it is asked by the near rows of Tests/AnchorsKsel.lean (D721). -/
theorem broadcastm_even :
    bcstmBits 64 8 2 0x102 = 2 ||| (2 <<< 64) ∧ bcstmBits 64 8 2 0x100 = 0 ∧ bcstmBits 32 16 4 0x18000 = 0x8000 * (1 ||| (1 <<< 32) ||| (1 <<< 64) ||| (1 <<< 96)) := by decide

/-- A state that can run: MXCSR as given. -/
def simd (mxcsr : BitVec 32) : Cpu := { oracle := Oracle.zero, mxcsr := mxcsr }

set_option maxRecDepth 20000 in
/-- SDM Vol. 1 §11.5.1, of `withSimd` at one state: flag i raised with its mask (bit 7 + i) clear stops the machine, for each of the six alone; with every mask set it does not, and the flag's bit is set. -/
theorem each_exception_alone : (List.range 6).all (fun i =>
    ((simd (0x1F80 ^^^ (0x80 <<< i))).withSimd (1 <<< i) id).ms.isSome
    && ((simd 0x1F80).withSimd (1 <<< i) id).ms.isNone && ((simd 0x1F80).withSimd (1 <<< i) id).mxcsr == (0x1F80 ||| (1 <<< i))) = true := by decide

set_option maxRecDepth 20000 in
/-- SDM Vol. 2B, PSLLW, PSRLW and PSRAW: the count is all 64 low bits, so 2^63 + 1 clears the one word that is not 0, to the left and to the right, and PSRAW fills it with its sign. The word
is 0x8001: a count cut to 63 bits is 1, and leaves 0x0002, 0x4000 and 0xC000 (D735; of 0x8000 a shift to the left by one leaves 0 too). -/
theorem count_with_bit_63 :
    let s := ((simd 0x1F80).setXmm .x0 0x8001).setXmm .x1 0x8000000000000001
    (step ⟨.vshiftx .sll .w16 .x0 .x1, 4⟩ s).getXmm .x0 = 0 ∧ (step ⟨.vshiftx .srl .w16 .x0 .x1, 4⟩ s).getXmm .x0 = 0
    ∧ (step ⟨.vshiftx .sra .w16 .x0 .x1, 4⟩ s).getXmm .x0 = 0xFFFF := by decide

set_option maxRecDepth 20000 in
/-- A clear mask stops nothing by itself (SDM Vol. 2A, LDMXCSR). ADDSS runs with IE alone unmasked and a quiet NaN, which raises nothing; and with all six
flags set beside six clear masks and an exact sum, 4 + 1. x86isa stops at the second (D735), so no case of the differential can ask it. -/
theorem a_clear_mask_alone_runs :
    let q := step ⟨.varith .add .d .x0 .x1, 4⟩ (((simd 0x1F00).setXmm .x0 0x40800000).setXmm .x1 0x7FC00001)
    let p := step ⟨.varith .add .d .x0 .x1, 4⟩ (((simd 0x003F).setXmm .x0 0x40800000).setXmm .x1 0x3F800000)
    q.ms.isNone = true ∧ q.getXmm .x0 = 0x7FC00001 ∧ q.mxcsr = 0x1F00 ∧ p.ms.isNone = true ∧ p.getXmm .x0 = 0x40A00000 ∧ p.mxcsr = 0x003F := by decide

set_option maxRecDepth 20000 in
/-- Tininess after rounding (SDM Vol. 1 §4.9.1.5): 2^-127 less a half unit of 24 bits rounds up to 2^-127, a binade under the least normal, so UE and PE are raised. -/
theorem tiny_where_the_rounding_carries : SoftFloat.roundPack SoftFloat.binary32 0 false (2 ^ 25 - 1) (-152) = (0x00400000, 0x30) := by decide

end X86.Tests.Numbers
