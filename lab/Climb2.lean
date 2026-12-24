import EveryMore
/-! Row 504 (d), the open rows again: each lemma at reducible transparency, so that one that does not fit is refused at once and spends no heartbeats. SHARD is written by the job. -/
open X86
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
namespace Moved.Static
/-! ### Row 504 (d), CALLEE-LOW and SIGN: what a format reads of its 64-bit carrier -/
structure Part (f : SoftFloat.Fmt) (x y : BitVec 64) : Prop where
  mant : f.mant x = f.mant y
  expo : f.expo x = f.expo y
  quiet : x.getLsbD (f.mw - 1) = y.getLsbD (f.mw - 1)
structure Full (f : SoftFloat.Fmt) (x y : BitVec 64) : Prop where
  part : Part f x y
  sign : f.sign x = f.sign y
  mag : f.mag x = f.mag y
  low : x &&& ((1 <<< f.w) - 1) = y &&& ((1 <<< f.w) - 1)
theorem Part.rfl' {f : SoftFloat.Fmt} {x : BitVec 64} : Part f x x := ⟨rfl, rfl, rfl⟩
theorem Full.rfl' {f : SoftFloat.Fmt} {x : BitVec 64} : Full f x x := ⟨Part.rfl', rfl, rfl, rfl⟩
def Below (x y : BitVec 64) : Prop := ∀ i, i < 63 → x.getLsbD i = y.getLsbD i
theorem below_in (x : BitVec 64) : Below (numTop.In x) x := fun i h => in_bit x i (by omega)
theorem below_out (x : BitVec 64) : Below (numTop.Out x) x := fun i h => out_bit x i (by omega)
theorem same_and0 {x y : BitVec 64} (h : Below x y) (c : BitVec 64) (hc : c.toNat < 2 ^ 63) : x &&& c = y &&& c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases q : i < 63
  · rw [h _ q]
  · rw [show c.getLsbD i = false from Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
theorem same_and {x y : BitVec 64} (h : Below x y) (k : Nat) (c : BitVec 64) (hc : c.toNat * 2 ^ k < 2 ^ 63) : (x >>> k) &&& c = (y >>> k) &&& c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  by_cases q : k + i < 63
  · rw [h _ q]
  · have a : c.toNat * 2 ^ k < 2 ^ i * 2 ^ k := Nat.lt_of_lt_of_le hc (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    rw [show c.getLsbD i = false from Nat.testBit_lt_two_pow (Nat.lt_of_mul_lt_mul_right a)]; simp
theorem part32 {x y : BitVec 64} (h : Below x y) : Part SoftFloat.binary32 x y := ⟨same_and0 h _ (by decide), same_and h 23 _ (by decide), h 22 (by decide)⟩
theorem part64 {x y : BitVec 64} (h : Below x y) : Part SoftFloat.binary64 x y := ⟨same_and0 h _ (by decide), same_and h 52 _ (by decide), h 51 (by decide)⟩
theorem full32 {x y : BitVec 64} (h : Below x y) : Full SoftFloat.binary32 x y := ⟨part32 h, h 31 (by decide), same_and0 h _ (by decide), same_and0 h _ (by decide)⟩
theorem partIf {c : Prop} [Decidable c] {x y : BitVec 64} (h : Below x y) : Part (if c then SoftFloat.binary64 else SoftFloat.binary32) x y := by
  split
  · exact part64 h
  · exact part32 h
section
variable {f : SoftFloat.Fmt} {x y a a' b b' : BitVec 64}
theorem Full.kept (h : Full f x y) (q : BitVec 64) : (x ||| q) &&& ((1 <<< f.w) - 1) = (y ||| q) &&& ((1 <<< f.w) - 1) := by
  have e := h.low; generalize ((1 <<< f.w) - 1 : BitVec 64) = l at e ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e := congrArg (fun z => z.getLsbD i) e
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at e ⊢
  revert e; cases x.getLsbD i <;> cases y.getLsbD i <;> cases l.getLsbD i <;> cases q.getLsbD i <;> decide
theorem isNaN_same (h : Part f x y) : f.isNaN x = f.isNaN y := by unfold SoftFloat.Fmt.isNaN; rw [h.mant, h.expo]
theorem isSNaN_same (h : Part f x y) : f.isSNaN x = f.isSNaN y := by unfold SoftFloat.Fmt.isSNaN; rw [isNaN_same h, h.quiet]
theorem isDen_same (h : Part f x y) : f.isDenormal x = f.isDenormal y := by unfold SoftFloat.Fmt.isDenormal; rw [h.mant, h.expo]
theorem isInf_same (h : Part f x y) : f.isInf x = f.isInf y := by unfold SoftFloat.Fmt.isInf; rw [h.mant, h.expo]
theorem isZero_same (h : Full f x y) : f.isZero x = f.isZero y := by unfold SoftFloat.Fmt.isZero; rw [h.mag]
theorem sig_same (h : Part f x y) : SoftFloat.sig f x = SoftFloat.sig f y := by unfold SoftFloat.sig; rw [h.mant, h.expo]
theorem preFlags_same (q : Bool) (ha : Part f a a') (hb : Part f b b') : SoftFloat.preFlags f q a b = SoftFloat.preFlags f q a' b' := by
  unfold SoftFloat.preFlags; rw [isNaN_same ha, isNaN_same hb, isSNaN_same ha, isSNaN_same hb, isDen_same ha, isDen_same hb]
theorem fcmp_same (ha : Full f a a') (hb : Full f b b') : SoftFloat.fcmp f a b = SoftFloat.fcmp f a' b' := by
  unfold SoftFloat.fcmp; rw [isNaN_same ha.part, isNaN_same hb.part, isZero_same ha, isZero_same hb, ha.sign, hb.sign, ha.mag, hb.mag]
theorem fmin_low {n : Nat} (ha : Full f a a') (hb : Full f b b') (ea : a.setWidth n = a'.setWidth n) (eb : b.setWidth n = b'.setWidth n) :
    (SoftFloat.fmin f a b).setWidth n = (SoftFloat.fmin f a' b').setWidth n := by
  unfold SoftFloat.fmin; rw [fcmp_same ha hb]; split <;> assumption
theorem fmax_low {n : Nat} (ha : Full f a a') (hb : Full f b b') (ea : a.setWidth n = a'.setWidth n) (eb : b.setWidth n = b'.setWidth n) :
    (SoftFloat.fmax f a b).setWidth n = (SoftFloat.fmax f a' b').setWidth n := by
  unfold SoftFloat.fmax; rw [fcmp_same ha hb]; split <;> assumption
theorem fadd_same (rc : Nat) (ha : Full f a a') (hb : Full f b b') : SoftFloat.faddsub f rc false a b = SoftFloat.faddsub f rc false a' b' := by
  unfold SoftFloat.faddsub
  simp only [isNaN_same ha.part, isNaN_same hb.part, isSNaN_same ha.part, isSNaN_same hb.part, isDen_same ha.part, isDen_same hb.part, isInf_same ha.part, isInf_same hb.part,
    isZero_same ha, isZero_same hb, ha.sign, hb.sign, sig_same ha.part, sig_same hb.part, ha.kept, hb.kept, ha.low, hb.low, Bool.false_eq_true, if_false]
theorem vadd_same (rc : Nat) (ha : Full f a a') (hb : Full f b b') : varithCall .add f rc a b = varithCall .add f rc a' b' := fadd_same rc ha hb
theorem fsqrt_same (rc : Nat) (h : Full f x y) : SoftFloat.fsqrt f rc x = SoftFloat.fsqrt f rc y := by
  unfold SoftFloat.fsqrt
  simp only [isNaN_same h.part, isSNaN_same h.part, isDen_same h.part, isInf_same h.part, isZero_same h, h.sign, sig_same h.part, h.kept, h.low]
end
/-! the packed conversion that widens reads the low half, and FMA's scalar the low quadword -/
theorem cvt_same (k : CvtKind) (rc : Nat) (h : k.widens = true) {x y : BitVec 128} (e : ∀ i, i < 2 → (x >>> (32 * i)).setWidth 64 = (y >>> (32 * i)).setWidth 64) :
    cvtpkAll k rc x = cvtpkAll k rc y := by
  have hn : k.narrows = false := by cases k <;> first | rfl | exact absurd h (by decide)
  unfold cvtpkAll
  simp only [h, hn, Bool.true_or, if_true, Bool.false_eq_true, if_false]
  exact foldl_range 2 _ _ _ (fun a i hi => by simp only [e i hi])
theorem in_shr_low {w n k : Nat} (a : BitVec w) (h : k + n < w) : (numTop.In a >>> k).setWidth n = (a >>> k).setWidth n := low_shr (in_low a h)
theorem out_shr_low {w n k : Nat} (a : BitVec w) (h : k + n < w) : (numTop.Out a >>> k).setWidth n = (a >>> k).setWidth n := low_shr (out_low a h)
theorem cvt_in (k : CvtKind) (rc : Nat) (x : BitVec 128) (h : k.widens = true) : cvtpkAll k rc (numTop.In x) = cvtpkAll k rc x := cvt_same k rc h fun i hi => in_shr_low x (by omega)
theorem cvt_out (k : CvtKind) (rc : Nat) (x : BitVec 128) (h : k.widens = true) : cvtpkAll k rc (numTop.Out x) = cvtpkAll k rc x := cvt_same k rc h fun i hi => out_shr_low x (by omega)
theorem fmaLow_in (k : FmaKind) (o : FmaOrd) (d : Bool) (rc : Nat) (p q x : BitVec 128) : fmaLow k o d rc p q (numTop.In x) = fmaLow k o d rc p q x := by
  unfold fmaLow; simp only [in_low (n := 64) x (by decide)]
theorem fmaLow_out (k : FmaKind) (o : FmaOrd) (d : Bool) (rc : Nat) (p q x : BitVec 128) : fmaLow k o d rc p q (numTop.Out x) = fmaLow k o d rc p q x := by
  unfold fmaLow; simp only [out_low (n := 64) x (by decide)]
/-! ### Row 504 (d), LOW-HALF: the low quadword of a lane-wise result reads the low quadword -/
elab "priv% " f:ident : term => do return .const (← named f) []
theorem ext_same {W m s n : Nat} {a b : BitVec W} (e : a.setWidth m = b.setWidth m) (h : s + n ≤ m) : a.extractLsb' s n = b.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e := congrArg (fun x => x.getLsbD (s + i)) e
  have c : s + i < m := by omega
  simp only [BitVec.getLsbD_setWidth, c, decide_true, Bool.true_and] at e
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', e]
theorem shl_low_gone {W m k : Nat} (x : BitVec W) (h : m ≤ k) : (x <<< k).setWidth m = 0#m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  have : i < k := by omega
  simp [this]
theorem lanes1_low {w : Nat} (f : BitVec w → BitVec w) {a b : BitVec 128} (e : a.setWidth 64 = b.setWidth 64) (h : ∀ n, n * w < 64 → n * w + w ≤ 64) :
    ∀ n, ((priv% vlanes1Aux) w f a n).setWidth 64 = ((priv% vlanes1Aux) w f b n).setWidth 64
  | 0 => rfl
  | n + 1 => by
    show ((priv% vlanes1Aux) w f a n ||| ((f (a.extractLsb' (n * w) w)).setWidth 128) <<< (n * w)).setWidth 64 = ((priv% vlanes1Aux) w f b n ||| ((f (b.extractLsb' (n * w) w)).setWidth 128) <<< (n * w)).setWidth 64
    rw [BitVec.setWidth_or, BitVec.setWidth_or, lanes1_low f e h n]
    by_cases c : n * w < 64
    · rw [ext_same e (h n c)]
    · rw [shl_low_gone _ (by omega), shl_low_gone _ (by omega)]
theorem vshift_low (op : VShiftOp) (w : VShiftW) (x : BitVec 128) (c : Nat) : (vshiftApply op w (numTop.Out x) c).setWidth 64 = (vshiftApply op w x c).setWidth 64 := by
  cases w <;> exact lanes1_low _ (out_low x (by decide)) (fun n h => by omega) _
theorem vabs_low (w : VAbsW) (x : BitVec 128) : (vabsApply w (numTop.Out x)).setWidth 64 = (vabsApply w x).setWidth 64 := by
  cases w <;> exact lanes1_low _ (out_low x (by decide)) (fun n h => by simp only [VAbsW.bits] at h ⊢; omega) _
theorem select_low (x : BitVec 128) (sel : Nat) : ∀ n, (priv% vselectAux) 16 (numTop.Out x) sel 0 n = (priv% vselectAux) 16 x sel 0 n
  | 0 => rfl
  | n + 1 => by
    show (priv% vselectAux) 16 (numTop.Out x) sel 0 n ||| (((numTop.Out x).extractLsb' ((0 + (sel >>> (2 * n)) % 4) * 16) 16).setWidth 128) <<< ((0 + n) * 16)
      = (priv% vselectAux) 16 x sel 0 n ||| ((x.extractLsb' ((0 + (sel >>> (2 * n)) % 4) * 16) 16).setWidth 128) <<< ((0 + n) * 16)
    rw [select_low x sel n, out_ext x (by have := Nat.mod_lt (sel >>> (2 * n)) (show 0 < 4 by decide); omega)]
theorem vshuf_low (x : BitVec 128) (sel : BitVec 8) : (vshufApply .lw (numTop.Out x) sel).setWidth 64 = (vshufApply .lw x sel).setWidth 64 := by
  show ((priv% vselectAux) 16 (numTop.Out x) sel.toNat 0 4 ||| ((numTop.Out x >>> 64) <<< 64)).setWidth 64 = ((priv% vselectAux) 16 x sel.toNat 0 4 ||| ((x >>> 64) <<< 64)).setWidth 64
  rw [select_low, BitVec.setWidth_or, BitVec.setWidth_or, shl_low_gone _ (by decide), shl_low_gone _ (by decide)]
theorem vinsr_low (sz : Size) (x : BitVec 128) (v : Val) (i : BitVec 8) : (vinsrApply sz (numTop.Out x) v i).setWidth 64 = (vinsrApply sz x v i).setWidth 64 := by
  unfold vinsrApply; simp only [BitVec.setWidth_or, BitVec.setWidth_and, out_low (n := 64) x (by decide)]
theorem and3 (i : BitVec 8) : (i &&& 3).toNat ≤ 3 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
theorem vextr_low (x : BitVec 128) (i : BitVec 8) : vextrApply .w (numTop.Out x) (i &&& 3) = vextrApply .w x (i &&& 3) := by
  have h := and3 i
  have k : vlaneSel .w (i &&& 3) ≤ 3 := Nat.le_trans (Nat.mod_le _ _) h
  have b : Size.w.bits = 16 := rfl
  unfold vextrApply; rw [out_ext x (by rw [b]; omega)]
/-! ### STEP-ZERO and STEP-OUT: one step more adds nothing -/
theorem shl_gone0 {w k : Nat} (x : BitVec w) (h : w ≤ k) : x <<< k = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_shiftLeft]
  have : i < k := by omega
  simp [this]
theorem or_gone0 {w k : Nat} (a x : BitVec w) (h : w ≤ k) : a ||| x <<< k = a := by rw [shl_gone0 x h]; simp
theorem shufb_more (a c : BitVec 128) : vshufbAux a c (numNat.In 16) = vshufbAux a c 16 := by
  show vshufbAux a c 16 ||| (if (c.extractLsb' (8 * 16) 8).msb then 0 else ((a.extractLsb' (8 * ((c.extractLsb' (8 * 16) 8).toNat % 16)) 8).setWidth 128) <<< (8 * 16)) = _
  split
  · simp
  · exact or_gone0 _ _ (by decide)
theorem packusd_more (d : BitVec 128) : (priv% vpackusdAux) d 0 (numNat.In 4) = (priv% vpackusdAux) d 0 4 := by
  show (priv% vpackusdAux) d 0 4 ||| ((usatDW (d.extractLsb' (4 * 32) 32)).setWidth 128) <<< ((0 + 4) * 16) = _
  rw [ext_gone d (by decide), show usatDW 0#32 = 0#16 by decide]; simp
theorem packss_more (d : BitVec 128) : (priv% vpackssAux) d 0 (numNat.In 4) = (priv% vpackssAux) d 0 4 := by
  show (priv% vpackssAux) d 0 4 ||| ((ssatW (d.extractLsb' (4 * 32) 32)).setWidth 128) <<< ((0 + 4) * 16) = _
  rw [ext_gone d (by decide), show ssatW 0#32 = 0#16 by decide]; simp
theorem packsswb_more (d : BitVec 128) : (priv% vpacksswbAux) d 0 (numNat.In 8) = (priv% vpacksswbAux) d 0 8 := by
  show (priv% vpacksswbAux) d 0 8 ||| ((ssatB (d.extractLsb' (8 * 16) 16)).setWidth 128) <<< ((0 + 8) * 8) = _
  rw [ext_gone d (by decide), show ssatB 0#16 = 0#8 by decide]; simp
theorem packus_more (d : BitVec 128) : (priv% vpackusAux) d 0 (numNat.In 8) = (priv% vpackusAux) d 0 8 := by
  show (priv% vpackusAux) d 0 8 ||| ((if (d.extractLsb' (8 * 16) 16).msb then (0 : BitVec 8) else if 255 < (d.extractLsb' (8 * 16) 16).toNat then 255 else (d.extractLsb' (8 * 16) 16).setWidth 8).setWidth 128) <<< ((0 + 8) * 8) = _
  rw [ext_gone d (by decide), show (if (0#16).msb then (0 : BitVec 8) else if 255 < (0#16).toNat then 255 else (0#16).setWidth 8) = 0#8 by decide]; simp
/-- A fold of results and flags: the step past the end adds a zero to either. -/
theorem fold_zero {w v : Nat} (n : Nat) (f : BitVec w × BitVec v → Nat → BitVec w × BitVec v) (a : BitVec w × BitVec v) (h : ∀ b, f b n = (b.1 ||| 0#w, b.2 ||| 0#v)) :
    (List.range (n + 1)).foldl f a = (List.range n).foldl f a := fold_more n f a fun b => by rw [h b]; simp
theorem or_or_again {n : Nat} (a b c : BitVec n) : (a ||| b ||| c) ||| b = a ||| b ||| c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_or]; cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
/-! ### ONE-BIT, the auxiliary carry: it reads bit 4 alone -/
theorem aux_two (a b c r : Val) (h : b.getLsbD 4 = c.getLsbD 4) : Flags.auxCarry a b r = Flags.auxCarry a c r := by
  unfold Flags.auxCarry; rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, h]
theorem aux_one (a b c r : Val) (h : b.getLsbD 4 = c.getLsbD 4) : Flags.auxCarry b a r = Flags.auxCarry c a r := by
  unfold Flags.auxCarry; rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, h]
theorem sub_zero_in (sz : Size) (a r : Val) : Flags.subOF sz (numBv.In 0) a r = Flags.subOF sz 0 a r := by
  unfold Flags.subOF; rw [show Value.msb sz (numBv.In 0) = Value.msb sz 0 by cases sz <;> decide]
end Moved.Static
open Moved.Static
macro "every3" : tactic => `(tactic| first
  | with_reducible rfl
  | with_reducible exact in_low _ (by decide) | with_reducible exact out_low _ (by decide)
  | with_reducible exact in_mod _ (by decide) | with_reducible exact out_mod _ (by decide)
  | with_reducible exact in_ext _ (by decide) | with_reducible exact out_ext _ (by decide)
  | with_reducible exact preFlags_same _ (part32 (below_in _)) Part.rfl' | with_reducible exact preFlags_same _ (part32 (below_out _)) Part.rfl'
  | with_reducible exact preFlags_same _ Part.rfl' (part32 (below_in _)) | with_reducible exact preFlags_same _ Part.rfl' (part32 (below_out _))
  | with_reducible exact preFlags_same _ (part64 (below_in _)) Part.rfl' | with_reducible exact preFlags_same _ (part64 (below_out _)) Part.rfl'
  | with_reducible exact preFlags_same _ Part.rfl' (part64 (below_in _)) | with_reducible exact preFlags_same _ Part.rfl' (part64 (below_out _))
  | with_reducible exact preFlags_same _ (partIf (below_in _)) Part.rfl' | with_reducible exact preFlags_same _ (partIf (below_out _)) Part.rfl'
  | with_reducible exact fmin_low (full32 (below_out _)) Full.rfl' (out_low _ (by decide)) rfl | with_reducible exact fmin_low Full.rfl' (full32 (below_out _)) rfl (out_low _ (by decide))
  | with_reducible exact fmax_low (full32 (below_out _)) Full.rfl' (out_low _ (by decide)) rfl | with_reducible exact fmax_low Full.rfl' (full32 (below_out _)) rfl (out_low _ (by decide))
  | with_reducible exact vadd_same _ (full32 (below_in _)) Full.rfl' | with_reducible exact vadd_same _ (full32 (below_out _)) Full.rfl'
  | with_reducible exact vadd_same _ Full.rfl' (full32 (below_in _)) | with_reducible exact vadd_same _ Full.rfl' (full32 (below_out _))
  | with_reducible exact fsqrt_same _ (full32 (below_in _)) | with_reducible exact fsqrt_same _ (full32 (below_out _))
  | with_reducible exact vshift_low _ _ _ _ | with_reducible exact vabs_low _ _ | with_reducible exact vshuf_low _ _ | with_reducible exact vinsr_low _ _ _ _ | with_reducible exact vextr_low _ _
  | with_reducible exact shufb_more _ _ | with_reducible exact packusd_more _ | with_reducible exact packss_more _ | with_reducible exact packsswb_more _ | with_reducible exact packus_more _
  | with_reducible exact aux_two _ _ _ _ (by decide) | with_reducible exact aux_one _ _ _ _ (by decide) | with_reducible exact sub_zero_in _ _ _
  | with_reducible exact fmaLow_in _ _ _ _ _ _ _ | with_reducible exact fmaLow_out _ _ _ _ _ _ _
  | (refine fold_more _ _ _ (fun b => ?_); first
      | exact or_gone0 _ _ (by decide)
      | (dsimp only; rw [lane_gone _ (by decide), lane_gone _ (by decide)]; rfl)
      | (dsimp only; rw [lane_gone _ (by decide), lane_gone _ (by decide), show SoftFloat.preFlags SoftFloat.binary64 true 0#64 0#64 = 0#32 by decide]; simp; done)
      | (dsimp only; rw [lane_gone _ (by decide), lane_gone _ (by decide), show SoftFloat.preFlags SoftFloat.binary32 true 0#64 0#64 = 0#32 by decide]; simp; done)
      | (dsimp only; rw [ext_gone _ (by decide), ext_gone _ (by decide)]; simp; done))
  | (refine fold_zero _ _ _ (fun b => ?_); dsimp only; rw [lane_gone _ (by decide)]; first | rfl | (simp [SoftFloat.fsqrt, SoftFloat.f64to32]; done))
  | (cases_fin <;> with_reducible rfl)
  | (simp only [numNat.In, numNat.Out]; omega)
  | (simp only [cvt_in, cvt_out, fmaLow_in, fmaLow_out, count_in, count_out, *]; done)
  | (rcases ‹ShiftAmt› with _ | _ <;> simp only [count_in, count_out]; done))
same_climb "lab/same-open-SHARD.txt" 4 by every3
same_axioms
