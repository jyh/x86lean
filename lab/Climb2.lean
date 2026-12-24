import EveryMore
/-! Row 504 (d), the open rows again: each lemma at reducible transparency, so that one that does not fit is refused at once and spends no heartbeats. SHARD is written by the job. -/
open X86
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
namespace Moved.Static
/-! ### Row 504 (d), CALLEE-LOW and SIGN: what a format reads of its 64-bit carrier -/
/-- the format's own lane, written as `faddsub` and `fsqrt` write it -/
@[reducible] def laneOf (f : SoftFloat.Fmt) : BitVec 64 := (1 <<< f.w) - 1
structure Part (f : SoftFloat.Fmt) (x y : BitVec 64) : Prop where
  mant : f.mant x = f.mant y
  expo : f.expo x = f.expo y
  quiet : x.getLsbD (f.mw - 1) = y.getLsbD (f.mw - 1)
structure Full (f : SoftFloat.Fmt) (x y : BitVec 64) : Prop where
  part : Part f x y
  sign : f.sign x = f.sign y
  mag : f.mag x = f.mag y
  low : x &&& laneOf f = y &&& laneOf f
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
theorem Full.kept (h : Full f x y) (q : BitVec 64) : (x ||| q) &&& laneOf f = (y ||| q) &&& laneOf f := by
  have e := h.low; generalize laneOf f = l at e ⊢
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
/-! under the caller's `if` on the kind -/
theorem cvt_ite_in (k : CvtKind) (rc : Nat) (x y : BitVec 128) : cvtpkAll k rc (if k.widens = true then numTop.In x else y) = cvtpkAll k rc (if k.widens = true then x else y) := by
  split
  · next h => exact cvt_in k rc x h
  · rfl
theorem cvt_ite_out (k : CvtKind) (rc : Nat) (x y : BitVec 128) : cvtpkAll k rc (if k.widens = true then numTop.Out x else y) = cvtpkAll k rc (if k.widens = true then x else y) := by
  split
  · next h => exact cvt_out k rc x h
  · rfl
theorem cvt256_unread (k : CvtKind) (rc : Nat) (lo x y h : BitVec 128) : cvtpk256 k rc lo (if k.widens = true then x else h) = cvtpk256 k rc lo (if k.widens = true then y else h) := by
  split
  · next w => unfold cvtpk256; simp only [w, if_true]
  · rfl
theorem f32to64_same {x y : BitVec 64} (h : Full SoftFloat.binary32 x y) : SoftFloat.f32to64 x = SoftFloat.f32to64 y := by
  unfold SoftFloat.f32to64; simp only [h.sign, h.part.expo, h.part.mant]
theorem ss2sd_flags_in (x : BitVec 64) : cvtss2sdFlags (numTop.In x) = cvtss2sdFlags x := preFlags_same _ (part32 (below_in x)) (part32 (below_in x))
theorem ss2sd_flags_out (x : BitVec 64) : cvtss2sdFlags (numTop.Out x) = cvtss2sdFlags x := preFlags_same _ (part32 (below_out x)) (part32 (below_out x))
theorem ss2sd_low_in (d : BitVec 128) (x : BitVec 64) : vcvt2sdLow d (numTop.In x) = vcvt2sdLow d x := by unfold vcvt2sdLow; rw [f32to64_same (full32 (below_in x))]
theorem ss2sd_low_out (d : BitVec 128) (x : BitVec 64) : vcvt2sdLow d (numTop.Out x) = vcvt2sdLow d x := by unfold vcvt2sdLow; rw [f32to64_same (full32 (below_out x))]
run_cmd IO.println "MARK EveryFloat.body"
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
    ∀ n, ((priv% X86.vlanes1Aux) w f a n).setWidth 64 = ((priv% X86.vlanes1Aux) w f b n).setWidth 64
  | 0 => rfl
  | n + 1 => by
    show ((priv% X86.vlanes1Aux) w f a n ||| ((f (a.extractLsb' (n * w) w)).setWidth 128) <<< (n * w)).setWidth 64 = ((priv% X86.vlanes1Aux) w f b n ||| ((f (b.extractLsb' (n * w) w)).setWidth 128) <<< (n * w)).setWidth 64
    rw [BitVec.setWidth_or, BitVec.setWidth_or, lanes1_low f e h n]
    by_cases c : n * w < 64
    · rw [ext_same e (h n c)]
    · rw [shl_low_gone _ (by omega), shl_low_gone _ (by omega)]
theorem vshift_low (op : VShiftOp) (w : VShiftW) (x : BitVec 128) (c : Nat) : (vshiftApply op w (numTop.Out x) c).setWidth 64 = (vshiftApply op w x c).setWidth 64 := by
  cases w <;> exact lanes1_low _ (out_low x (by decide)) (fun n h => by omega) _
theorem vabs_low (w : VAbsW) (x : BitVec 128) : (vabsApply w (numTop.Out x)).setWidth 64 = (vabsApply w x).setWidth 64 := by
  cases w <;> exact lanes1_low _ (out_low x (by decide)) (fun n h => by simp only [VAbsW.bits] at h ⊢; omega) _
theorem select_low (x : BitVec 128) (sel : Nat) : ∀ n, (priv% X86.vselectAux) 16 (numTop.Out x) sel 0 n = (priv% X86.vselectAux) 16 x sel 0 n
  | 0 => rfl
  | n + 1 => by
    show (priv% X86.vselectAux) 16 (numTop.Out x) sel 0 n ||| (((numTop.Out x).extractLsb' ((0 + (sel >>> (2 * n)) % 4) * 16) 16).setWidth 128) <<< ((0 + n) * 16)
      = (priv% X86.vselectAux) 16 x sel 0 n ||| ((x.extractLsb' ((0 + (sel >>> (2 * n)) % 4) * 16) 16).setWidth 128) <<< ((0 + n) * 16)
    rw [select_low x sel n, out_ext x (by have := Nat.mod_lt (sel >>> (2 * n)) (show 0 < 4 by decide); omega)]
theorem vshuf_low (x : BitVec 128) (sel : BitVec 8) : (vshufApply .lw (numTop.Out x) sel).setWidth 64 = (vshufApply .lw x sel).setWidth 64 := by
  show ((priv% X86.vselectAux) 16 (numTop.Out x) sel.toNat 0 4 ||| ((numTop.Out x >>> 64) <<< 64)).setWidth 64 = ((priv% X86.vselectAux) 16 x sel.toNat 0 4 ||| ((x >>> 64) <<< 64)).setWidth 64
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
  show vshufbAux a c 16 ||| (if (c.extractLsb' (8 * 16) 8).msb then (0 : BitVec 128) else ((a.extractLsb' (8 * ((c.extractLsb' (8 * 16) 8).toNat % 16)) 8).setWidth 128) <<< (8 * 16)) = _
  split
  · simp
  · exact or_gone0 _ _ (by decide)
theorem packusd_more (d : BitVec 128) : (priv% X86.vpackusdAux) d 0 (numNat.In 4) = (priv% X86.vpackusdAux) d 0 4 := by
  show (priv% X86.vpackusdAux) d 0 4 ||| ((usatDW (d.extractLsb' (4 * 32) 32)).setWidth 128) <<< ((0 + 4) * 16) = _
  rw [ext_gone d (by decide), show usatDW 0#32 = 0#16 by decide]; simp
theorem packss_more (d : BitVec 128) : (priv% X86.vpackssAux) d 0 (numNat.In 4) = (priv% X86.vpackssAux) d 0 4 := by
  show (priv% X86.vpackssAux) d 0 4 ||| ((ssatW (d.extractLsb' (4 * 32) 32)).setWidth 128) <<< ((0 + 4) * 16) = _
  rw [ext_gone d (by decide), show ssatW 0#32 = 0#16 by decide]; simp
theorem packsswb_more (d : BitVec 128) : (priv% X86.vpacksswbAux) d 0 (numNat.In 8) = (priv% X86.vpacksswbAux) d 0 8 := by
  show (priv% X86.vpacksswbAux) d 0 8 ||| ((ssatB (d.extractLsb' (8 * 16) 16)).setWidth 128) <<< ((0 + 8) * 8) = _
  rw [ext_gone d (by decide), show ssatB 0#16 = 0#8 by decide]; simp
theorem packus_more (d : BitVec 128) : (priv% X86.vpackusAux) d 0 (numNat.In 8) = (priv% X86.vpackusAux) d 0 8 := by
  show (priv% X86.vpackusAux) d 0 8 ||| ((if (d.extractLsb' (8 * 16) 16).msb then (0 : BitVec 8) else if 255 < (d.extractLsb' (8 * 16) 16).toNat then 255 else (d.extractLsb' (8 * 16) 16).setWidth 8).setWidth 128) <<< ((0 + 8) * 8) = _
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
/-! the folds whose step past the end reads a zero lane -/
theorem lane128 (v : BitVec 128) (k : Nat) (h : 128 ≤ k) : (v >>> k).setWidth 64 = 0#64 := lane_gone v h
theorem pre64_more (a b : BitVec 128) : (List.range (numNat.In 2)).foldl (fun (acc : BitVec 32) i => acc ||| SoftFloat.preFlags SoftFloat.binary64 true ((a >>> (64 * i)).setWidth 64) ((b >>> (64 * i)).setWidth 64)) 0#32
    = (List.range 2).foldl (fun (acc : BitVec 32) i => acc ||| SoftFloat.preFlags SoftFloat.binary64 true ((a >>> (64 * i)).setWidth 64) ((b >>> (64 * i)).setWidth 64)) 0#32 :=
  fold_more 2 _ _ fun c => by
    show c ||| SoftFloat.preFlags SoftFloat.binary64 true ((a >>> (64 * 2)).setWidth 64) ((b >>> (64 * 2)).setWidth 64) = c
    rw [lane128 a _ (by decide), lane128 b _ (by decide), show SoftFloat.preFlags SoftFloat.binary64 true 0#64 0#64 = 0#32 by decide]; simp
theorem pre32_more (a b : BitVec 128) : (List.range (numNat.In 4)).foldl (fun (acc : BitVec 32) i => acc ||| SoftFloat.preFlags SoftFloat.binary32 true ((a >>> (32 * i)).setWidth 64) ((b >>> (32 * i)).setWidth 64)) 0#32
    = (List.range 4).foldl (fun (acc : BitVec 32) i => acc ||| SoftFloat.preFlags SoftFloat.binary32 true ((a >>> (32 * i)).setWidth 64) ((b >>> (32 * i)).setWidth 64)) 0#32 :=
  fold_more 4 _ _ fun c => by
    show c ||| SoftFloat.preFlags SoftFloat.binary32 true ((a >>> (32 * 4)).setWidth 64) ((b >>> (32 * 4)).setWidth 64) = c
    rw [lane128 a _ (by decide), lane128 b _ (by decide), show SoftFloat.preFlags SoftFloat.binary32 true 0#64 0#64 = 0#32 by decide]; simp
/-- a lane function that answers (0, 0) at a zero lane -/
theorem lane_more {n w sw dw : Nat} (g : BitVec 64 → BitVec 64 × BitVec 32) (b : BitVec 128) (hz : g 0#64 = (0#64, 0#32)) (h : 128 ≤ sw * n) :
    (List.range (n + 1)).foldl (fun (acc : BitVec 128 × BitVec 32) i => (acc.1 ||| (((g ((b >>> (sw * i)).setWidth 64)).1.setWidth w).setWidth 128) <<< (dw * i), acc.2 ||| (g ((b >>> (sw * i)).setWidth 64)).2)) (0, 0)
    = (List.range n).foldl (fun (acc : BitVec 128 × BitVec 32) i => (acc.1 ||| (((g ((b >>> (sw * i)).setWidth 64)).1.setWidth w).setWidth 128) <<< (dw * i), acc.2 ||| (g ((b >>> (sw * i)).setWidth 64)).2)) (0, 0) :=
  fold_more n _ _ fun c => by
    show (c.1 ||| (((g ((b >>> (sw * n)).setWidth 64)).1.setWidth w).setWidth 128) <<< (dw * n), c.2 ||| (g ((b >>> (sw * n)).setWidth 64)).2) = c
    rw [lane128 b _ h, hz]; simp
theorem sqrtps_more (rc : Nat) (b : BitVec 128) : (List.range (numNat.In 4)).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let p := SoftFloat.fsqrt SoftFloat.binary32 rc ((b >>> (32 * i)).setWidth 64)
    (acc.1 ||| (((p.1.setWidth 32).setWidth 128) <<< (32 * i)), acc.2 ||| p.2)) (0, 0) = vsqrtpsAll rc b :=
  lane_more (SoftFloat.fsqrt SoftFloat.binary32 rc) b rfl (by decide)
theorem pd2ps_more (rc : Nat) (b : BitVec 128) : (List.range (numNat.In 2)).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let p := SoftFloat.f64to32 rc ((b >>> (64 * i)).setWidth 64)
    (acc.1 ||| (((p.1.setWidth 32).setWidth 128) <<< (32 * i)), acc.2 ||| p.2)) (0, 0) = vcvtpd2psAll rc b :=
  lane_more (SoftFloat.f64to32 rc) b rfl (by decide)
theorem sqrtpd_more (rc : Nat) (b : BitVec 128) : (List.range (numNat.In 2)).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let p := SoftFloat.fsqrt SoftFloat.binary64 rc ((b >>> (64 * i)).setWidth 64)
    (acc.1 ||| ((p.1.setWidth 128) <<< (64 * i)), acc.2 ||| p.2)) (0, 0) = vsqrtpdAll rc b :=
  fold_more 2 _ _ fun c => by
    show (c.1 ||| ((SoftFloat.fsqrt SoftFloat.binary64 rc ((b >>> (64 * 2)).setWidth 64)).1.setWidth 128) <<< (64 * 2), c.2 ||| (SoftFloat.fsqrt SoftFloat.binary64 rc ((b >>> (64 * 2)).setWidth 64)).2) = c
    rw [lane128 b _ (by decide), show SoftFloat.fsqrt SoftFloat.binary64 rc 0#64 = (0#64, 0#32) from rfl]; simp
theorem cvt_more (k : CvtKind) (rc : Nat) (b : BitVec 128) : (List.range (if (k.widens || k.narrows) = true then 2 else numNat.In 4)).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let p := k.lane rc ((b >>> ((if k.narrows then 64 else 32) * i)).setWidth 64)
    (acc.1 ||| (((p.1.setWidth (if k.widens then 64 else 32)).setWidth 128) <<< ((if k.widens then 64 else 32) * i)), acc.2 ||| p.2)) (0, 0) = cvtpkAll k rc b := by
  cases k <;> first
    | rfl
    | exact lane_more (CvtKind.lane .dq2ps rc) b rfl (by decide)
    | exact lane_more (CvtKind.lane .ps2dq rc) b rfl (by decide)
    | exact lane_more (CvtKind.lane .tps2dq rc) b rfl (by decide)
/-- HADDPS: a fifth step writes above the register, and its flags are the third step's again. -/
theorem hadd_more (rc : Nat) (a b : BitVec 128) : (List.range (numNat.In 4)).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let v := if i < 2 then a else b
    let j := 2 * (i % 2)
    let p := varithCall .add SoftFloat.binary32 rc ((v >>> (32 * j)).setWidth 64) ((v >>> (32 * (j + 1))).setWidth 64)
    (acc.1 ||| (((p.1.setWidth 32).setWidth 128) <<< (32 * i)), acc.2 ||| p.2)) (0, 0) = vhaddpsAll rc a b :=
  Prod.ext (or_gone0 _ _ (by decide)) (or_or_again _ _ _)
theorem msk_more (v : BitVec 128) : (List.range (128 / numNat.Out 8)).foldl (fun acc i => acc ||| (((v >>> (8 * i + (8 - 1))) &&& 1).setWidth 64 <<< i)) (0 : BitVec 64) = pmovmskbLane v := by
  have z : ∀ i, 16 ≤ i → ∀ c : BitVec 64, c ||| (((v >>> (8 * i + (8 - 1))) &&& 1).setWidth 64 <<< i) = c := fun i h c => by
    rw [show v >>> (8 * i + (8 - 1)) = 0#128 from BitVec.eq_of_getLsbD_eq fun j _ => by rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (by omega)]; simp]; simp
  exact (fold_more 17 _ _ (z 17 (by decide))).trans (fold_more 16 _ _ (z 16 (by decide)))
run_cmd IO.println "MARK EveryStep.body"
/-! ### FUEL (lab/EveryFuel.lean, inlined) -/
theorem root_le_of {n r s : Nat} (a : r * r ≤ n) (b : n < (s + 1) * (s + 1)) : r ≤ s := by
  apply Decidable.byContradiction
  intro c
  have := Nat.mul_le_mul (show s + 1 ≤ r by omega) (show s + 1 ≤ r by omega)
  omega
/-- sites 1657 (both ways) and 1661 of D713's table -/
theorem bsqrt_fuel (n f hi : Nat) (h1 : n < hi) (h2 : hi ≤ f + 1) : Bound.bsqrtGo f n 0 hi = Bound.bsqrt n := by
  have a := Bound.bsqrtGo_spec n f 0 hi (by simp) (Nat.lt_of_lt_of_le h1 (Nat.le_mul_self hi)) (by omega) (by omega)
  have b := Bound.bsqrt_spec n
  exact Nat.le_antisymm (root_le_of a.1 b.2) (root_le_of b.1 a.2)
theorem isqrt_more (n k : Nat) (h : n < 2 ^ k * 2 ^ k) : SoftFloat.isqrtGo (k + 1) n 0 = SoftFloat.isqrtGo k n 0 := by
  have c : ¬((0 ||| 1 <<< k) * (0 ||| 1 <<< k) ≤ n) := by rw [Nat.zero_or, Nat.one_shiftLeft]; omega
  show SoftFloat.isqrtGo k n (if (0 ||| 1 <<< k) * (0 ||| 1 <<< k) ≤ n then (0 ||| 1 <<< k) else 0) = _
  rw [if_neg c]
/-- sites 2577 and 2579: `log2 n / 2 + 1` steps are enough, and more change nothing. -/
theorem isqrt_any (n j : Nat) : SoftFloat.isqrtGo (n.log2 / 2 + 1 + j) n 0 = SoftFloat.isqrtGo (n.log2 / 2 + 1) n 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine (isqrt_more n (n.log2 / 2 + 1 + j) ?_).trans ih
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
theorem bsqrt_ge (n f hi : Nat) (h1 : n < hi) (h2 : hi ≤ f + 1) : Bound.bsqrtGo f n 0 hi = Bound.bsqrtGo (n + 1) n 0 (n + 1) := bsqrt_fuel n f hi h1 h2
theorem isqrt_ge (n k : Nat) (h : n.log2 / 2 + 1 ≤ k) : SoftFloat.isqrtGo k n 0 = SoftFloat.isqrtGo (n.log2 / 2 + 1) n 0 := by
  have e := isqrt_any n (k - (n.log2 / 2 + 1)); rwa [Nat.add_sub_cancel' h] at e
/-! ### one lemma for one rule -/
theorem in_mod4 {w : Nat} (a : BitVec w) (h : 2 < w) : (numTop.In a).toNat % 4 = a.toNat % 4 := in_mod (k := 2) a h
theorem out_mod4 {w : Nat} (a : BitVec w) (h : 2 < w) : (numTop.Out a).toNat % 4 = a.toNat % 4 := out_mod (k := 2) a h
theorem in_mod8 {w : Nat} (a : BitVec w) (h : 3 < w) : (numTop.In a).toNat % 8 = a.toNat % 8 := in_mod (k := 3) a h
theorem out_mod8 {w : Nat} (a : BitVec w) (h : 3 < w) : (numTop.Out a).toNat % 8 = a.toNat % 8 := out_mod (k := 3) a h
/-- DEFAULT: 256 entries, and an index of 8 bits. -/
theorem sbox_any (b : BitVec 8) (d e : BitVec 8) : aesSbox.getD b.toNat d = aesSbox.getD b.toNat e := by
  have h : b.toNat < aesSbox.length := by rw [show aesSbox.length = 256 from rfl]; exact b.isLt
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
/-- BIT-ABOVE: one step more finds the default itself. -/
theorem find_more (p : Nat → Bool) (n : Nat) : ((List.range (n + 1)).find? p).getD n = ((List.range n).find? p).getD n := by
  rw [List.range_succ, List.find?_append]
  cases (List.range n).find? p with
  | some j => rfl
  | none => simp only [List.find?_cons, List.find?_nil]; cases p n <;> rfl
/-- ZERO: the mask after a gather. -/
theorem gather_zero (a b c : Bool) (d e f : BitVec 256) (g : BitVec 64 → Nat → BitVec 64) (h : BitVec 64) (i : Nat) (j : BitVec 64) (m n : Nat) :
    (gatherRule a b c d e f g h i j).2 >>> m = (gatherRule a b c d e f g h i j).2 >>> n := by
  show (0 : BitVec 256) >>> m = (0 : BitVec 256) >>> n; simp
/-- LANE-ALL: an element of a compare is all ones or all zeros. -/
theorem cmp_bit (f : SoftFloat.Fmt) (dbl : Bool) (p : BitVec 5) (x y : BitVec 64) :
    (cmpLane f (if dbl = true then 64 else 32) p x y).1.getLsbD (numNat.In 0) = (cmpLane f (if dbl = true then 64 else 32) p x y).1.getLsbD 0 := by
  unfold cmpLane; cases dbl <;> (dsimp only; split <;> decide)
/-- SIGN01 -/
theorem sign01 (x : Nat) (dbl : Bool) : x % 2 ^ (if dbl = true then 64 else 32) / 2 ^ ((if dbl = true then 64 else 32) - 1) % numNat.In 2 = x % 2 ^ (if dbl = true then 64 else 32) / 2 ^ ((if dbl = true then 64 else 32) - 1) % 2 := by
  cases dbl <;> simp only [numNat.In, Bool.false_eq_true, if_false, if_true] <;> omega
/-- REFUSED: where the quotients differ, the immediate is refused already. -/
theorem refuse_same : ∀ i : BitVec 8, (!(i.toNat % 4 == 0 || i.toNat % 4 == 2) || !(i.toNat / 4 % 4 == 0 || i.toNat / 4 % 4 == 2) || i.toNat / numNat.Out 64 % 2 != 0)
    = (!(i.toNat % 4 == 0 || i.toNat % 4 == 2) || !(i.toNat / 4 % 4 == 0 || i.toNat / 4 % 4 == 2) || i.toNat / 64 % 2 != 0) := by decide
/-- BOTH-HERE -/
theorem out_beq {w : Nat} (a b : BitVec w) : (numTop.Out a == numTop.Out b) = (a == b) := by
  have h : numTop.Out a = numTop.Out b ↔ a = b := ⟨fun e => by
    have := congrArg (fun z => z ^^^ BitVec.twoPow w (w - 1)) e
    simpa only [numTop.Out, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this, fun e => by rw [e]⟩
  exact Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using h)
/-- CUT-WRITE: a doubleword written to a register is the low 32 bits. -/
theorem trunc_d {x y : Val} (h : x.setWidth 32 = y.setWidth 32) : Value.trunc .d x = Value.trunc .d y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  show (x &&& 0xFFFFFFFF#64).getLsbD i = (y &&& 0xFFFFFFFF#64).getLsbD i
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases c : i < 32
  · have e := congrArg (fun z => z.getLsbD i) h; simp only [BitVec.getLsbD_setWidth, c, decide_true, Bool.true_and] at e; rw [e]
  · rw [show (0xFFFFFFFF#64).getLsbD i = false from Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0xFFFFFFFF < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
theorem setd_low (s : Cpu) (r : GPR) {x y : Val} (h : x.setWidth 32 = y.setWidth 32) : s.setReg .d r x = s.setReg .d r y := by
  show ({ s with regs := s.regs.set r (Value.trunc .d x) } : Cpu) = { s with regs := s.regs.set r (Value.trunc .d y) }; rw [trunc_d h]
theorem setd_out (s : Cpu) (r : GPR) (x : Val) : s.setReg .d r (numTop.Out x) = s.setReg .d r x := setd_low s r (out_low x (by decide))
theorem shl_low {W m k : Nat} {a b : BitVec W} (h : a.setWidth m = b.setWidth m) : (a <<< k).setWidth m = (b <<< k).setWidth m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e := congrArg (fun z => z.getLsbD (i - k)) h
  have c : i - k < m := by omega
  simp only [BitVec.getLsbD_setWidth, c, decide_true, Bool.true_and] at e
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, e]
theorem msk_low (f : Nat → Val) : ∀ n, ((List.range n).foldl (fun acc i => acc ||| numTop.Out (f i) <<< i) (0 : Val)).setWidth 32 = ((List.range n).foldl (fun acc i => acc ||| f i <<< i) (0 : Val)).setWidth 32
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, BitVec.setWidth_or]
    rw [msk_low f n, shl_low (out_low (n := 32) (f n) (by decide))]
theorem setd_msk (s : Cpu) (r : GPR) (f : Nat → Val) (n : Nat) : s.setReg .d r ((List.range n).foldl (fun acc i => acc ||| numTop.Out (f i) <<< i) 0) = s.setReg .d r ((List.range n).foldl (fun acc i => acc ||| f i <<< i) 0) := setd_low s r (msk_low f n)
/-- SHIFT-WIDTH: a count of the whole width leaves 0 either way. -/
theorem kshl_width (sz : Size) (v : Val) (i : Nat) : (if i ≤ sz.bits - numNat.Out 1 then Value.trunc sz (v <<< i) else 0) = if i ≤ sz.bits - 1 then Value.trunc sz (v <<< i) else 0 := by
  by_cases h : i = sz.bits
  · subst h; cases sz <;> (apply BitVec.eq_of_getLsbD_eq; intro j hj; simp only [numNat.Out, Size.bits, Value.trunc, Size.mask]; simp; try omega)
  · by_cases k : i ≤ sz.bits - 1
    · rw [if_pos k, if_pos (by simp only [numNat.Out]; omega)]
    · rw [if_neg k, if_neg (by simp only [numNat.Out]; omega)]
/-- LIMIT: at the limit itself the two arms are the same. -/
theorem usat_limit {w : Nat} (t : Nat) (x : BitVec w) : (if 2 ^ t - numNat.In 1 < x.toNat then BitVec.allOnes t else x.setWidth t) = if 2 ^ t - 1 < x.toNat then BitVec.allOnes t else x.setWidth t := by
  by_cases h : x.toNat = 2 ^ t - 1
  · have e : x.setWidth t = BitVec.allOnes t := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_allOnes, h]; exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos t; omega)
    rw [e]; simp
  · by_cases k : 2 ^ t - 1 < x.toNat
    · rw [if_pos k, if_pos (by simp only [numNat.In]; omega)]
    · rw [if_neg k, if_neg (by simp only [numNat.In]; omega)]
/-- LOW-ZERO: the significand is shifted by 21 at least. -/
theorem low_zero (m : BitVec 64) (c : Nat) : m <<< (52 - (31 - c)) &&& ((1 <<< 52) - numBv.In 1) = m <<< (52 - (31 - c)) &&& ((1 <<< 52) - 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  by_cases h : i = 0
  · subst h; have : 0 < 52 - (31 - c) := by omega
    simp [this]
  · congr 1
    have a : ((1 <<< 52) - 1 : BitVec 64) = ((1 <<< 52) - numBv.In 1) ||| 1#64 := by decide
    rw [a, BitVec.getLsbD_or, show (1#64).getLsbD i = false by simp [BitVec.getLsbD_ofNat]; omega]; simp
/-- ABOVE-COUNT: a compression of doublewords or quadwords reads 16 mask bits at most. -/
theorem compress_same (w n : Nat) (m m' : BitVec 64) (z : Bool) (o v : BitVec 512) (h : ∀ j, j < n → m.getLsbD j = m'.getLsbD j) : compressBits w n m z o v = compressBits w n m' z o v := by
  unfold compressBits
  rw [foldl_range n _ (fun (acc : BitVec 512 × Nat) j => if m'.getLsbD j then (acc.1 ||| (BitVec.ofNat 512 (kcElem w j v) <<< (w * acc.2)), acc.2 + 1) else acc) (0, 0) (fun a j hj => by simp only [h j hj])]
theorem compress_in (k : PackM) (l : EvexLen) (c : Prop) [Decidable c] (g : BitVec 64) (z : Bool) (o v : BitVec 512) :
    compressBits k.bits (l.bits / k.bits) (if c then numTop.In (BitVec.allOnes 64) else g) z o v = compressBits k.bits (l.bits / k.bits) (if c then BitVec.allOnes 64 else g) z o v :=
  compress_same _ _ _ _ _ _ _ fun j hj => by
    have : l.bits / k.bits ≤ 16 := by cases k <;> cases l <;> decide
    split
    · exact in_bit _ _ (by omega)
    · rfl
theorem compress_out (k : PackM) (l : EvexLen) (c : Prop) [Decidable c] (g : BitVec 64) (z : Bool) (o v : BitVec 512) :
    compressBits k.bits (l.bits / k.bits) (if c then numTop.Out (BitVec.allOnes 64) else g) z o v = compressBits k.bits (l.bits / k.bits) (if c then BitVec.allOnes 64 else g) z o v :=
  compress_same _ _ _ _ _ _ _ fun j hj => by
    have : l.bits / k.bits ≤ 16 := by cases k <;> cases l <;> decide
    split
    · exact out_bit _ _ (by omega)
    · rfl
/-- SLICE: PMULHRSW keeps bits 30:15 of the product; the top bit of a factor moves bit 31 alone. -/
theorem mulhrs_same (a b c d : BitVec 32) (h : a.setWidth 31 = c.setWidth 31) (k : b.setWidth 31 = d.setWidth 31) : (((a * b) >>> 14) + 1).extractLsb' 1 16 = (((c * d) >>> 14) + 1).extractLsb' 1 16 := by
  have e : (a * b).setWidth 31 = (c * d).setWidth 31 := by rw [BitVec.setWidth_mul _ _ (by decide), BitVec.setWidth_mul _ _ (by decide), h, k]
  refine ext_same (m := 17) ?_ (by decide)
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide), low_shr (k := 14) (n := 17) e]
/-- EIGHT: eight top bits add to nothing. -/
theorem out_add (x : BitVec 64) : numTop.Out x = x + 0x8000000000000000#64 := by
  have t : BitVec.twoPow 64 63 = 0x8000000000000000#64 := by decide
  show x ^^^ BitVec.twoPow 64 63 = _
  rw [t]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_xor, BitVec.toNat_add]
  have hx := x.isLt
  have q : x.toNat = 2 ^ 63 * (x.toNat / 2 ^ 63) + x.toNat % 2 ^ 63 := (Nat.div_add_mod _ _).symm
  have r : x.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have y : x.toNat ^^^ 2 ^ 63 = 2 ^ 63 * ((x.toNat / 2 ^ 63) ^^^ 1) + x.toNat % 2 ^ 63 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_two_pow_mul_add _ r, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_div_two_pow]
    by_cases c : i < 63
    · simp [c]; omega
    · simp [c, show 63 + (i - 63) = i by omega, show (Nat.testBit 1 (i - 63)) = decide (63 = i) by rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp; omega]
  show x.toNat ^^^ 2 ^ 63 = (x.toNat + 2 ^ 63) % 2 ^ 64
  rw [y]
  have two : x.toNat / 2 ^ 63 = 0 ∨ x.toNat / 2 ^ 63 = 1 := by omega
  rcases two with u | u <;> rw [u] <;> simp <;> omega
theorem eight_out (g : Nat → BitVec 64) : (List.range 8).foldl (fun acc i => acc + numTop.Out (g i)) 0 = (List.range 8).foldl (fun acc i => acc + g i) 0 := by
  simp only [out_add, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl_cons, List.foldl_nil]
  generalize hc : 0x8000000000000000#64 = c
  have z : c + c + c + c + c + c + c + c = 0#64 := by subst hc; decide
  calc _ = (0 + g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7) + (c + c + c + c + c + c + c + c) := by ac_rfl
    _ = _ := by rw [z, BitVec.add_zero]
run_cmd IO.println "MARK EveryRest.body"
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
  | with_reducible exact in_mod4 _ (by decide) | with_reducible exact out_mod4 _ (by decide) | with_reducible exact in_mod8 _ (by decide) | with_reducible exact out_mod8 _ (by decide)
  | with_reducible exact pre64_more _ _ | with_reducible exact pre32_more _ _ | with_reducible exact sbox_any _ _ _ | with_reducible exact find_more _ _ | with_reducible exact gather_zero _ _ _ _ _ _ _ _ _ _ _ _
  | with_reducible exact cvt256_unread _ _ _ _ _ _ | with_reducible exact sign01 _ _ | with_reducible exact setd_out _ _ _ | with_reducible exact kshl_width _ _ _ | with_reducible exact usat_limit _ _ | with_reducible exact low_zero _ _
  | with_reducible exact mulhrs_same _ _ _ _ (in_low _ (by decide)) rfl | with_reducible exact mulhrs_same _ _ _ _ (out_low _ (by decide)) rfl
  | with_reducible exact mulhrs_same _ _ _ _ rfl (in_low _ (by decide)) | with_reducible exact mulhrs_same _ _ _ _ rfl (out_low _ (by decide))
  | with_reducible exact bsqrt_ge _ _ _ (by simp only [numNat.In, numNat.Out]; omega) (by simp only [numNat.In, numNat.Out]; omega)
  | with_reducible exact isqrt_ge _ _ (by simp only [numNat.In, numNat.Out]; omega)
  | exact sqrtps_more _ _ | exact pd2ps_more _ _ | exact sqrtpd_more _ _ | exact cvt_more _ _ _ | exact hadd_more _ _ _ | exact msk_more _ | exact eight_out _
  | (refine fold_more _ _ _ (fun b => ?_); exact or_gone0 _ _ (by decide))
  | (cases_fin <;> with_reducible rfl)
  | (simp only [numNat.In, numNat.Out]; omega))
macro "everyL" : tactic => `(tactic| first
  | (simp only [cvt_ite_in, cvt_ite_out, ss2sd_flags_in, ss2sd_flags_out, ss2sd_low_in, ss2sd_low_out, compress_in, compress_out, cmp_bit, out_beq, setd_msk, refuse_same]; done)
  | (rcases ‹ShiftAmt› with _ | _ <;> simp only [count_in, count_out]; done))
same_climb "lab/same-open-SHARD.txt" 4 by every3
set_option maxHeartbeats 100000 in
same_climb_lets "lab/same-open-SHARD.txt" 6 by everyL
same_axioms
