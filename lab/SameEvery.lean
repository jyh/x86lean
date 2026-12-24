import EveryMore
/-! Row 504 (d), D746: the 240 rows that D741 has under "the same at every argument", each a theorem at the place where its lemma stands.
A row's place was found by a climb on hosted runners; the 22 that stand at a `let` are climbed here again. -/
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
  cases k
  case dq2ps => exact lane_more (CvtKind.lane .dq2ps rc) b rfl (by decide)
  case ps2dq => exact lane_more (CvtKind.lane .ps2dq rc) b rfl (by decide)
  case tps2dq => exact lane_more (CvtKind.lane .tps2dq rc) b rfl (by decide)
  all_goals rfl
/-- HADDPS: a fifth step writes above the register, and its flags are the third step's again. -/
theorem hadd_gen (g : Nat → BitVec 128) (h : Nat → BitVec 32) (z : g 4 = 0#128) (e : h 4 = h 2) : (List.range 5).foldl (fun (acc : BitVec 128 × BitVec 32) i => (acc.1 ||| g i, acc.2 ||| h i)) (0, 0) = (List.range 4).foldl (fun (acc : BitVec 128 × BitVec 32) i => (acc.1 ||| g i, acc.2 ||| h i)) (0, 0) := by
  simp only [show List.range 5 = [0, 1, 2, 3, 4] from rfl, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil, z, e]
  exact Prod.ext (by simp) (or_or_again _ _ _)
def haddP (rc : Nat) (a b : BitVec 128) (i : Nat) : BitVec 64 × BitVec 32 :=
  varithCall .add SoftFloat.binary32 rc (((if i < 2 then a else b) >>> (32 * (2 * (i % 2)))).setWidth 64) (((if i < 2 then a else b) >>> (32 * (2 * (i % 2) + 1))).setWidth 64)
theorem hadd_more (rc : Nat) (a b : BitVec 128) : (List.range (numNat.In 4)).foldl (fun (acc : BitVec 128 × BitVec 32) i =>
    let v := if i < 2 then a else b
    let j := 2 * (i % 2)
    let p := varithCall .add SoftFloat.binary32 rc ((v >>> (32 * j)).setWidth 64) ((v >>> (32 * (j + 1))).setWidth 64)
    (acc.1 ||| (((p.1.setWidth 32).setWidth 128) <<< (32 * i)), acc.2 ||| p.2)) (0, 0) = vhaddpsAll rc a b :=
  hadd_gen (fun i => (((haddP rc a b i).1.setWidth 32).setWidth 128) <<< (32 * i)) (fun i => (haddP rc a b i).2) (shl_gone0 _ (by decide)) (congrArg Prod.snd (by unfold haddP; simp only [show ¬ (4 : Nat) < 2 by decide, show ¬ (2 : Nat) < 2 by decide, if_false, Nat.reduceMod]))
theorem msk_more (v : BitVec 128) : (List.range (128 / numNat.Out 8)).foldl (fun acc i => acc ||| (((v >>> (8 * i + (8 - 1))) &&& 1).setWidth 64 <<< i)) (0 : BitVec 64) = pmovmskbLane v := by
  have z : ∀ i, 16 ≤ i → ∀ c : BitVec 64, c ||| (((v >>> (8 * i + (8 - 1))) &&& 1).setWidth 64 <<< i) = c := fun i h c => by
    rw [show v >>> (8 * i + (8 - 1)) = 0#128 from BitVec.eq_of_getLsbD_eq fun j _ => by rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (by omega)]; simp]; simp
  exact (fold_more 17 _ _ (z 17 (by decide))).trans (fold_more 16 _ _ (z 16 (by decide)))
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
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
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
theorem mask_hi (sz : Size) (j : Fin 64) : sz.bits ≤ j.val → sz.mask.getLsbD j.val = false := by revert j; cases sz <;> decide
theorem kshl_width (sz : Size) (v : Val) (i : Nat) : (if i ≤ sz.bits - numNat.Out 1 then Value.trunc sz (v <<< i) else 0) = if i ≤ sz.bits - 1 then Value.trunc sz (v <<< i) else 0 := by
  by_cases h : i = sz.bits
  · have z : Value.trunc sz (v <<< i) = 0 := by
      subst h
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      show ((v <<< sz.bits) &&& sz.mask).getLsbD j = (0#64).getLsbD j
      rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases c : j < sz.bits
      · simp [c]
      · rw [mask_hi sz ⟨j, hj⟩ (by show sz.bits ≤ j; omega), Bool.and_false]
    rw [z]; simp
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
theorem low_zero (m : BitVec 64) (c : Nat) : m <<< (52 - (31 - c)) &&& (((1 <<< 52 : Nat) : BitVec 64) - numBv.In 1) = m <<< (52 - (31 - c)) &&& (((1 <<< 52 : Nat) : BitVec 64) - 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show (((1 <<< 52 : Nat) : BitVec 64) - (1 : BitVec 64)) = (((1 <<< 52 : Nat) : BitVec 64) - (numBv.In (1 : BitVec 64) : BitVec 64)) ||| 1#64 by first | decide | rfl, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h : i = 0
  · subst h; have : 0 < 52 - (31 - c) := by omega
    simp [this]
  · rw [(by decide : ∀ i : Fin 64, i.val ≠ 0 → (1#64).getLsbD i.val = false) ⟨i, hi⟩ h, Bool.or_false]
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
    · have d : ¬ 63 = i := by omega
      simp [c, d]
    · simp [c, show i - 63 + 63 = i by omega, show (Nat.testBit 1 (i - 63)) = decide (63 = i) by rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp; omega]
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
/-! ## Batch four -/
/-! ### WIDER: a read that is wider than the lanes want -/
theorem shl8_low {W k : Nat} {a b : BitVec W} (h : a.setWidth (8 * k) = b.setWidth (8 * k)) : (a <<< 8).setWidth (8 * (k + 1)) = (b <<< 8).setWidth (8 * (k + 1)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases c : i < 8
  · simp [c]
  · have e := congrArg (fun z => z.getLsbD (i - 8)) h
    have l : i - 8 < 8 * k := by omega
    simp only [BitVec.getLsbD_setWidth, l, decide_true, Bool.true_and] at e
    rw [e]
theorem readN_low (m : Mem) : ∀ (k n : Nat) (a : BitVec 64), k ≤ n → (m.readN a n).setWidth (8 * k) = (m.readN a k).setWidth (8 * k)
  | 0, _, _, _ => by apply BitVec.eq_of_getLsbD_eq; intro i hi; omega
  | k + 1, 0, _, h => by omega
  | k + 1, n + 1, a, h => by
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).setWidth (8 * (k + 1)) = (((m.readN (a + 1) k) <<< 8) ||| (m.read a).setWidth 64).setWidth (8 * (k + 1))
    rw [BitVec.setWidth_or, BitVec.setWidth_or, shl8_low (readN_low m k n (a + 1) (by omega))]
theorem read128_low (s : Cpu) (a : BitVec 64) : (s.readMem128 a).setWidth 64 = s.readMem .q a := by
  show ((((s.readMem .q (a + 8)).setWidth 128) <<< 64) ||| ((s.readMem .q a).setWidth 128)).setWidth 64 = _
  rw [BitVec.setWidth_or, shl_low_gone _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide)]; simp
theorem read128_le (s : Cpu) (a : BitVec 64) (sz : Size) : (s.readMem128 a).setWidth (8 * sz.bytes) = ((s.readMem sz a).setWidth 128).setWidth (8 * sz.bytes) := by
  have h : (s.readMem .q a).setWidth (8 * sz.bytes) = (s.readMem sz a).setWidth (8 * sz.bytes) := readN_low s.mem sz.bytes 8 a (by cases sz <;> decide)
  have w : 8 * sz.bytes ≤ 64 := by cases sz <;> decide
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), ← h, ← read128_low, BitVec.setWidth_setWidth_of_le _ w]
theorem vpmovx_low (sx : Bool) (f t m : Nat) {x y : BitVec 128} (e : x.setWidth m = y.setWidth m) (h : ∀ n, n * t < 128 → n * f + f ≤ m) :
    ∀ n, (vpmovxAux sx f t x n).setWidth 128 = (vpmovxAux sx f t y n).setWidth 128
  | 0 => rfl
  | n + 1 => by
    show (vpmovxAux sx f t x n ||| ((if sx then (x.extractLsb' (n * f) f).signExtend t else (x.extractLsb' (n * f) f).setWidth t : BitVec t).setWidth 256) <<< (n * t)).setWidth 128
      = (vpmovxAux sx f t y n ||| ((if sx then (y.extractLsb' (n * f) f).signExtend t else (y.extractLsb' (n * f) f).setWidth t : BitVec t).setWidth 256) <<< (n * t)).setWidth 128
    rw [BitVec.setWidth_or, BitVec.setWidth_or, vpmovx_low sx f t m e h n]
    by_cases c : n * t < 128
    · rw [ext_same e (h n c)]
    · rw [shl_low_gone _ (by omega), shl_low_gone _ (by omega)]
theorem vpmovx_all (sx : Bool) (f t m : Nat) {x y : BitVec 128} (e : x.setWidth m = y.setWidth m) :
    ∀ n, (∀ i, i < n → i * f + f ≤ m) → vpmovxAux sx f t x n = vpmovxAux sx f t y n
  | 0, _ => rfl
  | n + 1, h => by
    show (vpmovxAux sx f t x n ||| ((if sx then (x.extractLsb' (n * f) f).signExtend t else (x.extractLsb' (n * f) f).setWidth t : BitVec t).setWidth 256) <<< (n * t))
      = (vpmovxAux sx f t y n ||| ((if sx then (y.extractLsb' (n * f) f).signExtend t else (y.extractLsb' (n * f) f).setWidth t : BitVec t).setWidth 256) <<< (n * t))
    rw [vpmovx_all sx f t m e n (fun i hi => h i (by omega)), ext_same e (h n (by omega))]
theorem pmovx_out (sx : Bool) (k : PmovKind) (s : Cpu) (a : BitVec 64) :
    (vpmovxApply sx k (pmovxRead s a (numNat.Out 128 * k.fromBits / k.toBits))).setWidth 128 = (vpmovxApply sx k (pmovxRead s a (128 * k.fromBits / k.toBits))).setWidth 128 := by
  cases k
  case bw => exact vpmovx_low sx 8 16 64 (read128_le s a .q) (fun n h => by omega) _
  case bd => exact vpmovx_low sx 8 32 32 (read128_le s a .d) (fun n h => by omega) _
  case bq => exact vpmovx_low sx 8 64 16 (read128_le s a .w) (fun n h => by omega) _
  case wd => exact vpmovx_low sx 16 32 64 (read128_le s a .q) (fun n h => by omega) _
  case wq => exact vpmovx_low sx 16 64 32 (read128_le s a .d) (fun n h => by omega) _
  case dq => exact vpmovx_low sx 32 64 64 (read128_le s a .q) (fun n h => by omega) _
theorem pmovx_out256 (sx : Bool) (k : PmovKind) (s : Cpu) (a : BitVec 64) :
    vpmovxApply sx k (pmovxRead s a (numNat.Out 256 * k.fromBits / k.toBits)) = vpmovxApply sx k (pmovxRead s a (256 * k.fromBits / k.toBits)) := by
  cases k
  case bw => rfl
  case bd => exact vpmovx_all sx 8 32 64 (read128_le s a .q) 8 (fun i h => by omega)
  case bq => exact vpmovx_all sx 8 64 32 (read128_le s a .d) 4 (fun i h => by omega)
  case wd => rfl
  case wq => exact vpmovx_all sx 16 64 64 (read128_le s a .q) 4 (fun i h => by omega)
  case dq => rfl
/-! ### TWO-BRANCHES: at scale 0 the two roundings are one function -/
/-- The body of either, with the one test in which they differ as an argument. -/
def scaleBody (neg : Bool) (mode : Nat) (x : BitVec 64) (odd : Nat → Nat → Bool) : BitVec 64 × BitVec 32 :=
  let v := x.toNat % 2 ^ 64
  let e := v / 2 ^ 52 % 2048
  let f := v % 2 ^ 52
  let mag := v % 2 ^ 63
  let sgn := if neg then 2 ^ 63 else 0
  if e == 2047 then
    if f != 0 && f / 2 ^ 51 == 0 then (BitVec.ofNat 64 (v + 2 ^ 51), 1) else (BitVec.ofNat 64 v, 0)
  else if mag == 0 || e ≥ 1023 + 52 then (BitVec.ofNat 64 v, 0)
  else if e < 1023 then
    let up := match mode with
      | 0 => e == 1023 - 1 && f != 0
      | 1 => neg
      | 2 => !neg
      | _ => false
    (BitVec.ofNat 64 (sgn + (if up then 1023 * 2 ^ 52 else 0)), 0x20)
  else
    let k := 52 - (e - 1023)
    let fr := mag % 2 ^ k
    if fr == 0 then (BitVec.ofNat 64 v, 0) else
    let tr := mag - fr
    let half := 2 ^ (k - 1)
    let up := match mode with
      | 0 => fr > half || (fr == half && odd k tr)
      | 1 => neg
      | 2 => !neg
      | _ => false
    (BitVec.ofNat 64 (sgn + tr + (if up then 2 ^ k else 0)), 0x20)
theorem scale_is (mode : Nat) (x : BitVec 64) : rndscaleLane true 0 mode x = scaleBody (x.toNat % 2 ^ 64 / 2 ^ 63 == 1) mode x (fun k tr => k == 52 || tr / 2 ^ k % 2 == 1) := rfl
theorem round_is (mode : Nat) (x : BitVec 64) : roundLane true mode x = scaleBody (x.toNat % 2 ^ 64 / 2 ^ 63 % 2 == 1) mode x (fun k tr => tr / 2 ^ k % 2 == 1) := rfl
theorem scale_same (neg : Bool) (mode : Nat) (x : BitVec 64) (f g : Nat → Nat → Bool)
    (H : ∀ k tr, k = 52 - (x.toNat % 2 ^ 64 / 2 ^ 52 % 2048 - 1023) → tr = x.toNat % 2 ^ 64 % 2 ^ 63 - x.toNat % 2 ^ 64 % 2 ^ 63 % 2 ^ k → ¬ x.toNat % 2 ^ 64 / 2 ^ 52 % 2048 < 1023 → f k tr = g k tr) :
    scaleBody neg mode x f = scaleBody neg mode x g := by
  unfold scaleBody; dsimp only
  by_cases c : x.toNat % 2 ^ 64 / 2 ^ 52 % 2048 < 1023
  · simp only [c, if_true]
  · rw [H _ _ rfl rfl c]
theorem odd_one (v k tr : Nat) (hv : v < 2 ^ 64) (a : k = 52 - (v / 2 ^ 52 % 2048 - 1023)) (b : tr = v % 2 ^ 63 - v % 2 ^ 63 % 2 ^ k) (c : ¬ v / 2 ^ 52 % 2048 < 1023) :
    (k == 52 || tr / 2 ^ k % 2 == 1) = (tr / 2 ^ k % 2 == 1) := by
  by_cases h : k = 52
  · have t : tr / 2 ^ k % 2 = 1 := by subst h; simp only [Nat.reducePow] at *; omega
    rw [t]; simp
  · simp [h]
theorem rnd_zero (mode : Nat) (x : BitVec 64) : rndscaleLane true 0 mode x = roundLane true mode x := by
  have n : (x.toNat % 2 ^ 64 / 2 ^ 63 == 1) = (x.toNat % 2 ^ 64 / 2 ^ 63 % 2 == 1) := by
    rw [Nat.mod_eq_of_lt (show x.toNat % 2 ^ 64 / 2 ^ 63 < 2 by omega)]
  rw [scale_is, round_is, n]
  exact scale_same _ _ _ _ _ fun k tr a b c => odd_one _ k tr (Nat.mod_lt _ (by decide)) a b c
theorem rndscale_elem (n t mode : Nat) (v : BitVec 512) (h : t / 16 = 0) : (elemVec 64 n fun j => rndscaleLane true (t / 16) mode (elemAt 64 v j)) = rndscaleVec n mode v := by
  rw [h, show (fun j => rndscaleLane true 0 mode (elemAt 64 v j)) = fun j => roundLane true mode ((v >>> (64 * j)).setWidth 64) from funext fun j => rnd_zero mode _]
  unfold elemVec rndscaleVec; simp only [BitVec.setWidth_eq]
theorem ite_branch {α : Type} (n : Nat) (a b : α) (h : n / 16 = 0 → a = b) : (if n / numNat.Out 16 = 0 then a else b) = if n / 16 = 0 then a else b := by
  by_cases k : n / 16 = 0
  · rw [h k]; simp
  · rw [if_neg k, if_neg (by simp only [numNat.Out]; omega)]
/-! ### SET-BIT: the bit that is gained is set already -/
theorem set_bit (ew mw : Nat) : ((1 <<< (ew + mw) : Nat) : BitVec 64) ||| (((numNat.In 1 <<< ew - 1) <<< mw : Nat) : BitVec 64)
    = ((1 <<< (ew + mw) : Nat) : BitVec 64) ||| (((1 <<< ew - 1) <<< mw : Nat) : BitVec 64) := by
  show BitVec.ofNat 64 (1 <<< (ew + mw)) ||| BitVec.ofNat 64 ((2 <<< ew - 1) <<< mw) = BitVec.ofNat 64 (1 <<< (ew + mw)) ||| BitVec.ofNat 64 ((1 <<< ew - 1) <<< mw)
  rw [show (2 <<< ew : Nat) = 2 ^ (ew + 1) by rw [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_comm], Nat.one_shiftLeft, Nat.one_shiftLeft]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
/-! ### SHIFT-WIDTH, to the right -/
theorem kshr_width (sz : Size) (v : Val) (i : Nat) : (if i ≤ sz.bits - numNat.Out 1 then Value.trunc sz v >>> i else 0) = if i ≤ sz.bits - 1 then Value.trunc sz v >>> i else 0 := by
  by_cases h : i = sz.bits
  · have z : Value.trunc sz v >>> i = 0 := by
      subst h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have a : (Value.trunc sz v).toNat ≤ sz.mask.toNat := by show (v &&& sz.mask).toNat ≤ _; rw [BitVec.toNat_and]; exact Nat.and_le_right
      have b : sz.mask.toNat < 2 ^ sz.bits := by cases sz <;> decide
      rw [Nat.div_eq_of_lt (Nat.lt_of_le_of_lt a b)]; rfl
    rw [z]; simp
  · by_cases k : i ≤ sz.bits - 1
    · rw [if_pos k, if_pos (by simp only [numNat.Out]; omega)]
    · rw [if_neg k, if_neg (by simp only [numNat.Out]; omega)]
/-! ### ARITH: where the first estimate is 2^53 exactly -/
theorem ite_else {α : Type} {c : Prop} [Decidable c] {t a b : α} (h : ¬ c → a = b) : (if c then t else a) = if c then t else b := by
  by_cases k : c
  · rw [if_pos k, if_pos k]
  · rw [if_neg k, if_neg k, h k]
theorem m2_64 (x : Nat) : 4503599627370496 ≤ Bound14.rsqrtM2_64 x ∧ Bound14.rsqrtM2_64 x < 18014398509481984 := by
  unfold Bound14.rsqrtM2_64 Bound14.mant64 Bound14.frac64; constructor <;> split <;> omega
theorem m2_even (x : Nat) (h : Bound14.bexp64 x % 2 = 0) : 9007199254740992 ≤ Bound14.rsqrtM2_64 x := by
  unfold Bound14.rsqrtM2_64 Bound14.mant64; rw [if_pos h]; omega
theorem q0_le (x : Nat) : Bound14.rsqrtQ0_64 x ≤ 9007199254740992 := (Bound14.rsqrt14_core64 _ (m2_64 x).1 (m2_64 x).2).2.1
theorem q0_odd (x : Nat) (h : ¬ Bound14.rsqrtQ0_64 x < 9007199254740992) : Bound14.bexp64 x % 2 = 1 := by
  apply Decidable.byContradiction; intro c
  have s := (Bound.bsqrt_spec (365375409332725729550921208179070754913983135744 / Bound14.rsqrtM2_64 x)).1
  have d : 365375409332725729550921208179070754913983135744 / Bound14.rsqrtM2_64 x ≤ 365375409332725729550921208179070754913983135744 / 9007199254740992 := Nat.div_le_div_left (m2_even x (by omega)) (by decide)
  exact absurd (Nat.le_trans (Nat.mul_le_mul (Nat.le_of_not_lt h) (Nat.le_of_not_lt h)) (Nat.le_trans s d)) (by decide)
theorem ar3853 (x : Nat) (h : ¬ Bound14.rsqrtQ0_64 x < 9007199254740992) : (Bound14.bexp64 x + numNat.In 1) / 2 = (Bound14.bexp64 x + 1) / 2 := by
  have := q0_odd x h; simp only [numNat.In]; omega
theorem ar3861 (x : Nat) : Bound14.rsqrtQ0_64 x / numNat.In 2 - 4503599627370496 = Bound14.rsqrtQ0_64 x / 2 - 4503599627370496 := by
  have := q0_le x; simp only [numNat.In]; omega
theorem ar3863 (x : Nat) : Bound14.rsqrtQ0_64 x / 2 - numNat.In 4503599627370496 = Bound14.rsqrtQ0_64 x / 2 - 4503599627370496 := by
  have := q0_le x; simp only [numNat.In]; omega
/-! ## DIV-NONE and DIV-ROOT: a quotient that would move needs a divisor that is not there -/
/-! ### the divisors of 2^k -/
theorem dvd_two_pow : ∀ (k m : Nat), m ∣ 2 ^ k → ∃ j, m = 2 ^ j
  | 0, m, h => ⟨0, Nat.eq_one_of_dvd_one h⟩
  | k + 1, m, h => by
    by_cases e : m % 2 = 0
    · obtain ⟨c, hc⟩ : ∃ c, m = 2 * c := ⟨m / 2, by omega⟩
      have h2 : 2 * c ∣ 2 * 2 ^ k := by rw [← hc, ← Nat.pow_succ']; exact h
      obtain ⟨j, hj⟩ := dvd_two_pow k c (Nat.dvd_of_mul_dvd_mul_left (by decide) h2)
      exact ⟨j + 1, by rw [hc, hj, Nat.pow_succ']⟩
    · have g : Nat.gcd m 2 = 1 := by rw [Nat.gcd_comm, Nat.gcd_rec, show m % 2 = 1 by omega, Nat.gcd_one_left]
      have h' : m ∣ 2 ^ k * 2 := by rw [← Nat.pow_succ]; exact h
      exact dvd_two_pow k m (Nat.Coprime.dvd_of_dvd_mul_right (show Nat.Coprime m 2 from g) h')
theorem pow_gap (j a : Nat) (h1 : 2 ^ a < 2 ^ j) (h2 : 2 ^ j < 2 ^ (a + 1)) : False := by
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h1
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h2
  omega
theorem rcp_out (x : Nat) (h : ¬ Bound.frac x = 0) : numNat.Out 140737488355328 / Bound.mant x = 140737488355328 / Bound.mant x := by
  refine (Nat.succ_div_of_not_dvd (a := 140737488355327) (b := Bound.mant x) ?_).symm
  intro d
  obtain ⟨j, hj⟩ := dvd_two_pow 47 (Bound.mant x) d
  have b : 8388608 < Bound.mant x ∧ Bound.mant x < 16777216 := by unfold Bound.mant Bound.frac; unfold Bound.frac at h; omega
  exact pow_gap j 23 (by rw [← hj]; exact b.1) (by rw [← hj]; exact b.2)
theorem rcp64_out (x : Nat) (h : ¬ Bound14.frac64 x = 0) : numNat.Out 40564819207303340847894502572032 / Bound14.mant64 x = 40564819207303340847894502572032 / Bound14.mant64 x := by
  refine (Nat.succ_div_of_not_dvd (a := 40564819207303340847894502572031) (b := Bound14.mant64 x) ?_).symm
  intro d
  obtain ⟨j, hj⟩ := dvd_two_pow 105 (Bound14.mant64 x) d
  have b : 4503599627370496 < Bound14.mant64 x ∧ Bound14.mant64 x < 9007199254740992 := by unfold Bound14.mant64 Bound14.frac64; unfold Bound14.frac64 at h; omega
  exact pow_gap j 52 (by rw [← hj]; exact b.1) (by rw [← hj]; exact b.2)
/-! ### squares: a prime that stands once is stripped -/
theorem strip (q r K : Nat) (q0 : 0 < q) (hq : ∀ d, d < q + 1 → d ∣ q → d = 1 ∨ d = q) (h : r * r ∣ q * K) (hK : ¬ q ∣ K) : r * r ∣ K := by
  rcases hq (Nat.gcd r q) (Nat.lt_succ_of_le (Nat.le_of_dvd q0 (Nat.gcd_dvd_right r q))) (Nat.gcd_dvd_right r q) with g | g
  · have c : Nat.Coprime r q := g
    exact (Nat.Coprime.mul_left c c).dvd_of_dvd_mul_left h
  · have d : q ∣ r := by have := Nat.gcd_dvd_left r q; rwa [g] at this
    exact absurd (Nat.dvd_of_mul_dvd_mul_left q0 (Nat.dvd_trans (Nat.mul_dvd_mul d d) h)) hK
theorem root_step (n M : Nat) (h : ∀ r, r * r * M ≠ n + 1) : Bound.bsqrt ((n + 1) / M) = Bound.bsqrt (n / M) := by
  by_cases d : M ∣ n + 1
  · have e : (n + 1) / M = n / M + 1 := Nat.succ_div_of_dvd d
    have t : (n + 1) / M * M = n + 1 := Nat.div_mul_cancel d
    have a := Bound.bsqrt_spec ((n + 1) / M)
    have b := Bound.bsqrt_spec (n / M)
    have k : Bound.bsqrt ((n + 1) / M) * Bound.bsqrt ((n + 1) / M) ≠ (n + 1) / M := fun q => h _ (by rw [q, t])
    have a1 : Bound.bsqrt ((n + 1) / M) * Bound.bsqrt ((n + 1) / M) ≤ n / M := by have := a.1; omega
    have a2 : n / M < (Bound.bsqrt ((n + 1) / M) + 1) * (Bound.bsqrt ((n + 1) / M) + 1) := by have := a.2; omega
    exact Nat.le_antisymm (root_le_of a1 b.2) (root_le_of b.1 a2)
  · rw [Nat.succ_div_of_not_dvd d]
/-- 2^72 + 1 = 97 · 257 · 577 · 673 · 487824887233, each once: a square in it is below 2^39. -/
theorem no_root_72 (r M : Nat) (hM : M < 33554432) : r * r * M ≠ 4722366482869645213697 := by
  intro e
  have h : r * r ∣ 97 * 48684190545047888801 := ⟨M, (by decide : 97 * 48684190545047888801 = 4722366482869645213697).trans e.symm⟩
  have h1 : r * r ∣ 257 * 189432648035205793 := strip 97 r _ (by decide) (by decide +kernel) h (by decide +kernel)
  have h2 : r * r ∣ 577 * 328306149107809 := strip 257 r _ (by decide) (by decide +kernel) h1 (by decide +kernel)
  have h3 : r * r ∣ 673 * 487824887233 := strip 577 r _ (by decide) (by decide +kernel) h2 (by decide +kernel)
  have h4 : r * r ∣ 487824887233 := strip 673 r _ (by decide) (by decide +kernel) h3 (by decide +kernel)
  have l := Nat.mul_le_mul (Nat.le_of_dvd (by decide) h4) (Nat.le_of_lt hM)
  rw [e] at l; exact absurd l (by decide)
theorem root72 (x : Nat) : Bound.bsqrt (numNat.In 4722366482869645213696 / Bound.rsqrtM2 x) = Bound.bsqrt (4722366482869645213696 / Bound.rsqrtM2 x) :=
  root_step 4722366482869645213696 _ fun r => no_root_72 r _ (by unfold Bound.rsqrtM2 Bound.mant Bound.frac; split <;> omega)
/-! ### 2^158 + 1 = (2^79 - 2^40 + 1)(2^79 + 2^40 + 1), and a divisor of the first is 1 or at least 2^40: 3^(2^39 - 1) has the order 2^40 there -/
theorem pigeon : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i ≤ n → f i < n) → ∃ i j, i < j ∧ j ≤ n ∧ f i = f j
  | 0, f, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | n + 1, f, h => by
    by_cases c : ∃ i, i ≤ n ∧ f i = f (n + 1)
    · obtain ⟨i, hi, e⟩ := c
      exact ⟨i, n + 1, by omega, Nat.le_refl _, e⟩
    · have a : ∀ i, i ≤ n → f i ≠ f (n + 1) := fun i hi e => c ⟨i, hi, e⟩
      have l := h (n + 1) (Nat.le_refl _)
      obtain ⟨i, j, hij, hj, e⟩ := pigeon n (fun i => if f i < f (n + 1) then f i else f i - 1) (fun i hi => by
        have u := h i (by omega); have v := a i hi
        show (if f i < f (n + 1) then f i else f i - 1) < n
        split <;> omega)
      refine ⟨i, j, hij, by omega, ?_⟩
      have u := a i (by omega); have v := a j hj
      have e : (if f i < f (n + 1) then f i else f i - 1) = (if f j < f (n + 1) then f j else f j - 1) := e
      split at e <;> split at e <;> omega
theorem neg_sq (g : Nat) (hg : 2 < g) : (g - 1) * (g - 1) % g = 1 := by
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 3 := ⟨g - 3, by omega⟩
  have e : (h + 3 - 1) * (h + 3 - 1) = (h + 3) * (h + 1) + 1 := by
    show (h + 2) * (h + 2) = _
    simp only [Nat.mul_add, Nat.add_mul]; omega
  rw [e, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
theorem neg_odd (g : Nat) (hg : 2 < g) (k : Nat) : (g - 1) ^ (2 * k + 1) % g = g - 1 := by
  induction k with
  | zero => rw [show 2 * 0 + 1 = 1 from rfl, Nat.pow_one]; exact Nat.mod_eq_of_lt (by omega)
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_mod, ih, neg_sq g hg, Nat.mul_one]
    exact Nat.mod_eq_of_lt (by omega)
theorem two_ord (g : Nat) (hg : 2 < g) (t : Nat) : ∀ b d : Nat, b ^ 2 ^ t % g = g - 1 → b ^ d % g = 1 → 2 ^ (t + 1) ∣ d := by
  induction t with
  | zero =>
    intro b d h e
    have h : b % g = g - 1 := by rwa [Nat.pow_zero, Nat.pow_one] at h
    apply Nat.dvd_of_mod_eq_zero; show d % 2 = 0
    apply Decidable.byContradiction; intro c
    have a := neg_odd g hg (d / 2)
    rw [show 2 * (d / 2) + 1 = d by omega, ← h, ← Nat.pow_mod, e] at a; omega
  | succ t ih =>
    intro b d h e
    have par : d % 2 = 0 := by
      apply Decidable.byContradiction; intro c
      have a := neg_odd g hg (d / 2)
      rw [show 2 * (d / 2) + 1 = d by omega, ← h, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul, Nat.pow_mod, e, Nat.one_pow, h, Nat.mod_eq_of_lt (show 1 < g by omega)] at a; omega
    obtain ⟨k, hk⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
    have i := ih (b ^ 2) k (by rw [← Nat.pow_mul, ← Nat.pow_succ']; exact h) (by rw [← Nat.pow_mul, ← hk]; exact e)
    rw [hk, show 2 ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) from Nat.pow_succ']
    exact Nat.mul_dvd_mul_left 2 i
/-- An element of order 2^(t+1): a modulus is at least that large. -/
theorem ord_big (g b t N : Nat) (hN : N = 2 ^ (t + 1)) (hg : 2 < g) (h : b ^ 2 ^ t % g = g - 1) : N ≤ g := by
  apply Decidable.byContradiction; intro c
  have one : b ^ N % g = 1 := by
    rw [hN, show 2 ^ (t + 1) = 2 ^ t * 2 from Nat.pow_succ _ _, Nat.pow_mul, Nat.pow_mod, h, Nat.pow_two]; exact neg_sq g hg
  obtain ⟨i, j, hij, hj, e⟩ := pigeon g (fun i => b ^ i % g) (fun i _ => Nat.mod_lt _ (by omega))
  have e : b ^ i % g = b ^ j % g := e
  have e1 : b ^ (N - i) * b ^ i % g = 1 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]; exact one
  have e2 : b ^ (N - i) * b ^ j % g = b ^ (j - i) % g := by
    rw [← Nat.pow_add, show N - i + j = N + (j - i) by omega, Nat.pow_add, Nat.mul_mod, one, Nat.one_mul, Nat.mod_mod]
  have k : b ^ (j - i) % g = 1 := by rw [← e2, Nat.mul_mod, ← e, ← Nat.mul_mod]; exact e1
  have d := two_ord g hg t b (j - i) h k
  rw [← hN] at d
  have := Nat.le_of_dvd (by omega) d
  omega
theorem pow39 (A b c1 c2 c3 e : Nat) (he : e = 8192 * 8192 * 8192) (h1 : b ^ 8192 % A = c1) (h2 : c1 ^ 8192 % A = c2) (h3 : c2 ^ 8192 % A = c3) : b ^ e % A = c3 := by
  have k : ∀ x c, x % A = c → x ^ 8192 % A = c ^ 8192 % A := by intro x c h; rw [Nat.pow_mod, h]
  rw [he, Nat.pow_mul, Nat.pow_mul, k _ _ ((k _ _ h1).trans h2)]; exact h3
theorem big_div (g : Nat) (hg : 2 < g) (d : g ∣ 604462909806215075725313) : 1099511627776 ≤ g := by
  obtain ⟨e, he⟩ : ∃ e : Nat, e = 2 ^ 39 := ⟨_, rfl⟩
  have p := pow39 604462909806215075725313 112348099665735256961457 410064837255349081123625 267046984608426302564032 604462909806215075725312 e (by rw [he]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a : 112348099665735256961457 ^ e % 604462909806215075725313 % g = 112348099665735256961457 ^ e % g := Nat.mod_mod_of_dvd _ d
  rw [p] at a
  refine ord_big g 112348099665735256961457 39 _ (by decide) hg ?_
  rw [← he, ← a]
  obtain ⟨c, hc⟩ := d
  have q : 604462909806215075725312 = g * (c - 1) + (g - 1) := by
    cases c with
    | zero => rw [Nat.mul_zero] at hc; omega
    | succ c => rw [Nat.mul_succ] at hc; show _ = g * c + (g - 1); omega
  rw [q, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
theorem no_root_158 (r M : Nat) (hM : M < 18014398509481984) : r * r * M ≠ 365375409332725729550921208179070754913983135745 := by
  intro e
  have h : r * r ∣ 604462909806215075725313 * 604462909808414098980865 := ⟨M, (by decide : 604462909806215075725313 * 604462909808414098980865 = 365375409332725729550921208179070754913983135745).trans e.symm⟩
  have cop : Nat.Coprime 604462909806215075725313 604462909808414098980865 := by show Nat.gcd _ _ = 1; decide +kernel
  have g1 : Nat.gcd r 604462909806215075725313 = 1 := by
    apply Decidable.byContradiction; intro c
    have dA := Nat.gcd_dvd_right r 604462909806215075725313
    have dr := Nat.gcd_dvd_left r 604462909806215075725313
    generalize Nat.gcd r 604462909806215075725313 = g at c dA dr
    have g0 : g ≠ 0 := fun z => by rw [z] at dA; exact absurd (Nat.eq_zero_of_zero_dvd dA) (by decide)
    have g2 : g ≠ 2 := fun z => by rw [z] at dA; exact absurd dA (by decide +kernel)
    have big := big_div g (by omega) dA
    have cg : Nat.Coprime g 604462909808414098980865 := Nat.Coprime.coprime_dvd_left dA cop
    have s : g * g ∣ 604462909806215075725313 := (Nat.Coprime.mul_left cg cg).dvd_of_dvd_mul_right (Nat.dvd_trans (Nat.mul_dvd_mul dr dr) h)
    exact absurd (Nat.le_trans (Nat.mul_le_mul big big) (Nat.le_of_dvd (by decide) s)) (by decide)
  have c : Nat.Coprime r 604462909806215075725313 := g1
  have s : r * r ∣ 604462909808414098980865 := (Nat.Coprime.mul_left c c).dvd_of_dvd_mul_left h
  have l := Nat.mul_le_mul (Nat.le_of_dvd (by decide) s) (Nat.le_of_lt hM)
  rw [e] at l; exact absurd l (by decide)
theorem root158 (x : Nat) : Bound.bsqrt (numNat.In 365375409332725729550921208179070754913983135744 / Bound14.rsqrtM2_64 x) = Bound.bsqrt (365375409332725729550921208179070754913983135744 / Bound14.rsqrtM2_64 x) :=
  root_step 365375409332725729550921208179070754913983135744 _ fun r => no_root_158 r _ (m2_64 x).2
/-! ### 2^47 + 1 = 849 · 165768537521, and the second is a prime: no odd number to 2^19 divides it, asked by halves -/
noncomputable def noDiv (p : Nat) (k : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun s => !(p % (2 * s + 1) == 0)) (fun k ih s => ih s && ih (s + 2 ^ k)) k
theorem noDiv_spec (p : Nat) : ∀ (k s : Nat), noDiv p k s = true → ∀ d, s ≤ d → d < s + 2 ^ k → p % (2 * d + 1) ≠ 0
  | 0, s, h, d, h1, h2 => by
    have e : d = s := by rw [Nat.pow_zero] at h2; omega
    have h : (!(p % (2 * s + 1) == 0)) = true := h
    rw [e]; simpa using h
  | k + 1, s, h, d, h1, h2 => by
    have h : (noDiv p k s && noDiv p k (s + 2 ^ k)) = true := h
    rw [Bool.and_eq_true] at h
    rw [Nat.pow_succ] at h2
    by_cases c : d < s + 2 ^ k
    · exact noDiv_spec p k s h.1 d h1 c
    · exact noDiv_spec p k (s + 2 ^ k) h.2 d (by omega) (by omega)
theorem p47_all : noDiv 165768537521 18 1 = true := by decide +kernel
theorem p47_small (d : Nat) (hd : d ∣ 165768537521) (h1 : 1 < d) (h2 : d < 524288) : False := by
  have o : d % 2 = 1 := by
    obtain ⟨c, hc⟩ := hd
    apply Decidable.byContradiction; intro k
    obtain ⟨t, ht⟩ : ∃ t, d = 2 * t := ⟨d / 2, by omega⟩
    rw [ht, Nat.mul_assoc] at hc; omega
  obtain ⟨t, ht⟩ : ∃ t, d = 2 * t + 1 := ⟨d / 2, by omega⟩
  exact noDiv_spec 165768537521 18 1 p47_all t (by omega) (by omega) (by rw [← ht]; exact Nat.mod_eq_zero_of_dvd hd)
theorem p47_prime (g h : Nat) (e : g * h = 165768537521) : g = 1 ∨ h = 1 := by
  apply Decidable.byContradiction; intro c
  have g0 : g ≠ 0 := fun z => by rw [z, Nat.zero_mul] at e; exact absurd e (by decide)
  have h0 : h ≠ 0 := fun z => by rw [z, Nat.mul_zero] at e; exact absurd e (by decide)
  have a : ¬ g < 524288 := fun l => p47_small g ⟨h, e.symm⟩ (by omega) l
  have b : ¬ h < 524288 := fun l => p47_small h ⟨g, by rw [Nat.mul_comm]; exact e.symm⟩ (by omega) l
  have l := Nat.mul_le_mul (Nat.le_of_not_lt a) (Nat.le_of_not_lt b)
  rw [e] at l; exact absurd l (by decide)
theorem no_div_47 (m : Nat) (h1 : 8388608 ≤ m) (h2 : m < 16777216) : ¬ m ∣ 140737488355329 := by
  intro d
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right m 165768537521
  rcases p47_prime _ c hc.symm with g | g
  · have d' : m ∣ 849 * 165768537521 := d
    have := Nat.le_of_dvd (by decide) (Nat.Coprime.dvd_of_dvd_mul_right (show Nat.Coprime m 165768537521 from g) d')
    omega
  · have l := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m 165768537521)
    rw [g, Nat.mul_one] at hc; omega
theorem rcp_in (x : Nat) : numNat.In 140737488355328 / Bound.mant x = 140737488355328 / Bound.mant x :=
  Nat.succ_div_of_not_dvd (no_div_47 _ (by unfold Bound.mant; omega) (by unfold Bound.mant Bound.frac; omega))
/-! ## NO-IE: the difference of a finite number and its rounding raises no invalid operation -/
theorem fin_expo (f : SoftFloat.Fmt) (x : BitVec 64) (hn : f.isNaN x = false) (hi : f.isInf x = false) : ¬ f.expo x = (1 <<< f.ew) - 1 := by
  intro e
  unfold SoftFloat.Fmt.isNaN at hn; unfold SoftFloat.Fmt.isInf at hi
  rw [e, beq_self_eq_true, Bool.true_and] at hn hi
  rw [bne, hi] at hn; exact absurd hn (by decide)
theorem fin_snan (f : SoftFloat.Fmt) (b : BitVec 64) (h : ¬ f.expo b = (1 <<< f.ew) - 1) : f.isSNaN b = false := by
  have t : (f.expo b == ((1 <<< f.ew) - 1)) = false := by rw [beq_eq_false_iff_ne]; exact h
  unfold SoftFloat.Fmt.isSNaN SoftFloat.Fmt.isNaN; rw [t]; rfl
def Fin64 (b : BitVec 64) : Prop := b.toNat / 2 ^ 52 % 2048 ≠ 2047
def Fin32 (b : BitVec 64) : Prop := b.toNat / 2 ^ 23 % 256 ≠ 255
theorem expo64 (b : BitVec 64) : (SoftFloat.binary64.expo b).toNat = b.toNat / 2 ^ 52 % 2048 := by
  have c : ((1 <<< 11) - 1 : BitVec 64) = 2047#64 := by decide
  show ((b >>> 52) &&& ((1 <<< 11) - 1)).toNat = _
  rw [c, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 11
theorem expo32 (b : BitVec 64) : (SoftFloat.binary32.expo b).toNat = b.toNat / 2 ^ 23 % 256 := by
  have c : ((1 <<< 8) - 1 : BitVec 64) = 255#64 := by decide
  show ((b >>> 23) &&& ((1 <<< 8) - 1)).toNat = _
  rw [c, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8
theorem fin64 (b : BitVec 64) : Fin64 b ↔ ¬ SoftFloat.binary64.expo b = (1 <<< SoftFloat.binary64.ew) - 1 := by
  have c : ((1 <<< SoftFloat.binary64.ew) - 1 : BitVec 64).toNat = 2047 := by decide
  constructor
  · intro h e; apply h; rw [← expo64, e, c]
  · intro h e; apply h; apply BitVec.eq_of_toNat_eq; rw [expo64, e, c]
theorem fin32 (b : BitVec 64) : Fin32 b ↔ ¬ SoftFloat.binary32.expo b = (1 <<< SoftFloat.binary32.ew) - 1 := by
  have c : ((1 <<< SoftFloat.binary32.ew) - 1 : BitVec 64).toNat = 255 := by decide
  constructor
  · intro h e; apply h; rw [← expo32, e, c]
  · intro h e; apply h; apply BitVec.eq_of_toNat_eq; rw [expo32, e, c]
theorem ite_fst {Q : BitVec 64 → Prop} {c : Prop} [Decidable c] {p q : BitVec 64 × BitVec 32} (hp : c → Q p.1) (hq : ¬ c → Q q.1) : Q (if c then p else q).1 := by
  by_cases h : c
  · rw [if_pos h]; exact hp h
  · rw [if_neg h]; exact hq h
theorem fin64_of (n : Nat) (h : n % 2 ^ 64 / 2 ^ 52 % 2048 ≠ 2047) : Fin64 (BitVec.ofNat 64 n) := by unfold Fin64; rw [BitVec.toNat_ofNat]; exact h
theorem fin32_of (n : Nat) (h : n % 2 ^ 64 / 2 ^ 23 % 256 ≠ 255) : Fin32 (BitVec.ofNat 64 n) := by unfold Fin32; rw [BitVec.toNat_ofNat]; exact h
theorem fin64_sum (a b : Bool) (t w : Nat) (h : t + w < 2046 * 2 ^ 52) : Fin64 (BitVec.ofNat 64 ((if a = true then 2 ^ 63 else 0) + t + (if b = true then w else 0))) := by
  apply fin64_of; cases a <;> cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
theorem fin32_sum (a b : Bool) (t w : Nat) (h : t + w < 254 * 2 ^ 23) : Fin32 (BitVec.ofNat 64 ((if a = true then 2 ^ 31 else 0) + t + (if b = true then w else 0))) := by
  apply fin32_of; cases a <;> cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
theorem scale_fin64 (M mode : Nat) (x : BitVec 64) (h : Fin64 x) : Fin64 (rndscaleLane true M mode x).1 := by
  have h : x.toNat % 2 ^ 64 / 2 ^ 52 % 2048 ≠ 2047 := by unfold Fin64 at h; have := x.isLt; omega
  have w : Fin64 (BitVec.ofNat 64 (x.toNat % 2 ^ 64)) := fin64_of _ (by omega)
  unfold rndscaleLane; dsimp only [if_true, reduceIte]
  refine ite_fst (fun c => absurd (eq_of_beq c) h) fun _ => ?_
  refine ite_fst (fun _ => w) fun c => ?_
  have u : x.toNat % 2 ^ 64 / 2 ^ 52 % 2048 < 1023 - M + 52 := Nat.lt_of_not_le fun g => c (by simp [g])
  refine ite_fst (fun _ => ?_) fun _ => ?_
  · have := fin64_sum (x.toNat % 2 ^ 64 / 2 ^ 63 == 1) (match mode with | 0 => x.toNat % 2 ^ 64 / 2 ^ 52 % 2048 == 1023 - M - 1 && x.toNat % 2 ^ 64 % 2 ^ 52 != 0 | 1 => x.toNat % 2 ^ 64 / 2 ^ 63 == 1 | 2 => !(x.toNat % 2 ^ 64 / 2 ^ 63 == 1) | _ => false) 0 ((1023 - M) * 2 ^ 52) (by omega)
    rw [Nat.add_zero] at this; exact this
  · refine ite_fst (fun _ => w) fun _ => ?_
    refine fin64_sum _ _ _ _ ?_
    have a : 2 ^ (52 - (x.toNat % 2 ^ 64 / 2 ^ 52 % 2048 - (1023 - M))) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have b := Nat.sub_le (x.toNat % 2 ^ 64 % 2 ^ 63) (x.toNat % 2 ^ 64 % 2 ^ 63 % 2 ^ (52 - (x.toNat % 2 ^ 64 / 2 ^ 52 % 2048 - (1023 - M))))
    refine Nat.lt_of_le_of_lt (Nat.add_le_add b a) ?_
    omega
theorem scale_fin32 (M mode : Nat) (x : BitVec 64) (h : Fin32 x) : Fin32 (rndscaleLane false M mode x).1 := by
  have h : x.toNat % 2 ^ 32 / 2 ^ 23 % 256 ≠ 255 := by unfold Fin32 at h; omega
  have w : Fin32 (BitVec.ofNat 64 (x.toNat % 2 ^ 32)) := fin32_of _ (by omega)
  unfold rndscaleLane; dsimp only [Bool.false_eq_true, if_false, reduceIte]
  refine ite_fst (fun c => absurd (eq_of_beq c) h) fun _ => ?_
  refine ite_fst (fun _ => w) fun c => ?_
  have u : x.toNat % 2 ^ 32 / 2 ^ 23 % 256 < 127 - M + 23 := Nat.lt_of_not_le fun g => c (by simp [g])
  refine ite_fst (fun _ => ?_) fun _ => ?_
  · have := fin32_sum (x.toNat % 2 ^ 32 / 2 ^ 31 == 1) (match mode with | 0 => x.toNat % 2 ^ 32 / 2 ^ 23 % 256 == 127 - M - 1 && x.toNat % 2 ^ 32 % 2 ^ 23 != 0 | 1 => x.toNat % 2 ^ 32 / 2 ^ 31 == 1 | 2 => !(x.toNat % 2 ^ 32 / 2 ^ 31 == 1) | _ => false) 0 ((127 - M) * 2 ^ 23) (by omega)
    rw [Nat.add_zero] at this; exact this
  · refine ite_fst (fun _ => w) fun _ => ?_
    refine fin32_sum _ _ _ _ ?_
    have a : 2 ^ (23 - (x.toNat % 2 ^ 32 / 2 ^ 23 % 256 - (127 - M))) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have b := Nat.sub_le (x.toNat % 2 ^ 32 % 2 ^ 31) (x.toNat % 2 ^ 32 % 2 ^ 31 % 2 ^ (23 - (x.toNat % 2 ^ 32 / 2 ^ 23 % 256 - (127 - M))))
    refine Nat.lt_of_le_of_lt (Nat.add_le_add b a) ?_
    omega
/-! bit 0 of the flags of a sum -/
theorem b0_ite {c : Prop} [Decidable c] {p q : BitVec 64 × BitVec 32} (hp : p.2.getLsbD 0 = false) (hq : q.2.getLsbD 0 = false) : (if c then p else q).2.getLsbD 0 = false := by
  by_cases h : c
  · rw [if_pos h]; exact hp
  · rw [if_neg h]; exact hq
theorem round_b0 (f : SoftFloat.Fmt) (rc : Nat) (neg : Bool) (m : Nat) (e : Int) : (SoftFloat.roundPack f rc neg m e).2.getLsbD 0 = false := by
  unfold SoftFloat.roundPack; dsimp only
  repeat' split
  all_goals first | rfl | (dsimp only; first | rfl | decide | decide +kernel)
theorem de_b0 (c : Bool) : (if c = true then SoftFloat.fDE else 0 : BitVec 32).getLsbD 0 = false := by cases c <;> decide
theorem dt_b0 (c d : Bool) : (if d = true then (if c = true then SoftFloat.fDE else 0) ||| SoftFloat.fTiny else (if c = true then SoftFloat.fDE else 0) : BitVec 32).getLsbD 0 = false := by cases c <;> cases d <;> decide
theorem or_b0 {p q : BitVec 32} (hp : p.getLsbD 0 = false) (hq : q.getLsbD 0 = false) : (p ||| q).getLsbD 0 = false := by rw [BitVec.getLsbD_or, hp, hq]; rfl
theorem tail_b0 {f : SoftFloat.Fmt} {rc : Nat} {n : Bool} {m : Nat} {e : Int} {r : BitVec 64} {fl : BitVec 32} {c : Bool} (h : SoftFloat.roundPack f rc n m e = (r, fl)) : (fl ||| (if c = true then SoftFloat.fDE else 0 : BitVec 32)).getLsbD 0 = false := by
  have t := round_b0 f rc n m e
  rw [h] at t
  rw [BitVec.getLsbD_or, de_b0, Bool.or_false]; exact t
theorem fadd_b0 (f : SoftFloat.Fmt) (rc : Nat) (sub : Bool) (a b : BitVec 64) (ha : f.isNaN a = false) (hi : f.isInf a = false) (hb : f.isSNaN b = false) : (SoftFloat.faddsub f rc sub a b).2.getLsbD 0 = false := by
  have sa : f.isSNaN a = false := by unfold SoftFloat.Fmt.isSNaN; rw [ha]; rfl
  unfold SoftFloat.faddsub
  simp only [ha, hi, sa, hb, Bool.false_and, Bool.or_false, Bool.false_eq_true, if_false]
  repeat' first
    | ((try dsimp only); first | with_reducible exact de_b0 _ | with_reducible exact dt_b0 _ _ | with_reducible exact tail_b0 (by assumption) | with_reducible exact or_b0 (round_b0 _ _ _ _ _) (de_b0 _) | decide | decide +kernel)
    | with_reducible refine b0_ite ?_ ?_
    | split
theorem and33 (d : BitVec 32) (h : d.getLsbD 0 = false) : d &&& numBv.In 32#32 = d &&& 32#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show numBv.In 32#32 = 32#32 ||| 1#32 by decide, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases c : i = 0
  · subst c; rw [h]; simp
  · rw [(by decide : ∀ i : Fin 32, i.val ≠ 0 → (1#32).getLsbD i.val = false) ⟨i, hi⟩ c, Bool.or_false]
theorem reduce_core (dbl : Bool) (M mode : Nat) (x : BitVec 64) (hn : ¬ (if dbl = true then SoftFloat.binary64 else SoftFloat.binary32).isNaN x = true) (hi : ¬ (if dbl = true then SoftFloat.binary64 else SoftFloat.binary32).isInf x = true) :
    ((SoftFloat.faddsub (if dbl = true then SoftFloat.binary64 else SoftFloat.binary32) mode true x (rndscaleLane dbl M mode x).1).1, (SoftFloat.faddsub (if dbl = true then SoftFloat.binary64 else SoftFloat.binary32) mode true x (rndscaleLane dbl M mode x).1).2 &&& numBv.In 32#32)
    = ((SoftFloat.faddsub (if dbl = true then SoftFloat.binary64 else SoftFloat.binary32) mode true x (rndscaleLane dbl M mode x).1).1, (SoftFloat.faddsub (if dbl = true then SoftFloat.binary64 else SoftFloat.binary32) mode true x (rndscaleLane dbl M mode x).1).2 &&& 32#32) := by
  have hn := Bool.eq_false_iff.mpr hn
  have hi := Bool.eq_false_iff.mpr hi
  have b : (rndscaleLane dbl M mode x).1 = (rndscaleLane dbl M mode x).1 := rfl
  have s : (if dbl = true then SoftFloat.binary64 else SoftFloat.binary32).isSNaN (rndscaleLane dbl M mode x).1 = false := by
    cases dbl
    · exact fin_snan SoftFloat.binary32 _ ((fin32 _).1 (scale_fin32 M mode x ((fin32 x).2 (fin_expo SoftFloat.binary32 x hn hi))))
    · exact fin_snan SoftFloat.binary64 _ ((fin64 _).1 (scale_fin64 M mode x ((fin64 x).2 (fin_expo SoftFloat.binary64 x hn hi))))
  exact congrArg (Prod.mk _) (and33 _ (fadd_b0 _ mode true x _ hn hi s))
/-! ## LOW-HALF, 969: `mmxApply` reads the low half at every kind that its callers let through -/
theorem lanes2_low {w : Nat} (f : BitVec w → BitVec w → BitVec w) {a a' b b' : BitVec 128} (ea : a.setWidth 64 = a'.setWidth 64) (eb : b.setWidth 64 = b'.setWidth 64) (h : ∀ n, n * w < 64 → n * w + w ≤ 64) :
    ∀ n, ((priv% X86.vlanesAux) w f a b n).setWidth 64 = ((priv% X86.vlanesAux) w f a' b' n).setWidth 64
  | 0 => rfl
  | n + 1 => by
    show ((priv% X86.vlanesAux) w f a b n ||| ((f (a.extractLsb' (n * w) w) (b.extractLsb' (n * w) w)).setWidth 128) <<< (n * w)).setWidth 64
      = ((priv% X86.vlanesAux) w f a' b' n ||| ((f (a'.extractLsb' (n * w) w) (b'.extractLsb' (n * w) w)).setWidth 128) <<< (n * w)).setWidth 64
    rw [BitVec.setWidth_or, BitVec.setWidth_or, lanes2_low f ea eb h n]
    by_cases c : n * w < 64
    · rw [ext_same ea (h n c), ext_same eb (h n c)]
    · rw [shl_low_gone _ (by omega), shl_low_gone _ (by omega)]
theorem unp_low (w : Nat) (x y : BitVec 128) : ∀ n, n * w ≤ 64 → (priv% X86.vunpackAux) w 0 (numTop.Out x) (numTop.Out y) n = (priv% X86.vunpackAux) w 0 x y n
  | 0, _ => rfl
  | n + 1, h => by
    have h' : n * w + w ≤ 64 := by rw [Nat.succ_mul] at h; exact h
    show (priv% X86.vunpackAux) w 0 (numTop.Out x) (numTop.Out y) n ||| (((numTop.Out x).extractLsb' ((0 + n) * w) w).setWidth 128) <<< (2 * n * w) ||| (((numTop.Out y).extractLsb' ((0 + n) * w) w).setWidth 128) <<< ((2 * n + 1) * w)
      = (priv% X86.vunpackAux) w 0 x y n ||| ((x.extractLsb' ((0 + n) * w) w).setWidth 128) <<< (2 * n * w) ||| ((y.extractLsb' ((0 + n) * w) w).setWidth 128) <<< ((2 * n + 1) * w)
    rw [unp_low w x y n (by omega), out_ext x (by rw [Nat.zero_add]; omega), out_ext y (by rw [Nat.zero_add]; omega)]
theorem mm_unp (w : Nat) (x y : BitVec 128) (h : 128 / (2 * w) * w ≤ 64) : (X86.vunpack w false (numTop.Out x) (numTop.Out y)).setWidth 64 = (X86.vunpack w false x y).setWidth 64 :=
  congrArg (BitVec.setWidth 64) (by unfold X86.vunpack; simp only [Bool.false_eq_true, if_false]; exact unp_low w x y _ h)
theorem bits_low (g : Bool → Bool → Bool) {a a' b b' r r' : BitVec 128} (ea : a.setWidth 64 = a'.setWidth 64) (eb : b.setWidth 64 = b'.setWidth 64)
    (h : ∀ i, i < 64 → r.getLsbD i = g (a.getLsbD i) (b.getLsbD i)) (h' : ∀ i, i < 64 → r'.getLsbD i = g (a'.getLsbD i) (b'.getLsbD i)) : r.setWidth 64 = r'.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have ea := congrArg (fun z => z.getLsbD i) ea; have eb := congrArg (fun z => z.getLsbD i) eb
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at ea eb ⊢
  rw [h i hi, h' i hi, ea, eb]
theorem mm_xor (x y : BitVec 128) : (numTop.Out x ^^^ numTop.Out y).setWidth 64 = (x ^^^ y).setWidth 64 :=
  bits_low Bool.xor (out_low x (by decide)) (out_low y (by decide)) (fun i _ => BitVec.getLsbD_xor ..) (fun i _ => BitVec.getLsbD_xor ..)
theorem mm_and (x y : BitVec 128) : (numTop.Out x &&& numTop.Out y).setWidth 64 = (x &&& y).setWidth 64 :=
  bits_low Bool.and (out_low x (by decide)) (out_low y (by decide)) (fun i _ => BitVec.getLsbD_and ..) (fun i _ => BitVec.getLsbD_and ..)
theorem mm_or (x y : BitVec 128) : (numTop.Out x ||| numTop.Out y).setWidth 64 = (x ||| y).setWidth 64 :=
  bits_low Bool.or (out_low x (by decide)) (out_low y (by decide)) (fun i _ => BitVec.getLsbD_or ..) (fun i _ => BitVec.getLsbD_or ..)
theorem mm_andn (x y : BitVec 128) : (~~~(numTop.Out x) &&& numTop.Out y).setWidth 64 = (~~~x &&& y).setWidth 64 :=
  bits_low (fun p q => !p && q) (out_low x (by decide)) (out_low y (by decide))
    (fun i h => by rw [BitVec.getLsbD_and, BitVec.getLsbD_not]; simp [show i < 128 by omega]) (fun i h => by rw [BitVec.getLsbD_and, BitVec.getLsbD_not]; simp [show i < 128 by omega])
/-! the packs: only the last lane of each operand reads the top bit, and it lands where the caller does not look -/
theorem pk_low {n k l : Nat} (P Q : BitVec 128) (t t' u u' : BitVec n) (h : 32 ≤ k) (h2 : 32 ≤ l) :
    ((P ||| t.setWidth 128 <<< k) ||| (Q ||| u.setWidth 128 <<< l)).setWidth 32 = ((P ||| t'.setWidth 128 <<< k) ||| (Q ||| u'.setWidth 128 <<< l)).setWidth 32 := by
  simp only [BitVec.setWidth_or, shl_low_gone _ h, shl_low_gone _ h2]
theorem pk_high {n k l : Nat} (P Q : BitVec 128) (t t' u u' : BitVec n) (h : n + k ≤ 64) (h2 : 96 ≤ l) :
    (((P ||| t.setWidth 128 <<< k) ||| (Q ||| u.setWidth 128 <<< l)) >>> 64).setWidth 32 = (((P ||| t'.setWidth 128 <<< k) ||| (Q ||| u'.setWidth 128 <<< l)) >>> 64).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have a : ∀ t : BitVec n, t.getLsbD (64 + i - k) = false := fun t => BitVec.getLsbD_of_ge _ _ (by omega)
  have b : 64 + i < l := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, a, b, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
theorem pack_mm {r r' : BitVec 128} (h : r.setWidth 32 = r'.setWidth 32 ∧ (r >>> 64).setWidth 32 = (r' >>> 64).setWidth 32) :
    (r.setWidth 32).setWidth 64 ||| (((r >>> 64).setWidth 32).setWidth 64 <<< 32) = (r'.setWidth 32).setWidth 64 ||| (((r' >>> 64).setWidth 32).setWidth 64 <<< 32) := by rw [h.1, h.2]
theorem pack_gen {n : Nat} (F : BitVec 128 → Nat → Nat → BitVec 128) (N j : Nat) (last : ∀ z base, ∃ t : BitVec n, F z base N = F z base j ||| t.setWidth 128 <<< ((base + j) * n)) (same : ∀ z base, F (numTop.Out z) base j = F z base j)
    (h1 : 32 ≤ (0 + j) * n) (h2 : 96 ≤ (N + j) * n) (h3 : n + (0 + j) * n ≤ 64) (x y : BitVec 128) :
    (F (numTop.Out x) 0 N ||| F (numTop.Out y) N N).setWidth 32 = (F x 0 N ||| F y N N).setWidth 32 ∧ ((F (numTop.Out x) 0 N ||| F (numTop.Out y) N N) >>> 64).setWidth 32 = ((F x 0 N ||| F y N N) >>> 64).setWidth 32 := by
  obtain ⟨t, et⟩ := last (numTop.Out x) 0; obtain ⟨t', et'⟩ := last x 0
  obtain ⟨u, eu⟩ := last (numTop.Out y) N; obtain ⟨u', eu'⟩ := last y N
  rw [et, et', eu, eu', same, same]
  exact ⟨pk_low _ _ _ _ _ _ h1 (by omega), pk_high _ _ _ _ _ _ h3 h2⟩
theorem packus7 (z : BitVec 128) (base : Nat) : ∀ n, n ≤ 7 → (priv% X86.vpackusAux) (numTop.Out z) base n = (priv% X86.vpackusAux) z base n
  | 0, _ => rfl
  | n + 1, h => by
    have e : (numTop.Out z).extractLsb' (n * 16) 16 = z.extractLsb' (n * 16) 16 := out_ext z (by omega)
    show (priv% X86.vpackusAux) (numTop.Out z) base n ||| ((if ((numTop.Out z).extractLsb' (n * 16) 16).msb then (0 : BitVec 8) else if 255 < ((numTop.Out z).extractLsb' (n * 16) 16).toNat then 255 else ((numTop.Out z).extractLsb' (n * 16) 16).setWidth 8).setWidth 128) <<< ((base + n) * 8) = _
    rw [e, packus7 z base n (by omega)]; rfl
theorem packsswb7 (z : BitVec 128) (base : Nat) : ∀ n, n ≤ 7 → (priv% X86.vpacksswbAux) (numTop.Out z) base n = (priv% X86.vpacksswbAux) z base n
  | 0, _ => rfl
  | n + 1, h => by
    have e : (numTop.Out z).extractLsb' (n * 16) 16 = z.extractLsb' (n * 16) 16 := out_ext z (by omega)
    show (priv% X86.vpacksswbAux) (numTop.Out z) base n ||| ((ssatB ((numTop.Out z).extractLsb' (n * 16) 16)).setWidth 128) <<< ((base + n) * 8) = _
    rw [e, packsswb7 z base n (by omega)]; rfl
theorem packss3 (z : BitVec 128) (base : Nat) : ∀ n, n ≤ 3 → (priv% X86.vpackssAux) (numTop.Out z) base n = (priv% X86.vpackssAux) z base n
  | 0, _ => rfl
  | n + 1, h => by
    have e : (numTop.Out z).extractLsb' (n * 32) 32 = z.extractLsb' (n * 32) 32 := out_ext z (by omega)
    show (priv% X86.vpackssAux) (numTop.Out z) base n ||| ((ssatW ((numTop.Out z).extractLsb' (n * 32) 32)).setWidth 128) <<< ((base + n) * 16) = _
    rw [e, packss3 z base n (by omega)]; rfl
theorem mm_packus (x y : BitVec 128) : (X86.vpackus (numTop.Out x) (numTop.Out y)).setWidth 32 = (X86.vpackus x y).setWidth 32 ∧ (X86.vpackus (numTop.Out x) (numTop.Out y) >>> 64).setWidth 32 = (X86.vpackus x y >>> 64).setWidth 32 := by
  unfold X86.vpackus; exact pack_gen (n := 8) (priv% X86.vpackusAux) 8 7 (fun _ _ => ⟨_, rfl⟩) (fun z b => packus7 z b 7 (by decide)) (by decide) (by decide) (by decide) x y
theorem mm_packsswb (x y : BitVec 128) : (X86.vpacksswb (numTop.Out x) (numTop.Out y)).setWidth 32 = (X86.vpacksswb x y).setWidth 32 ∧ (X86.vpacksswb (numTop.Out x) (numTop.Out y) >>> 64).setWidth 32 = (X86.vpacksswb x y >>> 64).setWidth 32 := by
  unfold X86.vpacksswb; exact pack_gen (n := 8) (priv% X86.vpacksswbAux) 8 7 (fun _ _ => ⟨_, rfl⟩) (fun z b => packsswb7 z b 7 (by decide)) (by decide) (by decide) (by decide) x y
theorem mm_packss (x y : BitVec 128) : (X86.vpackss (numTop.Out x) (numTop.Out y)).setWidth 32 = (X86.vpackss x y).setWidth 32 ∧ (X86.vpackss (numTop.Out x) (numTop.Out y) >>> 64).setWidth 32 = (X86.vpackss x y >>> 64).setWidth 32 := by
  unfold X86.vpackss; exact pack_gen (n := 16) (priv% X86.vpackssAux) 4 3 (fun _ _ => ⟨_, rfl⟩) (fun z b => packss3 z b 3 (by decide)) (by decide) (by decide) (by decide) x y
end Moved.Static
open Moved.Static
macro "every2" : tactic => `(tactic| first
  | with_reducible rfl
  | with_reducible exact in_low _ (by decide) | with_reducible exact out_low _ (by decide) | with_reducible exact out_shl _ (by decide)
  | with_reducible exact or_gone _ _ (by decide)
  | with_reducible exact count_in _ _ | with_reducible exact count_out _ _ | with_reducible exact mshift_in _ _ | with_reducible exact mshift_out _ _
  | with_reducible exact in_mod _ (by decide) | with_reducible exact out_mod _ (by decide)
  | with_reducible exact in_ext _ (by decide) | with_reducible exact out_ext _ (by decide)
  | with_reducible exact evex128 _ _ _ | with_reducible exact evex256 _ _ _ | with_reducible exact write256 _ _ _
  | with_reducible exact write_out_w _ _ _ | with_reducible exact write_out_d _ _ _
  | with_reducible exact sub_one_in _ _ _ | with_reducible exact sub_one_out _ _ _ | with_reducible exact add_one_in _ _ _ | with_reducible exact add_one_out _ _ _
  | (cases_fin <;> with_reducible rfl)
  | omega)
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
/-- `every3` as the run had it that proved the four rows which name it: the later list gives up at another lemma first -/
macro "every3a" : tactic => `(tactic| first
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
macro "everyL" : tactic => `(tactic| first
  | (simp only [cvt_ite_in, cvt_ite_out, ss2sd_flags_in, ss2sd_flags_out, ss2sd_low_in, ss2sd_low_out, compress_in, compress_out, cmp_bit, out_beq, setd_msk, refuse_same]; done)
  | (rcases ‹ShiftAmt› with _ | _ <;> simp only [count_in, count_out]; done))
theorem rot_in (sz : Size) (c : BitVec 8) : Flags.rotMasked sz (numTop.In c) = Flags.rotMasked sz c := count_in sz c
theorem rot_out (sz : Size) (c : BitVec 8) : Flags.rotMasked sz (numTop.Out c) = Flags.rotMasked sz c := count_out sz c
/-- `haddw` reads the high half: the row holds at the kinds that the callers let through and not at every one. -/
theorem mmx_haddw : mmxApply .haddw 0 0 ≠ ((vbinApply .haddw (numTop.Out ((0 : BitVec 64).setWidth 128)) (numTop.Out ((0 : BitVec 64).setWidth 128))).setWidth 64) := by decide
open Lean Meta Elab in
/-- `cases_amt`: the two kinds of a count, one after the other -/
elab "cases_amt" : tactic => Tactic.liftMetaTactic fun g => g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isConstOf ``X86.ShiftAmt then
      return (← g.cases d.fvarId).toList.map (·.mvarId)
  throwError "no count here"
/-- the count of a shift: the immediate as it stands, CL by the count modulo 32 or 64 -/
macro "everyS" : tactic => `(tactic| (cases_amt <;> first | with_reducible rfl | (dsimp only; done) | (dsimp only; first | rw [rot_in] | rw [rot_out] | rw [count_in] | rw [count_out])))
/-! ### the rows at a known place -/
same_row 1611 out at 3 by every3
same_row 1627 out at 3 by every3
same_row 4931 in' at 2 by every
same_row 1973 in' at 3 by every3
same_row 1963 in' at 3 by every3
same_row 105 out at 1 by every3a
same_row 5745 out at 1 by every3a
same_row 1103 out at 2 by every3
same_row 1105 out at 2 by every3
same_row 1111 out at 2 by every3
same_row 1113 out at 2 by every3
same_row 6035 in' at 1 by every3
same_row 6035 out at 1 by every3
same_row 6039 in' at 1 by every3
same_row 6039 out at 1 by every3
same_row 1985 in' at 1 by every3
same_row 1985 out at 1 by every3
same_row 1991 in' at 1 by every3
same_row 1991 out at 1 by every3
same_row 2599 in' at 1 by every3
same_row 2599 out at 1 by every3
same_row 833 out at 1 by every2
same_row 1931 out at 1 by every3
same_row 3603 out at 1 by every2
same_row 3657 out at 1 by every2
same_row 3667 out at 1 by every2
same_row 3669 out at 1 by every2
same_row 4513 out at 1 by every2
same_row 4515 out at 1 by every2
same_row 1661 in' at 2 by every3
same_row 2577 out at 3 by every3
same_row 2579 in' at 2 by every3
same_row 4573 in' at 3 by every3
same_row 841 out at 1 by every3
same_row 845 out at 2 by every3
same_row 145 out at 2 by every3
same_row 149 out at 2 by every3
same_row 153 out at 2 by every3
same_row 157 out at 2 by every3
same_row 161 out at 2 by every3
same_row 165 out at 2 by every3
same_row 169 out at 2 by every3
same_row 4489 in' at 2 by every2
same_row 4489 out at 2 by every2
same_row 217 in' at 1 by every2
same_row 217 out at 1 by every2
same_row 219 in' at 1 by every2
same_row 219 out at 1 by every2
same_row 5909 in' at 2 by every3
same_row 5909 out at 2 by every3
same_row 1319 in' at 2 by every3
same_row 1319 out at 2 by every3
same_row 629 in' at 1 by every3
same_row 629 out at 1 by every3
same_row 631 in' at 1 by every2
same_row 631 out at 1 by every2
same_row 635 in' at 1 by every3
same_row 635 out at 1 by every3
same_row 637 in' at 1 by every2
same_row 637 out at 1 by every2
same_row 623 in' at 1 by every3
same_row 625 in' at 1 by every3
same_row 2479 in' at 1 by every
same_row 4757 in' at 1 by every
same_row 5967 in' at 2 by every
same_row 5969 in' at 2 by every
same_row 5971 out at 2 by every
same_row 5973 out at 2 by every
same_row 5849 in' at 1 by every
same_row 4861 in' at 2 by every
same_row 4863 in' at 2 by every
same_row 893 in' at 1 by every
same_row 1919 in' at 1 by every
same_row 5 in' at 2 by every
same_row 75 in' at 1 by every
same_row 3611 out at 1 by every
same_row 3613 out at 1 by every
same_row 3615 out at 1 by every
same_row 3617 out at 1 by every
same_row 3619 out at 1 by every
same_row 3621 out at 1 by every
same_row 3691 out at 1 by every
same_row 3693 out at 1 by every
same_row 3699 out at 1 by every
same_row 3701 out at 1 by every
same_row 3703 out at 1 by every
same_row 3705 out at 1 by every
same_row 3709 out at 1 by every
same_row 3713 out at 1 by every
same_row 3721 out at 1 by every
same_row 3725 out at 1 by every
same_row 3733 out at 1 by every
same_row 3741 out at 1 by every
same_row 3775 out at 2 by every
same_row 3777 out at 2 by every
same_row 3779 out at 2 by every
same_row 3781 out at 2 by every
same_row 3783 out at 2 by every
same_row 3785 out at 2 by every
same_row 3787 out at 2 by every
same_row 3789 out at 2 by every
same_row 3791 out at 2 by every
same_row 3793 out at 2 by every
same_row 3795 out at 2 by every
same_row 3797 out at 2 by every
same_row 3799 out at 2 by every
same_row 3801 out at 2 by every
same_row 5493 out at 1 by every
same_row 3393 out at 2 by every
same_row 3395 out at 2 by every
same_row 3399 out at 2 by every
same_row 3401 out at 2 by every
same_row 3267 out at 2 by every
same_row 3269 out at 2 by every
same_row 5691 in' at 2 by every
same_row 5695 in' at 2 by every
same_row 5711 in' at 1 by every
same_row 2629 in' at 1 by every
same_row 1713 in' at 1 by every
same_row 751 in' at 1 by every
same_row 2645 in' at 1 by every
same_row 5851 in' at 1 by every
same_row 5463 out at 2 by every
same_row 5465 out at 2 by every
same_row 5009 out at 1 by every
same_row 505 out at 1 by every
same_row 6023 in' at 1 by every3
same_row 6023 out at 1 by every3
same_row 6027 in' at 1 by every3
same_row 6027 out at 1 by every3
same_row 2689 in' at 1 by every3
same_row 2689 out at 1 by every3
same_row 1815 in' at 1 by every3
same_row 1441 in' at 4 by every3
same_row 1441 out at 4 by every3
same_row 1443 in' at 4 by every3
same_row 1443 out at 4 by every3
same_row 2731 in' at 2 by every
same_row 877 in' at 2 by every
same_row 1773 in' at 2 by every3a
same_row 4497 in' at 2 by every
same_row 1957 in' at 2 by every
same_row 1353 in' at 2 by every
same_row 5881 in' at 1 by every
same_row 5885 in' at 1 by every
same_row 5889 in' at 1 by every
same_row 1403 in' at 1 by every
same_row 1385 in' at 1 by every
same_row 1529 in' at 1 by every
same_row 1295 in' at 1 by every
same_row 5897 in' at 1 by every
same_row 1313 in' at 1 by every
same_row 4881 in' at 1 by every
same_row 4985 in' at 2 by every
same_row 771 in' at 1 by every3
same_row 791 in' at 1 by every
same_row 2611 in' at 2 by every3
same_row 895 out at 3 by every3
same_row 6031 in' at 2 by every3
same_row 6043 in' at 2 by every3
same_row 1399 in' at 1 by every3
same_row 1381 in' at 1 by every3
same_row 1525 in' at 1 by every3
same_row 1291 in' at 1 by every3
same_row 1437 in' at 2 by every3a
same_row 3391 in' at 1 by every
same_row 3391 out at 1 by every
same_row 3409 in' at 1 by every
same_row 3409 out at 1 by every
same_row 3413 in' at 1 by every
same_row 3413 out at 1 by every
same_row 5753 in' at 2 by every3
same_row 5753 out at 2 by every3
same_row 5955 in' at 1 by every3
same_row 5955 out at 1 by every3
same_row 3327 out at 1 by every2
same_row 2331 out at 1 by every2
same_row 5941 out at 1 by every2
same_row 997 out at 1 by every2
same_row 1009 out at 1 by every2
same_row 1021 out at 1 by every2
same_row 683 out at 1 by every2
same_row 687 out at 1 by every2
same_row 691 out at 1 by every2
same_row 21 out at 1 by every2
same_row 35 out at 1 by every2
same_row 47 out at 1 by every2
same_row 3643 out at 1 by every2
same_row 5803 out at 1 by every2
same_row 761 out at 1 by every2
same_row 6001 out at 1 by every2
same_row 6013 out at 1 by every2
same_row 809 out at 1 by every2
/-! ### the rows with a lemma of their own -/
same_if X86.mmxApply := fun k _ _ => k.mmxTaken = true
same_row 969 out if_called at whole by
  cases k
  case unpcklb => exact mm_unp 8 _ _ (by decide)
  case unpckhb => exact mm_unp 8 _ _ (by decide)
  case unpcklw => exact mm_unp 16 _ _ (by decide)
  case unpckhw => exact mm_unp 16 _ _ (by decide)
  case unpckld => exact mm_unp 32 _ _ (by decide)
  case unpckhd => exact mm_unp 32 _ _ (by decide)
  case packuswb => exact pack_mm (r := X86.vpackus _ _) (r' := X86.vpackus _ _) (mm_packus _ _)
  case packsswb => exact pack_mm (r := X86.vpacksswb _ _) (r' := X86.vpacksswb _ _) (mm_packsswb _ _)
  case packssdw => exact pack_mm (r := X86.vpackss _ _) (r' := X86.vpackss _ _) (mm_packss _ _)
  all_goals first
    | exact absurd cond (by decide)
    | with_reducible exact mm_xor _ _
    | exact lanes2_low _ (out_low _ (by decide)) (out_low _ (by decide)) (fun n h => by omega) _
    | exact congrArg (fun v => v.setWidth 64) (unp_low _ _ _ _ (by decide))
    | exact mm_xor _ _ | exact mm_andn _ _ | exact mm_and _ _ | exact mm_or _ _
    | skip
same_calls X86.mmxApply by first | assumption | simpa using h | simp_all
same_row 5695 out at 4 by exact pmovx_out256 _ _ _ _
same_row 3515 out at 3 by exact kshr_width _ _ _
same_row 3509 out at 3 by exact kshl_width _ _ _
same_row 3707 out at 3 by (refine ite_branch _ _ _ ?_; intro h; simp only [rndscale_elem _ _ _ _ h])
same_row 3719 out at 3 by (refine ite_branch _ _ _ ?_; intro h; simp only [rndscale_elem _ _ _ _ h])
same_row 3853 in' at 6 by (refine ite_else fun h => ?_; rw [ar3853 _ h])
same_row 3861 in' at 2 by exact ar3861 _
same_row 3863 in' at 1 by exact ar3863 _
same_row 1699 out at 5 by (refine ite_else fun h => ?_; rw [rcp_out _ h])
same_row 3923 out at 4 by (refine ite_else fun h => ?_; rw [rcp64_out _ h])
same_row 1699 in' at 1 by exact rcp_in _
same_row 1647 in' at 2 by exact root72 _
same_row 3871 in' at 2 by exact root158 _
same_row 4283 in' at 4 by (refine ite_else fun hn => ?_; refine ite_else fun hi => ?_; exact reduce_core _ _ _ _ hn hi)
same_row 1657 in' at 2 by exact bsqrt_ge _ _ _ (by omega) (by simp only [numNat.In]; omega)
same_row 1657 out at 2 by exact bsqrt_ge _ _ _ (by omega) (by simp only [numNat.Out]; omega)
same_row 2323 in' at 2 by exact low_zero _ _
same_row 2743 in' at 1 by exact sbox_any _ _ _
same_row 2743 out at 1 by exact sbox_any _ _ _
same_row 1433 out at 2 by exact eight_out _
same_row 2003 in' at 2 by exact hadd_more _ _ _
same_row 2523 in' at 2 by exact pd2ps_more _ _
same_row 2537 in' at 2 by exact sqrtpd_more _ _
same_row 2261 in' at 3 by exact cvt_more _ _ _
/-! ### the rows by a climb -/
macro "everyT" : tactic => `(tactic| first | (simp only [pmovx_out]; done) | (simp only [set_bit]; done) | everyL | everyS)
same_climb_lets "lab/same-lets.txt" 6 by everyT
same_every "lab/same-every.txt"
same_axioms
