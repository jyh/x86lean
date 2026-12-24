import Moved.Prove
/-! Row 477: `a - b` on naturals stops at 0, and no instruction reads it there: at each of the 146 places b ≤ a, under the `if`s on the way or under a condition on the arguments that every call keeps. -/
open X86 Moved.Static
set_option maxRecDepth 100000
set_option maxHeartbeats 200000

theorem bits_pos (sz : Size) : 1 ≤ sz.bits := by cases sz <;> decide
theorem clzN_le (v : Val) (n : Nat) : Value.clzN v n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Value.clzN]; split <;> omega
/-- What a subtraction asks, by what stands around it. -/
macro "le_here" : tactic => `(tactic| first
  | assumption | decide | omega | (split <;> decide) | exact bits_pos _
  | exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  | exact Nat.le_of_lt (Nat.mod_lt _ (by first | decide | omega | exact bits_pos _))
  | exact Nat.one_le_two_pow
  | (rw [Nat.one_shiftLeft]; exact Nat.one_le_two_pow))
same_many "lab/same-sub-easy.txt" by first
  | exact sub_in _ _ (by le_here) | exact sub_out _ _ (by le_here)
  | exact sub_in _ _ (by first | (cases sz <;> decide) | (cases k <;> decide) | (cases dbl <;> decide) | (cases w <;> decide))
  | exact sub_out _ _ (by first | (cases sz <;> decide) | (cases k <;> decide) | (cases dbl <;> decide) | (cases w <;> decide))

/-! ## the shifts and rotates: the count that the caller gives -/
same_if X86.Flags.dshiftFlags := fun _ sz _ _ n _ _ _ => 1 ≤ n ∧ n ≤ sz.bits
same_if X86.Flags.dshiftRes := fun _ sz _ _ n => n ≤ sz.bits
same_if X86.Flags.rotFlags := fun _ sz _ _ _ t _ _ => t ≤ sz.bits
same_if X86.Flags.rotResult := fun _ sz _ _ t => t ≤ sz.bits
same_if X86.Flags.shiftFlags := fun _ _ _ _ n _ _ _ _ => 1 ≤ n
same_if X86.Value.bitScanReverse := fun sz v => Value.clz sz v < sz.bits
same_le 237 if_called := cond.2
same_le 241 if_called := cond.1
same_le 283 if_called := cond
same_le 285 if_called := cond
same_le 567 if_called := cond
same_le 581 if_called := cond
same_le 583 if_called := cond
same_le 591 if_called := Nat.le_succ_of_le cond
same_le 593 if_called := cond
same_le 597 if_called := Nat.le_succ_of_le cond
same_le 609 if_called := cond
same_le 615 if_called := cond
same_le 451 if_called := by omega
/-! A fold over 0 .. n-1: the step is asked there alone. -/
same_le 539 := by omega
same_le 541 := by omega
same_le 4435 := by omega
same_le 4463 := by omega

/-! ## the approximations -/
theorem bexp_lt (x : Nat) : Bound.bexp x < 256 := Nat.mod_lt _ (by decide)
theorem bexp64_lt (x : Nat) : Bound14.bexp64 x < 2048 := Nat.mod_lt _ (by decide)
theorem mant_lt (x : Nat) : Bound.mant x < 16777216 := by
  have : Bound.frac x < 8388608 := Nat.mod_lt _ (by decide)
  unfold Bound.mant; omega
theorem mant_pos (x : Nat) : 0 < Bound.mant x := by unfold Bound.mant; omega
theorem mant64_lt (x : Nat) : Bound14.mant64 x < 9007199254740992 := by
  have : Bound14.frac64 x < 4503599627370496 := Nat.mod_lt _ (by decide)
  unfold Bound14.mant64; omega
theorem mant64_pos (x : Nat) : 0 < Bound14.mant64 x := by unfold Bound14.mant64; omega
/-- A root is at least r when r² is not above the radicand. -/
theorem root_le (n r : Nat) (h : r * r ≤ n) : r ≤ Bound.bsqrt n := by
  have a := (Bound.bsqrt_spec n).2
  apply Decidable.byContradiction
  intro c
  have b : (Bound.bsqrt n + 1) * (Bound.bsqrt n + 1) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
  omega
theorem q0_le (x : Nat) : 8388608 ≤ Bound.rsqrtQ0 x := by
  have m := mant_lt x; have p := mant_pos x
  refine root_le _ _ ((Nat.le_div_iff_mul_le (by unfold Bound.rsqrtM2; split <;> omega)).2 ?_)
  unfold Bound.rsqrtM2; split <;> omega
theorem q064_le (x : Nat) : 4503599627370496 ≤ Bound14.rsqrtQ0_64 x := by
  have m := mant64_lt x; have p := mant64_pos x
  refine root_le _ _ ((Nat.le_div_iff_mul_le (by unfold Bound14.rsqrtM2_64; split <;> omega)).2 ?_)
  unfold Bound14.rsqrtM2_64; split <;> omega
same_le 1617 := by have := bexp_lt x; omega
same_le 1623 := q0_le _
same_le 1633 := by have := bexp_lt x; omega
same_le 1703 := (Nat.le_div_iff_mul_le (mant_pos _)).2 (by have := mant_lt x; omega)
same_le 3843 := by have := bexp64_lt x; omega
same_le 3849 := q064_le _
same_le 3857 := by have := bexp64_lt x; omega
same_if X86.Bound14.rcp14Canon64 := fun x => Bound14.bexp64 x ≤ 2045
same_le 3913 if_called := by omega
same_le 3919 if_called := by omega
same_le 3927 := (Nat.le_div_iff_mul_le (mant64_pos _)).2 (by have := mant64_lt x; omega)

/-! ## the soft float: a format has an exponent and at least 12 bits of fraction, and an integer has a bit -/
abbrev Ok (f : SoftFloat.Fmt) : Prop := 1 ≤ f.ew ∧ 12 ≤ f.mw
theorem Ok.mw {f : SoftFloat.Fmt} (h : Ok f) : 1 ≤ f.mw := Nat.le_trans (by decide) h.2
same_if X86.SoftFloat.bias := fun f => Ok f
same_if X86.SoftFloat.Fmt.isSNaN := fun f _ => Ok f
same_if X86.SoftFloat.fdiv := fun f _ _ _ => Ok f
same_if X86.SoftFloat.fmul := fun f _ _ _ => Ok f
same_if X86.SoftFloat.faddsub := fun f _ _ _ _ => Ok f
same_if X86.SoftFloat.fsqrt := fun f _ _ => Ok f
same_if X86.SoftFloat.ffma := fun f _ _ _ _ _ _ => Ok f
same_if X86.SoftFloat.roundPack := fun f _ _ _ _ => Ok f
same_if X86.SoftFloat.truncFlags := fun f w _ => Ok f ∧ 1 ≤ w
same_if X86.SoftFloat.truncToInt := fun f w _ => Ok f ∧ 1 ≤ w
same_if X86.SoftFloat.cvtToInt := fun f w _ _ => Ok f ∧ 1 ≤ w
same_if X86.floorExp := fun f _ => Ok f
same_if X86.SoftFloat.toBinary64 := fun _ m _ => Value.clzN m 32 < 32
same_le 2013 if_called := cond.mw
same_le 2115 if_called := cond.1
same_le 2137 if_called := cond.mw
same_le 2149 if_called := cond.mw
same_le 2175 if_called := cond.mw
same_le 2547 if_called := cond.mw
same_le 4767 if_called := cond.mw
same_le 2313 if_called := by omega
same_le 2339 if_called := cond.1.1
same_le 2349 if_called := cond.2
same_le 2355 := Nat.one_le_two_pow
same_le 2381 if_called := cond.1.1
same_le 2391 if_called := cond.2
same_le 2397 := Nat.one_le_two_pow
same_le 2415 if_called := cond.2
same_le 2421 := Nat.one_le_two_pow
same_le 2437 if_called := cond.2
same_le 2443 if_called := cond.2
theorem top_pos {f : SoftFloat.Fmt} (h : Ok f) : 1 ≤ (2 ^ f.ew - 1) * 2 ^ f.mw := by
  have a : 2 ^ 1 ≤ 2 ^ f.ew := Nat.pow_le_pow_right (by decide) h.1
  exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
same_le 2087 if_called := top_pos cond
theorem near {e b m : Nat} (h : ¬e ≥ b + 12) (k : 12 ≤ m) : e - b ≤ m := by omega
same_le 4247 if_called := near (by assumption) cond.2

/-! ## rounding in a lane -/
theorem in_lane {z : Bool} {e b m : Nat} (h : ¬(z || decide (e ≥ b + m)) = true) : e - b ≤ m := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h; omega
theorem one_left {z : Bool} {e b m : Nat} (h : ¬(z || decide (e ≥ b + m)) = true) (k : ¬e < b) : 1 ≤ m - (e - b) := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h; omega
theorem mant_pos' (dbl : Bool) : 1 ≤ (if dbl then 52 else 23 : Nat) := by cases dbl <;> decide
same_le 1843 := mant_pos' dbl
same_le 1877 := in_lane (by assumption)
same_le 1885 := Nat.mod_le _ _
same_le 1891 := one_left (by assumption) (by assumption)
same_if X86.rndscaleLane := fun _ M _ _ => M ≤ 127
same_if X86.reduceLane := fun _ M _ _ => M ≤ 127
same_le 4329 if_called := Nat.le_trans cond (by cases dbl <;> decide)
same_le 4335 := mant_pos' dbl
same_le 4371 := in_lane (by assumption)
same_le 4379 := Nat.mod_le _ _
same_le 4385 := one_left (by assumption) (by assumption)
same_le 3985 := mant_pos' dbl
same_le 4137 := mant_pos' dbl
theorem log2_le {n m : Nat} (h : n < 2 ^ m) : n.log2 ≤ m := by
  by_cases e : n = 0
  · subst e; exact Nat.zero_le _
  · exact Nat.le_of_lt ((Nat.log2_lt e).2 h)
same_le 4037 := log2_le (Nat.mod_lt _ (Nat.two_pow_pos _))
theorem half_le {a m : Nat} (h : 1 ≤ m) : a % 2 ^ m / 2 ^ (m - 1) ≤ 1 := by
  have e : 2 ^ m = 2 ^ (m - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  have b := Nat.mod_lt a (Nat.two_pow_pos m)
  have c : a % 2 ^ m / 2 ^ (m - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
  omega
theorem down_le {b0 b1 c dbl : Bool} {a : Nat} :
    (if b1 = true then (if b0 = true then a % 2 ^ (if dbl then 52 else 23) / 2 ^ ((if dbl then 52 else 23) - 1) else 1) else if c = true then 1 else 0) ≤ (if dbl then 1023 else 127 : Nat) := by
  have h := half_le (a := a) (mant_pos' dbl)
  have k : (1 : Nat) ≤ (if dbl then 1023 else 127) := by cases dbl <;> decide
  repeat' split
  all_goals omega
same_le 4067 := down_le
same_le 4177 := Nat.log2_self_le (by intro e; simp_all)
theorem gap (up down B : Nat) (h : up ≤ B) (k : down ≤ B) : (if up < down then down - up else up - down) ≤ B := by split <;> omega
/-- The distance of an exponent from its bias, that GETEXP takes the logarithm of: under 2^11 for a double and under 2^8 for a single. -/
theorem gap_log (dbl : Bool) (v f' : Nat) :
    let m := if dbl then 52 else 23
    let bias := if dbl then 1023 else 127
    let emax := if dbl then 2047 else 255
    let e := v / 2 ^ m % (emax + 1)
    let f := f' % 2 ^ m
    let up := if e == 0 then Nat.log2 f + 1 else e + m
    let down := bias + m
    (if up < down then down - up else up - down).log2 ≤ m := by
  intro m bias emax e f up down
  have l : Nat.log2 f ≤ m := log2_le (Nat.mod_lt _ (Nat.two_pow_pos _))
  have r : e < emax + 1 := Nat.mod_lt _ (by omega)
  refine log2_le ?_
  have q : bias ≤ emax := by cases dbl <;> decide
  have u : up ≤ emax + m + 1 := by simp only [up]; split <;> omega
  refine Nat.lt_of_le_of_lt (gap up down (emax + m + 1) u (by simp only [down]; omega)) ?_
  cases dbl <;> decide
same_le 4181 := gap_log dbl _ _

/-! ## the lanes: a width that the caller gives -/
same_if X86.vblendvAux := fun w _ _ _ _ => 1 ≤ w
theorem pos_lane {i w : Nat} (h : 1 ≤ w) : 1 ≤ (i + 1) * w := Nat.mul_pos (by omega) h
same_le 1727 if_called := pos_lane cond
same_if X86.elemMask := fun w _ _ => w ≤ 512
same_le 3309 if_called := cond
same_if X86.cmpPredHolds := fun _ _ w _ _ => 1 ≤ w
same_le 3503 if_called := cond
same_le 3389 := bits_pos _
same_le 3443 := mant_pos' dbl
same_if X86.dnLane := fun _ _ t _ => 1 ≤ t
same_le 4543 if_called := cond
same_le 4549 if_called := cond
same_le 4555 if_called := cond
same_le 4559 := Nat.one_le_two_pow
same_le 4565 if_called := cond
same_le 4575 := Nat.one_le_two_pow
theorem last_bit {w j : Nat} (h : 1 ≤ w) : 1 ≤ w * j + w := by omega
same_le 5981 := last_bit (by cases dataQ <;> decide)

/-! ## every call keeps the condition -/
macro "keeps" : tactic => `(tactic| first | assumption | decide | omega | exact bits_pos _ | (split <;> decide))
/-! The count of a shift or a rotate. -/
theorem reduced_le (k : RotKind) (sz : Size) (n : Nat) : Flags.rotReduced k sz n ≤ sz.bits := by
  have b := bits_pos sz
  cases k <;> first | exact Nat.le_of_lt (Nat.mod_lt _ b) | exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
same_calls X86.Flags.rotFlags by exact reduced_le _ _ _
same_calls X86.Flags.rotResult by exact reduced_le _ _ _
same_calls X86.Flags.dshiftFlags by exact ⟨Nat.pos_of_ne_zero (by assumption), Nat.le_of_not_lt (by assumption)⟩
same_calls X86.Flags.dshiftRes by exact Nat.le_of_not_lt (by assumption)
same_calls X86.Flags.shiftFlags by exact Nat.pos_of_ne_zero (by assumption)
/-! The top bit of a value that is not 0. -/
theorem clzN_lt (t : Val) (n : Nat) (h : ∃ i, i < n ∧ t.getLsbD i = true) : Value.clzN t n < n := by
  induction n with
  | zero => obtain ⟨i, h, _⟩ := h; omega
  | succ n ih =>
    rw [Value.clzN]
    split
    · omega
    · next c =>
      obtain ⟨i, h, k⟩ := h
      have : i ≠ n := by intro e; subst e; exact c k
      have := ih ⟨i, by omega, k⟩
      omega
theorem some_bit {w : Nat} (t : BitVec w) (h : t ≠ 0) : ∃ i, i < w ∧ t.getLsbD i = true := by
  apply Decidable.byContradiction
  intro c
  refine h (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  rw [show (0 : BitVec w) = 0#w from rfl, BitVec.getLsbD_zero]
  cases e : t.getLsbD i with
  | false => rfl
  | true => exact absurd ⟨i, hi, e⟩ c
theorem scan_lt (sz : Size) (v : Val) (h : ¬Value.isZero sz v = true) : Value.clz sz v < sz.bits := by
  obtain ⟨i, hi, k⟩ := some_bit (Value.trunc sz v) (by intro e; exact h (by unfold Value.isZero; rw [e]; rfl))
  refine clzN_lt _ _ ⟨i, ?_, k⟩
  apply Decidable.byContradiction
  intro c
  rw [Value.trunc_getLsbD_high sz v i (Nat.le_of_not_lt c)] at k
  cases k
same_calls X86.Value.bitScanReverse by exact scan_lt _ _ (by assumption)
/-! The approximations. -/
same_calls X86.Bound14.rcp14Canon64 by omega
/-! The soft float: every format is one of two. -/
same_if X86.SoftFloat.sig := fun f _ => Ok f
same_if X86.SoftFloat.i2f := fun f _ _ _ => Ok f
same_if X86.SoftFloat.preFlags := fun f _ _ _ => Ok f
same_if X86.cmpLane := fun f _ _ _ _ => Ok f
same_if X86.varithCall := fun _ f _ _ _ => Ok f
macro "okf" : tactic => `(tactic| first | assumption | decide | exact And.left (by assumption) | (split <;> decide) | (exact ⟨by assumption, by keeps⟩) | (refine ⟨?_, ?_⟩ <;> first | decide | (split <;> decide) | keeps))
same_calls X86.SoftFloat.bias by okf
same_calls X86.SoftFloat.Fmt.isSNaN by okf
same_calls X86.SoftFloat.sig by okf
same_calls X86.SoftFloat.i2f by okf
same_calls X86.SoftFloat.preFlags by okf
same_calls X86.cmpLane by okf
same_calls X86.varithCall by okf
same_calls X86.SoftFloat.fdiv by okf
same_calls X86.SoftFloat.fmul by okf
same_calls X86.SoftFloat.faddsub by okf
same_calls X86.SoftFloat.fsqrt by okf
same_calls X86.SoftFloat.ffma by okf
same_calls X86.SoftFloat.roundPack by okf
same_calls X86.SoftFloat.truncFlags by okf
same_calls X86.SoftFloat.truncToInt by okf
same_calls X86.SoftFloat.cvtToInt by okf
same_calls X86.floorExp by okf
/-! A denormal that is not 0 has a bit under 23; a normal one has the bit 23 that is set for it. -/
theorem mant_high : ∀ i, i < 64 → 32 ≤ i → ((1 <<< SoftFloat.binary32.mw) - 1 : BitVec 64).getLsbD i = false := by decide +kernel
theorem den_bit (x e : BitVec 64) (h : ¬(e == 0 && SoftFloat.binary32.mant x == 0) = true) (k : (e == 0) = true) :
    Value.clzN (SoftFloat.binary32.mant x) 32 < 32 := by
  rw [k, Bool.true_and] at h
  obtain ⟨i, hi, b⟩ := some_bit (SoftFloat.binary32.mant x) (fun c => h (beq_iff_eq.2 c))
  refine clzN_lt _ _ ⟨i, ?_, b⟩
  apply Decidable.byContradiction
  intro c
  unfold SoftFloat.Fmt.mant at b
  rw [BitVec.getLsbD_and, mant_high i hi (Nat.le_of_not_lt c), Bool.and_false] at b
  cases b
theorem or_bit (m c : BitVec 64) (h : c.getLsbD 23 = true) : Value.clzN (m ||| c) 32 < 32 :=
  clzN_lt _ _ ⟨23, by decide, by rw [BitVec.getLsbD_or, h, Bool.or_true]⟩
same_calls X86.SoftFloat.toBinary64 by first | ((with_reducible refine or_bit _ _ ?_); decide +kernel) | exact den_bit _ _ (by assumption) (by assumption)
/-! The lanes. -/
theorem imm_high (i : BitVec 8) : i.toNat / 16 ≤ 127 := by have := i.isLt; omega
same_calls X86.rndscaleLane by first | assumption | exact imm_high _
same_calls X86.reduceLane by first | assumption | exact imm_high _
same_calls X86.vblendvAux by first | keeps | (cases k <;> decide)
same_if X86.maskSelect := fun w _ _ _ _ _ => w ≤ 512
same_if X86.EvexOp.maskAlign := fun w _ _ => w ≤ 512
theorem bits_512 (sz : Size) : sz.bits ≤ 512 := by cases sz <;> decide
/-- An element under a mask is no wider than the register, over the whole table of the forms. -/
def okW (x : EvexElem) : Bool := match x.mask with | some w => decide (w ≤ 512) | none => true
theorem ok1 (k : VBinKind) : okW k.evexElem = true := by cases k <;> rfl
theorem ok2 (k : EvexMovKind) : okW k.evexElem = true := by cases k <;> rfl
theorem ok3 (k : EvexLogicKind) : okW k.evexElem = true := by cases k <;> rfl
theorem ok4 (k : EvexLane1) : okW k.evexElem = true := by cases k <;> first | rfl | (rename_i a _; cases a <;> rfl) | (rename_i a; cases a <;> rfl)
theorem ok5 (k : EvexLane2) : okW k.evexElem = true := by cases k <;> first | rfl | (rename_i a; cases a <;> rfl)
theorem ok6 (k : CvtKind) : okW k.evexElem = true := by cases k <;> rfl
theorem ok7 (k : EvexBlk128) : okW k.evexElem = true := by cases k <;> rfl
theorem ok8 (k : EvexBlk256) : okW k.evexElem = true := by cases k <;> rfl
theorem ok9 (k : EvexShuf128) : okW k.evexElem = true := by cases k <;> rfl
theorem ok10 (k : EvexPerm2) : okW k.evexElem = true := by cases k <;> rfl
theorem ok11 (k : EvexTernKind) : okW k.evexElem = true := by cases k <;> rfl
theorem ok12 (k : EvexShd) : okW k.evexElem = true := by cases k <;> first | rfl | (rename_i a; cases a <;> rfl)
theorem ok13 (w : VShiftW) : okW (EvexElem.shiftImm w) = true := by cases w <;> rfl
theorem ok14 (w : VShiftW) : okW (EvexElem.shiftCnt w) = true := by cases w <;> rfl
theorem ok15 (b : Bool) (z : Size) : okW (EvexElem.bcastReg b z) = true := by cases b <;> cases z <;> rfl
theorem ok16 (b : Bool) : okW (EvexElem.fv (if b = true then 64 else 32)) = true := by cases b <;> rfl
theorem ok17 (k : EvexPermV) : okW (EvexElem.fv k.width) = true := by cases k <;> rfl
theorem ok18 (k : EvexRot) : okW (EvexElem.fv k.width) = true := by cases k <;> rfl
theorem ok_elem (e : EvexOp) : okW e.elem = true := by
  cases e <;> first
    | rfl
    | exact ok1 _
    | exact ok2 _
    | exact ok3 _
    | exact ok4 _
    | exact ok5 _
    | exact ok6 _
    | exact ok7 _
    | exact ok8 _
    | exact ok9 _
    | exact ok10 _
    | exact ok11 _
    | exact ok12 _
    | exact ok13 _
    | exact ok14 _
    | exact ok15 _ _
    | exact ok16 _
    | exact ok17 _
    | exact ok18 _
    | (rename_i k _ _ _ _; cases k <;> rfl)
    | (rename_i k _ _ _; cases k <;> rfl)
theorem elem_w (e : EvexOp) (w : Nat) (h : e.elem.mask = some w) : w ≤ 512 := by
  have a := ok_elem e
  unfold okW at a
  rw [h] at a
  simpa using a
same_calls X86.elemMask by first | keeps | exact bits_512 _
same_calls X86.maskSelect by first | (apply elem_w; assumption) | keeps | exact bits_512 _
same_calls X86.EvexOp.maskAlign by first | (apply elem_w; assumption) | keeps | exact bits_512 _
same_calls X86.cmpPredHolds by keeps
same_if X86.vpmovdnAux := fun _ _ t _ _ => 1 ≤ t
same_calls X86.dnLane by keeps
same_calls X86.vpmovdnAux by first | keeps | (cases k <;> decide)

same_conditions
same_axioms
same_every "lab/same-sub.txt"
