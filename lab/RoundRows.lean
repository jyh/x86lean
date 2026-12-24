import RoundPack
/-! Row 504 (a), its second half: what the 14 rows of rule STICKY (D741, D742) want of `fdiv`, `faddsub` and `ffma`, from the four theorems of `RoundPack`.
Each `…Tail` is the model's last arm with the numbers that move as arguments; `SameRound.lean` holds it to the model. A lab file, never merged. -/
open X86 X86.SoftFloat
namespace D742

/-! ## what `sig` gives of an operand that is not zero -/
theorem mask_toNat (x : BitVec 64) (k : Nat) : (x &&& (((1 : BitVec 64) <<< k) - 1)).toNat = x.toNat % 2 ^ k := by
  have o : (1 : BitVec 64).toNat = 1 := rfl
  have a := BitVec.toNat_sub ((1 : BitVec 64) <<< k) 1
  rw [BitVec.toNat_shiftLeft, o, Nat.shiftLeft_eq, Nat.one_mul] at a
  rw [BitVec.toNat_and]
  rcases Nat.lt_or_ge k 64 with h | h
  · have p : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
    have q := Nat.two_pow_pos k
    rw [Nat.mod_eq_of_lt p] at a
    have b : (2 ^ 64 - 1 + 2 ^ k) % 2 ^ 64 = 2 ^ k - 1 := by omega
    rw [a.trans b, Nat.and_two_pow_sub_one_eq_mod]
  · rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)] at a
    have b : (2 ^ 64 - 1 + 0) % 2 ^ 64 = 2 ^ 64 - 1 := by omega
    rw [a.trans b, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))).symm
theorem mant_nat (f : Fmt) (x : BitVec 64) : (f.mant x).toNat = x.toNat % 2 ^ f.mw := mask_toNat x f.mw
theorem expo_nat (f : Fmt) (x : BitVec 64) : (f.expo x).toNat = x.toNat / 2 ^ f.mw % 2 ^ f.ew := by
  have a := mask_toNat (x >>> f.mw) f.ew
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at a
  exact a
theorem mag_nat (f : Fmt) (x : BitVec 64) : (f.mag x).toNat = x.toNat % 2 ^ (f.ew + f.mw) := mask_toNat x (f.ew + f.mw)
theorem not_zero (f : Fmt) (x : BitVec 64) (h : ¬ f.isZero x = true) : x.toNat % 2 ^ (f.ew + f.mw) ≠ 0 := by
  intro e
  have m : f.mag x = 0 := BitVec.eq_of_toNat_eq ((mag_nat f x).trans e)
  exact h (beq_iff_eq.2 m)

/-- A significand and its exponent: a normal number, or a denormal one at the bottom of the range. -/
abbrev Kept (f : Fmt) (m : Nat) (e : Int) : Prop := 2 ^ f.mw ≤ m ∨ (m < 2 ^ f.mw ∧ e = (1 : Int) - bias f - f.mw)
abbrev Good (f : Fmt) (m : Nat) (e : Int) : Prop := 0 < m ∧ m < 2 ^ (f.mw + 1) ∧ Kept f m e ∧ (1 : Int) - bias f - f.mw ≤ e
theorem sig_good (f : Fmt) (x : BitVec 64) (h : ¬ f.isZero x = true) : Good f (sig f x).1 (sig f x).2 := by
  have z := not_zero f x h
  have l : x.toNat % 2 ^ f.mw < 2 ^ f.mw := Nat.mod_lt _ (Nat.two_pow_pos _)
  have p : 2 ^ (f.mw + 1) = 2 * 2 ^ f.mw := by rw [Nat.pow_succ]; omega
  rw [Nat.add_comm f.ew, Nat.pow_add, Nat.mod_mul] at z
  by_cases c : (f.expo x).toNat = 0
  · have s : sig f x = ((f.mant x).toNat, (1 : Int) - bias f - f.mw) := if_pos (beq_iff_eq.2 c)
    rw [← expo_nat f x, c, Nat.mul_zero, Nat.add_zero] at z
    rw [s, mant_nat]
    exact ⟨by dsimp only; omega, by dsimp only; omega, Or.inr ⟨l, rfl⟩, Int.le_refl _⟩
  · have s : sig f x = ((f.mant x).toNat + 2 ^ f.mw, ((f.expo x).toNat : Int) - bias f - f.mw) := if_neg (fun t => c (beq_iff_eq.1 t))
    rw [s, mant_nat]
    exact ⟨by dsimp only; omega, by dsimp only; omega, Or.inl (by dsimp only; omega), by dsimp only; omega⟩

/-! ## the last step of the three: the sum, its sign, the rounding -/
def andDe (de : BitVec 32) (p : BitVec 64 × BitVec 32) : BitVec 64 × BitVec 32 := let (r, fl) := p; (r, fl ||| de)
def total (sa sb : Bool) (x y : Nat) : Int := (if sa then -(x : Int) else x) + (if sb then -(y : Int) else y)
def out3 (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) (x y : Nat) (e : Int) : BitVec 64 × BitVec 32 :=
  if total sa sb x y == 0 then (z, de) else andDe de (roundPack f rc (total sa sb x y < 0) (total sa sb x y).natAbs e)
theorem total_big {x y : Nat} (h : y < x) (sa sb : Bool) :
    total sa sb x y ≠ 0 ∧ decide (total sa sb x y < 0) = sa ∧ (total sa sb x y).natAbs = if sa = sb then x + y else x - y := by
  cases sa <;> cases sb
  · show (x : Int) + y ≠ 0 ∧ decide ((x : Int) + y < 0) = false ∧ ((x : Int) + y).natAbs = x + y
    exact ⟨by omega, decide_eq_false (by omega), by omega⟩
  · show (x : Int) + -(y : Int) ≠ 0 ∧ decide ((x : Int) + -(y : Int) < 0) = false ∧ ((x : Int) + -(y : Int)).natAbs = x - y
    exact ⟨by omega, decide_eq_false (by omega), by omega⟩
  · show -(x : Int) + y ≠ 0 ∧ decide (-(x : Int) + y < 0) = true ∧ (-(x : Int) + y).natAbs = x - y
    exact ⟨by omega, decide_eq_true (by omega), by omega⟩
  · show -(x : Int) + -(y : Int) ≠ 0 ∧ decide (-(x : Int) + -(y : Int) < 0) = true ∧ (-(x : Int) + -(y : Int)).natAbs = x + y
    exact ⟨by omega, decide_eq_true (by omega), by omega⟩
theorem out_big (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) {x y : Nat} (e : Int) (h : y < x) :
    out3 f rc sa sb z de x y e = andDe de (roundPack f rc sa (if sa = sb then x + y else x - y) e) := by
  obtain ⟨a, b, c⟩ := total_big h sa sb
  unfold out3
  rw [if_neg (show ¬ (total sa sb x y == 0) = true from fun t => a (beq_iff_eq.1 t)), b, c]
theorem out_comm (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) (x y : Nat) (e : Int) :
    out3 f rc sa sb z de x y e = out3 f rc sb sa z de y x e := by
  have h : total sa sb x y = total sb sa y x := Int.add_comm _ _
  unfold out3; rw [h]

/-! ## a term far below the larger one: any such term, one unit three places below, or two of them round the same -/
theorem rp (f : Fmt) (rc : Nat) (neg : Bool) {m m' : Nat} {e e' : Int} (h : m = m') (k : e = e') : roundPack f rc neg m e = roundPack f rc neg m' e' := by rw [h, k]
theorem le_log2 {k m : Nat} (h : 2 ^ k ≤ m) : k ≤ Nat.log2 m := (Nat.le_log2 (by have := Nat.two_pow_pos k; omega)).2 h
theorem up_exact (f : Fmt) (rc : Nat) (neg : Bool) {A Y t : Nat} (E : Int) (K : Kept f A E) (h0 : 0 < Y) (h1 : Y < 2 ^ t) :
    roundPack f rc neg (A * 2 ^ (t + 2) + Y) (E - ((t + 2 : Nat) : Int)) = roundPack f rc neg (A * 2 ^ 3 + 1) (E - 3) := by
  have p : 2 ^ (f.mw + 1) = 2 * 2 ^ f.mw := by rw [Nat.pow_succ]; omega
  have w : A * 2 ^ (t + 2) = 4 * A * 2 ^ t := by rw [Nat.add_comm t 2, Nat.pow_add, ← Nat.mul_assoc]; congr 1; omega
  have c : f.mw + 1 ≤ Nat.log2 (4 * A) ∨ E - 2 < -(bias f : Int) - f.mw ∨ (E - 2 = -(bias f : Int) - f.mw ∧ 4 * A + 1 < 2 ^ (f.mw + 1)) := by
    rcases K with k | ⟨_, k⟩
    · exact Or.inl (le_log2 (by omega))
    · exact Or.inr (Or.inl (by omega))
  exact (rp f rc neg (by rw [w]) (by omega)).trans ((roundPack_sticky f rc neg (m := 4 * A) (d := Y) (j := t) (E - 2) h0 h1 c).trans (rp f rc neg (by omega) (by omega)))
theorem down_exact (f : Fmt) (rc : Nat) (neg : Bool) {A Y t : Nat} (E : Int) (hA : 0 < A) (K : Kept f A E) (h0 : 0 < Y) (h1 : Y < 2 ^ t) :
    roundPack f rc neg (A * 2 ^ (t + 2) - Y) (E - ((t + 2 : Nat) : Int)) = roundPack f rc neg (A * 2 ^ 3 - 1) (E - 3) := by
  have p : 2 ^ (f.mw + 1) = 2 * 2 ^ f.mw := by rw [Nat.pow_succ]; omega
  have o := Nat.two_pow_pos f.mw
  have w : A * 2 ^ (t + 2) = (4 * A - 1) * 2 ^ t + 2 ^ t := by
    rw [← Nat.succ_mul, Nat.add_comm t 2, Nat.pow_add, ← Nat.mul_assoc]; congr 1; omega
  have c : f.mw + 1 ≤ Nat.log2 (4 * A - 1) ∨ E - 2 < -(bias f : Int) - f.mw ∨ (E - 2 = -(bias f : Int) - f.mw ∧ 4 * A - 1 + 1 < 2 ^ (f.mw + 1)) := by
    rcases K with k | ⟨_, k⟩
    · exact Or.inl (le_log2 (by omega))
    · exact Or.inr (Or.inl (by omega))
  exact (rp f rc neg (by rw [w]; omega) (by omega)).trans
    ((roundPack_sticky f rc neg (m := 4 * A - 1) (d := 2 ^ t - Y) (j := t) (E - 2) (by omega) (by omega) c).trans (rp f rc neg (by omega) (by omega)))
theorem up_unit (f : Fmt) (rc : Nat) (neg : Bool) {A : Nat} (E : Int) (K : Kept f A E) :
    roundPack f rc neg (A * 2 ^ 3 + 2) (E - 3) = roundPack f rc neg (A * 2 ^ 3 + 1) (E - 3) := by
  have p : 2 ^ (f.mw + 1) = 2 * 2 ^ f.mw := by rw [Nat.pow_succ]; omega
  have c : f.mw + 1 ≤ Nat.log2 (2 * A) ∨ E - 1 < -(bias f : Int) - f.mw ∨ (E - 1 = -(bias f : Int) - f.mw ∧ 2 * A + 1 < 2 ^ (f.mw + 1)) := by
    rcases K with k | ⟨k', k⟩
    · exact Or.inl (le_log2 (by omega))
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have s (d : Nat) (h0 : 0 < d) (h1 : d < 2 ^ 2) := roundPack_sticky f rc neg (m := 2 * A) (d := d) (j := 2) (E - 1) h0 h1 c
  exact (rp f rc neg (by omega) (by omega)).trans ((s 2 (by decide) (by decide)).trans ((s 1 (by decide) (by decide)).symm.trans (rp f rc neg (by omega) (by omega))))
theorem down_unit (f : Fmt) (rc : Nat) (neg : Bool) {A : Nat} (E : Int) (hA : 0 < A) (K : Kept f A E) :
    roundPack f rc neg (A * 2 ^ 3 - 2) (E - 3) = roundPack f rc neg (A * 2 ^ 3 - 1) (E - 3) := by
  have p : 2 ^ (f.mw + 1) = 2 * 2 ^ f.mw := by rw [Nat.pow_succ]; omega
  by_cases t : A = 2 ^ f.mw
  · exact (rp f rc neg (by omega) rfl).trans ((roundPack_tie f rc neg (E - 3)).trans (rp f rc neg (by omega) rfl))
  · have c : f.mw + 1 ≤ Nat.log2 (2 * A - 1) ∨ E - 1 < -(bias f : Int) - f.mw ∨ (E - 1 = -(bias f : Int) - f.mw ∧ 2 * A - 1 + 1 < 2 ^ (f.mw + 1)) := by
      rcases K with k | ⟨k', k⟩
      · exact Or.inl (le_log2 (by omega))
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    have s (d : Nat) (h0 : 0 < d) (h1 : d < 2 ^ 2) := roundPack_sticky f rc neg (m := 2 * A - 1) (d := d) (j := 2) (E - 1) h0 h1 c
    exact (rp f rc neg (by omega) (by omega)).trans ((s 2 (by decide) (by decide)).trans ((s 3 (by decide) (by decide)).symm.trans (rp f rc neg (by omega) (by omega))))

theorem stand_big (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) {A Y t D : Nat} {E e : Int} (hA : 0 < A) (K : Kept f A E) (h0 : 0 < Y) (h1 : Y < 2 ^ t)
    (hD : D = t + 2) (he : e = E - (D : Int)) : out3 f rc sa sb z de (A <<< D) Y e = out3 f rc sa sb z de (A <<< 3) 1 (E - 3) := by
  subst hD; subst he
  have w : A * 2 ^ (t + 2) = 4 * (A * 2 ^ t) := by rw [Nat.pow_add, ← Nat.mul_assoc]; omega
  have q : 1 * 2 ^ t ≤ A * 2 ^ t := Nat.mul_le_mul_right _ hA
  have b1 : Y < A * 2 ^ (t + 2) := by omega
  have b2 : 1 < A * 2 ^ 3 := by omega
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  refine (out_big f rc sa sb z de _ b1).trans (Eq.trans (congrArg (andDe de) ?_) (out_big f rc sa sb z de _ b2).symm)
  by_cases s : sa = sb
  · rw [if_pos s, if_pos s]; exact up_exact f rc sa E K h0 h1
  · rw [if_neg s, if_neg s]; exact down_exact f rc sa E hA K h0 h1
theorem unit_big (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) {A : Nat} {E : Int} (hA : 0 < A) (K : Kept f A E) :
    out3 f rc sa sb z de (A <<< 3) 2 (E - 3) = out3 f rc sa sb z de (A <<< 3) 1 (E - 3) := by
  have b1 : 2 < A * 2 ^ 3 := by omega
  have b2 : 1 < A * 2 ^ 3 := by omega
  rw [Nat.shiftLeft_eq]
  refine (out_big f rc sa sb z de _ b1).trans (Eq.trans (congrArg (andDe de) ?_) (out_big f rc sa sb z de _ b2).symm)
  by_cases s : sa = sb
  · rw [if_pos s, if_pos s]; exact up_unit f rc sa E K
  · rw [if_neg s, if_neg s]; exact down_unit f rc sa E hA K
theorem stand_small (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) {A Y t D : Nat} {E e : Int} (hA : 0 < A) (K : Kept f A E) (h0 : 0 < Y) (h1 : Y < 2 ^ t)
    (hD : D = t + 2) (he : e = E - (D : Int)) : out3 f rc sa sb z de Y (A <<< D) e = out3 f rc sa sb z de 1 (A <<< 3) (E - 3) :=
  (out_comm f rc sa sb z de _ _ _).trans ((stand_big f rc sb sa z de hA K h0 h1 hD he).trans (out_comm f rc sb sa z de _ _ _))
theorem unit_small (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) {A : Nat} {E : Int} (hA : 0 < A) (K : Kept f A E) :
    out3 f rc sa sb z de 2 (A <<< 3) (E - 3) = out3 f rc sa sb z de 1 (A <<< 3) (E - 3) :=
  (out_comm f rc sa sb z de _ _ _).trans ((unit_big f rc sb sa z de hA K).trans (out_comm f rc sb sa z de _ _ _))
theorem below {w D m : Nat} (g : m < 2 ^ w) (h : w + 2 ≤ D) : m < 2 ^ (D - 2) := Nat.lt_of_lt_of_le g (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## `faddsub`: the threshold `k` (3 more than the fraction) and the two stand-ins -/
def addMid (ma mb : Nat) (ea eb : Int) (k c1 c2 : Nat) : Nat × Nat × Int :=
  if (ea - eb).natAbs ≤ k then (if 0 ≤ ea - eb then (ma <<< (ea - eb).toNat, mb, eb) else (ma, mb <<< (ea - eb).natAbs, ea))
  else if 0 < ea - eb then (ma <<< 3, c1, ea - 3) else (c2, mb <<< 3, eb - 3)
def addEnd (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) (ma mb : Nat) (ea eb : Int) (k c1 c2 : Nat) : BitVec 64 × BitVec 32 :=
  let (x, y, e) := addMid ma mb ea eb k c1 c2
  out3 f rc sa sb z de x y e
theorem addEnd_canon (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) {ma mb : Nat} {ea eb : Int} (Ga : Good f ma ea) (Gb : Good f mb eb)
    {k c1 c2 : Nat} (hk : f.mw + 2 ≤ k) (h1 : c1 = 1 ∨ c1 = 2) (h2 : c2 = 1 ∨ c2 = 2) :
    addEnd f rc sa sb z de ma mb ea eb k c1 c2 = addEnd f rc sa sb z de ma mb ea eb (f.mw + 2) 1 1 := by
  by_cases a : (ea - eb).natAbs ≤ f.mw + 2
  · have m : addMid ma mb ea eb k c1 c2 = addMid ma mb ea eb (f.mw + 2) 1 1 := by
      unfold addMid; rw [if_pos (show (ea - eb).natAbs ≤ k by omega), if_pos a]
    unfold addEnd; rw [m]
  · by_cases p : 0 < ea - eb
    · have r : addMid ma mb ea eb (f.mw + 2) 1 1 = (ma <<< 3, 1, ea - 3) := by unfold addMid; rw [if_neg a, if_pos p]
      by_cases q : (ea - eb).natAbs ≤ k
      · have l : addMid ma mb ea eb k c1 c2 = (ma <<< (ea - eb).toNat, mb, eb) := by unfold addMid; rw [if_pos q, if_pos (show 0 ≤ ea - eb by omega)]
        unfold addEnd; rw [l, r]
        exact stand_big f rc sa sb z de Ga.1 Ga.2.2.1 Gb.1 (below Gb.2.1 (D := (ea - eb).toNat) (by omega)) (by omega) (by omega)
      · have l : addMid ma mb ea eb k c1 c2 = (ma <<< 3, c1, ea - 3) := by unfold addMid; rw [if_neg q, if_pos p]
        rcases h1 with h | h
        · unfold addEnd; rw [l, r, h]
        · unfold addEnd; rw [l, r, h]; exact unit_big f rc sa sb z de Ga.1 Ga.2.2.1
    · have r : addMid ma mb ea eb (f.mw + 2) 1 1 = (1, mb <<< 3, eb - 3) := by unfold addMid; rw [if_neg a, if_neg p]
      by_cases q : (ea - eb).natAbs ≤ k
      · have l : addMid ma mb ea eb k c1 c2 = (ma, mb <<< (ea - eb).natAbs, ea) := by unfold addMid; rw [if_pos q, if_neg (show ¬ 0 ≤ ea - eb by omega)]
        unfold addEnd; rw [l, r]
        exact stand_small f rc sa sb z de Gb.1 Gb.2.2.1 Ga.1 (below Ga.2.1 (D := (ea - eb).natAbs) (by omega)) (by omega) (by omega)
      · have l : addMid ma mb ea eb k c1 c2 = (c2, mb <<< 3, eb - 3) := by unfold addMid; rw [if_neg q, if_neg p]
        rcases h2 with h | h
        · unfold addEnd; rw [l, r, h]
        · unfold addEnd; rw [l, r, h]; exact unit_small f rc sa sb z de Gb.1 Gb.2.2.1
def addTail (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) (a b : BitVec 64) (k c1 c2 : Nat) : BitVec 64 × BitVec 32 :=
  let (ma, ea) := sig f a
  let (mb, eb) := sig f b
  addEnd f rc sa sb z de ma mb ea eb k c1 c2
theorem addTail_eq (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) (a b : BitVec 64) (k c1 c2 : Nat) :
    addTail f rc sa sb z de a b k c1 c2 = addEnd f rc sa sb z de (sig f a).1 (sig f b).1 (sig f a).2 (sig f b).2 k c1 c2 := by
  unfold addTail; rcases sig f a with ⟨ma, ea⟩; rcases sig f b with ⟨mb, eb⟩; rfl
theorem addTail_same (f : Fmt) (rc : Nat) (sa sb : Bool) (z : BitVec 64) (de : BitVec 32) {a b : BitVec 64} (ha : ¬ f.isZero a = true) (hb : ¬ f.isZero b = true)
    {k k' c1 c2 : Nat} (hk : f.mw + 2 ≤ k) (hk' : f.mw + 2 ≤ k') (h1 : c1 = 1 ∨ c1 = 2) (h2 : c2 = 1 ∨ c2 = 2) :
    addTail f rc sa sb z de a b k c1 c2 = addTail f rc sa sb z de a b k' 1 1 := by
  rw [addTail_eq, addTail_eq, addEnd_canon f rc sa sb z de (sig_good f a ha) (sig_good f b hb) hk h1 h2,
    addEnd_canon f rc sa sb z de (sig_good f a ha) (sig_good f b hb) hk' (Or.inl rfl) (Or.inl rfl)]

/-! ## `ffma`: the two thresholds and the two stand-ins -/
def fmaMid (p : Nat) (ep : Int) (mz : Nat) (ez : Int) (k1 k2 c1 c2 : Nat) : Nat × Nat × Int :=
  if (k1 : Int) ≤ ep - ez then (p <<< 3, c1, ep - 3)
  else if (k2 : Int) ≤ ez - ep then (c2, mz <<< 3, ez - 3)
  else if ep ≤ ez then (p, mz <<< (ez - ep).toNat, ep)
  else (p <<< (ep - ez).toNat, mz, ez)
def fmaEnd (f : Fmt) (rc : Nat) (sp sz : Bool) (z : BitVec 64) (de : BitVec 32) (p : Nat) (ep : Int) (mz : Nat) (ez : Int) (k1 k2 c1 c2 : Nat) : BitVec 64 × BitVec 32 :=
  let (a, b, e) := fmaMid p ep mz ez k1 k2 c1 c2
  out3 f rc sp sz z de a b e
theorem fmaEnd_canon (f : Fmt) (rc : Nat) (sp sz : Bool) (z : BitVec 64) (de : BitVec 32) {p mz : Nat} {ep ez : Int} (h0 : 0 < p) (hp : p < 2 ^ (2 * f.mw + 2))
    (big : ((f.mw + 3 : Nat) : Int) ≤ ep - ez → 2 ^ f.mw ≤ p) (Gz : Good f mz ez)
    {k1 k2 c1 c2 : Nat} (hk1 : f.mw + 3 ≤ k1) (hk2 : 2 * f.mw + 4 ≤ k2) (h1 : c1 = 1 ∨ c1 = 2) (h2 : c2 = 1 ∨ c2 = 2) :
    fmaEnd f rc sp sz z de p ep mz ez k1 k2 c1 c2 = fmaEnd f rc sp sz z de p ep mz ez (f.mw + 3) (2 * f.mw + 4) 1 1 := by
  by_cases a : ((f.mw + 3 : Nat) : Int) ≤ ep - ez
  · have r : fmaMid p ep mz ez (f.mw + 3) (2 * f.mw + 4) 1 1 = (p <<< 3, 1, ep - 3) := by unfold fmaMid; rw [if_pos a]
    by_cases q : (k1 : Int) ≤ ep - ez
    · have l : fmaMid p ep mz ez k1 k2 c1 c2 = (p <<< 3, c1, ep - 3) := by unfold fmaMid; rw [if_pos q]
      rcases h1 with h | h
      · unfold fmaEnd; rw [l, r, h]
      · unfold fmaEnd; rw [l, r, h]; exact unit_big f rc sp sz z de h0 (Or.inl (big a))
    · have l : fmaMid p ep mz ez k1 k2 c1 c2 = (p <<< (ep - ez).toNat, mz, ez) := by
        unfold fmaMid; rw [if_neg q, if_neg (show ¬ (k2 : Int) ≤ ez - ep by omega), if_neg (show ¬ ep ≤ ez by omega)]
      unfold fmaEnd; rw [l, r]
      exact stand_big f rc sp sz z de h0 (Or.inl (big a)) Gz.1 (below Gz.2.1 (D := (ep - ez).toNat) (by omega)) (by omega) (by omega)
  · by_cases b : ((2 * f.mw + 4 : Nat) : Int) ≤ ez - ep
    · have r : fmaMid p ep mz ez (f.mw + 3) (2 * f.mw + 4) 1 1 = (1, mz <<< 3, ez - 3) := by unfold fmaMid; rw [if_neg a, if_pos b]
      by_cases q : (k2 : Int) ≤ ez - ep
      · have l : fmaMid p ep mz ez k1 k2 c1 c2 = (c2, mz <<< 3, ez - 3) := by unfold fmaMid; rw [if_neg (show ¬ (k1 : Int) ≤ ep - ez by omega), if_pos q]
        rcases h2 with h | h
        · unfold fmaEnd; rw [l, r, h]
        · unfold fmaEnd; rw [l, r, h]; exact unit_small f rc sp sz z de Gz.1 Gz.2.2.1
      · have l : fmaMid p ep mz ez k1 k2 c1 c2 = (p, mz <<< (ez - ep).toNat, ep) := by
          unfold fmaMid; rw [if_neg (show ¬ (k1 : Int) ≤ ep - ez by omega), if_neg q, if_pos (show ep ≤ ez by omega)]
        unfold fmaEnd; rw [l, r]
        exact stand_small f rc sp sz z de Gz.1 Gz.2.2.1 h0 (below hp (D := (ez - ep).toNat) (by omega)) (by omega) (by omega)
    · have m : fmaMid p ep mz ez k1 k2 c1 c2 = fmaMid p ep mz ez (f.mw + 3) (2 * f.mw + 4) 1 1 := by
        unfold fmaMid; rw [if_neg (show ¬ (k1 : Int) ≤ ep - ez by omega), if_neg (show ¬ (k2 : Int) ≤ ez - ep by omega), if_neg a, if_neg b]
      unfold fmaEnd; rw [m]
def fmaTail (f : Fmt) (rc : Nat) (sp sz : Bool) (o : BitVec 64) (de : BitVec 32) (x y z : BitVec 64) (k1 k2 c1 c2 : Nat) : BitVec 64 × BitVec 32 :=
  let (mx, ex) := sig f x
  let (my, ey) := sig f y
  if f.isZero z then andDe de (roundPack f rc sp (mx * my) (ex + ey))
  else
    let (mz, ez) := sig f z
    fmaEnd f rc sp sz o de (mx * my) (ex + ey) mz ez k1 k2 c1 c2
theorem fmaTail_eq (f : Fmt) (rc : Nat) (sp sz : Bool) (o : BitVec 64) (de : BitVec 32) (x y z : BitVec 64) (k1 k2 c1 c2 : Nat) :
    fmaTail f rc sp sz o de x y z k1 k2 c1 c2 = if f.isZero z then andDe de (roundPack f rc sp ((sig f x).1 * (sig f y).1) ((sig f x).2 + (sig f y).2))
      else fmaEnd f rc sp sz o de ((sig f x).1 * (sig f y).1) ((sig f x).2 + (sig f y).2) (sig f z).1 (sig f z).2 k1 k2 c1 c2 := by
  unfold fmaTail; rcases sig f x with ⟨mx, ex⟩; rcases sig f y with ⟨my, ey⟩; rcases sig f z with ⟨mz, ez⟩; rfl
theorem product (f : Fmt) {mx my mz : Nat} {ex ey ez : Int} (Gx : Good f mx ex) (Gy : Good f my ey) (Gz : Good f mz ez) :
    0 < mx * my ∧ mx * my < 2 ^ (2 * f.mw + 2) ∧ (((f.mw + 3 : Nat) : Int) ≤ ex + ey - ez → 2 ^ f.mw ≤ mx * my) := by
  refine ⟨Nat.mul_pos Gx.1 Gy.1, ?_, fun h => ?_⟩
  · rw [show 2 * f.mw + 2 = (f.mw + 1) + (f.mw + 1) by omega, Nat.pow_add]
    exact Nat.mul_lt_mul'' Gx.2.1 Gy.2.1
  · obtain ⟨x0, -, xk, -⟩ := Gx; obtain ⟨y0, -, yk, -⟩ := Gy; obtain ⟨-, -, -, zl⟩ := Gz
    rcases xk with xk | ⟨-, xk⟩
    · exact Nat.le_trans xk (Nat.le_mul_of_pos_right _ y0)
    · rcases yk with yk | ⟨-, yk⟩
      · exact Nat.le_trans yk (Nat.le_mul_of_pos_left _ x0)
      · exfalso; omega
theorem fmaTail_same (f : Fmt) (rc : Nat) (sp sz : Bool) (o : BitVec 64) (de : BitVec 32) {x y : BitVec 64} (z : BitVec 64) (hxy : ¬ (f.isZero x || f.isZero y) = true)
    {k1 k2 k1' k2' c1 c2 : Nat} (hk1 : f.mw + 3 ≤ k1) (hk2 : 2 * f.mw + 4 ≤ k2) (hk1' : f.mw + 3 ≤ k1') (hk2' : 2 * f.mw + 4 ≤ k2') (h1 : c1 = 1 ∨ c1 = 2) (h2 : c2 = 1 ∨ c2 = 2) :
    fmaTail f rc sp sz o de x y z k1 k2 c1 c2 = fmaTail f rc sp sz o de x y z k1' k2' 1 1 := by
  have Gx := sig_good f x (fun t => hxy (by rw [t, Bool.true_or]))
  have Gy := sig_good f y (fun t => hxy (by rw [t, Bool.or_true]))
  rw [fmaTail_eq, fmaTail_eq]
  by_cases hz : f.isZero z = true
  · rw [if_pos hz, if_pos hz]
  · have Gz := sig_good f z hz
    obtain ⟨p0, p1, p2⟩ := product f Gx Gy Gz
    rw [if_neg hz, if_neg hz, fmaEnd_canon f rc sp sz o de p0 p1 p2 Gz hk1 hk2 h1 h2, fmaEnd_canon f rc sp sz o de p0 p1 p2 Gz hk1' hk2' (Or.inl rfl) (Or.inl rfl)]

/-! ## `fdiv`: the working bits of the quotient -/
def divEnd (f : Fmt) (rc : Nat) (neg : Bool) (de : BitVec 32) (ma mb : Nat) (ea eb : Int) (kk : Nat) : BitVec 64 × BitVec 32 :=
  andDe de (roundPack f rc neg (2 * ((ma <<< kk) / mb) + (if (ma <<< kk) % mb == 0 then 0 else 1)) (ea - eb - kk - 1))
theorem quotient_more (f : Fmt) (rc : Nat) (neg : Bool) {n mb : Nat} (E : Int) (hb : 0 < mb) (hq : 2 ^ (f.mw + 1) ≤ n / mb) (j : Nat) :
    roundPack f rc neg (2 * (n * 2 ^ j / mb) + (if n * 2 ^ j % mb == 0 then 0 else 1)) (E - j - 1) = roundPack f rc neg (2 * (n / mb) + (if n % mb == 0 then 0 else 1)) (E - 1) := by
  have q0 := Nat.two_pow_pos (f.mw + 1)
  have j0 := Nat.two_pow_pos j
  have r1 := Nat.mod_lt n hb
  have e : n * 2 ^ j = n % mb * 2 ^ j + mb * (n / mb * 2 ^ j) := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
  rw [e, Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left]
  clear e
  generalize n / mb = q at *
  generalize n % mb = r at *
  by_cases z : r = 0
  · subst z
    rw [Nat.zero_mul, Nat.zero_div, Nat.zero_mod, if_pos (show ((0 : Nat) == 0) = true from rfl), Nat.add_zero, Nat.add_zero, Nat.zero_add]
    exact (rp f rc neg (Nat.mul_assoc 2 q (2 ^ j)).symm (by omega)).trans (roundPack_scale f rc neg (m := 2 * q) j (E - 1) (by omega))
  · have m := Nat.div_add_mod (r * 2 ^ j) mb
    have pos : 0 < r * 2 ^ j := Nat.mul_pos (by omega) j0
    have lt : r * 2 ^ j / mb < 2 ^ j := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right r1 j0)
    have s : (if (r == 0) = true then 0 else 1) = 1 := if_neg (fun t => z (beq_iff_eq.1 t))
    have t : 0 < 2 * (r * 2 ^ j / mb) + (if (r * 2 ^ j % mb == 0) = true then 0 else 1) ∧ 2 * (r * 2 ^ j / mb) + (if (r * 2 ^ j % mb == 0) = true then 0 else 1) < 2 ^ (j + 1) := by
      have pj : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
      by_cases c : r * 2 ^ j % mb = 0
      · rw [if_pos (show (r * 2 ^ j % mb == 0) = true from beq_iff_eq.2 c)]
        rcases Nat.eq_zero_or_pos (r * 2 ^ j / mb) with d | d
        · rw [d, c, Nat.mul_zero] at m; omega
        · omega
      · rw [if_neg (show ¬ (r * 2 ^ j % mb == 0) = true from fun t => c (beq_iff_eq.1 t))]; omega
    rw [s]
    clear m
    generalize (if (r * 2 ^ j % mb == 0) = true then 0 else 1) = s' at t ⊢
    generalize r * 2 ^ j / mb = d at t ⊢
    have w : 2 * (d + q * 2 ^ j) + s' = q * 2 ^ (j + 1) + (2 * d + s') := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
    exact (rp f rc neg w (by omega)).trans (roundPack_sticky f rc neg (m := q) (j := j + 1) E t.1 t.2 (Or.inl (le_log2 hq)))
theorem divEnd_canon (f : Fmt) (rc : Nat) (neg : Bool) (de : BitVec 32) {ma mb : Nat} {ea eb : Int} (Ga : Good f ma ea) (Gb : Good f mb eb) {kk : Nat} (hk : 2 * f.mw + 2 ≤ kk) :
    divEnd f rc neg de ma mb ea eb kk = divEnd f rc neg de ma mb ea eb (2 * f.mw + 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, kk = 2 * f.mw + 2 + j := ⟨kk - (2 * f.mw + 2), by omega⟩
  unfold divEnd
  have n : ma <<< (2 * f.mw + 2 + j) = ma <<< (2 * f.mw + 2) * 2 ^ j := by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add 2 (2 * f.mw + 2) j, Nat.mul_assoc]
  have q : 2 ^ (f.mw + 1) ≤ ma <<< (2 * f.mw + 2) / mb := by
    rw [Nat.le_div_iff_mul_le Gb.1, Nat.shiftLeft_eq]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt Gb.2.1)) ?_
    rw [← Nat.pow_add, show f.mw + 1 + (f.mw + 1) = 2 * f.mw + 2 by omega]
    exact Nat.le_mul_of_pos_left _ Ga.1
  rw [n]
  exact congrArg (andDe de) ((rp f rc neg rfl (by omega)).trans (quotient_more f rc neg (ea - eb - ((2 * f.mw + 2 : Nat) : Int)) Gb.1 q j))
def divTail (f : Fmt) (rc : Nat) (neg : Bool) (de : BitVec 32) (a b : BitVec 64) (kk : Nat) : BitVec 64 × BitVec 32 :=
  let (ma, ea) := sig f a
  let (mb, eb) := sig f b
  divEnd f rc neg de ma mb ea eb kk
theorem divTail_eq (f : Fmt) (rc : Nat) (neg : Bool) (de : BitVec 32) (a b : BitVec 64) (kk : Nat) :
    divTail f rc neg de a b kk = divEnd f rc neg de (sig f a).1 (sig f b).1 (sig f a).2 (sig f b).2 kk := by
  unfold divTail; rcases sig f a with ⟨ma, ea⟩; rcases sig f b with ⟨mb, eb⟩; rfl
theorem divTail_same (f : Fmt) (rc : Nat) (neg : Bool) (de : BitVec 32) {a b : BitVec 64} (ha : ¬ f.isZero a = true) (hb : ¬ f.isZero b = true)
    {k k' : Nat} (hk : 2 * f.mw + 2 ≤ k) (hk' : 2 * f.mw + 2 ≤ k') : divTail f rc neg de a b k = divTail f rc neg de a b k' := by
  rw [divTail_eq, divTail_eq, divEnd_canon f rc neg de (sig_good f a ha) (sig_good f b hb) hk, divEnd_canon f rc neg de (sig_good f a ha) (sig_good f b hb) hk']

/-- An `if` whose first arm is the same on both sides. -/
theorem else_same {α : Type} {c : Prop} {i : Decidable c} {a b b' : α} (h : ¬ c → b = b') : @ite α c i a b = @ite α c i a b' := by
  by_cases k : c
  · rw [if_pos k, if_pos k]
  · rw [if_neg k, if_neg k]; exact h k
end D742
#print axioms D742.addTail_same
#print axioms D742.fmaTail_same
#print axioms D742.divTail_same
