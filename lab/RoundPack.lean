import X86.SoftFloat
/-! Row 504 (a): the statements of D742 on `roundPack` and `shiftOut`, before the kernel. A lab file, never merged. -/
open X86 X86.SoftFloat
namespace D742

theorem log2_add {m d j : Nat} (hm : 0 < m) (h1 : d < 2 ^ j) : Nat.log2 (m * 2 ^ j + d) = Nat.log2 m + j := by
  have a := Nat.log2_self_le (by omega : m ≠ 0)
  have b := Nat.lt_log2_self (n := m)
  have hp : 0 < 2 ^ j := Nat.two_pow_pos j
  have c : 2 ^ Nat.log2 m * 2 ^ j ≤ m * 2 ^ j := Nat.mul_le_mul_right _ a
  have e : (m + 1) * 2 ^ j ≤ 2 ^ (Nat.log2 m + 1) * 2 ^ j := Nat.mul_le_mul_right _ b
  have g : 1 * 2 ^ j ≤ m * 2 ^ j := Nat.mul_le_mul_right _ hm
  rw [Nat.add_mul] at e
  refine (Nat.log2_eq_iff (by omega)).2 ⟨?_, ?_⟩
  · rw [Nat.pow_add]; omega
  · rw [show Nat.log2 m + j + 1 = (Nat.log2 m + 1) + j by omega, Nat.pow_add]; omega

theorem log2_mul {m : Nat} (hm : 0 < m) (j : Nat) : Nat.log2 (m * 2 ^ j) = Nat.log2 m + j := log2_add (d := 0) hm (Nat.two_pow_pos j)
theorem shiftOut_pos (x : Nat) {s : Int} (h : 0 < s) :
    shiftOut x s = (x / 2 ^ min s.toNat (Nat.log2 x + 2), x % 2 ^ min s.toNat (Nat.log2 x + 2), 2 ^ (min s.toNat (Nat.log2 x + 2) - 1)) := by
  simp only [shiftOut, if_neg (show ¬ s ≤ 0 by omega), Nat.shiftRight_eq_div_pow]
theorem shiftOut_neg (x : Nat) {s : Int} (h : s ≤ 0) : shiftOut x s = (x * 2 ^ s.natAbs, 0, 0) := by
  simp only [shiftOut, if_pos h, Nat.shiftLeft_eq]

/-- What `shiftOut` tells of a value strictly between `m` and `m + 1` units, shifted by `w ≥ 1` units: it does not depend on `d` or `j`. -/
theorem class_core (m d j w : Nat) (h0 : 0 < d) (h1 : d < 2 ^ j) (hw : 1 ≤ w) {s : Int} (hs : s = ((w + j : Nat) : Int)) :
    (shiftOut (m * 2 ^ j + d) s).1 = m / 2 ^ w ∧ (shiftOut (m * 2 ^ j + d) s).2.1 ≠ 0 ∧
    (shiftOut (m * 2 ^ j + d) s).2.1 ≠ (shiftOut (m * 2 ^ j + d) s).2.2 ∧
    ((shiftOut (m * 2 ^ j + d) s).2.2 < (shiftOut (m * 2 ^ j + d) s).2.1 ↔ 2 ^ (w - 1) ≤ m % 2 ^ w) := by
  subst hs
  rw [shiftOut_pos _ (by omega)]
  simp only [Int.toNat_natCast]
  have hp := Nat.two_pow_pos j
  have hw2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.pow_succ]; omega
  rcases Nat.lt_or_ge (Nat.log2 (m * 2 ^ j + d) + 2) (w + j) with hc | hc
  · rw [Nat.min_eq_right (by omega)]
    have lt := Nat.lt_log2_self (n := m * 2 ^ j + d)
    have le : 2 ^ (Nat.log2 (m * 2 ^ j + d) + 1) ≤ 2 ^ (w - 1 + j) := Nat.pow_le_pow_right (by decide) (by omega)
    generalize Nat.log2 (m * 2 ^ j + d) = l at *
    have l2 : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by rw [Nat.pow_succ]; omega
    rw [Nat.pow_add 2 (w - 1) j] at le
    have hm : m < 2 ^ (w - 1) := Nat.lt_of_mul_lt_mul_right (a := 2 ^ j) (by omega)
    have e1 : (m * 2 ^ j + d) / 2 ^ (l + 2) = 0 := Nat.div_eq_of_lt (by omega)
    have e2 : (m * 2 ^ j + d) % 2 ^ (l + 2) = m * 2 ^ j + d := Nat.mod_eq_of_lt (by omega)
    have e3 : m / 2 ^ w = 0 := Nat.div_eq_of_lt (by omega)
    have e4 : m % 2 ^ w = m := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2, e3, e4, show l + 2 - 1 = l + 1 by omega]
    exact ⟨rfl, by omega, by omega, by constructor <;> intro _ <;> omega⟩
  · rw [Nat.min_eq_left hc]
    have q : (m * 2 ^ j + d) / 2 ^ (w + j) = m / 2 ^ w := by
      rw [Nat.add_comm w j, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1, Nat.zero_add]
    have r : (m * 2 ^ j + d) % 2 ^ (w + j) = d + 2 ^ j * (m % 2 ^ w) := by
      rw [Nat.add_comm w j, Nat.pow_add, Nat.mod_mul, Nat.add_comm (m * 2 ^ j) d, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1,
        Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1, Nat.zero_add]
    have h : 2 ^ (w + j - 1) = 2 ^ j * 2 ^ (w - 1) := by rw [← Nat.pow_add]; congr 1; omega
    rw [q, r, h]
    rcases Nat.lt_or_ge (m % 2 ^ w) (2 ^ (w - 1)) with c | c
    · have t := Nat.mul_le_mul_left (2 ^ j) (Nat.succ_le_of_lt c)
      rw [Nat.mul_succ] at t
      exact ⟨rfl, by omega, by omega, by constructor <;> intro _ <;> omega⟩
    · have t := Nat.mul_le_mul_left (2 ^ j) c
      exact ⟨rfl, by omega, by omega, by constructor <;> intro _ <;> omega⟩

/-- D742's fourth statement, as it stands there. -/
theorem shiftOut_class (m d j : Nat) (z : Int) (h0 : 0 < d) (h1 : d < 2 ^ j) (hz : 1 ≤ z) :
    let x := shiftOut (m * 2 ^ j + d) (z + j)
    x.1 = m >>> z.toNat ∧ x.2.1 ≠ 0 ∧ x.2.1 ≠ x.2.2 ∧ (x.2.2 < x.2.1 ↔ m.testBit (z.toNat - 1) = true) := by
  have c := class_core m d j z.toNat h0 h1 (by omega) (s := z + j) (by omega)
  have b : 2 ^ (z.toNat - 1) ≤ m % 2 ^ z.toNat ↔ m.testBit (z.toNat - 1) = true := by
    obtain ⟨k, hk⟩ : ∃ k, z.toNat = k + 1 := ⟨z.toNat - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, Nat.pow_succ, Nat.mod_mul]
    have l := Nat.mod_lt m (Nat.two_pow_pos k)
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with e | e <;> rw [e] <;> omega
  dsimp only
  rw [Nat.shiftRight_eq_div_pow, ← b]
  exact c

/-! ## what `roundPack` reads of a `shiftOut` -/
def Same (x y : Nat × Nat × Nat) : Prop :=
  x.1 = y.1 ∧ (x.2.1 = 0 ↔ y.2.1 = 0) ∧ (x.2.1 ≠ 0 → (x.2.2 < x.2.1 ↔ y.2.2 < y.2.1) ∧ (x.2.1 = x.2.2 ↔ y.2.1 = y.2.2))
def upd (rc : Nat) (neg : Bool) (x : Nat × Nat × Nat) : Nat := if roundsUp rc neg x.1 x.2.1 x.2.2 then x.1 + 1 else x.1
theorem upd_same {x y : Nat × Nat × Nat} (h : Same x y) (rc : Nat) (neg : Bool) : upd rc neg x = upd rc neg y := by
  obtain ⟨q1, r1, h1⟩ := x; obtain ⟨q2, r2, h2⟩ := y; obtain ⟨a, b, c⟩ := h
  dsimp only at a b c; subst a
  have u : roundsUp rc neg q1 r1 h1 = roundsUp rc neg q1 r2 h2 := by
    by_cases z : r1 = 0
    · have z2 := b.1 z; simp [roundsUp, z, z2]
    · have z2 : r2 ≠ 0 := fun e => z (b.2 e)
      obtain ⟨c1, c2⟩ := c z
      have e0 : (r1 != 0) = (r2 != 0) := by rw [bne_iff_ne.2 z, bne_iff_ne.2 z2]
      have e1 : decide (r1 > h1) = decide (r2 > h2) := decide_eq_decide.2 c1
      have e2 : (r1 == h1) = (r2 == h2) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact c2
      unfold roundsUp; rw [e0, e1, e2]
  simp only [upd, u]
theorem zero_same {x y : Nat × Nat × Nat} (h : Same x y) : (x.2.1 == 0) = (y.2.1 == 0) := by
  rw [Bool.eq_iff_iff]; simp [h.2.1]

/-- `roundPack` after its two shifts. -/
def pack (f : Fmt) (rc : Nat) (neg : Bool) (E : Int) (k q' : Nat) (z : Bool) (qn' : Nat) : BitVec 64 × BitVec 32 :=
  let bits : Nat := k * 2 ^ f.mw + q'
  let sgn : Nat := if neg then 2 ^ (f.ew + f.mw) else 0
  let top : Nat := (2 ^ f.ew - 1) * 2 ^ f.mw
  if bits < top then
    let lead : Int := E + (if qn' == 2 ^ (f.mw + 1) then f.mw + 1 else f.mw)
    let fl : BitVec 32 := if lead < (1 : Int) - bias f then (if z then fTiny else 0x30) else if z then 0 else 0x20
    (BitVec.ofNat 64 (sgn + bits), fl)
  else
    let away := if rc == 0 then true else if rc == 1 then neg else if rc == 2 then !neg else false
    (BitVec.ofNat 64 (sgn + if away then top else top - 1), 0x28)
def sN (f : Fmt) (m : Nat) : Int := ((Nat.log2 m + 1 : Nat) : Int) - (f.mw + 1)
def sS (f : Fmt) (e : Int) : Int := (1 : Int) - bias f - f.mw - e
theorem roundPack_eq (f : Fmt) (rc : Nat) (neg : Bool) (m : Nat) (e : Int) : roundPack f rc neg m e =
    pack f rc neg (e + sN f m) (if sS f e ≤ sN f m then (e + sN f m + f.mw + bias f - 1).toNat else 0) (upd rc neg (shiftOut m (max (sN f m) (sS f e))))
      ((shiftOut m (max (sN f m) (sS f e))).2.1 == 0) (upd rc neg (shiftOut m (sN f m))) := by
  unfold roundPack pack upd sN sS
  dsimp only

theorem roundPack_same {f : Fmt} {rc : Nat} {neg : Bool} {m m' : Nat} {e δ : Int} (hL : (Nat.log2 m' : Int) = Nat.log2 m + δ)
    (h1 : Same (shiftOut m' (max (sN f m) (sS f e) + δ)) (shiftOut m (max (sN f m) (sS f e)))) (h2 : Same (shiftOut m' (sN f m + δ)) (shiftOut m (sN f m))) :
    roundPack f rc neg m' (e - δ) = roundPack f rc neg m e := by
  have a : sN f m' = sN f m + δ := by simp only [sN]; omega
  have b : sS f (e - δ) = sS f e + δ := by simp only [sS]; omega
  have c : max (sN f m') (sS f (e - δ)) = max (sN f m) (sS f e) + δ := by rw [a, b]; omega
  have g : e - δ + sN f m' = e + sN f m := by rw [a]; omega
  have k : (if sS f (e - δ) ≤ sN f m' then (e - δ + sN f m' + f.mw + bias f - 1).toNat else 0) = (if sS f e ≤ sN f m then (e + sN f m + f.mw + bias f - 1).toNat else 0) := by
    rw [g, a, b]; split <;> split <;> first | rfl | omega
  rw [roundPack_eq, roundPack_eq, k, g, c, upd_same h1, zero_same h1, a, upd_same h2]

/-! ## the first statement -/
theorem shiftOut_scale {m : Nat} (hm : 0 < m) (j : Nat) (s : Int) : Same (shiftOut (m * 2 ^ j) (s + j)) (shiftOut m s) := by
  have hp := Nat.two_pow_pos j
  have L : Nat.log2 (m * 2 ^ j) = Nat.log2 m + j := log2_add (d := 0) hm hp
  by_cases hs : s ≤ 0
  · rw [shiftOut_neg m hs]
    by_cases hj : s + j ≤ 0
    · rw [shiftOut_neg _ hj, Nat.mul_assoc, ← Nat.pow_add, show j + (s + j).natAbs = s.natAbs by omega]
      exact ⟨rfl, Iff.rfl, fun h => absurd rfl h⟩
    · rw [shiftOut_pos _ (by omega), L, Nat.min_eq_left (by omega)]
      have e : m * 2 ^ j = m * 2 ^ s.natAbs * 2 ^ (s + j).toNat := by rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      rw [e, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mul_mod_left]
      exact ⟨rfl, Iff.rfl, fun h => absurd rfl h⟩
  · rw [shiftOut_pos _ (by omega), shiftOut_pos m (by omega), L, show min (s + j).toNat (Nat.log2 m + j + 2) = min s.toNat (Nat.log2 m + 2) + j by omega]
    have ht : 1 ≤ min s.toNat (Nat.log2 m + 2) := by omega
    generalize min s.toNat (Nat.log2 m + 2) = t at ht
    have h : 2 ^ (t + j - 1) = 2 ^ (t - 1) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
    rw [h, Nat.pow_add, Nat.mul_div_mul_right _ _ hp, Nat.mul_mod_mul_right]
    generalize m % 2 ^ t = r
    generalize 2 ^ (t - 1) = u
    refine ⟨rfl, ?_, fun _ => ⟨Nat.mul_lt_mul_right hp, ?_⟩⟩
    · constructor
      · intro h; exact (Nat.mul_eq_zero.1 h).resolve_right (by omega)
      · intro h; dsimp only at h ⊢; rw [h, Nat.zero_mul]
    · constructor
      · intro h; exact Nat.eq_of_mul_eq_mul_right hp h
      · intro h; dsimp only at h ⊢; rw [h]
theorem roundPack_scale (f : Fmt) (rc : Nat) (neg : Bool) {m : Nat} (j : Nat) (e : Int) (hm : 0 < m) :
    roundPack f rc neg (m * 2 ^ j) (e - j) = roundPack f rc neg m e :=
  roundPack_same (by rw [log2_mul hm]; omega) (shiftOut_scale hm j _) (shiftOut_scale hm j _)

/-! ## the second, under the first arm of its condition -/
theorem same_between {m d j w : Nat} (h0 : 0 < d) (h1 : d < 2 ^ j) (hw : 1 ≤ w) {s s' : Int} (hs : s = ((w + j : Nat) : Int)) (hs' : s' = ((w + 1 : Nat) : Int)) :
    Same (shiftOut (m * 2 ^ j + d) s) (shiftOut (2 * m + 1) s') := by
  have a := class_core m d j w h0 h1 hw hs
  have b := class_core m 1 1 w (by decide) (by decide) hw hs'
  rw [show m * 2 ^ 1 + 1 = 2 * m + 1 by omega] at b
  exact ⟨a.1.trans b.1.symm, ⟨fun h => absurd h a.2.1, fun h => absurd h b.2.1⟩, fun _ => ⟨a.2.2.2.trans b.2.2.2.symm, ⟨fun h => absurd h a.2.2.1, fun h => absurd h b.2.2.1⟩⟩⟩
theorem roundPack_sticky_big (f : Fmt) (rc : Nat) (neg : Bool) {m d j : Nat} (e : Int) (h0 : 0 < d) (h1 : d < 2 ^ j) (hc : f.mw + 1 ≤ Nat.log2 m) :
    roundPack f rc neg (m * 2 ^ j + d) (e - j) = roundPack f rc neg (2 * m + 1) (e - 1) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, show Nat.log2 0 = 0 by decide] at hc; omega
    · exact h
  have hj : 1 ≤ j := by rcases Nat.eq_zero_or_pos j with h | h; · rw [h] at h1; omega
                        · exact h
  have l2 : Nat.log2 (2 * m + 1) = Nat.log2 m + 1 := by
    rw [show 2 * m + 1 = m * 2 ^ 1 + 1 by omega]; exact log2_add hm (by decide)
  have hN : sN f (2 * m + 1) = (Nat.log2 m : Int) + 1 - f.mw := by simp only [sN, l2]; omega
  have key (s : Int) (hs : sN f (2 * m + 1) ≤ s) : Same (shiftOut (m * 2 ^ j + d) (s + ((j : Int) - 1))) (shiftOut (2 * m + 1) s) :=
    same_between (w := (s - 1).toNat) h0 h1 (by omega) (by omega) (by omega)
  have r := roundPack_same (f := f) (rc := rc) (neg := neg) (m := 2 * m + 1) (m' := m * 2 ^ j + d) (e := e - 1) (δ := (j : Int) - 1)
    (by rw [log2_add hm h1, l2]; omega) (key _ (by omega)) (key _ (by omega))
  rw [← r]; congr 1; omega

/-! ## the second statement where the exponent is small: tiny in every case, so what is left is the shift at the bottom of the range -/
theorem pack_tiny (f : Fmt) (rc : Nat) (neg : Bool) (E : Int) (q' qn' : Nat)
    (h : E + (if qn' == 2 ^ (f.mw + 1) then ((f.mw + 1 : Nat) : Int) else ((f.mw : Nat) : Int)) < 1 - bias f) :
    pack f rc neg E 0 q' false qn' = pack f rc neg (-(bias f : Int) - f.mw) 0 q' false 0 := by
  have h2 : (0 == 2 ^ (f.mw + 1)) = false := by have := Nat.two_pow_pos (f.mw + 1); rw [beq_eq_false_iff_ne]; omega
  have a : E + ((if qn' == 2 ^ (f.mw + 1) then f.mw + 1 else f.mw : Nat) : Int) < 1 - bias f := by revert h; split <;> intro h <;> exact h
  have b : -(bias f : Int) - f.mw + ((if (0 == 2 ^ (f.mw + 1)) then f.mw + 1 else f.mw : Nat) : Int) < 1 - bias f := by rw [h2]; simp only [Bool.false_eq_true, if_false]; omega
  unfold pack
  dsimp only
  rw [if_pos a, if_pos b]
theorem log2_lt {d j : Nat} (h0 : 0 < d) (h1 : d < 2 ^ j) : Nat.log2 d < j := (Nat.log2_lt (by omega)).2 h1
theorem roundPack_tiny (f : Fmt) (rc : Nat) (neg : Bool) {m d j : Nat} (e : Int) (h0 : 0 < d) (h1 : d < 2 ^ j) (hL : m = 0 ∨ Nat.log2 m ≤ f.mw)
    (hc : e < -(bias f : Int) - f.mw ∨ (e = -(bias f : Int) - f.mw ∧ m + 1 < 2 ^ (f.mw + 1))) :
    roundPack f rc neg (m * 2 ^ j + d) (e - j) = pack f rc neg (-(bias f : Int) - f.mw) 0 (upd rc neg (shiftOut (m * 2 ^ j + d) (sS f e + j))) false 0 := by
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h] at h1; omega
    · exact h
  have hS : 1 ≤ sS f e := by simp only [sS]; omega
  have hS' : sS f (e - j) = sS f e + j := by simp only [sS]; omega
  have hx : (Nat.log2 (m * 2 ^ j + d) : Int) ≤ f.mw + j ∧ (m = 0 → Nat.log2 (m * 2 ^ j + d) < j) ∧ (0 < m → Nat.log2 (m * 2 ^ j + d) = Nat.log2 m + j) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [Nat.zero_mul, Nat.zero_add]; have := log2_lt h0 h1; exact ⟨by omega, fun _ => this, fun h => absurd h (by omega)⟩
    · have := log2_add h h1; exact ⟨by omega, fun h => by omega, fun _ => this⟩
  have hN : sN f (m * 2 ^ j + d) < sS f e + j := by simp only [sN]; omega
  have c := class_core m d j (sS f e).toNat h0 h1 (by omega) (s := sS f e + j) (by omega)
  rw [roundPack_eq, hS', if_neg (by omega), show max (sN f (m * 2 ^ j + d)) (sS f e + j) = sS f e + j by omega, beq_eq_false_iff_ne.2 c.2.1]
  refine pack_tiny _ _ _ _ _ _ ?_
  by_cases t : m ≠ 0 ∧ Nat.log2 m = f.mw ∧ e = -(bias f : Int) - f.mw
  · obtain ⟨t0, t1, t2⟩ := t
    have hm : m + 1 < 2 ^ (f.mw + 1) := by omega
    have l := hx.2.2 (by omega)
    have sn : sN f (m * 2 ^ j + d) = j := by simp only [sN]; omega
    have q : (shiftOut (m * 2 ^ j + d) (sN f (m * 2 ^ j + d))).1 = m := by
      rw [sn, shiftOut_pos _ (by omega), l]
      dsimp only
      rw [Nat.min_eq_left (by omega), Int.toNat_natCast, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt h1, Nat.zero_add]
    have u : upd rc neg (shiftOut (m * 2 ^ j + d) (sN f (m * 2 ^ j + d))) ≤ m + 1 := by unfold upd; rw [q]; split <;> omega
    rw [show (upd rc neg (shiftOut (m * 2 ^ j + d) (sN f (m * 2 ^ j + d))) == 2 ^ (f.mw + 1)) = false from beq_eq_false_iff_ne.2 (by omega), sn]
    simp only [Bool.false_eq_true, if_false]; omega
  · have b : e - j + sN f (m * 2 ^ j + d) + f.mw + 1 < 1 - bias f := by
      simp only [sN]
      rcases Nat.eq_zero_or_pos m with h | h
      · have := hx.2.1 h; omega
      · have := hx.2.2 h; omega
    split <;> omega

/-- D742's second statement, as it stands there. -/
theorem roundPack_sticky (f : Fmt) (rc : Nat) (neg : Bool) {m d j : Nat} (e : Int) (h0 : 0 < d) (h1 : d < 2 ^ j)
    (hc : f.mw + 1 ≤ Nat.log2 m ∨ e < -(bias f : Int) - f.mw ∨ (e = -(bias f : Int) - f.mw ∧ m + 1 < 2 ^ (f.mw + 1))) :
    roundPack f rc neg (m * 2 ^ j + d) (e - j) = roundPack f rc neg (2 * m + 1) (e - 1) := by
  by_cases big : f.mw + 1 ≤ Nat.log2 m
  · exact roundPack_sticky_big f rc neg e h0 h1 big
  · have hc := hc.resolve_left big
    have a := roundPack_tiny f rc neg (m := m) e h0 h1 (Or.inr (by omega)) hc
    have b := roundPack_tiny f rc neg (m := m) (d := 1) (j := 1) e (by decide) (by decide) (Or.inr (by omega)) hc
    have hS : 1 ≤ sS f e := by simp only [sS]; omega
    have s := same_between (m := m) (w := (sS f e).toNat) h0 h1 (by omega) (s := sS f e + j) (s' := sS f e + (1 : Nat)) (by omega) (by omega)
    rw [show m * 2 ^ 1 + 1 = 2 * m + 1 by omega] at b
    rw [a, upd_same s]; exact b.symm

/-! ## the third: the tie at the power of two -/
theorem upd_tie (rc : Nat) (neg : Bool) (w t : Nat) (h2 : 2 ≤ t) (ht : t ≤ w + 4) :
    upd rc neg ((8 * 2 ^ w - 2) / 2 ^ t, (8 * 2 ^ w - 2) % 2 ^ t, 2 ^ (t - 1)) = upd rc neg ((8 * 2 ^ w - 1) / 2 ^ t, (8 * 2 ^ w - 1) % 2 ^ t, 2 ^ (t - 1))
    ∧ (8 * 2 ^ w - 2) % 2 ^ t ≠ 0 ∧ (8 * 2 ^ w - 1) % 2 ^ t ≠ 0 := by
  have hw := Nat.two_pow_pos w
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  have hk := Nat.two_pow_pos k
  have p : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; omega
  rw [show k + 2 - 1 = k + 1 by omega, show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ]; omega, p]
  rcases Nat.lt_or_ge (w + 1) k with g | g
  · have : k = w + 2 := by omega
    subst this
    have p2 : 2 ^ (w + 2) = 4 * 2 ^ w := by rw [Nat.pow_add]; omega
    rw [p2, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, by omega, by omega⟩
    have a1 : ¬ 2 * (4 * 2 ^ w) < 8 * 2 ^ w - 2 := by omega
    have a2 : ¬ 2 * (4 * 2 ^ w) < 8 * 2 ^ w - 1 := by omega
    have a3 : ¬ 8 * 2 ^ w - 2 = 2 * (4 * 2 ^ w) := by omega
    have a4 : ¬ 8 * 2 ^ w - 1 = 2 * (4 * 2 ^ w) := by omega
    have a5 : 8 * 2 ^ w - 2 ≠ 0 := by omega
    have a6 : 8 * 2 ^ w - 1 ≠ 0 := by omega
    simp only [upd, roundsUp, gt_iff_lt, a1, a2, beq_eq_false_iff_ne.2 a3, beq_eq_false_iff_ne.2 a4, bne_iff_ne.2 a5, bne_iff_ne.2 a6]
  · obtain ⟨K, hK⟩ : ∃ K, 2 ^ (w + 1 - k) = K := ⟨_, rfl⟩
    have hK1 : 0 < K := hK ▸ Nat.two_pow_pos _
    have m8 : 8 * 2 ^ w = 4 * 2 ^ k * K := by
      rw [← hK, Nat.mul_assoc, ← Nat.pow_add, show k + (w + 1 - k) = w + 1 by omega, Nat.pow_succ]; omega
    have s : 4 * 2 ^ k * K = 4 * 2 ^ k * (K - 1) + 4 * 2 ^ k := by rw [← Nat.mul_succ]; congr 1; omega
    have q (c : Nat) (hc : 0 < c ∧ c ≤ 2) : (8 * 2 ^ w - c) / (4 * 2 ^ k) = K - 1 ∧ (8 * 2 ^ w - c) % (4 * 2 ^ k) = 4 * 2 ^ k - c := by
      rw [show 8 * 2 ^ w - c = (4 * 2 ^ k - c) + 4 * 2 ^ k * (K - 1) by omega]
      exact ⟨by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add], by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]⟩
    rw [(q 2 (by decide)).1, (q 2 (by decide)).2, (q 1 (by decide)).1, (q 1 (by decide)).2]
    refine ⟨?_, by omega, by omega⟩
    have a5 : 4 * 2 ^ k - 2 ≠ 0 := by omega
    have a6 : 4 * 2 ^ k - 1 ≠ 0 := by omega
    have a2 : 2 * 2 ^ k < 4 * 2 ^ k - 1 := by omega
    rcases Nat.eq_zero_or_pos k with z | z
    · subst z
      have odd : (K - 1) % 2 = 1 := by
        rw [Nat.sub_zero, Nat.pow_succ] at hK; omega
      simp [upd, roundsUp, odd]
    · have : 2 ≤ 2 ^ k := by obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩; have := Nat.two_pow_pos i; rw [Nat.pow_succ]; omega
      have a1 : 2 * 2 ^ k < 4 * 2 ^ k - 2 := by omega
      simp only [upd, roundsUp, gt_iff_lt, a1, a2, bne_iff_ne.2 a5, bne_iff_ne.2 a6, decide_true, Bool.true_or]
/-- D742's third statement, as it stands there. -/
theorem roundPack_tie (f : Fmt) (rc : Nat) (neg : Bool) (e : Int) : roundPack f rc neg (8 * 2 ^ f.mw - 2) e = roundPack f rc neg (8 * 2 ^ f.mw - 1) e := by
  have hw := Nat.two_pow_pos f.mw
  have l (c : Nat) (hc : 0 < c ∧ c ≤ 2) : Nat.log2 (8 * 2 ^ f.mw - c) = f.mw + 2 :=
    (Nat.log2_eq_iff (by omega)).2 ⟨by rw [Nat.pow_add]; omega, by rw [show f.mw + 2 + 1 = f.mw + 3 by omega, Nat.pow_add]; omega⟩
  have n (c : Nat) (hc : 0 < c ∧ c ≤ 2) : sN f (8 * 2 ^ f.mw - c) = 2 := by simp only [sN, l c hc]; omega
  have g (s : Int) (hs : 2 ≤ s) := upd_tie rc neg f.mw (min s.toNat (f.mw + 2 + 2)) (by omega) (by omega)
  have so (c : Nat) (hc : 0 < c ∧ c ≤ 2) (s : Int) (hs : 2 ≤ s) := shiftOut_pos (8 * 2 ^ f.mw - c) (s := s) (by omega)
  have u (s : Int) (hs : 2 ≤ s) : upd rc neg (shiftOut (8 * 2 ^ f.mw - 2) s) = upd rc neg (shiftOut (8 * 2 ^ f.mw - 1) s) := by
    rw [so 2 (by decide) s hs, so 1 (by decide) s hs, l 2 (by decide), l 1 (by decide)]; exact (g s hs).1
  have z (s : Int) (hs : 2 ≤ s) : ((shiftOut (8 * 2 ^ f.mw - 2) s).2.1 == 0) = ((shiftOut (8 * 2 ^ f.mw - 1) s).2.1 == 0) := by
    rw [so 2 (by decide) s hs, so 1 (by decide) s hs, l 2 (by decide), l 1 (by decide)]
    exact (beq_eq_false_iff_ne.2 (g s hs).2.1).trans (beq_eq_false_iff_ne.2 (g s hs).2.2).symm
  rw [roundPack_eq, roundPack_eq, n 2 (by decide), n 1 (by decide), u _ (by omega), u 2 (by omega), z _ (by omega)]
end D742
#print axioms D742.shiftOut_class
#print axioms D742.roundPack_scale
#print axioms D742.roundPack_sticky_big
#print axioms D742.roundPack_sticky
#print axioms D742.roundPack_tie
-- the control: this one must name `Lean.trustCompiler`
#print axioms Lean.reduceBool
