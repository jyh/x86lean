/-
# X86.Bound — D449 (STATUS-paris row 143): the T-bound tier's predicates, canonical values and their theorems

The SDM BOUNDS the results of RCPPS/RCPSS and RSQRTPS (relative error at most 1.5 · 2^-12) and does not define them, so
two vendors give two tables (D440 (3), D445). This module states, over the bit patterns as `Nat`s below 2^32 and with no
real numbers, what the T-bound tier claims of a processor (`rcpWithin`), the canonical value the model writes
(`rcpCanon`, an integer construction: D449 §3 (A)), and the theorem that the canonical value of EVERY normal source
satisfies the claim (`rcpCanon_within`), on the three standard axioms. `rcpLane` adds the SDM's exact special cases.

⚠️ What T-bound does NOT claim: that any processor returns the canonical bits, or that two processors agree. A program
whose behaviour depends on the last bits of an estimate is not determined by this model (D449 §2).

RSQRT (`rsqrtWithin`, `rsqrtCanon`, its theorem) is D449 step (b2), still to land.

LANE. Personal lane, public sources only (SDM Vol. 2B RCPPS, RCPSS).
-/
namespace X86.Bound

/-- The sign (0 or 1), biased exponent, fraction, magnitude and 24-bit significand of a binary32 pattern `x < 2^32`. -/
def sgn (x : Nat) : Nat := x / 2147483648
def bexp (x : Nat) : Nat := (x / 8388608) % 256
def frac (x : Nat) : Nat := x % 8388608
def mag (x : Nat) : Nat := x % 2147483648
def mant (x : Nat) : Nat := 8388608 + frac x

/-- D449 §1's window as binary32 magnitudes, from the SDM's two numbers: L = 1.11111111110100000000000B·2^125 and
U = 1.00000000000110000000001B·2^126. -/
def rcpL : Nat := 0x7E7FE800
def rcpU : Nat := 0x7E800C01

/-- D449 §2, `rcpWithin` for a finite NORMAL source `x`: `r` is ±0 of `x`'s sign and `x` is above L; or `r` is a normal
of `x`'s sign, `x` is below U, and |r·x − 1| ≤ 3·2^-13, i.e. 8189·2^k ≤ 2^13·P ≤ 8195·2^k with P the product of the two
significands and r·x = P·2^-k. -/
def rcpWithin (x r : Nat) : Bool :=
  if mag r = 0 then sgn r == sgn x && decide (rcpL < mag x)
  else
    sgn r == sgn x && decide (mag x < rcpU) && decide (1 ≤ bexp r) && decide (bexp r ≤ 254)
      && decide (bexp r + bexp x ≤ 300)
      && decide (8189 * 2 ^ (300 - bexp r - bexp x) ≤ 8192 * (mant r * mant x))
      && decide (8192 * (mant r * mant x) ≤ 8195 * 2 ^ (300 - bexp r - bexp x))

/-- D449 §3 (A), the canonical reciprocal of a normal source: the truncated quotient ⌊2^47 / m⌋ at biased exponent
253 − E, exact at a power of two (biased exponent 254 − E), and ±0 where the result is tiny. -/
def rcpCanon (x : Nat) : Nat :=
  let s := sgn x * 2147483648
  if frac x = 0 then (if bexp x ≤ 253 then s + (254 - bexp x) * 8388608 else s)
  else if bexp x ≤ 252 then s + (253 - bexp x) * 8388608 + (140737488355328 / mant x - 8388608)
  else s


/-- The model's RCP lane (binary32): the SDM's exact special cases, and `rcpCanon` for a normal source. A zero or a
denormal source (treated as 0.0 of its sign) gives ∞ of its sign; ∞ gives 0 of its sign (not stated by the SDM: D449 §4
prediction 2, refereed on silicon); a NaN gives its QNaN (an SNaN quieted, a QNaN returned). -/
def rcpLane (x : Nat) : Nat :=
  if bexp x = 0 then sgn x * 2147483648 + 255 * 8388608
  else if bexp x = 255 then (if frac x = 0 then sgn x * 2147483648 else x ||| 4194304)
  else rcpCanon x

/-- The fields of a pattern built from a sign bit, a biased exponent and a fraction. -/
theorem fields (sb e f : Nat) (_hs : sb ≤ 1) (he : e < 256) (hf : f < 8388608) :
    sgn (sb * 2147483648 + e * 8388608 + f) = sb ∧ bexp (sb * 2147483648 + e * 8388608 + f) = e
      ∧ frac (sb * 2147483648 + e * 8388608 + f) = f ∧ mag (sb * 2147483648 + e * 8388608 + f) = e * 8388608 + f := by
  simp only [sgn, bexp, frac, mag]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The truncated quotient of 2^47 by a significand strictly between 2^23 and 2^24 is a 24-bit significand, and it
misses 2^47 by less than the divisor. -/
theorem quot_bounds (m : Nat) (h1 : 8388608 < m) (h2 : m < 16777216) :
    8388608 ≤ 140737488355328 / m ∧ 140737488355328 / m < 16777216
      ∧ 140737488355328 / m * m ≤ 140737488355328 ∧ 140737488355328 < 140737488355328 / m * m + m := by
  have hm : 0 < m := by omega
  have hd := Nat.div_add_mod 140737488355328 m
  have hr := Nat.mod_lt 140737488355328 hm
  refine ⟨(Nat.le_div_iff_mul_le hm).2 (by omega), (Nat.div_lt_iff_lt_mul hm).2 (by omega), ?_, ?_⟩
  · rw [Nat.mul_comm]; omega
  · rw [Nat.mul_comm]; omega

theorem within_of_zero (x r : Nat) (hm : mag r = 0) (hs : sgn r = sgn x) (hL : rcpL < mag x) :
    rcpWithin x r = true := by
  simp [rcpWithin, hm, hs, hL]

theorem within_of_normal (x r : Nat) (hm : mag r ≠ 0) (hs : sgn r = sgn x) (hU : mag x < rcpU)
    (h1 : 1 ≤ bexp r) (h2 : bexp r ≤ 254) (h3 : bexp r + bexp x ≤ 300)
    (h4 : 8189 * 2 ^ (300 - bexp r - bexp x) ≤ 8192 * (mant r * mant x))
    (h5 : 8192 * (mant r * mant x) ≤ 8195 * 2 ^ (300 - bexp r - bexp x)) : rcpWithin x r = true := by
  simp [rcpWithin, hm, hs, hU, h1, h2, h3, h4, h5]

/-- ⭐ D449 §4 prediction 1 (RCP): the canonical value of every normal binary32 source satisfies `rcpWithin`. -/
theorem rcpCanon_within (x : Nat) (hx : x < 4294967296) (h1 : 1 ≤ bexp x) (h2 : bexp x ≤ 254) :
    rcpWithin x (rcpCanon x) = true := by
  have hsb : sgn x ≤ 1 := by simp only [sgn]; omega
  have hF : frac x < 8388608 := by simp only [frac]; omega
  have hmag : mag x = bexp x * 8388608 + frac x := by simp only [mag, bexp, frac]; omega
  have hmant : mant x = 8388608 + frac x := rfl
  by_cases hf0 : frac x = 0
  · by_cases hE3 : bexp x ≤ 253
    · -- a power of two: the exact reciprocal, P = 2^46 at k = 46
      have hc : rcpCanon x = sgn x * 2147483648 + (254 - bexp x) * 8388608 + 0 := by
        unfold rcpCanon; rw [if_pos hf0, if_pos hE3, Nat.add_zero]
      obtain ⟨hs', he', hf', hm'⟩ := fields (sgn x) (254 - bexp x) 0 hsb (by omega) (by omega)
      have hmr : mant (sgn x * 2147483648 + (254 - bexp x) * 8388608 + 0) = 8388608 := by
        simp only [mant, hf']
      have hk : 300 - (254 - bexp x) - bexp x = 46 := by omega
      have hp : (2 : Nat) ^ 46 = 70368744177664 := by simp only [Nat.reducePow]
      rw [hc]
      apply within_of_normal
      · rw [hm']; omega
      · exact hs'
      · simp only [rcpU]; omega
      · rw [he']; omega
      · rw [he']; omega
      · rw [he']; omega
      · rw [he', hmr, hk, hp, hmant, hf0]; omega
      · rw [he', hmr, hk, hp, hmant, hf0]; omega
    · -- E = 254: the result is tiny, ±0, and x is above L
      have hc : rcpCanon x = sgn x * 2147483648 + 0 * 8388608 + 0 := by
        unfold rcpCanon; rw [if_pos hf0, if_neg hE3]; simp only [Nat.zero_mul, Nat.add_zero]
      obtain ⟨hs', _, _, hm'⟩ := fields (sgn x) 0 0 hsb (by omega) (by omega)
      rw [hc]
      apply within_of_zero
      · rw [hm']
      · exact hs'
      · simp only [rcpL]; omega
  · by_cases hE2 : bexp x ≤ 252
    · -- the general case: q = ⌊2^47 / m⌋, P = q·m at k = 47
      have hm1 : 8388608 < mant x := by omega
      have hm2 : mant x < 16777216 := by omega
      obtain ⟨hq1, hq2, hq3, hq4⟩ := quot_bounds (mant x) hm1 hm2
      have hc : rcpCanon x = sgn x * 2147483648 + (253 - bexp x) * 8388608
          + (140737488355328 / mant x - 8388608) := by
        unfold rcpCanon; rw [if_neg hf0, if_pos hE2]
      rw [hc]
      generalize hq : 140737488355328 / mant x = q at hq1 hq2 hq3 hq4 ⊢
      obtain ⟨hs', he', hf', hm'⟩ := fields (sgn x) (253 - bexp x) (q - 8388608) hsb (by omega) (by omega)
      have hmr : mant (sgn x * 2147483648 + (253 - bexp x) * 8388608 + (q - 8388608)) = q := by
        simp only [mant, hf']; omega
      have hk : 300 - (253 - bexp x) - bexp x = 47 := by omega
      have hp : (2 : Nat) ^ 47 = 140737488355328 := by simp only [Nat.reducePow]
      apply within_of_normal
      · rw [hm']; omega
      · exact hs'
      · simp only [rcpU]; omega
      · rw [he']; omega
      · rw [he']; omega
      · rw [he']; omega
      · rw [he', hmr, hk, hp]
        generalize q * mant x = P at hq3 hq4 ⊢
        omega
      · rw [he', hmr, hk, hp]
        generalize q * mant x = P at hq3 hq4 ⊢
        omega
    · -- E ≥ 253 (not a power of two): x > 2^126, the result is tiny, ±0, and x is above L
      have hc : rcpCanon x = sgn x * 2147483648 + 0 * 8388608 + 0 := by
        unfold rcpCanon; rw [if_neg hf0, if_neg hE2]; simp only [Nat.zero_mul, Nat.add_zero]
      obtain ⟨hs', _, _, hm'⟩ := fields (sgn x) 0 0 hsb (by omega) (by omega)
      rw [hc]
      apply within_of_zero
      · rw [hm']
      · exact hs'
      · simp only [rcpL]; omega

end X86.Bound
