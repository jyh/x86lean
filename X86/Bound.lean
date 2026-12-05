/-
# X86.Bound — D449 (STATUS-paris row 143): the T-bound tier's predicates, canonical values and their theorems

The SDM BOUNDS the results of RCPPS/RCPSS and RSQRTPS (relative error at most 1.5 · 2^-12) and does not define them, so
two vendors give two tables (D440 (3), D445). This module states, over the bit patterns as `Nat`s below 2^32 and with no
real numbers, what the T-bound tier claims of a processor (`rcpWithin`), the canonical value the model writes
(`rcpCanon`, an integer construction: D449 §3 (A)), and the theorem that the canonical value of EVERY normal source
satisfies the claim (`rcpCanon_within`), on the three standard axioms. `rcpLane` adds the SDM's exact special cases.

⚠️ What T-bound does NOT claim: that any processor returns the canonical bits, or that two processors agree. A program
whose behaviour depends on the last bits of an estimate is not determined by this model (D449 §2).

RSQRT is the same shape (`rsqrtWithin`, `rsqrtCanon` through `bsqrt`, `rsqrtLane`, `rsqrtCanon_within`), D449 (b2).

LANE. Personal lane, public sources only (SDM Vol. 2B RCPPS, RCPSS, RSQRTPS, RSQRTSS).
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

/-! ## RSQRT (D449 (b2)) -/

/-! ### The integer square root, in this module (D449 §14)

`bsqrt n = ⌊√n⌋` by a binary search on `[lo, hi)` that keeps `lo² ≤ n < hi²`, structural on its fuel. It replaced Lean
core's `Nat.sqrt` (well-founded), which does not exist on SaltBench's harness pin, Lean v4.27.0: the model library must
elaborate there (ci.yml `harness-pin-v4270`, desk `PE`). Being structural, the kernel also reduces it. -/

/-- One step of the search per unit of fuel; it returns `lo` once the interval holds one integer. -/
def bsqrtGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, lo, _ => lo
  | f + 1, n, lo, hi =>
    if lo + 1 < hi then
      (if (lo + hi) / 2 * ((lo + hi) / 2) ≤ n then bsqrtGo f n ((lo + hi) / 2) hi else bsqrtGo f n lo ((lo + hi) / 2))
    else lo

/-- `⌊√n⌋`: the search on `[0, n + 1)` with `n + 1` units of fuel (each step shrinks the interval by at least one). -/
def bsqrt (n : Nat) : Nat := bsqrtGo (n + 1) n 0 (n + 1)

/-- The search's invariant carries to its result: `lo² ≤ n < hi²`, `lo < hi` and an interval no wider than the fuel
plus one give a root `r` with `r² ≤ n < (r + 1)²`. -/
theorem bsqrtGo_spec (n : Nat) : ∀ (f lo hi : Nat), lo * lo ≤ n → n < hi * hi → lo < hi → hi ≤ lo + f + 1 →
    bsqrtGo f n lo hi * bsqrtGo f n lo hi ≤ n ∧ n < (bsqrtGo f n lo hi + 1) * (bsqrtGo f n lo hi + 1)
  | 0, lo, hi, h1, h2, h3, h4 => by
    have e : hi = lo + 1 := by omega
    subst e; exact ⟨h1, h2⟩
  | f + 1, lo, hi, h1, h2, h3, h4 => by
    unfold bsqrtGo
    by_cases hc : lo + 1 < hi
    · rw [if_pos hc]
      generalize hm : (lo + hi) / 2 = m
      by_cases hmm : m * m ≤ n
      · rw [if_pos hmm]
        exact bsqrtGo_spec n f m hi hmm h2 (by omega) (by omega)
      · rw [if_neg hmm]
        exact bsqrtGo_spec n f lo m h1 (Nat.lt_of_not_le hmm) (by omega) (by omega)
    · rw [if_neg hc]
      have e : hi = lo + 1 := by omega
      subst e; exact ⟨h1, h2⟩

/-- ⭐ D449 §14: `bsqrt n` is the integer square root. -/
theorem bsqrt_spec (n : Nat) : bsqrt n * bsqrt n ≤ n ∧ n < (bsqrt n + 1) * (bsqrt n + 1) :=
  bsqrtGo_spec n (n + 1) 0 (n + 1) (Nat.zero_le _)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_self (n + 1))) (by omega) (by omega)

/-- D449 §2, `rsqrtWithin` for a finite POSITIVE normal source: `r` a positive normal with
(1 − 3·2^-13)² ≤ r²·x ≤ (1 + 3·2^-13)², i.e. 8189²·2^k ≤ 2^26·P ≤ 8195²·2^k with P = m_r²·m_x and r²·x = P·2^-k. -/
def rsqrtWithin (x r : Nat) : Bool :=
  sgn r == 0 && decide (1 ≤ bexp r) && decide (bexp r ≤ 254) && decide (2 * bexp r + bexp x ≤ 450)
    && decide (67059721 * 2 ^ (450 - 2 * bexp r - bexp x) ≤ 67108864 * (mant r * mant r * mant x))
    && decide (67108864 * (mant r * mant r * mant x) ≤ 67158025 * 2 ^ (450 - 2 * bexp r - bexp x))

/-- The significand with the exponent made even: m, or 2m at an odd biased exponent. -/
def rsqrtM2 (x : Nat) : Nat := if bexp x % 2 = 1 then 2 * mant x else mant x
/-- ⌊√⌊2^72 / m2⌋⌋, between 2^23 and 2^25. -/
def rsqrtQ0 (x : Nat) : Nat := bsqrt (4722366482869645213696 / rsqrtM2 x)

/-- D449 §3 (A), the canonical reciprocal square root of a positive normal source: q0, or ⌊q0/2⌋ one binade up when q0
has 25 bits, at biased exponent 189 − (E − E mod 2)/2 (+ 1). -/
def rsqrtCanon (x : Nat) : Nat :=
  if rsqrtQ0 x < 16777216 then (189 - (bexp x - bexp x % 2) / 2) * 8388608 + (rsqrtQ0 x - 8388608)
  else (190 - (bexp x - bexp x % 2) / 2) * 8388608 + (rsqrtQ0 x / 2 - 8388608)


/-- The model's RSQRT lane (binary32): the SDM's exact special cases, and `rsqrtCanon` for a positive normal source. A
zero or a denormal source (treated as 0.0 of its sign) gives ∞ of its sign; a negative value other than −0.0 (−∞
included) gives the indefinite `0xFFC00000`; +∞ gives +0 (not stated by the SDM: D449 §4 prediction 2); a NaN gives its
QNaN. -/
def rsqrtLane (x : Nat) : Nat :=
  if bexp x = 0 then sgn x * 2147483648 + 255 * 8388608
  else if bexp x = 255 then
    (if frac x = 0 then (if sgn x = 0 then 0 else 0xFFC00000) else x ||| 4194304)
  else if sgn x = 1 then 0xFFC00000
  else rsqrtCanon x

theorem fields0 (e f : Nat) (he : e < 256) (hf : f < 8388608) :
    sgn (e * 8388608 + f) = 0 ∧ bexp (e * 8388608 + f) = e ∧ frac (e * 8388608 + f) = f := by
  simp only [sgn, bexp, frac]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem sqrt_bounds (n : Nat) :
    bsqrt n * bsqrt n ≤ n ∧ n < bsqrt n * bsqrt n + 2 * bsqrt n + 1 := by
  obtain ⟨h1, h2⟩ := bsqrt_spec n
  have e : (bsqrt n + 1) * (bsqrt n + 1) = bsqrt n * bsqrt n + 2 * bsqrt n + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  exact ⟨h1, by omega⟩

/-- The core of the RSQRT bound, over the even-exponent significand `M ∈ [2^23, 2^25)`: q0 = ⌊√⌊2^72/M⌋⌋ lies in
[2^23, 2^25), and q0²·M (or 4⌊q0/2⌋²·M when q0 has 25 bits) is within (1 ± 3·2^-13)² of 2^72. -/
theorem rsqrt_core (M : Nat) (h1 : 8388608 ≤ M) (h2 : M < 33554432) :
    8388608 ≤ bsqrt (4722366482869645213696 / M) ∧ bsqrt (4722366482869645213696 / M) < 33554432
    ∧ (bsqrt (4722366482869645213696 / M) < 16777216 →
        67059721 * 4722366482869645213696 ≤ 67108864 * (bsqrt (4722366482869645213696 / M)
          * bsqrt (4722366482869645213696 / M) * M)
        ∧ bsqrt (4722366482869645213696 / M) * bsqrt (4722366482869645213696 / M) * M
          ≤ 4722366482869645213696)
    ∧ (16777216 ≤ bsqrt (4722366482869645213696 / M) →
        67059721 * 4722366482869645213696 ≤ 67108864 * (4 * (bsqrt (4722366482869645213696 / M) / 2
          * (bsqrt (4722366482869645213696 / M) / 2) * M))
        ∧ 4 * (bsqrt (4722366482869645213696 / M) / 2 * (bsqrt (4722366482869645213696 / M) / 2) * M)
          ≤ 4722366482869645213696) := by
  have hM : 0 < M := by omega
  generalize hN : 4722366482869645213696 / M = N
  have hd := Nat.div_add_mod 4722366482869645213696 M
  have hr := Nat.mod_lt 4722366482869645213696 hM
  rw [hN] at hd
  have hNlo : 140737488355328 ≤ N := by
    rw [← hN]; exact (Nat.le_div_iff_mul_le hM).2 (by omega)
  have hNhi : N < 562949953421313 := by
    rw [← hN]; exact (Nat.div_lt_iff_lt_mul hM).2 (by omega)
  obtain ⟨hs1, hs2⟩ := sqrt_bounds N
  generalize hq : bsqrt N = q at hs1 hs2 ⊢
  -- q < 2^25: else q² ≥ 2^50 > N
  have hq2 : q < 33554432 := by
    refine Nat.lt_of_not_le (fun h => ?_)
    have := Nat.mul_le_mul h h
    omega
  -- q ≥ 2^23: else (q + 1)² ≤ 2^46 < N
  have hq1 : 8388608 ≤ q := by
    refine Nat.le_of_not_lt (fun h => ?_)
    have h' : q + 1 ≤ 8388608 := h
    have := Nat.mul_le_mul h' h'
    have e : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  -- the products, as atoms with their linear facts
  have hNM : N * M = M * N := Nat.mul_comm N M
  have hA : q * q * M ≤ N * M := Nat.mul_le_mul_right M hs1
  have hB : N * M < (q * q + 2 * q + 1) * M := Nat.mul_lt_mul_of_pos_right hs2 hM
  have eB : (q * q + 2 * q + 1) * M = q * q * M + 2 * (q * M) + M := by
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hC : q * M < 1125899906842624 := by
    have := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hq2) h2 (by omega : 0 < 33554432)
    omega
  refine ⟨hq1, hq2, fun _ => ?_, fun h16 => ?_⟩
  · generalize q * q * M = A at hA hB eB ⊢
    generalize N * M = B at hA hB hNM ⊢
    generalize q * M = C at hC eB ⊢
    constructor <;> omega
  · -- q = 2h + b: 4·h²·M ≤ q²·M and q²·M ≤ 4·h²·M + (4h + 1)·M
    generalize hh : q / 2 = h
    have hqh : 2 * h ≤ q ∧ q ≤ 2 * h + 1 := by omega
    have hlo : 4 * (h * h * M) ≤ q * q * M := by
      have := Nat.mul_le_mul hqh.1 hqh.1
      have e : 2 * h * (2 * h) = 4 * (h * h) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm h 2 h]; omega
      have := Nat.mul_le_mul_right M this
      rw [e, Nat.mul_assoc 4] at this
      exact this
    have hhi : q * q * M ≤ 4 * (h * h * M) + 4 * (h * M) + M := by
      have := Nat.mul_le_mul hqh.2 hqh.2
      have e : (2 * h + 1) * (2 * h + 1) = 4 * (h * h) + 4 * h + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm h 2 h]; omega
      have := Nat.mul_le_mul_right M this
      rw [e] at this
      have e2 : (4 * (h * h) + 4 * h + 1) * M = 4 * (h * h * M) + 4 * (h * M) + M := by
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    have hD : h * M < 562949953421312 := by
      have : h < 16777216 := by omega
      have := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt this) h2 (by omega : 0 < 16777216)
      omega
    generalize h * h * M = E at hlo hhi ⊢
    generalize q * q * M = A at hA hB eB hlo hhi
    generalize N * M = B at hA hB hNM
    generalize q * M = C at hC eB
    generalize h * M = D at hD hhi
    constructor <;> omega


theorem rsqrt_of (x r : Nat) (hs : sgn r = 0) (h1 : 1 ≤ bexp r) (h2 : bexp r ≤ 254) (h3 : 2 * bexp r + bexp x ≤ 450)
    (h4 : 67059721 * 2 ^ (450 - 2 * bexp r - bexp x) ≤ 67108864 * (mant r * mant r * mant x))
    (h5 : 67108864 * (mant r * mant r * mant x) ≤ 67158025 * 2 ^ (450 - 2 * bexp r - bexp x)) :
    rsqrtWithin x r = true := by
  simp [rsqrtWithin, hs, h1, h2, h3, h4, h5]

/-- ⭐ D449 §4 prediction 1 (RSQRT): the canonical value of every normal binary32 source satisfies `rsqrtWithin`
(which reads the magnitude only; `rsqrtLane` sends a negative source to the indefinite before this is reached). -/
theorem rsqrtCanon_within (x : Nat) (h1 : 1 ≤ bexp x) (h2 : bexp x ≤ 254) :
    rsqrtWithin x (rsqrtCanon x) = true := by
  have hF : frac x < 8388608 := by simp only [frac]; omega
  have hmant : mant x = 8388608 + frac x := rfl
  have hMb : 8388608 ≤ rsqrtM2 x ∧ rsqrtM2 x < 33554432 := by
    unfold rsqrtM2; split <;> omega
  obtain ⟨hq1, hq2, hlo, hhi⟩ := rsqrt_core (rsqrtM2 x) hMb.1 hMb.2
  have hQ : rsqrtQ0 x = bsqrt (4722366482869645213696 / rsqrtM2 x) := rfl
  rw [← hQ] at hq1 hq2 hlo hhi
  have hp2 : bexp x % 2 = 0 ∨ bexp x % 2 = 1 := by omega
  by_cases hsh : rsqrtQ0 x < 16777216
  · have hc : rsqrtCanon x = (189 - (bexp x - bexp x % 2) / 2) * 8388608 + (rsqrtQ0 x - 8388608) := by
      unfold rsqrtCanon; rw [if_pos hsh]
    obtain ⟨hA, hA'⟩ := hlo hsh
    rw [hc]
    generalize hq : rsqrtQ0 x = q at hq1 hq2 hsh hA hA'
    obtain ⟨hs', he', hf'⟩ := fields0 (189 - (bexp x - bexp x % 2) / 2) (q - 8388608) (by omega) (by omega)
    have hmr : mant ((189 - (bexp x - bexp x % 2) / 2) * 8388608 + (q - 8388608)) = q := by
      simp only [mant, hf']; omega
    apply rsqrt_of
    · exact hs'
    · rw [he']; omega
    · rw [he']; omega
    · rw [he']; omega
    all_goals rw [he', hmr]
    all_goals rcases hp2 with hp | hp
    · -- even exponent: M = m, k = 72
      have hM : rsqrtM2 x = mant x := by unfold rsqrtM2; rw [if_neg (by omega)]
      rw [hM] at hA hA'
      have hk : 450 - 2 * (189 - (bexp x - bexp x % 2) / 2) - bexp x = 72 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize q * q * mant x = P at hA hA' ⊢
      omega
    · -- odd exponent: M = 2m, k = 71
      have hM : rsqrtM2 x = 2 * mant x := by unfold rsqrtM2; rw [if_pos hp]
      rw [hM, Nat.mul_left_comm (q * q) 2 (mant x)] at hA hA'
      have hk : 450 - 2 * (189 - (bexp x - bexp x % 2) / 2) - bexp x = 71 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize q * q * mant x = P at hA hA' ⊢
      omega
    · have hM : rsqrtM2 x = mant x := by unfold rsqrtM2; rw [if_neg (by omega)]
      rw [hM] at hA hA'
      have hk : 450 - 2 * (189 - (bexp x - bexp x % 2) / 2) - bexp x = 72 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize q * q * mant x = P at hA hA' ⊢
      omega
    · have hM : rsqrtM2 x = 2 * mant x := by unfold rsqrtM2; rw [if_pos hp]
      rw [hM, Nat.mul_left_comm (q * q) 2 (mant x)] at hA hA'
      have hk : 450 - 2 * (189 - (bexp x - bexp x % 2) / 2) - bexp x = 71 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize q * q * mant x = P at hA hA' ⊢
      omega
  · have hsh' : 16777216 ≤ rsqrtQ0 x := by omega
    have hc : rsqrtCanon x = (190 - (bexp x - bexp x % 2) / 2) * 8388608 + (rsqrtQ0 x / 2 - 8388608) := by
      unfold rsqrtCanon; rw [if_neg hsh]
    obtain ⟨hA, hA'⟩ := hhi hsh'
    rw [hc]
    generalize hq : rsqrtQ0 x = q at hq1 hq2 hsh hsh' hA hA'
    generalize hh : q / 2 = h at hA hA'
    have hh1 : 8388608 ≤ h ∧ h < 16777216 := by omega
    obtain ⟨hs', he', hf'⟩ := fields0 (190 - (bexp x - bexp x % 2) / 2) (h - 8388608) (by omega) (by omega)
    have hmr : mant ((190 - (bexp x - bexp x % 2) / 2) * 8388608 + (h - 8388608)) = h := by
      simp only [mant, hf']; omega
    apply rsqrt_of
    · exact hs'
    · rw [he']; omega
    · rw [he']; omega
    · rw [he']; omega
    all_goals rw [he', hmr]
    all_goals rcases hp2 with hp | hp
    · have hM : rsqrtM2 x = mant x := by unfold rsqrtM2; rw [if_neg (by omega)]
      rw [hM] at hA hA'
      have hk : 450 - 2 * (190 - (bexp x - bexp x % 2) / 2) - bexp x = 70 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize h * h * mant x = P at hA hA' ⊢
      omega
    · have hM : rsqrtM2 x = 2 * mant x := by unfold rsqrtM2; rw [if_pos hp]
      rw [hM, Nat.mul_left_comm (h * h) 2 (mant x)] at hA hA'
      have hk : 450 - 2 * (190 - (bexp x - bexp x % 2) / 2) - bexp x = 69 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize h * h * mant x = P at hA hA' ⊢
      omega
    · have hM : rsqrtM2 x = mant x := by unfold rsqrtM2; rw [if_neg (by omega)]
      rw [hM] at hA hA'
      have hk : 450 - 2 * (190 - (bexp x - bexp x % 2) / 2) - bexp x = 70 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize h * h * mant x = P at hA hA' ⊢
      omega
    · have hM : rsqrtM2 x = 2 * mant x := by unfold rsqrtM2; rw [if_pos hp]
      rw [hM, Nat.mul_left_comm (h * h) 2 (mant x)] at hA hA'
      have hk : 450 - 2 * (190 - (bexp x - bexp x % 2) / 2) - bexp x = 69 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize h * h * mant x = P at hA hA' ⊢
      omega

/-! ## The lanes in a register (D449 (b3b))

The seven forms' step arms (`Op.vrcp`, `VexOp.vexrcp`, `VexOp.vexrcp256`) write `boundPacked` (every binary32 lane of the
source through the lane function) or `boundScalar` (lane 0 only, bits 127:32 kept). Both are written over `Nat` so that
"each lane of the result is the lane function of the source's lane" is a theorem `omega` closes (`boundPacked_lanes`,
`boundScalar_lanes`), given that a lane function returns a binary32 pattern (`rcpLane_lt`, `rsqrtLane_lt`). -/

/-- One binary32 lane of RCP* (`false`) or RSQRT* (`true`). -/
def boundLaneN : Bool → Nat → Nat
  | false, x => rcpLane x
  | true, x => rsqrtLane x

theorem or_lt (x : Nat) (hx : x < 4294967296) : x ||| 4194304 < 4294967296 := by
  have h32 : (4294967296 : Nat) = 2 ^ 32 := by decide
  rw [h32] at hx ⊢
  exact Nat.or_lt_two_pow hx (by decide)

theorem rcpCanon_lt (x : Nat) (hx : x < 4294967296) : rcpCanon x < 4294967296 := by
  have hsb : sgn x ≤ 1 := by simp only [sgn]; omega
  have hF : frac x < 8388608 := by simp only [frac]; omega
  have hmant : mant x = 8388608 + frac x := rfl
  by_cases hf0 : frac x = 0
  · by_cases hE3 : bexp x ≤ 253
    · have hc : rcpCanon x = sgn x * 2147483648 + (254 - bexp x) * 8388608 := by
        unfold rcpCanon; rw [if_pos hf0, if_pos hE3]
      rw [hc]; omega
    · have hc : rcpCanon x = sgn x * 2147483648 := by
        unfold rcpCanon; rw [if_pos hf0, if_neg hE3]
      rw [hc]; omega
  · by_cases hE : bexp x ≤ 252
    · have hc : rcpCanon x
          = sgn x * 2147483648 + (253 - bexp x) * 8388608 + (140737488355328 / mant x - 8388608) := by
        unfold rcpCanon; rw [if_neg hf0, if_pos hE]
      have hq := (quot_bounds (mant x) (by omega) (by omega)).2.1
      rw [hc]
      generalize 140737488355328 / mant x = q at hq ⊢
      omega
    · have hc : rcpCanon x = sgn x * 2147483648 := by
        unfold rcpCanon; rw [if_neg hf0, if_neg hE]
      rw [hc]; omega

theorem rsqrtCanon_lt (x : Nat) : rsqrtCanon x < 4294967296 := by
  have hF : frac x < 8388608 := by simp only [frac]; omega
  have hmant : mant x = 8388608 + frac x := rfl
  have hMb : 8388608 ≤ rsqrtM2 x ∧ rsqrtM2 x < 33554432 := by
    unfold rsqrtM2; split <;> omega
  obtain ⟨_, hq2, _, _⟩ := rsqrt_core (rsqrtM2 x) hMb.1 hMb.2
  have hQ : rsqrtQ0 x = bsqrt (4722366482869645213696 / rsqrtM2 x) := rfl
  rw [← hQ] at hq2
  by_cases hsh : rsqrtQ0 x < 16777216
  · have hc : rsqrtCanon x = (189 - (bexp x - bexp x % 2) / 2) * 8388608 + (rsqrtQ0 x - 8388608) := by
      unfold rsqrtCanon; rw [if_pos hsh]
    rw [hc]
    generalize rsqrtQ0 x = q at hsh ⊢
    omega
  · have hc : rsqrtCanon x = (190 - (bexp x - bexp x % 2) / 2) * 8388608 + (rsqrtQ0 x / 2 - 8388608) := by
      unfold rsqrtCanon; rw [if_neg hsh]
    rw [hc]
    generalize rsqrtQ0 x = q at hq2 ⊢
    omega

/-- The RCP lane returns a binary32 pattern. -/
theorem rcpLane_lt (x : Nat) (hx : x < 4294967296) : rcpLane x < 4294967296 := by
  have hsb : sgn x ≤ 1 := by simp only [sgn]; omega
  unfold rcpLane
  by_cases h0 : bexp x = 0
  · rw [if_pos h0]; omega
  · rw [if_neg h0]
    by_cases h255 : bexp x = 255
    · rw [if_pos h255]
      by_cases hf : frac x = 0
      · rw [if_pos hf]; omega
      · rw [if_neg hf]; exact or_lt x hx
    · rw [if_neg h255]; exact rcpCanon_lt x hx

/-- The RSQRT lane returns a binary32 pattern. -/
theorem rsqrtLane_lt (x : Nat) (hx : x < 4294967296) : rsqrtLane x < 4294967296 := by
  have hsb : sgn x ≤ 1 := by simp only [sgn]; omega
  unfold rsqrtLane
  by_cases h0 : bexp x = 0
  · rw [if_pos h0]; omega
  · rw [if_neg h0]
    by_cases h255 : bexp x = 255
    · rw [if_pos h255]
      by_cases hf : frac x = 0
      · rw [if_pos hf]
        by_cases hs : sgn x = 0
        · rw [if_pos hs]; omega
        · rw [if_neg hs]; omega
      · rw [if_neg hf]; exact or_lt x hx
    · rw [if_neg h255]
      by_cases hs : sgn x = 1
      · rw [if_pos hs]; omega
      · rw [if_neg hs]; exact rsqrtCanon_lt x

theorem boundLaneN_lt (rsq : Bool) (x : Nat) (hx : x < 4294967296) : boundLaneN rsq x < 4294967296 := by
  cases rsq
  · exact rcpLane_lt x hx
  · exact rsqrtLane_lt x hx

/-- RCPPS / RSQRTPS (and their VEX forms, per 128-bit half): each of the four binary32 lanes through the lane function. -/
def boundPacked (rsq : Bool) (x : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (boundLaneN rsq (x.toNat % 4294967296)
    + 4294967296 * boundLaneN rsq (x.toNat / 4294967296 % 4294967296)
    + 18446744073709551616 * boundLaneN rsq (x.toNat / 18446744073709551616 % 4294967296)
    + 79228162514264337593543950336 * boundLaneN rsq (x.toNat / 79228162514264337593543950336 % 4294967296))

/-- RCPSS / RSQRTSS: lane 0 through the lane function, bits 127:32 from `up` (the legacy destination). -/
def boundScalar (rsq : Bool) (up src : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (up.toNat / 4294967296 * 4294967296 + boundLaneN rsq (src.toNat % 4294967296))

/-- ⭐ D449 (b3b): each lane of `boundPacked` is the lane function of the source's lane, no lane carrying into the next. -/
theorem boundPacked_lanes (rsq : Bool) (x : BitVec 128) :
    (boundPacked rsq x).toNat % 4294967296 = boundLaneN rsq (x.toNat % 4294967296)
    ∧ (boundPacked rsq x).toNat / 4294967296 % 4294967296
        = boundLaneN rsq (x.toNat / 4294967296 % 4294967296)
    ∧ (boundPacked rsq x).toNat / 18446744073709551616 % 4294967296
        = boundLaneN rsq (x.toNat / 18446744073709551616 % 4294967296)
    ∧ (boundPacked rsq x).toNat / 79228162514264337593543950336
        = boundLaneN rsq (x.toNat / 79228162514264337593543950336 % 4294967296) := by
  have h0 := boundLaneN_lt rsq (x.toNat % 4294967296) (Nat.mod_lt _ (by decide))
  have h1 := boundLaneN_lt rsq (x.toNat / 4294967296 % 4294967296) (Nat.mod_lt _ (by decide))
  have h2 := boundLaneN_lt rsq (x.toNat / 18446744073709551616 % 4294967296) (Nat.mod_lt _ (by decide))
  have h3 := boundLaneN_lt rsq (x.toNat / 79228162514264337593543950336 % 4294967296) (Nat.mod_lt _ (by decide))
  simp only [boundPacked, BitVec.toNat_ofNat, Nat.reducePow]
  generalize boundLaneN rsq (x.toNat % 4294967296) = a at h0 ⊢
  generalize boundLaneN rsq (x.toNat / 4294967296 % 4294967296) = b at h1 ⊢
  generalize boundLaneN rsq (x.toNat / 18446744073709551616 % 4294967296) = c at h2 ⊢
  generalize boundLaneN rsq (x.toNat / 79228162514264337593543950336 % 4294967296) = d at h3 ⊢
  omega

/-- ⭐ D449 (b3b): `boundScalar`'s lane 0 is the lane function of the source's lane 0, and bits 127:32 are `up`'s. -/
theorem boundScalar_lanes (rsq : Bool) (up src : BitVec 128) :
    (boundScalar rsq up src).toNat % 4294967296 = boundLaneN rsq (src.toNat % 4294967296)
    ∧ (boundScalar rsq up src).toNat / 4294967296 = up.toNat / 4294967296 := by
  have h0 := boundLaneN_lt rsq (src.toNat % 4294967296) (Nat.mod_lt _ (by decide))
  have hu := up.isLt
  simp only [boundScalar, BitVec.toNat_ofNat, Nat.reducePow] at hu ⊢
  generalize boundLaneN rsq (src.toNat % 4294967296) = a at h0 ⊢
  generalize up.toNat = u at hu ⊢
  omega

end X86.Bound
