import X86.Bound
/-
# X86.Bound14 — D543 (Z3-C10b, row 246): VRCP14 and VRSQRT14 on the T-bound tier at the SDM's strict 2^-14

The SDM bounds VRCP14PD/PS and VRSQRT14PD/PS ("the maximum relative error for this approximation is less than 2^-14")
and defines no value, which is D449's tier: the model claims a bound, never a value. This module states, over bit
patterns as `Nat`s and with no real numbers, the claim (`rcp14Within32/64`, `rsqrt14Within32/64`, strict as the SDM is),
the canonical values (D449 §3 (A) per format: binary32 reuses `X86.Bound`'s, binary64 has its own fields and
constructions, D543 §2 and step (a)), and the theorem that every CLAIMED source's canonical value satisfies the claim,
on the three standard axioms.

The lanes (`rcp14Lane32` …) return `none` where D543 §2 HALTS: a denormal source above the "very small denormal" row,
and VRCP14's underflow region, where the SDM states no bound. Every other source is EXACT (§1's special cases) or
CLAIMED.

⚠️ binary64's RSQRT doubles the significand at an EVEN biased exponent (bias + p − 1 = 1075 is odd), binary32's at an
ODD one (150 is even): D543 §2, measured by step (a) on all 2,046 exponents.

LANE. Personal lane, public sources only (SDM Vol. 2C VRCP14PD, VRCP14PS, VRSQRT14PD, VRSQRT14PS).
-/
namespace X86.Bound14
open X86.Bound

/-! ## binary32: the claim at 2^-14, on `X86.Bound`'s fields and canonical values -/

/-- D543 §2: `r` a normal of `x`'s sign with |r·x − 1| < 2^-14, i.e. 16383·2^k < 16384·P < 16385·2^k, P the product of
the two significands and r·x = P·2^-k. -/
def rcp14Within32 (x r : Nat) : Bool :=
  sgn r == sgn x && decide (1 ≤ bexp r) && decide (bexp r ≤ 254) && decide (bexp r + bexp x ≤ 300)
    && decide (16383 * 2 ^ (300 - bexp r - bexp x) < 16384 * (mant r * mant x))
    && decide (16384 * (mant r * mant x) < 16385 * 2 ^ (300 - bexp r - bexp x))

theorem rcp14_of32 (x r : Nat) (hs : sgn r = sgn x) (h1 : 1 ≤ bexp r) (h2 : bexp r ≤ 254)
    (h3 : bexp r + bexp x ≤ 300)
    (h4 : 16383 * 2 ^ (300 - bexp r - bexp x) < 16384 * (mant r * mant x))
    (h5 : 16384 * (mant r * mant x) < 16385 * 2 ^ (300 - bexp r - bexp x)) : rcp14Within32 x r = true := by
  simp [rcp14Within32, hs, h1, h2, h3, h4, h5]

/-- ⭐ D543 P4 (RCP14, binary32): every CLAIMED source (a normal with |x| ≤ 2^126) has its canonical value inside the
strict bound. -/
theorem rcp14Canon32_within (x : Nat) (hx : x < 4294967296) (h1 : 1 ≤ bexp x)
    (hc : bexp x ≤ 252 ∨ (bexp x = 253 ∧ frac x = 0)) : rcp14Within32 x (rcpCanon x) = true := by
  have hsb : sgn x ≤ 1 := by simp only [sgn]; omega
  have hF : frac x < 8388608 := by simp only [frac]; omega
  have hmant : mant x = 8388608 + frac x := rfl
  by_cases hf0 : frac x = 0
  · -- a power of two: the exact reciprocal, P = 2^46 at k = 46
    have hE3 : bexp x ≤ 253 := by omega
    have hc' : rcpCanon x = sgn x * 2147483648 + (254 - bexp x) * 8388608 + 0 := by
      unfold rcpCanon; rw [if_pos hf0, if_pos hE3, Nat.add_zero]
    obtain ⟨hs', he', hf', _⟩ := fields (sgn x) (254 - bexp x) 0 hsb (by omega) (by omega)
    have hmr : mant (sgn x * 2147483648 + (254 - bexp x) * 8388608 + 0) = 8388608 := by
      simp only [mant, hf']
    have hk : 300 - (254 - bexp x) - bexp x = 46 := by omega
    have hp : (2 : Nat) ^ 46 = 70368744177664 := by simp only [Nat.reducePow]
    rw [hc']
    apply rcp14_of32
    · exact hs'
    · rw [he']; omega
    · rw [he']; omega
    · rw [he']; omega
    · rw [he', hmr, hk, hp, hmant, hf0]; omega
    · rw [he', hmr, hk, hp, hmant, hf0]; omega
  · -- the general case: q = ⌊2^47 / m⌋, P = q·m at k = 47, 2^47 − m < P ≤ 2^47
    have hE2 : bexp x ≤ 252 := by omega
    have hm1 : 8388608 < mant x := by omega
    have hm2 : mant x < 16777216 := by omega
    obtain ⟨hq1, hq2, hq3, hq4⟩ := quot_bounds (mant x) hm1 hm2
    have hc' : rcpCanon x = sgn x * 2147483648 + (253 - bexp x) * 8388608
        + (140737488355328 / mant x - 8388608) := by
      unfold rcpCanon; rw [if_neg hf0, if_pos hE2]
    rw [hc']
    generalize hq : 140737488355328 / mant x = q at hq1 hq2 hq3 hq4 ⊢
    obtain ⟨hs', he', hf', _⟩ := fields (sgn x) (253 - bexp x) (q - 8388608) hsb (by omega) (by omega)
    have hmr : mant (sgn x * 2147483648 + (253 - bexp x) * 8388608 + (q - 8388608)) = q := by
      simp only [mant, hf']; omega
    have hk : 300 - (253 - bexp x) - bexp x = 47 := by omega
    have hp : (2 : Nat) ^ 47 = 140737488355328 := by simp only [Nat.reducePow]
    apply rcp14_of32
    · exact hs'
    · rw [he']; omega
    · rw [he']; omega
    · rw [he']; omega
    · rw [he', hmr, hk, hp]
      generalize q * mant x = P at hq3 hq4 ⊢
      omega
    · rw [he', hmr, hk, hp]
      generalize q * mant x = P at hq3 hq4 ⊢
      omega

/-- D543 §2: `r` a positive normal with (1 − 2^-14)² < r²·x < (1 + 2^-14)², i.e. 16383²·2^k < 2^28·P < 16385²·2^k with
P = m_r²·m_x and r²·x = P·2^-k. -/
def rsqrt14Within32 (x r : Nat) : Bool :=
  sgn r == 0 && decide (1 ≤ bexp r) && decide (bexp r ≤ 254) && decide (2 * bexp r + bexp x ≤ 450)
    && decide (268402689 * 2 ^ (450 - 2 * bexp r - bexp x) < 268435456 * (mant r * mant r * mant x))
    && decide (268435456 * (mant r * mant r * mant x) < 268468225 * 2 ^ (450 - 2 * bexp r - bexp x))

theorem rsqrt14_of32 (x r : Nat) (hs : sgn r = 0) (h1 : 1 ≤ bexp r) (h2 : bexp r ≤ 254)
    (h3 : 2 * bexp r + bexp x ≤ 450)
    (h4 : 268402689 * 2 ^ (450 - 2 * bexp r - bexp x) < 268435456 * (mant r * mant r * mant x))
    (h5 : 268435456 * (mant r * mant r * mant x) < 268468225 * 2 ^ (450 - 2 * bexp r - bexp x)) :
    rsqrt14Within32 x r = true := by
  simp [rsqrt14Within32, hs, h1, h2, h3, h4, h5]

/-- The core of the strict RSQRT bound over the even-exponent significand `M ∈ [2^23, 2^25)` (D449's `rsqrt_core` with
the SDM's 2^-14 for its 3·2^-13): q0 = ⌊√⌊2^72/M⌋⌋, and q0²·M (or 4⌊q0/2⌋²·M) lies in ((1 − 2^-14)²·2^72, 2^72]. -/
theorem rsqrt14_core32 (M : Nat) (h1 : 8388608 ≤ M) (h2 : M < 33554432) :
    (bsqrt (4722366482869645213696 / M) < 16777216 →
        268402689 * 4722366482869645213696 < 268435456 * (bsqrt (4722366482869645213696 / M)
          * bsqrt (4722366482869645213696 / M) * M)
        ∧ bsqrt (4722366482869645213696 / M) * bsqrt (4722366482869645213696 / M) * M
          ≤ 4722366482869645213696)
    ∧ (16777216 ≤ bsqrt (4722366482869645213696 / M) →
        268402689 * 4722366482869645213696 < 268435456 * (4 * (bsqrt (4722366482869645213696 / M) / 2
          * (bsqrt (4722366482869645213696 / M) / 2) * M))
        ∧ 4 * (bsqrt (4722366482869645213696 / M) / 2 * (bsqrt (4722366482869645213696 / M) / 2) * M)
          ≤ 4722366482869645213696) := by
  have hM : 0 < M := by omega
  generalize hN : 4722366482869645213696 / M = N
  have hd := Nat.div_add_mod 4722366482869645213696 M
  have hr := Nat.mod_lt 4722366482869645213696 hM
  rw [hN] at hd
  obtain ⟨hs1, hs2⟩ := sqrt_bounds N
  generalize hq : bsqrt N = q at hs1 hs2 ⊢
  have hNhi : N < 562949953421313 := by
    rw [← hN]; exact (Nat.div_lt_iff_lt_mul hM).2 (by omega)
  have hq2 : q < 33554432 := by
    refine Nat.lt_of_not_le (fun h => ?_)
    have := Nat.mul_le_mul h h
    omega
  have hNM : N * M = M * N := Nat.mul_comm N M
  have hA : q * q * M ≤ N * M := Nat.mul_le_mul_right M hs1
  have hB : N * M < (q * q + 2 * q + 1) * M := Nat.mul_lt_mul_of_pos_right hs2 hM
  have eB : (q * q + 2 * q + 1) * M = q * q * M + 2 * (q * M) + M := by
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hC : q * M < 1125899906842624 := by
    have := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hq2) h2 (by omega : 0 < 33554432)
    omega
  refine ⟨fun _ => ?_, fun h16 => ?_⟩
  · generalize q * q * M = A at hA hB eB ⊢
    generalize N * M = B at hA hB hNM ⊢
    generalize q * M = C at hC eB ⊢
    constructor <;> omega
  · generalize hh : q / 2 = h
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

/-- ⭐ D543 P4 (RSQRT14, binary32): every positive normal source's canonical value (`X86.Bound.rsqrtCanon`) is inside
the strict bound. (The predicate reads the magnitude only; the lane sends a negative source to the indefinite first.) -/
theorem rsqrt14Canon32_within (x : Nat) (h1 : 1 ≤ bexp x) (h2 : bexp x ≤ 254) :
    rsqrt14Within32 x (rsqrtCanon x) = true := by
  have hF : frac x < 8388608 := by simp only [frac]; omega
  have hmant : mant x = 8388608 + frac x := rfl
  have hMb : 8388608 ≤ rsqrtM2 x ∧ rsqrtM2 x < 33554432 := by
    unfold rsqrtM2; split <;> omega
  obtain ⟨_, hq2, _, _⟩ := rsqrt_core (rsqrtM2 x) hMb.1 hMb.2
  obtain ⟨hlo, hhi⟩ := rsqrt14_core32 (rsqrtM2 x) hMb.1 hMb.2
  have hq1 : 8388608 ≤ rsqrtQ0 x := (rsqrt_core (rsqrtM2 x) hMb.1 hMb.2).1
  have hQ : rsqrtQ0 x = bsqrt (4722366482869645213696 / rsqrtM2 x) := rfl
  rw [← hQ] at hq2 hlo hhi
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
    apply rsqrt14_of32
    · exact hs'
    · rw [he']; omega
    · rw [he']; omega
    · rw [he']; omega
    all_goals rw [he', hmr]
    all_goals rcases hp2 with hp | hp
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
    apply rsqrt14_of32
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

/-! ## binary64: its own fields (D543 §2: `X86.Bound`'s are binary32's) -/

/-- The sign, biased exponent, fraction and 53-bit significand of a binary64 pattern `x < 2^64`. -/
def sgn64 (x : Nat) : Nat := x / 9223372036854775808
def bexp64 (x : Nat) : Nat := (x / 4503599627370496) % 2048
def frac64 (x : Nat) : Nat := x % 4503599627370496
def mant64 (x : Nat) : Nat := 4503599627370496 + frac64 x

theorem fields64 (sb e f : Nat) (_hs : sb ≤ 1) (he : e < 2048) (hf : f < 4503599627370496) :
    sgn64 (sb * 9223372036854775808 + e * 4503599627370496 + f) = sb
      ∧ bexp64 (sb * 9223372036854775808 + e * 4503599627370496 + f) = e
      ∧ frac64 (sb * 9223372036854775808 + e * 4503599627370496 + f) = f := by
  simp only [sgn64, bexp64, frac64]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem fields064 (e f : Nat) (he : e < 2048) (hf : f < 4503599627370496) :
    sgn64 (e * 4503599627370496 + f) = 0 ∧ bexp64 (e * 4503599627370496 + f) = e
      ∧ frac64 (e * 4503599627370496 + f) = f := by
  simp only [sgn64, bexp64, frac64]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The truncated quotient of 2^105 by a significand strictly between 2^52 and 2^53 is a 53-bit significand, and it
misses 2^105 by less than the divisor. -/
theorem quot_bounds64 (m : Nat) (h1 : 4503599627370496 < m) (h2 : m < 9007199254740992) :
    4503599627370496 ≤ 40564819207303340847894502572032 / m
      ∧ 40564819207303340847894502572032 / m < 9007199254740992
      ∧ 40564819207303340847894502572032 / m * m ≤ 40564819207303340847894502572032
      ∧ 40564819207303340847894502572032 < 40564819207303340847894502572032 / m * m + m := by
  have hm : 0 < m := by omega
  have hd := Nat.div_add_mod 40564819207303340847894502572032 m
  have hr := Nat.mod_lt 40564819207303340847894502572032 hm
  refine ⟨(Nat.le_div_iff_mul_le hm).2 (by omega), (Nat.div_lt_iff_lt_mul hm).2 (by omega), ?_, ?_⟩
  · rw [Nat.mul_comm]; omega
  · rw [Nat.mul_comm]; omega

/-- D543 §2, binary64: `r` a normal of `x`'s sign with |r·x − 1| < 2^-14 (k = 2150 − E_r − E_x). -/
def rcp14Within64 (x r : Nat) : Bool :=
  sgn64 r == sgn64 x && decide (1 ≤ bexp64 r) && decide (bexp64 r ≤ 2046) && decide (bexp64 r + bexp64 x ≤ 2150)
    && decide (16383 * 2 ^ (2150 - bexp64 r - bexp64 x) < 16384 * (mant64 r * mant64 x))
    && decide (16384 * (mant64 r * mant64 x) < 16385 * 2 ^ (2150 - bexp64 r - bexp64 x))

/-- D543 §2 (A), binary64 RCP14 on the claimed region: exact at a power of two (biased 2046 − E), else ⌊2^105 / m⌋ at
biased 2045 − E. -/
def rcp14Canon64 (x : Nat) : Nat :=
  let s := sgn64 x * 9223372036854775808
  if frac64 x = 0 then s + (2046 - bexp64 x) * 4503599627370496
  else s + (2045 - bexp64 x) * 4503599627370496 + (40564819207303340847894502572032 / mant64 x - 4503599627370496)

theorem rcp14_of64 (x r : Nat) (hs : sgn64 r = sgn64 x) (h1 : 1 ≤ bexp64 r) (h2 : bexp64 r ≤ 2046)
    (h3 : bexp64 r + bexp64 x ≤ 2150)
    (h4 : 16383 * 2 ^ (2150 - bexp64 r - bexp64 x) < 16384 * (mant64 r * mant64 x))
    (h5 : 16384 * (mant64 r * mant64 x) < 16385 * 2 ^ (2150 - bexp64 r - bexp64 x)) :
    rcp14Within64 x r = true := by
  simp [rcp14Within64, hs, h1, h2, h3, h4, h5]

/-- ⭐ D543 P4 (RCP14, binary64): every CLAIMED source (a normal with |x| ≤ 2^1022) has its canonical value inside the
strict bound. -/
theorem rcp14Canon64_within (x : Nat) (hx : x < 18446744073709551616) (h1 : 1 ≤ bexp64 x)
    (hc : bexp64 x ≤ 2044 ∨ (bexp64 x = 2045 ∧ frac64 x = 0)) : rcp14Within64 x (rcp14Canon64 x) = true := by
  have hsb : sgn64 x ≤ 1 := by simp only [sgn64]; omega
  have hF : frac64 x < 4503599627370496 := by simp only [frac64]; omega
  have hmant : mant64 x = 4503599627370496 + frac64 x := rfl
  by_cases hf0 : frac64 x = 0
  · -- a power of two: P = 2^104 at k = 104
    have hc' : rcp14Canon64 x = sgn64 x * 9223372036854775808 + (2046 - bexp64 x) * 4503599627370496 + 0 := by
      unfold rcp14Canon64; rw [if_pos hf0, Nat.add_zero]
    obtain ⟨hs', he', hf'⟩ := fields64 (sgn64 x) (2046 - bexp64 x) 0 hsb (by omega) (by omega)
    have hmr : mant64 (sgn64 x * 9223372036854775808 + (2046 - bexp64 x) * 4503599627370496 + 0)
        = 4503599627370496 := by
      simp only [mant64, hf']
    have hk : 2150 - (2046 - bexp64 x) - bexp64 x = 104 := by omega
    have hp : (2 : Nat) ^ 104 = 20282409603651670423947251286016 := by simp only [Nat.reducePow]
    rw [hc']
    apply rcp14_of64
    · exact hs'
    · rw [he']; omega
    · rw [he']; omega
    · rw [he']; omega
    · rw [he', hmr, hk, hp, hmant, hf0]; omega
    · rw [he', hmr, hk, hp, hmant, hf0]; omega
  · -- the general case: q = ⌊2^105 / m⌋, P = q·m at k = 105
    have hE2 : bexp64 x ≤ 2044 := by omega
    have hm1 : 4503599627370496 < mant64 x := by omega
    have hm2 : mant64 x < 9007199254740992 := by omega
    obtain ⟨hq1, hq2, hq3, hq4⟩ := quot_bounds64 (mant64 x) hm1 hm2
    have hc' : rcp14Canon64 x = sgn64 x * 9223372036854775808 + (2045 - bexp64 x) * 4503599627370496
        + (40564819207303340847894502572032 / mant64 x - 4503599627370496) := by
      unfold rcp14Canon64; rw [if_neg hf0]
    rw [hc']
    generalize hq : 40564819207303340847894502572032 / mant64 x = q at hq1 hq2 hq3 hq4 ⊢
    obtain ⟨hs', he', hf'⟩ := fields64 (sgn64 x) (2045 - bexp64 x) (q - 4503599627370496) hsb (by omega) (by omega)
    have hmr : mant64 (sgn64 x * 9223372036854775808 + (2045 - bexp64 x) * 4503599627370496
        + (q - 4503599627370496)) = q := by
      simp only [mant64, hf']; omega
    have hk : 2150 - (2045 - bexp64 x) - bexp64 x = 105 := by omega
    have hp : (2 : Nat) ^ 105 = 40564819207303340847894502572032 := by simp only [Nat.reducePow]
    apply rcp14_of64
    · exact hs'
    · rw [he']; omega
    · rw [he']; omega
    · rw [he']; omega
    · rw [he', hmr, hk, hp]
      generalize q * mant64 x = P at hq3 hq4 ⊢
      omega
    · rw [he', hmr, hk, hp]
      generalize q * mant64 x = P at hq3 hq4 ⊢
      omega

/-- D543 §2, binary64: `r` a positive normal with (1 − 2^-14)² < r²·x < (1 + 2^-14)² (k = 3225 − 2·E_r − E_x). -/
def rsqrt14Within64 (x r : Nat) : Bool :=
  sgn64 r == 0 && decide (1 ≤ bexp64 r) && decide (bexp64 r ≤ 2046) && decide (2 * bexp64 r + bexp64 x ≤ 3225)
    && decide (268402689 * 2 ^ (3225 - 2 * bexp64 r - bexp64 x) < 268435456 * (mant64 r * mant64 r * mant64 x))
    && decide (268435456 * (mant64 r * mant64 r * mant64 x) < 268468225 * 2 ^ (3225 - 2 * bexp64 r - bexp64 x))

/-- The even-exponent significand, binary64: m doubled at an EVEN biased exponent (bias + p − 1 = 1075 is odd). -/
def rsqrtM2_64 (x : Nat) : Nat := if bexp64 x % 2 = 0 then 2 * mant64 x else mant64 x
/-- ⌊√⌊2^158 / m2⌋⌋, between 2^52 and 2^53 inclusive (step (a): the radicand from c ≥ 3p − 1, c even). -/
def rsqrtQ0_64 (x : Nat) : Nat := bsqrt (365375409332725729550921208179070754913983135744 / rsqrtM2_64 x)

/-- D543 §2 (A), binary64 RSQRT14 of a positive normal: q0, or ⌊q0/2⌋ one binade up when q0 = 2^53, at biased exponent
1534 − ⌈E/2⌉ (step (a)'s derivation; binary32's analogue is D449's 189 − ⌊E/2⌋). -/
def rsqrt14Canon64 (x : Nat) : Nat :=
  if rsqrtQ0_64 x < 9007199254740992 then
    (1534 - (bexp64 x + 1) / 2) * 4503599627370496 + (rsqrtQ0_64 x - 4503599627370496)
  else (1535 - (bexp64 x + 1) / 2) * 4503599627370496 + (rsqrtQ0_64 x / 2 - 4503599627370496)

theorem rsqrt14_of64 (x r : Nat) (hs : sgn64 r = 0) (h1 : 1 ≤ bexp64 r) (h2 : bexp64 r ≤ 2046)
    (h3 : 2 * bexp64 r + bexp64 x ≤ 3225)
    (h4 : 268402689 * 2 ^ (3225 - 2 * bexp64 r - bexp64 x) < 268435456 * (mant64 r * mant64 r * mant64 x))
    (h5 : 268435456 * (mant64 r * mant64 r * mant64 x) < 268468225 * 2 ^ (3225 - 2 * bexp64 r - bexp64 x)) :
    rsqrt14Within64 x r = true := by
  simp [rsqrt14Within64, hs, h1, h2, h3, h4, h5]

/-- The core of the binary64 RSQRT bound over `M ∈ [2^52, 2^54)`: q0 = ⌊√⌊2^158/M⌋⌋ lies in [2^52, 2^53], and q0²·M
(or 4⌊q0/2⌋²·M when q0 = 2^53) lies in ((1 − 2^-14)²·2^158, 2^158]. -/
theorem rsqrt14_core64 (M : Nat) (h1 : 4503599627370496 ≤ M) (h2 : M < 18014398509481984) :
    4503599627370496 ≤ bsqrt (365375409332725729550921208179070754913983135744 / M)
    ∧ bsqrt (365375409332725729550921208179070754913983135744 / M) ≤ 9007199254740992
    ∧ (bsqrt (365375409332725729550921208179070754913983135744 / M) < 9007199254740992 →
        268402689 * 365375409332725729550921208179070754913983135744
          < 268435456 * (bsqrt (365375409332725729550921208179070754913983135744 / M)
            * bsqrt (365375409332725729550921208179070754913983135744 / M) * M)
        ∧ bsqrt (365375409332725729550921208179070754913983135744 / M)
            * bsqrt (365375409332725729550921208179070754913983135744 / M) * M
          ≤ 365375409332725729550921208179070754913983135744)
    ∧ (9007199254740992 ≤ bsqrt (365375409332725729550921208179070754913983135744 / M) →
        268402689 * 365375409332725729550921208179070754913983135744
          < 268435456 * (4 * (bsqrt (365375409332725729550921208179070754913983135744 / M) / 2
            * (bsqrt (365375409332725729550921208179070754913983135744 / M) / 2) * M))
        ∧ 4 * (bsqrt (365375409332725729550921208179070754913983135744 / M) / 2
            * (bsqrt (365375409332725729550921208179070754913983135744 / M) / 2) * M)
          ≤ 365375409332725729550921208179070754913983135744) := by
  have hM : 0 < M := by omega
  generalize hN : 365375409332725729550921208179070754913983135744 / M = N
  have hd := Nat.div_add_mod 365375409332725729550921208179070754913983135744 M
  have hr := Nat.mod_lt 365375409332725729550921208179070754913983135744 hM
  rw [hN] at hd
  have hNlo : 20282409603651670423947251286016 ≤ N := by
    rw [← hN]; exact (Nat.le_div_iff_mul_le hM).2 (by omega)
  have hNhi : N < 81129638414606681695789005144065 := by
    rw [← hN]; exact (Nat.div_lt_iff_lt_mul hM).2 (by omega)
  obtain ⟨hs1, hs2⟩ := sqrt_bounds N
  generalize hq : bsqrt N = q at hs1 hs2 ⊢
  -- q ≤ 2^53: else q² ≥ (2^53 + 1)² > 2^106 ≥ N
  have hq2 : q ≤ 9007199254740992 := by
    refine Nat.le_of_not_lt (fun h => ?_)
    have h' : 9007199254740993 ≤ q := h
    have := Nat.mul_le_mul h' h'
    omega
  -- q ≥ 2^52: else (q + 1)² ≤ 2^104 ≤ N
  have hq1 : 4503599627370496 ≤ q := by
    refine Nat.le_of_not_lt (fun h => ?_)
    have h' : q + 1 ≤ 4503599627370496 := h
    have := Nat.mul_le_mul h' h'
    have e : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  have hNM : N * M = M * N := Nat.mul_comm N M
  have hA : q * q * M ≤ N * M := Nat.mul_le_mul_right M hs1
  have hB : N * M < (q * q + 2 * q + 1) * M := Nat.mul_lt_mul_of_pos_right hs2 hM
  have eB : (q * q + 2 * q + 1) * M = q * q * M + 2 * (q * M) + M := by
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hC : q * M < 162259276829213363391578010288128 := by
    have := Nat.mul_lt_mul_of_le_of_lt hq2 h2 (by omega : 0 < 9007199254740992)
    omega
  refine ⟨hq1, hq2, fun _ => ?_, fun h16 => ?_⟩
  · generalize q * q * M = A at hA hB eB ⊢
    generalize N * M = B at hA hB hNM ⊢
    generalize q * M = C at hC eB ⊢
    constructor <;> omega
  · generalize hh : q / 2 = h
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
    have hD : h * M < 81129638414606681695789005144064 := by
      have : h ≤ 4503599627370496 := by omega
      have := Nat.mul_lt_mul_of_le_of_lt this h2 (by omega : 0 < 4503599627370496)
      omega
    generalize h * h * M = E at hlo hhi ⊢
    generalize q * q * M = A at hA hB eB hlo hhi
    generalize N * M = B at hA hB hNM
    generalize q * M = C at hC eB
    generalize h * M = D at hD hhi
    constructor <;> omega

/-- ⭐ D543 P4 (RSQRT14, binary64): every positive normal source's canonical value is inside the strict bound. -/
theorem rsqrt14Canon64_within (x : Nat) (h1 : 1 ≤ bexp64 x) (h2 : bexp64 x ≤ 2046) :
    rsqrt14Within64 x (rsqrt14Canon64 x) = true := by
  have hF : frac64 x < 4503599627370496 := by simp only [frac64]; omega
  have hmant : mant64 x = 4503599627370496 + frac64 x := rfl
  have hMb : 4503599627370496 ≤ rsqrtM2_64 x ∧ rsqrtM2_64 x < 18014398509481984 := by
    unfold rsqrtM2_64; split <;> omega
  obtain ⟨hq1, hq2, hlo, hhi⟩ := rsqrt14_core64 (rsqrtM2_64 x) hMb.1 hMb.2
  have hQ : rsqrtQ0_64 x = bsqrt (365375409332725729550921208179070754913983135744 / rsqrtM2_64 x) := rfl
  rw [← hQ] at hq1 hq2 hlo hhi
  have hp2 : bexp64 x % 2 = 0 ∨ bexp64 x % 2 = 1 := by omega
  by_cases hsh : rsqrtQ0_64 x < 9007199254740992
  · have hc : rsqrt14Canon64 x
        = (1534 - (bexp64 x + 1) / 2) * 4503599627370496 + (rsqrtQ0_64 x - 4503599627370496) := by
      unfold rsqrt14Canon64; rw [if_pos hsh]
    obtain ⟨hA, hA'⟩ := hlo hsh
    rw [hc]
    generalize hq : rsqrtQ0_64 x = q at hq1 hq2 hsh hA hA'
    obtain ⟨hs', he', hf'⟩ := fields064 (1534 - (bexp64 x + 1) / 2) (q - 4503599627370496) (by omega) (by omega)
    have hmr : mant64 ((1534 - (bexp64 x + 1) / 2) * 4503599627370496 + (q - 4503599627370496)) = q := by
      simp only [mant64, hf']; omega
    apply rsqrt14_of64
    · exact hs'
    · rw [he']; omega
    · rw [he']; omega
    · rw [he']; omega
    all_goals rw [he', hmr]
    all_goals rcases hp2 with hp | hp
    · -- even E: M = 2m, k = 157
      have hM : rsqrtM2_64 x = 2 * mant64 x := by unfold rsqrtM2_64; rw [if_pos hp]
      rw [hM, Nat.mul_left_comm (q * q) 2 (mant64 x)] at hA hA'
      have hk : 3225 - 2 * (1534 - (bexp64 x + 1) / 2) - bexp64 x = 157 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize q * q * mant64 x = P at hA hA' ⊢
      omega
    · -- odd E: M = m, k = 158
      have hM : rsqrtM2_64 x = mant64 x := by unfold rsqrtM2_64; rw [if_neg (by omega)]
      rw [hM] at hA hA'
      have hk : 3225 - 2 * (1534 - (bexp64 x + 1) / 2) - bexp64 x = 158 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize q * q * mant64 x = P at hA hA' ⊢
      omega
    · have hM : rsqrtM2_64 x = 2 * mant64 x := by unfold rsqrtM2_64; rw [if_pos hp]
      rw [hM, Nat.mul_left_comm (q * q) 2 (mant64 x)] at hA hA'
      have hk : 3225 - 2 * (1534 - (bexp64 x + 1) / 2) - bexp64 x = 157 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize q * q * mant64 x = P at hA hA' ⊢
      omega
    · have hM : rsqrtM2_64 x = mant64 x := by unfold rsqrtM2_64; rw [if_neg (by omega)]
      rw [hM] at hA hA'
      have hk : 3225 - 2 * (1534 - (bexp64 x + 1) / 2) - bexp64 x = 158 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize q * q * mant64 x = P at hA hA' ⊢
      omega
  · have hsh' : 9007199254740992 ≤ rsqrtQ0_64 x := by omega
    have hc : rsqrt14Canon64 x
        = (1535 - (bexp64 x + 1) / 2) * 4503599627370496 + (rsqrtQ0_64 x / 2 - 4503599627370496) := by
      unfold rsqrt14Canon64; rw [if_neg hsh]
    obtain ⟨hA, hA'⟩ := hhi hsh'
    rw [hc]
    generalize hq : rsqrtQ0_64 x = q at hq1 hq2 hsh hsh' hA hA'
    generalize hh : q / 2 = h at hA hA'
    have hh1 : 4503599627370496 ≤ h ∧ h < 9007199254740992 := by omega
    obtain ⟨hs', he', hf'⟩ := fields064 (1535 - (bexp64 x + 1) / 2) (h - 4503599627370496) (by omega) (by omega)
    have hmr : mant64 ((1535 - (bexp64 x + 1) / 2) * 4503599627370496 + (h - 4503599627370496)) = h := by
      simp only [mant64, hf']; omega
    apply rsqrt14_of64
    · exact hs'
    · rw [he']; omega
    · rw [he']; omega
    · rw [he']; omega
    all_goals rw [he', hmr]
    all_goals rcases hp2 with hp | hp
    · have hM : rsqrtM2_64 x = 2 * mant64 x := by unfold rsqrtM2_64; rw [if_pos hp]
      rw [hM, Nat.mul_left_comm (h * h) 2 (mant64 x)] at hA hA'
      have hk : 3225 - 2 * (1535 - (bexp64 x + 1) / 2) - bexp64 x = 155 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize h * h * mant64 x = P at hA hA' ⊢
      omega
    · have hM : rsqrtM2_64 x = mant64 x := by unfold rsqrtM2_64; rw [if_neg (by omega)]
      rw [hM] at hA hA'
      have hk : 3225 - 2 * (1535 - (bexp64 x + 1) / 2) - bexp64 x = 156 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize h * h * mant64 x = P at hA hA' ⊢
      omega
    · have hM : rsqrtM2_64 x = 2 * mant64 x := by unfold rsqrtM2_64; rw [if_pos hp]
      rw [hM, Nat.mul_left_comm (h * h) 2 (mant64 x)] at hA hA'
      have hk : 3225 - 2 * (1535 - (bexp64 x + 1) / 2) - bexp64 x = 155 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize h * h * mant64 x = P at hA hA' ⊢
      omega
    · have hM : rsqrtM2_64 x = mant64 x := by unfold rsqrtM2_64; rw [if_neg (by omega)]
      rw [hM] at hA hA'
      have hk : 3225 - 2 * (1535 - (bexp64 x + 1) / 2) - bexp64 x = 156 := by omega
      rw [hk]; simp only [Nat.reducePow]
      generalize h * h * mant64 x = P at hA hA' ⊢
      omega

/-! ## The lanes (D543 §1-§2): EXACT special cases, the CLAIMED canonical value, `none` where the model HALTS -/

/-- VRCP14PS, one binary32 lane: ±0 and every denormal up to 2^-128 give ∞ of its sign (the SDM's "very small
denormal" row); ±∞ gives ±0 (unstated: §3 P3 reads it); a NaN its QNaN; a CLAIMED normal (|x| ≤ 2^126) the canonical
value; any other denormal, and the underflow region (|x| > 2^126), HALT. -/
def rcp14Lane32 (x : Nat) : Option Nat :=
  if bexp x = 0 then
    (if frac x ≤ 2097152 then some (sgn x * 2147483648 + 255 * 8388608) else none)
  else if bexp x = 255 then some (if frac x = 0 then sgn x * 2147483648 else x ||| 4194304)
  else if bexp x ≤ 252 ∨ (bexp x = 253 ∧ frac x = 0) then some (rcpCanon x)
  else none

/-- VRCP14PD, one binary64 lane: as `rcp14Lane32` at binary64 (the very-small row 2^-1024, the claimed |x| ≤ 2^1022). -/
def rcp14Lane64 (x : Nat) : Option Nat :=
  if bexp64 x = 0 then
    (if frac64 x ≤ 1125899906842624 then some (sgn64 x * 9223372036854775808 + 2047 * 4503599627370496) else none)
  else if bexp64 x = 2047 then
    some (if frac64 x = 0 then sgn64 x * 9223372036854775808 else x ||| 2251799813685248)
  else if bexp64 x ≤ 2044 ∨ (bexp64 x = 2045 ∧ frac64 x = 0) then some (rcp14Canon64 x)
  else none

/-- VRSQRT14PS, one binary32 lane: ±0 gives ∞ of its sign; a negative value other than −0 (a negative denormal and −∞
included) the indefinite `0xFFC00000`; +∞ gives +0; a NaN its QNaN; a positive normal the canonical value; a positive
denormal HALTS. -/
def rsqrt14Lane32 (x : Nat) : Option Nat :=
  if bexp x = 0 then
    (if frac x = 0 then some (sgn x * 2147483648 + 255 * 8388608)
     else if sgn x = 1 then some 0xFFC00000 else none)
  else if bexp x = 255 then
    some (if frac x = 0 then (if sgn x = 0 then 0 else 0xFFC00000) else x ||| 4194304)
  else if sgn x = 1 then some 0xFFC00000
  else some (rsqrtCanon x)

/-- VRSQRT14PD, one binary64 lane: as `rsqrt14Lane32` at binary64 (the indefinite `0xFFF8000000000000`). -/
def rsqrt14Lane64 (x : Nat) : Option Nat :=
  if bexp64 x = 0 then
    (if frac64 x = 0 then some (sgn64 x * 9223372036854775808 + 2047 * 4503599627370496)
     else if sgn64 x = 1 then some 0xFFF8000000000000 else none)
  else if bexp64 x = 2047 then
    some (if frac64 x = 0 then (if sgn64 x = 0 then 0 else 0xFFF8000000000000) else x ||| 2251799813685248)
  else if sgn64 x = 1 then some 0xFFF8000000000000
  else some (rsqrt14Canon64 x)

/-- One lane: RCP14 (`rsq = false`) or RSQRT14, binary64 (`dbl = true`) or binary32. -/
def lane14 : Bool → Bool → Nat → Option Nat
  | false, false, x => rcp14Lane32 x
  | false, true, x => rcp14Lane64 x
  | true, false, x => rsqrt14Lane32 x
  | true, true, x => rsqrt14Lane64 x

/-- D543 §2: the first `n` lanes (64 bits wide at binary64, 32 at binary32) of `v`, each through `lane14`, packed;
`none` if ANY lane halts, and the step then halts. -/
def bound14Vec (rsq dbl : Bool) (n v : Nat) : Option Nat :=
  let w := if dbl then 64 else 32
  (List.range n).foldl (fun acc j => acc.bind fun a =>
    (lane14 rsq dbl (v / 2 ^ (w * j) % 2 ^ w)).map fun r => a + r * 2 ^ (w * j)) (some 0)

/-! ## P4 part (b): every lane value is a pattern of its format (D543 §7), the premise of the lane equation -/

theorem or_lt64 (x : Nat) (hx : x < 18446744073709551616) : x ||| 2251799813685248 < 18446744073709551616 := by
  have h64 : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
  rw [h64] at hx ⊢
  exact Nat.or_lt_two_pow hx (by decide)

theorem rcp14Canon64_lt (x : Nat) (hx : x < 18446744073709551616) (h1 : 1 ≤ bexp64 x)
    (_hc : bexp64 x ≤ 2044 ∨ (bexp64 x = 2045 ∧ frac64 x = 0)) : rcp14Canon64 x < 18446744073709551616 := by
  have hsb : sgn64 x ≤ 1 := by simp only [sgn64]; omega
  have hF : frac64 x < 4503599627370496 := by simp only [frac64]; omega
  by_cases hf0 : frac64 x = 0
  · have hc' : rcp14Canon64 x = sgn64 x * 9223372036854775808 + (2046 - bexp64 x) * 4503599627370496 := by
      unfold rcp14Canon64; rw [if_pos hf0]
    rw [hc']; omega
  · have hq := (quot_bounds64 (mant64 x) (by simp only [mant64]; omega) (by simp only [mant64]; omega)).2.1
    have hc' : rcp14Canon64 x = sgn64 x * 9223372036854775808 + (2045 - bexp64 x) * 4503599627370496
        + (40564819207303340847894502572032 / mant64 x - 4503599627370496) := by
      unfold rcp14Canon64; rw [if_neg hf0]
    rw [hc']
    generalize 40564819207303340847894502572032 / mant64 x = q at hq ⊢
    omega

theorem rsqrt14Canon64_lt (x : Nat) (h1 : 1 ≤ bexp64 x) (h2 : bexp64 x ≤ 2046) :
    rsqrt14Canon64 x < 18446744073709551616 := by
  have hF : frac64 x < 4503599627370496 := by simp only [frac64]; omega
  have hMb : 4503599627370496 ≤ rsqrtM2_64 x ∧ rsqrtM2_64 x < 18014398509481984 := by
    unfold rsqrtM2_64; simp only [mant64]; split <;> omega
  obtain ⟨hq1, hq2, _, _⟩ := rsqrt14_core64 (rsqrtM2_64 x) hMb.1 hMb.2
  have hQ : rsqrtQ0_64 x = bsqrt (365375409332725729550921208179070754913983135744 / rsqrtM2_64 x) := rfl
  rw [← hQ] at hq1 hq2
  unfold rsqrt14Canon64
  split <;> omega

theorem rcp14Lane32_lt (x r : Nat) (hx : x < 4294967296) (h : rcp14Lane32 x = some r) : r < 4294967296 := by
  have hsb : sgn x ≤ 1 := by simp only [sgn]; omega
  unfold rcp14Lane32 at h
  split at h
  · split at h
    · cases h; omega
    · cases h
  · split at h
    · cases h
      split
      · omega
      · exact or_lt x hx
    · split at h
      · cases h; exact rcpCanon_lt x hx
      · cases h

theorem rcp14Lane64_lt (x r : Nat) (hx : x < 18446744073709551616) (h : rcp14Lane64 x = some r) :
    r < 18446744073709551616 := by
  have hsb : sgn64 x ≤ 1 := by simp only [sgn64]; omega
  unfold rcp14Lane64 at h
  split at h
  · split at h
    · cases h; omega
    · cases h
  · split at h
    · cases h
      split
      · omega
      · exact or_lt64 x hx
    · split at h
      · rename_i h0 _ hc
        cases h; exact rcp14Canon64_lt x hx (by omega) hc
      · cases h

theorem rsqrt14Lane32_lt (x r : Nat) (hx : x < 4294967296) (h : rsqrt14Lane32 x = some r) : r < 4294967296 := by
  have hsb : sgn x ≤ 1 := by simp only [sgn]; omega
  unfold rsqrt14Lane32 at h
  split at h
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h
  · split at h
    · cases h
      split
      · split <;> omega
      · exact or_lt x hx
    · split at h
      · cases h; omega
      · cases h; exact rsqrtCanon_lt x

theorem rsqrt14Lane64_lt (x r : Nat) (hx : x < 18446744073709551616) (h : rsqrt14Lane64 x = some r) :
    r < 18446744073709551616 := by
  have hsb : sgn64 x ≤ 1 := by simp only [sgn64]; omega
  have hE : bexp64 x < 2048 := by simp only [bexp64]; omega
  unfold rsqrt14Lane64 at h
  split at h
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h
  · split at h
    · cases h
      split
      · split <;> omega
      · exact or_lt64 x hx
    · split at h
      · cases h; omega
      · rename_i h0 h255 _
        cases h; exact rsqrt14Canon64_lt x (by omega) (by omega)

/-- Every lane value fits its format's width. -/
theorem lane14_lt (rsq dbl : Bool) (x r : Nat) (hx : x < 2 ^ (if dbl then 64 else 32))
    (h : lane14 rsq dbl x = some r) : r < 2 ^ (if dbl then 64 else 32) := by
  cases rsq <;> cases dbl <;> simp only [lane14, ite_true, ite_false, Bool.false_eq_true, Nat.reducePow] at h hx ⊢
  · exact rcp14Lane32_lt x r hx h
  · exact rcp14Lane64_lt x r hx h
  · exact rsqrt14Lane32_lt x r hx h
  · exact rsqrt14Lane64_lt x r hx h

/-! ## P4 part (b), second half: the lane equation over `bound14Vec`'s fold (D543 §7) -/

theorem lane_split (a X P Q : Nat) (hP : 0 < P) : (a + X * Q * P) / P % Q = a / P % Q := by
  rw [Nat.add_mul_div_right _ _ hP, Nat.add_mul_mod_self_right]

theorem lane_top (a l P Q : Nat) (hP : 0 < P) (ha : a < P) (hl : l < Q) : (a + l * P) / P % Q = l := by
  rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mod_eq_of_lt hl]

theorem lane_bound (a l P Q : Nat) (ha : a < P) (hl : l < Q) : a + l * P < Q * P := by
  have h := Nat.mul_le_mul_right P (show l + 1 ≤ Q from hl)
  rw [Nat.succ_mul] at h
  omega

theorem bound14Vec_succ (rsq dbl : Bool) (n v : Nat) :
    bound14Vec rsq dbl (n + 1) v = (bound14Vec rsq dbl n v).bind fun a =>
      (lane14 rsq dbl (v / 2 ^ ((if dbl then 64 else 32) * n) % 2 ^ (if dbl then 64 else 32))).map
        fun r => a + r * 2 ^ ((if dbl then 64 else 32) * n) := by
  simp only [bound14Vec, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- ⭐ D543 P4 (b): when `bound14Vec` writes a value, every lane j < n of it is `lane14` of the source's lane j (no lane
carries into the next), and the value fits n lanes. -/
theorem bound14Vec_lanes (rsq dbl : Bool) (v : Nat) : ∀ (n r : Nat), bound14Vec rsq dbl n v = some r →
    r < 2 ^ ((if dbl then 64 else 32) * n) ∧ ∀ j, j < n →
      lane14 rsq dbl (v / 2 ^ ((if dbl then 64 else 32) * j) % 2 ^ (if dbl then 64 else 32))
        = some (r / 2 ^ ((if dbl then 64 else 32) * j) % 2 ^ (if dbl then 64 else 32)) := by
  intro n
  induction n with
  | zero =>
    intro r h
    simp only [bound14Vec, List.range_zero, List.foldl_nil, Option.some.injEq] at h
    subst h
    exact ⟨Nat.two_pow_pos _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro r h
    rw [bound14Vec_succ] at h
    generalize hW : (if dbl then 64 else 32) = W at h ih ⊢
    cases ha : bound14Vec rsq dbl n v with
    | none => rw [ha] at h; simp at h
    | some a =>
      rw [ha] at h
      cases hl : lane14 rsq dbl (v / 2 ^ (W * n) % 2 ^ W) with
      | none => simp [hl] at h
      | some l =>
        simp only [hl, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨ha1, ha2⟩ := ih a ha
        have hl1 : l < 2 ^ W := by
          have hlt := lane14_lt rsq dbl (v / 2 ^ (W * n) % 2 ^ W) l
          rw [hW] at hlt
          exact hlt (Nat.mod_lt _ (Nat.two_pow_pos W)) hl
        have hP : ∀ k, 0 < 2 ^ k := fun k => Nat.two_pow_pos k
        refine ⟨?_, fun j hj => ?_⟩
        · rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (W * n)) (2 ^ W)]
          exact lane_bound a l _ _ ha1 hl1
        · by_cases hjn : j < n
          · have e : 2 ^ (W * n) = 2 ^ (W * (n - j - 1)) * 2 ^ W * 2 ^ (W * j) := by
              rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.mul_succ, ← Nat.mul_add]
              congr 2
              omega
            rw [e, ← Nat.mul_assoc, ← Nat.mul_assoc, lane_split a _ _ _ (hP _)]
            exact ha2 j hjn
          · have hj' : j = n := by omega
            subst hj'
            rw [lane_top a l _ _ (hP _) ha1 hl1]
            exact hl

end X86.Bound14
