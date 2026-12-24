import Moved.Prove
/-! Row 474: the rows of D713's table that no state of the drive (D725) ever reads otherwise, subtractions apart, each as a theorem.
`Same.N.in` / `Same.N.out`: the definition with the number N moved = the definition. `Hyp.f`: the condition on f's arguments under which a row of f holds. `Calls.f.g.k`: the k-th call of f, in g, keeps it. -/
open X86 Moved.Static
set_option maxRecDepth 100000
set_option maxHeartbeats 200000

theorem bits_lt (sz : Size) : sz.bits < 128 := by cases sz <;> decide
theorem half_lt (l : EvexLen) : l.bits / 2 < 512 := by cases l <;> decide
theorem if_lt (b : Bool) : (if b = true then 64 else 32) < 128 := by cases b <;> decide
theorem if_lt' (b : Bool) : (if b = true then 64 else 32) < 512 := by cases b <;> decide
theorem bytes_lt (sz : Size) : sz.bytes < 2 ^ (64 - 1) := by cases sz <;> decide
theorem popCountN_le (v : Val) (n : Nat) : Value.popCountN v n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Value.popCountN]; split <;> omega
theorem clzN_le (v : Val) (n : Nat) : Value.clzN v n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Value.clzN]; split <;> omega
theorem ctzN_le (v : Val) (n : Nat) : Value.ctzN v n ≤ n := by
  induction n generalizing v with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Value.ctzN]; have := ih (v >>> 1); split <;> omega
theorem small {k b : Nat} (h : k ≤ b) (hb : b < 128) : k < 2 ^ (64 - 1) := by
  have : (128 : Nat) < 2 ^ (64 - 1) := by decide
  omega

theorem idx_le (rev : Bool) (sz : Size) (a : Val) : (if rev = true then Value.bitScanReverse sz a else Value.bitScanForward sz a) ≤ sz.bits := by
  split
  · rw [Value.bitScanReverse]; omega
  · exact ctzN_le _ _

/-! ## a widening from a size, a kind or an `if`: at every argument -/
same_row 117 in' by exact widen _ (bits_lt _)
same_row 119 in' by exact widen _ (bits_lt _)
same_row 123 in' by exact widen _ (bits_lt _)
same_row 2647 in' by exact widen _ (bits_lt _)
same_row 2651 in' by exact widen _ (bits_lt _)
same_row 2687 in' by exact widen _ (bits_lt _)
same_row 3627 in' by exact widen _ (bits_lt _)
same_row 5771 in' by exact widen _ (bits_lt _)
same_row 5777 in' by exact widen _ (bits_lt _)
same_row 5779 in' by exact widen _ (bits_lt _)
same_row 1789 in' by exact widen _ (if_lt _)
same_row 1913 in' by exact widen _ (if_lt _)
same_row 2253 in' by exact widen _ (if_lt _)
same_row 2623 in' by exact widen _ (if_lt _)
same_row 2639 in' by exact widen _ (if_lt _)
same_row 4751 in' by exact widen _ (if_lt _)
same_row 5833 in' by exact widen _ (if_lt _)
same_row 4085 in' by exact widen _ (if_lt' _)
same_row 3585 in' by exact widen _ (half_lt _)
same_row 3587 in' by exact widen _ (half_lt _)
same_row 3317 in' by exact widen _ (by decide)
same_row 4945 in' by exact widen _ (by decide)
same_row 4999 in' by exact widen _ (by decide)

/-! ## one bit under a mask of 1 -/
same_row 71 in' by exact one_bit _ (by decide)
same_row 889 in' by exact one_bit _ (by decide)
same_row 5845 in' by exact one_bit _ (by decide)

/-! ## a count -/
same_row 221 in' by exact ofNat_small _ (small (popCountN_le _ _) (bits_lt _))
same_row 223 in' by exact ofNat_small _ (small (clzN_le _ _) (bits_lt _))
same_row 225 in' by exact ofNat_small _ (small (ctzN_le _ _) (bits_lt _))
same_row 403 in' by exact ofNat_small _ (bytes_lt _)
same_row 499 in' by exact ofNat_small _ (bytes_lt _)
same_row 529 in' by exact ofNat_small _ (bytes_lt _)
same_row 435 in' by
  exact ofNat_small _ (small (idx_le _ _ _) (bits_lt _))

/-- Eight byte differences, and four of them. -/
theorem byte_diff (p q : Nat) (hp : p < 256) (hq : q < 256) : (if q ≤ p then p - q else q - p) ≤ 255 := by split <;> omega
same_row 1433 in' by exact ofNat_small _ (Nat.lt_of_le_of_lt (byte_diff _ _ (BitVec.isLt _) (BitVec.isLt _)) (by decide))
theorem sad_lt (f g : Nat → Nat) (hf : ∀ k, f k < 256) (hg : ∀ k, g k < 256) :
    (List.range 4).foldl (fun t k => t + (if f k ≥ g k then f k - g k else g k - f k)) 0 < 2 ^ (128 - 1) := by
  have h := foldl_sum 255 (fun k => if f k ≥ g k then f k - g k else g k - f k) (fun k => byte_diff _ _ (hf k) (hg k)) (List.range 4) 0
  exact Nat.lt_of_le_of_lt h (by decide)
same_row 1767 in' by exact ofNat_small _ (sad_lt _ _ (fun _ => BitVec.isLt _) (fun _ => BitVec.isLt _))
theorem min_pair (wd : Nat → Nat) (h : ∀ i, wd i < 65536) :
    ((List.range 8).foldl (fun (b : Nat × Nat) i => if wd i < b.1 then (wd i, i) else b) (wd 0, 0)).1
      + ((List.range 8).foldl (fun (b : Nat × Nat) i => if wd i < b.1 then (wd i, i) else b) (wd 0, 0)).2 * 65536 < 2 ^ (128 - 1) := by
  have gen : ∀ (l : List Nat) (b : Nat × Nat), (∀ i ∈ l, i < 8) → b.1 < 65536 ∧ b.2 < 8 →
      (l.foldl (fun (b : Nat × Nat) i => if wd i < b.1 then (wd i, i) else b) b).1 < 65536 ∧ (l.foldl (fun (b : Nat × Nat) i => if wd i < b.1 then (wd i, i) else b) b).2 < 8 := by
    intro l
    induction l with
    | nil => exact fun b _ hb => hb
    | cons x l ih =>
      intro b hl hb
      refine ih _ (fun i hi => hl i (List.mem_cons_of_mem _ hi)) ?_
      show (if wd x < b.1 then (wd x, x) else b).1 < 65536 ∧ (if wd x < b.1 then (wd x, x) else b).2 < 8
      by_cases c : wd x < b.1
      · rw [if_pos c]; exact ⟨h x, hl x (List.mem_cons_self ..)⟩
      · rw [if_neg c]; exact hb
  have a := gen (List.range 8) (wd 0, 0) (fun i hi => List.mem_range.mp hi) ⟨h 0, Nat.zero_lt_succ _⟩
  have : (2 : Nat) ^ (128 - 1) = 170141183460469231731687303715884105728 := by decide
  omega
same_row 1743 in' by exact ofNat_small _ (min_pair _ (fun _ => BitVec.isLt _))
theorem lz_fst (p : Nat → Bool) (l : List Nat) (b : Nat × Bool) :
    (l.foldl (fun (acc : Nat × Bool) i => if acc.2 = true then acc else if p i = true then (acc.1, true) else (acc.1 + 1, false)) b).1 ≤ b.1 + l.length := by
  induction l generalizing b with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    refine Nat.le_trans (ih _) ?_
    simp only [List.length_cons]
    split
    · omega
    · split <;> simp only <;> omega
same_row 4443 in' by exact ofNat_small _ (Nat.lt_of_le_of_lt (lz_fst _ _ _) (by decide))
same_row 4129 in' by exact ofNat_small _ (by cases dbl <;> decide)

/-! ## the top lane of a vector is a count: at every argument -/
theorem lz32 (x : BitVec 32) : (lzcnt32 x).getLsbD 31 = false := by
  refine Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (m := 32) ?_ (by decide))
  rw [lzcnt32, BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (lz_fst _ _ _) (by decide))
theorem sad64 (x y : BitVec 64) : (vsadLane x y).getLsbD 63 = false := by
  have key : ∀ (l : List Nat) (a : BitVec 64), a.toNat + l.length * 255 < 2 ^ 63 →
      (l.foldl (fun acc i => acc + BitVec.ofNat 64 (if (y.extractLsb' (8 * i) 8).toNat ≤ (x.extractLsb' (8 * i) 8).toNat
        then (x.extractLsb' (8 * i) 8).toNat - (y.extractLsb' (8 * i) 8).toNat else (y.extractLsb' (8 * i) 8).toNat - (x.extractLsb' (8 * i) 8).toNat)) a).toNat < 2 ^ 63 := by
    intro l
    induction l with
    | nil => intro a h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
    | cons i l ih =>
      intro a h
      have d := byte_diff (x.extractLsb' (8 * i) 8).toNat (y.extractLsb' (8 * i) 8).toNat (BitVec.isLt _) (BitVec.isLt _)
      simp only [List.length_cons] at h
      refine ih _ ?_
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      revert d
      generalize (if (y.extractLsb' (8 * i) 8).toNat ≤ (x.extractLsb' (8 * i) 8).toNat
        then (x.extractLsb' (8 * i) 8).toNat - (y.extractLsb' (8 * i) 8).toNat else (y.extractLsb' (8 * i) 8).toNat - (x.extractLsb' (8 * i) 8).toNat) = t
      intro d
      omega
  exact Nat.testBit_lt_two_pow (key (List.range 8) 0 (by decide))

theorem lanes32 (f : BitVec 32 → BitVec 32) (a : BitVec 128) : vlanes1 32 f a =
    ((((0 ||| (f (a.extractLsb' (0 * 32) 32)).setWidth 128 <<< (0 * 32)) ||| (f (a.extractLsb' (1 * 32) 32)).setWidth 128 <<< (1 * 32))
      ||| (f (a.extractLsb' (2 * 32) 32)).setWidth 128 <<< (2 * 32)) ||| (f (a.extractLsb' (3 * 32) 32)).setWidth 128 <<< (3 * 32)) := rfl
theorem lanes64 (f : BitVec 64 → BitVec 64 → BitVec 64) (a b : BitVec 128) : vlanes 64 f a b =
    ((0 ||| (f (a.extractLsb' (0 * 64) 64) (b.extractLsb' (0 * 64) 64)).setWidth 128 <<< (0 * 64))
      ||| (f (a.extractLsb' (1 * 64) 64) (b.extractLsb' (1 * 64) 64)).setWidth 128 <<< (1 * 64)) := rfl
theorem lz_top (a : BitVec 128) : numTop.In (vlanes1 32 lzcnt32 a) = vlanes1 32 lzcnt32 a := by
  refine top_bit _ ?_
  rw [lanes32]
  simp [show ∀ x, (lzcnt32 x)[31] = false from fun x => by rw [← BitVec.getLsbD_eq_getElem]; exact lz32 x]
theorem sad_top (a b : BitVec 128) : numTop.In (vlanes 64 vsadLane a b) = vlanes 64 vsadLane a b := by
  refine top_bit _ ?_
  rw [lanes64]
  simp [show ∀ x y, (vsadLane x y)[63] = false from fun x y => by rw [← BitVec.getLsbD_eq_getElem]; exact sad64 x y]
same_row 3695 in' by exact lz_top _
same_row 3697 in' by exact lz_top _
same_row 1159 in' by exact sad_top _ _

same_axioms
