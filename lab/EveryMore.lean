import EveryLemmas
/-! Row 504 (d): one lemma or two for each rule. A DRAFT: the job prints what does not elaborate. -/
open X86
namespace Moved.Static
/-! MOD: a count taken modulo 2^k does not read the top bit. -/
theorem in_mod {w k : Nat} (a : BitVec w) (h : k < w) : (numTop.In a).toNat % 2 ^ k = a.toNat % 2 ^ k := by
  have e := congrArg BitVec.toNat (in_low (n := k) a h); simpa only [BitVec.toNat_setWidth] using e
theorem out_mod {w k : Nat} (a : BitVec w) (h : k < w) : (numTop.Out a).toNat % 2 ^ k = a.toNat % 2 ^ k := by
  have e := congrArg BitVec.toNat (out_low (n := k) a h); simpa only [BitVec.toNat_setWidth] using e
theorem count_in (sz : Size) (c : BitVec 8) : Flags.shiftCount sz (numTop.In c) = Flags.shiftCount sz c := by
  cases sz <;> first | exact in_mod (k := 5) c (by decide) | exact in_mod (k := 6) c (by decide)
theorem count_out (sz : Size) (c : BitVec 8) : Flags.shiftCount sz (numTop.Out c) = Flags.shiftCount sz c := by
  cases sz <;> first | exact out_mod (k := 5) c (by decide) | exact out_mod (k := 6) c (by decide)
theorem mshift_in (c : BitVec 8) (d : BitVec 64) : mshiftByte (numTop.In c).toNat d = mshiftByte c.toNat d := by
  unfold mshiftByte; rw [show (numTop.In c).toNat % 64 = c.toNat % 64 from in_mod (k := 6) c (by decide)]
theorem mshift_out (c : BitVec 8) (d : BitVec 64) : mshiftByte (numTop.Out c).toNat d = mshiftByte c.toNat d := by
  unfold mshiftByte; rw [show (numTop.Out c).toNat % 64 = c.toNat % 64 from out_mod (k := 6) c (by decide)]
/-! CUT-WRITE and LOW-HALF: a slice below the top bit. -/
theorem in_ext {w s n : Nat} (a : BitVec w) (h : s + n < w) : (numTop.In a).extractLsb' s n = a.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', in_bit _ _ (by omega)]
theorem out_ext {w s n : Nat} (a : BitVec w) (h : s + n < w) : (numTop.Out a).extractLsb' s n = a.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', out_bit _ _ (by omega)]
theorem ext_gone {w s n : Nat} (a : BitVec w) (h : w ≤ s) : a.extractLsb' s n = 0#n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_of_ge _ _ (by omega)]; simp
theorem evex128 (s : Cpu) (r : ZReg) (v : BitVec 512) : s.setZmmEvex .l128 r (numTop.Out v) = s.setZmmEvex .l128 r v := by
  cases r <;> simp only [Cpu.setZmmEvex, out_ext v (show 0 + 128 < 512 by decide)]
theorem evex256 (s : Cpu) (r : ZReg) (v : BitVec 512) : s.setZmmEvex .l256 r (numTop.Out v) = s.setZmmEvex .l256 r v := by
  cases r <;> simp only [Cpu.setZmmEvex, out_ext v (show 0 + 128 < 512 by decide), out_ext v (show 128 + 128 < 512 by decide), out_ext v (show 0 + 256 < 512 by decide)]
theorem write256 (s : Cpu) (a : BitVec 64) (v : BitVec 512) : s.writeEvex .l256 a (numTop.Out v) = s.writeEvex .l256 a v := by
  simp only [Cpu.writeEvex, out_ext v (show 0 + 128 < 512 by decide), out_ext v (show 128 + 128 < 512 by decide)]
/-- `n` bytes written read the low `8 n` bits. -/
theorem writeN_low (n : Nat) : ∀ (m : Mem) (a : BitVec 64) (x y : Val), x.setWidth (8 * n) = y.setWidth (8 * n) → m.writeN a x n = m.writeN a y n := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro m a x y h
    have h1 : x.setWidth 8 = y.setWidth 8 := by
      have e := congrArg (fun z => z.setWidth 8) h
      simpa only [BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 8 * (n + 1) by omega)] using e
    show (m.write a (x.setWidth 8)).writeN (a + 1) (x >>> 8) n = (m.write a (y.setWidth 8)).writeN (a + 1) (y >>> 8) n
    rw [h1]; exact ih _ _ _ _ (low_shr (by rw [show 8 + 8 * n = 8 * (n + 1) by omega]; exact h))
theorem write_out_w (s : Cpu) (a : BitVec 64) (v : Val) : s.writeMem .w a (numTop.Out v) = s.writeMem .w a v :=
  congrArg (fun m => { s with mem := m }) (writeN_low 2 _ _ _ _ (out_low v (by decide)))
theorem write_out_d (s : Cpu) (a : BitVec 64) (v : Val) : s.writeMem .d a (numTop.Out v) = s.writeMem .d a v :=
  congrArg (fun m => { s with mem := m }) (writeN_low 4 _ _ _ _ (out_low v (by decide)))
/-! ONE-BIT: the overflow flag reads the sign of the 1 alone. -/
theorem sub_one_in (sz : Size) (a r : Val) : Flags.subOF sz a (numBv.In 1) r = Flags.subOF sz a 1 r := by
  unfold Flags.subOF; rw [show Value.msb sz (numBv.In 1) = Value.msb sz 1 by cases sz <;> decide]
theorem sub_one_out (sz : Size) (a r : Val) : Flags.subOF sz a (numBv.Out 1) r = Flags.subOF sz a 1 r := by
  unfold Flags.subOF; rw [show Value.msb sz (numBv.Out 1) = Value.msb sz 1 by cases sz <;> decide]
theorem add_one_in (sz : Size) (a r : Val) : Flags.addOF sz a (numBv.In 1) r = Flags.addOF sz a 1 r := by
  unfold Flags.addOF; rw [show Value.msb sz (numBv.In 1) = Value.msb sz 1 by cases sz <;> decide]
theorem add_one_out (sz : Size) (a r : Val) : Flags.addOF sz a (numBv.Out 1) r = Flags.addOF sz a 1 r := by
  unfold Flags.addOF; rw [show Value.msb sz (numBv.Out 1) = Value.msb sz 1 by cases sz <;> decide]
/-! CALLEE-LOW and SIGN: every field of a binary32, and of a binary64 all but the sign, stands below bit 63. -/
theorem in_and {w : Nat} (x c : BitVec w) (h : c.toNat < 2 ^ (w - 1)) : numTop.In x &&& c = x &&& c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  -- `numTop.In` is reducible and an `&&&` itself, so each side is named
  rw [show (numTop.In x &&& c).getLsbD i = ((numTop.In x).getLsbD i && c.getLsbD i) by rw [BitVec.getLsbD_and], show (x &&& c).getLsbD i = (x.getLsbD i && c.getLsbD i) by rw [BitVec.getLsbD_and]]
  by_cases k : i < w - 1
  · rw [in_bit _ _ k]
  · rw [show c.getLsbD i = false from Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
theorem out_and {w : Nat} (x c : BitVec w) (h : c.toNat < 2 ^ (w - 1)) : numTop.Out x &&& c = x &&& c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  -- `numTop.In` is reducible and an `&&&` itself, so each side is named
  rw [show (numTop.Out x &&& c).getLsbD i = ((numTop.Out x).getLsbD i && c.getLsbD i) by rw [BitVec.getLsbD_and], show (x &&& c).getLsbD i = (x.getLsbD i && c.getLsbD i) by rw [BitVec.getLsbD_and]]
  by_cases k : i < w - 1
  · rw [out_bit _ _ (by omega)]
  · rw [show c.getLsbD i = false from Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
end Moved.Static
