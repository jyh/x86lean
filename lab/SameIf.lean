import Moved.Prove
/-! Row 474, second part: the rows that hold under a condition on the arguments, the condition, and every call of the definition in the model, each keeping it. -/
open X86 Moved.Static
set_option maxRecDepth 100000
set_option maxHeartbeats 200000

theorem bits_lt (sz : Size) : sz.bits < 128 := by cases sz <;> decide

/-! ## the width of a lane is a number that the caller gives -/
same_if X86.vselectAux := fun w _ _ _ _ => w < 128
same_if X86.vlanes1Aux := fun w _ _ _ => w < 128
same_if X86.vhaddAux := fun w _ _ _ => w < 128
same_if X86.vunpackAux := fun w _ _ _ _ => w < 128
same_if X86.vlanesAux := fun w _ _ _ _ => w < 128
same_if X86.vblendvAux := fun w _ _ _ _ => w < 128
same_if X86.vblendAux := fun w _ _ _ _ => w < 128
same_if X86.vshiftvAt := fun _ w _ _ => w < 128
same_if X86.vpmovxAux := fun _ _ t _ _ => t < 256
same_if X86.vpmovdnAux := fun _ _ t _ _ => t < 512
same_if X86.vperm2Aux := fun w _ _ _ _ _ => w < 512
same_if X86.vpermvAux := fun w _ _ _ _ => w < 512
same_if X86.vpmovxAux512 := fun _ _ t _ _ => t < 512
same_if X86.elemVec := fun w _ _ => w < 512
same_if X86.compressBits := fun w _ _ _ _ _ => w < 512
same_row 937 in' if_called by exact widen _ cond
same_row 967 in' if_called by exact widen _ cond
same_row 1371 in' if_called by exact widen _ cond
same_row 1555 in' if_called by exact widen _ cond
same_row 1559 in' if_called by exact widen _ cond
same_row 1569 in' if_called by exact widen _ cond
same_row 1729 in' if_called by exact widen _ cond
same_row 5895 in' if_called by exact widen _ cond
same_row 4507 in' if_called by exact widen _ cond
same_row 5855 in' if_called by exact widen _ cond
same_row 4537 in' if_called by exact widen _ cond
same_row 4621 in' if_called by exact widen _ cond
same_row 4859 in' if_called by exact widen _ cond
same_row 4847 in' if_called by exact widen _ cond
same_row 4403 in' if_called by exact widen _ cond
same_row 3281 in' if_called by
  exact ofNat_small _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) (by omega)))
/-! 3295 needs none: the value is a mask of 64 bits. -/
same_row 3295 in' by
  exact ofNat_small _ (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by decide))))

/-! ## a number that the caller gives -/
same_if X86.SoftFloat.toBinary64 := fun _ _ eb => eb < 2 ^ 62
same_if X86.gatherRule := fun _ _ _ _ _ _ _ _ scale _ => scale < 2 ^ (64 - 1)
theorem under62 (p e : Nat) (h : e < 2 ^ 62) (hp : p ≤ 31) : e + p < 2 ^ (64 - 1) := by
  have a : (2 : Nat) ^ (64 - 1) = 9223372036854775808 := by decide
  have b : (2 : Nat) ^ 62 = 4611686018427387904 := by decide
  omega
same_row 2331 in' if_called by exact ofNat_small _ (under62 _ _ cond (Nat.sub_le _ _))
same_row 5985 in' if_called by exact ofNat_small _ cond
/-! The one condition that no caller keeps, because `step` is the root: an instruction's length is a number of its own. Every encoding is 1 to 15 bytes. -/
same_if X86.step := fun i _ => i.len < 2 ^ (64 - 1)
same_row 1 in' if_called by exact ofNat_small _ cond

/-! ## an arm that no call enters -/
same_if X86.Cpu.segBase := fun _ g => g ≠ none
same_if X86.vshiftApply := fun _ w _ _ => w ≠ .w8
same_if X86.bcastEvexView := fun _ w _ => w = 32 ∨ w = 64
same_if X86.vbinFlags := fun k _ _ => k.isMinMax = true
same_row 563 in' if_called at matcher by rename_i x; cases x with | none => exact absurd rfl cond | some x => cases x <;> rfl
same_row 563 out if_called at matcher by rename_i x; cases x with | none => exact absurd rfl cond | some x => cases x <;> rfl
same_row 939 in' if_called at matcher by cases w <;> first | exact absurd rfl cond | rfl
same_row 939 out if_called at matcher by cases w <;> first | exact absurd rfl cond | rfl
same_row 941 in' if_called at matcher by cases w <;> first | exact absurd rfl cond | rfl
same_row 941 out if_called at matcher by cases w <;> first | exact absurd rfl cond | rfl
same_row 3547 in' if_called by exfalso; omega
same_row 3547 out if_called by exfalso; omega
same_row 6045 in' if_called by contradiction
same_row 6045 out if_called by contradiction

/-! The table said of this one that the bit is cut or masked before it is written. It is not: turned, it would stand in element 15 of a merge at 512 bits. No call enters the arm.
A narrowing conversion from memory comes here only under a modifier; `{1toN}` with flags is refused before, and `{er}` and `{sae}` are refused on a memory form. -/
def narrowMem : EvexOp → Bool | .cvtpkm k .. => k.narrows | _ => false
same_if X86.EvexOp.keptOld := fun e _ _ => narrowMem e = false
same_row 3587 out if_called at matcher by cases e <;> first | rfl | (simp only [narrowMem] at cond; simp [cond])
theorem halt_some (s : Cpu) (e : MsErr) : (s.halt e).ms.isSome = true := by
  unfold Cpu.halt
  split
  · next h => rw [h]; rfl
  · rfl
theorem no_narrowMem (e : EvexOp) (md : EvexMod) (s : Cpu) (nr : BitVec 64) (h1 : ¬(md.keepsFlags && e.mxcsr) = true)
    (h2 : ¬(stepEvexMod md e s nr).ms.isSome = true) : narrowMem e = false := by
  cases e <;> first
    | rfl
    | (cases md <;> first
        | exact absurd rfl h1
        | exact absurd (halt_some _ _) h2)
same_calls X86.EvexOp.keptOld by exact no_narrowMem _ _ _ _ (by assumption) (by assumption)

/-! ## cut or dropped by what is around it, at every argument -/
theorem writeN_congr (n : Nat) (m : Mem) (a : BitVec 64) (v v' : Val) (h : ∀ i, i < 8 * n → v.getLsbD i = v'.getLsbD i) : m.writeN a v n = m.writeN a v' n := by
  induction n generalizing m a v v' with
  | zero => rfl
  | succ n ih =>
    have e : v.setWidth 8 = v'.setWidth 8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, h i (by omega)]
    rw [Mem.writeN, Mem.writeN, e]
    refine ih _ _ _ _ fun i hi => ?_
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
    exact h _ (by omega)
theorem low_bits (v : Val) (i : Nat) (h : i < 63) : (numTop.In v).getLsbD i = v.getLsbD i := by
  rw [numTop.In, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  have : 1 + i < 64 := by omega
  simp [this]
theorem writeMem_low (s : Cpu) (sz : Size) (a : BitVec 64) (v : Val) (h : 8 * sz.bytes ≤ 63) : s.writeMem sz a (numTop.In v) = s.writeMem sz a v := by
  unfold Cpu.writeMem Mem.writeSize
  rw [writeN_congr _ _ _ _ v (fun i hi => low_bits v i (by omega))]
same_row 4513 in' at X86.Cpu.writeMem by exact writeMem_low _ _ _ _ (by decide)
same_row 4515 in' at X86.Cpu.writeMem by exact writeMem_low _ _ _ _ (by decide)
same_row 5953 in' by show numTop.In (BitVec.setWidth 128 (0 : BitVec 256)) = BitVec.setWidth 128 (0 : BitVec 256); decide
same_row 5957 in' by show numTop.In (BitVec.setWidth 128 ((0 : BitVec 256) >>> 128)) = BitVec.setWidth 128 ((0 : BitVec 256) >>> 128); decide
/-! The index of a string compare is 0 to 16. -/
theorem idx16 {imm : BitVec 8} {a b : BitVec 128} {la lb : Nat} {r : PcmpRes} (h : pcmpstrRule imm a b la lb = some r) : r.idx < 2 ^ (64 - 1) := by
  have le (p : Nat → Bool) : ((List.range 16).find? p).getD 16 ≤ 16 := by
    cases e : (List.range 16).find? p with
    | none => exact Nat.le_refl _
    | some j => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some e))
  unfold pcmpstrRule at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact Nat.lt_of_le_of_lt (le _) (by decide)
same_row 1931 in' at matcher by
  cases e : pcmpstrRule imm a b la lb with
  | none => rfl
  | some r => dsimp only; rw [ofNat_small (n := 64) _ (idx16 e)]
/-! The name of a form: the address in it is not read. -/
same_row 3589 in' at X86.VexOp.mnemonic by rfl
same_row 3589 out at X86.VexOp.mnemonic by rfl
same_row 3591 in' at X86.VexOp.mnemonic by rfl
same_row 3591 out at X86.VexOp.mnemonic by rfl
same_row 3593 in' at X86.VexOp.mnemonic by rfl
same_row 3593 out at X86.VexOp.mnemonic by rfl
same_row 3595 in' at X86.VexOp.mnemonic by rfl
same_row 3595 out at X86.VexOp.mnemonic by rfl

/-! ## every call keeps the condition -/
macro "keeps" : tactic => `(tactic| first | assumption | decide | omega | (split <;> decide) | (intro e; cases e) | exact bits_lt _)
same_if X86.vlanes := fun w _ _ _ => w < 128
same_if X86.vlanes1 := fun w _ _ => w < 128
same_if X86.vhadd := fun w _ _ => w < 128
same_if X86.vselect := fun w _ _ _ => w < 128
same_if X86.vunpack := fun w _ _ _ => w < 128
theorem scale_lt (c : Scale) : c.toVal.toNat < 2 ^ (64 - 1) := by cases c <;> decide
theorem low8 (x : BitVec 64) : (x &&& 255).toNat < 256 := by
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
theorem min_minmax (k : VBinKind) (h : k.vexMinM256 = true) : k.isMinMax = true := by revert h; cases k <;> decide
theorem no_w8 (op : VShiftOp) (w : VShiftW) (h : ¬(!vshiftEncodable op w) = true) : w ≠ .w8 := by
  intro e; subst e; cases op <;> exact h rfl
same_calls X86.vselectAux by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.vselect by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.vunpack by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.vlanes1Aux by keeps
same_calls X86.vlanes1 by first | keeps | (cases w <;> decide) | (cases k <;> decide) | (cases b <;> decide)
same_calls X86.vhaddAux by keeps
same_calls X86.vhadd by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.vunpackAux by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.vlanesAux by keeps
same_calls X86.vlanes by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.vblendvAux by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.vblendAux by keeps
same_calls X86.vshiftvAt by keeps
same_calls X86.vpmovxAux by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.vpmovdnAux by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.vperm2Aux by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.vpermvAux by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.vpmovxAux512 by first | keeps | (cases w <;> decide) | (cases k <;> decide)
same_calls X86.elemVec by keeps
same_calls X86.compressBits by first | keeps | (cases k <;> decide)
same_calls X86.SoftFloat.toBinary64 by first | decide | exact Nat.lt_trans (Nat.add_lt_add_right (low8 _) 873) (by decide)
same_calls X86.gatherRule by exact scale_lt _
same_calls X86.Cpu.segBase by keeps
same_calls X86.vshiftApply by exact no_w8 _ _ (by assumption)
theorem kcmp_w (c : KCmp) (w : Nat) (ea : Ea) (h : c.bcst? = some (w, ea)) : w = 32 ∨ w = 64 := by
  unfold KCmp.bcst? at h
  repeat' split at h
  all_goals first | (cases h; first | exact Or.inl rfl | exact Or.inr rfl) | contradiction
theorem ksel_w (c : KSel) (w : Nat) (ea : Ea) (h : c.bcst? = some (w, ea)) : w = 32 ∨ w = 64 := by
  unfold KSel.bcst? at h
  repeat' split at h
  all_goals first | (cases h; first | exact Or.inl rfl | exact Or.inr rfl) | contradiction
/-- A broadcast element is a doubleword or a quadword, over the whole table of the forms. -/
def okW (x : EvexElem) : Bool := match x.bcast with | some w => w == 32 || w == 64 | none => true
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
theorem elem_w (e : EvexOp) (w : Nat) (h : e.elem.bcast = some w) : w = 32 ∨ w = 64 := by
  have a := ok_elem e
  unfold okW at a
  rw [h] at a
  simpa using a
same_calls X86.bcastEvexView by first | (apply kcmp_w; assumption) | (apply ksel_w; assumption) | (apply elem_w; assumption)
same_calls X86.vbinFlags by first | keeps | exact min_minmax _ (by assumption)

same_conditions but X86.step
same_axioms
