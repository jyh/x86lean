import X86

/-!
# Tests.X87Stops — D643: the x87 stops and the sticky bits, over every state

Every stop inside the x87 step but one, stated for every live state that reaches it: the stop's reason, and nothing else changed. And the seven sticky bits
of the status word (IE, DE, ZE, OE, UE, PE, SF): no x87 instruction clears one, but for FNCLEX, FNINIT and FLDENV (SDM Vol. 1 8.1.3.3 and 8.1.3.4).

The five theorems of FLD, FILD and the constants rest on the two `fpush` lemmas, so a wrong stop in `fpush` is red there and not in the five.
-/

namespace X86.Tests.X87Stops
open X86

-- Companion helper lemmas for Sites 1 & 2:

/-- What the two named x87 stops say. Every other theorem of this file gives them by name, and a theorem that gives a name follows its definition wherever it
goes: with this one, a definition that says something else is red. -/
theorem x87_stop_texts :
    X87Op.errPending = .byDesign "x87 pending unmasked floating-point exception (#MF)"
    ∧ X87Op.errRaised = .byDesign "x87 unmasked floating-point exception (#MF)" := ⟨rfl, rfl⟩

/-- Site 1: `X87Op.fpush` halts `errRaised` with nothing else changed
whenever the target physical slot `ST(7)` is non-empty and `FCW.IM = 0`. -/
theorem push_overflow_halts (s : Cpu) (val : BitVec 16 × BitVec 64) (exc : BitVec 16) (nr : BitVec 64)
    (hFull : X87Op.isEmpty s (X87Op.phys (s.mmx.fpTop - 1#3) 0) = false)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    X87Op.fpush s val exc nr = s.halt X87Op.errRaised := by
  simp [X87Op.fpush, hFull, hUnm]

/-- Site 2: `X87Op.fpush` halts `errRaised` with nothing else changed
whenever the target physical slot `ST(7)` is empty and `exc` contains an unmasked exception bit. -/
theorem push_exc_halts (s : Cpu) (val : BitVec 16 × BitVec 64) (exc : BitVec 16) (nr : BitVec 64)
    (hEmpty : X87Op.isEmpty s (X87Op.phys (s.mmx.fpTop - 1#3) 0) = true)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw exc = true) :
    X87Op.fpush s val exc nr = s.halt X87Op.errRaised := by
  simp [X87Op.fpush, hEmpty, hUnm]

-- ============================================================================
-- SITE 1 — All 3 `step` callers: `.fldMem`, `.fild`, `.fldConst`
-- ============================================================================

/-- Site 1a: `fld m32fp / m64fp / m80fp` from any live,
non-locked state with nothing pending, target `ST(7)` full, and `FCW.IM = 0` halts `errRaised`
with every other field of `s` unchanged. -/
theorem step_x87_fldMem_overflow_halts (sz : X87FpSize) (ea : Ea) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoLock : ea.lock = false)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hFull : X87Op.isEmpty s (X87Op.phys (s.mmx.fpTop - 1#3) 0) = false)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    step ⟨.x87 (.fldMem sz ea), len⟩ s = s.halt X87Op.errRaised := by
  cases sz <;>
    simp [step, Cpu.stopped, hLive, Op.lockIllegal, Op.anyLocked, X87Op.anyLocked, hNoLock,
      Op.lockable, X87Op.stepX87, X87Op.isWaiting, hNoPend, push_overflow_halts, hFull, hUnm]

/-- Site 1b: `fild m16int / m32int / m64int` from any live,
non-locked state with nothing pending, target `ST(7)` full, and `FCW.IM = 0` halts `errRaised`
with every other field of `s` unchanged. -/
theorem step_x87_fild_overflow_halts (sz : X87IntSize) (ea : Ea) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoLock : ea.lock = false)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hFull : X87Op.isEmpty s (X87Op.phys (s.mmx.fpTop - 1#3) 0) = false)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    step ⟨.x87 (.fild sz ea), len⟩ s = s.halt X87Op.errRaised := by
  simp [step, Cpu.stopped, hLive, Op.lockIllegal, Op.anyLocked, X87Op.anyLocked, hNoLock,
    Op.lockable, X87Op.stepX87, X87Op.isWaiting, hNoPend, push_overflow_halts, hFull, hUnm]

/-- Site 1c: every constant load (`fld1`, `fldz`, `fldpi`,
`fldl2t`, `fldl2e`, `fldlg2`, `fldln2`) from any live state with nothing pending, target `ST(7)`
full, and `FCW.IM = 0` halts `errRaised` with every other field of `s` unchanged. -/
theorem step_x87_fldConst_overflow_halts (c : X87Const) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hFull : X87Op.isEmpty s (X87Op.phys (s.mmx.fpTop - 1#3) 0) = false)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    step ⟨.x87 (.fldConst c), len⟩ s = s.halt X87Op.errRaised := by
  simp [step, Cpu.stopped, hLive, Op.lockIllegal, Op.anyLocked, X87Op.anyLocked,
    Op.lockable, X87Op.stepX87, X87Op.isWaiting, hNoPend, push_overflow_halts, hFull, hUnm]

-- ============================================================================
-- SITE 2 — Both reachable `step` callers: `.fldMem .f32` & `.fldMem .f64`
-- ============================================================================

/-- Site 2a: `flds m32fp` from any live, non-locked state
with nothing pending, target `ST(7)` empty, and an unmasked conversion exception (`#D` on denormal
with `DM=0`, or `#IA` on SNaN with `IM=0`) halts `errRaised` with every other field of `s` unchanged. -/
theorem step_x87_fldMem_f32_exc_halts (ea : Ea) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoLock : ea.lock = false)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hEmpty : X87Op.isEmpty s (X87Op.phys (s.mmx.fpTop - 1#3) 0) = true)
    (hRaise : X87Op.raisesUnmasked s.x87.fcw
      (X87Op.f32ToF80 ((s.readMem .d (ea.addr s (s.rip + BitVec.ofNat 64 len))).setWidth 32)).2 = true) :
    step ⟨.x87 (.fldMem .f32 ea), len⟩ s = s.halt X87Op.errRaised := by
  simp only [step, Cpu.stopped, hLive, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Op.lockIllegal, Op.anyLocked, X87Op.anyLocked, hNoLock, Op.lockable, Bool.not_false,
    Bool.false_and, X87Op.stepX87, X87Op.isWaiting, hNoPend, Bool.true_and]
  cases hf : X87Op.f32ToF80 ((s.readMem .d (ea.addr s (s.rip + BitVec.ofNat 64 len))).setWidth 32) with
  | mk v exc =>
    rw [hf] at hRaise
    exact push_exc_halts s v exc _ hEmpty hRaise

/-- Site 2b: `fldl m64fp` from any live, non-locked state
with nothing pending, target `ST(7)` empty, and an unmasked conversion exception (`#D` on denormal
with `DM=0`, or `#IA` on SNaN with `IM=0`) halts `errRaised` with every other field of `s` unchanged. -/
theorem step_x87_fldMem_f64_exc_halts (ea : Ea) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoLock : ea.lock = false)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hEmpty : X87Op.isEmpty s (X87Op.phys (s.mmx.fpTop - 1#3) 0) = true)
    (hRaise : X87Op.raisesUnmasked s.x87.fcw
      (X87Op.f64ToF80 (s.readMem .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))).2 = true) :
    step ⟨.x87 (.fldMem .f64 ea), len⟩ s = s.halt X87Op.errRaised := by
  simp only [step, Cpu.stopped, hLive, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Op.lockIllegal, Op.anyLocked, X87Op.anyLocked, hNoLock, Op.lockable, Bool.not_false,
    Bool.false_and, X87Op.stepX87, X87Op.isWaiting, hNoPend, Bool.true_and]
  cases hf : X87Op.f64ToF80 (s.readMem .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) with
  | mk v exc =>
    rw [hf] at hRaise
    exact push_exc_halts s v exc _ hEmpty hRaise

-- Site 3, the pending exception of every waiting form, is `step_x87_pending_halts` in Tests/AnchorsX87X1.lean.

-- ============================================================================
-- SITES 4 & 5 — `.fldSt i` underflow & overflow
-- ============================================================================

/-- Site 4: `fld st(i)` from any live state with nothing pending, source
`ST(i)` empty (regardless of whether target `ST(7)` is empty or full — Q3 underflow precedence),
and `FCW.IM = 0` halts `errRaised` with every other field of `s` unchanged. -/
theorem step_x87_fldSt_underflow_halts (i : Fin 8) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hSrcEmpty : X87Op.isEmpty s (X87Op.phys s.mmx.fpTop i) = true)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    step ⟨.x87 (.fldSt i), len⟩ s = s.halt X87Op.errRaised := by
  simp [step, Cpu.stopped, hLive, Op.lockIllegal, Op.anyLocked, X87Op.anyLocked,
    Op.lockable, X87Op.stepX87, X87Op.isWaiting, hNoPend, hSrcEmpty, hUnm]

/-- Site 5: `fld st(i)` from any live state with nothing pending, source
`ST(i)` non-empty, target `ST(7)` non-empty, and `FCW.IM = 0` halts `errRaised` with every other
field of `s` unchanged. -/
theorem step_x87_fldSt_overflow_halts (i : Fin 8) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hSrcFull : X87Op.isEmpty s (X87Op.phys s.mmx.fpTop i) = false)
    (hDstFull : X87Op.isEmpty s (X87Op.phys (s.mmx.fpTop - 1#3) 0) = false)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    step ⟨.x87 (.fldSt i), len⟩ s = s.halt X87Op.errRaised := by
  simp [step, Cpu.stopped, hLive, Op.lockIllegal, Op.anyLocked, X87Op.anyLocked,
    Op.lockable, X87Op.stepX87, X87Op.isWaiting, hNoPend, hSrcFull, hDstFull, hUnm]

-- ============================================================================
-- SITES 6 & 7 — `.fstpSt i` & `.fstpMem80 ea` underflow
-- ============================================================================

/-- Site 6: `fstp st(i)` from any live state with nothing pending, `ST(0)`
empty, and `FCW.IM = 0` halts `errRaised` with every other field of `s` unchanged. -/
theorem step_x87_fstpSt_underflow_halts (i : Fin 8) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hEmpty0 : X87Op.isEmpty s (X87Op.phys s.mmx.fpTop 0) = true)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    step ⟨.x87 (.fstpSt i), len⟩ s = s.halt X87Op.errRaised := by
  simp [step, Cpu.stopped, hLive, Op.lockIllegal, Op.anyLocked, X87Op.anyLocked,
    Op.lockable, X87Op.stepX87, X87Op.isWaiting, hNoPend, hEmpty0, hUnm]

/-- Site 7: `fstpt m80fp` from any live, non-locked state with nothing
pending, `ST(0)` empty, and `FCW.IM = 0` halts `errRaised` with every other field of `s`
(including memory) unchanged. -/
theorem step_x87_fstpMem80_underflow_halts (ea : Ea) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoLock : ea.lock = false)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hEmpty0 : X87Op.isEmpty s (X87Op.phys s.mmx.fpTop 0) = true)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    step ⟨.x87 (.fstpMem80 ea), len⟩ s = s.halt X87Op.errRaised := by
  simp [step, Cpu.stopped, hLive, Op.lockIllegal, Op.anyLocked, X87Op.anyLocked, hNoLock,
    Op.lockable, X87Op.stepX87, X87Op.isWaiting, hNoPend, hEmpty0, hUnm]

-- ============================================================================
-- SITES 8 & 9 — `.fxch i` & `.fcmov cc i` underflow
-- ============================================================================

/-- Site 8: `fxch st(i)` from any live state with nothing pending, either
`ST(0)` or `ST(i)` empty, and `FCW.IM = 0` halts `errRaised` with every other field of `s` unchanged. -/
theorem step_x87_fxch_underflow_halts (i : Fin 8) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hEmpty : (X87Op.isEmpty s (X87Op.phys s.mmx.fpTop 0) ||
               X87Op.isEmpty s (X87Op.phys s.mmx.fpTop i)) = true)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    step ⟨.x87 (.fxch i), len⟩ s = s.halt X87Op.errRaised := by
  simp [step, Cpu.stopped, hLive, Op.lockIllegal, Op.anyLocked, X87Op.anyLocked,
    Op.lockable, X87Op.stepX87, X87Op.isWaiting, hNoPend, hEmpty, hUnm]

/-- Site 9: `fcmovCC st(i)` from any live state with nothing pending,
either `ST(0)` or `ST(i)` empty (for EVERY `cc` and EVERY `s.flags` — D640 Q1), and `FCW.IM = 0`
halts `errRaised` with every other field of `s` unchanged. -/
theorem step_x87_fcmov_underflow_halts (cc : X87Cc) (i : Fin 8) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hEmpty : (X87Op.isEmpty s (X87Op.phys s.mmx.fpTop 0) ||
               X87Op.isEmpty s (X87Op.phys s.mmx.fpTop i)) = true)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    step ⟨.x87 (.fcmov cc i), len⟩ s = s.halt X87Op.errRaised := by
  simp [step, Cpu.stopped, hLive, Op.lockIllegal, Op.anyLocked, X87Op.anyLocked,
    Op.lockable, X87Op.stepX87, X87Op.isWaiting, hNoPend, hEmpty, hUnm]

-- ============================================================================
-- SITES 10 & 11 — `.fabs` & `.fchs` underflow
-- ============================================================================

/-- Site 10: `fabs` from any live state with nothing pending, `ST(0)` empty,
and `FCW.IM = 0` halts `errRaised` with every other field of `s` unchanged. -/
theorem step_x87_fabs_underflow_halts (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hEmpty0 : X87Op.isEmpty s (X87Op.phys s.mmx.fpTop 0) = true)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    step ⟨.x87 .fabs, len⟩ s = s.halt X87Op.errRaised := by
  simp [step, Cpu.stopped, hLive, Op.lockIllegal, Op.anyLocked, X87Op.anyLocked,
    Op.lockable, X87Op.stepX87, X87Op.isWaiting, hNoPend, hEmpty0, hUnm]

/-- Site 11: `fchs` from any live state with nothing pending, `ST(0)` empty,
and `FCW.IM = 0` halts `errRaised` with every other field of `s` unchanged. -/
theorem step_x87_fchs_underflow_halts (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false)
    (hEmpty0 : X87Op.isEmpty s (X87Op.phys s.mmx.fpTop 0) = true)
    (hUnm : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true) :
    step ⟨.x87 .fchs, len⟩ s = s.halt X87Op.errRaised := by
  simp [step, Cpu.stopped, hLive, Op.lockIllegal, Op.anyLocked, X87Op.anyLocked,
    Op.lockable, X87Op.stepX87, X87Op.isWaiting, hNoPend, hEmpty0, hUnm]

-- Pure BitVec helper lemmas (zero `bv_decide`):

private theorem bit7_mask_007F (b : Nat) (hb : b < 7) :
    (0x007F#16).getLsbD b = true := by
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem bit7_mask_027F (b : Nat) (hb : b < 7) :
    (0x027F#16).getLsbD b = true := by
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem bit7_mask_not0200 (b : Nat) (hb : b < 7) :
    (65023#16).getLsbD b = true := by  -- ~~~0x0200, as `simp` writes it
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem setC1_getLsbD_lt7 (f : BitVec 16) (c1 : Bool) (b : Nat) (hb : b < 7)
    (hSet : f.getLsbD b = true) : (X87Op.setC1 f c1).getLsbD b = true := by
  unfold X87Op.setC1
  cases c1 with
  | true =>
    simp [BitVec.getLsbD_or, hSet]
  | false =>
    simp [BitVec.getLsbD_and, hSet, bit7_mask_not0200 b hb]

private theorem withUndefCC_setRip_sticky (x : Cpu) (f : BitVec 16) (nr : BitVec 64)
    (b : Nat) (hb : b < 7) (hSet : f.getLsbD b = true) :
    ((X87Op.withUndefCC x f).setRip nr).x87.fsw.getLsbD b = true := by
  unfold X87Op.withUndefCC Cpu.setRip
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, hSet, bit7_mask_027F b hb,
    Bool.and_true, Bool.true_or]

private theorem withUndefAllCC_setRip_sticky (x : Cpu) (f : BitVec 16) (nr : BitVec 64)
    (b : Nat) (hb : b < 7) (hSet : f.getLsbD b = true) :
    ((X87Op.withUndefAllCC x f).setRip nr).x87.fsw.getLsbD b = true := by
  unfold X87Op.withUndefAllCC Cpu.setRip
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, hSet, bit7_mask_007F b hb,
    Bool.and_true, Bool.true_or]

private theorem halt_x87_fsw (s : Cpu) (e : MsErr) : (s.halt e).x87.fsw = s.x87.fsw := by
  unfold Cpu.halt; cases s.ms <;> rfl

private theorem push_sticky_preserved (s : Cpu) (val : BitVec 16 × BitVec 64)
    (exc : BitVec 16) (nr : BitVec 64) (b : Nat) (hb : b < 7)
    (hSet : s.x87.fsw.getLsbD b = true) :
    (X87Op.fpush s val exc nr).x87.fsw.getLsbD b = true := by
  unfold X87Op.fpush
  dsimp only
  split
  · split
    · rw [halt_x87_fsw]; exact hSet
    · exact withUndefCC_setRip_sticky _ _ nr b hb
        (setC1_getLsbD_lt7 _ true b hb (by simp [BitVec.getLsbD_or, hSet]))
  · split
    · rw [halt_x87_fsw]; exact hSet
    · exact withUndefCC_setRip_sticky _ _ nr b hb
        (setC1_getLsbD_lt7 _ false b hb (by simp [BitVec.getLsbD_or, hSet]))

/-- Universal x87 sticky-exception preservation (SDM 325462-093US Vol. 1 §8.1.3.3–8.1.3.4,
pp. 8-5–8-6): for EVERY machine state `s` and EVERY `X87Op` constructor `k` other than `.fnclex`,
`.fninit`, and `.fldenv _`, every bit `b ∈ {0..6}` (`IE, DE, ZE, OE, UE, PE, SF`) set in
`s.x87.fsw` before `step` remains set in `(step ⟨.x87 k, len⟩ s).x87.fsw` after `step`. -/
theorem step_x87_sticky_preserved (k : X87Op) (len : Nat) (s : Cpu)
    (hNotClear : k ≠ .fnclex ∧ k ≠ .fninit ∧ ∀ ea, k ≠ .fldenv ea)
    (b : Nat) (hb : b < 7) (hSet : s.x87.fsw.getLsbD b = true) :
    (step ⟨.x87 k, len⟩ s).x87.fsw.getLsbD b = true := by
  unfold step
  dsimp only
  split
  · exact hSet
  · split
    · rw [halt_x87_fsw]; exact hSet
    · unfold X87Op.stepX87
      dsimp only
      split
      · rw [halt_x87_fsw]; exact hSet
      · cases k with
        | fldSt i =>
          dsimp only
          split
          · split
            · rw [halt_x87_fsw]; exact hSet
            · exact withUndefCC_setRip_sticky _ _ _ b hb
                (setC1_getLsbD_lt7 _ false b hb (by simp [BitVec.getLsbD_or, hSet]))
          · split
            · split
              · rw [halt_x87_fsw]; exact hSet
              · exact withUndefCC_setRip_sticky _ _ _ b hb
                  (setC1_getLsbD_lt7 _ true b hb (by simp [BitVec.getLsbD_or, hSet]))
            · exact withUndefCC_setRip_sticky _ _ _ b hb
                (setC1_getLsbD_lt7 _ false b hb hSet)
        | fldMem sz ea =>
          cases sz with
          | f32 | f64 | f80 =>
            exact push_sticky_preserved s _ _ _ b hb hSet
        | fild sz ea =>
          exact push_sticky_preserved s _ _ _ b hb hSet
        | fldConst c =>
          exact push_sticky_preserved s _ _ _ b hb hSet
        | fstpSt i =>
          dsimp only
          split
          · split
            · rw [halt_x87_fsw]; exact hSet
            · exact withUndefCC_setRip_sticky _ _ _ b hb
                (setC1_getLsbD_lt7 _ false b hb (by simp [BitVec.getLsbD_or, hSet]))
          · exact withUndefCC_setRip_sticky _ _ _ b hb
              (setC1_getLsbD_lt7 _ false b hb hSet)
        | fstpMem80 ea =>
          dsimp only
          split
          · split
            · rw [halt_x87_fsw]; exact hSet
            · exact withUndefCC_setRip_sticky _ _ _ b hb
                (setC1_getLsbD_lt7 _ false b hb (by simp [BitVec.getLsbD_or, hSet]))
          · exact withUndefCC_setRip_sticky _ _ _ b hb
              (setC1_getLsbD_lt7 _ false b hb hSet)
        | fxch i =>
          dsimp only
          split
          · split
            · rw [halt_x87_fsw]; exact hSet
            · exact withUndefCC_setRip_sticky _ _ _ b hb
                (setC1_getLsbD_lt7 _ false b hb (by simp [BitVec.getLsbD_or, hSet]))
          · exact withUndefCC_setRip_sticky _ _ _ b hb
              (setC1_getLsbD_lt7 _ false b hb hSet)
        | fcmov cc i =>
          dsimp only
          split
          · split
            · rw [halt_x87_fsw]; exact hSet
            · exact withUndefCC_setRip_sticky _ _ _ b hb
                (setC1_getLsbD_lt7 _ false b hb (by simp [BitVec.getLsbD_or, hSet]))
          · exact withUndefCC_setRip_sticky _ _ _ b hb hSet
        | fabs =>
          dsimp only
          split
          · split
            · rw [halt_x87_fsw]; exact hSet
            · exact withUndefCC_setRip_sticky _ _ _ b hb
                (setC1_getLsbD_lt7 _ false b hb (by simp [BitVec.getLsbD_or, hSet]))
          · exact withUndefCC_setRip_sticky _ _ _ b hb
              (setC1_getLsbD_lt7 _ false b hb hSet)
        | fchs =>
          dsimp only
          split
          · split
            · rw [halt_x87_fsw]; exact hSet
            · exact withUndefCC_setRip_sticky _ _ _ b hb
                (setC1_getLsbD_lt7 _ false b hb (by simp [BitVec.getLsbD_or, hSet]))
          · exact withUndefCC_setRip_sticky _ _ _ b hb
              (setC1_getLsbD_lt7 _ false b hb hSet)
        | fldcw ea =>
          exact withUndefAllCC_setRip_sticky _ _ _ b hb hSet
        | fnstcw ea =>
          exact withUndefAllCC_setRip_sticky _ _ _ b hb hSet
        | fnstswAx =>
          exact withUndefAllCC_setRip_sticky _ _ _ b hb hSet
        | fnstswMem ea =>
          exact withUndefAllCC_setRip_sticky _ _ _ b hb hSet
        | fxam =>
          dsimp only
          simp only [Cpu.setRip_x87, BitVec.getLsbD_or, BitVec.getLsbD_and, hSet,
            bit7_mask_007F b hb, Bool.and_true, Bool.true_or]
        | fnstenv ea =>
          exact withUndefAllCC_setRip_sticky _ _ _ b hb hSet
        | fwait =>
          exact withUndefAllCC_setRip_sticky _ _ _ b hb hSet
        | fnclex => exact absurd rfl hNotClear.1
        | fninit => exact absurd rfl hNotClear.2.1
        | fldenv ea => exact absurd rfl (hNotClear.2.2 ea)

/-- Bitwise-mask corollary of `step_x87_sticky_preserved`:
`((step ⟨.x87 k, len⟩ s).x87.fsw &&& (s.x87.fsw &&& 0x007F#16)) = (s.x87.fsw &&& 0x007F#16)`. -/
theorem step_x87_sticky_mask_preserved (k : X87Op) (len : Nat) (s : Cpu)
    (hNotClear : k ≠ .fnclex ∧ k ≠ .fninit ∧ ∀ ea, k ≠ .fldenv ea) :
    ((step ⟨.x87 k, len⟩ s).x87.fsw &&& (s.x87.fsw &&& 0x007F#16)) = (s.x87.fsw &&& 0x007F#16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_and]
  by_cases h7 : b < 7
  · cases hSet : s.x87.fsw.getLsbD b
    · simp
    · simp [step_x87_sticky_preserved k len s hNotClear b h7 hSet]
  · have h0 : (0x007F#16).getLsbD b = false := by
      have : b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [h0]

end X86.Tests.X87Stops
