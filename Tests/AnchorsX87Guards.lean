/-
# Tests.AnchorsX87Guards — D643 post-Stage-3b blind-spot guard theorems

Three targeted guard suites closing silicon-pin blind spots identified in the D640/D643 audit:
1. Repair (1): complete 64-point `(CF, PF, ZF)` truth table across all 8 `fcmovCC` conditions
   (SDM 325462-093US Vol. 2A `FCMOVcc`, Table 1-23).
2. Repair (3): unmasked `#IA` halts on `flds`/`fldl` SNaN (`FCW.IM = 0`), and `fwait`
   individually checking all 6 exception/mask bit pairs `0..5` (SDM Vol. 1 §8.1.3.3, §8.6).
3. Repair (4): `fldConst` independence of `FCW.PC` (bits 9:8), both universally and across
   all 28 `(constant, PC)` points against independently derived 280-bit constants (D640 Q4).
-/
import X86

namespace X86.Tests.X87Guards
open X86

/-- Build a clean live x87 state at `rip = 0x400000`, `TOP = 0`, `ST(0)` = `+1.5` (`3FFF:C000000000000000`),
`ST(1)` = `-3.25` (`C000:D000000000000000`), `ST(2..7)` empty, with given `(cf, pf, zf)`, `fcw`, `fsw`. -/
private def guardPre (cf pf zf : Bool) (fcw fsw : BitVec 16) : Cpu :=
  { flags := { cf := cf, pf := pf, zf := zf },
    rip := 0x400000,
    mmx := { mm0 := 0xC000000000000000#64, mm1 := 0xD000000000000000#64,
             fpTop := 0#3, fpTag := 0xFFF0#16 },
    x87 := { fcw := fcw, fsw := fsw, hi0 := 0x3FFF#16, hi1 := 0xC000#16 },
    oracle := Oracle.zero }

-- ============================================================================
-- REPAIR (1): Complete 8-point (CF, PF, ZF) truth table for all 8 fcmovCC forms
-- Expected `moved` booleans from SDM 325462-093US Vol. 2A FCMOVcc (Table 1-23):
--   fcmovb   : CF = 1            fcmovnb  : CF = 0
--   fcmove   : ZF = 1            fcmovne  : ZF = 0
--   fcmovbe  : CF = 1 or ZF = 1  fcmovnbe : CF = 0 and ZF = 0
--   fcmovu   : PF = 1            fcmovnu  : PF = 0
-- ============================================================================

theorem d643_fcmov_truth_table :
    ([
      -- fcmovb (CF = 1)
      (.b,   false, false, false, false), (.b,   false, false, true,  false),
      (.b,   false, true,  false, false), (.b,   false, true,  true,  false),
      (.b,   true,  false, false, true),  (.b,   true,  false, true,  true),
      (.b,   true,  true,  false, true),  (.b,   true,  true,  true,  true),
      -- fcmove (ZF = 1)
      (.e,   false, false, false, false), (.e,   false, false, true,  true),
      (.e,   false, true,  false, false), (.e,   false, true,  true,  true),
      (.e,   true,  false, false, false), (.e,   true,  false, true,  true),
      (.e,   true,  true,  false, false), (.e,   true,  true,  true,  true),
      -- fcmovbe (CF = 1 ∨ ZF = 1)
      (.be,  false, false, false, false), (.be,  false, false, true,  true),
      (.be,  false, true,  false, false), (.be,  false, true,  true,  true),
      (.be,  true,  false, false, true),  (.be,  true,  false, true,  true),
      (.be,  true,  true,  false, true),  (.be,  true,  true,  true,  true),
      -- fcmovu (PF = 1)
      (.u,   false, false, false, false), (.u,   false, false, true,  false),
      (.u,   false, true,  false, true),  (.u,   false, true,  true,  true),
      (.u,   true,  false, false, false), (.u,   true,  false, true,  false),
      (.u,   true,  true,  false, true),  (.u,   true,  true,  true,  true),
      -- fcmovnb (CF = 0)
      (.nb,  false, false, false, true),  (.nb,  false, false, true,  true),
      (.nb,  false, true,  false, true),  (.nb,  false, true,  true,  true),
      (.nb,  true,  false, false, false), (.nb,  true,  false, true,  false),
      (.nb,  true,  true,  false, false), (.nb,  true,  true,  true,  false),
      -- fcmovne (ZF = 0)
      (.ne,  false, false, false, true),  (.ne,  false, false, true,  false),
      (.ne,  false, true,  false, true),  (.ne,  false, true,  true,  false),
      (.ne,  true,  false, false, true),  (.ne,  true,  false, true,  false),
      (.ne,  true,  true,  false, true),  (.ne,  true,  true,  true,  false),
      -- fcmovnbe (CF = 0 ∧ ZF = 0)
      (.nbe, false, false, false, true),  (.nbe, false, false, true,  false),
      (.nbe, false, true,  false, true),  (.nbe, false, true,  true,  false),
      (.nbe, true,  false, false, false), (.nbe, true,  false, true,  false),
      (.nbe, true,  true,  false, false), (.nbe, true,  true,  true,  false),
      -- fcmovnu (PF = 0)
      (.nu,  false, false, false, true),  (.nu,  false, false, true,  true),
      (.nu,  false, true,  false, false), (.nu,  false, true,  true,  false),
      (.nu,  true,  false, false, true),  (.nu,  true,  false, true,  true),
      (.nu,  true,  true,  false, false), (.nu,  true,  true,  true,  false)
    ] : List (X87Cc × Bool × Bool × Bool × Bool)).all (fun (cc, cf, pf, zf, moved) =>
      let s := guardPre cf pf zf 0x037F#16 0x0200#16
      let t := step ⟨.x87 (.fcmov cc 1), 2⟩ s
      let wantHi := if moved then 0xC000#16 else 0x3FFF#16
      let wantLo := if moved then 0xD000000000000000#64 else 0xC000000000000000#64
      t.ms.isNone && t.rip == 0x400002#64 &&
      t.x87.hi0 == wantHi && t.mmx.mm0 == wantLo &&
      (t.x87.fsw &&& 0x027F#16) == 0x0200#16) = true := by decide

-- ============================================================================
-- REPAIR (3a): Unmasked #IA on flds / fldl SNaN (FCW.IM = 0, SDM Vol. 2A FLD)
-- ============================================================================

theorem d643_unmasked_snan_halts :
    let ea : Ea := { base := some .rbx }
    let base : BitVec 64 := 0x2000#64
    let s0 := (guardPre false false false 0x037E#16 0#16).setReg .q .rbx base
    let s32 := s0.writeMem .d base 0x7F800001#64            -- binary32 SNaN
    let s64 := s0.writeMem .q base 0x7FF0000000000001#64    -- binary64 SNaN
    let t32 := step ⟨.x87 (.fldMem .f32 ea), 2⟩ s32
    let t64 := step ⟨.x87 (.fldMem .f64 ea), 2⟩ s64
    (t32.ms == some X87Op.errRaised && t32.rip == s32.rip && t32.mmx == s32.mmx && t32.x87 == s32.x87 &&
     t64.ms == some X87Op.errRaised && t64.rip == s64.rip && t64.mmx == s64.mmx && t64.x87 == s64.x87)
    = true := by decide

-- ============================================================================
-- REPAIR (3b): fwait checks ALL SIX exception/mask bit pairs individually
-- (SDM Vol. 1 §8.1.3.3, §8.6; Vol. 2D WAIT/FWAIT)
-- ============================================================================

theorem d643_fwait_six_masks :
    ([0, 1, 2, 3, 4, 5] : List Nat).all (fun b =>
      let bit : BitVec 16 := 1#16 <<< b
      -- (i) bit b flagged AND bit b unmasked -> MUST halt errPending
      let sPend := guardPre false false false (0x037F#16 ^^^ bit) bit
      let tPend := step ⟨.x87 .fwait, 1⟩ sPend
      -- (ii) bit b flagged AND all masks set -> MUST NOT halt
      let sAllM := guardPre false false false 0x037F#16 bit
      let tAllM := step ⟨.x87 .fwait, 1⟩ sAllM
      -- (iii) bit b flagged, ONLY bit b masked (other 5 unmasked) -> MUST NOT halt
      let sOnlyB := guardPre false false false (0x0340#16 ||| bit) bit
      let tOnlyB := step ⟨.x87 .fwait, 1⟩ sOnlyB
      (tPend.ms == some X87Op.errPending && tPend.rip == sPend.rip) &&
      (tAllM.ms.isNone && tAllM.rip == 0x400001#64) &&
      (tOnlyB.ms.isNone && tOnlyB.rip == 0x400001#64)) = true := by decide

-- ============================================================================
-- REPAIR (4): Constant loads independent of FCW.PC (PC ∈ {0, 1, 2, 3})
-- SDM Vol. 2A FLD1/FLDL2T/FLDL2E/FLDPI/FLDLG2/FLDLN2/FLDZ; D640 Q4.
-- ============================================================================

private theorem fcw_pc_mask6 (fcw : BitVec 16) (pc : BitVec 2) :
    ~~~((fcw &&& 0xFCFF#16) ||| (pc.setWidth 16 <<< 8)) &&& 0x003F#16 =
      ~~~fcw &&& 0x003F#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
             BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | _ + 16, h => exact absurd h (by omega)

private theorem fcw_pc_rc (fcw : BitVec 16) (pc : BitVec 2) :
    ((((fcw &&& 0xFCFF#16) ||| (pc.setWidth 16 <<< 8)) >>> 10).setWidth 2) =
      ((fcw >>> 10).setWidth 2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
             BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  match i, hi with
  | 0, _ | 1, _ => simp

/-- Universal theorem: for every constant `c`, `FCW.PC` (bits 9:8) has no effect on `step`. -/
theorem d643_fldConst_pc_independent (c : X87Const) (pc : BitVec 2) (s : Cpu) :
    let fcw' := (s.x87.fcw &&& 0xFCFF#16) ||| (pc.setWidth 16 <<< 8)
    let s' := { s with x87 := { s.x87 with fcw := fcw' } }
    let t1 := step ⟨.x87 (.fldConst c), 2⟩ s
    let t2 := step ⟨.x87 (.fldConst c), 2⟩ s'
    t1.ms = t2.ms ∧ t1.rip = t2.rip ∧ t1.mmx = t2.mmx ∧
      { t1.x87 with fcw := 0#16 } = { t2.x87 with fcw := 0#16 } := by
  dsimp only
  have hpend : X87Op.hasPendingUnmasked
      { s.x87 with fcw := (s.x87.fcw &&& 0xFCFF#16) ||| (pc.setWidth 16 <<< 8) } =
      X87Op.hasPendingUnmasked s.x87 := by
    simp [X87Op.hasPendingUnmasked, fcw_pc_mask6]
  have hrc : ((((s.x87.fcw &&& 0xFCFF#16) ||| (pc.setWidth 16 <<< 8)) >>> 10).setWidth 2) =
      ((s.x87.fcw >>> 10).setWidth 2) := fcw_pc_rc _ _
  have hru : ∀ e, X87Op.raisesUnmasked ((s.x87.fcw &&& 0xFCFF#16) ||| (pc.setWidth 16 <<< 8)) e =
      X87Op.raisesUnmasked s.x87.fcw e := fun e => by
    simp [X87Op.raisesUnmasked, fcw_pc_mask6]
  cases hms : s.ms with
  | some err =>
    simp [step, Cpu.stopped, hms]
  | none =>
    simp only [step, Cpu.stopped, hms, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
               Op.lockIllegal, Op.anyLocked, Op.lockable, X87Op.anyLocked, Bool.not_false, Bool.false_and,
               X87Op.stepX87, X87Op.isWaiting, Bool.true_and, hpend, hrc]
    by_cases hp : X87Op.hasPendingUnmasked s.x87 = true
    · simp [hp, Cpu.halt, hms]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, X87Op.fpush, X87Op.isEmpty, hru]
      by_cases he : (((s.mmx.fpTag >>> (2 * (X87Op.phys (s.mmx.fpTop - 1#3) 0).index.val)) &&& 3#16) == 3#16) = true
      · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hr : X87Op.raisesUnmasked s.x87.fcw 0#16 = true
        · simp [hr, Cpu.halt, hms]
        · simp only [hr, Bool.false_eq_true, ↓reduceIte, X87Op.withUndefCC, X87Op.setReg80, Cpu.setRip, Cpu.undefBit]
          cases X87Op.phys (s.mmx.fpTop - 1#3) 0 <;> (simp [X87.setHi, hms]; rfl)
      · simp only [he, Bool.not_false, ↓reduceIte]
        by_cases hr : X87Op.raisesUnmasked s.x87.fcw 0x0001#16 = true
        · simp [hr, Cpu.halt, hms]
        · simp only [hr, Bool.false_eq_true, ↓reduceIte, X87Op.withUndefCC, X87Op.setReg80, Cpu.setRip, Cpu.undefBit]
          cases X87Op.phys (s.mmx.fpTop - 1#3) 0 <;> (simp [X87.setHi, hms]; rfl)

/-- Concrete 28-point check (7 constants × 4 PC values, RN) against the exact 64-bit significands
computed independently from the 280-bit series in `hwprobe/mk_x87_rows.py`, not from `constVal`. -/
theorem d643_fldConst_pc_table :
    ([
      (.one,  0x3FFF#16, 0x8000000000000000#64),
      (.zero, 0x0000#16, 0x0000000000000000#64),
      (.l2t,  0x4000#16, 0xD49A784BCD1B8AFE#64),
      (.l2e,  0x3FFF#16, 0xB8AA3B295C17F0BC#64),
      (.pi,   0x4000#16, 0xC90FDAA22168C235#64),
      (.lg2,  0x3FFD#16, 0x9A209A84FBCFF799#64),
      (.ln2,  0x3FFE#16, 0xB17217F7D1CF79AC#64)
    ] : List (X87Const × BitVec 16 × BitVec 64)).all (fun (c, wantHi, wantLo) =>
      ([0#16, 0x0100#16, 0x0200#16, 0x0300#16] : List (BitVec 16)).all (fun pcBits =>
        let s := guardPre false false false (0x007F#16 ||| pcBits) 0#16
        let t := step ⟨.x87 (.fldConst c), 2⟩ s
        -- TOP = 0 -> push lands in physical R7 (mm7 / hi7)
        t.ms.isNone && t.x87.hi7 == wantHi && t.mmx.mm7 == wantLo)) = true := by decide


-- Helper: 2-byte little-endian round-trip for `fnstsw m2byte` (from `X86/Memory.lean` `read_write_same`/`ne`).
private theorem readSize_writeSize_w (m : Mem) (a : BitVec 64) (v : BitVec 16) :
    ((m.writeSize .w a (v.setWidth 64)).readSize .w a).setWidth 16 = v := by
  have hne : a ≠ a + 1#64 := by
    intro h
    have h0 : a.toNat = (a + 1#64).toNat := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h0
    have hlt := a.isLt
    omega
  simp only [Mem.writeSize, Mem.readSize, Size.bytes, Mem.writeN, Mem.readN,
    Mem.read_write_same, Mem.read_write_ne _ _ _ _ hne]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have h64 : i < 64 := by omega
  by_cases h8 : i < 8
  · simp [h8, h64]
  · have hge8 : 8 ≤ i := by omega
    have hsub8 : i - 8 < 8 := by omega
    have hsub64 : i - 8 < 64 := by omega
    have hsub16 : i - 8 + 8 = i := by omega
    simp [h8, h64, hge8, hsub8, hsub64, hsub16]

-- ============================================================================
-- ITEM 47 (1) — Closes I4_7: `fxam` preserves all 7 sticky status bits `fsw[6:0]`
-- (IE, DE, ZE, OE, UE, PE, SF) for EVERY live non-pending state `s`.
-- SDM 325462-093US Vol. 2A FXAM (pp. 3-405–3-406): only C0..C3 are modified.
-- Mutant I4_7: `X86/X87Op.lean:520` replace `(s.x87.fsw &&& 0x007F#16)` with `0#16`.
-- ============================================================================

private theorem fxam_fsw_sticky_mask (fsw : BitVec 16) (c0 c1 c2 c3 : Bool) :
    (((fsw &&& 0x007F#16)
      ||| (if c0 then 0x0100#16 else 0#16)
      ||| (if c1 then 0x0200#16 else 0#16)
      ||| (if c2 then 0x0400#16 else 0#16)
      ||| (if c3 then 0x4000#16 else 0#16)) &&& 0x007F#16) = (fsw &&& 0x007F#16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
    (match i, hi with
     | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp
     | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
     | _ + 16, h => exact absurd h (by omega))

theorem d643_fxam_preserves_sticky (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false) :
    let t := step ⟨.x87 .fxam, len⟩ s
    t.ms = none ∧
      (t.x87.fsw &&& 0x007F#16) = (s.x87.fsw &&& 0x007F#16) ∧
      t.mmx = s.mmx ∧ t.x87.fcw = s.x87.fcw ∧
      t.rip = s.rip + BitVec.ofNat 64 len := by
  dsimp only
  simp only [step, Cpu.stopped, hLive, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Op.lockIllegal, Op.anyLocked, X87Op.anyLocked, Op.lockable, Bool.false_and,
    X87Op.stepX87, X87Op.isWaiting, hNoPend, Bool.true_and, Cpu.setRip]
  refine ⟨(by first | rfl | trivial), ?_, (by first | rfl | trivial), (by first | rfl | trivial), (by first | rfl | trivial)⟩
  exact fxam_fsw_sticky_mask s.x87.fsw _ _ _ _

-- ============================================================================
-- ITEM 47 (2) — Closes I4_8: `fldcw` preserves `TOP`, `mmx`, and sticky `fsw[6:0]`
-- and loads `sanitizeFcw w` for EVERY live non-pending state `s` and unlocked `ea`.
-- SDM 325462-093US Vol. 2A FLDCW (pp. 3-356–3-357).
-- Mutant I4_8: `X86/X87Op.lean:489` zero `fpTop` (`mmx := { s.mmx with fpTop := 0#3 }`).
-- ============================================================================

private theorem undefAllCC_sticky_mask (fsw : BitVec 16) (c0 c1 c2 c3 : Bool) :
    (((fsw &&& 0x007F#16)
      ||| (if c0 then 0x0100#16 else 0#16)
      ||| (if c1 then 0x0200#16 else 0#16)
      ||| (if c2 then 0x0400#16 else 0#16)
      ||| (if c3 then 0x4000#16 else 0#16)) &&& 0x007F#16) = (fsw &&& 0x007F#16) :=
  fxam_fsw_sticky_mask fsw c0 c1 c2 c3

theorem d643_fldcw_preserves_top_and_fsw_sticky (ea : Ea) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoLock : ea.lock = false)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false) :
    let nr := s.rip + BitVec.ofNat 64 len
    let w := (s.readMem .w (ea.addr s nr)).setWidth 16
    let t := step ⟨.x87 (.fldcw ea), len⟩ s
    t.ms = none ∧
      t.mmx.fpTop = s.mmx.fpTop ∧
      t.mmx = s.mmx ∧
      (t.x87.fsw &&& 0x007F#16) = (s.x87.fsw &&& 0x007F#16) ∧
      t.x87.fcw = X87Op.sanitizeFcw w ∧
      t.rip = nr := by
  dsimp only
  simp only [step, Cpu.stopped, hLive, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Op.lockIllegal, Op.anyLocked, X87Op.anyLocked, hNoLock, Op.lockable, Bool.false_and,
    X87Op.stepX87, X87Op.isWaiting, hNoPend, Bool.true_and,
    X87Op.withUndefAllCC, Cpu.undefBit, Cpu.setRip]
  refine ⟨(by first | rfl | trivial), (by first | rfl | trivial), (by first | rfl | trivial), ?_, (by first | rfl | trivial), (by first | rfl | trivial)⟩
  exact undefAllCC_sticky_mask s.x87.fsw _ _ _ _

-- ============================================================================
-- ITEM 47 (3) + PARIS G4 — Closes I4_9 AND G4: `fnstsw m2byte` stores `s.fswFull`
-- (including derived ES bit 7 and B bit 15, TOP bits 13:11, C0..C3, SF, IE..PE)
-- for EVERY live state `s` (even with pending unmasked exceptions) and unlocked `ea`.
-- SDM 325462-093US Vol. 2A FSTSW/FNSTSW (p. 3-392); Vol. 1 §8.1.3.
-- Mutant G4:   `X86/X87Op.lean:511` replace `s.fswFull.setWidth 64` with `(s.fswFull &&& 0x7F7F#16).setWidth 64`.
-- Mutant I4_9: `X86/X87Op.lean:511` replace `s.fswFull.setWidth 64` with `0x5F55#64`.
-- ============================================================================

theorem d643_fnstswMem_stores_fswFull (ea : Ea) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoLock : ea.lock = false) :
    let nr := s.rip + BitVec.ofNat 64 len
    let a := ea.addr s nr
    let t := step ⟨.x87 (.fnstswMem ea), len⟩ s
    t.ms = none ∧
      t.mem = s.mem.writeSize .w a (s.fswFull.setWidth 64) ∧
      (t.readMem .w a).setWidth 16 = s.fswFull ∧
      t.regs = s.regs ∧ t.flags = s.flags ∧ t.xmm = s.xmm ∧
      t.mmx = s.mmx ∧ t.x87.fcw = s.x87.fcw ∧ t.rip = nr := by
  dsimp only
  simp only [step, Cpu.stopped, hLive, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Op.lockIllegal, Op.anyLocked, X87Op.anyLocked, hNoLock, Op.lockable, Bool.false_and,
    X87Op.stepX87, X87Op.isWaiting, Bool.false_and,
    X87Op.withUndefAllCC, Cpu.undefBit, Cpu.writeMem, Cpu.readMem, Cpu.setRip]
  refine ⟨(by first | rfl | trivial), (by first | rfl | trivial), ?_, (by first | rfl | trivial), (by first | rfl | trivial), (by first | rfl | trivial), (by first | rfl | trivial), (by first | rfl | trivial), (by first | rfl | trivial)⟩
  exact readSize_writeSize_w s.mem (ea.addr s (s.rip + BitVec.ofNat 64 len)) s.fswFull

-- ============================================================================
-- PARIS G1 (+ Lean G3 guard) — Closes G1: `fldenv m28byte` over EVERY loaded
-- 16-bit status word `wSw` and control word `wCw`:
--   `t.x87.fsw = wSw &&& 0x477F#16`, `t.mmx.fpTop = (wSw >>> 11).setWidth 3`,
--   and `t.x87.fcw = X87Op.sanitizeFcw wCw`.
-- SDM 325462-093US Vol. 2A FLDENV (pp. 3-358–3-359); Vol. 1 §8.1.3, Fig. 8-9.
-- Mutant G1: `X86/X87Op.lean:563` replace `wSw &&& 0x477F#16` with `wSw &&& 0x4202#16`.
-- Mutant G3: `X86/X87Op.lean:563` replace `sanitizeFcw wCw` with `wCw`.
-- ============================================================================

theorem d643_fldenv_loads_status_and_top (ea : Ea) (len : Nat) (s : Cpu)
    (hLive : s.ms = none)
    (hNoLock : ea.lock = false)
    (hNoPend : X87Op.hasPendingUnmasked s.x87 = false) :
    let nr := s.rip + BitVec.ofNat 64 len
    let a := ea.addr s nr
    let wCw := (s.readMem .w a).setWidth 16
    let wSw := (s.readMem .w (a + 4#64)).setWidth 16
    let t := step ⟨.x87 (.fldenv ea), len⟩ s
    t.ms = none ∧
      t.x87.fcw = X87Op.sanitizeFcw wCw ∧
      t.x87.fsw = (wSw &&& 0x477F#16) ∧
      t.mmx.fpTop = (wSw >>> 11).setWidth 3 ∧
      t.rip = nr := by
  dsimp only
  simp only [step, Cpu.stopped, hLive, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Op.lockIllegal, Op.anyLocked, X87Op.anyLocked, hNoLock, Op.lockable, Bool.false_and,
    X87Op.stepX87, X87Op.isWaiting, hNoPend, Bool.true_and, Cpu.setRip]
  exact ⟨(by first | rfl | trivial), (by first | rfl | trivial), (by first | rfl | trivial), (by first | rfl | trivial), (by first | rfl | trivial)⟩

-- ============================================================================
-- PARIS G2 — Closes G2: `fldenv` tags at `TOP = 3` with ONE empty physical
-- register (`R5`), by `decide`.
-- SDM 325462-093US Vol. 1 §8.1.7 (Fig. 8-6): bits `2*p+1 : 2*p` of FTW hold
-- the tag for PHYSICAL register `Rp` (`p = 0..7`), NOT stack register `ST(p)`.
-- Loaded image:
--   wCw = 0x037F (default masked FCW)
--   wSw = 0x1800 (TOP = 3, bits 13:11 = 011B, no exceptions)
--   wTw = 0x0C00 (only physical R5 tagged 11B = empty; R0..R4, R6..R7 = 00B)
-- Expected from Vol. 1 §8.1.7:
--   `t.mmx.fpTop == 3#3`
--   `t.mmx.fpTag == 0x0C00#16` (`ftwByte == 0xDF#8`, bit 5 clear, all others 1)
--   `isEmpty t .m5 == true`, all other physical registers non-empty.
--   (A TOP-relative mutant `G2` mapping slot `k` to `(TOP + k) % 8` would tag
--    physical `(3 + 5) % 8 = 0` (`m0`) empty -> `fpTag = 0x0003`, `ftwByte = 0xFE`.)
-- Mutant G2: `X86/X87Op.lean:558-560` shift slot `k` by `2 * ((top'.toNat + k) % 8)`.
-- ============================================================================

theorem d643_fldenv_tags_physical_top3 :
    let ea : Ea := { base := some .rbx }
    let base : BitVec 64 := 0x2000#64
    let s0 := (guardPre false false false 0x037F#16 0#16).setReg .q .rbx base
    -- 28-byte 32-bit protected-mode x87 environment at `base`:
    --   [0..3]  = 0xFFFF037F (wCw = 0x037F)
    --   [4..7]  = 0xFFFF1800 (wSw = 0x1800 -> TOP = 3)
    --   [8..11] = 0xFFFF0C00 (wTw = 0x0C00 -> physical R5 empty, R0..R4 & R6..R7 non-empty)
    let s1 := (((s0.writeMem .d base 0xFFFF037F#64).writeMem .d (base + 4#64) 0xFFFF1800#64).writeMem
                .d (base + 8#64) 0xFFFF0C00#64)
    let t := step ⟨.x87 (.fldenv ea), 2⟩ s1
    (t.ms.isNone && t.rip == 0x400002#64 &&
     t.mmx.fpTop == 3#3 &&
     t.mmx.fpTag == 0x0C00#16 &&
     X87Op.ftwByte t.mmx.fpTag == 0xDF#8 &&
     X87Op.isEmpty t .m5 &&
     !X87Op.isEmpty t .m0 && !X87Op.isEmpty t .m1 && !X87Op.isEmpty t .m2 &&
     !X87Op.isEmpty t .m3 && !X87Op.isEmpty t .m4 && !X87Op.isEmpty t .m6 &&
     !X87Op.isEmpty t .m7) = true := by decide

end X86.Tests.X87Guards
