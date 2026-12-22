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
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, X87Op.push, X87Op.isEmpty, hru]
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

end X86.Tests.X87Guards
