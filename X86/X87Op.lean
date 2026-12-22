/-
# X86.X87Op — x87 X1 instruction semantics (D642, row 309, Stage 3a)

Implements the x87 X1 forms (moves, integer loads, constants, exchanges, sign operations,
and conditional moves), stepped from `step` via the single constructor `Op.x87 (k : X87Op)`
so `step`'s match over `Op` grows by one arm (`X86/Semantics.lean`).

Every X1 form is a waiting x87 instruction (SDM Vol. 1 §8.6): if an unmasked exception is
already flagged in `s.x87`, `stepX87` halts with `MsErr.byDesign` before executing. If the
instruction itself raises an exception whose mask bit in `fcw` is clear, `stepX87` halts
with `MsErr.byDesign` (D640 Fork 2). Undefined condition codes C0, C2, and C3 are drawn from
the adversarial oracle in fixed order `(c0, c2, c3)` (D640 Fork 1).

LANE. Personal lane, public sources only. Sources logged in PROVENANCE.md (Intel SDM 325462-093US).
-/
import X86.Syntax
import X86.State

namespace X86
namespace X87Op

/-! ### Core x87 stack, tag, exception, and constant helpers -/

/-- Real indefinite QNaN encoding (`FFFF:C000000000000000`, SDM Vol. 1 Table 4-3 / §4.8.3.5):
sign = 1, exponent = 7FFFh, integer bit J = 1, quiet bit Q = 1, payload = 0. -/
def qnanIndef : BitVec 16 × BitVec 64 := (0xFFFF#16, 0xC000000000000000#64)

/-- Map a physical register index `0..7` to `MmReg`. -/
def mmOfNat : Nat → MmReg
  | 0 => .m0 | 1 => .m1 | 2 => .m2 | 3 => .m3
  | 4 => .m4 | 5 => .m5 | 6 => .m6 | _ => .m7

/-- Physical register index `(TOP + i) mod 8` for stack register `ST(i)` (SDM Vol. 1 §8.1.2). -/
def phys (top : BitVec 3) (i : Fin 8) : MmReg :=
  mmOfNat ((top.toNat + i.val) % 8)

/-- Is physical register `p` tagged empty (`11B`) in `Mmxs.fpTag`? (SDM Vol. 1 §8.1.7). -/
def isEmpty (s : Cpu) (p : MmReg) : Bool :=
  ((s.mmx.fpTag >>> (2 * p.index.val)) &&& 3#16) == 3#16

/-- Update physical register `p`'s 2-bit tag slot to `11B` (empty) or `00B` (non-empty).
As confirmed by D640 Q6 (SDM Vol. 1 §8.1.7), x87 hardware tracks only emptiness internally
and recomputes 2-bit tags on `fnstenv`; writing `00B` for non-empty matches `Mmxs.touch`. -/
def setEmpty (tag : BitVec 16) (p : MmReg) (empty : Bool) : BitVec 16 :=
  let sh := 2 * p.index.val
  let cleared := tag &&& ~~~(3#16 <<< sh)
  if empty then cleared ||| (3#16 <<< sh) else cleared

/-- FXSAVE's 8-bit abridged tag byte (SDM Vol. 2A FXSAVE): bit `p` is 1 iff physical register
`p` is non-empty (2-bit tag ≠ `11B`). -/
def ftwByte (tag : BitVec 16) : BitVec 8 :=
  let bit (k : Nat) : BitVec 8 :=
    if ((tag >>> (2 * k)) &&& 3#16) != 3#16 then 1#8 <<< k else 0#8
  bit 0 ||| bit 1 ||| bit 2 ||| bit 3 ||| bit 4 ||| bit 5 ||| bit 6 ||| bit 7

/-- Read the 80-bit value `(exp16, sig64)` of physical register `p`. -/
def getReg80 (s : Cpu) (p : MmReg) : BitVec 16 × BitVec 64 :=
  (s.x87.getHi p, s.mmx.get p)

/-- Write the 80-bit value `(exp16, sig64)` to physical register `p` and update its emptiness tag. -/
def setReg80 (s : Cpu) (p : MmReg) (v : BitVec 16 × BitVec 64) (nonEmpty : Bool := true) : Cpu :=
  { s with
    mmx := { s.mmx.set p v.2 with fpTag := setEmpty s.mmx.fpTag p (!nonEmpty) },
    x87 := s.x87.setHi p v.1 }

/-- Pop the x87 stack: tag the current `ST(0)` empty and increment `TOP` mod 8 (SDM Vol. 1 §8.1.2). -/
def pop (s : Cpu) : Cpu :=
  let p0 := phys s.mmx.fpTop 0
  { s with mmx := { s.mmx with fpTag := setEmpty s.mmx.fpTag p0 true, fpTop := s.mmx.fpTop + 1#3 } }

/-- True iff `x.fsw[5:0]` has a flagged exception whose mask bit in `x.fcw[5:0]` is clear
(SDM Vol. 1 §8.1.3.3, §8.6). -/
def hasPendingUnmasked (x : X87) : Bool :=
  ((x.fsw &&& 0x003F#16) &&& (~~~x.fcw &&& 0x003F#16)) != 0#16

/-- True iff any exception bit in `exc[5:0]` is unmasked in `fcw[5:0]` (D640 Fork 2). -/
def raisesUnmasked (fcw exc : BitVec 16) : Bool :=
  ((exc &&& 0x003F#16) &&& (~~~fcw &&& 0x003F#16)) != 0#16

/-- Set or clear C1 (bit 9) in stored `fsw`. -/
def setC1 (fsw : BitVec 16) (c1 : Bool) : BitVec 16 :=
  if c1 then fsw ||| 0x0200#16 else fsw &&& ~~~0x0200#16

/-- Draw undefined condition codes C0 (bit 8), C2 (bit 10), and C3 (bit 14) from the oracle
in fixed order `(c0, c2, c3)`, preserving C1 (bit 9), SF (bit 6), and exception flags (bits 5:0)
from `fswBase` while keeping stored bits 15, 13:11, and 7 zero (D640 Fork 1, SDM Vol. 1 Table 8-1). -/
def withUndefCC (s : Cpu) (fswBase : BitVec 16) : Cpu :=
  let (c0, s) := s.undefBit
  let (c2, s) := s.undefBit
  let (c3, s) := s.undefBit
  let fsw := (fswBase &&& 0x027F#16)
    ||| (if c0 then 0x0100#16 else 0#16)
    ||| (if c2 then 0x0400#16 else 0#16)
    ||| (if c3 then 0x4000#16 else 0#16)
  { s with x87 := { s.x87 with fsw := fsw } }

/-- Halt reason for an already-flagged unmasked x87 exception met by a waiting instruction. -/
def errPending : MsErr := .byDesign "x87 pending unmasked floating-point exception (#MF)"

/-- Halt reason for an unmasked x87 exception raised by the current instruction. -/
def errRaised : MsErr := .byDesign "x87 unmasked floating-point exception (#MF)"

/-- Push `val` onto the x87 stack with raised exception bits `exc` (SDM Vol. 1 §8.5.1.1, Vol. 2A FLD).
Decrements `TOP` mod 8; if the target physical slot is already non-empty, stack overflow sets
IE|SF with C1 = 1 and writes `qnanIndef` (or halts if IE is unmasked). Otherwise, if `exc` has an
unmasked bit, halts `errRaised`; else writes `val`, ORs `exc`, clears C1 = 0, and draws C0/C2/C3. -/
def push (s : Cpu) (val : BitVec 16 × BitVec 64) (exc : BitVec 16) (nr : BitVec 64) : Cpu :=
  let ntop := s.mmx.fpTop - 1#3
  let p := phys ntop 0
  if !isEmpty s p then
    if raisesUnmasked s.x87.fcw 0x0001#16 then s.halt errRaised
    else
      let s1 := setReg80 { s with mmx := { s.mmx with fpTop := ntop } } p qnanIndef true
      let fsw' := setC1 (s.x87.fsw ||| 0x0041#16) true
      (withUndefCC s1 fsw').setRip nr
  else
    if raisesUnmasked s.x87.fcw exc then s.halt errRaised
    else
      let s1 := setReg80 { s with mmx := { s.mmx with fpTop := ntop } } p val true
      let fsw' := setC1 (s.x87.fsw ||| exc) false
      (withUndefCC s1 fsw').setRip nr

/-! ### Exact format conversions to 80-bit double-extended precision -/

/-- Normalize a nonzero 64-bit integer by 6-step binary search, returning `(leadingZeros, x <<< leadingZeros)`
so the MSB of the returned `BitVec 64` is 1. -/
def norm64 (x : BitVec 64) : Nat × BitVec 64 :=
  let (n, x) := if (x >>> 32) == 0#64 then (32, x <<< 32) else (0, x)
  let (n, x) := if (x >>> 48) == 0#64 then (n + 16, x <<< 16) else (n, x)
  let (n, x) := if (x >>> 56) == 0#64 then (n + 8, x <<< 8) else (n, x)
  let (n, x) := if (x >>> 60) == 0#64 then (n + 4, x <<< 4) else (n, x)
  let (n, x) := if (x >>> 62) == 0#64 then (n + 2, x <<< 2) else (n, x)
  if (x >>> 63) == 0#64 then (n + 1, x <<< 1) else (n, x)

/-- Exact binary32 (`m32fp`) to 80-bit conversion (SDM Vol. 2A FLD, Vol. 1 §4.8.3.4):
denormals are normalized and raise DE (`0x0002`); SNaNs are quieted (bit 62 set) and raise IE (`0x0001`);
±0, normals, ±∞, and QNaNs convert exactly with no exception. -/
def f32ToF80 (u32 : BitVec 32) : (BitVec 16 × BitVec 64) × BitVec 16 :=
  let signBit : BitVec 16 := if u32.getLsbD 31 then 0x8000#16 else 0#16
  let exp : BitVec 32 := (u32 >>> 23) &&& 0xFF#32
  let frac : BitVec 32 := u32 &&& 0x7FFFFF#32
  if exp == 0#32 then
    if frac == 0#32 then ((signBit, 0#64), 0#16)
    else
      let (n, sig) := norm64 (frac.setWidth 64)
      ((signBit ||| BitVec.ofNat 16 (16297 - n), sig), 0x0002#16)
  else if exp == 0xFF#32 then
    if frac == 0#32 then ((signBit ||| 0x7FFF#16, 0x8000000000000000#64), 0#16)
    else
      let baseSig := 0x8000000000000000#64 ||| (frac.setWidth 64 <<< 40)
      if !(frac.getLsbD 22) then ((signBit ||| 0x7FFF#16, baseSig ||| 0x4000000000000000#64), 0x0001#16)
      else ((signBit ||| 0x7FFF#16, baseSig), 0#16)
  else
    ((signBit ||| BitVec.ofNat 16 (exp.toNat + 16256), 0x8000000000000000#64 ||| (frac.setWidth 64 <<< 40)), 0#16)

/-- Exact binary64 (`m64fp`) to 80-bit conversion (SDM Vol. 2A FLD, Vol. 1 §4.8.3.4):
denormals are normalized (e.g., `2^-1074` → `3bcd:8000000000000000`, D640 Q9) and raise DE (`0x0002`);
SNaNs are quieted (bit 62 set) and raise IE (`0x0001`); ±0, normals, ±∞, and QNaNs convert exactly. -/
def f64ToF80 (u64 : BitVec 64) : (BitVec 16 × BitVec 64) × BitVec 16 :=
  let signBit : BitVec 16 := if u64.getLsbD 63 then 0x8000#16 else 0#16
  let exp : BitVec 64 := (u64 >>> 52) &&& 0x7FF#64
  let frac : BitVec 64 := u64 &&& 0x000FFFFFFFFFFFFF#64
  if exp == 0#64 then
    if frac == 0#64 then ((signBit, 0#64), 0#16)
    else
      let (n, sig) := norm64 frac
      ((signBit ||| BitVec.ofNat 16 (15372 - n), sig), 0x0002#16)
  else if exp == 0x7FF#64 then
    if frac == 0#64 then ((signBit ||| 0x7FFF#16, 0x8000000000000000#64), 0#16)
    else
      let baseSig := 0x8000000000000000#64 ||| (frac <<< 11)
      if !(frac.getLsbD 51) then ((signBit ||| 0x7FFF#16, baseSig ||| 0x4000000000000000#64), 0x0001#16)
      else ((signBit ||| 0x7FFF#16, baseSig), 0#16)
  else
    ((signBit ||| BitVec.ofNat 16 (exp.toNat + 15360), 0x8000000000000000#64 ||| (frac <<< 11)), 0#16)

/-- Exact signed two's-complement integer (`m16int`/`m32int`/`m64int`) to 80-bit conversion
(SDM Vol. 2A FILD): exact for every 16-, 32-, and 64-bit signed integer including `INT_MIN`. -/
def intToF80 (sz : X87IntSize) (raw : BitVec 64) : BitVec 16 × BitVec 64 :=
  let (neg, mag) : Bool × BitVec 64 :=
    match sz with
    | .i16 =>
      let v := raw.setWidth 16
      let neg := v.getLsbD 15
      (neg, (if neg then -v else v).setWidth 64)
    | .i32 =>
      let v := raw.setWidth 32
      let neg := v.getLsbD 31
      (neg, (if neg then -v else v).setWidth 64)
    | .i64 =>
      let neg := raw.getLsbD 63
      (neg, if neg then -raw else raw)
  if mag == 0#64 then (0#16, 0#64)
  else
    let (n, sig) := norm64 mag
    ((if neg then 0x8000#16 else 0#16) ||| BitVec.ofNat 16 (16446 - n), sig)

/-! ### The seven x87 constants (SDM Vol. 2A FLD1/FLDL2T/FLDL2E/FLDPI/FLDLG2/FLDLN2/FLDZ, D640 Q4)

`fld1` and `fldz` are exact; the five irrational constants are rounded per `FCW.RC` (`bits 11:10`)
independent of `FCW.PC`. The table of 20 values below is GENERATED by `hwprobe/mk_x87_rows.py`
from the 200-bit double-series derivation confirmed on Intel and AMD silicon (D640 Q4). -/

-- ⟦D642 X87 CONSTANTS BEGIN — GENERATED by hwprobe/mk_x87_rows.py --x87-consts; do not edit⟧
/-- Exact (`fld1`, `fldz`) and RC-rounded (`fldpi`, `fldl2t`, `fldl2e`, `fldlg2`, `fldln2`)
x87 constants, generated by `hwprobe/mk_x87_rows.py --x87-consts` from the 200-bit
double-series derivation confirmed on Intel and AMD silicon (D640 Q4). `rc` is `FCW[11:10]`
(`0` = RN, `1` = RD, `2` = RU, `3` = RZ); `FCW.PC` does not affect these constants. -/
def constVal (c : X87Const) (rc : BitVec 2) : BitVec 16 × BitVec 64 :=
  match c, rc with
  | .one,  _ => (0x3FFF#16, 0x8000000000000000#64)
  | .zero, _ => (0x0000#16, 0x0000000000000000#64)
  | .pi  , 0#2 => (0x4000#16, 0xc90fdaa22168c235#64)
  | .pi  , 1#2 => (0x4000#16, 0xc90fdaa22168c234#64)
  | .pi  , 2#2 => (0x4000#16, 0xc90fdaa22168c235#64)
  | .pi  , 3#2 => (0x4000#16, 0xc90fdaa22168c234#64)
  | .l2t , 0#2 => (0x4000#16, 0xd49a784bcd1b8afe#64)
  | .l2t , 1#2 => (0x4000#16, 0xd49a784bcd1b8afe#64)
  | .l2t , 2#2 => (0x4000#16, 0xd49a784bcd1b8aff#64)
  | .l2t , 3#2 => (0x4000#16, 0xd49a784bcd1b8afe#64)
  | .l2e , 0#2 => (0x3fff#16, 0xb8aa3b295c17f0bc#64)
  | .l2e , 1#2 => (0x3fff#16, 0xb8aa3b295c17f0bb#64)
  | .l2e , 2#2 => (0x3fff#16, 0xb8aa3b295c17f0bc#64)
  | .l2e , 3#2 => (0x3fff#16, 0xb8aa3b295c17f0bb#64)
  | .lg2 , 0#2 => (0x3ffd#16, 0x9a209a84fbcff799#64)
  | .lg2 , 1#2 => (0x3ffd#16, 0x9a209a84fbcff798#64)
  | .lg2 , 2#2 => (0x3ffd#16, 0x9a209a84fbcff799#64)
  | .lg2 , 3#2 => (0x3ffd#16, 0x9a209a84fbcff798#64)
  | .ln2 , 0#2 => (0x3ffe#16, 0xb17217f7d1cf79ac#64)
  | .ln2 , 1#2 => (0x3ffe#16, 0xb17217f7d1cf79ab#64)
  | .ln2 , 2#2 => (0x3ffe#16, 0xb17217f7d1cf79ac#64)
  | .ln2 , 3#2 => (0x3ffe#16, 0xb17217f7d1cf79ab#64)
-- ⟦D642 X87 CONSTANTS END⟧

/-- Evaluate the EFLAGS condition of `fcmovCC` (SDM Vol. 2A FCMOVcc). -/
def fcmovCond (cc : X87Cc) (f : Flags) : Bool :=
  match cc with
  | .b   => f.cf
  | .e   => f.zf
  | .be  => f.cf || f.zf
  | .u   => f.pf
  | .nb  => !f.cf
  | .ne  => !f.zf
  | .nbe => !f.cf && !f.zf
  | .nu  => !f.pf

/-! ### `stepX87` — operational semantics of `Op.x87` -/

/-- Execute one x87 X1 instruction from a live, non-locked state `s` with next RIP `nr` and
linear-address resolver `eaAddr` (supplied by `X86.Semantics.Ea.addr`). -/
def stepX87 (k : X87Op) (s : Cpu) (nr : BitVec 64) (eaAddr : Ea → Val) : Cpu :=
  -- Every X1 form is a waiting x87 instruction (SDM Vol. 1 §8.6).
  if hasPendingUnmasked s.x87 then
    s.halt errPending
  else
  match k with
  -- FLD ST(i) (SDM Vol. 2A FLD; D640 Q3): underflow (empty source, C1=0) takes precedence
  -- over overflow (full target ST(7), C1=1) when both hold simultaneously.
  | .fldSt i =>
    let srcP := phys s.mmx.fpTop i
    let ntop := s.mmx.fpTop - 1#3
    let dstP := phys ntop 0
    if isEmpty s srcP then
      if raisesUnmasked s.x87.fcw 0x0001#16 then s.halt errRaised
      else
        let s1 := setReg80 { s with mmx := { s.mmx with fpTop := ntop } } dstP qnanIndef true
        let fsw' := setC1 (s.x87.fsw ||| 0x0041#16) false
        (withUndefCC s1 fsw').setRip nr
    else if !isEmpty s dstP then
      if raisesUnmasked s.x87.fcw 0x0001#16 then s.halt errRaised
      else
        let s1 := setReg80 { s with mmx := { s.mmx with fpTop := ntop } } dstP qnanIndef true
        let fsw' := setC1 (s.x87.fsw ||| 0x0041#16) true
        (withUndefCC s1 fsw').setRip nr
    else
      let s1 := setReg80 { s with mmx := { s.mmx with fpTop := ntop } } dstP (getReg80 s srcP) true
      let fsw' := setC1 s.x87.fsw false
      (withUndefCC s1 fsw').setRip nr

  -- FLD m32fp / m64fp / m80fp (SDM Vol. 2A FLD): m80fp copies 10 bytes verbatim with no exception.
  | .fldMem sz ea =>
    let a := eaAddr ea
    match sz with
    | .f32 =>
      let (v, exc) := f32ToF80 ((s.readMem .d a).setWidth 32)
      push s v exc nr
    | .f64 =>
      let (v, exc) := f64ToF80 (s.readMem .q a)
      push s v exc nr
    | .f80 =>
      let sig := s.readMem .q a
      let exp := (s.readMem .w (a + 8#64)).setWidth 16
      push s (exp, sig) 0#16 nr

  -- FILD m16int / m32int / m64int (SDM Vol. 2A FILD): exact signed conversion, pushed.
  | .fild sz ea =>
    let a := eaAddr ea
    let raw := match sz with
      | .i16 => s.readMem .w a
      | .i32 => s.readMem .d a
      | .i64 => s.readMem .q a
    push s (intToF80 sz raw) 0#16 nr

  -- FLD1 / FLDZ / FLDPI / FLDL2T / FLDL2E / FLDLG2 / FLDLN2 (SDM Vol. 2A, D640 Q4).
  | .fldConst c =>
    let rc := (s.x87.fcw >>> 10).setWidth 2
    push s (constVal c rc) 0#16 nr

  -- FSTP ST(i) (SDM Vol. 2A FST/FSTP): store into ST(i) BEFORE popping ST(0).
  | .fstpSt i =>
    let p0 := phys s.mmx.fpTop 0
    let dstP := phys s.mmx.fpTop i
    if isEmpty s p0 then
      if raisesUnmasked s.x87.fcw 0x0001#16 then s.halt errRaised
      else
        let s1 := pop (setReg80 s dstP qnanIndef true)
        let fsw' := setC1 (s.x87.fsw ||| 0x0041#16) false
        (withUndefCC s1 fsw').setRip nr
    else
      let s1 := pop (setReg80 s dstP (getReg80 s p0) true)
      let fsw' := setC1 s.x87.fsw false
      (withUndefCC s1 fsw').setRip nr

  -- FSTP m80fp (SDM Vol. 2A FST/FSTP): writes 10 bytes (verbatim) and pops ST(0).
  | .fstpMem80 ea =>
    let a := eaAddr ea
    let p0 := phys s.mmx.fpTop 0
    if isEmpty s p0 then
      if raisesUnmasked s.x87.fcw 0x0001#16 then s.halt errRaised
      else
        let s1 := pop ((s.writeMem .q a qnanIndef.2).writeMem .w (a + 8#64) (qnanIndef.1.setWidth 64))
        let fsw' := setC1 (s.x87.fsw ||| 0x0041#16) false
        (withUndefCC s1 fsw').setRip nr
    else
      let (exp, sig) := getReg80 s p0
      let s1 := pop ((s.writeMem .q a sig).writeMem .w (a + 8#64) (exp.setWidth 64))
      let fsw' := setC1 s.x87.fsw false
      (withUndefCC s1 fsw').setRip nr

  -- FXCH ST(i) (SDM Vol. 2A FXCH, Vol. 1 Table 8-10): if either operand is empty, each empty
  -- operand receives qnanIndef before the exchange, IE|SF set, C1 := 0.
  | .fxch i =>
    let p0 := phys s.mmx.fpTop 0
    let pi := phys s.mmx.fpTop i
    let e0 := isEmpty s p0
    let ei := isEmpty s pi
    if e0 || ei then
      if raisesUnmasked s.x87.fcw 0x0001#16 then s.halt errRaised
      else
        let v0 := if e0 then qnanIndef else getReg80 s p0
        let vi := if ei then qnanIndef else getReg80 s pi
        let s1 := setReg80 (setReg80 s p0 vi true) pi v0 true
        let fsw' := setC1 (s.x87.fsw ||| 0x0041#16) false
        (withUndefCC s1 fsw').setRip nr
    else
      let v0 := getReg80 s p0
      let vi := getReg80 s pi
      let s1 := { s with
        mmx := (s.mmx.set p0 vi.2).set pi v0.2,
        x87 := (s.x87.setHi p0 vi.1).setHi pi v0.1 }
      let fsw' := setC1 s.x87.fsw false
      (withUndefCC s1 fsw').setRip nr

  -- FCMOVcc ST(0), ST(i) (SDM Vol. 2A FCMOVcc; D640 Q1): stack underflow is checked
  -- unconditionally even when the condition is FALSE; with both full, C1 is preserved.
  | .fcmov cc i =>
    let p0 := phys s.mmx.fpTop 0
    let pi := phys s.mmx.fpTop i
    if isEmpty s p0 || isEmpty s pi then
      if raisesUnmasked s.x87.fcw 0x0001#16 then s.halt errRaised
      else
        let s1 := setReg80 s p0 qnanIndef true
        let fsw' := setC1 (s.x87.fsw ||| 0x0041#16) false
        (withUndefCC s1 fsw').setRip nr
    else
      let s1 :=
        if fcmovCond cc s.flags then
          let vi := getReg80 s pi
          { s with mmx := s.mmx.set p0 vi.2, x87 := s.x87.setHi p0 vi.1 }
        else s
      (withUndefCC s1 s.x87.fsw).setRip nr

  -- FABS (SDM Vol. 2A FABS): clears bit 79 alone on any encoding (NaN included), C1 := 0.
  | .fabs =>
    let p0 := phys s.mmx.fpTop 0
    if isEmpty s p0 then
      if raisesUnmasked s.x87.fcw 0x0001#16 then s.halt errRaised
      else
        let s1 := setReg80 s p0 qnanIndef true
        let fsw' := setC1 (s.x87.fsw ||| 0x0041#16) false
        (withUndefCC s1 fsw').setRip nr
    else
      let (exp, _) := getReg80 s p0
      let s1 := { s with x87 := s.x87.setHi p0 (exp &&& 0x7FFF#16) }
      let fsw' := setC1 s.x87.fsw false
      (withUndefCC s1 fsw').setRip nr

  -- FCHS (SDM Vol. 2A FCHS): toggles bit 79 alone on any encoding (NaN included), C1 := 0.
  | .fchs =>
    let p0 := phys s.mmx.fpTop 0
    if isEmpty s p0 then
      if raisesUnmasked s.x87.fcw 0x0001#16 then s.halt errRaised
      else
        let s1 := setReg80 s p0 qnanIndef true
        let fsw' := setC1 (s.x87.fsw ||| 0x0041#16) false
        (withUndefCC s1 fsw').setRip nr
    else
      let (exp, _) := getReg80 s p0
      let s1 := { s with x87 := s.x87.setHi p0 (exp ^^^ 0x8000#16) }
      let fsw' := setC1 s.x87.fsw false
      (withUndefCC s1 fsw').setRip nr

end X87Op
end X86
