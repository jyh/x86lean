/-
# X86.X87Op — x87 X1 and X2 instruction semantics (D642 & D643, row 309, Stages 3a & 3b)

Implements the x87 X1 forms (moves, integer loads, constants, exchanges, sign operations,
and conditional moves) and X2 forms (control word, status word, environment, examine, clear,
init, and wait), stepped from `step` via the single constructor `Op.x87 (k : X87Op)`
so `step`'s match over `Op` grows by one arm (`X86/Semantics.lean`).

Waiting forms (`k.isWaiting = true`, SDM Vol. 1 §8.6: all X1 forms plus `wait`, `fxam`,
`fldcw`, `fldenv`) halt with `MsErr.byDesign` if an unmasked exception is already flagged
in `s.x87`; the five non-waiting `fn*` forms (`fnstcw`, `fnstsw`, `fnstenv`, `fnclex`,
`fninit`) do not check pending exceptions. If a form raises an exception whose mask bit in
`fcw` is clear, `stepX87` halts with `MsErr.byDesign` (D640 Fork 2). Undefined condition
codes (C0/C2/C3 on X1; C0–C3 on `fldcw`/`fnstcw`/`fnstsw`/`fnstenv`/`fnclex`/`wait`) are
drawn from the adversarial oracle (D640 Fork 1). `fnstenv` bytes 12..27 are drawn from the
oracle (D640 Fork 3) — the one place in x86lean where the oracle reaches memory.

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

/-- Draw all four undefined condition codes C0 (bit 8), C1 (bit 9), C2 (bit 10), and C3 (bit 14)
from the oracle in fixed order `(c0, c1, c2, c3)`, preserving SF (bit 6) and exception flags
(bits 5:0) from `fswBase` while keeping stored bits 15, 13:11, and 7 zero (D640 Fork 1, SDM
Vol. 2A/2D `FPU Flags Affected` for `fldcw`/`fnstcw`/`fnstsw`/`fnstenv`/`fnclex`/`wait`). -/
def withUndefAllCC (s : Cpu) (fswBase : BitVec 16) : Cpu :=
  let (c0, s) := s.undefBit
  let (c1, s) := s.undefBit
  let (c2, s) := s.undefBit
  let (c3, s) := s.undefBit
  let fsw := (fswBase &&& 0x007F#16)
    ||| (if c0 then 0x0100#16 else 0#16)
    ||| (if c1 then 0x0200#16 else 0#16)
    ||| (if c2 then 0x0400#16 else 0#16)
    ||| (if c3 then 0x4000#16 else 0#16)
  { s with x87 := { s.x87 with fsw := fsw } }

/-- Reserved-bit normalization of `fcw`: bit 6 forced to 1, bits 7 and 15:13 forced to 0, bits
0..5 and 8..12 (including PC=`01B` and infinity control bit 12) stored as written. Confirmed on
Intel and AMD silicon for `fldcw` (D640 Q5, 11 rows); applied to `fldenv` by the same rule
(not yet read on a processor). -/
def sanitizeFcw (w : BitVec 16) : BitVec 16 :=
  (w &&& 0x1F3F#16) ||| 0x0040#16

/-- Classify an 80-bit register value for `fxam`, returning `(C3, C2, C1, C0)` (SDM Vol. 2A `FXAM`
Table 1-38, p. 3-405; Vol. 1 §8.2.2 Table 8-3; D640 Q2 & Q8). `C1` is the sign bit of `ST(0)`
even when empty (Q2). Pseudo-denormals (`exp = 0, J = 1`) classify as Denormal `(1, 1, 0)`;
pseudo-NaNs, pseudo-infinities, and unnormals (`exp ≠ 0, J = 0`) classify as Unsupported
`(0, 0, 0)` (Q8). -/
def fxamClass (exp : BitVec 16) (sig : BitVec 64) (empty : Bool) : Bool × Bool × Bool × Bool :=
  let c1 := exp.getLsbD 15
  if empty then
    (true, false, c1, true)
  else
    let e := exp &&& 0x7FFF#16
    let j := sig.getLsbD 63
    let frac := sig &&& 0x7FFFFFFFFFFFFFFF#64
    if e == 0#16 then
      if sig == 0#64 then (true, false, c1, false)
      else (true, true, c1, false)
    else if e == 0x7FFF#16 then
      if !j then (false, false, c1, false)
      else if frac == 0#64 then (false, true, c1, true)
      else (false, false, c1, true)
    else
      if !j then (false, false, c1, false)
      else (false, true, c1, false)

/-- Recompute the 2-bit x87 tag for one physical register (SDM Vol. 1 §8.1.7; Vol. 2A `FXSAVE`
Table 1-41, p. 3-415; D640 Q6): `11B` (3) Empty, `01B` (1) Zero, `10B` (2) Special (denormal,
pseudo-denormal, infinity, NaN, unsupported), `00B` (0) Valid normal. -/
def regTag2 (exp : BitVec 16) (sig : BitVec 64) (empty : Bool) : BitVec 16 :=
  if empty then 3#16
  else
    let e := exp &&& 0x7FFF#16
    if e == 0#16 && sig == 0#64 then 1#16
    else if e == 0#16 || e == 0x7FFF#16 || !sig.getLsbD 63 then 2#16
    else 0#16

/-- Recompute the full 16-bit x87 tag word stored by `fnstenv` from the eight physical registers
and their emptiness bits (SDM Vol. 1 §8.1.7, D640 Q6). -/
def fullFtw (s : Cpu) : BitVec 16 :=
  let slot (r : MmReg) : BitVec 16 :=
    regTag2 (s.x87.getHi r) (s.mmx.get r) (isEmpty s r) <<< (2 * r.index.val)
  slot .m0 ||| slot .m1 ||| slot .m2 ||| slot .m3
    ||| slot .m4 ||| slot .m5 ||| slot .m6 ||| slot .m7

/-- Halt reason for an already-flagged unmasked x87 exception met by a waiting instruction. -/
def errPending : MsErr := .byDesign "x87 pending unmasked floating-point exception (#MF)"

/-- Halt reason for an unmasked x87 exception raised by the current instruction. -/
def errRaised : MsErr := .byDesign "x87 unmasked floating-point exception (#MF)"

/-- Push `val` onto the x87 stack with raised exception bits `exc` (SDM Vol. 1 §8.5.1.1, Vol. 2A FLD).
Decrements `TOP` mod 8; if the target physical slot is already non-empty, stack overflow sets
IE|SF with C1 = 1 and writes `qnanIndef` (or halts if IE is unmasked). Otherwise, if `exc` has an
unmasked bit, halts `errRaised`; else writes `val`, ORs `exc`, clears C1 = 0, and draws C0/C2/C3. -/
def fpush (s : Cpu) (val : BitVec 16 × BitVec 64) (exc : BitVec 16) (nr : BitVec 64) : Cpu :=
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

/-- Execute one x87 X1 or X2 instruction from a live, non-locked state `s` with next RIP `nr` and
linear-address resolver `eaAddr` (supplied by `X86.Semantics.Ea.addr`). -/
def stepX87 (k : X87Op) (s : Cpu) (nr : BitVec 64) (eaAddr : Ea → Val) : Cpu :=
  -- Waiting forms check pending unmasked exceptions in the pre-state (SDM Vol. 1 §8.6);
  -- non-waiting `fn*` forms (`k.isWaiting = false`) never check.
  if k.isWaiting && hasPendingUnmasked s.x87 then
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
      fpush s v exc nr
    | .f64 =>
      let (v, exc) := f64ToF80 (s.readMem .q a)
      fpush s v exc nr
    | .f80 =>
      let sig := s.readMem .q a
      let exp := (s.readMem .w (a + 8#64)).setWidth 16
      fpush s (exp, sig) 0#16 nr

  -- FILD m16int / m32int / m64int (SDM Vol. 2A FILD): exact signed conversion, pushed.
  | .fild sz ea =>
    let a := eaAddr ea
    let raw := match sz with
      | .i16 => s.readMem .w a
      | .i32 => s.readMem .d a
      | .i64 => s.readMem .q a
    fpush s (intToF80 sz raw) 0#16 nr

  -- FLD1 / FLDZ / FLDPI / FLDL2T / FLDL2E / FLDLG2 / FLDLN2 (SDM Vol. 2A, D640 Q4).
  | .fldConst c =>
    let rc := (s.x87.fcw >>> 10).setWidth 2
    fpush s (constVal c rc) 0#16 nr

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

  -- FLDCW m2byte (SDM Vol. 2A FLDCW, pp. 3-356–3-357; D640 Q5 & Fork 2/4): waiting before load;
  -- loads `(w &&& 0x1F3F) ||| 0x0040`; does NOT fault if newly unmasking a pre-flagged exception
  -- (ES/B update via derived `fswFull`, delivered on the next waiting instruction). C0..C3 undefined.
  | .fldcw ea =>
    let a := eaAddr ea
    let w := (s.readMem .w a).setWidth 16
    let s1 := { s with x87 := { s.x87 with fcw := sanitizeFcw w } }
    (withUndefAllCC s1 s.x87.fsw).setRip nr

  -- FNSTCW m2byte (SDM Vol. 2A FSTCW/FNSTCW, p. 3-388): non-waiting; stores 16-bit FCW to memory.
  -- C0..C3 undefined.
  | .fnstcw ea =>
    let a := eaAddr ea
    let s1 := s.writeMem .w a (s.x87.fcw.setWidth 64)
    (withUndefAllCC s1 s.x87.fsw).setRip nr

  -- FNSTSW AX (SDM Vol. 2A FSTSW/FNSTSW, p. 3-392): non-waiting; writes pre-instruction `s.fswFull`
  -- to `AX` (`rax[15:0]`), leaving `rax[63:16]` unchanged. Live C0..C3 undefined.
  | .fnstswAx =>
    let ax := s.fswFull
    let rax' := (s.getReg .q .rax &&& 0xFFFFFFFFFFFF0000#64) ||| ax.setWidth 64
    let s1 := s.setReg .q .rax rax'
    (withUndefAllCC s1 s.x87.fsw).setRip nr

  -- FNSTSW m2byte (SDM Vol. 2A FSTSW/FNSTSW, p. 3-392): non-waiting; stores pre-instruction `s.fswFull`
  -- to memory. Live C0..C3 undefined.
  | .fnstswMem ea =>
    let a := eaAddr ea
    let s1 := s.writeMem .w a (s.fswFull.setWidth 64)
    (withUndefAllCC s1 s.x87.fsw).setRip nr

  -- FXAM (SDM Vol. 2A FXAM, pp. 3-405–3-406; D640 Q2 & Q8): waiting; classifies `ST(0)` into
  -- C3/C2/C0 per Table 1-38 and sets C1 to bit 79 of `ST(0)` even when empty.
  | .fxam =>
    let p0 := phys s.mmx.fpTop 0
    let (exp, sig) := getReg80 s p0
    let (c3, c2, c1, c0) := fxamClass exp sig (isEmpty s p0)
    let fsw' := (s.x87.fsw &&& 0x007F#16)
      ||| (if c0 then 0x0100#16 else 0#16)
      ||| (if c1 then 0x0200#16 else 0#16)
      ||| (if c2 then 0x0400#16 else 0#16)
      ||| (if c3 then 0x4000#16 else 0#16)
    { s with x87 := { s.x87 with fsw := fsw' } }.setRip nr

  -- FNSTENV m28byte (SDM Vol. 2A FSTENV/FNSTENV, p. 3-390; Vol. 1 Fig. 8-9; D640 Q6 & Fork 3):
  -- non-waiting; stores pre-masking FCW, `s.fswFull`, and recomputed `fullFtw s` with `0xFFFF`
  -- upper halves in bytes 0..11; bytes 12..27 (FIP, FCS, FOP, FDP, FDS) come from the oracle —
  -- this is the one place in x86lean where the undefined-bit oracle reaches memory (Fork 3;
  -- no differential vector runs it, so `undefinedLeaked` never sees it). Then masks live
  -- `FCW[5:0] |= 0x003F` (which clears derived ES/B in `fswFull`). Live C0..C3 undefined.
  | .fnstenv ea =>
    let a := eaAddr ea
    let cwSlot : BitVec 64 := (s.x87.fcw.setWidth 64) ||| 0xFFFF0000#64
    let swSlot : BitVec 64 := (s.fswFull.setWidth 64) ||| 0xFFFF0000#64
    let twSlot : BitVec 64 := ((fullFtw s).setWidth 64) ||| 0xFFFF0000#64
    let (p0, s1) := s.undefVal 64
    let (p1, s2) := s1.undefVal 64
    let s3 :=
      ((((s2.writeMem .d a cwSlot).writeMem .d (a + 4#64) swSlot).writeMem .d (a + 8#64) twSlot).writeMem
        .q (a + 12#64) p0).writeMem .q (a + 20#64) p1
    let s4 := { s3 with x87 := { s3.x87 with fcw := s3.x87.fcw ||| 0x003F#16 } }
    (withUndefAllCC s4 s.x87.fsw).setRip nr

  -- FLDENV m28byte (SDM Vol. 2A FLDENV, pp. 3-358–3-359; Vol. 1 §8.1.7; D640 Q6 & Fork 3):
  -- waiting on pre-existing pending exceptions before load; loads sanitized FCW, FSW (`fpTop`
  -- and `fsw &&& 0x477F`, ES/B derived), and emptiness bits of FTW (`11B` empty else `00B`; data
  -- registers preserved), dropping bytes 12..27. Does NOT fault on an unmasked exception loaded
  -- by the new environment (delivered on the next waiting instruction).
  | .fldenv ea =>
    let a := eaAddr ea
    let wCw := (s.readMem .w a).setWidth 16
    let wSw := (s.readMem .w (a + 4#64)).setWidth 16
    let wTw := (s.readMem .w (a + 8#64)).setWidth 16
    let top' : BitVec 3 := (wSw >>> 11).setWidth 3
    let tag' : BitVec 16 :=
      let slot (k : Nat) : BitVec 16 :=
        if ((wTw >>> (2 * k)) &&& 3#16) == 3#16 then 3#16 <<< (2 * k) else 0#16
      slot 0 ||| slot 1 ||| slot 2 ||| slot 3 ||| slot 4 ||| slot 5 ||| slot 6 ||| slot 7
    let s1 : Cpu := { s with
      mmx := { s.mmx with fpTop := top', fpTag := tag' },
      x87 := { s.x87 with fcw := sanitizeFcw wCw, fsw := wSw &&& 0x477F#16 } }
    s1.setRip nr

  -- WAIT / FWAIT (SDM Vol. 2D WAIT/FWAIT, p. 6-1; Vol. 1 §8.3.11, §8.6): waiting (pending unmasked
  -- exception already halted above); otherwise advances RIP with C0..C3 undefined.
  | .fwait =>
    (withUndefAllCC s s.x87.fsw).setRip nr

  -- FNCLEX (SDM Vol. 2A FCLEX/FNCLEX, p. 3-320): non-waiting; clears FSW bits 0..7 and 15
  -- (`IE..PE`, `SF`, derived `ES`/`B`), keeps `TOP`, leaves C0..C3 undefined.
  | .fnclex =>
    (withUndefAllCC s 0#16).setRip nr

  -- FNINIT (SDM Vol. 2A FINIT/FNINIT, p. 3-345): non-waiting; sets FCW := 0x037F, FSW := 0,
  -- TOP := 0, FTW := 0xFFFF (all empty), leaving all eight 80-bit data registers unchanged.
  | .fninit =>
    let s1 : Cpu := { s with
      mmx := { s.mmx with fpTop := 0#3, fpTag := 0xFFFF#16 },
      x87 := { s.x87 with fcw := 0x037F#16, fsw := 0#16 } }
    s1.setRip nr

end X87Op
end X86
