import X86
import Tests.Vectors
import Moved.Vary
/-! Row 472: the neighbours of an instruction, the states made from a state, and what two ends differ in. Nothing here reads a moved number. -/
open X86 X86.Tests Moved
namespace Fuzz

-- a register goes to two others; a mask register to two others
@[noinline, nospecialize] def two {α : Type} [Inhabited α] (r : UInt64) (xs : Array α) : Array α := #[pickOf r xs, pickOf (r + 1) xs]
instance : Vary GPR := ⟨fun r _ => two r GPR.all.toArray⟩
instance : Vary XmmReg := ⟨fun r _ => two r XmmReg.all.toArray⟩
instance : Vary MmReg := ⟨fun r _ => two r MmReg.all.toArray⟩
instance : Vary ZReg := ⟨fun r _ => two r (XmmReg.all.map ZReg.lo ++ XmmReg.all.map ZReg.hi).toArray⟩
instance : Vary KReg := ⟨fun r _ => two r #[.k0, .k1, .k2, .k3, .k4, .k5, .k6, .k7]⟩
instance : Vary Seg := ⟨fun _ _ => Seg.all.toArray⟩
-- the place of a memory operand stays: another place would leave the bytes that the state fills
instance : Vary Ea := ⟨fun _ _ => #[]⟩
instance : Vary VEa := ⟨fun _ _ => #[]⟩
instance : Vary ZVEa := ⟨fun _ _ => #[]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
derive_vary X86.Instr

deriving instance Inhabited for X86.VHalf, X86.VQuadKind
-- a default address is one whose bytes the vectors' states hold
instance (priority := high) : Inhabited Ea := ⟨{ base := some .rbx }⟩
@[noinline] def everyVex : Array VexOp := every_ctor X86.VexOp
@[noinline] def everyEvex : Array EvexOp := every_ctor X86.EvexOp
@[noinline] def everyOp : Array Op := every_ctor X86.Op

/-- The constructors of `Op`, `VexOp` and `EvexOp` that an instruction's text names. -/
def heads (key : String) : List String :=
  (key.splitToList fun c => !(c.isAlphanum || c == '.' || c == '_')).filter fun t => t.startsWith "X86.Op." || t.startsWith "X86.VexOp." || t.startsWith "X86.EvexOp."

/-- A number of `w` bits from the pool. -/
def lane (w : Nat) (r : UInt64) : Nat :=
  let q := mix r; let k := (mix (r + 1)).toNat % w; let m := 2 ^ w
  let fp (mant bias : Nat) : Nat :=
    let e := 2 * bias + 1
    let x := match (mix (r + 2)).toNat % 14 with
      | 0 => 0 | 1 => 1 | 2 => bias - 1 | 3 => bias | 4 => bias + 1 | 5 => bias + mant | 6 => bias + mant - 1 | 7 => bias + 31 | 8 => bias + 63 | 9 => e - 1 | 10 | 11 => e
      | 12 => bias + (mix (r + 3)).toNat % (mant + 3) | _ => (mix (r + 3)).toNat % (e + 1)
    let j := (mix (r + 4)).toNat % mant
    let f := match (mix (r + 5)).toNat % 9 with
      | 0 => 0 | 1 => 1 | 2 => 2 ^ j | 3 => 2 ^ mant - 1 | 4 => 2 ^ (mant - 1) | 5 => 2 ^ (mant - 1) - 1 | 6 => 2 ^ mant - 2 ^ j | 7 => 2 ^ (mant - 1) + 2 ^ j | _ => (mix (r + 6)).toNat
    (((q >>> 40).toNat % 2) * 2 ^ (w - 1) + (x % (e + 1)) * 2 ^ mant + f % 2 ^ mant) % m
  match q.toNat % 20 with
  | 0 => 0 | 1 => m - 1 | 2 => 2 ^ k | 3 => 2 ^ k - 1 | 4 => m - 1 - 2 ^ k | 5 => 2 ^ (w - 1) | 6 => 2 ^ (w - 1) - 1 | 7 => (2 ^ k + 1) % m | 8 => (q >>> 32).toNat % 256 % m
  | 9 => (m - 1 - (q >>> 32).toNat % 256 % m) | 10 | 11 => (mix (r + 7)).toNat % m
  | _ => if w == 64 then fp 52 1023 else if w == 32 then fp 23 127 else if w == 16 then fp 10 15 else (mix (r + 7)).toNat % m

def join (w : Nat) (xs : List Nat) : Nat := xs.foldr (fun x acc => acc <<< w ||| x) 0

/-- 512 bits, by one of eight plans. -/
def wide (r : UInt64) : BitVec 512 :=
  let q := mix (r + 11)
  let w := #[8, 16, 32, 32, 64, 64][q.toNat % 6]!
  let n := 512 / w
  let at' (j : Nat) : Nat := lane w (r + 100 + 16 * j.toUInt64)
  let x := match (q >>> 8).toNat % 8 with
    | 0 | 1 | 2 => join w ((List.range n).map at')
    | 3 => join w (List.replicate n (at' 0))
    | 4 => join w ((List.range n).map fun j => at' ((mix (r + 200 + j.toUInt64)).toNat % 2))
    | 5 => 2 ^ ((q >>> 16).toNat % 512)
    | 6 => join w ((List.range n).map fun j => if j % 2 == 0 then at' 0 else at' 0 ^^^ 2 ^ ((mix (r + 300)).toNat % w))
    | _ => join w ((List.range n).map fun j => (mix (r + 400 + j.toUInt64)).toNat % (2 * n) % 2 ^ w)
  BitVec.ofNat 512 x

/-- A state made from `s`: `keep` in 8 is how many of the general registers stay (they hold the addresses). -/
def state (s : Cpu) (r : UInt64) : Cpu := Id.run do
  let q := mix r
  let keep := #[8, 8, 8, 8, 7, 4][q.toNat % 6]!   -- the first drive had 8, 7, 7, 6, 4, 0: a base register left its bytes in one state of three, and the load read nothing
  let mut s := s
  for (g, j) in GPR.all.zipIdx do
    let x := r + 1000 + 10 * j.toUInt64
    if (mix x).toNat % 8 ≥ keep then s := { s with regs := s.regs.set g (BitVec.ofNat 64 (lane 64 (x + 1))) }
  let vs := (Array.range 5).map fun j => wide (r + 5000 + 1000 * j.toUInt64)
  -- the sixth is the first with one bit turned, so that two operands can be all but equal
  let vs := vs.push (vs[0]! ^^^ BitVec.twoPow 512 ((mix (r + 7)).toNat % 512))
  let few := (q >>> 8).toNat % 4 == 0
  for (g, j) in XmmReg.all.zipIdx do
    let v := vs[(mix (r + 2000 + j.toUInt64)).toNat % (if few then 2 else 6)]!
    let u := vs[(mix (r + 2100 + j.toUInt64)).toNat % 6]!
    let old := s.oracle
    s := (s.setZmmEvex .l512 (.lo g) v).setZmmEvex .l512 (.hi g) u
    s := { s with oracle := old }
  for (k, j) in [KReg.k0, .k1, .k2, .k3, .k4, .k5, .k6, .k7].zipIdx do
    let x := r + 3000 + 10 * j.toUInt64
    let v := match (mix x).toNat % 6 with
      | 0 => 2 ^ 64 - 1 | 1 => 2 ^ ((mix (x + 1)).toNat % 64) | 2 => 2 ^ (2 ^ ((mix (x + 1)).toNat % 7) - 1) | 3 => (mix (x + 1)).toNat | 4 => 2 ^ 64 - 1 - 2 ^ ((mix (x + 1)).toNat % 64) | _ => lane 64 (x + 2)
    s := { s with kmask := s.kmask.set k (BitVec.ofNat 64 v) }
  for (k, j) in MmReg.all.zipIdx do
    s := { s with mmx := s.mmx.set k ((vs[j % 6]! >>> (64 * (j % 8))).setWidth 64) }
  let b (j : Nat) : Bool := ((q >>> (20 + j.toUInt64)) &&& 1) == 1
  let sticky := if b 0 then (mix (r + 8)).toNat % 64 else 0
  let masks := if (mix (r + 9)).toNat % 8 == 0 then (mix (r + 10)).toNat % 64 else 63
  s := { s with
    flags := { cf := b 1, pf := b 2, af := b 3, zf := b 4, sf := b 5, of := b 6, df := b 7 && b 8 && b 9 }
    mxcsr := BitVec.ofNat 32 (sticky + 128 * masks + 8192 * ((q >>> 40).toNat % 4)) }
  -- the bytes that the state holds, filled by address: the pattern begins at a multiple of 64, or at the low bits of a register
  let phase := if b 10 then 0 else (s.regs.get (pickOf (r + 12) GPR.all.toArray)).toNat % 64
  let m1 := vs[(mix (r + 13)).toNat % 6]!
  let by' := (Array.range 64).map fun j => (m1 >>> (8 * j)).setWidth 8
  unless b 11 && b 12 && b 13 do
    -- the 64-byte line of every byte that the state holds, and the next line: a neighbour can read wider than the instruction that the state was made for
    let lines := (s.mem.bytes.map fun (a, _) => a &&& ~~~63#64).eraseDups
    let lines := (lines ++ lines.map (· + 64#64)).eraseDups
    s := { s with mem := { bytes := lines.flatMap fun l => (List.range 64).map fun j => (l + BitVec.ofNat 64 j, by'[(l.toNat + j + 64 - phase) % 64]!) } }
  return s

def kv (s : String) : List (String × String) :=
  (s.splitToList (· == ' ')).filterMap fun t => match t.splitToList (· == '=') with | [a, b] => some (a, b) | _ => none

def low (und : List String) (k x y : String) : Bool :=
  GPR.all.any (fun r => r.name .q == k) && [16, 32].any fun n =>
    und.contains s!"{k}.lo{n}" && x.length == 16 && y.length == 16 && x.toList.take (16 - n / 4) == y.toList.take (16 - n / 4)

/-- Two memories are one function: every address that either holds is read in both. -/
def memEq (a b : Mem) : Bool := a == b || (a.bytes ++ b.bytes).all fun (x, _) => a.read x == b.read x

def same (a b : Cpu) : Bool :=
  a.regs == b.regs && a.rip == b.rip && a.flags == b.flags && a.xmm == b.xmm && a.mxcsr == b.mxcsr && a.mmx == b.mmx && a.kmask == b.kmask && a.sys == b.sys
    && a.fsBase == b.fsBase && a.gsBase == b.gsBase && a.oracle.cursor == b.oracle.cursor && a.ms == b.ms && memEq a.mem b.mem

/-- What two ends differ in, but for the bits that are undefined in either. Only a flag or a general register can hold such a bit (D723, D726), so every other
field is compared whole: the text has no ZMM16-31 and not all of MXCSR, and until z127 a difference there alone was filed as an undefined bit. -/
def diff (u0 u1 : List String) (a b : Cpu) : List String :=
  let part (n : String) (p : Bool) : List String := if p then [] else [n]
  let text := ((kv (a.render [])).zip (kv (b.render []))).filterMap fun ((k, p), (k', q)) =>
    if k == k' && p == q then none else if u0.contains k || u1.contains k || low u0 k p q || low u1 k p q then none else some k
  let refusal := match a.ms, b.ms with | none, none => [] | some x, some y => part "refusal-text" (x == y) | _, _ => ["refused-by-one"]
  refusal ++ text ++ part "vectors" (a.xmm == b.xmm) ++ part "mxcsr" (a.mxcsr == b.mxcsr) ++ part "mmx" (a.mmx == b.mmx) ++ part "rip" (a.rip == b.rip) ++ part "kmask" (a.kmask == b.kmask) ++ part "sys" (a.sys == b.sys) ++ part "cursor" (a.oracle.cursor == b.oracle.cursor) ++ part "segbase" (a.fsBase == b.fsBase && a.gsBase == b.gsBase)
    ++ part "mem" (memEq a.mem b.mem)

def und (i : Instr) (s : Cpu) : List String := undefinedFlags i s ++ undefinedRegs i s
def run (i : Instr) (s : Cpu) : Cpu := step i s
end Fuzz
