import Lean
/-! The switch: one number, set at run time, says which site of the model is moved. 0 is none. -/
namespace Moved

initialize cur : IO.Ref Nat ← IO.mkRef 0
initialize noting : IO.Ref Bool ← IO.mkRef false
initialize noted : IO.Ref (Array Bool) ← IO.mkRef #[]
/-- While noting: would this moved model have answered otherwise, at one read at least? A moved model that never would is the same run, so nobody need be asked. -/
initialize would : IO.Ref (Array Bool) ← IO.mkRef #[]
/-- Has the moved comparison answered otherwise than the model's since this was last cleared? If not, nobody has stood at the limit. -/
initialize parted : IO.Ref Bool ← IO.mkRef false

@[noinline] unsafe def movedImpl (i : Nat) : Bool :=
  match unsafeBaseIO (do
    if ← noting.get then noted.modify fun a => if h : i < a.size then a.set i true else a
    return (← cur.get) == i) with
  | b => b

/-- Is site `i` the one that is moved? -/
@[implemented_by movedImpl, never_extract, noinline] opaque moved (i : Nat) : Bool

@[noinline] unsafe def pickImpl {α : Type} [BEq α] (i : Nat) (r a b : α) : α :=
  match unsafeBaseIO (do
    if ← noting.get then
      noted.modify fun x => if h : i < x.size then x.set i true else x
      if a != r then would.modify fun x => if h : i < x.size then x.set i true else x
      if b != r then would.modify fun x => if h : i + 1 < x.size then x.set (i + 1) true else x
    let c ← cur.get
    let v := if c == i then a else if c == i + 1 then b else r
    if v != r then parted.set true
    return v) with
  | v => v

/-- The model's answer `r`, or `a` when site `i` is moved, or `b` when `i + 1` is. -/
@[implemented_by pickImpl, never_extract, noinline] opaque pick {α : Type} [BEq α] (i : Nat) (r a b : α) : α := r

/-! Each comparison has two numbers: `i` moves the limit one step in, `i + 1` one step out. -/
@[never_extract] def natLe (i a b : Nat) : Bool := pick i (decide (a ≤ b)) (decide (a + 1 ≤ b)) (decide (a ≤ b + 1))
@[never_extract] def natLt (i a b : Nat) : Bool := pick i (decide (a < b)) (decide (a + 1 < b)) (decide (a < b + 1))
@[never_extract] def intLe (i : Nat) (a b : Int) : Bool := pick i (decide (a ≤ b)) (decide (a + 1 ≤ b)) (decide (a ≤ b + 1))
@[never_extract] def intLt (i : Nat) (a b : Int) : Bool := pick i (decide (a < b)) (decide (a + 1 < b)) (decide (a < b + 1))
@[never_extract] def bvUle {w : Nat} (i : Nat) (a b : BitVec w) : Bool := natLe i a.toNat b.toNat
@[never_extract] def bvUlt {w : Nat} (i : Nat) (a b : BitVec w) : Bool := natLt i a.toNat b.toNat
@[never_extract] def bvSle {w : Nat} (i : Nat) (a b : BitVec w) : Bool := intLe i a.toInt b.toInt
@[never_extract] def bvSlt {w : Nat} (i : Nat) (a b : BitVec w) : Bool := intLt i a.toInt b.toInt
/-- An equality: `i` asks for one more, `i + 1` for one less. -/
@[never_extract] def natEq (i a b : Nat) : Bool := pick i (a == b) (a == b + 1) (a + 1 == b)
@[never_extract] def intEq (i : Nat) (a b : Int) : Bool := pick i (a == b) (a == b + 1) (a + 1 == b)
@[never_extract] def bvEq {w : Nat} (i : Nat) (a b : BitVec w) : Bool := pick i (a == b) (a == b + 1) (a + 1 == b)
/-- The least and the greatest of two: `i` moves the first limit one step out, `i + 1` the second. -/
@[never_extract] def natMin (i a b : Nat) : Nat := pick i (min a b) (min (a + 1) b) (min a (b + 1))
@[never_extract] def natMax (i a b : Nat) : Nat := pick i (max a b) (max (a - 1) b) (max a (b - 1))
@[never_extract] def intMin (i : Nat) (a b : Int) : Int := pick i (min a b) (min (a + 1) b) (min a (b + 1))
@[never_extract] def intMax (i : Nat) (a b : Int) : Int := pick i (max a b) (max (a - 1) b) (max a (b - 1))

/-! Row 458: a number that no comparison reads. `i` makes a literal one more, `i + 1` one less. -/
@[never_extract] def numNat (i a : Nat) : Nat := pick i a (a + 1) (a - 1)
@[never_extract] def numInt (i : Nat) (a : Int) : Int := pick i a (a + 1) (a - 1)
@[never_extract] def numBv {w : Nat} (i : Nat) (a : BitVec w) : BitVec w := pick i a (a + 1) (a - 1)
/-- A result of a written width: `i` loses its top bit, `i + 1` turns it. -/
@[never_extract] def numTop {w : Nat} (i : Nat) (a : BitVec w) : BitVec w := pick i a (a &&& (BitVec.allOnes w >>> 1)) (a ^^^ BitVec.twoPow w (w - 1))
/-- A subtraction that stops at 0: `i` answers the difference the other way round, `i + 1` answers 1. -/
@[never_extract] def numSub (i a b : Nat) : Nat := pick i (a - b) (if a < b then b - a else a - b) (if a < b then 1 else a - b)

/-! Row 472: the copied `step` writes down what it is called with, while `hearing` is on. So the instructions of every pin are had, whatever shape the pin has. -/
initialize hearing : IO.Ref Bool ← IO.mkRef false
initialize heardAll : IO.Ref (Array (NonScalar × NonScalar)) ← IO.mkRef #[]

@[noinline] unsafe def heardImpl {α β γ : Type} (a : α) (b : β) (r : γ) : γ :=
  match unsafeBaseIO (do
    if ← hearing.get then heardAll.modify (·.push (unsafeCast a, unsafeCast b))
    return r) with
  | r => r

@[implemented_by heardImpl, never_extract, noinline] opaque heard {α β γ : Type} (a : α) (b : β) (r : γ) : γ := r

end Moved
