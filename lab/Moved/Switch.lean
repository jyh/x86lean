import Lean
/-! The switch: one number, set at run time, says which site of the model is moved. 0 is none. -/
namespace Moved

initialize cur : IO.Ref Nat ← IO.mkRef 0
initialize noting : IO.Ref Bool ← IO.mkRef false
initialize noted : IO.Ref (Array Bool) ← IO.mkRef #[]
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
    if ← noting.get then noted.modify fun x => if h : i < x.size then x.set i true else x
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

end Moved
