import Lean
/-! The switch: one number, set at run time, says which site of the model is moved. 0 is none. -/
namespace Moved

initialize cur : IO.Ref Nat ← IO.mkRef 0
initialize noting : IO.Ref Bool ← IO.mkRef false
initialize noted : IO.Ref (Array Bool) ← IO.mkRef #[]

@[noinline] unsafe def movedImpl (i : Nat) : Bool :=
  match unsafeBaseIO (do
    if ← noting.get then noted.modify fun a => if h : i < a.size then a.set i true else a
    return (← cur.get) == i) with
  | b => b

/-- Is site `i` the one that is moved? -/
@[implemented_by movedImpl, never_extract, noinline] opaque moved (i : Nat) : Bool

/-! Each comparison has two numbers: `i` moves the limit one step in, `i + 1` one step out. -/
@[never_extract] def natLe (i a b : Nat) : Bool := if moved i then decide (a + 1 ≤ b) else if moved (i + 1) then decide (a ≤ b + 1) else decide (a ≤ b)
@[never_extract] def natLt (i a b : Nat) : Bool := if moved i then decide (a + 1 < b) else if moved (i + 1) then decide (a < b + 1) else decide (a < b)
@[never_extract] def intLe (i : Nat) (a b : Int) : Bool := if moved i then decide (a + 1 ≤ b) else if moved (i + 1) then decide (a ≤ b + 1) else decide (a ≤ b)
@[never_extract] def intLt (i : Nat) (a b : Int) : Bool := if moved i then decide (a + 1 < b) else if moved (i + 1) then decide (a < b + 1) else decide (a < b)
@[never_extract] def bvUle {w : Nat} (i : Nat) (a b : BitVec w) : Bool := natLe i a.toNat b.toNat
@[never_extract] def bvUlt {w : Nat} (i : Nat) (a b : BitVec w) : Bool := natLt i a.toNat b.toNat
@[never_extract] def bvSle {w : Nat} (i : Nat) (a b : BitVec w) : Bool := intLe i a.toInt b.toInt
@[never_extract] def bvSlt {w : Nat} (i : Nat) (a b : BitVec w) : Bool := intLt i a.toInt b.toInt
/-- An equality: `i` asks for one more, `i + 1` for one less. -/
@[never_extract] def natEq (i a b : Nat) : Bool := if moved i then a == b + 1 else if moved (i + 1) then a + 1 == b else a == b
@[never_extract] def intEq (i : Nat) (a b : Int) : Bool := if moved i then a == b + 1 else if moved (i + 1) then a + 1 == b else a == b
@[never_extract] def bvEq {w : Nat} (i : Nat) (a b : BitVec w) : Bool := if moved i then a == b + 1 else if moved (i + 1) then a + 1 == b else a == b
/-- The least and the greatest of two: `i` moves the first limit one step out, `i + 1` the second. -/
@[never_extract] def natMin (i a b : Nat) : Nat := if moved i then min (a + 1) b else if moved (i + 1) then min a (b + 1) else min a b
@[never_extract] def natMax (i a b : Nat) : Nat := if moved i then max (a - 1) b else if moved (i + 1) then max a (b - 1) else max a b
@[never_extract] def intMin (i : Nat) (a b : Int) : Int := if moved i then min (a + 1) b else if moved (i + 1) then min a (b + 1) else min a b
@[never_extract] def intMax (i : Nat) (a b : Int) : Int := if moved i then max (a - 1) b else if moved (i + 1) then max a (b - 1) else max a b

end Moved
