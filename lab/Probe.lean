import X86
/-! The functions of numbers in the model that hold comparisons, behind one signature. -/
open X86
namespace Probe
def fmt (d : Bool) : SoftFloat.Fmt := if d then SoftFloat.binary64 else SoftFloat.binary32
def b0 (b : Bool) : BitVec 64 := if b then 1 else 0
def names : List String := ["add", "sub", "mul", "div", "fma", "sqrt", "cvtToInt64", "cvtToInt32", "trunc64", "trunc32", "i2f64", "i2f32", "f64to32", "f32to64", "round", "rndscale", "reduce",
  "getexp", "getmant", "range", "scalef", "fpclass", "fcmp", "rcp", "rsqrt", "rcp14", "rsqrt14"]
def arity : List Nat := [2, 2, 2, 2, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 1]
def call (k : Nat) (d : Bool) (rc p : Nat) (a b c : BitVec 64) : BitVec 64 × BitVec 32 :=
  let f := fmt d
  match k with
  | 0 => SoftFloat.faddsub f rc false a b
  | 1 => SoftFloat.faddsub f rc true a b
  | 2 => SoftFloat.fmul f rc a b
  | 3 => SoftFloat.fdiv f rc a b
  | 4 => SoftFloat.ffma f rc (p % 2 == 1) (p / 2 % 2 == 1) a b c
  | 5 => SoftFloat.fsqrt f rc a
  | 6 => SoftFloat.cvtToInt f 64 rc a
  | 7 => SoftFloat.cvtToInt f 32 rc a
  | 8 => (SoftFloat.truncToInt f 64 a, SoftFloat.truncFlags f 64 a)
  | 9 => (SoftFloat.truncToInt f 32 a, SoftFloat.truncFlags f 32 a)
  | 10 => SoftFloat.i2f f true rc a
  | 11 => SoftFloat.i2f f false rc a
  | 12 => SoftFloat.f64to32 rc a
  | 13 => (SoftFloat.f32to64 a, 0)
  | 14 => roundLane d rc a
  | 15 => rndscaleLane d p rc a
  | 16 => reduceLane d p rc a
  | 17 => getexpLane d a
  | 18 => getmantLane d (BitVec.ofNat 4 p) a
  | 19 => rangeLane d (BitVec.ofNat 4 p) a b
  | 20 => scalefLane d rc a b
  | 21 => (b0 (fpClassHolds d (rc % 2 == 1) (BitVec.ofNat 8 (2 ^ (p % 8))) a.toNat), 0)
  | 22 => (match SoftFloat.fcmp f a b with | .lt => 0 | .eq => 1 | .gt => 2 | .unord => 3, 0)
  | 23 => (BitVec.ofNat 64 (Bound.rcpLane (a.toNat % 2 ^ 32)), 0)
  | 24 => (BitVec.ofNat 64 (Bound.rsqrtLane (a.toNat % 2 ^ 32)), 0)
  | 25 => (BitVec.ofNat 64 (if d then (Bound14.rcp14Lane64 a.toNat).getD (2 ^ 64 - 1) else (Bound14.rcp14Lane32 (a.toNat % 2 ^ 32)).getD (2 ^ 64 - 1)), 0)
  | _ => (BitVec.ofNat 64 (if d then (Bound14.rsqrt14Lane64 a.toNat).getD (2 ^ 64 - 1) else (Bound14.rsqrt14Lane32 (a.toNat % 2 ^ 32)).getD (2 ^ 64 - 1)), 0)
end Probe
