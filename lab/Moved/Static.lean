import Moved.NumCore
/-! Row 474: ONE number of a definition moved, for good and not by a switch, and the theorem that the definition is the same function.
`mutant` gives the body with one site moved. `lift` walks to the site, asks for `moved = the model's` there (with the conditions of the `if`s on the way as hypotheses),
and carries the answer back by congruence, so that the kernel reads: the moved body = the model's body, at every argument. -/
open Lean Meta
namespace Moved.Static
universe u

/-- Where the moved number stands: `r` is the model's term and `m` the moved one. It IS the moved one. -/
@[reducible] def hole {α : Sort u} (_r m : α) : α := m

def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then match e.getAppArgs[1]! with | .lit (.natVal n) => some n | _ => none else none

/-- What the switch would answer at `i` (`up` false) or at `i + 1` (`up` true), written out: the text of `numNat` and its kin without `pick`. -/
def movedTerm (f : Name) (as : Array Expr) (out : Bool) : MetaM (Expr × Expr) := do
  let k := if out then "Out" else "In"
  match f with
  | ``numNat | ``numInt | ``numBv | ``numTop =>
    let r := as.back!
    return (r, mkAppN (.const (Name.str (Name.str `Moved.Static f.getString!) k) []) ((as.pop.pop).push r))
  | ``numSub =>
    let a := as[1]!; let b := as[2]!
    return (← mkAppM ``HSub.hSub #[a, b], mkAppN (.const (Name.str (Name.str `Moved.Static f.getString!) k) []) #[a, b])
  | _ => throwError "no switch: {f}"

@[reducible] def numNat.In (a : Nat) : Nat := a + 1
@[reducible] def numNat.Out (a : Nat) : Nat := a - 1
@[reducible] def numInt.In (a : Int) : Int := a + 1
@[reducible] def numInt.Out (a : Int) : Int := a - 1
@[reducible] def numBv.In {w : Nat} (a : BitVec w) : BitVec w := a + 1
@[reducible] def numBv.Out {w : Nat} (a : BitVec w) : BitVec w := a - 1
@[reducible] def numTop.In {w : Nat} (a : BitVec w) : BitVec w := a &&& (BitVec.allOnes w >>> 1)
@[reducible] def numTop.Out {w : Nat} (a : BitVec w) : BitVec w := a ^^^ BitVec.twoPow w (w - 1)
@[reducible] def numSub.In (a b : Nat) : Nat := if a < b then b - a else a - b
@[reducible] def numSub.Out (a b : Nat) : Nat := if a < b then 1 else a - b

/-! The control: each written-out answer is the switch's own, whatever `pick` is. `pick i r a b` is asked for `a` and `b`, so the three texts stand side by side. -/
theorem numNat_is (i a : Nat) : Moved.numNat i a = Moved.pick i a (numNat.In a) (numNat.Out a) := rfl
theorem numInt_is (i : Nat) (a : Int) : Moved.numInt i a = Moved.pick i a (numInt.In a) (numInt.Out a) := rfl
theorem numBv_is {w : Nat} (i : Nat) (a : BitVec w) : Moved.numBv i a = Moved.pick i a (numBv.In a) (numBv.Out a) := rfl
theorem numTop_is {w : Nat} (i : Nat) (a : BitVec w) : Moved.numTop i a = Moved.pick i a (numTop.In a) (numTop.Out a) := rfl
theorem numSub_is (i a b : Nat) : Moved.numSub i a b = Moved.pick i (a - b) (numSub.In a b) (numSub.Out a b) := rfl

/-- The body with every switch taken out but site `i`, which stands as `hole`. -/
partial def mutant (site : Nat) (out : Bool) (e : Expr) : MetaM Expr := do
  Meta.transform e (pre := fun e => do
    let f := e.getAppFn
    if let some n := f.constName? then
      if [``numNat, ``numInt, ``numBv, ``numTop, ``numSub].contains n then
        let as := e.getAppArgs
        let ar := if n == ``numBv || n == ``numTop then 3 else if n == ``numSub then 3 else 2
        if as.size < ar then throwError "a switch without its number: {e}"
        let own := as.extract 0 ar
        let ix := if n == ``numBv || n == ``numTop then own[1]! else own[0]!
        let some i := natLit? ix | throwError "a switch whose number is no literal: {ix}"
        let r : Expr ← if n == ``numSub then mkAppM ``HSub.hSub #[own[1]!, own[2]!] else pure own.back!
        let rest := as.extract ar as.size
        if i == site then
          let (r, m) ← if n == ``numBv || n == ``numTop then
              let k := if out then "Out" else "In"
              pure (r, mkAppN (.const (Name.str (Name.str `Moved.Static n.getString!) k) []) #[own[0]!, r])
            else movedTerm n own out
          let α ← inferType r
          let u ← getLevel α
          return .visit (mkAppN (mkApp3 (.const ``hole [u]) α (.mdata {} r) m) rest)
        else return .visit (mkAppN r rest)
    return .continue)

def isHole (e : Expr) : Bool := e.isAppOfArity ``hole 3
def hasHole (e : Expr) : Bool := (e.find? (·.isConstOf ``hole)).isSome

/-- The model's side: the hole answers `r`. -/
def plain (e : Expr) : Expr := e.replace fun e => if e.isAppOf ``hole then
    let as := e.getAppArgs
    some (mkAppN as[1]! (as.extract 3 as.size)) else none
/-- The moved side: the hole answers `m`. -/
def moved' (e : Expr) : Expr := e.replace fun e => if e.isAppOf ``hole then
    let as := e.getAppArgs
    some (mkAppN as[2]! (as.extract 3 as.size)) else none

theorem ite_eq {α : Sort u} {c : Prop} [Decidable c] {a a' b b' : α} (h : c → a = a') (k : ¬c → b = b') : ite c a b = ite c a' b' := by
  split
  · exact h ‹_›
  · exact k ‹_›
theorem dite_eq {α : Sort u} {c : Prop} [Decidable c] {a a' : c → α} {b b' : ¬c → α} (h : ∀ x, a x = a' x) (k : ∀ x, b x = b' x) : dite c a b = dite c a' b' := by
  split
  · exact h _
  · exact k _

/-- A fold over `0 .. n-1` asks its step only there. -/
theorem foldl_range {α : Type u} (n : Nat) (f g : α → Nat → α) (a : α) (h : ∀ a i, i < n → f a i = g a i) : (List.range n).foldl f a = (List.range n).foldl g a := by
  have key : ∀ (l : List Nat) (a : α), (∀ i ∈ l, i < n) → l.foldl f a = l.foldl g a := by
    intro l
    induction l with
    | nil => intro a _; rfl
    | cons i l ih =>
      intro a k
      rw [List.foldl_cons, List.foldl_cons, h a i (k i (List.mem_cons_self ..))]
      exact ih _ fun j m => k j (List.mem_cons_of_mem _ m)
  exact key _ a fun i m => List.mem_range.mp m

/-- A proof of `moved' e = plain e`. The goal is given to `ask` at each hole, or, with `at?`, at the innermost node on the way that `at?` names. -/
partial def lift (ask : Expr → Expr → MetaM Expr) (here : Expr → MetaM Bool) (e : Expr) : MetaM Expr := do
  if isHole e then
    let as := e.getAppArgs
    if hasHole as[1]! then throwError "a hole in a hole"
    return ← ask as[2]! as[1]!
  if ← here e then return ← ask (moved' e) (plain e)
  let go := lift ask here
  /- The number stands in a proposition AND in the instance that decides it: both move at once, so the number itself is what is abstracted. -/
  let whole : MetaM Expr := do
    let some h := e.find? (fun x => isHole x && !x.hasLooseBVars) | throwError "a number under a binder of a condition"
    let as := h.getAppArgs
    if hasHole as[1]! then throwError "a hole in a hole"
    let c ← withLocalDeclD `z (← inferType as[1]!) fun z => do
      let b := e.replace fun x => if x == h then some z else none
      if hasHole b then throwError "two holes in a condition"
      mkLambdaFVars #[z] b
    mkCongrArg c (← ask as[2]! as[1]!)
  match e with
  | .mdata _ e => go e
  | .lam n t b bi => withLocalDecl n bi t fun x => do mkFunExt (← mkLambdaFVars #[x] (← go (b.instantiate1 x)))
  | .letE n t v b _ =>
    -- a `have` is read as a `let`: the goal may need the value. The value first, then the body under the model's value
    let c := Expr.lam n t (moved' b) .default
    let p? ← if hasHole v then some <$> mkCongrArg c (← go v) else pure none
    let q? ← if hasHole b then some <$> (withLetDecl n t (plain v) fun x => do mkLetFVars (generalizeNondepLet := false) #[x] (← go (b.instantiate1 x))) else pure none
    match p?, q? with
    | some p, some q => mkEqTrans p q
    | some p, none => return p
    | none, some q => return q
    | none, none => throwError "no hole in a let"
  | .proj s i x =>
    let c ← withLocalDeclD `z (← inferType (plain x)) fun z => mkLambdaFVars #[z] (.proj s i z)
    mkCongrArg c (← go x)
  | .app .. =>
    let f := e.getAppFn
    let as := e.getAppArgs
    -- a function applied where it stands, and a local function that is given one with the number in it: its body, at these arguments
    if f.consumeMData.isLambda && hasHole f then return ← go (f.consumeMData.beta as)
    if let .fvar x := f then if let some v := (← x.getDecl).value? (allowNondep := true) then
      if v.consumeMData.isLambda && as.any (fun a => a.consumeMData.isLambda && hasHole a) then return ← go (v.consumeMData.beta as)
    if f.isConst then
      for a in as do if hasHole a && !a.consumeMData.isLambda then
        if (← isClass? (← inferType (plain a))) == some ``Decidable then return ← whole
    if f.isConstOf ``List.foldl && as.size == 5 && hasHole as[2]! && as[2]!.isLambda && !(hasHole as[3]!) && as[4]!.isAppOfArity ``List.range 1 && !(hasHole as[4]!) then
      let n := as[4]!.appArg!
      let p ← withLocalDeclD `a as[0]! fun a => withLocalDeclD `i (mkConst ``Nat) fun i => do
        withLocalDeclD `h (← mkAppM ``LT.lt #[i, n]) fun h => do mkLambdaFVars #[a, i, h] (← go (as[2]!.beta #[a, i]))
      return ← mkAppOptM ``Moved.Static.foldl_range #[as[0]!, n, moved' as[2]!, plain as[2]!, as[3]!, p]
    if f.isConstOf ``ite && as.size ≥ 5 && !(hasHole as[1]!) then
      let c := as[1]!; let a := as[3]!; let b := as[4]!
      if hasHole a || hasHole b then
        let pa ← withLocalDeclD `h c fun h => do mkLambdaFVars #[h] (← if hasHole a then go a else mkEqRefl a)
        let pb ← withLocalDeclD `h (mkNot c) fun h => do mkLambdaFVars #[h] (← if hasHole b then go b else mkEqRefl b)
        let mut p ← mkAppOptM ``Moved.Static.ite_eq #[as[0]!, c, as[2]!, moved' a, plain a, moved' b, plain b, pa, pb]
        for x in as.extract 5 as.size do p ← mkCongrFun p x
        return p
    if f.isConstOf ``dite && as.size ≥ 5 && !(hasHole as[1]!) then
      let c := as[1]!; let a := as[3]!; let b := as[4]!
      if (hasHole a || hasHole b) && a.isLambda && b.isLambda then
        let pa ← withLocalDeclD `h c fun h => do let a := a.beta #[h]; mkLambdaFVars #[h] (← if hasHole a then go a else mkEqRefl a)
        let pb ← withLocalDeclD `h (mkNot c) fun h => do let b := b.beta #[h]; mkLambdaFVars #[h] (← if hasHole b then go b else mkEqRefl b)
        let mut p ← mkAppOptM ``Moved.Static.dite_eq #[as[0]!, c, as[2]!, moved' a, plain a, moved' b, plain b, pa, pb]
        for x in as.extract 5 as.size do p ← mkCongrFun p x
        return p
    if hasHole f then
      if as.any hasHole then throwError "holes in a function and in its argument"
      let mut p ← go f
      for x in as do p ← mkCongrFun p x
      return p
    -- one argument after another: those before stand as the model has them, those after as moved
    let mut p? : Option Expr := none
    for h : j in [0:as.size] do
      unless hasHole as[j] do continue
      let t ← inferType (plain as[j])
      let around := as.mapIdx fun k a => if k < j then plain a else moved' a
      let c ← withLocalDeclD `z t fun z => mkLambdaFVars #[z] (mkAppN f (around.set! j z))
      let q ← mkCongrArg c (← go as[j])
      p? := some (← match p? with | some p => mkEqTrans p q | none => pure q)
    match p? with | some p => return p | none => throwError "no hole in {e}"
  | _ => throwError "no hole in {e}"

end Moved.Static
