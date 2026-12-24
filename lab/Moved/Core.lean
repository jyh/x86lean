import Lean
import Moved.Switch
/-! The rewrite: every comparison of two numbers in the value of a definition gets a number and reads the switch. -/
open Lean Meta
namespace Moved

structure Site where
  id : Nat
  decl : Name
  kind : String
  text : String
  deriving Inhabited

structure St where
  next : Nat := 1
  sites : Array Site := #[]
  held : Array (Name × String) := #[]

abbrev M := ReaderT Name (StateRefT St MetaM)

inductive Num | nat | int | bv (w : Expr)

def num? (α : Expr) : MetaM (Option Num) := do
  let α ← whnfR α
  if α.isConstOf ``Nat then return some .nat
  if α.isConstOf ``Int then return some .int
  if α.isAppOfArity ``BitVec 1 then return some (.bv α.appArg!)
  return none

def short (e : Expr) : MetaM String := do
  let s := toString (← ppExpr e)
  let s := " ".intercalate ((s.split Char.isWhitespace).toList.map (·.toString) |>.filter (· ≠ ""))
  return if s.length > 90 then (s.take 87).toString ++ "..." else s

def newSite (kind : String) (a b : Expr) : M Expr := do
  let i := (← get).next
  let t := s!"{← short a} {kind} {← short b}"
  let d ← read
  modify fun s => { s with next := i + 2, sites := s.sites.push ⟨i, d, kind, t⟩ }
  return mkRawNatLit i

/-- The Boolean that stands for the comparison `a rel b`. -/
def cmp (rel : String) (n : Num) (a b : Expr) : M Expr := do
  let i ← newSite rel a b
  let i := mkApp3 (.const ``OfNat.ofNat [0]) (.const ``Nat []) i (mkApp (.const ``instOfNatNat []) i)
  return match n, rel with
  | .nat, "≤" => mkApp3 (.const ``natLe []) i a b
  | .nat, "<" => mkApp3 (.const ``natLt []) i a b
  | .nat, _ => mkApp3 (.const ``natEq []) i a b
  | .int, "≤" => mkApp3 (.const ``intLe []) i a b
  | .int, "<" => mkApp3 (.const ``intLt []) i a b
  | .int, _ => mkApp3 (.const ``intEq []) i a b
  | .bv w, "≤" => mkApp4 (.const ``bvUle []) w i a b
  | .bv w, "<" => mkApp4 (.const ``bvUlt []) w i a b
  | .bv w, "≤s" => mkApp4 (.const ``bvSle []) w i a b
  | .bv w, "<s" => mkApp4 (.const ``bvSlt []) w i a b
  | .bv w, _ => mkApp4 (.const ``bvEq []) w i a b

def isTrueProp (b : Expr) : Expr := mkApp3 (.const ``Eq [1]) (.const ``Bool []) b (.const ``Bool.true [])

def hold (why : String) : M Unit := do let d ← read; modify fun s => { s with held := s.held.push (d, why) }

mutual
partial def visit (e : Expr) : M Expr := do
  match e with
  | .lam n t b bi => withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← visit (b.instantiate1 x))
  | .letE n t v b nd =>
    let v' ← visit v
    withLetDecl n t v' (nondep := nd) fun x => do mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[x] (← visit (b.instantiate1 x))
  | .mdata _ e => visit e
  | .proj s i x => return .proj s i (← visit x)
  | .app .. => visitApp e
  | _ => return e

partial def visitProp (p : Expr) : M Expr := do
  let p := p.consumeMData
  match p.getAppFnArgs with
  | (``LE.le, #[α, _, a, b]) => order "≤" α a b p
  | (``LT.lt, #[α, _, a, b]) => order "<" α a b p
  | (``GE.ge, #[α, _, a, b]) => order "≤" α b a p
  | (``GT.gt, #[α, _, a, b]) => order "<" α b a p
  | (``Eq, #[α, a, b]) =>
    if let some n ← num? α then return isTrueProp (← cmp "=" n (← visit a) (← visit b))
    return mkApp3 p.getAppFn α (← visit a) (← visit b)
  | (``Ne, #[α, a, b]) =>
    if let some n ← num? α then return mkNot (isTrueProp (← cmp "=" n (← visit a) (← visit b)))
    return mkApp3 p.getAppFn α (← visit a) (← visit b)
  | (``And, #[a, b]) => return mkAnd (← visitProp a) (← visitProp b)
  | (``Or, #[a, b]) => return mkOr (← visitProp a) (← visitProp b)
  | (``Not, #[a]) => return mkNot (← visitProp a)
  | (``ite, #[_, c, i, a, b]) =>
    let c' ← visitProp c
    return mkApp5 p.getAppFn (.sort 0) c' (← if c' == c then pure i else decInst c') (← visitProp a) (← visitProp b)
  | _ => hold s!"a proposition of another shape: {← short p}"; return p
where
  order (rel : String) (α a b p : Expr) : M Expr := do
    if let some n ← num? α then return isTrueProp (← cmp rel n (← visit a) (← visit b))
    hold s!"an order of another type: {← short p}"; return p

partial def decInst (c : Expr) : M Expr := synthInstance (mkApp (.const ``Decidable []) c)

/-- `min a b` and `max a b` on numbers: `i` moves the first limit one step out, `i + 1` the second. -/
partial def bound (kind : String) (as : Array Expr) : M (Option Expr) := do
  let some n ← num? as[0]! | return none
  let c := match n, kind with
    | .nat, "min" => ``natMin | .nat, _ => ``natMax | .int, "min" => ``intMin | .int, _ => ``intMax | _, _ => .anonymous
  if c.isAnonymous then return none
  let i ← newSite kind as[2]! as[3]!
  let i := mkApp3 (.const ``OfNat.ofNat [0]) (.const ``Nat []) i (mkApp (.const ``instOfNatNat []) i)
  return some (mkApp3 (.const c []) i (← visit as[2]!) (← visit as[3]!))

partial def visitApp (e : Expr) : M Expr := do
  let f := e.getAppFn
  let as := e.getAppArgs
  if f.isLambda then return ← visit (e.headBeta)
  let more (k : Nat) (r : Expr) : M Expr := do return mkAppN r (← (as.extract k as.size).mapM visit)
  match f.constName?, as.size with
  | some ``ite, n => if n ≥ 5 then
      let c ← visitProp as[1]!
      return ← more 5 (mkApp5 f as[0]! c (← if c == as[1]! then pure as[2]! else decInst c) (← visit as[3]!) (← visit as[4]!))
  | some ``dite, n => if n ≥ 5 then
      let t := as[3]!; let el := as[4]!
      if t.isLambda && el.isLambda && !t.bindingBody!.hasLooseBVars && !el.bindingBody!.hasLooseBVars then
        let c ← visitProp as[1]!
        let t' := .lam `h c (← visit t.bindingBody!) .default
        let e' := .lam `h (mkNot c) (← visit el.bindingBody!) .default
        return ← more 5 (mkApp5 f as[0]! c (← if c == as[1]! then pure as[2]! else decInst c) t' e')
      else
        hold s!"a branch that uses the proof of its condition: {← short as[1]!}"
        return ← more 5 (mkApp5 f as[0]! as[1]! as[2]! (← visit t) (← visit el))
  | some ``Decidable.decide, 2 =>
      let c ← visitProp as[0]!
      return mkApp2 f c (← if c == as[0]! then pure as[1]! else decInst c)
  | some ``BEq.beq, 4 =>
      if let some n ← num? as[0]! then return ← cmp "=" n (← visit as[2]!) (← visit as[3]!)
  | some ``bne, 4 =>
      if let some n ← num? as[0]! then return mkApp (.const ``Bool.not []) (← cmp "=" n (← visit as[2]!) (← visit as[3]!))
  | some ``BitVec.ult, 3 => return ← cmp "<" (.bv as[0]!) (← visit as[1]!) (← visit as[2]!)
  | some ``BitVec.ule, 3 => return ← cmp "≤" (.bv as[0]!) (← visit as[1]!) (← visit as[2]!)
  | some ``BitVec.slt, 3 => return ← cmp "<s" (.bv as[0]!) (← visit as[1]!) (← visit as[2]!)
  | some ``Min.min, 4 => if let some r ← bound "min" as then return r
  | some ``Max.max, 4 => if let some r ← bound "max" as then return r
  | some ``BitVec.sle, 3 => return ← cmp "≤s" (.bv as[0]!) (← visit as[1]!) (← visit as[2]!)
  | _, _ => pure ()
  -- any other application: an argument that is a type, a proof or an instance is left; one that a type depends on is tried
  let f' ← if f.isConst || f.isFVar then pure f else visit f
  let info ← getFunInfoNArgs f as.size
  let mut out := as
  for h : j in [0:as.size] do
    let a := as[j]
    if a.isFVar || a.isConst || a.isLit || a.isSort then continue
    if h2 : j < info.paramInfo.size then
      if info.paramInfo[j].isInstImplicit then continue
    let ty ← whnfR (← inferType a)
    if ty.isSort || (← isProp ty) || (← isTypeFormerType ty) then continue
    let old ← get
    let a' ← visit a
    if (← get).next == old.next then continue
    let try' := out.set! j a'
    let dep := if h2 : j < info.paramInfo.size then info.paramInfo[j].hasFwdDeps || info.resultDeps.contains j else true
    if dep then
      if ← isTypeCorrect (mkAppN f' try') then out := try'
      else
        let lost := (← get).next - old.next
        set { old with held := old.held.push (← read, s!"{lost / 2} comparison(s) that a type depends on: {← short a}") }
    else out := try'
  return mkAppN f' out
end

/-- Is the definition made by a `deriving` clause? Its comparisons are of constructors, not of the model's numbers. -/
def derived (n : Name) : Bool := n.components.any fun c => ["instDecidableEq", "instBEq", "instRepr", "instInhabited"].any (·.isPrefixOf c.toString)

/-- The value that the compiler reads: a recursive function's is its `_unsafe_rec`. -/
def codeOf (env : Environment) (n : Name) : Option (Expr × Expr) := do
  let m := Compiler.mkUnsafeRecName n
  let ci ← (env.find? m) <|> (env.find? n)
  match ci with
  | .defnInfo v => some (v.type, v.value)
  | .opaqueInfo v => some (v.type, v.value)
  | _ => none

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def unrec (n : Name) : Name := (Compiler.isUnsafeRecName? n).getD n

/-- Every definition of the chosen modules that the roots reach through values. -/
partial def reach (env : Environment) (inScope : Name → Bool) (roots : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut todo := roots
  while h : 0 < todo.size do
    let n := unrec todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless inScope (moduleOf env n) do continue
    if let some (_, v) := codeOf env n then
      out := out.push n
      todo := todo ++ v.getUsedConstants
  return out

end Moved
