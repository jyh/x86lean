import Moved.Core
/-! Row 458: the numbers of the model that no comparison reads. Kinds: `lit`, a literal (one more, one less); `width`, a literal that is the width of a result
(its top bit is lost); `sub`, a subtraction of naturals that stops at 0 (it answers the difference the other way round); `match`, a match on a number (its subject one more, one less). -/
open Lean Meta
namespace Moved.Num

/-- A literal of a number type, with its value. -/
def lit? (e : Expr) : MetaM (Option (Num × Nat)) := do
  match e.consumeMData with
  | .lit (.natVal n) => return some (.nat, n)
  | e => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[α, .lit (.natVal n), _]) => return (← num? α).map (·, n)
    | (``BitVec.ofNat, #[w, v]) =>
      match v.consumeMData with
      | .lit (.natVal n) => return some (.bv w, n)
      | v => match v.getAppFnArgs with
        | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => return some (.bv w, n)
        | _ => return none
    | _ => return none

structure Ctx where
  decl : Name
  recursive : Bool
  parent : Option Expr := none

abbrev M := ReaderT Ctx (StateRefT St MetaM)

def hold (why : String) : M Unit := do let c ← read; modify fun s => { s with held := s.held.push (c.decl, why) }

def newSite (kind text : String) : M Expr := do
  let i := (← get).next
  let c ← read
  let t := (if c.recursive then "[rec] " else "") ++ text
  modify fun s => { s with next := i + 2, sites := s.sites.push ⟨i, c.decl, kind, t⟩ }
  return mkApp3 (.const ``OfNat.ofNat [0]) (.const ``Nat []) (mkRawNatLit i) (mkApp (.const ``instOfNatNat []) (mkRawNatLit i))

def under : M String := do match (← read).parent with | some p => return s!" in {← short p}" | none => return ""

def moveLit (n : Num) (v : Nat) (e : Expr) : M Expr := do
  let i ← newSite "lit" ((match n, v with | .nat, 0 => "[0] " | _, _ => "") ++ s!"{v}{← under}")
  return match n with
  | .nat => mkApp2 (.const ``numNat []) i e
  | .int => mkApp2 (.const ``numInt []) i e
  | .bv w => mkApp3 (.const ``numBv []) w i e

/-- The new application is type correct, and of the old one's type. -/
def sameType (old new : Expr) : MetaM Bool := do
  unless ← isTypeCorrect new do return false
  withNewMCtxDepth (isDefEq (← inferType old) (← inferType new))

mutual
partial def visit (e : Expr) : M Expr := do
  if let some (n, v) ← lit? e then return ← moveLit n v e
  match e with
  | .lam n t b bi => withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← visit (b.instantiate1 x))
  | .letE n t v b nd =>
    let v' ← visit v
    withLetDecl n t v' (nondep := nd) fun x => do mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[x] (← visit (b.instantiate1 x))
  | .mdata _ e => visit e
  | .proj s i x => return .proj s i (← visit x)
  | .app .. => withReader (fun c => { c with parent := some e }) (visitApp e)
  | _ => return e

/-- The operand of a comparison: a literal that stands there alone was moved by D708. -/
partial def operand (e : Expr) : M Expr := do if (← lit? e).isSome then return e else visit e

partial def visitProp (p : Expr) : M Expr := do
  let p := p.consumeMData
  match p.getAppFnArgs with
  | (``LE.le, #[α, i, a, b]) | (``LT.lt, #[α, i, a, b]) | (``GE.ge, #[α, i, a, b]) | (``GT.gt, #[α, i, a, b]) =>
    return mkApp4 p.getAppFn α i (← operand a) (← operand b)
  | (``Eq, #[α, a, b]) | (``Ne, #[α, a, b]) => return mkApp3 p.getAppFn α (← operand a) (← operand b)
  | (``And, #[a, b]) => return mkAnd (← visitProp a) (← visitProp b)
  | (``Or, #[a, b]) => return mkOr (← visitProp a) (← visitProp b)
  | (``Not, #[a]) => return mkNot (← visitProp a)
  | (``ite, #[_, c, i, a, b]) =>
    let c' ← visitProp c
    return mkApp5 p.getAppFn (.sort 0) c' (← inst c' i) (← visitProp a) (← visitProp b)
  | _ => hold s!"a proposition of another shape: {← short p}"; return p

/-- The decision procedure that stood there, if it still decides `c`; it can hold the old value of a `let`, and then another is made. -/
partial def inst (c old : Expr) : M Expr := do
  let t := mkApp (.const ``Decidable []) c
  if ← isTypeCorrect old then if ← withNewMCtxDepth (isDefEq (← inferType old) t) then return old
  synthInstance t

partial def visitApp (e : Expr) : M Expr := do
  let f := e.getAppFn
  let as := e.getAppArgs
  if f.isLambda then return ← visit (e.headBeta)
  let more (k : Nat) (r : Expr) : M Expr := do return mkAppN r (← (as.extract k as.size).mapM visit)
  match f.constName?, as.size with
  | some ``ite, n => if n ≥ 5 then
      let c ← visitProp as[1]!
      return ← more 5 (mkApp5 f as[0]! c (← inst c as[2]!) (← visit as[3]!) (← visit as[4]!))
  | some ``dite, n => if n ≥ 5 then
      let t := as[3]!; let el := as[4]!
      if t.isLambda && el.isLambda && !t.bindingBody!.hasLooseBVars && !el.bindingBody!.hasLooseBVars then
        let c ← visitProp as[1]!
        let t' := .lam `h c (← visit t.bindingBody!) .default
        let e' := .lam `h (mkNot c) (← visit el.bindingBody!) .default
        return ← more 5 (mkApp5 f as[0]! c (← inst c as[2]!) t' e')
      else
        hold s!"a branch that uses the proof of its condition: {← short as[1]!}"
        return ← more 5 (mkApp5 f as[0]! as[1]! as[2]! (← visit t) (← visit el))
  | some ``Decidable.decide, 2 =>
      let c ← visitProp as[0]!
      return mkApp2 f c (← inst c as[1]!)
  | some ``BEq.beq, 4 | some ``bne, 4 =>
      if (← num? as[0]!).isSome then return mkApp4 f as[0]! as[1]! (← operand as[2]!) (← operand as[3]!)
  | some ``BitVec.ult, 3 | some ``BitVec.ule, 3 | some ``BitVec.slt, 3 | some ``BitVec.sle, 3 => return mkApp3 f as[0]! (← operand as[1]!) (← operand as[2]!)
  | some ``Min.min, 4 | some ``Max.max, 4 => if (← num? as[0]!).isSome then return mkApp4 f as[0]! as[1]! (← operand as[2]!) (← operand as[3]!)
  | some ``HSub.hSub, 6 =>
      if let some .nat ← num? as[0]! then
        if let some .nat ← num? as[1]! then
          let a ← visit as[4]!; let b ← visit as[5]!
          return mkApp3 (.const ``numSub []) (← newSite "sub" (← short e)) a b
  | _, _ => pure ()
  -- the switch around a subject is put on at the end: put on first, its own number was visited and counted as one of the model's (29 of them, D713)
  let mut wraps : Array (Nat × (Expr → Expr)) := #[]
  -- a match on a number that has a literal among its patterns: the subject is moved, unless the definition calls itself (its fuel)
  if let some c := f.constName? then
    if let some mi ← getMatcherInfo? c then
      for j in [mi.getFirstDiscrPos : mi.getFirstDiscrPos + mi.numDiscrs] do
        if let some n ← num? (← inferType as[j]!) then
          if (← read).recursive then hold s!"a match on a number in a definition that calls itself: {← short as[j]!}"
          else
            let i ← newSite "match" s!"match {← short as[j]!}"
            let g : Expr → Expr := match n with
              | .nat => mkApp2 (.const ``numNat []) i | .int => mkApp2 (.const ``numInt []) i | .bv w => mkApp3 (.const ``numBv []) w i
            wraps := wraps.push (j, g)
            unless ← isTypeCorrect (mkAppN f (as.set! j (g as[j]!))) do throwError "a match that a type depends on: {e}"
  let f' ← if f.isConst || f.isFVar then pure f else visit f
  let info ← getFunInfoNArgs f as.size
  let mut out := as
  let mut width := false
  for h : j in [0:as.size] do
    let a := as[j]!
    if a.isFVar || a.isConst || a.isSort then continue
    let some pi := info.paramInfo[j]? | do out := out.set! j (← visit a); continue
    if pi.isInstImplicit then continue
    let ty ← whnfR (← inferType a)
    if ty.isSort || (← isProp ty) || (← isTypeFormerType ty) then continue
    -- a literal of an implicit argument is the width of an operand: the operand's own type says it
    if !pi.isExplicit then if (← lit? a).isSome then continue
    let dep := pi.hasFwdDeps || info.resultDeps.contains j
    if dep then if let some _ ← lit? a then
      let old ← get
      let try' := out.set! j (← visit a)
      if ← sameType (mkAppN f' out) (mkAppN f' try') then out := try' else set old; width := true
      continue
    let old ← get
    let a' ← visit a
    if (← get).next == old.next then continue
    let try' := out.set! j a'
    if dep then
      if ← sameType (mkAppN f' out) (mkAppN f' try') then out := try'
      else
        let lost := (← get).next - old.next
        set { old with held := old.held.push ((← read).decl, s!"{lost / 2} number(s) that a type depends on: {← short a} in {← short e}") }
    else out := try'
  for (j, g) in wraps do out := out.set! j (g out[j]!)
  let r := mkAppN f' out
  if width then
    let ty ← whnfR (← inferType r)
    if ty.isAppOfArity ``BitVec 1 then
      -- a widening: the source is narrower, so the top bit is 0 always and `in` is the same function
      let mut wide := false
      if f.isConstOf ``BitVec.setWidth && as.size == 3 then
        if let some (_, a) ← lit? as[0]! then if let some (_, b) ← lit? as[1]! then wide := Nat.blt a b
      return mkApp3 (.const ``numTop []) ty.appArg! (← newSite "width" ((if wide then "[wide] " else "") ++ (← short e))) r
    hold s!"a width of a result that is no bit vector: {← short e}"
  return r
end

/-- The place of a constructor in its type, a function that the compiler writes. -/
def written (n : Name) : Bool := n.getString! == "ctorIdx"

/-- Does the definition call itself? -/
def callsItself (d : Name) (v : Expr) : Bool := v.getUsedConstants.any (unrec · == d)

/-- The definitions that stand in a type of the model, at any depth: `BitVec n.bits` is another type when `bits` answers otherwise. -/
def inTypes (env : Environment) (inScope : Name → Bool) (ds : Array Name) : NameSet := Id.run do
  let mut out : NameSet := {}
  for d in ds do
    if let some (ty, v) := codeOf env d then
      let mut ts := #[ty]
      -- the types written inside the value: of each bound variable
      let mut todo := #[v]
      while h : 0 < todo.size do
        let e := todo[todo.size - 1]
        todo := todo.pop
        match e with
        | .lam _ t b _ => ts := ts.push t; todo := todo.push b
        | .letE _ t v b _ => ts := ts.push t; todo := (todo.push v).push b
        | .app f a => todo := (todo.push f).push a
        | .mdata _ e | .proj _ _ e => todo := todo.push e
        | _ => pure ()
      for t in ts do for c in t.getUsedConstants do if inScope (moduleOf env c) then
        for c' in reach env inScope #[c] do out := out.insert c'
  return out

/-- The definitions that `step` reaches and that hold a number, with their moved values. -/
def values (inScope : Name → Bool) (root : Name) : MetaM (Array (Name × Expr) × St × Nat) := do
  let env ← getEnv
  let mut tot : St := {}
  let mut out := #[]
  let mut bad := 0
  let ds := reach env inScope #[root]
  let typed := inTypes env inScope ds
  for d in ds do
    if (← isMatcher d) || derived d || written d then continue
    let some (ty, v) := codeOf env d | continue
    if (← isProp ty) || (← isTypeFormerType ty) then continue
    if typed.contains d then
      let (_, st) ← ((visit v).run { decl := d, recursive := callsItself d v }).run {}
      if st.sites.size > 0 then tot := { tot with held := tot.held.push (d, s!"{st.sites.size} number(s) of a definition that stands in a type") }
      continue
    let (v', st) ← ((visit v).run { decl := d, recursive := callsItself d v }).run { tot with }
    if st.next != tot.next then
      unless ← isTypeCorrect v' do bad := bad + 1; IO.println s!"NOT TYPE CORRECT {d}"; continue
      out := out.push (d, v')
    tot := st
  return (out, tot, bad)

end Moved.Num
