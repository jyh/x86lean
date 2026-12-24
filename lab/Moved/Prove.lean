import Moved.Values
/-! Row 474: the theorems of the moved numbers, one a row, said by the machine and checked by the kernel.
* `same_row N in|out [at C] by TAC` states `the moved body = the definition` for the number N, walks to it (or to the innermost call of C on the way, or `at match`), and gives the goal there to TAC.
* `same_if f := fun .. => P` says under which condition on its arguments `f` is the same function. A row of `f` may use it, and then
* `same_calls f by TAC` asks P at EVERY call of `f` in every definition that `step` reaches, each under the `if`s on its way and under the condition of the definition it stands in. -/
open Lean Meta Elab Command Term
namespace Moved.Static
universe u

theorem top_and {w : Nat} (a : BitVec w) (h : a.toNat < 2 ^ (w - 1)) : numTop.In a = a := by
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.allOnes w >>> 1).toNat = 2 ^ (w - 1) - 1 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_allOnes, Nat.shiftRight_eq_div_pow]
    cases w with
    | zero => rfl
    | succ n => rw [Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
  rw [numTop.In, BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem top_bit {w : Nat} (a : BitVec w) (h : a.getLsbD (w - 1) = false) : numTop.In a = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [numTop.In, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  by_cases e : i = w - 1
  · subst e; rw [h]; rfl
  · have : 1 + i < w := by omega
    simp [this]

/-- A widening: the value is narrower than what it is written in. -/
theorem widen {m n : Nat} (x : BitVec m) (h : m < n) : numTop.In (x.setWidth n) = x.setWidth n :=
  top_and _ (by
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))))

/-- A count written into a vector: it is small. -/
theorem ofNat_small {n : Nat} (k : Nat) (h : k < 2 ^ (n - 1)) : numTop.In (BitVec.ofNat n k) = BitVec.ofNat n k :=
  top_and _ (by rw [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h)

/-- One bit, kept by a mask of 1. -/
theorem one_bit {m n : Nat} (x : BitVec m) (h : 2 ≤ n) : numTop.In ((x &&& 1).setWidth n) = (x &&& 1).setWidth n :=
  top_and _ (by
    rw [BitVec.toNat_setWidth, BitVec.toNat_and]
    have a : x.toNat &&& (1 : BitVec m).toNat ≤ 1 := Nat.le_trans Nat.and_le_right (by cases m with | zero => decide | succ m => simp)
    have b : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))

theorem foldl_ind {α β : Type} (P : β → Prop) (f : β → α → β) (hs : ∀ b a, P b → P (f b a)) (l : List α) (b : β) (h : P b) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact h
  | cons x l ih => exact ih _ (hs _ _ h)

/-- A sum over a list, each term at most B. -/
theorem foldl_sum {α : Type} (B : Nat) (g : α → Nat) (hg : ∀ a, g a ≤ B) (l : List α) (t : Nat) : l.foldl (fun t a => t + g a) t ≤ t + l.length * B := by
  induction l generalizing t with
  | nil => simp
  | cons x l ih => have a := ih (t + g x); have b := hg x; simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]; omega

/-! ### the rows -/

partial def strs (e : Expr) (acc : Array String) : Array String :=
  match e.getAppFnArgs with
  | (``List.cons, #[_, .lit (.strVal s), t]) => strs t (acc.push s)
  | _ => acc

/-- The sites, from the module that made them: number, definition, kind, text. -/
def sites : MetaM (Std.HashMap Nat (Name × String × String)) := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? `Vals.sites | throwError "no table of sites"
  let mut names : Std.HashMap String Name := {}
  for (n, _) in env.constants.map₁.toList do if (moduleOf env n).getRoot == `X86 then names := names.insert n.toString n
  let mut out := {}
  for s in strs d.value #[] do
    match s.splitOn "\t" with
    | id :: decl :: kind :: rest => if let some i := id.toNat? then if let some n := names[decl]? then out := out.insert i (n, kind, "\t".intercalate rest)
    | _ => throwError "a site that can not be read: {s}"
  return out

initialize siteRef : IO.Ref (Option (Std.HashMap Nat (Name × String × String))) ← IO.mkRef none
def sites' : MetaM (Std.HashMap Nat (Name × String × String)) := do
  if let some s ← siteRef.get then return s
  let s ← sites; siteRef.set (some s); return s

/-- The definition of that name, a private one of the model too. -/
def named (f : TSyntax `ident) : CoreM Name := do
  try realizeGlobalConstNoOverload f
  catch ex =>
    let env ← getEnv
    let hits := env.constants.map₁.toList.filterMap fun (n, _) => if isPrivateName n && privateToUserName n == f.getId then some n else none
    match hits with
    | [n] => return n
    | _ => throw ex

def hypName (d : Name) : Name := .str `Hyp d.toString

/-- `Hyp d` at these arguments, written out; none if `d` has no condition. -/
def hypAt (d : Name) (xs : Array Expr) : MetaM (Option Expr) := do
  let some (.defnInfo h) := (← getEnv).find? (hypName d) | return none
  return some (h.value.beta xs)

elab "same_if " f:ident " := " t:term : command => liftTermElabM do
  let d ← named f
  let some ci := (← getEnv).find? d | throwError "no {d}"
  let ty ← forallTelescope ci.type fun xs _ => mkForallFVars (binderInfoForMVars := .default) (usedOnly := false) xs (.sort 0)
  let rec plainBinders : Expr → Expr
    | .forallE n t b _ => .forallE n t (plainBinders b) .default
    | e => e
  let v ← elabTermEnsuringType t (plainBinders ty)
  synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  addDecl (.defnDecl { name := hypName d, levelParams := [], type := plainBinders ty, value := v, hints := .abbrev, safety := .safe })

/-- The local `let`s of a goal, written out. -/
partial def written (p : Expr) : MetaM Expr := do
  let mut q := p
  for l in ← getLCtx do
    if let some v := l.value? then if q.containsFVar l.fvarId then q := q.replaceFVar l.toExpr v
  if q == p then return p else written q

/-- A line at once, beside the messages that come at the end: lab/same.out. -/
def say (x : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "lab/same.out" .append
  h.putStrLn s!"{← IO.monoMsNow} {x}"; h.flush

def runTac1 (tac : TSyntax `Lean.Parser.Tactic.tacticSeq) (p : Expr) : MetaM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar p
  let left ← (Tactic.run g.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))).run'
  unless left.isEmpty do throwError "goals left: {left}"
  let r ← instantiateMVars g
  if r.hasExprMVar then throwError "a proof with a hole"
  if r.hasSorry then throwError "a proof with an error in it"
  return r

/-- The goal as it stands first, then with its `let`s written out; the last refusal is the one that is told. -/
def runTac (tac : TSyntax `Lean.Parser.Tactic.tacticSeq) (p : Expr) : MetaM Expr := do
  let s ← saveState
  let log ← Core.getMessageLog
  try return ← runTac1 tac p
  catch _ =>
    s.restore; Core.setMessageLog log
    runTac1 tac (← written p)

/-- How many applications stand between the number and `e`. -/
partial def up (e : Expr) : Nat :=
  if isHole e then 0 else match e with
  | .mdata _ e | .proj _ _ e => up e
  | .lam _ _ b _ => up b
  | .letE _ _ v b _ => if hasHole v then up v else up b
  | .app .. => match (#[e.getAppFn] ++ e.getAppArgs).find? hasHole with | some x => 1 + up x | none => 0
  | _ => 0

/-- As `up`, and a `let` whose value has the number in it counts too. -/
partial def upL (e : Expr) : Nat :=
  if isHole e then 0 else match e with
  | .mdata _ e | .proj _ _ e => upL e
  | .lam _ _ b _ => upL b
  | .letE _ _ v b _ => if hasHole v then 1 + upL v else upL b
  | .app .. => match (#[e.getAppFn] ++ e.getAppArgs).find? hasHole with | some x => 1 + upL x | none => 0
  | _ => 0

/-- The place where the question is put: none is the number itself, `whole` the whole body, `up k` the k-th application around it, `lets k` the `let` that is the k-th node around it. -/
def placed (at? : Option Name) (e : Expr) : MetaM Bool := do
  let some c := at? | return false
  if c == `whole then return true
  if let .num `up k := c then return e.isApp && up e == k
  if let .num `lets k := c then return e.isLet && upL e == k
  let hit (x : Expr) : MetaM Bool := do
    let some n := x.getAppFn.constName? | return false
    if !x.isApp then return false
    if c == `match then return (← getMatcherInfo? n).isSome else return n == c
  unless ← hit e do return false
  -- the innermost: no other one below it on the way to the hole
  let inner := (e.getAppArgs.filter hasHole)
  for a in inner do
    let r ← IO.mkRef false
    let _ ← Meta.transform a (pre := fun x => do
      if hasHole x then if ← hit x then r.set true
      return .continue)
    if ← r.get then return false
  return true

def sameRow (n : Nat) (out : Bool) (at? : Option Name) (cond : Bool) (tac : TSyntax `Lean.Parser.Tactic.tacticSeq) (look : Expr → MetaM Unit := fun _ => pure ()) : MetaM String := do
  let some (d, _, _) := (← sites')[n]? | throwError "no site {n}"
  let env ← getEnv
  let some (.defnInfo v) := env.find? (valName d) | throwError "no value of {d}"
  let e ← mutant n out v.value
  unless hasHole e do throwError "the number is not there"
  if moved' e == plain e then throwError "nothing was moved"
  let rec' : Bool := Num.callsItself d (plain e)
  let ls := v.levelParams.map Level.param
  let (thm, p) ← lambdaTelescope e fun xs b => do
    let hs ← if cond then match ← hypAt d xs with | some h => pure #[h] | none => throwError "{d} has no condition" else pure #[]
    withLocalDeclsD (hs.map fun h => (`cond, fun _ => pure h)) fun hs => do
      let side := if rec' then plain b else mkAppN (.const d ls) xs
      let p ← lift (fun m r => do let q ← mkEq m r; look q; runTac tac q) (placed at?) b
      return (← mkForallFVars (xs ++ hs) (← mkEq (moved' b) side), ← mkLambdaFVars (xs ++ hs) p)
  let nm := Name.str (.num `Same n) (if out then "out" else "in")
  addDecl (.thmDecl { name := nm, levelParams := v.levelParams, type := ← instantiateMVars thm, value := ← instantiateMVars p })
  return s!"{d}\t{if rec' then "its body, the calls of itself as they stand" else "the definition"}{if cond then ", under its condition" else ""}"

syntax samePlace := ident <|> num
syntax "same_row " num ident ("if_called")? ("at " samePlace)? " by " tacticSeq : command
/-- `at 2` is the second application around the number; else a name. -/
def place (a : TSyntax `Moved.Static.samePlace) : TermElabM Name := do
  match a.raw[0].isNatLit? with
  | some k => return .num `up k
  | none =>
    let i : Ident := ⟨a.raw[0]⟩
    if i.getId == `matcher then return `match
    if i.getId == `whole then return `whole
    named i

elab_rules : command
  | `(same_row $n:num $w:ident $[if_called%$c]? $[at $a:samePlace]? by $tac:tacticSeq) => liftTermElabM do
    unless w.getId == `in' || w.getId == `out do throwError "in' or out"
    say s!"row {n.getNat} {w.getId}"
    let r ← sameRow n.getNat (w.getId == `out) (← a.mapM place) c.isSome tac
    say "  proved"
    IO.println s!"SAME\t{n.getNat}\t{if w.getId == `out then "out" else "in"}\t{r}"

/-- `same_many "FILE" by TAC`: each line `N in|out` of FILE by one tactic. A row that it does not close is printed with its goal and is no error: this is for looking. -/
elab "same_many " f:str c:("if_called")? " by " tac:tacticSeq : command => liftTermElabM do
  let mut good : Nat := 0
  let mut all : Nat := 0
  for l in (← IO.FS.readFile f.getString).splitOn "\n" do
    let [a, b] := l.splitOn " " | continue
    let some n := a.toNat? | continue
    all := all + 1
    let last ← IO.mkRef ""
    let st ← saveState
    -- each row has its own heartbeats, and one that runs out is open and not the end
    let ok ← tryCatchRuntimeEx (withCurrHeartbeats do
      let r ← sameRow n (b == "out") none c.isSome tac (fun p => do last.set (toString (← ppGoal (← mkFreshExprMVar p).mvarId!) ++ "\nWRITTEN " ++ toString (← ppExpr (← written p))))
      IO.println s!"SAME\t{n}\t{b}\t{r}"
      return true) (fun ex => do
      let m := (← ex.toMessageData.toString).takeWhile (· != '\n')
      let env ← getEnv
      st.restore; setEnv env
      IO.println s!"OPEN\t{n}\t{b}\t{m}\n{← last.get}\nEND"
      return false)
    if ok then good := good + 1
  IO.println s!"MANY\t{all} rows, {good} proved"

/-- `same_climb "FILE" K by TAC`: each row of FILE, asked at the number, then at the 1st, .. K-th application around it; the first place where TAC closes it has the theorem.
A row that none closes is printed with its goals and is no error: `same_every` says what is missing. -/
def climb (f : TSyntax `str) (lo hi k : Nat) (c : Bool) (tac : TSyntax `Lean.Parser.Tactic.tacticSeq) : TermElabM Unit := do
  let mut good : Nat := 0
  let mut all : Nat := 0
  for l in (← IO.FS.readFile f.getString).splitOn "\n" do
    let [a, b] := l.splitOn " " | continue
    let some n := a.toNat? | continue
    if (← getEnv).contains (.str (.num `Same n) b) then continue
    all := all + 1
    let mut told := s!"OPEN\t{n}\t{b}"
    let mut ok := false
    for h in [lo:hi] do
      let lets := h > k
      let j := if lets then h - k else h
      let last ← IO.mkRef ""
      let st ← saveState
      let r ← tryCatchRuntimeEx (withCurrHeartbeats do
        let r ← sameRow n (b == "out") (if h == 0 then none else some (.num (if lets then `lets else `up) j)) c tac (fun p => do last.set (toString (← ppExpr p)))
        return some r) (fun ex => do
        let m := ((← ex.toMessageData.toString).takeWhile (· != '\n')).toString
        let env ← getEnv
        st.restore; setEnv env
        if (← last.get) == "" then last.set s!"NOT ASKED {m}" else last.modify (s!"!{m.take 160}! " ++ ·)
        return none)
      if let some r := r then
        IO.println s!"SAME\t{n}\t{b}\tat {if lets then "let " else ""}{j}\t{r}"; ok := true; break
      if lets && (← last.get).startsWith "NOT ASKED" then continue
      let t := " ".intercalate ((((← last.get).split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ ""))
      told := told ++ s!"\n  @{if lets then "let" else ""}{j} {(t.take 1500).toString}"
    if ok then good := good + 1 else IO.println told
  IO.println s!"CLIMB\t{all} rows, {good} proved"
elab "same_climb " f:str k:num c:("if_called")? " by " tac:tacticSeq : command => liftTermElabM (climb f 0 (k.getNat + 1) k.getNat c.isSome tac)
/-- The same at the `let`s alone, the first K nodes around the number: a body behind a `let` is long, and wants a tactic of its own. -/
elab "same_climb_lets " f:str k:num c:("if_called")? " by " tac:tacticSeq : command => liftTermElabM (climb f 1 (k.getNat + 1) 0 c.isSome tac)

/-- Every definition of the model that `step` reaches, with the value that the compiler reads. -/
def reached : MetaM (Array Name) := do return reach (← getEnv) (fun m => m.getRoot == `X86) #[`X86.step]

/-- Every call of `d` below `e`, each with the question whether its arguments keep `d`'s condition. -/
partial def walkCalls (d : Name) (arity : Nat) (g : Name) (tac : TSyntax `Lean.Parser.Tactic.tacticSeq) (found : IO.Ref (Array (Expr × Expr))) (said : IO.Ref (Array String)) (e : Expr) : MetaM Unit := do
  let walk := walkCalls d arity g tac found said
  unless (e.find? (·.isConstOf d)).isSome do return
  match e with
  | .mdata _ e | .proj _ _ e => walk e
  | .lam n t b bi => withLocalDecl n bi t fun x => walk (b.instantiate1 x)
  | .letE n t v b _ => do
    -- a local function that calls `d` is asked where it is applied: its own arguments are any numbers
    if v.isLambda && (v.find? (·.isConstOf d)).isSome then walk (b.instantiate1 v) else
    walk v; withLetDecl n t v fun x => walk (b.instantiate1 x)
  | .const .. | .app .. =>
    if e.getAppFn.consumeMData.isLambda then return ← walk (e.getAppFn.consumeMData.beta e.getAppArgs)
    let c := e.getAppFn; let as := e.getAppArgs
    -- a lambda given to a local function is asked where the local function applies it
    if let .fvar x := c then if let some v := (← x.getDecl).value? (allowNondep := true) then
      if v.consumeMData.isLambda && as.any (fun a => a.consumeMData.isLambda && (a.find? (·.isConstOf d)).isSome) then return ← walk (v.consumeMData.beta as)
    if c.isConstOf d then
      let t ← inferType e
      let rest := arity - as.size
      let ask (ys : Array Expr) : MetaM Unit := do
        let some p ← hypAt d (as ++ ys) | throwError "{d} has no condition"
        let ctx := (← getLCtx).foldl (init := #[]) fun a l => if l.isImplementationDetail || l.userName == `C then a else a.push l.toExpr
        try
          let q ← runTac tac p
          found.modify (·.push (← mkForallFVars ctx p, ← mkLambdaFVars ctx q))
        catch ex => said.modify (·.push s!"OPEN CALL of {d} in {g}: {(← ex.toMessageData.toString).takeWhile (· != '\n')}\n{← ppGoal (← mkFreshExprMVar p).mvarId!}")
      if rest == 0 then ask #[] else forallBoundedTelescope t rest fun ys _ => ask ys
    if (c.isConstOf ``ite || c.isConstOf ``dite) && as.size ≥ 5 then
      walk as[1]!
      let br (a c : Expr) : MetaM Unit := withLocalDeclD `h c fun h => walk (if e.getAppFn.isConstOf ``dite then a.beta #[h] else a)
      br as[3]! as[1]!; br as[4]! (mkNot as[1]!)
      for x in as.extract 5 as.size do walk x
    else if let some mi ← (match c.constName? with | some n => getMatcherInfo? n | none => pure none) then
      -- an arm of a match is entered when the subject IS the pattern: the arm has that equation. The patterns stand in the type of the matcher's arms
      let np := mi.numParams
      let ds := as.extract (np + 1) (np + 1 + mi.numDiscrs)
      for d in ds do walk d
      let t0 ← instantiateForall (← inferType c) (as.extract 0 np)
      let .forallE _ mt _ _ := t0 | throwError "a matcher without a motive"
      withLocalDeclD `C mt fun C => do
        let mut t ← instantiateForall t0 (#[C] ++ ds)
        for j in [0:mi.numAlts] do
          let .forallE _ at' rest _ := t | throwError "a matcher without arms"
          let alt := as[np + 1 + mi.numDiscrs + j]!
          if (alt.find? (·.isConstOf d)).isSome then
            forallTelescope at' fun ys r => do
              let ps := r.getAppArgs
              let mut eqs : Array (Name × (Array Expr → MetaM Expr)) := #[]
              for (a, b) in ds.zip ps do if ← isDefEq (← inferType a) (← inferType b) then
                let q ← mkEq a b
                eqs := eqs.push (`h, fun _ => pure q)
              withLocalDeclsD eqs fun _ => walk (alt.consumeMData.beta ys)
          t := rest.instantiate1 alt
      for x in as.extract (np + 1 + mi.numDiscrs + mi.numAlts) as.size do walk x
    else
      if !c.isConst then walk c
      for a in as do walk a
  | _ => throwError "a call of {d} in {g} stands where this does not look: {e.ctorName}"

/-- The two rows of a subtraction: `b ≤ a` where it stands. -/
syntax "same_le " num ("if_called")? " := " term : command
theorem sub_in (a b : Nat) (h : b ≤ a) : numSub.In a b = a - b := if_neg (by omega)
theorem sub_out (a b : Nat) (h : b ≤ a) : numSub.Out a b = a - b := if_neg (by omega)
elab_rules : command
  | `(same_le $n:num $[if_called%$c]? := $t) => do
    let i := mkIdent `in'; let o := mkIdent `out
    match c with
    | none =>
      elabCommand (← `(command| same_row $n $i by exact sub_in _ _ $t))
      elabCommand (← `(command| same_row $n $o by exact sub_out _ _ $t))
    | some _ =>
      elabCommand (← `(command| same_row $n $i if_called by exact sub_in _ _ $t))
      elabCommand (← `(command| same_row $n $o if_called by exact sub_out _ _ $t))

/-- `same_every "FILE"`: each line `N in|out` of FILE has its theorem here. What is missing is named, and is red. -/
elab "same_every " f:str : command => liftTermElabM do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array String := #[]
  for l in (← IO.FS.readFile f.getString).splitOn "\n" do
    let [a, b] := l.splitOn " " | continue
    let some k := a.toNat? | continue
    n := n + 1
    unless env.contains (.str (.num `Same k) b) do bad := bad.push l
  if n == 0 then throwError "no row in {f.getString}"
  IO.println s!"EVERY\t{n} rows, {n - bad.size} with a theorem"
  unless bad.isEmpty do throwError "{bad.size} row(s) without a theorem: {bad.toList}"

elab "same_calls " f:ident " by " tac:tacticSeq : command => liftTermElabM do
  let d ← named f
  let env ← getEnv
  let some ci := env.find? d | throwError "no {d}"
  let arity := ci.type.getForallBinderNames.length
  let ds ← reached
  let mut n : Nat := 0
  let mut open' : Nat := 0
  say s!"calls of {d}"
  for g in ds do
    let some (_, v) := codeOf env g | continue
    let v := recalled v
    unless v.getUsedConstants.contains d do continue
    let found ← IO.mkRef (#[] : Array (Expr × Expr))
    let said ← IO.mkRef (#[] : Array String)
    lambdaTelescope v fun xs b => do
      let hs := match ← hypAt g xs with | some h => #[h] | none => #[]
      withLocalDeclsD (hs.map fun h => (`h, fun _ => pure h)) fun hs => do
        walkCalls d arity g tac found said b
    for s in ← said.get do IO.println s; open' := open' + 1
    let mut k := 0
    for (t, p) in ← found.get do
      addDecl (.thmDecl { name := .num (.str (.str `Calls d.toString) g.toString) k, levelParams := (env.find? g).map (·.levelParams) |>.getD [], type := ← instantiateMVars t, value := ← instantiateMVars p })
      k := k + 1
    n := n + k
  IO.println s!"CALLS\t{d}\t{n} proved, {open'} open"
  if open' > 0 then throwError "{open'} call(s) of {d} open"
  if n == 0 then throwError "no call of {d}: the name is wrong, or nothing reaches it"

/-- `same_conditions but N ..`: each condition that `same_if` declares here is asked of every call of its definition, by a `same_calls` with at least one call. One that is not is named, and is
red; so is an exception that has its calls after all, or no condition. -/
syntax "same_conditions" ("but " ident+)? : command
elab_rules : command | `(command| same_conditions $[but $ex*]?) => liftTermElabM do
  let env ← getEnv
  let out ← (ex.getD #[]).mapM fun f => named f
  let asked (d : String) : Bool := env.constants.map₂.toList.any fun (c, ci) => ci matches .thmInfo _ && match c with
    | .num (.str (.str `Calls x) _) _ => x == d
    | _ => false
  let mut n : Nat := 0
  let mut bad : Array String := #[]
  for (c, _) in env.constants.map₂.toList do
    let .str `Hyp d := c | continue
    n := n + 1
    let free := out.any (·.toString == d)
    if asked d == free then bad := bad.push s!"{d}{if free then " (named as an exception, and its calls are proved)" else ""}"
  for d in out do unless env.contains (hypName d) do bad := bad.push s!"{d} (an exception without a condition)"
  if n == 0 then throwError "no condition to ask"
  IO.println s!"CONDITIONS\t{n} declared, {out.size} asked of no call by name"
  unless bad.isEmpty do throwError "conditions and calls do not agree: {bad.toList}"

/-- What every theorem of this file rests on. A lemma with an error in it is a `sorry`, and a row that uses it says SAME all the same: here it is red. -/
elab "same_axioms" : command => liftTermElabM do
  let env ← getEnv
  let mut n : Nat := 0
  let mut all : NameSet := {}
  let mut bad : Array Name := #[]
  for (c, ci) in env.constants.map₂.toList do
    unless ci matches .thmInfo _ do continue
    unless c.getRoot == `Same || c.getRoot == `Calls do continue
    n := n + 1
    let ax ← collectAxioms c
    for a in ax do
      all := all.insert a
      unless [``propext, ``Quot.sound, ``Classical.choice].contains a do bad := bad.push c
  if n == 0 then throwError "no theorem to ask"
  IO.println s!"AXIOMS\ttheorems {n}\t{all.toList}"
  unless bad.isEmpty do throwError "{bad.size} theorem(s) rest on more: {bad.toList.take 20}"

end Moved.Static
