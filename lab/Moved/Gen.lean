import Lean
import Moved.NumCore
/-! The copies. `gen_model` copies every definition of the model that reads a moved comparison, at any depth; `gen_pins M` makes a Boolean of each closed,
decidable theorem of the module M, over the copies. -/
open Lean Meta Elab Command
namespace Moved

def inModel (m : Name) : Bool := m.getRoot == `X86
def inTests (m : Name) : Bool := m.getRoot == `Tests || m.getRoot == `Yesterday || m.getRoot == `Cases || m.getRoot == `Probe

def mangle (n : Name) : String :=
  let s := n.toString (escape := false)
  s.map (fun c => if c.isAlphanum then c else '_') ++ "_" ++ toString (hash n % 1000003)

def copyName (env : Environment) (pre n : Name) : Name :=
  if inModel (moduleOf env n) then (`Mv).str (mangle n) else (`Mv ++ pre).str (mangle n)

structure GS where
  needs : NameMap Bool := {}
  sited : NameSet := {}
  made : NameMap Bool := {}       -- the copy exists; true: it takes a unit
  fail : Array (Name × String) := #[]

abbrev G := StateRefT GS MetaM

/-- The definitions that `step` reaches and that hold a number that no comparison reads (row 458), with their moved values. -/
def sitedValues : MetaM (Array (Name × Expr) × St) := do
  let (vs, st, bad) ← Num.values inModel `X86.step
  unless bad == 0 do throwError "{bad} definition(s) not type correct"
  return (vs, st)

partial def needsCopy (n0 : Name) : G Bool := do
  let n := unrec n0
  if let some b := (← get).needs.find? n then return b
  let env ← getEnv
  let m := moduleOf env n
  unless inModel m || inTests m || m == .anonymous do return false
  modify fun s => { s with needs := s.needs.insert n (s.sited.contains n) }
  if (← get).sited.contains n then return true
  let some (ty, v) := codeOf env n | return false
  if ← isProp ty then return false
  let mut r := false
  for c in v.getUsedConstants do
    if ← needsCopy c then r := true
  modify fun s => { s with needs := s.needs.insert n r }
  return r

def rename (pre : Name) (e : Expr) : G Expr := do
  let env ← getEnv
  let s ← get
  return e.replace fun
    | .const c ls =>
      let n := unrec c
      match s.made.find? n with
      | some u =>
        let k := Expr.const (copyName env pre n) ls
        some (if u then mkApp k (.const ``Unit.unit []) else k)
      | none => none
    | _ => none

def declare (name : Name) (lps : List Name) (ty v : Expr) : MetaM Unit := do
  addAndCompile (.mutualDefnDecl [{ name, levelParams := lps, type := ty, value := v, hints := .opaque, safety := .unsafe }])

partial def copy (pre : Name) (vals : NameMap Expr) (n0 : Name) : G Unit := do
  let n := unrec n0
  if (← get).made.contains n then return
  unless ← needsCopy n do return
  let env ← getEnv
  let some (ty, v) := codeOf env n | return
  let v := (vals.find? n).getD v
  let unit := !(← whnf ty).isForall
  modify fun s => { s with made := s.made.insert n unit }
  if env.contains (copyName env pre n) then return
  for c in v.getUsedConstants do
    if unrec c != n then copy pre vals c
  -- row 472: `step` says what it is called with
  let v ← if n == `X86.step then lambdaBoundedTelescope v 2 fun xs b => do
      unless xs.size == 2 do throwError "step is no function of an instruction and a state"
      mkLambdaFVars xs (← mkAppM ``heard #[xs[0]!, xs[1]!, b])
    else pure v
  let v ← rename pre v
  let (ty, v) := if unit then (Expr.forallE `u (.const ``Unit []) ty .default, Expr.lam `u (.const ``Unit []) v .default) else (ty, v)
  let lps := ((env.find? n).map (·.levelParams)).getD []
  try declare (copyName env pre n) lps ty v
  catch ex =>
    let w ← ex.toMessageData.toString
    modify fun s => { s with fail := s.fail.push (n, w) }

/-- Everything of the model that reads a moved comparison. -/
elab "gen_model" : command => liftTermElabM do
  let (vals, st) ← sitedValues
  let vm : NameMap Expr := vals.foldl (fun m (d, v) => m.insert d v) {}
  let env ← getEnv
  let mut all := #[]
  for (n, ci) in env.constants.map₁.toList do
    if inModel (moduleOf env n) && !n.isInternal then
      if let .defnInfo _ := ci then all := all.push n
  let sorted := all.qsort Name.lt
  let act : G Unit := do
    modify fun s => { s with sited := vals.foldl (fun m (d, _) => m.insert d) {} }
    for n in sorted do copy .anonymous vm n
  let (_, g) ← act.run {}
  for (n, w) in g.fail do logError m!"no copy of {n}: {w}"
  logInfo m!"sites {st.sites.size}, definitions that hold one {vals.size}, copies {g.made.size}, failed {g.fail.size}"

/-- The table of the sites, as text, for the program. -/
elab "gen_sites " id:ident : command => liftTermElabM do
  let (_, st) ← sitedValues
  let env ← getEnv
  let rows := st.sites.map fun s => s!"{s.id}\t{moduleOf env s.decl}\t{s.decl}\t{s.kind}\t{s.text}"
  addAndCompile (.defnDecl { name := id.getId, levelParams := [], type := mkApp (.const ``List [0]) (.const ``String []), value := toExpr rows.toList, hints := .opaque, safety := .safe })

/-- Is `n` a copy already, in a module that is imported? Its unit is read from its type. -/
def importMade : G Unit := do
  let env ← getEnv
  for (n, ci) in env.constants.map₁.toList do
    if inModel (moduleOf env n) then
      if let .defnInfo d := ci then
        let k := copyName env .anonymous n
        if env.contains k then
          let u := !(← whnf d.type).isForall
          modify fun s => { s with made := s.made.insert n u, needs := s.needs.insert n true }

def pinOf (ci : ConstantInfo) : MetaM (Option (Expr × Expr)) := do
  let .thmInfo t := ci | return none
  unless t.levelParams.isEmpty do return none
  if t.value.isAppOfArity ``of_decide_eq_true 3 then
    let a := t.value.getAppArgs
    return some (a[0]!, a[1]!)
  -- a statement over every address or value has a decision procedure too, by going through them all: it is a pin only if the repository decides it so
  if t.type.isForall then return none
  try
    let i ← withOptions (fun o => maxSynthPendingDepth.set o 3) (synthInstance (mkApp (.const ``Decidable []) t.type))
    return some (t.type, i)
  catch _ => return none

elab "gen_pins " mods:ident+ " as " tbl:ident : command => do
  let ms := (mods.map (·.getId)).toList
  let pre := tbl.getId
  liftTermElabM do
    let env ← getEnv
    let mut cs := #[]
    for (n, ci) in env.constants.map₁.toList do
      if ms.contains (moduleOf env n) then
        if let .thmInfo _ := ci then unless n.isInternal && !isPrivateName n do cs := cs.push (n, ci)
    let thms := cs.qsort fun a b => Name.lt a.1 b.1
    let act : G (Array Expr × Array Name × Nat) := do
      importMade
      let mut rows := #[]
      let mut quant := #[]
      let mut dead := 0
      for (n, ci) in thms do
        match ← pinOf ci with
        | none => quant := quant.push n
        | some (p, inst) =>
          let e := mkApp2 (.const ``Decidable.decide []) p inst
          let mut any := false
          for c in e.getUsedConstants do
            if ← needsCopy c then any := true; copy pre {} c
          if !any then dead := dead + 1; continue
          let k := (`Mv ++ pre).str ("pin_" ++ mangle n)
          let ty := mkForall `u .default (.const ``Unit []) (.const ``Bool [])
          try
            declare k [] ty (.lam `u (.const ``Unit []) (← rename pre e) .default)
            rows := rows.push (← mkAppM ``Prod.mk #[toExpr (toString (privateToUserName n)), .const k []])
          catch ex =>
            let w ← ex.toMessageData.toString
            modify fun s => { s with fail := s.fail.push (n, w) }
      return (rows, quant, dead)
    let ((rows, quant, dead), g) ← act.run {}
    let et ← mkAppM ``Prod #[.const ``String [], mkForall `u .default (.const ``Unit []) (.const ``Bool [])]
    let arr ← mkArrayLit et rows.toList
    declare pre [] (mkForall `u .default (.const ``Unit []) (← mkAppM ``Array #[et])) (.lam `u (.const ``Unit []) arr .default)
    for (n, w) in g.fail do logError m!"no pin of {n}: {w}"
    logInfo m!"{ms}: theorems {cs.size}, pins {rows.size}, closed and without a moved comparison {dead}, over every input {quant.size}, failed {g.fail.size}"

/-- Copies of the named functions, under their last names. -/
elab "gen_copies " fs:ident+ " as " tbl:ident : command => do
  let pre := tbl.getId
  liftTermElabM do
    let act : G Unit := do
      importMade
      for f in fs do
        copy pre {} f.getId
        unless (← get).made.contains f.getId do throwError "{f} reads no moved comparison: a copy of it would be the function itself"
        let some (ty, _) := codeOf (← getEnv) f.getId | throwError "no code of {f}"
        declare (`Mv ++ pre ++ Name.mkSimple f.getId.getString!) [] ty (← rename pre (mkConst f.getId))
    let (_, g) ← act.run {}
    for (n, w) in g.fail do logError m!"no copy of {n}: {w}"

end Moved
