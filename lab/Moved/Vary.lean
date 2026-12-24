import Lean
/-! Row 472: the neighbours of an instruction. `derive_vary T` makes, for T and every type its constructors hold, the function that changes one field:
an enumeration goes to each of its values, a structure or a constructor to itself with one field replaced by a neighbour. A register goes to two others, drawn by `r`. -/
open Lean Meta Elab Command Term
namespace Moved

class Vary (α : Type) where
  vary : UInt64 → α → Array α

/-- One field changed. Out of line, and each type's neighbours too: inlined, those of `Op` were 43 MB of C. -/
@[noinline, nospecialize] def near {α β : Type} (v : UInt64 → α → Array α) (r : UInt64) (a : α) (f : α → β) : Array β := (v r a).map f

def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

def pickOf {α : Type} [Inhabited α] (r : UInt64) (xs : Array α) : α := xs[(mix r).toNat % xs.size]!

instance : Vary Bool := ⟨fun _ b => #[!b]⟩
instance : Vary Nat := ⟨fun _ _ => #[]⟩
instance : Vary String := ⟨fun _ _ => #[]⟩
instance {α : Type} [Vary α] : Vary (Option α) := ⟨fun r x => match x with | none => #[] | some a => (Vary.vary r a).map some⟩

/-- An immediate: the edges of its width, one bit turned, one more, one less, and three drawn. -/
@[noinline] def varyBv {w : Nat} (r : UInt64) (x : BitVec w) : Array (BitVec w) :=
  if w ≤ 3 then ((Array.range (2 ^ w)).map (BitVec.ofNat w)).filter (· != x) else
  let one := BitVec.twoPow w ((mix r).toNat % w)
  #[0, 1, 2, 7, 8, 15, 16, 31, 32, 63, 64, BitVec.allOnes w, BitVec.twoPow w (w - 1), BitVec.allOnes w >>> 1, x + 1, x - 1, x ^^^ one, x ^^^ BitVec.twoPow w (w - 1), one,
    BitVec.ofNat w (mix (r + 1)).toNat, BitVec.ofNat w (mix (r + 2)).toNat, BitVec.ofNat w (mix (r + 3)).toNat]
instance {w : Nat} : Vary (BitVec w) := ⟨varyBv⟩

/-- The types that have a rule of their own, or none of whose fields is asked further. -/
partial def deriveOne (n : Name) (done : IO.Ref NameSet) : CommandElabM Unit := do
  if (← done.get).contains n then return
  done.modify (·.insert n)
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n | return
  if iv.numParams + iv.numIndices > 0 then return
  if (← liftTermElabM do try let _ ← synthInstance (← mkAppM ``Vary #[mkConst n]); return true catch _ => return false) then return
  let mut arms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut nulls : Array (TSyntax `term) := #[]
  -- one name each for the binders and the arms that read them
  let r := mkIdent `r; let all := mkIdent `all
  for c in iv.ctors do
    let tys ← liftTermElabM <| forallTelescopeReducing (env.find? c).get!.type fun xs _ => xs.mapM fun x => do return (← whnfR (← inferType x)).getUsedConstants
    if tys.isEmpty then nulls := nulls.push (mkCIdent c)
    for t in tys.flatten do deriveOne t done
  for c in iv.ctors do
    let k ← liftTermElabM <| forallTelescopeReducing (env.find? c).get!.type fun xs _ => return xs.size
    let as := (Array.range k).map fun j => mkIdent (Name.mkSimple s!"a{j}")
    let ci := mkCIdent c
    if k == 0 then arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | $ci => $all)) else
    let mut body ← `(#[])
    for j in [0:k] do
      let y := mkIdent `y
      let call ← `($ci $(as.set! j y)*)
      body ← `($body ++ near Vary.vary ($r + $(quote (17 * (j + 1)))) $(as[j]!) (fun $y => $call))
    arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | $ci $as* => $body))
  let t := mkCIdent n
  let own := mkIdent (`varyOf ++ n); let tab := mkIdent (`allOf ++ n)
  elabCommand (← `(@[noinline] def $tab : Array $t := #[$nulls,*]))
  elabCommand (← `(@[noinline] def $own ($r : UInt64) (x : $t) : Array $t := let $all : Array $t := $tab; match x with $arms:matchAlt*))
  elabCommand (← `(instance : Vary $t := ⟨$own⟩))

elab "derive_vary " t:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let done ← IO.mkRef ({} : NameSet)
  deriveOne n done
  logInfo m!"types {(← done.get).size}"

/-- One value for each constructor of `T`, every field its default: a drive over instructions that somebody wrote never runs a constructor that nobody stepped (row 487). -/
elab "every_ctor " t:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo t
  let some (.inductInfo iv) := (← getEnv).find? n | throwError "{n} is not an inductive type"
  let mut xs : Array Term := #[]
  for c in iv.ctors do
    let some ci := (← getEnv).find? c | throwError "no {c}"
    let k ← forallTelescopeReducing ci.type fun ys _ => return ys.size
    let hs ← (Array.range k).mapM fun _ => `(default)
    xs := xs.push (← `($(mkCIdent c) $hs*))
  elabTerm (← `((#[$xs,*] : Array $(mkCIdent n)))) none

end Moved
