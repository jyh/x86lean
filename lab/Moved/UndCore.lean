import Moved.NumCore
/-! Row 464: the `undefined` column. The definitions that its functions reach and `step` does not, with both rewrites: first the numbers (NumCore), then the comparisons (Core). -/
open Lean Meta
namespace Moved.Und

def roots : Array Name := #[`X86.undefinedFlags, `X86.undefinedRegs, `X86.undefinedLeaked]

/-- What the column reaches and `step` does not. -/
def own (env : Environment) (inScope : Name → Bool) : Array Name :=
  let s := (reach env inScope #[`X86.step]).foldl (fun (s : NameSet) d => s.insert d) {}
  (reach env inScope roots).filter fun d => !s.contains d

/-- One definition: its numbers are moved, and then the comparisons of the result. -/
def both (d : Name) (v : Expr) (st : St) : MetaM (Expr × St) := do
  let (v1, st) ← ((Num.visit v).run { decl := d, recursive := Num.callsItself d v }).run st
  let (v2, st) ← ((Moved.visit v1).run d).run st
  return (v2, st)

def values (inScope : Name → Bool) : MetaM (Array (Name × Expr) × St × Nat × Array Name) := do
  let env ← getEnv
  let ds := own env inScope
  let typed := Num.inTypes env inScope ds
  let mut tot : St := {}
  let mut out := #[]
  let mut bad := 0
  let mut read := #[]
  for d in ds do
    if (← isMatcher d) || derived d || Num.written d then continue
    let some (ty, v) := codeOf env d | continue
    if (← isProp ty) || (← isTypeFormerType ty) then continue
    read := read.push d
    let (v', st) ← both d v tot
    if st.next == tot.next then tot := st; continue
    if typed.contains d then
      tot := { tot with held := tot.held.push (d, "a definition that stands in a type") }
      continue
    unless ← isTypeCorrect v' do bad := bad + 1; IO.println s!"NOT TYPE CORRECT {d}"; continue
    out := out.push (d, v'); tot := st
  return (out, tot, bad, read)

end Moved.Und
