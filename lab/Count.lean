import Moved.Core
import X86
open Lean Meta Moved
def inModel (m : Name) : Bool := m.getRoot == `X86
run_meta do
  let env ← getEnv
  let ds := reach env inModel #[``X86.step]
  let mut tot : St := {}
  let mut bad := 0
  for d in ds do
    if ← isMatcher d then continue
    if derived d then continue
    let some (ty, v) := codeOf env d | continue
    if ← isProp ty then continue
    let (v', st) ← ((visit v).run d).run { tot with }
    if st.next != tot.next then
      unless ← isTypeCorrect v' do bad := bad + 1; IO.println s!"NOT TYPE CORRECT {d}"; continue
    tot := st
  IO.println s!"definitions reached {ds.size} · comparisons {tot.sites.size} · held {tot.held.size} · not type correct {bad}"
  for s in tot.sites do IO.println s!"SITE\t{s.id}\t{moduleOf env s.decl}\t{s.decl}\t{s.kind}\t{s.text}"
  for (d, w) in tot.held do IO.println s!"HELD\t{d}\t{w}"
  let ms := ds.filter fun d => Lean.Meta.Match.Extension.getMatcherInfo? env d |>.isSome
  for m in ms do
    if let some (_, v) := codeOf env m then
      let u := v.getUsedConstants
      if u.contains ``Nat.decEq || u.contains ``Nat.casesOn || u.any (fun c => c.toString.endsWith "decEq" || c == ``dite || c == ``ite) then IO.println s!"MATCH\t{m}"
