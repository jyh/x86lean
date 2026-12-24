import Moved.Gen
import Moved.UndCore
/-! Row 464: the copies of the column's own definitions. -/
open Lean Meta Elab Command
namespace Moved
elab "gen_model_und" : command => liftTermElabM do
  let (vals, st, bad, _) ← Und.values inModel
  unless bad == 0 do throwError "{bad} not type correct"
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
elab "gen_sites_und " id:ident : command => liftTermElabM do
  let (_, st, _, _) ← Und.values inModel
  let env ← getEnv
  let rows := st.sites.map fun s => s!"{s.id}\t{moduleOf env s.decl}\t{s.decl}\t{s.kind}\t{s.text}"
  addAndCompile (.defnDecl { name := id.getId, levelParams := [], type := mkApp (.const ``List [0]) (.const ``String []), value := toExpr rows.toList, hints := .opaque, safety := .safe })
end Moved
