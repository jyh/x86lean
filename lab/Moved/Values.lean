import Moved.Static
import X86
/-! Row 474: the model's moved values, once. Each definition that holds a number gets a constant `Vals.<its name>` with the value that `Num.values` makes, the switches in it;
the sites stand as text. A proof of one row reads them from here and does not make them again (a minute each time). -/
open Lean Meta Elab Command
namespace Moved.Static

/-- A call of the compiler's own recursive copy is a call of the definition. -/
def recalled (e : Expr) : Expr := e.replace fun
  | .const c ls => let n := unrec c; if n != c then some (.const n ls) else none
  | _ => none

def valName (d : Name) : Name := .str `Vals d.toString

elab "gen_values" : command => liftTermElabM do
  let env ← getEnv
  let (vs, st, bad) ← Num.values (fun m => m.getRoot == `X86) `X86.step
  unless bad == 0 do throwError "{bad} not type correct"
  let mut n : Nat := 0
  for (d, v) in vs do
    let some ci := env.find? d | throwError "no {d}"
    addDecl (.defnDecl { name := valName d, levelParams := ci.levelParams, type := ci.type, value := recalled v, hints := .opaque, safety := .safe })
    n := n + 1
  let rows := st.sites.map fun s => s!"{s.id}\t{s.decl}\t{s.kind}\t{s.text}"
  addDecl (.defnDecl { name := `Vals.sites, levelParams := [], type := mkApp (.const ``List [0]) (.const ``String []), value := toExpr rows.toList, hints := .opaque, safety := .safe })
  logInfo m!"values {n} · sites {rows.size}"

end Moved.Static
set_option maxRecDepth 100000
set_option maxHeartbeats 0
gen_values
