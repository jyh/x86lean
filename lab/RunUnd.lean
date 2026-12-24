import UndCopies
import Moved.Drive
open X86 X86.Tests Moved
/-! The conditions of the `undefined` column, every masked count at every width, against each moved model. -/
unsafe def main (args : List String) : IO UInt32 := do
  let o := Opts.parse args {}
  let ids := siteIds Mv.siteRows
  let size := 2 * ids.length + 2
  cur.set 0
  let own := (Und.columnConditionFails step tableP0 [] 8).size
  let red := (Und.columnConditionFails Und.stepDrawsOfAtOne tableP0 [] 8).size
  let (base, a) ← note size fun _ => (Und.columnConditionFails (fun i s => Mv.U.step i s) tableP0 [] 8).size
  let read := ids.filter fun i => a[i]?.getD false
  IO.println s!"CONTROL\tmodel {own}\tcopy {base}\tred arm {red}\tsites read {read.length}"
  for i in read do
    unless o.takes i do continue
    for d in [0, 1] do
      if i + d == o.skip then continue
      cur.set (i + d)
      let r ← IO.lazyPure fun _ => Und.columnConditionFails (fun i s => Mv.U.step i s) tableP0 [] 8
      cur.set 0
      IO.println s!"UND\t{i}\t{if d == 0 then "in" else "out"}\tfails {r.size}\t{r.toList.headD ""}"
  return if own == 0 && base == 0 && red == 34 then 0 else 1
