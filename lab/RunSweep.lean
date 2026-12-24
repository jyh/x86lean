import ColCopies
import Moved.Drive
open X86 X86.Tests Moved
/-! D720, set C: the sweep of the column's conditions, every masked count at every width, against each moved model of a list. -/
unsafe def main (args : List String) : IO UInt32 := do
  let o := Opts.parse args {}
  let ids := siteIds Mv.siteRows
  let size := 2 * ids.length + 2
  cur.set 0
  let own := (Und.columnConditionFails step tableP0 [] 8).size
  let red := (Und.columnConditionFails Und.stepDrawsOfAtOne tableP0 [] 8).size
  let (base, _, w) ← noteWould size fun _ => (Und.columnConditionFails (fun i s => Mv.D.step i s) tableP0 [] 8).size
  let want := (← IO.FS.lines o.want).toList.map (·.trimAscii.toString.toNat!)
  let read := want.filter fun e => w[e]?.getD false
  IO.println s!"CONTROL\tmodel {own}\tcopy {base}\tred arm {red}\tasked {want.length}\tstand {read.length}"
  for e in read do
    if e < o.first then continue
    IO.println s!"AT\t{e}"; (← IO.getStdout).flush
    cur.set e
    let r ← IO.lazyPure fun _ => Und.columnConditionFails (fun i s => Mv.D.step i s) tableP0 [] 8
    cur.set 0
    if r.size > 0 then IO.println s!"SWEEP\t{e}\tfails {r.size}\t{r.toList.headD ""}"
  IO.println "END"
  return if own == 0 && base == 0 && red == 34 then 0 else 1
