import Cases
import Moved.Drive
open X86 X86.Tests Moved
/-! D720: each moved model over the cases in which it answers otherwise at a read: does the record differ, do the names of what is undefined, does the leak check fire? -/
namespace ColDrive
unsafe def run (post : Vec → Cpu → String) (und : Vec → Cpu → List String) (leak : Vec → Cpu → Bool) (rows : List String) (stopAtRecord : Bool) (args : List String) : IO UInt32 := do
  let o := Opts.parse args {}
  let mut mine : Std.HashSet Nat := {}
  unless o.want.isEmpty do for l in (← IO.FS.lines o.want) do mine := mine.insert l.trimAscii.toString.toNat!
  let ids := siteIds rows
  let size := 2 * ids.length + 2
  cur.set 0
  let mut cs : Array (Vec × Nat × Cpu × UInt64 × List String) := #[]
  let mut readBy : Array (Array Nat) := Array.replicate size #[]
  let mut bad := 0
  let mut beat ← IO.monoMsNow
  for (v, nv) in allVectors.zipIdx do
    unless nv % o.parts == o.part do continue
    if (← IO.monoMsNow) > beat + 5000 then beat ← IO.monoMsNow; IO.println "BEAT"; (← IO.getStdout).flush
    for (pre, i) in (statesFor v 0x9E3779B97F4A7C15 8).zipIdx do
      let ((s, u, l), _, w) ← noteWould size fun _ => (post v pre, und v pre, leak v pre)
      unless s == Cases.post v pre && u == Cases.und v pre && !l && !Cases.leak v pre do bad := bad + 1; if bad < 20 then IO.println s!"CONTROL-DIFFERS\t{v.id}/{i}"
      for h : e in [0:w.size] do if w[e] && (mine.isEmpty || mine.contains e) then readBy := readBy.modify e (·.push cs.size)
      cs := cs.push (v, i, pre, hash s, u)
  IO.println s!"CONTROL\tcases {cs.size}\tdiffer {bad}\tasked {mine.size}"
  for j in ids do for e in [j, j + 1] do
    if e < o.first || !(mine.isEmpty || mine.contains e) then continue
    IO.println s!"AT\t{e}"; (← IO.getStdout).flush
    let mut nr := 0; let mut nu := 0; let mut nl := 0; let mut asked := 0
    let mut er := ""; let mut eu := ""; let mut el := ""
    let mut last ← IO.monoMsNow
    cur.set e
    for k in readBy[e]! do
      if (if stopAtRecord then nr + nl else nu + nl) ≥ o.stop then break
      if (← IO.monoMsNow) > last + 5000 then last ← IO.monoMsNow; IO.println s!"AT\t{e}"; (← IO.getStdout).flush
      asked := asked + 1
      let (v, n, pre, h, un) := cs[k]!
      let u ← IO.lazyPure fun _ => und v pre
      let l ← IO.lazyPure fun _ => leak v pre
      -- set C does not ask for the record: D713's drive did
      if stopAtRecord then if hash (← IO.lazyPure fun _ => post v pre) != h then nr := nr + 1; if er == "" then er := s!"{v.id}/{n}"
      if u != un then nu := nu + 1; if eu == "" then eu := s!"{v.id}/{n} {u} for {un}"
      if l then nl := nl + 1; if el == "" then el := s!"{v.id}/{n}"
    cur.set 0
    IO.println s!"COL\t{e}\tstand {readBy[e]!.size}\tasked {asked}\trecord {nr}\tnames {nu}\tleak {nl}\t{er}\t{eu}\t{el}"; (← IO.getStdout).flush
  IO.println "END"
  return if bad == 0 then 0 else 1
end ColDrive
