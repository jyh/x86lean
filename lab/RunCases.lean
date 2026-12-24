import CaseCopies
import Moved.Drive
open X86 X86.Tests Moved
/-! The cases of the differential, against each moved model. -/

/-- Main.lean's. -/
def low (und : List String) (k x y : String) : Bool :=
  GPR.all.any (fun r => r.name .q == k) && [16, 32].any fun n =>
    und.contains s!"{k}.lo{n}" && x.length == 16 && y.length == 16 && x.toList.take (16 - n / 4) == y.toList.take (16 - n / 4)

def kv (s : String) : List (String × String) :=
  (s.splitToList (· == ' ')).filterMap fun t => match t.splitToList (· == '=') with | [a, b] => some (a, b) | _ => none

/-- The fields at which a differential would see the moved model, by the classes of Main.lean's `classify`. -/
def fields (declared : Std.HashSet String) (vec : String) (st : Nat) (u0 u1 : List String) (a b : String) : List String :=
  let x := kv a; let y := kv b
  if x.lookup "refused" == some "1" && y.lookup "refused" == some "1" then [] else
  (x.zip y).filterMap fun ((k, p), (k', q)) =>
    if k == k' && p == q then none
    else if u0.contains k || u1.contains k || low u0 k p q || low u1 k p q || declared.contains s!"{vec}\t{k}\t{st}" then none
    else some k

unsafe def main (args : List String) : IO UInt32 := do
  let decl :: args := args | return 2
  let mut dset : Std.HashSet String := {}
  for l in (← IO.FS.lines decl) do
    if let [v, f, ss] := l.splitToList (· == '\t') then
      for s in ss.splitToList (· == ',') do dset := dset.insert s!"{v}\t{f}\t{s}"
  -- `--vec a,b`: these vectors alone (D711)
  let (only, args) := match args with | "--vec" :: x :: r => (x.splitToList (· == ','), r) | _ => ([], args)
  -- a name that no vector has would leave a control over nothing, and green
  for x in only do unless allVectors.any (·.id == x) do IO.eprintln s!"no vector is called {x}"; return 2
  let o := Opts.parse args {}
  let mut mine : Std.HashSet Nat := {}
  unless o.want.isEmpty do
    for (l, k) in (← IO.FS.lines o.want).toList.zipIdx do
      let some e := l.trimAscii.toString.toNat? | IO.eprintln s!"not a number: {l}"; return 2
      if k % o.n == o.k then mine := mine.insert e
  let asks := fun (e : Nat) => if o.want.isEmpty then o.takes (e - (e + 1) % 2) else mine.contains e
  let ids := (siteIds Mv.siteRows).filter fun i => asks i || asks (i + 1)
  let size := 2 * Mv.siteRows.length + 2
  cur.set 0
  let t0 ← IO.monoMsNow
  let mut cs : Array (Vec × Nat × Cpu × UInt64) := #[]
  let mut readBy : Array (Array Nat) := Array.replicate size #[]   -- of each moved model: the cases in which it answers otherwise at a read
  let mut reads : Array Nat := Array.replicate size 0
  let mut bad := 0
  let mut beat := t0
  for (v, nv) in allVectors.zipIdx do
    unless (only.isEmpty || only.contains v.id) && nv % o.parts == o.part do continue
    if (← IO.monoMsNow) > beat + 5000 then
      beat ← IO.monoMsNow
      IO.println "BEAT"
      (← IO.getStdout).flush
    for (pre, i) in (statesFor v 0x9E3779B97F4A7C15 8).zipIdx do
      let base := Cases.post v pre
      let (s, a, w) ← noteWould size fun _ => Mv.C.post v pre
      let (u, _) ← note size fun _ => Mv.C.und v pre
      unless s == base && u == Cases.und v pre do
        bad := bad + 1
        if bad < 20 then IO.println s!"CONTROL-DIFFERS\t{v.id}/{i}"
      for j in ids do if a[j]?.getD false then
        reads := reads.modify j (· + 1)
        for e in [j, j + 1] do if w[e]?.getD false then readBy := readBy.modify e (·.push cs.size)
      cs := cs.push (v, i, pre, hash base)
  IO.println s!"CONTROL\tcases {cs.size}\tdiffer {bad}\tdeclared {dset.size}\tms {(← IO.monoMsNow) - t0}"
  for i in ids do
    for d in [0, 1] do
      if i + d < o.first || !asks (i + d) then continue
      if o.skip.contains (i + d) then
        IO.println s!"SKIPPED\t{i}\t{if d == 0 then "in" else "out"}\tread {reads[i]!}"
        continue
      IO.println s!"AT\t{i + d}"
      (← IO.getStdout).flush
      cur.set (i + d)
      let mut seen := #[]; let mut hidden := 0; let mut asked := 0; let mut stood := 0
      let mut last ← IO.monoMsNow
      for j in readBy[i + d]! do
        if seen.size ≥ o.stop then break
        if (← IO.monoMsNow) > last + 5000 then
          last ← IO.monoMsNow
          IO.println s!"AT\t{i + d}"
          (← IO.getStdout).flush
        asked := asked + 1
        let (v, n, pre, h) := cs[j]!
        parted.set false
        let s ← IO.lazyPure fun _ => Mv.C.post v pre
        if ← parted.get then stood := stood + 1
        if hash s != h then
          let u1 ← IO.lazyPure fun _ => Mv.C.und v pre
          match fields dset v.id n (Cases.und v pre) u1 (Cases.post v pre) s with
          | [] => hidden := hidden + 1
          | f :: _ => seen := seen.push s!"{v.id}/{n} {f}"
      cur.set 0
      IO.println s!"CASES\t{i}\t{if d == 0 then "in" else "out"}\tread {reads[i]!}\tasked {asked}\tseen {seen.size}\thidden {hidden}\tparted {stood}\t{"; ".intercalate (seen.toList.take 4)}"
      (← IO.getStdout).flush
  IO.println s!"END\tms {(← IO.monoMsNow) - t0}"
  return if bad == 0 then 0 else 1
