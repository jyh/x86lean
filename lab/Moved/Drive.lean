import Moved.Switch
/-! The drive: the control with nothing moved, which notes the comparisons that each pin or case reads, and then each site, moved each way, over what reads it. -/
namespace Moved

abbrev Pin := String × (Unit → Bool)

structure Opts where
  k : Nat := 0
  n : Nat := 1
  only : List Nat := []
  stop : Nat := 1000000
  skip : List Nat := []
  want : String := ""    -- a file of moved models, one number a line: these alone, shared out among the shards by their place in it
  part : Nat := 0          -- the cases are shared out by vector: this process has part `part` of `parts`, and its control is over those alone
  parts : Nat := 1
  first : Nat := 0       -- a drive that was stopped goes on at this moved model

def Opts.parse : List String → Opts → Opts
  | "--shard" :: a :: b :: r, o => parse r { o with k := a.toNat!, n := b.toNat! }
  | "--only" :: a :: r, o => parse r { o with only := (a.splitToList (· == ',')).map (·.toNat!) }
  | "--stop" :: a :: r, o => parse r { o with stop := a.toNat! }
  | "--skip" :: a :: r, o => parse r { o with skip := (a.splitToList (· == ',')).map (·.toNat!) }
  | "--part" :: a :: b :: r, o => parse r { o with part := a.toNat!, parts := b.toNat! }
  | "--want" :: a :: r, o => parse r { o with want := a }
  | "--from" :: a :: r, o => parse r { o with first := a.toNat! }
  | _, o => o

def Opts.takes (o : Opts) (id : Nat) : Bool := if o.only.isEmpty then (id / 2) % o.n == o.k else o.only.contains id

/-- As `note`, with the moved models that would have answered otherwise at a read. -/
def noteWould {α : Type} (size : Nat) (f : Unit → α) : IO (α × Array Bool × Array Bool) := do
  noted.set (Array.replicate size false); would.set (Array.replicate size false); noting.set true
  let r ← IO.lazyPure f
  noting.set false
  return (r, ← noted.get, ← would.get)

def note {α : Type} (size : Nat) (f : Unit → α) : IO (α × Array Bool) := do
  noted.set (Array.replicate size false); noting.set true
  let r ← IO.lazyPure f
  noting.set false
  return (r, ← noted.get)

def siteIds (rows : List String) : List Nat := rows.map fun r => ((r.splitToList (· == '\t')).headD "0").toNat!

def drivePins (tables : List (String × (Unit → Array Pin))) (rows : List String) (args : List String) : IO UInt32 := do
  let o := Opts.parse args {}
  let ids := siteIds rows
  let size := 2 * rows.length + 2
  cur.set 0
  let mut pins : Array Pin := #[]
  for (m, t) in tables do pins := pins ++ (t ()).map fun (n, f) => (m ++ " " ++ n, f)
  let mut readBy : Array (Array Nat) := Array.replicate size #[]
  let mut bad := 0
  let t0 ← IO.monoMsNow
  for h : j in [0:pins.size] do
    let (b, a) ← note size pins[j].2
    unless b do bad := bad + 1; IO.println s!"CONTROL-FALSE\t{pins[j].1}"
    for i in ids do if a[i]?.getD false then readBy := readBy.modify i (·.push j)
  IO.println s!"CONTROL\tpins {pins.size}\tfalse {bad}\tsites read {(ids.filter fun i => !(readBy[i]!).isEmpty).length}\tms {(← IO.monoMsNow) - t0}"
  for i in ids do
    unless o.takes i do continue
    for d in [0, 1] do
      if i + d < o.first then continue
      if o.skip.contains (i + d) then
        IO.println s!"SKIPPED\t{i}\t{if d == 0 then "in" else "out"}\tread {(readBy[i]!).size}"
        continue
      IO.println s!"AT\t{i + d}"
      (← IO.getStdout).flush
      cur.set (i + d)
      let mut seen := #[]
      let mut stood := 0
      let mut last ← IO.monoMsNow
      for j in readBy[i]! do
        if seen.size ≥ o.stop then break
        if (← IO.monoMsNow) > last + 5000 then
          last ← IO.monoMsNow
          IO.println s!"AT\t{i + d}"
          (← IO.getStdout).flush
        parted.set false
        let b ← IO.lazyPure pins[j]!.2
        if ← parted.get then stood := stood + 1
        unless b do seen := seen.push pins[j]!.1
      cur.set 0
      IO.println s!"PINS\t{i}\t{if d == 0 then "in" else "out"}\tread {(readBy[i]!).size}\tseen {seen.size}\tparted {stood}\t{"; ".intercalate (seen.toList.take 6)}"
      (← IO.getStdout).flush
  IO.println s!"END\tms {(← IO.monoMsNow) - t0}"
  return if bad == 0 then 0 else 1

end Moved
