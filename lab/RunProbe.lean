import ProbeCopies
import Moved.Drive
open X86 Moved
/-! A witness for each moved model: an input near a limit at which the moved function and the model's differ. None found is no proof that there is none. -/
structure Q where (k : Nat) (d : Bool) (rc p : Nat) (a b c : BitVec 64)
  deriving Inhabited

def rnd (s : UInt64) : UInt64 := let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)

def pool (d : Bool) : Array (BitVec 64) := Id.run do
  let f := Probe.fmt d; let bias := 2 ^ (f.ew - 1) - 1; let top := 2 ^ f.ew - 1
  let es := [0, 1, 2, 3, f.mw - 1, f.mw, f.mw + 1, f.mw + 2, bias - f.mw - 2, bias - f.mw - 1, bias - f.mw, bias - f.mw + 1, bias - 2, bias - 1, bias, bias + 1, bias + 2, bias + f.mw - 2, bias + f.mw - 1, bias + f.mw,
    bias + f.mw + 1, bias + f.mw + 2, bias + 9, bias + 10, bias + 11, bias + 12, bias + 13, bias + 30, bias + 31, bias + 32, bias + 62, bias + 63, bias + 64, top - f.mw - 1, top - f.mw, top - 4, top - 3, top - 2, top - 1, top] ++ (if d then [bias - 1075, bias - 1074, bias - 150, bias - 149, bias - 148, bias - 127, bias - 126, bias - 125, bias + 126, bias + 127, bias + 128] else [])
  let h := 2 ^ (f.mw - 1)
  let ms := [0, 1, 2, 3, h / 2 - 1, h / 2, h / 2 + 1, h - 1, h, h + 1, h + h / 2, 2 * h - 2, 2 * h - 1] ++ (if d then [2 ^ 28, 2 ^ 28 - 1, 2 ^ 28 + 1, 2 ^ 29, 2 * h - 2 ^ 28, 2 * h - 2 ^ 28 - 1, 2 * h - 2 ^ 29, 2 ^ 11, 2 ^ 10, 2 ^ 20, 2 ^ 21, 2 ^ 21 - 1] else [2 ^ 8, 2 ^ 7])
  let mut out := #[]
  for e in es do for m in ms do for s in [0, 1] do
    out := out.push (BitVec.ofNat 64 ((s * 2 ^ f.ew + e) * 2 ^ f.mw + m))
  return out

def ints : Array (BitVec 64) := Id.run do
  let mut out := #[]
  for i in [0:64] do for (x : Nat) in [2 ^ i - 1, 2 ^ i, 2 ^ i + 1, 2 ^ i + 2 ^ (i - 24), 2 ^ i + 2 ^ (i - 25), 2 ^ i + 2 ^ (i - 53), 2 ^ i + 2 ^ (i - 54)] do
    out := (out.push (BitVec.ofNat 64 x)).push (-(BitVec.ofNat 64 x))
  return out

def inputs (k : Nat) (n : Nat) : Array Q := Id.run do
  let mut out := #[]
  let ar := Probe.arity[k]!
  let ps := if k == 4 then [0, 1, 2, 3] else if k == 15 || k == 16 || k == 18 || k == 19 then List.range 16 else if k == 21 then List.range 8 else [0]
  let rcs := if k == 21 then [0, 1] else if [8, 9, 13, 17, 18, 19, 22, 23, 24, 25, 26].contains k then [0] else [0, 1, 2, 3]
  for d in (if k == 12 then [true] else if k == 13 || k == 23 || k == 24 then [false] else [false, true]) do
    let xs := if k == 10 || k == 11 then ints else pool d
    let f := Probe.fmt d
    if ar == 1 then
      for rc in rcs do for p in ps do for x in xs do out := out.push ⟨k, d, rc, p, x, 0, 0⟩
    else
      let mut s : UInt64 := 0x1234567 + k.toUInt64 * 977 + (if d then 5 else 0)
      for _ in [0:n] do
        s := rnd s; let a := xs[s.toNat % xs.size]!
        s := rnd s; let m := (xs[s.toNat % xs.size]!).toNat % 2 ^ f.mw
        s := rnd s; let span := 2 * f.mw + 12
        let ea := a.toNat / 2 ^ f.mw % 2 ^ f.ew
        let eb := (ea + s.toNat % (2 * span) - span) % 2 ^ f.ew
        s := rnd s
        let b := if s.toNat % 4 == 0 then xs[s.toNat / 4 % xs.size]! else BitVec.ofNat 64 (((s.toNat / 4 % 2) * 2 ^ f.ew + eb) * 2 ^ f.mw + m)
        s := rnd s
        let a := if ar == 3 && s.toNat % 16 == 0 then BitVec.ofNat 64 (1 + s.toNat / 16 % 3) else a
        let b := if ar == 3 && s.toNat % 16 == 0 then BitVec.ofNat 64 ((2 ^ (f.ew - 1) - 1 + f.mw + s.toNat / 64 % 3) * 2 ^ f.mw + m) else b
        let b := if k == 20 && s.toNat % 4 != 3 then BitVec.ofNat 64 (((s.toNat / 4 % 2) * 2 ^ f.ew + (2 ^ (f.ew - 1) - 3 + s.toNat / 8 % 16)) * 2 ^ f.mw + (if s.toNat / 128 % 2 == 0 then m else (s.toNat / 256) % 2 ^ f.mw)) else b
        s := rnd s; let rc := rcs[s.toNat % rcs.length]!; let p := ps[s.toNat / 16 % ps.length]!
        let mut c : BitVec 64 := 0
        if ar == 3 then
          let bias := 2 ^ (f.ew - 1) - 1
          s := rnd s; let mz := (xs[s.toNat % xs.size]!).toNat % 2 ^ f.mw
          s := rnd s; let sp := 3 * f.mw + 16
          let ec := (ea + eb + sp - bias + 0) - (s.toNat % (2 * sp))
          s := rnd s
          c := if s.toNat % 8 == 0 then xs[s.toNat / 8 % xs.size]! else BitVec.ofNat 64 (((s.toNat / 8 % 2) * 2 ^ f.ew + ec % 2 ^ f.ew) * 2 ^ f.mw + mz)
          -- a sum next to nothing: z is the product, rounded, one unit more or less, with the sign that cancels it
          s := rnd s
          if s.toNat % 4 == 0 then
            let q := (SoftFloat.fmul f 3 a b).1
            let u := s.toNat / 4 % 3
            let z := (if u == 0 then q else if u == 1 then q + 1 else q - 1) ^^^ (1 <<< (f.ew + f.mw))
            let z := if (p % 2 == 1) != (p / 2 % 2 == 1) then z ^^^ (1 <<< (f.ew + f.mw)) else z
            c := z
        out := out.push ⟨k, d, rc, p, a, b, c⟩
  return out

unsafe def main (args : List String) : IO UInt32 := do
  let file :: args := args | return 2
  let o := Opts.parse args {}
  let mut wanted : Std.HashSet Nat := {}
  for l in (← IO.FS.lines file) do if let some n := l.trimAscii.toString.toNat? then wanted := wanted.insert n
  let ids := (siteIds Mv.siteRows).filter fun i => wanted.contains i || wanted.contains (i + 1)
  let size := 2 * Mv.siteRows.length + 2
  cur.set 0
  let run := fun (q : Q) => IO.lazyPure fun _ => Mv.P.call q.k q.d q.rc q.p q.a q.b q.c
  let mut asked : Array Nat := Array.replicate size 0
  let mut stood : Array Nat := Array.replicate size 0
  let mut found : Array Bool := Array.replicate size false
  let mut bad := 0
  for k in List.range Probe.names.length do
    unless k % o.n == o.k do continue
    let qs := inputs k 40000
    let mut readBy : Array (Array Nat) := Array.replicate size #[]
    let mut base := #[]
    for h : j in [0:qs.size] do
      let q := qs[j]
      let (r, a) ← note size fun _ => Mv.P.call q.k q.d q.rc q.p q.a q.b q.c
      unless r == Probe.call q.k q.d q.rc q.p q.a q.b q.c do bad := bad + 1
      base := base.push r
      for i in ids do if a[i]?.getD false then readBy := readBy.modify i (·.push j)
    for i in ids do
      for e in [i, i + 1] do
        if found[e]! || !wanted.contains e then continue
        cur.set e
        for j in readBy[i]! do
          let q := qs[j]!
          parted.set false
          let r ← run q
          asked := asked.modify e (· + 1)
          if ← parted.get then stood := stood.modify e (· + 1)
          if r != base[j]! then
            found := found.set! e true
            IO.println s!"WITNESS\t{i}\t{if e == i then "in" else "out"}\t{Probe.names[k]!}\tb{if q.d then 64 else 32} rc {q.rc} p {q.p} {q.a} {q.b} {q.c}\tmodel {base[j]!.1} {base[j]!.2} moved {r.1} {r.2}"
            break
        cur.set 0
  IO.println s!"CONTROL\tdiffer {bad}"
  for i in ids do
    if true then
      for e in [i, i + 1] do
        if asked[e]! > 0 && !found[e]! then IO.println s!"NONE\t{i}\t{if e == i then "in" else "out"}\tasked {asked[e]!}\tparted {stood[e]!}"
  return if bad == 0 then 0 else 1
