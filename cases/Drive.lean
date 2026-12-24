import Std.Data.HashMap
import OneStep

/-! Reads x86lean's cases as text, runs each on Rattle's model twice (open values least, then greatest), and prints
what changed. It compares nothing: `compare.py` does. -/

open X86 OneStep

abbrev Fields := Std.HashMap String String

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87 else c.toNat - 55

def unhex (s : String) : Nat := s.foldl (fun n c => 16 * n + hexDigit c) 0

def hex (digits n : Nat) : String :=
  String.ofList ((List.range digits).reverse.map fun i => Nat.digitChar (n >>> (4 * i) % 16))

def unbytes (s : String) : List Byte :=
  let rec go : List Char → List Byte
    | a :: b :: rest => Bits.ofNat 8 (16 * hexDigit a + hexDigit b) :: go rest
    | _ => []
  go s.toList

def gprNames : List (String × Gpr) :=
  ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"].zipIdx.map
    fun x => (x.1, Gpr.ofNumber x.2)

def flagBits : List (String × Nat) :=
  [("cf", 0), ("pf", 2), ("af", 4), ("zf", 6), ("sf", 7), ("if", 9), ("df", 10), ("of", 11), ("nt", 14), ("id", 21)]

def simdBits : List (String × Nat) :=
  [("mxcsr.ie", 0), ("mxcsr.de", 1), ("mxcsr.ze", 2), ("mxcsr.oe", 3), ("mxcsr.ue", 4), ("mxcsr.pe", 5)]

def fields (words : List String) : List (String × String) :=
  words.filterMap fun w => match w.splitOn "=" with
    | [k, v] => some (k, v)
    | _ => none

/-- The windows of memory that a state shows. -/
def windows (kv : List (String × String)) : List (Nat × Nat) :=
  kv.filterMap fun x => if x.1.startsWith "mem@" then some (unhex (x.1.drop 4).toString, x.2.length / 2) else none

def readState (kv : List (String × String)) : Regs × Contents :=
  let m : Fields := .ofList kv
  let num (k : String) : Nat := unhex (m.getD k "0")
  let word (bits : List (String × Nat)) : Nat := bits.foldl (fun n x => n + num x.1 * 2 ^ x.2) 0
  let gpr := gprNames.foldl (fun t x => t.set x.2 (Bits.ofNat 64 (num x.1))) (Table.const 0)
  let vec := (List.range 32).foldl (init := Table.const 0#512) fun t i =>
    t.set (Bits.ofNat 5 i) (Bits.ofNat 512 (num s!"xmm{i}" + num s!"ymmhi{i}" * 2 ^ 128 + num s!"zmmhi{i}" * 2 ^ 256))
  let mask := (List.range 8).foldl (init := Table.const 0#64) fun t i =>
    t.set ⟨Bits.ofNat 3 i⟩ (Bits.ofNat 64 (num s!"k{i}"))
  let reg := (List.range 8).foldl (init := Table.const 0#80) fun t i =>
    t.set (Bits.ofNat 3 i) (Bits.ofNat 80 (num s!"mm{i}"))
  let x87 := { X87.initial with
    reg := reg, status := X87Status.ofBits (Bits.ofNat 16 (num "fptop" * 2 ^ 11)) }.withTagWord (Bits.ofNat 16 (num "fptag"))
  let rflags := Bits.ofNat 64 (2 + word flagBits + num "iopl" * 2 ^ 12)
  let mxcsr := Bits.ofNat 32 (num "mxcsr.ctl" + word simdBits)
  let mem := kv.foldl (init := (Table.const 0#8 : Contents)) fun (t : Contents) x =>
    if x.1.startsWith "mem@" then
      let b := unbytes x.2
      t.write ((List.range' (unhex (x.1.drop 4).toString) b.length).zip b)
    else t
  (user (Bits.ofNat 2 (num "cpl")) gpr (Bits.ofNat 64 (num "rip")) rflags (Bits.ofNat 64 (num "fsbase")) (Bits.ofNat 64 (num "gsbase"))
    vec mask x87 mxcsr, mem)

def render (shown : List (Nat × Nat)) (r : Regs) (mem : Contents) : List (String × String) :=
  let rflags := r.rflags
  let mxcsr := r.mxcsr.toBits
  gprNames.map (fun x => (x.1, hex 16 (r.gpr.get x.2).toNat))
  ++ (List.range 16).map (fun i => (s!"xmm{i}", hex 32 ((r.vec.get (Bits.ofNat 5 i)).field 0 128)))
  ++ (List.range 16).map (fun i => (s!"ymmhi{i}", hex 32 ((r.vec.get (Bits.ofNat 5 i)).field 128 128)))
  ++ (List.range 16).map (fun i => (s!"zmmhi{i}", hex 64 ((r.vec.get (Bits.ofNat 5 i)).field 256 256)))
  ++ (List.range 8).map (fun i => (s!"k{i}", hex 16 (r.mask.get ⟨Bits.ofNat 3 i⟩).toNat))
  ++ [("rip", hex 16 r.rip.toNat), ("iopl", hex 1 (rflags.field 12 2))]
  ++ flagBits.map (fun x => (x.1, hex 1 (rflags.field x.2 1)))
  ++ simdBits.map (fun x => (x.1, hex 1 (mxcsr.field x.2 1)))
  ++ [("mxcsr.ctl", hex 4 (mxcsr.toNat &&& 0xFFC0))]
  ++ (List.range 8).map (fun i => (s!"mm{i}", hex 16 ((r.x87.reg.get (Bits.ofNat 3 i)).field 0 64)))
  ++ [("fptag", hex 4 r.x87.tagWord.toNat), ("fptop", hex 1 r.x87.status.top.toNat)]
  ++ shown.map (fun w => ("mem@" ++ hex 16 w.1,
      String.join ((List.range' w.1 w.2).map fun a => hex 2 (mem.get a).toNat)))

def ending : Option Exit → String
  | none => "ok"
  | some (.raise e) => s!"raise:{e.vector.toNat}"
  | some (.stop _) => "stop"
  | some .resume => "resume"
  | some (.stuck .instruction) => "stuck:instruction"
  | some (.stuck .memory) => "stuck:memory"
  | some (.stuck .system) => "stuck:system"
  | some (.stuck .staleCode) => "stuck:staleCode"
  | some (.stuck .controlBlock) => "stuck:controlBlock"

def showFields (kv : List (String × String)) : String := String.intercalate " " (kv.map fun x => x.1 ++ "=" ++ x.2)

structure Given where
  regs : Regs
  mem : Contents
  shown : List (Nat × Nat)
  text : List (String × String)

def runCase (g : Given) (code : List Byte) : String :=
  let mem := g.mem.write ((List.range' g.regs.rip.toNat code.length).zip code)
  let x := step g.regs mem false
  let y := step g.regs mem true
  let a := render g.shown x.2.1 x.1.mem
  let b := render g.shown y.2.1 y.1.mem
  let changed := (a.zip g.text).filterMap fun p => if p.1.2 == p.2.2 then none else some p.1
  let isOpen := (a.zip b).filterMap fun p => if p.1.2 == p.2.2 then none else some p.1.1
  let wild := x.1.wrote.filter fun i => g.shown.all fun w => i < w.1 || w.1 + w.2 ≤ i
  s!"{ending x.2.2} {ending y.2.2} drawn={x.1.drawn} chosen={x.1.chosen} wild={wild.length} | {showFields changed} | {String.intercalate "," isOpen}"

def main (args : List String) : IO UInt32 := do
  let [input, output] := args | IO.eprintln "usage: drive CASES OUT"; return 2
  let lines ← IO.FS.lines input
  let out ← IO.FS.Handle.mk output .write
  let mut states : Array Given := #[]
  let mut count := 0
  let start ← IO.monoMsNow
  for line in lines do
    match line.splitOn " " with
    | "STATE" :: _ :: words =>
      let kv := fields words
      let (r, mem) := readState kv
      let shown := windows kv
      states := states.push ⟨r, mem, shown, render shown r mem⟩
    | "CASE" :: id :: bytes :: state :: _ =>
      let some g := states[state.toNat!]? | IO.eprintln s!"no state {state}"; return 2
      out.putStrLn s!"OUT {id} {runCase g (unbytes bytes)}"
      count := count + 1
    | _ => pure ()
  out.flush
  IO.println s!"{count} cases, {states.size} states, {(← IO.monoMsNow) - start} ms"
  return 0
