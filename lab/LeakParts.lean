import X86
import Tests.Vectors
/-! D720, set B: the leak check without its part `k` (0: none taken out), nine wrong steps that each leak one oracle bit into one part, and who sees what. -/
open X86 X86.Tests
def parts (f : Instr → Cpu → Cpu) (i : Instr) (s : Cpu) (ws : List Window) : List Bool :=
  let a := f i { s with oracle := zeroOracle }
  let b := f i { s with oracle := onesOracle }
  [a.xmm == b.xmm, a.mxcsr == b.mxcsr, a.mmx == b.mmx, a.sys == b.sys, movedRegs (declaredUndefParts i s) a b == declaredUndefRegs i s, a.rip == b.rip,
    a.oracle.cursor == b.oracle.cursor, (match a.ms, b.ms with | none, none => true | some x, some y => x == y | _, _ => false),
    (ws.map (renderWindow a.mem)) == (ws.map (renderWindow b.mem))]
def leakK (k : Nat) (f : Instr → Cpu → Cpu) (i : Instr) (s : Cpu) (ws : List Window) : Bool :=
  !((parts f i s ws).zipIdx.all fun (b, j) => j + 1 == k || b)
theorem leakK_zero (f i s ws) : leakK 0 f i s ws = undefinedLeakedBy f i s ws := by simp [leakK, parts, undefinedLeakedBy, Bool.and_assoc]
/-- D226's plant, as Main.lean has it. -/
def cursorPlant (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  if s.oracle.cursor < t.oracle.cursor && s.oracle.bits s.oracle.cursor then { t with oracle := { t.oracle with cursor := t.oracle.cursor + 1 } } else t
def cases : List (Instr × Cpu) := (vectors.filter fun v => ["shl", "bsf", "rdtsc", "mov"].contains v.mnemonic).take 40 |>.flatMap fun v => (statesFor v 0x9E3779B97F4A7C15 4).map (v.instr, ·)
#eval cases.length
#eval (List.range 10).map fun k => (k, (cases.filter fun (i, s) => leakK k step i s windows).length, (cases.filter fun (i, s) => leakK k cursorPlant i s windows).length)
