import OneStep

/-! The same step checked by Lean's kernel, not by compiled code: `add rax, rcx` (48 01 C8) at one state, with its carry. -/

open X86 OneStep

def given : Regs :=
  user ring3 (((Table.const 0).set .rax 0xFFFFFFFFFFFFFFFF#64).set .rcx 2#64) 0x400000#64 2#64 0#64 0#64
    (.const 0#512) (.const 0#64) .initial 0x1F80#32

def code : Contents := Contents.write (Table.const 0#8) [(0x400000, 0x48), (0x400001, 0x01), (0x400002, 0xC8)]

/-- `cpu` without its optional features. -/
def plain : CpuModel := { cpu with features := fun _ => false }

def result (c : CpuModel) : Option (Bits 64 × Bits 64 × Bits 64) :=
  let x := stepOn c given code false
  match x.2.2 with
  | none => some (x.2.1.gpr.get .rax, x.2.1.rip, x.2.1.flags.toBits)
  | some _ => none

#eval (result plain, result cpu)

theorem add_runs_plain : result plain = some (1#64, 0x400003#64, 0x11#64) := by decide +kernel

theorem add_runs : result cpu = some (1#64, 0x400003#64, 0x11#64) := by decide +kernel

#print axioms add_runs
