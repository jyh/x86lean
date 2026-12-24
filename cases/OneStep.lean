import X86.Isa
import X86.Chip.Standing
import X86.Chip.Covered

/-! One instruction of Rattle's x86 model from one given state. The model (github.com/anthropics/rattle, Apache-2.0) is
a library here and none of it is copied. `instructionCycle` is a tree of requests; `answer` answers each one:
memory is flat and a linear address is its own physical address, so paging, other processors and store buffers are out.
A result that the manuals leave undefined is asked as `any`, and is answered with the least value or with the greatest. -/

open X86

namespace OneStep

/-- An Intel processor with every feature that the model knows, but for a hypervisor and five-level paging. -/
def absent : List Feature :=
  Feature.unknown ++ Feature.retired ++ Vendor.intel.foreign ++ [.hypervisor, .la57]

def cpu : CpuModel where
  vendor := .intel
  cpuid leaf _ := if leaf = 0 then ⟨1, Vendor.intel.signature, 0, 0⟩ else ⟨0, 0, 0, 0⟩
  result _ _ _ := 0
  lacksMsr _ := false
  features f := !absent.contains f
  vmx := .absent

structure World where
  mem : Contents
  /-- The registers that a fault leaves. -/
  saved : Regs
  /-- Open values are the greatest and not the least. -/
  high : Bool
  /-- How many open values were asked for, and how many other choices. -/
  (drawn chosen : Nat)
  wrote : Loc

def platform : (q : PlatformReq) → q.Ans
  | .invlpgb _ | .writeMsr _ _ | .ipi _ | .eoi _ | .portOut _ _ => ()
  | .tlbsync => false
  | .readMsr _ => none
  | .random => none
  | .portIn _ => Bits.ofNat _ 0
  | .clock => Nat.zero

def virt : (q : VirtReq) → q.Ans
  | .notify _ => ()
  | .isRam _ => true
  | .unflushed | .caches _ => false
  | .logged => []

def choose : Choice → Bool
  | .free _ => true
  | d => (Vendor.intel.profile d).pick false

def answer (w : World) : (q : Req) → q.Ans × World
  | .any bound => (bif w.high then bound else Nat.zero, { w with drawn := w.drawn + 1 })
  | .choice d => (choose d, { w with chosen := w.chosen + 1 })
  | .translate la _ => (Translation.ok la.toNat, w)
  | .translatePhysical a _ => (Translation.ok a, w)
  | .fetch loc => (some (loc.map w.mem.get), w)
  | .load loc => (w.mem.read (8 * loc.length) loc, w)
  | .store _ bytes => ((), { w with mem := w.mem.write bytes, wrote := bytes.loc ++ w.wrote })
  | .rmw _ loc f =>
    let old : loc.Value := w.mem.read (8 * loc.length) loc
    (old, { w with mem := w.mem.write (loc.place (f old)), wrote := loc ++ w.wrote })
  | .fence _ => ((), w)
  | .persist f => ((), { w with saved := f w.saved })
  | .changeTlb _ => ((), w)
  | .readApic => (Apic.idle, w)
  | .writeApic _ => ((), w)
  | .platform q => (platform q, w)
  | .virt q => (virt q, w)

/-- How the instruction ended: `none` if it completed. -/
def walk : Prog Regs → World → World × Regs × Option Exit
  | .ret r, w => (w, r, none)
  | .exit x, w => (w, w.saved, some x)
  | .ask q k, w => let y := answer w q; walk (k y.1) y.2

def stepOn (c : CpuModel) (r : Regs) (mem : Contents) (high : Bool) : World × Regs × Option Exit :=
  walk (instructionCycle.run c r) ⟨mem, r, high, 0, 0, []⟩

def step := stepOn cpu

/-- 64-bit code at privilege level `cpl` with paging on; its registers are given. -/
def user (cpl : Bits 2) (gpr : Table Gpr (Bits 64)) (rip rflags fsBase gsBase : Bits 64) (vec : Table VReg (Bits 512))
    (mask : Table KReg (Bits 64)) (x87 : X87) (mxcsr : Bits 32) : Regs :=
  { gpr := gpr, vec := vec, mask := mask, rip := rip, flags := .ofBits rflags, systemFlags := .ofBits rflags
    mxcsr := .ofBits mxcsr, pkru := 0#32, ssp := 0#64, x87 := x87, tiles := .initial
    cs := .flatCode64 (.ofBits 0x33#16) cpl, ss := .flatData (.ofBits 0x2B#16) cpl
    ds := .null cpl, es := .null cpl
    fs := { Segment.null cpl with base := fsBase }, gs := { Segment.null cpl with base := gsBase }
    ldtr := .empty (.null ring0), tr := ⟨.empty (.null ring0), .b32⟩
    gdtr := ⟨0#64, 0#16⟩, idtr := ⟨0#64, 0#16⟩, cpl := cpl
    cr0 := Cr0.ofBits 0x80050033#64, cr2 := 0#64, cr3 := .ofBits 0#64
    cr4 := Cr4.ofBits 0x50620#64, cr8 := 0#4
    xcr0 := { x87 := true, sse := true, avx := true, bndregs := false, bndcsr := false, opmask := true
              zmmHi256 := true, hi16Zmm := true, pkru := false, tilecfg := false, tiledata := false, apx := false }
    efer := .known 0xD01#64, debug := .initial, xss := 0#64
    xfd := 0#64, xfdErr := 0#64, pkrs := 0#32, uintr := .initial, virt := .initial
    pasid := 0#64, userMsrCtl := 0#64
    star := .ofBits 0#64, lstar := 0#64, cstar := 0#64, fmask := 0#64, kernelGsBase := 0#64
    sysenter := ⟨.null ring0, 0#64, 0#64, 0#16⟩, tscAux := 0#32, tscAdjust := 0#64
    cet := .initial, fred := .initial
    pat := 6#64, hidden := .initial }

end OneStep
