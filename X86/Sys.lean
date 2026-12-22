/-
# X86.Sys — the privilege level and the bits of RFLAGS that are not status flags (T1 of system mode, D636)

`Flags` holds the seven flags that user-level forms read and write. This file holds the rest of what `pushfq`, `popfq`, `cli`
and `sti` touch, in one record beside it: the current privilege level, IOPL, IF, NT and ID. The defaults are a user
process's (ring 3, IOPL 0, interrupts on), so a statement about a user-level state means what it meant before.

TF, AC, VIF and VIP are not state. `popfq` of a value that sets TF or AC is refused (`stepSysFlag`, `X86/Semantics.lean`),
VIF and VIP are never loaded by it, and all four read 0 in the image.

LANE. Personal lane, public sources only.
-/
import X86.Basic

namespace X86

/-- The privilege level, and the four fields of RFLAGS outside `Flags`. One field of `Cpu` and not five (D71). -/
structure Sys where
  cpl : BitVec 2 := 3
  iopl : BitVec 2 := 0
  /-- IF, the interrupt flag. -/
  if_ : Bool := true
  nt : Bool := false
  id : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- One flag at its place in the image. -/
def bitAt (b : Bool) (n : Nat) : BitVec 64 := (BitVec.ofBool b).setWidth 64 <<< n

/-- ⭐ THE RFLAGS IMAGE (SDM Vol. 1 Figure 3-8): bit 1 is always set, the seven flags stand where `flagFields` says (D30), IF is
bit 9, IOPL bits 13:12, NT bit 14 and ID bit 21. Every other bit is 0. `pushfq` pushes it, and the harness loads x86isa's
RFLAGS with it (`rflagsToLisp`, Main.lean), so the two cannot disagree about a position. -/
def rflagsImage (f : Flags) (y : Sys) : BitVec 64 :=
  flagFields.foldl (fun acc r => acc ||| bitAt (r.get f) r.bit) 2#64
    ||| bitAt y.if_ 9 ||| (y.iopl.setWidth 64 <<< 12) ||| bitAt y.nt 14 ||| bitAt y.id 21

/-- The seven flags, read out of an image. `Flags.ofImage_rflagsImage` (`X86/Theorems.lean`) holds these
positions to `flagFields`'. -/
def Flags.ofImage (v : BitVec 64) : Flags :=
  { cf := v.getLsbD 0, pf := v.getLsbD 2, af := v.getLsbD 4, zf := v.getLsbD 6, sf := v.getLsbD 7,
    of := v.getLsbD 11, df := v.getLsbD 10 }

/-- What `popfq` does to the record (SDM Vol. 2B, POPF, Table 1-12, 64-bit operand): NT and ID come from the value at every
privilege level, IF only when CPL ≤ IOPL, and IOPL only at CPL 0. A bit that may not be loaded is kept, without an
exception. -/
def Sys.popf (y : Sys) (v : BitVec 64) : Sys :=
  { y with
    iopl := if y.cpl = 0 then v.extractLsb' 12 2 else y.iopl
    if_ := if y.cpl ≤ y.iopl then v.getLsbD 9 else y.if_
    nt := v.getLsbD 14
    id := v.getLsbD 21 }

end X86
