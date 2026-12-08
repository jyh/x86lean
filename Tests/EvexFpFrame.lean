/-
# Tests.EvexFpFrame — D494: set BC's pre-state and agreement, shared by its two pin units

Set AT's pre-state and agreement (`Tests/AnchorsEvexMov.lean`: `emPre`, `emAgrees`) with MXCSR set before the
instruction and compared after it. Its own module, so that a model mutant reds each pin unit's own theorems rather than
breaking one unit's import of the other (D494 §6). Definitions only; no theorem.

LANE. Personal lane, public sources only.
-/
import X86
import Tests.AnchorsEvexMov

namespace X86.Tests.EvexFp
open X86 X86.Tests.EvexMov

-- A 512-bit mask is `2 ^ 512 - 1` underneath (set AT's reason).
set_option exponentiation.threshold 512

/-- D494: set AT's pre-state with MXCSR := `mx` (0x1F80, every exception masked, with RC in bits 14:13). -/
def efPre (z1 z2 z3 z17 z18 z19 : BitVec 512) (f : BitVec 64) (off : Nat) (len : EvexLen) (mi : BitVec 512)
    (mx : BitVec 32) : Cpu :=
  { emPre z1 z2 z3 z17 z18 z19 f off len mi with mxcsr := mx }

/-- D494: set AT's agreement for a register write (`emAgrees`: the destination equals `w`, every other frame register,
the flags and the buffer unchanged, RIP advanced, no halt), and MXCSR equal to `wmx` (`mx` OR the sticky flags). -/
def efAgrees (t s : Cpu) (n : Nat) (len : EvexLen) (d : ZReg) (off : Nat) (w : BitVec 512) (wmx : BitVec 32) : Bool :=
  emAgrees t s n len (some d) off w false && t.mxcsr == wmx

end X86.Tests.EvexFp
