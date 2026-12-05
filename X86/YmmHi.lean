/-
# X86.YmmHi — bits 255:128 of the sixteen YMM registers (V3, D341)

THE STRUCTURE ONLY.  It is nested in `Xmms` as the field `hi` (`X86/Basic.lean`), so
`Cpu` does not grow.  Its accessors, the VEX.128 setter and every lemma about them
live in `X86/Vex.lean`.

⭐ A MODULE OF ITS OWN BECAUSE NEW STATE IS PRICED AS A NEW UNIT. Built inside
`X86.Basic`, this structure, its derived instances and its lemmas moved that unit's
kernel time by +54.9 ms on the first build and +37.7 ms after one lemma was made
cheaper, against a 21.6 ms delta budget (`kernel_delta.py`, base 76b6890, on yukon).
The budget was not widened; the cost moved here and to `X86.Vex`, each a new unit
with its own registered ceiling (`scripts/kernel_ceilings.txt`).

LANE. Personal lane, public sources only.  See CLAUDE.md.
-/

namespace X86

/-- ⭐⭐⭐ V3 (D341): bits 255:128 of the sixteen YMM registers, by register.  The
same shape as `Xmms`'s low halves; nested inside `Xmms` as its field `hi`. -/
structure YmmHi where
  hi0  : BitVec 128 := 0
  hi1  : BitVec 128 := 0
  hi2  : BitVec 128 := 0
  hi3  : BitVec 128 := 0
  hi4  : BitVec 128 := 0
  hi5  : BitVec 128 := 0
  hi6  : BitVec 128 := 0
  hi7  : BitVec 128 := 0
  hi8  : BitVec 128 := 0
  hi9  : BitVec 128 := 0
  hi10 : BitVec 128 := 0
  hi11 : BitVec 128 := 0
  hi12 : BitVec 128 := 0
  hi13 : BitVec 128 := 0
  hi14 : BitVec 128 := 0
  hi15 : BitVec 128 := 0
  deriving DecidableEq, Repr, Inhabited, BEq


/-! ## ⭐⭐ Z1-0 (D481) — THE ZMM STATE, MAXVL = 512. `ZmmHi` holds bits 511:256 of ZMM0-15 and `ZmmExt` all 512 bits of
ZMM16-31 (registers only EVEX can name). Both are fields of `Xmms`, so `Cpu` does not grow (D341's shape for `YmmHi`).
The opmask k0-7 is Z2's, not here. Every VEX write zeroes its register's `ZmmHi` (SDM Vol. 1 §14.1.2, VEX-encoded
instructions zero bits MAXVL−1:128 or MAXVL−1:256); a legacy SSE write leaves it alone. No form reads `ZmmExt` yet. -/

/-- Z1-0 (D481): bits 511:256 of ZMM0-15. -/
structure ZmmHi where
  z0 : BitVec 256 := 0
  z1 : BitVec 256 := 0
  z2 : BitVec 256 := 0
  z3 : BitVec 256 := 0
  z4 : BitVec 256 := 0
  z5 : BitVec 256 := 0
  z6 : BitVec 256 := 0
  z7 : BitVec 256 := 0
  z8 : BitVec 256 := 0
  z9 : BitVec 256 := 0
  z10 : BitVec 256 := 0
  z11 : BitVec 256 := 0
  z12 : BitVec 256 := 0
  z13 : BitVec 256 := 0
  z14 : BitVec 256 := 0
  z15 : BitVec 256 := 0
  deriving DecidableEq, Repr, Inhabited, BEq
/-- Z1-0 (D481): ZMM16-31, all 512 bits. No form read or wrote them in Z1-0; `vzeroupper` and `vzeroall` keep them. Since
Z1-2 (D483) the four EVEX moves read and write them (`X86/Evex.lean`). -/
structure ZmmExt where
  zx16 : BitVec 512 := 0
  zx17 : BitVec 512 := 0
  zx18 : BitVec 512 := 0
  zx19 : BitVec 512 := 0
  zx20 : BitVec 512 := 0
  zx21 : BitVec 512 := 0
  zx22 : BitVec 512 := 0
  zx23 : BitVec 512 := 0
  zx24 : BitVec 512 := 0
  zx25 : BitVec 512 := 0
  zx26 : BitVec 512 := 0
  zx27 : BitVec 512 := 0
  zx28 : BitVec 512 := 0
  zx29 : BitVec 512 := 0
  zx30 : BitVec 512 := 0
  zx31 : BitVec 512 := 0
  deriving DecidableEq, Repr, Inhabited, BEq

end X86
