/-
# X86.Zmm — the ZMM state beyond YMM, MAXVL = 512 (Z1-0, D481; a module of its own by D497)

THE STRUCTURES ONLY.  `ZmmHi` holds bits 511:256 of ZMM0-15 and `ZmmExt` all 512 bits
of ZMM16-31.  Both are fields of `Xmms` (`X86/Basic.lean`), so `Cpu` does not grow.

⭐ A MODULE OF ITS OWN BECAUSE NEW STATE IS PRICED AS A NEW UNIT (D341's rule, as for
`X86.YmmHi`).  Z1-0 first added these two structures to `X86.YmmHi`, and its K read that
unit 10.4 -> 31.8 ms on katmai: each 16-field structure with its derived instances costs
about what `YmmHi` does.  The budget was not widened; the cost moved here, a new unit
with its own registered ceiling (D497).

LANE. Personal lane, public sources only.  See CLAUDE.md.
-/

namespace X86

/-! ## ⭐⭐ Z1-0 (D481) — THE ZMM STATE, MAXVL = 512. `ZmmHi` holds bits 511:256 of ZMM0-15 and `ZmmExt` all 512 bits of
ZMM16-31 (registers only EVEX can name). Both are fields of `Xmms`, so `Cpu` does not grow (D341's shape for `YmmHi`).
The opmask k0-7 is not here: it is `Cpu.kmask` (Z2-0, D566, `X86/Opmask.lean`). *(Until Z2-0 this read "The opmask k0-7 is Z2's, not here".)* Every VEX write zeroes its register's `ZmmHi` (SDM Vol. 1 §14.1.2, VEX-encoded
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
