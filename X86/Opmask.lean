/-
# X86.Opmask — the AVX-512 opmask registers k0-7 (Z2-0, D566)

THE STATE ONLY.  `KMasks` holds the eight 64-bit opmask registers (SDM Vol. 1 §15.1.3), `KReg` names them by their
encoding number, and `KMasks.get`/`set` read and write one.  `Cpu.kmask` (`X86/State.lean`) is the one field that holds
them.

⭐ A FIELD OF `Cpu`, NOT OF `Xmms` (D566 §3): the SDM keeps the opmask a separate XSAVE component (5) from ZMM_Hi256 (6)
and Hi16_ZMM (7), and `vzeroall` rebuilds `Xmms` whole, while VZEROALL leaves the opmask alone.

⭐ A MODULE OF ITS OWN BECAUSE NEW STATE IS PRICED AS A NEW UNIT (D341's rule; D497 is the measured case).

⛔ NO FORM READS OR WRITES `kmask` IN Z2-0, so by D27 it is a constant, and no record channel watches it.  The channel
joins at Z2-1 with the first form that writes k (`kmov*`), refereed by silicon: x86isa declares the state and
implements none of its 63 K-operand entries (D566 §2).

LANE. Personal lane, public sources only.  See CLAUDE.md.
-/

namespace X86

/-- Z2-0 (D566): the eight opmask registers, by their encoding number (the 3-bit `reg`, `rm`, `vvvv` or `aaa` field). -/
inductive KReg where
  | k0 | k1 | k2 | k3 | k4 | k5 | k6 | k7
  deriving DecidableEq, Repr, Inhabited, BEq

namespace KReg

/-- Z2-0 (D566): the encoding number. -/
def index : KReg → Fin 8
  | .k0 => 0 | .k1 => 1 | .k2 => 2 | .k3 => 3 | .k4 => 4 | .k5 => 5 | .k6 => 6 | .k7 => 7

end KReg

/-- Z2-0 (D566): the opmask registers k0-7, 64 bits each (SDM Vol. 1 §15.1.3).  0 at reset. -/
structure KMasks where
  k0 : BitVec 64 := 0
  k1 : BitVec 64 := 0
  k2 : BitVec 64 := 0
  k3 : BitVec 64 := 0
  k4 : BitVec 64 := 0
  k5 : BitVec 64 := 0
  k6 : BitVec 64 := 0
  k7 : BitVec 64 := 0
  deriving DecidableEq, Repr, Inhabited, BEq

namespace KMasks

/-- Z2-0 (D566): read one opmask register, all 64 bits. -/
def get (ks : KMasks) : KReg → BitVec 64
  | .k0 => ks.k0 | .k1 => ks.k1 | .k2 => ks.k2 | .k3 => ks.k3
  | .k4 => ks.k4 | .k5 => ks.k5 | .k6 => ks.k6 | .k7 => ks.k7

/-- Z2-0 (D566): write one opmask register, all 64 bits. -/
def set (ks : KMasks) : KReg → BitVec 64 → KMasks
  | .k0, v => { ks with k0 := v } | .k1, v => { ks with k1 := v }
  | .k2, v => { ks with k2 := v } | .k3, v => { ks with k3 := v }
  | .k4, v => { ks with k4 := v } | .k5, v => { ks with k5 := v }
  | .k6, v => { ks with k6 := v } | .k7, v => { ks with k7 := v }

/-- Z2-0 (D566): a write is read back. -/
theorem get_set_same (ks : KMasks) (k : KReg) (v : BitVec 64) : (ks.set k v).get k = v := by
  cases k <;> rfl

/-- Z2-0 (D566): a write to one register leaves every other register alone. -/
theorem get_set_other (ks : KMasks) (k j : KReg) (v : BitVec 64) (h : j ≠ k) : (ks.set k v).get j = ks.get j := by
  cases k <;> cases j <;> first | rfl | exact absurd rfl h

end KMasks

end X86
