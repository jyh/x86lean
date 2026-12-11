/-
# X86.Evex — the EVEX register file and the EVEX write (Z1-2, D483)

`ZmmExt.get`/`set` (ZMM16-31, copies of `ZmmHi`'s), the EVEX.512 setter at registers 0-15 (`Xmms.setZmm512`), the
512-bit read `Cpu.getZmm`, THE EVEX WRITE `Cpu.setZmmEvex` (bits len−1:0 written, bits 511:len zeroed), and the
len/8-byte memory access `Cpu.readEvex`/`writeEvex` with its alignment test `alignedEvex`; and (Z3-C3, D525) the
256-bit halves of a 512-bit value, `zhalf`/`zhalves`, with their own lemmas.

⭐ AT REGISTERS 0-15 THE EVEX.128 AND EVEX.256 WRITES *ARE* THE VEX ONES: `setZmmEvex` calls `setXmmVex128` and
`setYmm` there, so the lane rule and the zeroing of 511:len are inherited by construction (`setZmmEvex_lo_l128`,
`setZmmEvex_lo_l256`), never restated.

⭐ A NEW MODULE, for `X86/Vex.lean`'s kernel-cost reason: new state access and its lemmas are priced as new units.

LANE. Personal lane, public sources only.  See CLAUDE.md.
-/
import X86.Vex
import X86.Syntax

namespace X86

namespace ZmmExt

/-- Z1-2 (D483): read ZMM(16 + r), all 512 bits. -/
def get (zs : ZmmExt) : XmmReg → BitVec 512
  | .x0 => zs.zx16  | .x1 => zs.zx17  | .x2 => zs.zx18  | .x3 => zs.zx19
  | .x4 => zs.zx20  | .x5 => zs.zx21  | .x6 => zs.zx22  | .x7 => zs.zx23
  | .x8 => zs.zx24  | .x9 => zs.zx25  | .x10 => zs.zx26 | .x11 => zs.zx27
  | .x12 => zs.zx28 | .x13 => zs.zx29 | .x14 => zs.zx30 | .x15 => zs.zx31

/-- Z1-2 (D483): write ZMM(16 + r), all 512 bits. -/
def set (zs : ZmmExt) : XmmReg → BitVec 512 → ZmmExt
  | .x0, v => { zs with zx16 := v }   | .x1, v => { zs with zx17 := v }
  | .x2, v => { zs with zx18 := v }   | .x3, v => { zs with zx19 := v }
  | .x4, v => { zs with zx20 := v }   | .x5, v => { zs with zx21 := v }
  | .x6, v => { zs with zx22 := v }   | .x7, v => { zs with zx23 := v }
  | .x8, v => { zs with zx24 := v }   | .x9, v => { zs with zx25 := v }
  | .x10, v => { zs with zx26 := v }  | .x11, v => { zs with zx27 := v }
  | .x12, v => { zs with zx28 := v }  | .x13, v => { zs with zx29 := v }
  | .x14, v => { zs with zx30 := v }  | .x15, v => { zs with zx31 := v }

end ZmmExt

/-- Z1-2 (D483): a `dqa` access is aligned when its address is a multiple of the length in bytes (16, 32 or 64): the
SDM's VMOVDQA32/64 rule as D483 §2.4 reads it, refereed by set AT's FAULT rows. `alignedVex` at three lengths. -/
def alignedEvex (len : EvexLen) (a : BitVec 64) : Bool :=
  (a &&& (match len with | .l128 => 0xF | .l256 => 0x1F | .l512 => 0x3F)) == 0

/-- ⭐ Z3-C3 (D525): half k (bits 256k+255:256k) of a 512-bit value, as `zlane` (X86/Semantics.lean) is a 128-bit lane;
`zhalf_zlane` (X86/Theorems.lean) proves a half IS its two lanes. -/
def zhalf (v : BitVec 512) (k : Nat) : BitVec 256 := v.extractLsb' (256 * k) 256

/-- ⭐ Z3-C3 (D525): a 512-bit value from its two halves, half 0 lowest (`zlanes`' shape). -/
def zhalves (f : Nat → BitVec 256) : BitVec 512 := f 1 ++ f 0

/-- Z3-C3 (D525): the half an EVEX.512 256-bit insert or extract selects: imm8[0], the bits above ignored. -/
def zhalfIdx (imm : BitVec 8) : Nat := imm.toNat % 2

/-- Z3-C3 (D525): a value IS its two halves. -/
theorem zhalves_zhalf (v : BitVec 512) : zhalves (zhalf v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [zhalves, zhalf, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> rename_i h
  · rw [decide_eq_true h, Bool.true_and]; congr 1; omega
  · rw [decide_eq_true (by omega : i - 256 < 256), Bool.true_and, (by omega : 256 * 1 + (i - 256) = i)]

/-- Z3-C3 (D525): half 0 of `zhalves f` is `f 0`. -/
theorem zhalf_zhalves_zero (f : Nat → BitVec 256) : zhalf (zhalves f) 0 = f 0 := by
  ext i hi
  simp only [zhalves, zhalf, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  simp [hi, BitVec.getLsbD_eq_getElem]

/-- Z3-C3 (D525): half 1 of `zhalves f` is `f 1`. -/
theorem zhalf_zhalves_one (f : Nat → BitVec 256) : zhalf (zhalves f) 1 = f 1 := by
  ext i hi
  simp only [zhalves, zhalf, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  simp [hi, BitVec.getLsbD_eq_getElem]

namespace Xmms

/-- Z1-2 (D483): THE EVEX.512 WRITE at registers 0-15: bits 127:0 into `xmm r`, 255:128 into `hi`, 511:256 into `zhi`.
Every bit of the register is written, so no field is preserved and none is zeroed. -/
def setZmm512 (xs : Xmms) (r : XmmReg) (v : BitVec 512) : Xmms :=
  { xs.set r (v.extractLsb' 0 128) with
    hi := xs.hi.set r (v.extractLsb' 128 128), zhi := xs.zhi.set r (v.extractLsb' 256 256) }

end Xmms

namespace Cpu

/-- Z1-2 (D483): read all 512 bits of a vector register 0-31. -/
def getZmm (s : Cpu) : ZReg → BitVec 512
  | .lo r => (s.xmm.zhi.get r ++ s.xmm.hi.get r) ++ s.xmm.get r
  | .hi r => s.xmm.zext.get r

/-- ⭐⭐⭐ Z1-2 (D483): THE EVEX WRITE. Bits len−1:0 of `r` become `v`'s and bits 511:len become ZERO (the SDM's EVEX
moves end in `DEST[MAXVL-1:VL] ← 0`). At registers 0-15 the 128 and 256 cases CALL the VEX setters. -/
def setZmmEvex (s : Cpu) (len : EvexLen) (r : ZReg) (v : BitVec 512) : Cpu :=
  match r, len with
  | .lo r, .l128 => s.setXmmVex128 r (v.extractLsb' 0 128)
  | .lo r, .l256 => s.setYmm r (v.extractLsb' 0 128) (v.extractLsb' 128 128)
  | .lo r, .l512 => { s with xmm := s.xmm.setZmm512 r v }
  | .hi r, .l128 => { s with xmm := { s.xmm with zext := s.xmm.zext.set r ((v.extractLsb' 0 128).setWidth 512) } }
  | .hi r, .l256 => { s with xmm := { s.xmm with zext := s.xmm.zext.set r ((v.extractLsb' 0 256).setWidth 512) } }
  | .hi r, .l512 => { s with xmm := { s.xmm with zext := s.xmm.zext.set r v } }

/-- Z1-2 (D483): the len/8 bytes at `a`, zero-extended to 512 bits (lane k from bytes 16k+15:16k, as `vexload256`). -/
def readEvex (s : Cpu) (len : EvexLen) (a : BitVec 64) : BitVec 512 :=
  match len with
  | .l128 => (s.readMem128 a).setWidth 512
  | .l256 => (s.readMem128 (a + 16) ++ s.readMem128 a).setWidth 512
  | .l512 => (s.readMem128 (a + 48) ++ s.readMem128 (a + 32)) ++ (s.readMem128 (a + 16) ++ s.readMem128 a)

/-- Z1-8 (D490 §2.1): VMOVDDUP's memory source at EVEX. Lane k's low quadword is the 8 bytes at `a + 16k`, for the len/128
lanes the operand has (EVEX.128's operand is m64); each lane's high quadword, and every lane above len, is zero, and
`EvexLane1.ddup` reads only the low quadword. `vexddupm256`'s reads, extended to four lanes. -/
def readDdupEvex (s : Cpu) (len : EvexLen) (a : BitVec 64) : BitVec 512 :=
  let q := fun (b : BitVec 64) => (s.readMem .q b).setWidth 128
  match len with
  | .l128 => (q a).setWidth 512
  | .l256 => (q (a + 16) ++ q a).setWidth 512
  | .l512 => (q (a + 48) ++ q (a + 32)) ++ (q (a + 16) ++ q a)

/-- Z1-2 (D483): write bits len−1:0 of `v` to the len/8 bytes at `a` (lane k to bytes 16k+15:16k). -/
def writeEvex (s : Cpu) (len : EvexLen) (a : BitVec 64) (v : BitVec 512) : Cpu :=
  match len with
  | .l128 => s.writeMem128 a (v.extractLsb' 0 128)
  | .l256 => (s.writeMem128 a (v.extractLsb' 0 128)).writeMem128 (a + 16) (v.extractLsb' 128 128)
  | .l512 => ((((s.writeMem128 a (v.extractLsb' 0 128)).writeMem128 (a + 16) (v.extractLsb' 128 128)).writeMem128
      (a + 32) (v.extractLsb' 256 128)).writeMem128 (a + 48) (v.extractLsb' 384 128))

/-- ⭐ D483 P4: at registers 0-15 the EVEX.128 write IS the VEX.128 one (`setXmmVex128`), by construction. -/
theorem setZmmEvex_lo_l128 (s : Cpu) (r : XmmReg) (v : BitVec 512) :
    s.setZmmEvex .l128 (.lo r) v = s.setXmmVex128 r (v.extractLsb' 0 128) := rfl

/-- ⭐ D483 P4: at registers 0-15 the EVEX.256 write IS the VEX.256 one (`setYmm`), by construction. -/
theorem setZmmEvex_lo_l256 (s : Cpu) (r : XmmReg) (v : BitVec 512) :
    s.setZmmEvex .l256 (.lo r) v = s.setYmm r (v.extractLsb' 0 128) (v.extractLsb' 128 128) := rfl

/-- ⭐ Z3-C4 (D522): the low 128 bits of a vector register 0-31, as the VEX.128 forms read an XMM register. At
registers 0-15 it IS `getXmm` by definition, so each C4 arm is its VEX twin by `rfl` (`X86/Theorems.lean`, the C4
reuse theorems); `getXmmZ_eq` proves it is the low 128 bits of `getZmm` at every register. -/
def getXmmZ (s : Cpu) : ZReg → BitVec 128
  | .lo r => s.getXmm r
  | .hi r => (s.xmm.zext.get r).setWidth 128

/-- ⭐ Z3-C4 (D522): THE EVEX.128 WRITE of a 128-bit value. At registers 0-15 it IS `setXmmVex128` by definition;
`setZmmEvex128_eq` proves it is `setZmmEvex .l128` of the value zero-extended, the one EVEX write rule (bits 127:0
written, 511:128 zeroed), at every register. -/
def setZmmEvex128 (s : Cpu) : ZReg → BitVec 128 → Cpu
  | .lo r, v => s.setXmmVex128 r v
  | .hi r, v => { s with xmm := { s.xmm with zext := s.xmm.zext.set r (v.setWidth 512) } }

/-- Z3-C4 (D522): a 128-bit value zero-extended to 512 bits and cut back is itself. -/
theorem setWidth512_extractLsb'_128 (v : BitVec 128) : (v.setWidth 512).extractLsb' 0 128 = v := by
  ext i hi; simp [hi]; omega

/-- Z3-C4 (D522): the low 128 bits of `getZmm`'s concatenation at registers 0-15 are the XMM part. -/
theorem append_setWidth_128 (a : BitVec 256) (b c : BitVec 128) : ((a ++ b) ++ c).setWidth 128 = c := by
  ext i hi; simp [hi]; rw [BitVec.getLsbD_append]; simp [hi, BitVec.getLsbD_eq_getElem]

/-- ⭐ Z3-C4 (D522): `getXmmZ` is the low 128 bits of `getZmm`, at every register 0-31. -/
theorem getXmmZ_eq (s : Cpu) (r : ZReg) : s.getXmmZ r = (s.getZmm r).setWidth 128 := by
  cases r with
  | lo r =>
    show s.xmm.get r = ((s.xmm.zhi.get r ++ s.xmm.hi.get r) ++ s.xmm.get r).setWidth 128
    exact (append_setWidth_128 _ _ _).symm
  | hi r => rfl

/-- ⭐ Z3-C4 (D522): `setZmmEvex128` is `setZmmEvex .l128` of the value zero-extended, at every register 0-31. -/
theorem setZmmEvex128_eq (s : Cpu) (r : ZReg) (v : BitVec 128) :
    s.setZmmEvex128 r v = s.setZmmEvex .l128 r (v.setWidth 512) := by
  cases r <;> simp only [setZmmEvex128, setZmmEvex, setWidth512_extractLsb'_128]

end Cpu

end X86
