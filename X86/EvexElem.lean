/-
# X86.EvexElem — Z4-0 (D555): the EVEX element-width table

ONE TABLE, TWO COLUMNS, OVER EVERY `EvexOp` ARM.  Unmasked and unbroadcast, the model never needed an EVEX form's
element width: `vmovdqa32` and `vmovdqa64` are one function (`EvexMovKind`'s note), and so are `vpxord` and `vpxorq`.
Two waves need it:
  * Z2's masking layer (AKV §2): bit j of the opmask selects destination element j, so the select is per element of
    the MASK width;
  * Z4-B's broadcast reader: `{1toN}` on a memory form reads ONE element of the BROADCAST width at the address and
    replicates it, N = len / width.
The two widths differ wherever source and destination elements differ: `vcvtdq2pd` masks quadwords and broadcasts a
dword, `vpackssdw` masks words and broadcasts a dword, `vpmultishiftqb` and `vgf2p8affineqb` mask bytes and
broadcast a quadword.  So the table carries both, and both waves read it from here (the price page's WRONG IF: "the
element-width table is not shared").

THE THIRD STATE IS A CONSTRUCTOR.  Several `EvexOp` arms are shared with VEX kinds the SDM never encoded at EVEX
(`psignb`, `phaddw`, the bitwise `pxor` spelling, a byte shift).  `noForm` says so: no width at all, rather than a
`none` that would read as "this form takes no mask".  `stepEvex` halts before such a row could be read.

THE GATE IS `scripts/check_evex_elem.py`: no catch-all arm here (Lean's exhaustiveness then refuses a new `EvexOp` arm
or kind with no row), every arm and every width-bearing kind present in `samples`, every EVEX-credited mnemonic
present, and the broadcast column against ACL2 x86isa's EVEX catalogue (each entry's SDM exception class, whose `.NB`
says "no broadcast", and its EVEX.W).

SOURCES.  Each row is the SDM's (Vol. 2A-2D), the instruction's EVEX opcode/instruction column: `{k1}` present or
absent, and `m32bcst`/`m64bcst` present or absent.  Embedded broadcast is m32bcst or m64bcst only (AVX512-FP16's
m16bcst is not modelled), so a byte or word element never broadcasts.

LANE. Personal lane, public sources only.  See CLAUDE.md.
-/
import X86.Syntax

namespace X86

/-- ⭐ Z4-0 (D555): an EVEX form's element widths, in bits. -/
inductive EvexElem where
  /-- The SDM's EVEX form.  `mask`: the opmask's granularity (bit j selects destination element j); `none` when the
  form takes no `{k}`.  `bcast`: the element `{1toN}` reads at the memory operand; `none` when the SDM's operand has no
  m32bcst or m64bcst (EVEX.b on the memory form is then not a broadcast). -/
  | form (mask bcast : Option Nat)
  /-- No EVEX encoding exists for this kind: the arm is shared with a VEX kind the SDM never encoded at EVEX. -/
  | noForm
  deriving DecidableEq, Repr, Inhabited, BEq

namespace EvexElem

/-- A full vector with broadcast: masked and broadcast at the element width (`zmm3/m512/m32bcst`). -/
def fv (w : Nat) : EvexElem := .form (some w) (some w)

/-- Masked at `w`, no broadcast (`zmm2/m512`, `ymm2/m256`, `m128`, …). -/
def nb (w : Nat) : EvexElem := .form (some w) none

/-- No `{k}` and no broadcast (`vpsadbw`, `vpslldq`, `vpclmulqdq`, `vmovd`, `vpextrb`, …). -/
def plain : EvexElem := .form none none

/-- The opmask width, or `none` (no `{k}`, or no form). -/
def mask : EvexElem → Option Nat
  | .form m _ => m
  | .noForm => none

/-- The broadcast width, or `none` (no broadcast, or no form). -/
def bcast : EvexElem → Option Nat
  | .form _ b => b
  | .noForm => none

/-- The shifts by an imm8 (`vpsrld zmm1{k1}{z}, zmm2/m512/m32bcst, imm8`): dword and qword broadcast, word does not, and
there is no byte shift (`vshiftEncodable`'s row). -/
def shiftImm : VShiftW → EvexElem
  | .w8 => .noForm
  | .w16 => nb 16
  | .w32 => fv 32
  | .w64 => fv 64

/-- The shifts by an XMM count (`vpsrld zmm1{k1}{z}, zmm2, xmm3/m128`): the memory operand is the count, never
broadcast. -/
def shiftCnt : VShiftW → EvexElem
  | .w8 => .noForm
  | .w16 => nb 16
  | .w32 => nb 32
  | .w64 => nb 64

/-- The broadcasts from a register or from memory (`vpbroadcastb zmm1{k1}{z}, xmm2/m8`, `vbroadcastss zmm1{k1}{z},
xmm2/m32`; from a GPR `vpbroadcastd zmm1{k1}{z}, r32`): masked at the element; the operand is ONE element already, so
EVEX.b is not a broadcast.  The FP spellings exist for a dword and a qword only (`bcastEncodable`). -/
def bcastReg : Bool → Size → EvexElem
  | false, .b => nb 8
  | false, .w => nb 16
  | false, .d => nb 32
  | false, .q => nb 64
  | true, .d => nb 32
  | true, .q => nb 64
  | true, .b => .noForm
  | true, .w => .noForm

end EvexElem

/-- ⭐ Z4-0 (D555): the EVEX element widths of each `VBinKind`, by the SDM's EVEX row of its `v`-spelling. -/
def VBinKind.evexElem : VBinKind → EvexElem
  -- Byte elements (`vpaddb zmm1{k1}{z}, zmm2, zmm3/m512`): no m8bcst.  `vpunpcklbw` interleaves bytes, and the two
  -- packs to bytes write bytes.
  | .addb | .subb | .addsb | .subsb | .addusb | .subusb | .minub | .maxub | .maxsb | .avgb | .shufb
  | .unpcklb | .unpckhb | .packsswb | .packuswb | .cmpeqb | .cmpgtb => .nb 8
  -- Word elements: no m16bcst.  `vpmaddubsw` writes words.
  | .addw | .subw | .addsw | .subsw | .addusw | .subusw | .minsw | .maxsw | .minuw | .maxuw | .avgw
  | .mullw | .mulhw | .mulhuw | .mulhrsw | .maddubsw | .unpcklw | .unpckhw | .cmpeqw | .cmpgtw => .nb 16
  -- Words written from dword sources: masked at 16, broadcast at 32 (`vpackssdw zmm1{k1}{z}, zmm2, zmm3/m512/m32bcst`).
  | .packssdw | .packusdw => .form (some 16) (some 32)
  -- Dwords written from word sources: no broadcast (`vpmaddwd zmm1{k1}{z}, zmm2, zmm3/m512`).
  | .maddwd => .nb 32
  -- Dword elements, m32bcst.
  | .addd | .subd | .mulld | .minsd | .maxsd | .minud | .maxud | .unpckld | .unpckhd | .cmpeqd | .cmpgtd
  | .andps | .orps | .xorps | .andnps | .minps | .maxps | .unpcklps | .unpckhps | .permilps => .fv 32
  -- Qword elements, m64bcst (`vpmuludq` and `vpmuldq` write qwords from the even dwords and broadcast a qword).
  | .addq | .subq | .unpcklq | .unpckhq | .cmpeqq | .cmpgtq | .muludq | .muldq
  | .andpd | .orpd | .xorpd | .andnpd | .minpd | .maxpd | .unpcklpd | .unpckhpd => .fv 64
  -- `vpsadbw zmm1, zmm2, zmm3/m512`: no `{k}`, no broadcast.
  | .sadbw => .plain
  -- No EVEX encoding: EVEX's bitwise spellings carry an element suffix (`EvexLogicKind`), and the SDM gives `psign*`
  -- and `phadd*` no EVEX row.
  | .xor | .and | .or | .andn | .signb | .signw | .signd | .haddw | .haddd | .haddsw => .noForm

/-- ⭐ Z4-0 (D555): `vmovdqa32 zmm1{k1}{z}, zmm2/m512` and its kin, masked at the suffix; a move never broadcasts.
Z2-5b (D578): `vmovdqu8` and `vmovdqu16` at 8 and 16, where the two kinds differ from `vmovdqu32` (they do nowhere else).
`vmovntdq m512, zmm1` takes no `{k}`. -/
def EvexMovKind.evexElem : EvexMovKind → EvexElem
  | .dqa32 | .dqu32 | .aps | .ups => .nb 32
  | .dqa64 | .dqu64 => .nb 64
  | .dqu8 => .nb 8
  | .dqu16 => .nb 16
  | .ntdq => .plain

/-- ⭐ Z4-0 (D555): `vpxord zmm1{k1}{z}, zmm2, zmm3/m512/m32bcst`; the `q` spellings at 64. -/
def EvexLogicKind.evexElem : EvexLogicKind → EvexElem
  | .xord | .ord | .andd | .andnd => .fv 32
  | .xorq | .orq | .andq | .andnq => .fv 64

/-- ⭐ Z4-0 (D555): `vpshufd` broadcasts a dword; `vpshuflw`/`vpshufhw` (words), `vmovshdup`/`vmovsldup` and `vmovddup`
(`zmm2/m512`) do not; `vpabsd` does, `vpabsb`/`vpabsw` do not. -/
def EvexLane1.evexElem : EvexLane1 → EvexElem
  | .shuf .d _ => .fv 32
  | .shuf .lw _ | .shuf .hw _ => .nb 16
  | .shuf .shdup _ | .shuf .sldup _ => .nb 32
  | .ddup => .nb 64
  | .abs .b => .nb 8
  | .abs .w => .nb 16
  | .abs .d => .fv 32

/-- ⭐ Z4-0 (D555): `vshufps`/`vshufpd` broadcast at their element; `vpalignr` masks bytes and does not broadcast;
`vpclmulqdq zmm1, zmm2, zmm3/m512, imm8` takes no `{k}`. -/
def EvexLane2.evexElem : EvexLane2 → EvexElem
  | .shufp .ps => .fv 32
  | .shufp .pd => .fv 64
  | .alignr => .nb 8
  | .clmul => .plain

/-- ⭐ Z4-0 (D555): `vcvtdq2ps`, `vcvtps2dq`, `vcvttps2dq` are dword to dword; `vcvtdq2pd` and `vcvtps2pd` write qwords
from a dword source (`ymm2/m256/m32bcst`); `vcvttpd2dq` and `vcvtpd2ps` write dwords from a qword source
(`zmm2/m512/m64bcst`). -/
def CvtKind.evexElem : CvtKind → EvexElem
  | .dq2ps | .ps2dq | .tps2dq => .fv 32
  | .dq2pd | .ps2pd => .form (some 64) (some 32)
  | .tpd2dq | .pd2ps => .form (some 32) (some 64)

/-- ⭐ Z4-0 (D555): the 128-bit block moves (`vinsertf32x4`, `vinserti64x2 zmm1{k1}{z}, zmm2, xmm3/m128, imm8`, …) mask at
the spelling's element and never broadcast (the operand is a block). -/
def EvexBlk128.evexElem : EvexBlk128 → EvexElem
  | .f32x4 => .nb 32
  | .i64x2 | .f64x2 => .nb 64

/-- ⭐ Z4-0 (D555): the 256-bit half moves, as `EvexBlk128`'s. -/
def EvexBlk256.evexElem : EvexBlk256 → EvexElem
  | .i32x8 | .f32x8 => .nb 32
  | .i64x4 | .f64x4 => .nb 64

/-- ⭐ Z4-0 (D555): the block shuffles broadcast at their element (`vshuff32x4 zmm1{k1}{z}, zmm2, zmm3/m512/m32bcst,
imm8`). -/
def EvexShuf128.evexElem : EvexShuf128 → EvexElem
  | .i32x4 | .f32x4 => .fv 32
  | .i64x2 | .f64x2 => .fv 64

/-- ⭐ Z4-0 (D555): `vpermi2b`/`vpermt2w` (bytes, words) do not broadcast; the dword and qword spellings do. -/
def EvexPerm2.evexElem : EvexPerm2 → EvexElem
  | .b => .nb 8
  | .w => .nb 16
  | .d | .ps => .fv 32
  | .q | .pd => .fv 64

/-- ⭐ Z4-0 (D555): `vpternlogd`/`vpternlogq`, m32bcst/m64bcst. -/
def EvexTernKind.evexElem : EvexTernKind → EvexElem
  | .d => .fv 32
  | .q => .fv 64

/-- ⭐ Z4-0 (D555): `vpshldw` (words) does not broadcast; `vpshldd`/`vpshldq` do. -/
def EvexShd.evexElem : EvexShd → EvexElem
  | .w => .nb 16
  | .d => .fv 32
  | .q => .fv 64

/-- ⭐⭐ Z4-0 (D555): THE TABLE.  Every arm, no catch-all: a new arm or a new kind is a build error here until it has a
row (`scripts/check_evex_elem.py` refuses a catch-all in this file).  Widths the model's kinds already carry are read
from them (`EvexPermV.width`, `PmovKind.toBits`, `EvexDown.narrow`, `EvexPermBW.width`, `EvexRot.width`), never
retyped. -/
def EvexOp.elem : EvexOp → EvexElem
  | .mov k .. | .load k .. | .store k .. => k.evexElem
  | .logic k .. | .logicm k .. => k.evexElem
  -- `vinserti32x4 zmm1{k1}{z}, zmm2, xmm3/m128, imm8`, `vextracti32x4 xmm1/m128{k1}{z}, zmm2, imm8`,
  -- `vbroadcasti32x4 zmm1{k1}{z}, m128`.
  | .ins32x4 .. | .ins32x4m .. | .ext32x4 .. | .ext32x4m .. | .bcast32x4 .. => .nb 32
  | .bin k .. | .binm k .. => k.evexElem
  | .shifti _ w .. | .shiftim _ w .. => EvexElem.shiftImm w
  | .shiftx _ w .. | .shiftxm _ w .. => EvexElem.shiftCnt w
  -- `vpsllvd zmm1{k1}{z}, zmm2, zmm3/m512/m32bcst` (the arm spells the dword forms only).
  | .shiftv .. => .fv 32
  -- `vpslldq zmm1, zmm2/m512, imm8`: no `{k}`.
  | .shiftdq .. | .shiftdqm .. => .plain
  | .bcast fp sz .. | .bcastm fp sz .. => EvexElem.bcastReg fp sz
  | .bcastg sz .. => EvexElem.bcastReg false sz
  | .lane1 k .. | .lane1m k .. => k.evexElem
  | .lane2 k .. | .lane2m k .. => k.evexElem
  -- `vpermq zmm1{k1}{z}, zmm2/m512/m64bcst, imm8` (and `vpermpd`).
  | .permi .. | .permim .. => .fv 64
  | .permv k .. | .permvm k .. => .fv k.width
  -- `vpmovzxbw zmm1{k1}{z}, ymm2/m256`: masked at the WIDE element, never broadcast.
  | .pmovx _ k .. | .pmovxm _ k .. => .nb k.toBits
  | .parith _ dbl .. | .parithm _ dbl .. => .fv (if dbl then 64 else 32)
  | .fma _ _ dbl .. | .fmam _ _ dbl .. => .fv (if dbl then 64 else 32)
  | .cvtpk k .. | .cvtpkm k .. => k.evexElem
  -- `vmovd xmm1, r32/m32`, `vmovlps xmm2, xmm1, m64`, `vpextrb r32/m8, xmm2, imm8`, `vpinsrb xmm1, xmm2, r32/m8, imm8`:
  -- no `{k}`.
  | .movg .. | .movgld .. | .movgst .. | .loadq .. | .storeq .. | .extr .. | .insr .. => .plain
  | .ins128 sp .. | .ins128m sp .. | .ext128 sp .. | .ext128m sp .. | .bcast128 sp .. => sp.evexElem
  | .ins256 sp .. | .ins256m sp .. | .ext256 sp .. | .ext256m sp .. | .bcast256 sp .. => sp.evexElem
  | .shuf128 sp .. | .shuf128m sp .. => sp.evexElem
  -- `vpdpwssd zmm1{k1}{z}, zmm2, zmm3/m512/m32bcst` (and `vpdpbusd`): the accumulator's dwords.
  | .dp .. | .dpm .. => .fv 32
  | .permbw k .. | .permbwm k .. => .nb k.width
  | .perm2 k .. | .perm2m k .. => k.evexElem
  | .ternlog k .. | .ternlogm k .. => k.evexElem
  | .shd k .. | .shdm k .. => k.evexElem
  -- `vpmovdb xmm1/m128{k1}{z}, zmm2`: masked at the NARROW element.
  | .pmovdn k .. | .pmovdnm k .. => .nb k.narrow
  -- `vpsllvw zmm1{k1}{z}, zmm2, zmm3/m512`.
  | .shiftvw .. => .nb 16
  | .prot k .. | .protm k .. => .fv k.width
  | .mullq .. | .mullqm .. => .fv 64
  -- `vpmultishiftqb` and `vgf2p8affineqb zmm1{k1}{z}, zmm2, zmm3/m512/m64bcst(, imm8)`: bytes written, a qword
  -- broadcast.
  | .mshift .. | .mshiftm .. | .gfaff .. | .gfaffm .. => .form (some 8) (some 64)
  -- `vpconflictd`, `vplzcntd zmm1{k1}{z}, zmm2/m512/m32bcst`.
  | .pconflict .. | .pconflictm .. | .plzcnt .. | .plzcntm .. => .fv 32
  -- `valignq zmm1{k1}{z}, zmm2, zmm3/m512/m64bcst, imm8`.
  | .palignq .. | .palignqm .. => .fv 64
  -- `vrndscalepd zmm1{k1}{z}, zmm2/m512/m64bcst{sae}, imm8`.
  | .prndscale .. | .prndscalem .. => .fv 64
  -- `vrndscaleps zmm1{k1}{z}, zmm2/m512/m32bcst{sae}, imm8`.
  | .prndscaleps .. | .prndscalepsm .. => .fv 32
  -- `vreduceps zmm1{k1}{z}, zmm2/m512/m32bcst{sae}, imm8`, `vrangeps zmm1{k1}{z}, zmm2, zmm3/m512/m32bcst{sae}, imm8` (m64bcst for `pd`).
  | .preduce dbl .. | .preducem dbl .. | .prange dbl .. | .prangem dbl .. => .fv (if dbl then 64 else 32)
  -- `vscalefps zmm1{k1}{z}, zmm2, zmm3/m512/m32bcst{er}` (m64bcst for `pd`).
  | .pscalef dbl .. | .pscalefm dbl .. => .fv (if dbl then 64 else 32)
  -- `vgetexpps zmm1{k1}{z}, zmm2/m512/m32bcst{sae}` (m64bcst for `pd`).
  | .pgetexp dbl .. | .pgetexpm dbl .. => .fv (if dbl then 64 else 32)
  -- `vminps zmm1{k1}{z}, zmm2, zmm3/m512/m32bcst{sae}`, `vgetmantps zmm1{k1}{z}, zmm2/m512/m32bcst{sae}, imm8` (m64bcst for `pd`).
  | .pminmax _ dbl .. | .pminmaxm _ dbl .. | .pgetmant dbl .. | .pgetmantm dbl .. => .fv (if dbl then 64 else 32)
  -- `vrcp14ps`/`vrsqrt14pd zmm1{k1}{z}, zmm2/m512/m32bcst` (m64bcst for `pd`).
  | .pbound14 _ dbl .. => .fv (if dbl then 64 else 32)
  -- `vpgatherdq zmm1{k1}, vm32y`, `vpscatterdd vm32z{k1}, zmm1`: bit j selects data element j; no broadcast, no `{z}`.
  | .gather _ _ dataQ .. | .scatter _ _ dataQ .. => .nb (if dataQ then 64 else 32)

namespace EvexElem

/-! ## The samples: one `EvexOp` per (arm, width-bearing kind, Bool), for the gate's emitter.

The registers, the address, the length and the imm8 are fixed: no row reads them.  `scripts/check_evex_elem.py`
checks that every `EvexOp` constructor and every constructor of each width-bearing kind occurs here (derived from
`X86/Syntax.lean`, never a hand list), so a list below that misses a kind is a red there, not a silent gap. -/

def vbinKinds : List VBinKind :=
  [.addb, .addw, .addd, .addq, .subb, .subw, .subd, .subq, .xor, .and, .or,
   .unpcklb, .unpcklw, .unpckld, .unpcklq, .unpckhb, .unpckhw, .unpckhd, .unpckhq,
   .unpcklps, .unpckhps, .unpcklpd, .unpckhpd, .cmpeqb, .cmpeqw, .cmpeqd, .cmpgtb, .cmpgtw, .cmpgtd,
   .packuswb, .andn, .andnps, .andnpd, .andps, .andpd, .orps, .orpd, .xorps, .xorpd,
   .minps, .maxps, .minpd, .maxpd, .maddwd, .maddubsw, .mullw, .mulhrsw, .muludq,
   .addsw, .subusw, .subusb, .maxsw, .sadbw, .packssdw, .minsw, .mulhw, .mulhuw, .avgb, .mulld,
   .subsw, .avgw, .muldq, .packsswb, .addusb, .addusw, .addsb, .subsb,
   .minub, .maxub, .minuw, .maxuw, .minsd, .maxsd, .minud, .maxud, .signb, .signw, .signd,
   .haddw, .haddd, .haddsw, .cmpgtq, .maxsb, .cmpeqq, .shufb, .permilps, .packusdw]

def shiftOps : List VShiftOp := [.sll, .srl, .sra]
def shiftWs : List VShiftW := [.w8, .w16, .w32, .w64]
def sizes : List Size := [.b, .w, .d, .q]
def bools : List Bool := [false, true]
def logicKinds : List EvexLogicKind := [.xord, .xorq, .ord, .orq, .andd, .andq, .andnd, .andnq]
def lane1Kinds : List EvexLane1 :=
  [.shuf .d 0, .shuf .lw 0, .shuf .hw 0, .shuf .shdup 0, .shuf .sldup 0, .ddup, .abs .b, .abs .w, .abs .d]
def lane2Kinds : List EvexLane2 := [.shufp .ps, .shufp .pd, .alignr, .clmul]
def permVKinds : List EvexPermV := [.d, .ps, .q, .pd]
def pmovKinds : List PmovKind := [.bw, .bd, .bq, .wd, .wq, .dq]
def arithOps : List VArithOp := [.add, .mul, .sub, .div]
def fmaKinds : List FmaKind := [.madd, .msub, .nmadd, .nmsub, .maddsub, .msubadd]
def fmaOrds : List FmaOrd := [.o132, .o213, .o231]
def cvtKinds : List CvtKind := [.dq2ps, .ps2dq, .tps2dq, .dq2pd, .tpd2dq, .ps2pd, .pd2ps]

def samples : List EvexOp :=
  let z : ZReg := .lo .x0
  let e : Ea := {}
  let L : EvexLen := .l512
  let i : BitVec 8 := 0
  (EvexMovKind.all.flatMap fun k => [EvexOp.mov k L z z, .load k L z e, .store k L e z]) ++
  (logicKinds.flatMap fun k => [EvexOp.logic k L z z z, .logicm k L z z e]) ++
  [EvexOp.ins32x4 L z z z i, .ins32x4m L z z e i, .ext32x4 L z z i, .ext32x4m L e z i, .bcast32x4 L z e] ++
  (vbinKinds.flatMap fun k => [EvexOp.bin k L z z z, .binm k L z z e]) ++
  (shiftOps.flatMap fun op => shiftWs.flatMap fun w =>
    [EvexOp.shifti op w L z z i, .shiftim op w L z e i, .shiftx op w L z z z, .shiftxm op w L z z e]) ++
  (shiftOps.map fun op => EvexOp.shiftv op L z z z) ++
  (bools.flatMap fun left => [EvexOp.shiftdq left L z z i, .shiftdqm left L z e i]) ++
  (bools.flatMap fun fp => sizes.flatMap fun sz => [EvexOp.bcast fp sz L z z, .bcastm fp sz L z e]) ++
  (sizes.map fun sz => EvexOp.bcastg sz L z .rax) ++
  (lane1Kinds.flatMap fun k => [EvexOp.lane1 k L z z, .lane1m k L z e]) ++
  (lane2Kinds.flatMap fun k => [EvexOp.lane2 k L z z z i, .lane2m k L z z e i]) ++
  (bools.flatMap fun fp => [EvexOp.permi fp L z z i, .permim fp L z e i]) ++
  (permVKinds.flatMap fun k => [EvexOp.permv k L z z z, .permvm k L z z e]) ++
  (bools.flatMap fun sx => pmovKinds.flatMap fun k => [EvexOp.pmovx sx k L z z, .pmovxm sx k L z e]) ++
  (arithOps.flatMap fun op => bools.flatMap fun dbl => [EvexOp.parith op dbl L z z z, .parithm op dbl L z z e]) ++
  (fmaKinds.flatMap fun k => fmaOrds.flatMap fun o => bools.flatMap fun dbl =>
    [EvexOp.fma k o dbl L z z z, .fmam k o dbl L z z e]) ++
  (cvtKinds.flatMap fun k => [EvexOp.cvtpk k L z z, .cvtpkm k L z e]) ++
  (bools.flatMap fun t => sizes.map fun sz => EvexOp.movg t sz z .rax) ++
  (sizes.flatMap fun sz => [EvexOp.movgld sz z e, .movgst sz e z]) ++
  (VHalf.all.flatMap fun h => VQuadKind.all.flatMap fun k => [EvexOp.loadq h k z z e, .storeq h k e z]) ++
  (bools.flatMap fun ps => sizes.map fun sz => EvexOp.extr ps sz (.mem e) z i) ++
  (sizes.map fun sz => EvexOp.insr sz z z (.mem e) i) ++
  (EvexBlk128.all.flatMap fun sp =>
    [EvexOp.ins128 sp L z z z i, .ins128m sp L z z e i, .ext128 sp L z z i, .ext128m sp L e z i, .bcast128 sp L z e]) ++
  (EvexBlk256.all.flatMap fun sp =>
    [EvexOp.ins256 sp z z z i, .ins256m sp z z e i, .ext256 sp z z i, .ext256m sp e z i, .bcast256 sp z e]) ++
  (EvexShuf128.all.flatMap fun sp => [EvexOp.shuf128 sp L z z z i, .shuf128m sp L z z e i]) ++
  (EvexDpKind.all.flatMap fun k => [EvexOp.dp k L z z z, .dpm k L z z e]) ++
  (EvexPermBW.all.flatMap fun k => [EvexOp.permbw k L z z z, .permbwm k L z z e]) ++
  (EvexPerm2.all.flatMap fun k => bools.flatMap fun t2 => [EvexOp.perm2 k t2 L z z z, .perm2m k t2 L z z e]) ++
  (EvexTernKind.all.flatMap fun k => [EvexOp.ternlog k L z z z i, .ternlogm k L z z e i]) ++
  (EvexShd.all.flatMap fun k => bools.flatMap fun left => [EvexOp.shd k left L z z z i, .shdm k left L z z e i]) ++
  (EvexDown.all.flatMap fun k => EvexSat.all.flatMap fun sat => [EvexOp.pmovdn k sat L z z, .pmovdnm k sat L e z]) ++
  (shiftOps.map fun op => EvexOp.shiftvw op L z z z) ++
  (EvexRot.all.flatMap fun k => bools.flatMap fun left => [EvexOp.prot k left L z z i, .protm k left L z e i]) ++
  [EvexOp.mullq L z z z, .mullqm L z z e, .mshift L z z z, .mshiftm L z z e, .gfaff L z z z i, .gfaffm L z z e i,
   .pconflict L z z, .pconflictm L z e, .plzcnt L z z, .plzcntm L z e, .palignq L z z z i, .palignqm L z z e i,
   .prndscale L z z i, .prndscalem L z e i, .prndscaleps L z z i, .prndscalepsm L z e i] ++
  (bools.flatMap fun dbl => [EvexOp.preduce dbl L z z i, .preducem dbl L z e i, .prange dbl L z z z 0, .prangem dbl L z z e 0,
    .pscalef dbl L z z z, .pscalefm dbl L z z e]) ++
  (bools.flatMap fun dbl => [EvexOp.pgetexp dbl L z z, .pgetexpm dbl L z e]) ++
  (bools.flatMap fun mx => bools.flatMap fun dbl => [EvexOp.pminmax mx dbl L z z z, .pminmaxm mx dbl L z z e]) ++
  (bools.flatMap fun dbl => [EvexOp.pgetmant dbl L z z 0, .pgetmantm dbl L z e 0]) ++
  (bools.flatMap fun rsq => bools.map fun dbl => EvexOp.pbound14 rsq dbl L z z) ++
  (bools.flatMap fun fp => bools.flatMap fun iq => bools.flatMap fun dq =>
    [EvexOp.gather fp iq dq L z { base := .rax, index := z }, .scatter fp iq dq L { base := .rax, index := z } z])

/-- One emitted row: `mnemonic TAB mask TAB bcast TAB repr`, `-` for `none`, and `noForm` in both width columns for a
kind with no EVEX form. -/
def row (op : EvexOp) : String :=
  let show? : Option Nat → String := fun | some n => toString n | none => "-"
  let (m, b) := match op.elem with
    | .form m b => (show? m, show? b)
    | .noForm => ("noForm", "noForm")
  -- `reprStr` wraps at 120 columns; one line a sample, or a parser reads half a repr as a row.
  s!"{op.mnemonic}\t{m}\t{b}\t{(repr op).pretty 100000}"

end EvexElem

/-- ⭐⭐ Z2-3a (D571): THE DESTINATION REGISTER AND THE LENGTH IT IS WRITTEN AT, read off each arm's write in `stepEvex`
(`setZmmEvex <len> dst` or `setZmmEvex128 dst`). The masking layer selects over exactly this register at exactly this
length, so the length is the WRITE's, not the arm's `len`: the extracts write 128 or 256 bits, the 256-bit inserts and
broadcast write 512. `none`: the form writes memory or a GPR, or its destination's length is not an EVEX length (the
narrowing moves write len/2, len/4 or len/8 bits). A masked `.store` is `stepEvexMask`'s own branch (Z2-3b, D579), and so are
`.gather` and `.scatter` (Z2-7, D581), whose `stepEvex` arm writes nothing because it halts. NO
catch-all: a new arm with no row is refused by Lean's exhaustiveness, and `scripts/check_evex_mask.py` reads each row
against the arm's write in `stepEvex`. -/
def EvexOp.dstZ? : EvexOp → Option (EvexLen × ZReg)
  | .mov _ len dst _ | .load _ len dst _ => some (len, dst)
  | .store .. => none
  | .logic _ len dst _ _ | .logicm _ len dst _ _ => some (len, dst)
  | .ins32x4 len dst _ _ _ | .ins32x4m len dst _ _ _ => some (len, dst)
  | .ext32x4 _ dst _ _ => some (.l128, dst)
  | .ext32x4m .. => none
  | .bcast32x4 len dst _ => some (len, dst)
  | .bin _ len dst _ _ | .binm _ len dst _ _ => some (len, dst)
  | .shifti _ _ len dst _ _ | .shiftim _ _ len dst _ _ => some (len, dst)
  | .shiftx _ _ len dst _ _ | .shiftxm _ _ len dst _ _ => some (len, dst)
  | .shiftv _ len dst _ _ => some (len, dst)
  | .shiftdq _ len dst _ _ | .shiftdqm _ len dst _ _ => some (len, dst)
  | .bcast _ _ len dst _ | .bcastm _ _ len dst _ | .bcastg _ len dst _ => some (len, dst)
  | .lane1 _ len dst _ | .lane1m _ len dst _ => some (len, dst)
  | .lane2 _ len dst _ _ _ | .lane2m _ len dst _ _ _ => some (len, dst)
  | .permi _ len dst _ _ | .permim _ len dst _ _ => some (len, dst)
  | .permv _ len dst _ _ | .permvm _ len dst _ _ => some (len, dst)
  | .pmovx _ _ len dst _ | .pmovxm _ _ len dst _ => some (len, dst)
  | .parith _ _ len dst _ _ | .parithm _ _ len dst _ _ => some (len, dst)
  | .fma _ _ _ len dst _ _ | .fmam _ _ _ len dst _ _ => some (len, dst)
  | .cvtpk _ len dst _ | .cvtpkm _ len dst _ => some (len, dst)
  | .movg .. | .movgst .. | .storeq .. | .extr .. => none
  | .movgld _ dst _ | .loadq _ _ dst _ _ | .insr _ dst _ _ _ => some (.l128, dst)
  | .ins128 _ len dst _ _ _ | .ins128m _ len dst _ _ _ => some (len, dst)
  | .ext128 _ _ dst _ _ => some (.l128, dst)
  | .ext128m .. => none
  | .bcast128 _ len dst _ => some (len, dst)
  | .ins256 _ dst _ _ _ | .ins256m _ dst _ _ _ | .bcast256 _ dst _ => some (.l512, dst)
  | .ext256 _ dst _ _ => some (.l256, dst)
  | .ext256m .. => none
  | .shuf128 _ len dst _ _ _ | .shuf128m _ len dst _ _ _ => some (len, dst)
  | .dp _ len dst _ _ | .dpm _ len dst _ _ => some (len, dst)
  | .permbw _ len dst _ _ | .permbwm _ len dst _ _ => some (len, dst)
  | .perm2 _ _ len dst _ _ | .perm2m _ _ len dst _ _ => some (len, dst)
  | .ternlog _ len dst _ _ _ | .ternlogm _ len dst _ _ _ => some (len, dst)
  | .shd _ _ len dst _ _ _ | .shdm _ _ len dst _ _ _ => some (len, dst)
  | .pmovdn .. | .pmovdnm .. => none
  | .shiftvw _ len dst _ _ => some (len, dst)
  | .prot _ _ len dst _ _ | .protm _ _ len dst _ _ => some (len, dst)
  | .mullq len dst _ _ | .mullqm len dst _ _ => some (len, dst)
  | .mshift len dst _ _ | .mshiftm len dst _ _ => some (len, dst)
  | .gfaff len dst _ _ _ | .gfaffm len dst _ _ _ => some (len, dst)
  | .pconflict len dst _ | .pconflictm len dst _ => some (len, dst)
  | .plzcnt len dst _ | .plzcntm len dst _ => some (len, dst)
  | .palignq len dst _ _ _ | .palignqm len dst _ _ _ => some (len, dst)
  | .prndscale len dst _ _ | .prndscalem len dst _ _ => some (len, dst)
  | .prndscaleps len dst _ _ | .prndscalepsm len dst _ _ => some (len, dst)
  | .preduce _ len dst _ _ | .preducem _ len dst _ _ => some (len, dst)
  | .prange _ len dst _ _ _ | .prangem _ len dst _ _ _ => some (len, dst)
  | .pscalef _ len dst _ _ | .pscalefm _ len dst _ _ => some (len, dst)
  | .pgetexp _ len dst _ | .pgetexpm _ len dst _ => some (len, dst)
  | .pminmax _ _ len dst _ _ | .pminmaxm _ _ len dst _ _ => some (len, dst)
  | .pgetmant _ len dst _ _ | .pgetmantm _ len dst _ _ => some (len, dst)
  | .pbound14 _ _ len dst _ => some (len, dst)
  | .gather .. | .scatter .. => none

/-- ⭐⭐ Z2-3a (D571): the arms that enter `withSimd` (MXCSR: an exception can be raised or a sticky flag set). A select
after the step cannot mask such a form: a masked-off element must raise nothing and set no flag, and `withSimd` has
judged every element before the select runs. So `stepEvexMask` refuses them, named (Z2-3c), but for add, subtract and multiply (Z2-13, D594: their
sources' masked-off elements are zeroed before the lanes run). NO catch-all;
`scripts/check_evex_mask.py` reads every `withSimd` call in `stepEvex` as lying inside an arm marked here. -/
def EvexOp.mxcsr : EvexOp → Bool
  | .parith .. | .parithm .. | .fma .. | .fmam .. | .cvtpk .. | .cvtpkm .. => true
  | .prndscale .. | .prndscalem .. | .pbound14 .. | .pgetexp .. | .pgetexpm .. => true
  | .pminmax .. | .pminmaxm .. | .pgetmant .. | .pgetmantm .. => true
  | .prndscaleps .. | .prndscalepsm .. | .preduce .. | .preducem .. | .prange .. | .prangem .. | .pscalef .. | .pscalefm .. => true
  | .mov .. | .load .. | .store .. | .logic .. | .logicm .. | .ins32x4 .. | .ins32x4m .. | .ext32x4 .. | .ext32x4m .. => false
  | .bcast32x4 .. | .bin .. | .binm .. | .shifti .. | .shiftim .. | .shiftx .. | .shiftxm .. | .shiftv .. => false
  | .shiftdq .. | .shiftdqm .. | .bcast .. | .bcastm .. | .bcastg .. | .lane1 .. | .lane1m .. | .lane2 .. => false
  | .lane2m .. | .permi .. | .permim .. | .permv .. | .permvm .. | .pmovx .. | .pmovxm .. => false
  | .movg .. | .movgld .. | .movgst .. | .loadq .. | .storeq .. | .extr .. | .insr .. => false
  | .ins128 .. | .ins128m .. | .ext128 .. | .ext128m .. | .bcast128 .. | .ins256 .. | .ins256m .. | .ext256 .. => false
  | .ext256m .. | .bcast256 .. | .shuf128 .. | .shuf128m .. | .dp .. | .dpm .. | .permbw .. | .permbwm .. => false
  | .perm2 .. | .perm2m .. | .ternlog .. | .ternlogm .. | .shd .. | .shdm .. | .pmovdn .. | .pmovdnm .. => false
  | .shiftvw .. | .prot .. | .protm .. | .mullq .. | .mullqm .. | .mshift .. | .mshiftm .. | .gfaff .. => false
  | .gfaffm .. | .pconflict .. | .pconflictm .. | .plzcnt .. | .plzcntm .. | .palignq .. | .palignqm .. => false
  | .gather .. | .scatter .. => false

end X86
