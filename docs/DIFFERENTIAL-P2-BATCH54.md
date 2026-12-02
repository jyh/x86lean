# D436 part A — the legacy compares at predicates 0-7, and CVTPS2PD

Record 54. Decision note: D436 (sealed at `549bea7`; part B's sets AH, AI and AJ on silicon, §9-§12; the model at
`04d5084`, §13-§16; F7's reach census §17; this part's states, rows, vectors and arms §19, built at `4ea5096` and fixed
in the commit that carries this record).

D436 part A is the 32 legacy compare mnemonics (`cmp<pred>ps`, `cmp<pred>pd`, `cmp<pred>ss`, `cmp<pred>sd` at the eight
predicates imm8 2:0 = EQ, LT, LE, UNORD, NEQ, NLT, NLE, ORD) and CVTPS2PD's register form, through `Op.vcmp` / `Op.vcmpm`
and `Op.vcvtpk .ps2pd`:
- a compare lane is all ones when the predicate holds for `fcmp dst src`, by SDM Table 3-1's structure (`cmpHolds`:
  bits 1:0 the base relation, bit 2 its complement; bit 3 and bit 4 are 0 at the legacy encoding);
- IE on an SNaN, and on a QNaN where the predicate signals (LT, LE, NLT, NLE); DE on a denormal only when no operand of
  that lane is a NaN; the flags ORed over the lanes;
- the packed form writes 127:0 and its m128 is 16-byte aligned (#GP otherwise); the scalar form writes the low lane and
  KEEPS 127:w, reading an unaligned m32/m64; both keep YMM 255:128;
- CVTPS2PD widens the two low binary32 lanes exactly, IE on an SNaN (quieted), DE on a denormal.

x86isa executes every one of them (D436 §1), and its compare is the SDM's rule at predicates 0-7, read at its source
(`machine/instructions/fp/cmp-spec.lisp`). The VEX compares at all 32 predicates, the five legacy packed conversions
x86isa refuses and CVTPS2PD's m64 form are refereed by silicon (sets AH and AI), not here.

The main table gains 130 vectors: each compare at four shapes (`%xmm1, %xmm0`; `%xmm0, %xmm0`; `(%rbx), %xmm0`;
`%xmm9, %xmm1`, the second pair, whose lanes present opposite signs), and CVTPS2PD from `%xmm2` and `%xmm9`.

## 1. THE DESIGNED STATES, and why the 88 were not enough
F7's reach census over the 88 (D436 §17) found that no pre-state carries an SNaN in any compare lane, none a denormal
beside a NaN, and that the two-register pd, ss and sd forms never reach `eq`. A differential over the 88 alone would have
shipped a green with two empty flag columns: it could not tell IE-on-an-SNaN from no IE, nor whether DE is suppressed
beside a NaN.
- **`cmpStates`**, 24 states (twelve cases per format, binary32 then binary64) at indices 88-111, run by the 128 compare
  vectors alone: an SNaN in each operand alone and beside a QNaN; a denormal beside a QNaN and beside an SNaN; ±0 against
  ∓0; two negatives; +∞ against −∞. MXCSR has every exception masked and NO sticky flag preset.
- **`cvtps2pdStates`**, 6 states at indices 88-93, run by the two CVTPS2PD vectors alone. x86isa aborts the WHOLE run at a
  ±0 binary32 source (D258's guard), so a source must be zero-free at every state; the zero-free registers of the 88
  reach at most one SNaN or one denormal (D436 §19's table). Every designed lane is non-zero.
- Every other vector's case list is byte-identical to record 53's.
- **An ACL2 pre-check ran first:** the 3,084 designed cases and 130 controls alone, through the same driver. 3,214 CASE
  records for 3,214 cases: no guard violation.

## 2. THE RUN
The differential at this record's tree (`scripts/run_differential.sh`'s revision, emit, emit-acl2, drive and compare
lines, from a copy of the binary built at this tree; the oracle-availability and driver-CR4 gates CLEAN the same hour),
split to the main table (`artifact/main_table.py run`: 1,464 ids, 131,948 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=131948 matched=107998 explained=34407 unexplained=0 oracle-divergence=1950 oracle-leaks=0 missing=0
1464 vectors · 88 pre-states · 131948 cases · 0 unexplained · 0 oracle leaks
```
- The cases are 1,464 × 88 + 4 × 8 (D432's MXCSR states) + 128 × 24 + 2 × 6 = 131,948.
- Against record 53's main-table line: cases +14,524 (130 × 88 + 3,072 + 12), matched +14,524. Explained and
  oracle-divergence are unchanged. So every new case matched, and every old case equals its record.
- The compare's rc 1 is the declared divergences the split removes (12 entries, MMX packs and VEX `vandps`), as in
  records 49-53. No D436 entry is among them, and D436 declares none.

The whole run, at the same tree and reference model (rc 0):
```
emitted 157204 ACL2 cases
cases=157204 matched=132476 explained=34407 unexplained=0 oracle-divergence=2992 oracle-leaks=0 missing=0
  spec: 0
```
- Against record 53's whole line (142,680 cases, 117,952 matched): cases and matched +14,524 each; explained and
  oracle-divergence unchanged.
- The emit-acl2 of the corrected binary is byte-identical (`cmp`) to the `4ea5096` binary's, the pre-check's. The binary
  at this record's commit (which adds the batch-54 narrative, the emit line's label and CoverageMmx's scoped depth) emits
  `run/lean.txt` and `run/cases.lsp` byte-identical to the run's.

## 3. WHAT THE VECTORS REACH (from `run/cases.lsp`, this record's emission)
Per format and shape, the states (88 · designed) at which some lane reaches each outcome or flag condition. The 88
columns reproduce D436 §17's Lean census exactly (its control); the designed columns are what F7 (A) bought.

| form | lt | eq | gt | unord | IE by SNaN | IE by a QNaN alone | DE | DE beside a NaN | ±0 | two negatives |
|---|---|---|---|---|---|---|---|---|---|---|
| ps x1,x0 | 79 · 17 | 76 · 24 | 25 · 20 | 26 · 15 | 0 · 5 | 26 · 10 | 58 · 6 | 0 · 4 | 0 · 4 | 26 · 4 |
| ps x0,x0 | 0 · 0 | 86 · 24 | 0 · 0 | 26 · 11 | 0 · 3 | 26 · 8 | 44 · 7 | 0 · 0 | 0 · 0 | 0 · 0 |
| ps (rbx),x0 | 4 · 17 | 79 · 24 | 79 · 20 | 26 · 15 | 0 · 5 | 26 · 10 | 44 · 6 | 0 · 4 | 0 · 4 | 20 · 4 |
| ps x9,x1 | 83 · 20 | 88 · 24 | 79 · 17 | 0 · 15 | 0 · 5 | 0 · 10 | 63 · 6 | 0 · 4 | 0 · 4 | 17 · 4 |
| pd x1,x0 | 78 · 17 | 0 · 5 | 23 · 18 | 16 · 7 | 0 · 5 | 16 · 2 | 59 · 0 | 0 · 3 | 0 · 2 | 21 · 2 |
| pd x0,x0 | 0 · 0 | 86 · 24 | 0 · 0 | 16 · 5 | 0 · 3 | 16 · 2 | 50 · 1 | 0 · 0 | 0 · 0 | 0 · 0 |
| pd (rbx),x0 | 2 · 17 | 79 · 5 | 77 · 18 | 16 · 7 | 0 · 5 | 16 · 2 | 50 · 0 | 0 · 3 | 0 · 2 | 15 · 2 |
| pd x9,x1 | 81 · 18 | 0 · 5 | 78 · 17 | 0 · 7 | 0 · 5 | 0 · 2 | 63 · 0 | 0 · 3 | 0 · 2 | 18 · 2 |
| ss x1,x0 | 60 · 1 | 0 · 9 | 13 · 7 | 15 · 7 | 0 · 5 | 15 · 2 | 34 · 6 | 0 · 3 | 0 · 2 | 14 · 2 |
| ss x0,x0 | 0 · 0 | 73 · 19 | 0 · 0 | 15 · 5 | 0 · 3 | 15 · 2 | 33 · 7 | 0 · 0 | 0 · 0 | 0 · 0 |
| ss (rbx),x0 | 0 · 1 | 73 · 9 | 0 · 7 | 15 · 7 | 0 · 5 | 15 · 2 | 33 · 6 | 0 · 3 | 0 · 2 | 0 · 2 |
| ss x9,x1 | 26 · 7 | 0 · 9 | 62 · 1 | 0 · 7 | 0 · 5 | 0 · 2 | 1 · 6 | 0 · 3 | 0 · 2 | 0 · 2 |
| sd x1,x0 | 66 · 1 | 0 · 2 | 13 · 14 | 9 · 7 | 0 · 5 | 9 · 2 | 44 · 0 | 0 · 3 | 0 · 2 | 15 · 2 |
| sd x0,x0 | 0 · 0 | 79 · 19 | 0 · 0 | 9 · 5 | 0 · 3 | 9 · 2 | 43 · 1 | 0 · 0 | 0 · 0 | 0 · 0 |
| sd (rbx),x0 | 0 · 1 | 79 · 2 | 0 · 14 | 9 · 7 | 0 · 5 | 9 · 2 | 43 · 0 | 0 · 3 | 0 · 2 | 0 · 2 |
| sd x9,x1 | 21 · 14 | 0 · 2 | 67 · 1 | 0 · 7 | 0 · 5 | 0 · 2 | 1 · 0 | 0 · 3 | 0 · 2 | 0 · 2 |

- Every column F7 found empty over the 88 is reached by the designed states in every format: IE by an SNaN at 5 states
  (3 at the same register), DE beside a NaN at 3 or 4, ±0 at 2 or 4. All 32 predicates run the same states, so each
  predicate reaches every outcome and both flag rules.
- ⚠️ The same-register form cannot reach DE beside a NaN or ±0 (one register is both operands); the other three shapes
  do. Unordered is reached at the second pair only by the designed states.

## 4. THE ARMS (`x86lean-diff selftest "D436 cmp"` on the `4ea5096` binary, n = 4 states plus the designed ones; each must disagree in its field)
| arm | field | disagreements |
|---|---|---:|
| (c) a QNaN signals at imm8 bit 0, not at bits 1:0 = 1 or 2 | `mxcsr.ie` | 872 |
| (d) unordered is false at every predicate | `xmm0` | 1,184 |
| (e) ±0 compared by their bits | `xmm0` | 80 |
| (f) two negatives compared by magnitude | `xmm0` | 464 |
| (g) DE beside a NaN | `mxcsr.de` | 288 |
| (m) an SNaN is silent at a quiet predicate | `mxcsr.ie` | 288 |
| (j) the scalar form zeroes bits 127:w | `xmm0` | 4,872 |
| (k) only lane 0's flags reach MXCSR | `mxcsr.de` | 1,240 |
| (l) binary64 read as binary32 | `xmm0` | 2,770 |

`filtered selftest: PASS`, 9 of 9 arms. The arms do not read `tableP0`, so the `4ea5096` binary (whose table misplaced
CVTPS2PD's row, D436 §19) runs them as the corrected one would.
- **(e), (g) and (m) can disagree ONLY at the designed states.** That is derived, not counted: each wrong model differs
  from the right one only on a lane holding ±0 against ∓0, a denormal beside a NaN, or an SNaN, and §3's table reads 0 of
  those at the 88 for every format and shape. A differential over the 88 alone would have passed all three.
- (a) bit 4 and (b) bit 3 ignored cannot be wrong at the legacy encoding, whose predicate is imm8 bits 2:0. (h) and (i)
  are VEX writes. Set AH's processors carry those four (D436 §9).

## 5. THE CENSUS (prediction 7's covered half; a delta against D436 §16's census, the tracked JSON at `0c64570`)
| column | covered | covered_mem | covered_mem_modelled | silicon | total |
|---|---:|---:|---:|---:|---:|
| glibc | +144 | +44 | +44 | 0 | 0 |
| ffmpeg | +85 | +8 | +8 | 0 | 0 |
| dav1d | +48 | +4 | +4 | 0 | 0 |
| vlc-codec | +31 | 0 | 0 | 0 | 0 |
| x264 | +28 | 0 | 0 | 0 | 0 |
| vpx | +6 | 0 | 0 | 0 | 0 |
| coreutils | +2 | 0 | 0 | 0 | 0 |
| **sum** | **+344** | **+56** | **+56** | **0** | **0** |

- Prediction 7: covered +344 with every column's figure, `covered_mem` +56, total +0. **HELD EXACTLY.** Only `covered`,
  `covered_mem`, `covered_mem_modelled` and `pct` moved (20 numeric fields). `demand_census.py --check` is CLEAN.
- The re-rank (seat shelf `paris-rank.py.txt`): 66,347 → **66,003 = 2,911 + 63,092**, exactly 344 down, as predicted.
  The representable residue is now headed by syscall 544 · vfmaddsd 405 · vpgatherdd 228 · pcmpistri 204.
