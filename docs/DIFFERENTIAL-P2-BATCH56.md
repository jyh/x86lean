# D441 (b4) — SQRTPS, SQRTPD and VPCMPEQQ, the last both-vendor class's differential four

Record 56. Decision note: D441 (sealed at `f1e0720`; step (i) §1; the silicon half §6-§12; this sub-batch's forks,
measurements and predictions, sealed before any form, §13; the result, §14).

D441 §13 found two premises of §2-§3 false at the object, and (b4) takes two small mechanisms beside its rows:
- **SQRTPS / SQRTPD** (`Op.vsqrtps`, since D295, and the new `Op.vsqrtpd`, `vsqrtpdAll`): each lane by `SoftFloat.fsqrt`
  under MXCSR.RC, the flags ORed across lanes, the whole destination written, YMM 255:128 kept; register forms only.
  x86isa's QNaN indefinite has no sign bit (D265 §3, D292), and every source register meets a negative lane ABOVE lane 0
  in some pre-state (D295 §2, re-measured), where D266's `pair` cannot reach. The divergence is declared LANE-WISE
  (`KnownDivergence.anyLane`, opt-in): every differing lane must be exactly (`ffc00000` | `fff8…`, this model;
  `7fc00000` | `7ff8…`, the oracle), every other lane must agree, at D331's derived states.
- **VPCMPEQQ** (`VBinKind.cmpeqq`, `vexTaken` only): x86isa refuses legacy PCMPEQQ under both CR4 settings and executes
  VEX.128 and VEX.256, so the `vexTable` row names a REFUSED twin (`vexTwinRefused`, read by `vex_twins_are_main_rows`).

The main table gains 4 vectors (sqrtps at `%xmm0, %xmm1` and `%xmm0, %xmm0`; sqrtpd at `%xmm0, %xmm1` and
`%xmm10, %xmm13`), the VEX tables 3 (vpcmpeqq at `%xmm1, %xmm2, %xmm0`, `%ymm1, %ymm2, %ymm0` and `%ymm1, %ymm1, %ymm0`,
the last the only one reaching the all-ones branch). Bytes and lengths agree with the assembler at all 1,770 forms
(`check_encodings.py`).

## 1. THE ACL2 PRE-CHECK (prediction 4), before the run
The seven vectors' 616 cases and five case-0 controls ALONE, through the same driver: 621 CASE records for 621 cases, ACL2
rc 0, no guard abort. Compared: matched 493 (488 + the 5 controls), oracle-divergence 128 (18 + 18 + 16 + 76, the four
entries' derived states), unexplained 0, missing 0; none of the four entries stale, so every declared state diverged
exactly once. (Written without the compare's count token, as record 55's §1.)

## 2. THE RUN
The differential at this record's tree (`scripts/run_differential.sh`'s gate, emit, drive and compare lines, from the
binary built at this tree; the reference-revision, oracle-availability and driver-CR4 gates CLEAN the same hour; the
script's own `lean_route build` step was withdrawn from a starved lock queue, the binary being current, and its retired
kernel-cost readings were not taken), split to the main table (`artifact/main_table.py run`: 1,480 ids, 133,406 cases
kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=133406 matched=109328 explained=34407 unexplained=0 oracle-divergence=2078 oracle-leaks=0 missing=0
1480 vectors · 88 pre-states · 133406 cases · 0 unexplained · 0 oracle leaks
```
- Against record 55's main-table line: cases +352 (4 × 88), matched +224, oracle-divergence +128 (the four `anyLane`
  entries: 18 + 18 + 16 + 76), explained unchanged. So every new case matched or diverged only where declared, and every
  old case equals its record.
- The compare's rc 1 is the declared divergences the split removes (12 entries, MMX packs and VEX `vandps`), as in
  records 49-55; none of D441's four is among them.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
emitted 158926 ACL2 cases
cases=158926 matched=134070 explained=34407 unexplained=0 oracle-divergence=3120 oracle-leaks=0 missing=0
  spec: 0
```
- Against record 55's whole line (158,310 cases, 133,582 matched, 2,992 divergences): cases +616 (7 × 88), matched +488,
  oracle-divergence +128, explained unchanged. **Prediction 1 HELD EXACTLY.** The three VEX vectors' 264 cases all match.

## 3. THE ARMS (`x86lean-diff selftest "D441 b4"` on this record's binary; each must disagree in its field)
| arm | field | disagreements |
|---|---|---:|
| sqrtpd reads binary64 as binary32 | `xmm1` | 70 |
| sqrtpd roots lane 0 only | `xmm1` | 76 |
| sqrtps/sqrtpd ignore MXCSR.RC | `xmm1` | 44 |
| sqrtps/sqrtpd return the sign-less indefinite | `xmm1` | 30 |
| vpcmpeqq compares dwords | `xmm0` | 168 |
| vpcmpeqq at ymm is never equal | `xmm0` | 84 |
| vpcmpeqq at ymm keeps the high lane | `ymmhi0` | 168 |

`filtered selftest: PASS`, 7 of 7 arms.
- **The sign-less indefinite is OBSERVABLE to the harness** (30 disagreements): the `anyLane` entries excuse it against
  the ORACLE only, and `driveWrong` passes no declarations.
- **"Never equal" is caught at `vpcmpeqq_y1y1y0` alone** (84 = its states): no pre-state has two equal quadwords in
  distinct registers, as D441 §13 predicted.

## 4. THE CENSUS (prediction 3; a delta against the tracked JSON at `6ac0386`)
| column | covered | VEX class | silicon | total |
|---|---:|---:|---:|---:|
| ffmpeg | +2 (`sqrtps`) | 0 | 0 | 0 |
| glibc | +1 (`sqrtpd`) | 0 | 0 | 0 |
| x264 | 0 | +1 (`vpcmpeqq` at ymm) | 0 | 0 |
| **sum (userland)** | **+3** | **+1** | **0** | **0** |

- **HELD EXACTLY.** `covered_mem` +0 (all four are register forms). `demand_census.py --check` CLEAN; `--selftest` PASS
  (282 arms). The re-rank: 64,960 → **64,956 = 1,864 + 63,092**, as predicted; D441 is complete and D440's class (5),
  the last both-vendor class, is closed.
- `docs/P2-ROSTER.md` regenerated (`--check` CLEAN): the pooled gap 306,333.
