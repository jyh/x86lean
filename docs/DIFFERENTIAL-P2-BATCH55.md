# D437 part A — MINPD and MAXPD, the remaining prefetch hints, two fences and PAUSE

Record 55. Decision note: D437 (sealed at `f35716a`; part B on silicon, §7-§10; the model at `c8ab031`, §11; MINPD/MAXPD's
reach census over the 88, §12; part B's rows and the census's silicon half, §13; this part's vectors, states, rows and
arms, §14; the result, §15).

D437 part A is seven mnemonics that x86isa executes (D437 §1), through constructors the model already had after §11:
- **MINPD / MAXPD** (`Op.vbin` / `Op.vbinm` at `VBinKind.minpd` / `.maxpd`): two binary64 lanes, each MINSD's / MAXSD's
  rule (the SOURCE when either operand is a NaN or both are zeros, of either sign); IE on an SNaN, and on a QNaN (min/max
  signal on any NaN); DE on a denormal; the flags ORed over the two lanes; the m128 16-byte aligned (#GP otherwise); YMM
  255:128 kept.
- **PREFETCHT1 / PREFETCHT2** (`Op.prefetch .t1` / `.t2`): a hint, RIP only, as the landed `prefetchnta` / `prefetcht0`.
- **SFENCE, LFENCE, PAUSE** (`Op.hintop`): RIP only in a single-threaded model. MFENCE, which x86isa refuses, is
  `siliconTable`'s row (set AK1).

The main table gains 12 vectors: minpd at `%xmm1, %xmm0`, `%xmm9, %xmm1` and `0x10(%rbx), %xmm0`; maxpd at `%xmm1, %xmm0`
and `0x10(%rbx), %xmm0` (minps/maxps' shapes, batch 38); prefetcht1 and prefetcht2 at `(%rbx)` and a displacement each;
`sfence`, `lfence`, `pause`. Bytes and lengths agree with the assembler at all 1,763 forms (`check_encodings.py`).

## 1. THE DESIGNED STATES, and why the 88 were not enough
D437 §12's reach census over the 88 at binary64 lanes found no SNaN in any min/max lane, a NaN SOURCE only at the memory
shape's lane 0, one opposite-sign zero pair (lane 0, memory), and no zero pair or NaN source at lane 1. A wrong model that
returned the destination on a NaN source at a register shape, quieted an SNaN source, or chose a zero by its sign at lane 1
would have agreed at all 88.
- **`minmaxStates`**, 10 states at indices 88-97, run by the five min/max vectors alone: an SNaN in X in each lane; a QNaN
  in Y in each lane; two NaNs of different payloads in each lane; +0 against −0 and −0 against +0; a denormal in lane 1
  alone; an SNaN in Y's lane 1 alone. X is in x0 and x9, Y in x1 and in the 16 bytes at RBX + 0x10, so `%xmm1, %xmm0`
  and `0x10(%rbx), %xmm0` read (X, Y) and `%xmm9, %xmm1` reads (Y, X): every case in both roles. MXCSR has every exception
  masked and NO sticky flag preset.
- Every other vector's case list is byte-identical to record 54's.
- **An ACL2 pre-check ran first:** the 50 designed cases and the five vectors' case 0 alone, through the same driver: 55
  CASE records for 55 cases, ACL2 rc 0, no guard violation; compared, all 55 matched, 0 unexplained, 0 missing. (Written
  without the compare's `cases=` token: `check_readme_snapshot.py` reads the FIRST one in the latest record as its count.)

## 2. THE RUN
The differential at this record's tree (`scripts/run_differential.sh`'s drive and compare lines, from the binary built at
this tree; the reference-revision, oracle-availability and driver-CR4 gates CLEAN the same hour), split to the main table
(`artifact/main_table.py run`: 1,476 ids, 133,054 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=133054 matched=109104 explained=34407 unexplained=0 oracle-divergence=1950 oracle-leaks=0 missing=0
1476 vectors · 88 pre-states · 133054 cases · 0 unexplained · 0 oracle leaks
```
- The cases are 1,476 × 88 + 4 × 8 (D432's MXCSR states) + 128 × 24 + 2 × 6 + 5 × 10 = 133,054.
- Against record 54's main-table line: cases +1,106 (12 × 88 + 5 × 10), matched +1,106. Explained and oracle-divergence
  are unchanged. So every new case matched, and every old case equals its record.
- The compare's rc 1 is the declared divergences the split removes (12 entries, MMX packs and VEX `vandps`), as in records
  49-54. D437 declares none.

The whole run, at the same tree and reference model (rc 0):
```
emitted 158310 ACL2 cases
cases=158310 matched=133582 explained=34407 unexplained=0 oracle-divergence=2992 oracle-leaks=0 missing=0
  spec: 0
```
- Against record 54's whole line (157,204 cases, 132,476 matched): cases and matched +1,106 each; explained and
  oracle-divergence unchanged.

## 3. WHAT THE VECTORS REACH (from `run/cases.lsp`, this record's emission)
Per vector, at its own shape, the states (88 · designed) at which lane 0 · lane 1 presents each case, D437 §12's
classifier (controls first: 8 of 8 classify as themselves). The 88 columns reproduce §12's table exactly.

| vector | NaN in DEST | NaN in SRC | NaN in both | an SNaN | zeros of opposite sign | a denormal, no NaN |
|---|---|---|---|---|---|---|
| minpd x1,x0 | 9·9 · 2·2 | **0·0** · 2·3 | 0·0 · 1·1 | **0·0** · 1·2 | **0·0** · 1·1 | 44·53 · 0·1 |
| maxpd x1,x0 | 9·9 · 2·2 | **0·0** · 2·3 | 0·0 · 1·1 | **0·0** · 1·2 | **0·0** · 1·1 | 44·53 · 0·1 |
| minpd x9,x1 | 0·0 · 2·3 | **0·0** · 2·2 | 0·0 · 1·1 | **0·0** · 1·2 | **0·0** · 1·1 | 1·62 · 0·1 |
| minpd 0x10(%rbx),x0 | 9·9 · 2·2 | 14·**0** · 2·3 | 7·0 · 1·1 | **0·0** · 1·2 | 1·**0** · 1·1 | 43·42 · 0·1 |
| maxpd 0x10(%rbx),x0 | 9·9 · 2·2 | 14·**0** · 2·3 | 7·0 · 1·1 | **0·0** · 1·2 | 1·**0** · 1·1 | 43·42 · 0·1 |

- Every cell the 88 leave at 0 (bold) is reached by the designed states, in both lanes, at every shape.
- The memory shape's designed columns equal the register shape's: the designed Y is read at 0x2010, as `minmaxStates`
  writes it (D437 §14: the shelved draft had written it at 0x2000, which this shape does not address).

## 4. THE ARMS (`x86lean-diff selftest "D437 partA"` on this record's binary; each must disagree in its field)
| arm | field | disagreements |
|---|---|---:|
| (a) the DESTINATION on a NaN or a tie | `xmm0` | 98 |
| (b) binary64 read as binary32 | `xmm0` | 79 |
| (c) only lane 0's flags reach MXCSR | `mxcsr.de` | 89 |
| (d) an SNaN source returned quieted | `xmm0` | 4 |
| (e) a zero pair read as minNum/maxNum | `xmm0` | 5 |
| (f) a fence or PAUSE writes ZF | `zf` | 252 |

`filtered selftest: PASS`, 6 of 6 arms.
- **(d) can disagree ONLY at the designed states.** Derived, not counted: it differs from the right model only where the
  returned SOURCE lane is an SNaN, and §3 reads 0 SNaN lanes at the 88 for every shape. Its 4 are `minmaxStates` 10 (an SNaN
  in Y's lane 1) at the four vectors that write `xmm0`; states 1 and 2 reach it at `%xmm9, %xmm1`, which writes `xmm1`.
- (e) at the 88 can disagree only at the memory shape's one opposite-sign pair; the designed states add one per lane.
- No arm for the prefetch hint (D91: architecturally invisible, so an arm could never fire).

## 5. THE CENSUS (prediction 4's covered half; a delta against the tracked JSON at `98a37dc`)
| column | covered | covered_mem | covered_mem_modelled | silicon | total |
|---|---:|---:|---:|---:|---:|
| glibc | +110 | +66 | +66 | 0 | 0 |
| x264 | +22 | 0 | 0 | 0 | 0 |
| vlc-video_chroma | +10 | 0 | 0 | 0 | 0 |
| vpx | +7 | +4 | +4 | 0 | 0 |
| cc1 | +4 | 0 | 0 | 0 | 0 |
| ffmpeg | +3 | 0 | 0 | 0 | 0 |
| **sum (userland)** | **+156** | **+70** | **+70** | **0** | **0** |

- Prediction 4's covered half: covered +156 with every column's figure, `covered_mem` +70, total +0. **HELD EXACTLY.**
  The other moved fields are the same instructions' bookkeeping (`ext` residues into `ext_covered`, `miss_all` cleared for
  the seven mnemonics, `pct`); the kernel column (outside the re-rank) moved +469 covered (pause, lfence, sfence) and the
  pooled assembly view +42. `demand_census.py --check` CLEAN; `--selftest` PASS (281 arms).
- The re-rank (seat shelf `paris-rank.py.txt`): 65,700 → **65,544 = 2,452 + 63,092**, exactly 156 down, as predicted. The
  representable residue is headed by syscall 544 · vfmaddsd 405 · vpgatherdd 228 · pcmpistri 204.
- `docs/P2-ROSTER.md` regenerated (`--check` CLEAN): the pooled gap 306,377 → 306,335, demand-without-supply 169 → 165
  mnemonics (K's tree has no fence, pause or prefetch rule, D437 §14).
