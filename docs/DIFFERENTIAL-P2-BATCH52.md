# D416 — the MMX shifts by a register or m64 count

Record 52. Decision note: D416 (sealed at `489cd5f`, its premise refuted and the batch re-sealed at `326cc09` before any model
work; §9 the results).

D416 gives the eight MMX shifts by a REGISTER count (`NP 0F D1-D3 / E1-E2 / F1-F3 /r`, mod = 11: psrlw psrld psrlq psraw psrad
psllw pslld psllq) and by an m64 count a meaning: `low64 (vshiftApply op w (zext a) cnt)`, with `cnt` the WHOLE 64-bit source,
through two new constructors, `Op.mmshiftx` and `Op.mmshiftm`, written through `setMm` (the x87 touch). The eight `X86.mmxTable`
shift rows gain the shapes `mm,mm · mm,m` beside D406's `mm,i`: one row, one referee. There are 16 vectors in `vectors`, each
kind with its count in mm1 into mm0 and with its count at (%rbx) into mm2.

x86isa DISPATCHES these forms (`X86-PSRL-MM/M64-MMX`, `X86-PSRA-MM/M64-MMX`, `X86-PSLL-MM/M64-MMX` at the pin). D406 §1 said it
did not, and the batch was first sealed as a silicon batch on that sentence. D416 §6 records the refutation.

## 1. THE RUN
The differential at this record's tree (`scripts/run_differential.sh`), split to the main table as records 42–51 were
(`artifact/main_table.py run`: 1,330 ids, 117,040 cases kept from each side, then `x86lean-diff compare`):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=117040 matched=93172 explained=34407 unexplained=0 oracle-divergence=1399 oracle-leaks=0 missing=0
1330 vectors · 88 pre-states · 117040 cases · 0 unexplained · 0 oracle leaks
```
- That is record 51's main-table line plus 1,408 cases (16 vectors × 88), all of them matched. The explained and
  oracle-divergence counts are record 51's exactly.
- The compare's rc 1 is the declared divergences the split removes, as in records 49–51.

The whole run, at the same tree and reference model (rc 0):
```
emitted 1619 vectors × 88 pre-states = 142472 cases
cases=142472 matched=117826 explained=34407 unexplained=0 oracle-divergence=2441 oracle-leaks=0 missing=0
  spec: 0 · refusal: 0 · harness: 0 · undefined-region: 34407 · oracle-divergence: 2441
```
This is record 51's declared line (141,064 cases, 116,418 matched) plus the same 1,408 cases, all matched, `fptag`/`fptop`
included: x86isa's `mm/m64` macro calls `mmx-instruction-updates` once, as the model's `setMm` touch does.

## 2. WHAT THE VECTORS REACH (counted from `run/cases.lsp`, the case file the oracle ran)
| form | states | count 0 | count in [1, w − 1] | count ≥ w |
|---|---:|---:|---:|---:|
| register (`%mm1`), each of the eight | 88 | 0 | **0** | 88 |
| m64 (`(%rbx)`), the word kinds | 88 | 8 | 10 | 70 |
| m64 (`(%rbx)`), the dword and quadword kinds | 88 | 8 | 13 | 67 |

- `mmxPattern` makes every MMX register `~c + i·0x0101010101010101`, which is never a small count at these pre-states. So **x86isa
  referees the register form at saturating counts only.** Its in-range lanes are pinned by four SDM anchors by `decide` in
  `Tests.CoverageMmx` (`d416_psrad_reg_count3`, `d416_psrlw_reg_count15_16`, `d416_psllq_reg_count63_64`,
  `d416_pslld_reg_count_high_bits`), not by a reference model. This is a limit declared beside the green.
- The m64 count mirrors RCX (`memory_operand_mirrors_rcx`), and the adversarial values put it at 0, in range, and saturating.
  So the memory form is refereed across all three regimes.

## 3. THE ARMS (`x86lean-diff selftest "m64 count"`, each must disagree in its field)
| arm | field | disagreements |
|---|---|---:|
| (a) the count read from its low byte | `mm0` | 297 |
| (b) the count taken modulo the lane width | `mm0` | 556 |
| (c) psra filling zeros | `mm0` | 142 |
| (d) the count read from the destination | `mm2` | 150 |
| (e) the x87 touch dropped | `fptag` | 1,344 |
| (f) the count read from its low 32 bits | `mm2` | 64 |

(d) is read on the memory vectors because a register count saturates in every state, and two saturating counts agree. (f) was
sealed as NOT CAUGHT and is caught (D416 §9).

## 4. THE CENSUS (record 52's demand, regenerated after COVERAGE.md)
- covered **+151**: x264 130 · ffmpeg 21. silicon +0, total +0.
- The `MMX shift, register/memory count (D406)` bucket's residue goes 151 → 0. `ext_covered["MMX (mm)"]` is unchanged in every
  column, so the 2,671 immediate forms stay covered under their bare names.
- `covered_mem`: ffmpeg +7, x264 +0. That is the memory-count share, and with 144 register forms it is D406 §0's objdump split
  exactly.
- `demand_census --check` CLEAN; `--selftest` PASS (273 arms); `census_redprobe` PASS (control + 47 mutations, three of them
  D416's).
