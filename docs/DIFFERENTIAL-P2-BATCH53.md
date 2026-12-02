# D432 part A — ldmxcsr and stmxcsr, and their VEX forms

Record 53. Decision note: D432 (sealed at `d122310`; set AD at `bc970dd`, its vendor rule at `63dea15`; the model at
`4713fd5`, fixed at `8b48749`; §12 and §13 the results, §13 also the comparator fix).

D432 part A gives `ldmxcsr m32` (`NP 0F AE /2`) and `stmxcsr m32` (`NP 0F AE /3`), and their VEX forms `vldmxcsr` and
`vstmxcsr` (`VEX.LZ.0F.WIG AE /2`, `/3`), a meaning through two constructors, `Op.mxcsr` and `VexOp.vmxcsr`, over one
shared `mxcsrMove`:
- the load writes all of MXCSR from the m32, and halts with #GP(0) when the value sets bit 16 or any of bits 31:18. Bit
  17 alone is refused (`unimplemented`): Intel faults on it and AMD's MXCSR_MASK admits it (D432 §9, set AD on silicon);
- the store writes MXCSR's 32 bits to the m32;
- `withSimd` refuses first under MXCSR.DAZ or MXCSR.FTZ (F3 (B)), so no float arm runs in a flush mode the model does
  not implement. Integer arms never enter it (D432 §12, `8b48749`).

The main table gains four vectors, `ldmxcsr_m`, `ldmxcsr_m4`, `stmxcsr_m` and `stmxcsr_m4`. Each runs over the 88
pre-states and F4's eight designed MXCSR values (RC 1–3, 0x4A95, DAZ, FTZ, bit 16, bit 31), so 96 states each. The VEX
forms are refereed by silicon alone (x86isa refuses them under both CR4 arms, D432 §1), in `Tests.AnchorsMxcsr`.

x86isa loads all 32 bits of the m32 and never raises #GP (`fp/mxcsr.lisp:54` at the pin). Every load of a value with a
reserved bit therefore disagrees, and F5 declares each one, generated from the run (`d432MxcsrDivergences`, 86
pair-scoped entries over 82 cases).

## 1. THE RUN
The differential at this record's tree (`scripts/run_differential.sh`'s emit, emit-acl2, drive and compare lines; `run/` at
`42d83fd`, whose emission F5 and §13 do not change), split to the main table as records 42–52 were (`artifact/main_table.py
run`: 1,334 ids, 117,424 cases kept from each side, then `x86lean-diff compare` with the binary built at this record's tree):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=117424 matched=93474 explained=34407 unexplained=0 oracle-divergence=1950 oracle-leaks=0 missing=0
1334 vectors · 88 pre-states · 117424 cases · 0 unexplained · 0 oracle leaks
```
- The four vectors run 96 states each, the 88 and F4's eight, so the cases are 1,334 × 88 + 4 × 8 = 117,424.
- Against record 52's main-table line: cases +384 (four vectors × 96), matched +302, oracle-divergence +551 (the 82
  #GP cases, every field each one disagrees in, all declared). Explained is unchanged.
- The compare's rc 1 is the declared divergences the split removes (VEX and MMX vectors), as in records 49–52. No
  MXCSR entry is among them.

The whole run, at the same tree and reference model (rc 0):
```
emitted 1621 vectors × 88 pre-states + 32 MXCSR designed cases = 142680 cases
cases=142680 matched=117952 explained=34407 unexplained=0 oracle-divergence=2992 oracle-leaks=0 missing=0
  spec: 0 · refusal: 0 · harness: 0 · undefined-region: 34407 · oracle-divergence: 2992
```
- Against record 52's whole line (142,472 cases, 117,826 matched): cases +208 = +384 − 176 (D419's two retired
  xmm-gate vectors), matched +126 = 302 − 176, and oracle-divergence 2,441 + 551.
- ⚠️ **The first compare at this tree read `unexplained=82`, not 0.** `classify` gave a `refused` disagreement the class
  `refusal` before it read the divergence list, so F5's two `refused` entries could never match, and compare reported
  both as "did not occur". D432 §13 records it and the fix: `refusedDeclared`, a narrow branch, with nine compile-time
  arms, each driven red by a mutant. The figures above are the fixed binary's.

## 2. WHAT THE VECTORS REACH (counted from `run/lean.txt`, the model's side of this record's run)
| vector | states | loads | #GP | loads with DAZ | with FTZ | with RC ≠ 0 | with a mask cleared | with a flag set |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `ldmxcsr (%rbx)` | 96 | 53 | 43 | 13 | 7 | 10 | 42 | 28 |
| `ldmxcsr 4(%rbx)` | 96 | 57 | 39 | 1 | 1 | 4 | 52 | 4 |
| `stmxcsr (%rbx)` | 96 | (stores) | 0 | | | | | |
| `stmxcsr 4(%rbx)` | 96 | (stores) | 0 | | | | | |

- Every load agrees with x86isa, field for field (53 and 57). Every disagreement is a #GP case, declared by F5.
- `ldmxcsr 4(%rbx)` loads DAZ, FTZ and RC 1 only at F4's designed states: at the 88, the m32 at 4(%rbx) never sets
  them. Those three rules are refereed there by the eight designed states alone, and on silicon by set AD. This is a
  limit declared beside the green.
- The stores match at 192 of 192.

## 3. THE ARMS (`x86lean-diff selftest mxcsr` on the `8b48749` binary, n = 4 states plus the designed ones; each must disagree in its field)
| arm | field | disagreements |
|---|---|---:|
| (a) ldmxcsr loads bits 5:0 only | `mxcsr.ctl` | 30 |
| (b) ldmxcsr keeps the pre-state's control half | `mxcsr.ctl` | 110 |
| (c) ldmxcsr forces the loaded RC to 0 | `mxcsr.ctl` | 14 |
| (d) stmxcsr stores the power-up 0x1F80 | `mem@…1fe0` | 160 |
| (e) stmxcsr stores eight bytes | `mem@…1fe0` | 136 |

`filtered selftest: PASS`, 10 of 10 arms (the filter also selects D266's five MXCSR-flag arms). Two arms are not
differential arms (D432 §5.4): (f), removing the #GP, agrees with x86isa by construction, so its referee is set AD;
(g), F3's guard, is a theorem, `d432_withSimd_refuses_under_flush`, kernel-checked in `Tests.AnchorsMxcsr`.

## 4. THE CENSUS (D432 §12, a delta against `63dea15`'s census)
- covered **+313**: glibc 310 (ldmxcsr 143 · stmxcsr 167) · coreutils 2 · vmlinux-kernel 1.
- silicon **+72**: glibc, vldmxcsr 36 · vstmxcsr 36. `silicon_mem` and `silicon_mem_modelled` +72 each. total +0.
- Prediction 5 HELD exactly: 32 fields moved, every one in the predicted direction.
