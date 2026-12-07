# D478 — the 16-byte rule by run at six more reference-model functions

Record 58. Decision note: D478 (predictions committed before any vector, §4 the results). Built on #222's
bring-current (record 57), under order (C).

D456 asked x86isa by execution which of D455's code-only alignment forms refuse ONLY when unaligned: the PS and PD
arithmetic bodies, SQRTPS, CMPPS, CMPPD and CVTPD2PS. This record adds one unaligned vector per function, every
address `0x8(%rbx)` = 0x2008, and four plants that price the agreement: `vparithm` (ADDPS and ADDPD), `vsqrtpsm`,
`vcvtpd2psm` and `vcmpm` packed (CMPPS and CMPPD), each its constructor's aligned branch with the 16-byte check
removed, reporting in `refused`. Before it, the rule was run-backed for the twelve logical forms alone (five vectors).

## 1. THE RUN
The differential at this record's tree (`scripts/run_differential.sh`'s gate, emit, drive and compare lines, from the
binary built at this tree; the reference-revision, oracle-availability and driver-CR4 gates CLEAN in the same run;
the script's own `lean_route build` step withdrawn, the binary being current; its retired kernel-cost readings not
taken), split to the main table (`artifact/main_table.py run`: 1,545 ids, 143,809 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=143809 matched=117249 explained=37677 unexplained=0 oracle-divergence=2119 oracle-leaks=0 missing=0
1545 vectors · 91 pre-states · 143809 cases · 0 unexplained · 0 oracle leaks
```
- Against record 57's main-table line: cases +594, matched +594, explained and oracle-divergence unchanged. The
  594 = 4 × 91 + 2 × 115 (the two compares also run D436's 24 `cmpStates`).
- The compare's rc 1 is the 12 declared divergences the split removes, as in records 49-57.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
emitted 170199 ACL2 cases
cases=170199 matched=142834 explained=37677 unexplained=0 oracle-divergence=3197 oracle-leaks=0 missing=0
```
- Against record 57's whole line (169,605 cases, 142,240 matched): cases +594, matched +594, nothing else moved.
- The emission with the six vectors' records removed is byte-identical to record 57's (sha256/16
  `1e5c0c08c8f58e0f`, 169,605 cases): no old case changed.

## 2. THE PLANTS
`x86lean-diff selftest D478` (four of 267 arms), each driven against `step` over every vector at `driveWrong`'s
states (87 per plain vector, 111 per compare):
```
D478 ADDPS/ADDPD m128 ignore the 16-byte alignment rule:     caught, 174 in `refused` (total unexplained 680)
D478 SQRTPS m128 ignores the 16-byte alignment rule:         caught,  87 in `refused` (total unexplained 372)
D478 CVTPD2PS m128 ignores the 16-byte alignment rule:       caught,  87 in `refused` (total unexplained 389)
D478 packed CMPPS/CMPPD m128 ignore the 16-byte alignment:   caught, 222 in `refused` (total unexplained 752)
```
- 174 = 2 × 87, 87, 87, 222 = 2 × (87 + 24): every state of each plant's own vectors. The other unexplained fields
  are the same rows' `rip`, destination and MXCSR, which the wrong model writes where the right one halts.
- **Red backwards:** the same four arms on a binary built without the six vectors read ZERO unexplained each
  ("the comparator does not work"), so each plant disagrees with `step` on no other vector, in any field.
- Every other memory vector of the four constructors (25) is at RBX + 0, ±0x10 or -0x20: aligned.
