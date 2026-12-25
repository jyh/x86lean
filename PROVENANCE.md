# PROVENANCE — sources, licences, and the reading log

x86lean is built from PUBLIC sources only. This file is the deliverable that says which, under what
licence, and what was actually consulted. Every licence below was read at the canonical repository
file or page on 2026-09-02 (method: the GitHub contents API with `Accept: application/vnd.github.raw`,
or the canonical web page). Nothing here is cited from memory.

## This repository's own licence

**Apache-2.0** (`LICENSE`, verbatim from apache.org, copyright 2026 Jason Hickey), by the
owner's decision of 2026-09-03. ⚠️ The choice is not free: this repository consults
BSD-3 work (ACL2 x86isa) by EXECUTION, reads NCSA work (K's semantics) mechanically, and plans
BSD-2/BSD-3 work (Sail) as a third reference, and it copies none of them, so nothing here is a
derivative of them — but Apache-2.0's patent grant is the reason it is Apache and not MIT, on a
repository whose subject is a patented instruction set. *This sentence said all three were
consulted "by EXECUTION" until 2026-12-07; K has never been executed here and Sail is planned
(README, "sources, not independent witnesses"). Corrected when a second reader found it.*
The repository is **PUBLIC** since 2026-09-10, by the owner's decision of that day (see the README's
"Part of SaltBench" section). *Until 2026-09-12, two days after it was made public, this paragraph still said that
the repository was private and that its publication waited for an approval; corrected when found.* A licence file
was not the publication decision then and is not one now.

## Licence table

| Source | Canonical location | Licence | Role here |
|---|---|---|---|
| Intel 64 and IA-32 Architectures Software Developer's Manual | intel.com/…/technical/intel-sdm.html (PDF version 092 as of 2026-08-19; its cover reads *Order Number: 325462-092US, June 2026*, Combined Volumes 1–4, re-read 2026-09-13; the table and section numbers that the model and its generators cite are 325462-093US's, September 2026: of 58 checked against it, five had moved, D654) | Intel copyright; no open licence for the manual text. ⚠️ *The PDF's notice states terms, verbatim:* "No license (express or implied, by estoppel or otherwise) to any intellectual property rights is granted by this document, with the sole exception that a) you may publish an unmodified copy and b) code, identified as Sample Code in this document is licensed subject to the Zero-Clause BSD open source license (0BSD) … You may create software implementations based on this document and in compliance with the foregoing that are intended to execute on the Intel product(s) referenced in this document. No rights are granted to create modifications or derivatives of this document." Recorded, not interpreted: whether that grant reaches a formal model is not claimed here. *This cell read "no open licence stated for the manuals" until 2026-09-13 (D236).* | READING reference. Cited by volume/section; none of its technical text is copied (only the notice, quoted in the licence cell) |
| felixcloutier.com/x86 | felixcloutier.com/x86 (derived from the Dec 2023 SDM); tooling github.com/fay59/x86doc | Site text: Intel-derived, no licence stated. Tooling: The Unlicense | Reading mirror under Intel's terms. The Unlicense covers the extraction tool, not the text |
| AMD64 Architecture Programmer's Manual, Volume 4 (128-Bit and 256-Bit Media Instructions) | AMD publication 26568; read at revision 3.22 (May 2018) from a public university mirror on 2026-12-03 (amd.com served a CAPTCHA page; the PDF's sha256/16 `89a168ecae4fd8e8`) | © 2013–2018 Advanced Micro Devices, Inc.; no open licence for the text. ⚠️ *The PDF's notice states terms, verbatim:* "No license, including implied or arising by estoppel, to any intellectual property rights is granted by this document." | Reading only, for a VENDOR difference: its SHA256MSG1/MSG2/RNDS2 exception tables list no misalignment #GP (ADDPS's, the control, does), so x86lean's SDM Type-4 rule for them is DECLARED as Intel's (D459, `vsham_unaligned_faults`). Nothing is copied; no rule of the model is taken from it |
| ACL2 x86isa | github.com/acl2/acl2 `books/projects/x86isa/` | BSD-3-Clause, Copyright (C) 2015 Regents of the University of Texas (top.lisp); per-file headers govern per file | Primary executable oracle for differential testing; its `UNDEF` seeding is the precedent for our undefined-bit oracle |
| K x86-64 semantics | github.com/kframework/X86-64-semantics `LICENSE.md` | University of Illinois/NCSA Open Source License, Copyright (c) 2019 UIUC | Second reference, READ, never executed: the coverage roster and a rule arbiter; coverage target list (3155 variants / 774 mnemonics, Haswell user-level). *Read "Second oracle" until 2026-12-07.* |
| Sail x86 (from ACL2) | github.com/rems-project/sail-x86-from-acl2 | BSD-2-Clause (tooling); `model/`: BSD-3-Clause AND the ACL2 x86 model's licence | Spike-only third reference (plan P3b). Never the proving model |
| Sail | github.com/rems-project/sail | BSD-2-Clause | The Lean backend (`sail_lean_backend`) for the P3b spike |
| Intel XED | github.com/intelxed/xed | Apache-2.0 | Named by the first plan as the decoder; it decodes nothing here (D639). Its instruction tables say which element of the destination (of the sources, for a compare: D739) an opmask selects, and `scripts/check_evex_elem.py` holds the model's table of those widths to them: `docs/xed-evex-mask.tsv`, facts, one line a mnemonic (D715). Its flag tables were compared once with the model's undefined flags (D675). One of its public error names is cited in `X86/Semantics.lean`, and x86isa's listing names its tables. NOTE: `/usr/bin/xed` on macOS is Xcode's editor launcher, not Intel XED |
| LLVM (clang, llvm-objdump) | github.com/llvm/llvm-project | Apache-2.0 with LLVM Exceptions (`LICENSE.TXT`, read 2026-12-22) | TOOL: assembles the probes, gives the bytes beside each differential vector, and disassembles the census's binaries; none of its code is copied |
| FIPS 180-4 (Secure Hash Standard) · FIPS 197 (AES) | csrc.nist.gov/pubs/fips/180-4/upd1/final · csrc.nist.gov/pubs/fips/197/final | Works of NIST, a United States agency: not subject to copyright in the United States (17 U.S.C. §105, NIST's copyright statement, read 2026-12-22); foreign copyright is reserved there | READING reference: the round functions of the SHA-256 and AES forms, and the published examples behind their known-answer rows |
| Lean 4 · mathlib4 | github.com/leanprover/lean4 · github.com/leanprover-community/mathlib4 | Apache-2.0 | The prover and its library |
| Rattle, `x86-model` | github.com/anthropics/rattle, commit `3237c149` | Apache-2.0, Copyright 2026 Anthropic PBC (the headers of its files) | COMPARISON only, on hosted runners: the 121 programs of `hwprobe/` that its workflow built at `9e32c8ef`, its controls not counted, were run on it beside a processor, and none that came later (D692; outputs under the tag `second-model-outputs-2026-12-24`). A check against slips, no witness; no code or text is copied |
| LNSym | github.com/leanprover/LNSym | Apache-2.0 | PRECEDENT only (an Arm ISA in Lean 4 with hardware conformance testing); no code is copied |
| libLISA semantics | code: github.com/libLISA/liblisa (`liblisa-semantics-tool` 0.3.0); data: OSF project 2hfq9, `semantics.7z` (linked from the tool's README) | Code: AGPL-3.0 (repository LICENSE, checked 2026-09-12). Data: **no licence stated** (OSF `node_license` null, 2026-09-12) | EVIDENCE only, processor-synthesized dataflows queried for the rules of `Main.lean knownDivergences` (D221, `docs/LIBLISA-HARDWARE-CHECK-2026-09-12.md`). No rule of the model was decided by it; no data or code is copied here; the tool is built under `vendor/` (ignored). ⚠️ This row was added AFTER the reading, the same evening. Rule 1 binds reading *for the model*, which this was not, but the order is stated rather than left to be inferred |

## Rules
1. A source enters this table BEFORE any file from it is read for the model.
2. Every file consulted for a semantic rule is logged below with its per-file copyright holder and the
   rule it informed. "Consulted" means read to decide a rule, not copied: this model is written fresh
   in Lean from the SDM's prose and the oracles' BEHAVIOUR, and validated against them by execution.
3. No material of any employer, in any form. Method lessons arrive as ideas in the
   owner's words, never as files or code.
4. Salt tooling (the owner's personal Lean project, [github.com/jyh/salt](https://github.com/jyh/salt)) may be reused freely.

## Reading log

| when | source | files | licence holder | what it informed |
|---|---|---|---|---|
| 2026-09-02 (P0) | ACL2 x86isa | consulted by EXECUTION only, as the differential oracle | © 2015 Regents of the Univ. of Texas (BSD-3) | No rule was read from its text. Its ANSWERS are recorded as evidence in `docs/DIFFERENTIAL-P0.md`; `scripts/x86isa_driver.lisp` is this project's own code driving it. |
| 2026-09-02 (P1) | K x86-64 semantics, commit `592380aea048` | `semantics/{register,immediate,memory,system}Instructions/*.k` — 3063 files, read MECHANICALLY by `scripts/k_roster.py` | © 2019 Univ. of Illinois at Urbana-Champaign (NCSA) | The P1 ROSTER and its batch partition (`p1/roster.tsv`, `docs/P1-ROSTER.md`): each file yields its mnemonic, operand shapes, which flags it writes, whether it writes a computed value / a constant / `undefMInt`, and which flags it reads. No K rule text is reproduced; what leaves the script is mnemonic names, operand shapes and flag dispositions — facts about x86-64 that the SDM states. |
| 2026-09-03 (P2 batch 1) | ACL2 x86isa, `machine/segmentation.lisp`, `machine/instructions/move.lisp`, `tools/execution/init-state.lisp` | read BY HAND, three files | © 2015 Regents of the Univ. of Texas (BSD-3) | ⚠️ **Logged under rule 2 even though the semantic rule came from the SDM**, because the reading is real and the honest entry is the one that says exactly what it did and did not decide. What was taken: (a) the DRIVER PLUMBING — that x86isa's 64-bit arm reads FS's and GS's bases from `(msri *ia32_fs_base-idx* …)` rather than from the hidden segment registers, and that `init-x86-state-64`'s fifth argument is the MSR alist. That is how to ASK the oracle, not what the machine does. (b) CORROBORATION, recorded as such in `docs/DIFFERENTIAL-P2-BATCH1.md`: that `x86-lea` uses `x86-effective-addr` and never calls `ea-to-la` while every memory access does. ⭐ **P2 batch 23 adds one file to this row, `machine/dispatch-macros.lisp`, read for the same KIND of thing:** that x86isa models the `f0` prefix at all and raises #UD through `ud-Lock-used` / `ud-Lock-used-Dest-not-Memory-Op`. That reading decided whether the oracle could ANSWER the batch's #UD question — it is about the instrument, not about x86-64 — and the RULE (which forms accept the prefix) is transcribed from SDM Vol. 2A, "LOCK", into `X86/Syntax.lean`'s `Op.lockable` against that citation. The RULE — FS/GS keep a 64-bit base in long mode, and LEA writes the effective address — is from SDM Vol. 3A §3.4.4 (§3.2.4 in 325462-093US) and Vol. 2A "LEA", and is stated in `X86/Basic.lean` and `X86/Semantics.lean` against those citations. No Lisp was copied; the model's arithmetic is `Ea.addr`, written in Lean, and the oracle's agreement with it is EXECUTION evidence (67 424 cases) rather than a reading. |
| 2026-12-15 (Z4-0, D555) | ACL2 x86isa, commit `c8897a34` | `machine/inst-listing.lisp`, read MECHANICALLY by `scripts/check_evex_elem.py --extract`: each EVEX entry's name, `:EVEX` fields, `CHK-EXC` class and `:FEAT`, as facts in `docs/x86isa-evex.tsv` (1,374 entries; regenerated and compared byte for byte wherever the listing is present) | © 2015 Regents of the Univ. of Texas (BSD-3) | No rule was taken from it. The element-width table (`X86/EvexElem.lean`) is the SDM's, read by hand and committed BEFORE this reading (a8274bf). The catalogue is a CHECK of its broadcast column, beside LLVM's assembler run as an instrument. Six slips in the catalogue were found that way, and each was decided by its own sibling rows and by LLVM (D555 §4). |
| 2026-12-21 (T1, D636) | Intel SDM, Order Number 325462-093US, September 2026 (PDF sha256/16 `a4a62e6a7ba11a76`) · ACL2 x86isa, the vendored tree | CLI, STI, HLT, POPF, PUSHF and EFLAGS (Vol. 2A 3-148 and 3-439, Vol. 2B 4-407 to 4-410, 4-528 and 4-674, Vol. 1 3-15) · `instructions/{flags,push-and-pop,interrupts,halt}.lisp`, read BY HAND | Intel copyright · © 2015 Regents of the Univ. of Texas (BSD-3) | The four rules of D636 §3 by privilege level, and what x86isa can referee: it answers as ring 0 does. No text of either is copied |
| 2026-12-21 and 12-22 (T2, D637) | Intel SDM, the same edition · ACL2 x86isa, the vendored tree | RDTSC, RDTSCP, CPUID, RDRAND, RDSEED and XGETBV (Vol. 2A 3-203, Vol. 2B 4-554 to 4-562, Vol. 2D 6-36) · `instructions/{time,cpuid,rand}.lisp` and `machine/{other-non-det,inst-listing}.lisp`, read BY HAND | Intel copyright · © 2015 Regents of the Univ. of Texas (BSD-3) | The six frames of D637 §3, and that x86isa's RDRAND writes RSI whatever its operand is. No text of either is copied |
| 2026-12-23 (D692) | Rattle's x86 model, commit `3237c149` for the runs; its default branch for the reading | run on hosted machines; `Chip/Estimates.lean`, `Config/ChipResult.lean` and `docs/CLAIM.md` read BY HAND, to learn how it answers the approximate instructions | © 2026 Anthropic PBC (Apache-2.0) | No rule and no row. Its tables for the reciprocals are fitted to processors, so its agreement there is said to be no reading of the manual |

⚠️ **The second row is a MECHANICAL reading and is logged as one entry, not 3063.** Rule 2 asks for
every file consulted for a semantic rule; these files were consulted for a CLASSIFICATION, by a script
whose source is in this repository and whose output is regenerated in CI. The audit unit is the script,
not the file list — the file list is `semantics/` at the named commit, and `scripts/setup_k_roster.sh`
fetches exactly it.

## Reports to upstream sources

A defect this repository found in a source it executes is reported to that source's own tracker, and recorded here.

| filed | source | report | what it says | where the evidence is |
|---|---|---|---|---|
| 2026-10-11 | ACL2 x86isa, `machine/instructions/bit.lisp` (read at acl2 `c8897a34d3ef`) | [acl2/acl2#2066](https://github.com/acl2/acl2/issues/2066) | BT/BTS/BTR/BTC with a memory bit base and a negative register offset select bit `(mod (abs off) 8)`; the SDM selects `off AND 7`. Four sites. `sail-x86-from-acl2` inherits it at one site (`model/bit.sail`), reported there as [rems-project/sail-x86-from-acl2#7](https://github.com/rems-project/sail-x86-from-acl2/issues/7). A fifth processor (AMD EPYC 9V74) was added to #2066 as a comment the same day. | D331 (the model, and the per-state declared divergence) and D333 (the silicon referee) in `docs/DECISIONS.md` |
