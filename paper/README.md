# paper/ — the x86lean semantics paper

`x86lean-semantics.tex` is the source of the semantics paper (LNCS format). Its framing was ruled on 2026-09-12 and is
recorded in `docs/TACAS-PRICING.md` §2.1: a validated executable semantics, with the Hoare logic left to a second paper.

Every number, and every claim about another system, carries a `\src{...}` comment naming the file in
this repository it was taken from. The macro expands to nothing in the PDF, so the sources travel with
the text and never print.

Build:

```
cd paper && tectonic x86lean-semantics.tex
```

The PDF is a build product and is not tracked.

## What each section is written from

| section | register |
|---|---|
| Abstract · 1 Introduction · 9 Limitations and Conclusion | the sections they summarise; no new figures |
| 2 Architecture | `X86/State.lean`, `X86/Coverage.lean`, `TRUSTBASE.md`, `docs/COVERAGE.md` |
| 3 The Semantics by Example, and the appendix of further listings | `X86/State.lean`, `X86/Semantics.lean`, `X86/Flags.lean`, `X86/Theorems.lean`; each listing is generated from its source by `scripts/check_listings.py` and compared with it in CI |
| 4 Undefined Behaviour | `docs/TACAS-G2-SECTION-DRAFT.md`, D5 D6 D20 D52 D213 D226 |
| 5 Differential Validation: the harness, the two origins | `Main.lean`'s comparator, `docs/DIFFERENTIAL-P2-BATCH22.md`, `docs/TACAS-G1-POSITIONING.md` 1c.7 |
| 5 Differential Validation: where the reference model is not the specification | D91 D108 D115, `docs/P2-ROSTER.md` |
| 6 Gated Claims | `scripts/claimed_forms.py`, `docs/CLAIMS.tsv`, D201 D202 D213 D214 |
| 7, on programs and the rules for them | `docs/P2-PROOF-INTERFACE.md`, `X86/Program.lean`, `Tests/Program.lean`, D217 D234 |
| 8 Related Work | `docs/TACAS-G1-POSITIONING.md`, `docs/TACAS-G6-RELATED-WORK.md`, D222 D223 D246 |

## Where it is published

The paper is dated publicly by the repository's Zenodo record (concept DOI 10.5281/zenodo.23105272); each dated release
mints a new version of the record, never a replacement. The releases of 2026-11-21 (`artifact/README.md`) and 2026-11-25
(its release text) are the snapshots of its CAV 2027 artifact.

## Kept from the deadline of 2026-10-15

Two lists of that time, as they were written; neither is a plan now.

### The call (read 2026-09-12, `docs/TACAS-PRICING.md` §3a)

Deadline **2026-10-15**; **18 pp excluding bibliography**, llncs; a **data availability statement is
mandatory** (drafted on the case-study arm; it names acl2@c8897a34, pinned by D218). ⚖️ The category is **ruled: case-study** (not double-blind; council 2026-09-13, `docs/TACAS-PRICING.md` §3a),
so the draft does no anonymization. *(This read "is the Captain's; the draft proceeds on the recommendation" until 2026-09-15.)* No arXiv posting ~2 weeks either side of the deadline.

### What was owed before it

- Every `.bib` entry fetched by DOI from the registrar, never copied from G6 (D214: 3 of G6's 8 rows
  disagreed with their own DOI's record). Done for every DOI entry in the file on 2026-09-12. ✅ The SDM
  entry carries its order number (325462-092US, read on the PDF's cover) and URL since 2026-09-13 (D236); the
  Myreen FMCAD 2012 record was taken from the author's page and bibtex (D222). ✅ **Re-read 2026-09-15 (D249)** against Crossref and
  each paper's own footer: Goel is cited as its EPTCS 249 publication, the two PACMPL entries carry their article numbers
  (Armstrong's "1--31" did not locate the article; libLISA's "333--361" was Crossref issue pagination absent from the PDF), and
  the four repository entries carry sort keys. ✅ **The TACAS 2007 LNCS volume is 4424 (D301)**, read from the Library of Congress MARC record (LCCN 2007922076, field 830), because Crossref carries no volume for the chapter or the book DOI and Springer's page is behind a bot check. *This item read "the TACAS 2007 LNCS volume is still unverified" until 2026-09-25.* *This item read "the SDM entry
  needs its order number and URL; the Myreen FMCAD 2012 record needs a browser" until 2026-09-13.*
- ✅ **CLOSED 2026-09-13 (D237): which Goel work to cite for x86isa's design (D214).** Keep the arXiv note
  (`goel-x86isa`, read; cited since D249 as its EPTCS 249 publication, the same text) + `x86isa-repo`; cite NEITHER the dissertation NOR the Springer chapter, both UNREAD.
  **The question dissolved rather than being decided:** §3's undefined-bit table says *"Each row was read at the
  project's own source"*, and x86isa's row cites `create-undef`, `encapsulate` and the seed counter — source-level
  facts in a BSD-3 repo we hold. §2 merely NAMES the model. So no §2/§3 claim ever rested on a Goel text.
  ⚠️ Reopens only if the draft adds a claim about x86isa's design RATIONALE (why, not what) — source code is
  silent on why. Read routes measured, not assumed: Springer `10.1007/978-3-319-48628-4_8` is paywalled
  (Crossref confirms the record; TDM licence only); the UT dissertation is unreachable because **the whole UT
  Austin estate 403s this box** — a fact about our network, not about the work's availability.
- ✅ **Figures written as words were censused 2026-09-25 (D302):** 195 number words, five measured figures given rows; the rest are
  constants, the text's own structure, or quotations.
- Every number moved into `docs/CLAIMS.tsv` at the submission sha, so artifact evaluation reproduces
  it with one command (G5). §4.3's ceiling and packed-shift figures are there now (pinned `d7dbd58`). *The packed-shift record rows read
  `p2_batch13_*` and cited a different batch's record until 2026-09-15 (D249); the file number and the batch number are two counters.*
- ✅ A number in the `.tex` IS checked against the row its `\src` cites, when it cites one:
  write `docs/CLAIMS.tsv[id, id]` inside the marker, and `scripts/check_claims.py` (in CI) requires
  each cited value in the prose since the previous marker (D216). ⚠️ A number with no such citation
  is NOT checked. Before submission, every number in the paper should carry one. ✅ **Censused 2026-09-25 (D301):** of 122 digit-numbers in the prose, the six measured ones that had no row now have one; the 27 left are constants, versions and quotations. ⚠️ Numbers written as words were not censused.
