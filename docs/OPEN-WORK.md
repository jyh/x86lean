# x86lean: open work

What is still to do in this repository, for a reader from outside. What is done, and why, stands in [DECISIONS.md](DECISIONS.md). What the
claims rest on, and what they leave out, stands in [TRUSTBASE.md](../TRUSTBASE.md) and [EVIDENCE.md](EVIDENCE.md).

## Open

- **A newer x86isa.** The comparison runs against one fixed commit of ACL2 x86isa (`scripts/oracle_revision.txt`), and our pages say what
  that commit does. x86isa has moved on since then. The comparison has not been run against a newer commit.
- **The second model has no column in EVIDENCE.md.** The rows of 121 processor programs were run on a second Lean model of x86 (D692). The
  scripts of that run stand under the tag `second-model-outputs-2026-12-24` and not in this tree, so no script here can write the column.
- **Numbers in the design notes.** The figures of the README and of the paper have gates (`scripts/check_readme_snapshot.py`,
  `scripts/check_claims.py`), and so have the figures of `docs/TACAS-*.md` that `docs/CLAIMS.tsv` lists. The rest of those notes, and the
  other design notes, have figures that no gate reads. They speak of the day they were written.
- **Which source leans on which.** `docs/source-roles.tsv` says what each outside source is used for. No column says which of them is made
  from another: Sail's x86 model was translated from ACL2's, so the two are not two witnesses.
- **A list that is copied by hand.** `scripts/check_private_paths.py` holds a list of directory names from outside this repository. A name
  that is newer than the date it prints is not watched.

## Put off by a ruling

- **K as a second oracle** (2026-09-05). It was not built, on the condition that the gap is printed beside every number of coverage. Since then
  real processors read the rows that x86isa refuses, and EVIDENCE.md says for each form which of the two it stands on.

## Where an item number leads

Many comments and decisions name an item of this list: "QUEUE item 4b", "QUEUE PORT-1", "PUB-1". They mean the list as it was until
2026-12-24, which is kept whole in [QUEUE.md](QUEUE.md). It is a record, and nobody keeps it up to date.
