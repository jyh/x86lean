# x86lean — artifact for the CAV 2027 tool paper

This artifact is the x86lean repository at `6a12679`, the commit the paper names, with commits above it that change text
and checks only: in the Lean files, comments and one printed note; no test vector, and no result of a run. What they change:

- **What the repository says about decoding.** At `6a12679` several pages say that Intel XED produces the syntax trees. No output of XED
  was ever used: the trees are written by hand, and their bytes are clang's. Corrected in `README.md`, `TRUSTBASE.md`, `PROVENANCE.md`, `CLAUDE.md`,
  `docs/`, the comments of three Lean files, the note that `Main.lean` prints under the coverage table, and the two scripts that repeat or check the
  sentence. The draft of the paper in `paper/` is the one at `6a12679` and still has the old sentence.
- **Sentences of `README.md` and `TRUSTBASE.md` that were behind the repository**: which faults are modelled, which instructions a processor
  referees and which are out of scope, `xchg` at memory, and what CI does with kernel time.
- **This file**, whose expected output at `6a12679` was still an earlier build's; the scripts and the workflow that measure it; and a check on it:
  the workflow holds the expected output below to what the image prints (`artifact/check_expected.py`, `artifact/check_smoke.py`).

`git diff 6a12679 HEAD`, inside the image, shows every changed line.

It is packaged as a `linux/amd64` Docker image. The image contains the Lean toolchain the repository names, and the reference model the differential
validation runs against, already built: ACL2 at commit `c8897a34`, with the `x86isa` books certified. Everything in it
comes from public sources. Nothing in it needs a credential.

## What it reproduces

| Paper claim | Command (inside the container) | Expected output |
|---|---|---|
| The whole Lean tree builds | `bash artifact/measure.sh` | `lake-build rc=0 … lean_errors=0`, "Build completed successfully (86 jobs)" |
| The axiom gate passes (the policy is in `TRUSTBASE.md`) | `bash scripts/axiom_gate.sh` | its CLEAN line, with the declaration count it read (6,577 at the pin). It takes 26 to 37 s on a built tree. In a fresh container it builds first. |
| The differential validation (Sect. 5.1) | `bash artifact/measure-diff.sh` | the main-table line, below |
| Every figure in the repository's manifest, `docs/CLAIMS.tsv`, re-derives at the commit it names | `python3 scripts/check_claims.py` | `check_claims: CLEAN — 113 published claim(s) re-derived and matching` (2 to 6 s). |

**The manifest is not the paper's.** `docs/CLAIMS.tsv` and the draft in `paper/` are the ones at `6a12679`. They quote an earlier record than the paper's: for
example 109,208 cases, at commit `6f85116`, where the paper has 114,224. The figures of the paper's differential validation are the
differential step's, below. The paper's own manifest is `docs/CLAIMS.tsv` at the commit of the repository that holds the paper's source.

The main-table line the differential step must print, which is the record the paper cites
(`docs/DIFFERENTIAL-P2-BATCH49.md`):

```
cases=114224 matched=90356 explained=34407 unexplained=0 oracle-divergence=1399 oracle-leaks=0 missing=0
```

`measure-diff.sh` first runs the whole suite, which has 138,424 cases (the main table, its VEX twins, and the further
tables), and prints that run's line, which starts `cases=138424`. It then splits out the main table, the population the paper counts, using the
method the records state (`artifact/main_table.py`), and prints the line above after the words `MEASURE main-table compare rc=1`.

**Three things look like failures and are not.**

- `MEASURE main-table compare rc=1`, with `⛔ DECLARED ORACLE DIVERGENCES THAT DID NOT OCCUR` after it. The split's compare exits 1 for one expected
  reason: 8 declared divergences, two of MMX (`pmaddwd`) and six of VEX.256 (`vandps`), belong to the further tables, so they do not
  occur in the main table. The script prints them by name.
- `⛔ kernel-cost gate FAILED`. These are readings of the Lean kernel's time against ceilings that were retired as a gate; the line after says so.
- Silence. The Lean build prints nothing until it ends, and the last stage, the kernel-cost readings, is silent for 7 to 13 minutes.

The verdicts are `MEASURE diff-total rc=0` and `unexplained=0`.

## Host requirements

- **Architecture:** an x86-64 host runs the image natively, and we recommend one. On Apple silicon, Docker Desktop runs it under amd64 emulation. On an
  ARM Linux host, QEMU's handlers must be installed first (`docker run --privileged --rm tonistiigi/binfmt --install amd64`). Docker prints a warning about
  the platform on both. Under QEMU on a 4-core arm64 machine the cold Lean build took 1 h 6 min to 1 h 29 min in nine runs, about 8 to 17 times the
  native time. The differential under emulation has not been measured, and Docker Desktop's Rosetta path on Apple silicon has not been measured either.
- **Memory:** measured on 16 GB machines only. The largest single process of the Lean build used 3.0 GB, with Lean limited to 2 threads. The
  differential's own memory was not measured. We expect 8 GB to be enough and have not tested it.
- **Cores:** the times below were measured on 4 cores, with Lean limited to 2 threads.
- **Disk:** about 1.6 GB for the compressed image, and several times that once it is loaded.
- **Network:** none after the image is loaded (and, on an ARM Linux host, the handlers installed), but for one line of one step. `scripts/check_claims.py`
  re-derives 113 figures, and one of them, `k_undef_files`, counts files of the K semantics: it clones that public repository and requires its
  newest commit to be the pinned one, as it was on 2026-12-23. Without a network, or once that repository has a newer commit, that figure reads `FAIL`,
  the other 112 match, and the script exits 1.

## Per-step times

Measured on hosted GitHub `ubuntu-latest` runners (4 cores, 16 GB) with `LEAN_NUM_THREADS=2`. Each range is over every run up to 2026-12-21.

| Step | Time |
|---|---|
| `docker load` of the image (1.6 GB compressed) | 27–41 s |
| Cold Lean build (`artifact/measure.sh`) | 4:31 to 8:00 min natively; 1 h 6 min to 1 h 29 min under QEMU on arm64 |
| The full differential with its main-table split (`artifact/measure-diff.sh`) | 15–27 min (900 to 1606 s over 14 runs). Most of the spread is in two stages: the Lean build it starts with (269 to 477 s) and the kernel-cost readings at the end (421 to 750 s). |
| Building the image from source, if you choose to | 25–44 min, of which 22–41 is certifying x86isa (14 runs) |

On an x86-64 host the whole reproduction takes well under the call's 8-hour bound, so no reduced subset is provided: the artifact runs
everything.

## What it does not reproduce, and why

- **The processor probe (Sect. 5.3).** `hwprobe/` runs rows derived from the manual on real AMD and Intel processors.
  The paper's readings are of particular processors, so they cannot be repeated here. On an x86-64 host the probe itself can be built in the container
  and run on your own processor, with the commands of `.github/workflows/hwprobe.yml`; we have not measured that path. What the artifact does check: the scripts that derive the rows are in
  `hwprobe/`, and for the forms that x86isa refuses, `decide` checks the model against the same rows inside the Lean build above, so that part runs on
  any host. The rows of the bit-string instructions, and rows that the differential also carries, are not repeated in the build. The alignment rows of Sect. 5.3
  were added after this commit and are not in the image.
- **Timing figures.** Kernel-cost readings depend on the machine. The ones the run prints are not a verdict.

## An error of the model that this run does not show

Found on 2026-12-23, after the paper's commit: when XADD's register is also the base or the index of its memory operand, as in `xadd %rbx, (%rbx)`, the
model writes the register first and stores the sum at the address that the new value makes. The manual and x86isa store it at the old one. XCHG has the
same error when the syntax tree names the register first and the memory operand second. No vector of the differential has this shape, so all its figures
stand and none of them could have shown it. The commits in this image change no semantics, so the error is in the image as it is at `6a12679`.
The repository's decision note D676 has the account and the cure.

## Getting the image

The image is one file, `x86lean-artifact.tar.gz`, about 1.6 GB. A file cannot carry its own hash, so this README, which is
inside the image, does not give one.

- **Archive (permanent):** the image's record on Zenodo. [10.5281/zenodo.24424611](https://doi.org/10.5281/zenodo.24424611) always
  leads to its newest version. The version whose page names this file's SHA-256 and its commit is the one this README describes.
- **Provenance:** the file was built by `.github/workflows/artifact-image.yml`. That run prints the file's SHA-256 too, on its
  line `MEASURE image-tar-gz sha256=`.

Check the file before loading it: `sha256sum x86lean-artifact.tar.gz` (or `shasum -a 256`) must print the SHA-256 on the record's page.

## Smoke test (about two minutes)

Five commands show that the image loads, that Lean and the reference model start, and that a first part of the model builds:

```
docker load < x86lean-artifact.tar.gz
docker run --rm x86lean-artifact lean --version
docker run --rm x86lean-artifact lake build X86.Semantics
echo '(include-book "projects/x86isa/top" :dir :system)' | docker run --rm -i x86lean-artifact vendor/acl2/saved_acl2
docker run --rm x86lean-artifact python3 scripts/check_claims.py
```

What each must print, and how long it took in one run of these five lines, on a hosted x86-64 machine with 4 cores (with an earlier build,
which differs from this one in this file and its checks only). The workflow that builds the image runs them on the file it keeps, and holds what they
print to this list (`artifact/check_smoke.py`).

1. `Loaded image: x86lean-artifact:latest` (40 s)
2. `Lean (version 4.32.0-rc1, ...)` (15 s, most of it the first start of a container)
3. warnings of a naming linter, then a last line that begins `Build completed successfully` and counts 12 jobs, a part of the tree (20 s, with as many
   threads as the machine has; on a machine with little memory put `-e LEAN_NUM_THREADS=2` after `--rm`)
4. ACL2's banner and a summary of the book, a screen or two; it ends with `"/x86lean/vendor/acl2/books/projects/x86isa/top.lisp"` and, after a prompt, `Bye.`
   Nowhere `ACL2 Error` and nowhere `Uncertified`: with a book that is missing, or that has no certificate, ACL2 names the path,
   ends in the same way and exits with 0 (10 s)
5. `check_claims: CLEAN — 113 published claim(s) re-derived and matching` (4 s; one of the figures needs the network, see above)

## Running it

```
docker load < x86lean-artifact.tar.gz
docker run --rm x86lean-artifact bash artifact/measure.sh
docker run --rm x86lean-artifact bash artifact/measure-diff.sh
docker run --rm x86lean-artifact python3 scripts/check_claims.py
```

Each `--rm` container starts from the unbuilt tree, so a step that needs the build builds again. To build once, open a shell and give the commands of the
table there, `measure.sh` first:

```
docker run --rm -it x86lean-artifact bash
```

To build the image from source, from a full clone of the repository at this commit (it needs the network):

```
docker build --platform linux/amd64 -f artifact/Dockerfile -t x86lean-artifact .
```
