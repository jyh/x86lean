# x86lean — artifact for the CAV 2027 tool paper

This artifact is the x86lean repository at `6a12679`, the commit the paper names, with commits above it that change text
and checks only: in the Lean files, comments and one printed note; no test vector, and no expected result. What they change:

- **What the repository says about decoding.** At `6a12679` several pages say that Intel XED produces the syntax trees. No output of XED
  was ever used: the trees are written by hand, and their bytes are clang's. Corrected in `README.md`, `TRUSTBASE.md`, `PROVENANCE.md`,
  `docs/`, the comments of three Lean files, the note that `Main.lean` prints under the coverage table, and the two scripts that repeat or check the sentence.
- **Two more sentences of `README.md`**: which faults are modelled, and that processors referee the rows x86isa cannot carry.
- **This file**, and a check on it: `artifact/check_expected.py`, which the workflow runs to hold the expected output below to what the image prints.

`git diff 6a12679 HEAD`, inside the image, shows every changed line.

It is packaged as a `linux/amd64` Docker image. The image contains the Lean toolchain the repository names, and the reference model the differential
validation runs against, already built: ACL2 at commit `c8897a34`, with the `x86isa` books certified. Everything in it
comes from public sources. Nothing in it needs a credential.

## What it reproduces

| Paper claim | Command (inside the container) | Expected output |
|---|---|---|
| The whole Lean tree builds | `bash artifact/measure.sh` | `lake-build rc=0 … lean_errors=0`, "Build completed successfully (86 jobs)" |
| The axiom gate passes (the policy is in `TRUSTBASE.md`) | `bash scripts/axiom_gate.sh` | its CLEAN line, with the declaration count it read (6,577 at the pin; 26 to 37 s on a built tree; in a fresh container it builds first, 176 s in the clean-machine read) |
| The differential validation (Sect. 4.1) | `bash artifact/measure-diff.sh` | the main-table line, below |
| Every published figure re-derives at its commit | `python3 scripts/check_claims.py` | `check_claims: CLEAN` (3 to 6 s). It needs the repository's full history, because it re-derives each figure at the commit it names; the image carries it. |

The main-table line the differential step must print, which is the record the paper cites
(`docs/DIFFERENTIAL-P2-BATCH49.md`):

```
cases=114224 matched=90356 explained=34407 unexplained=0 oracle-divergence=1399 oracle-leaks=0 missing=0
```

`measure-diff.sh` first runs the whole suite, which has 138,424 cases (the main table, its VEX twins, and the further
tables). It then splits out the main table, the population the paper counts, using the method the records state
(`artifact/main_table.py`). That split's compare exits 1 for one expected reason: three declared divergences, two of
MMX and one of VEX.256, belong to the further tables, so they do not occur in it. The script prints them by name.

## Host requirements

- **Architecture:** an x86-64 host runs the image natively. On Apple silicon or another ARM host, Docker runs it under amd64 emulation. Under QEMU on a 4-core arm64 machine the cold
  Lean build took 1 h 21 min to 1 h 29 min in four runs, more than ten times the native time. The differential under emulation has not been measured,
  and Docker Desktop's Rosetta path on Apple silicon has not been measured either.
- **Memory:** 8 GB is enough. The largest single process measured 2.81 GB.
- **Cores:** 2 or more. The times below were measured on 4 cores, with Lean limited to 2 threads.
- **Disk:** about 1.6 GB for the compressed image, and several times that once it is loaded.
- **Network:** none after the image is loaded.

## Per-step times

Measured on a hosted GitHub `ubuntu-latest` runner (4 cores, 16 GB) with `LEAN_NUM_THREADS=2`.

| Step | Time |
|---|---|
| `docker load` of the image (1.59 GB compressed) | 27–41 s |
| Cold Lean build (`artifact/measure.sh`) | about 5–8 min on the native runs measured (5:01 to 8:00, the slowest in the clean-machine read, run 44017099389); 1 h 21 min to 1 h 29 min under QEMU on arm64 |
| The full differential with its main-table split (`artifact/measure-diff.sh`) | 15–27 min (the script's own total read 900 to 1606 s over seven runs). Most of the spread is in two stages: the Lean build it starts with (307 to 477 s) and the kernel-cost readings at the end (510 to 750 s), which are not a verdict; those two ranges are from the five runs that print stage times. A step still printing `MEASURE diff-stage` lines has not hung. |
| Building the image from source, if you choose to | 27–44 min, of which 25–40 is certifying x86isa (five runs) |

The whole reproduction takes well under the call's 8-hour bound, so no reduced subset is provided: the artifact runs
everything.

## What it does not reproduce, and why

- **The processor probe (Sect. 5.3).** `hwprobe/` runs rows derived from the manual on real AMD and Intel processors.
  That needs those processors, so a reviewer on another machine cannot rerun it. What the artifact does check: the probe
  rows are in the repository, and `decide` checks the model against the same rows
  inside the Lean build above, so that part runs on any host.
- **Timing figures.** Kernel-cost readings depend on the machine. The ones the paper quotes name the machine they were
  taken on.

## Getting the image

The image is one file, `x86lean-artifact.tar.gz`, about 1.6 GB. A file cannot carry its own hash, so this README, which is
inside the image, does not give one.

- **Archive (permanent):** the image's record on Zenodo. [10.5281/zenodo.24424611](https://doi.org/10.5281/zenodo.24424611) always
  leads to its newest version, and the paper's Data Availability section names the version to use. The record's page gives the
  file's SHA-256, the workflow run that built it, and the commit.
- **Provenance:** the file was built by `.github/workflows/artifact-image.yml`. That run prints the file's SHA-256 too, on its
  line `MEASURE image-tar-gz sha256=`.

Check the file before loading it: `sha256sum x86lean-artifact.tar.gz` must print the SHA-256 on the record's page.

## Running it

```
docker load < x86lean-artifact.tar.gz
docker run --rm x86lean-artifact bash artifact/measure.sh
docker run --rm x86lean-artifact bash artifact/measure-diff.sh
```
