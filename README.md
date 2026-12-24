# x86lean beside a second x86 model: the outputs of four runs

These are the raw outputs behind decision D692 of [x86lean](https://github.com/jyh/x86lean) (`docs/DECISIONS.md`). They stand here, on a tag and apart from the source tree, because the hosting service deletes the outputs of a run after some days. This tree shares no history with the source and holds no part of the model.

The second model is `x86-model` of [Rattle](https://github.com/anthropics/rattle), Apache-2.0, at commit `3237c1496bb7566637d2bacf51c67d8c984d4e56`. The lab fetched it and built it on hosted machines. Nothing of it is copied here; what it printed is.

**What this is good for.** It is a check against slips: a typing error in one of the two models, or in a wanted result, would show unless both sides made it. It is not a second witness for what a processor does, because both models come from the same manuals.

| directory | what ran | run | date (UTC) | lab commit | source of the cases or programs |
|---|---|---|---|---|---|
| `cases/` | single instructions from given states, x86lean's answers beside the model's | 51142736784 | 2026-12-22 | `d2646cf6` | x86lean at `30c60826` |
| `programs-73/` | the probe programs, processor and model; here the programs that print a summary line | 51433381598 | 2026-12-23 | `98099796` | `hwprobe/` at `9e32c8ef` |
| `programs-39/` | the other programs of the same build, by their whole output | 51437563220 | 2026-12-23 | `b8a352d0` | the same |
| `programs-9/` | nine programs that the first two runs left out without a word | 51577664498 | 2026-12-24 | `e19eb177` | the same |

`MACHINES.tsv` names the processor of each part, from the logs of the runs. `lab/` holds the workflows and scripts that made these files, as they ran.

## The counts

`python3 count.py` counts all of this again from the files and `python3 count.py --check` refuses if a line below is not what it finds.

```counts
cases: 7960 on 1996 vectors, 7952 of them on 1988 vectors with four states each; 7807 agree, in 153 both refuse, 0 differ; with a wrong rip planted, 1958 vectors differ
programs-73, leg 0, AMD EPYC 7763: 112 programs, 50 need a feature that it lacks; 54 print a summary and agree, 17703 rows, 0 different; 19 of 19 plants red on the same rows on both
programs-73, leg 1, Intel Xeon 6975P-C: 112 programs, 0 need a feature that it lacks; 73 print a summary and agree, 23048 rows, 0 different; 35 of 35 plants red on the same rows on both
programs-73, leg 2, AMD EPYC 9V74: 112 programs, 0 need a feature that it lacks; 73 print a summary and agree, 23048 rows, 0 different; 34 of 35 plants red on the same rows on both, 1 ran out of time on the model
programs-73, leg 3, AMD EPYC 9V45: 112 programs, 0 need a feature that it lacks; 73 print a summary and agree, 23048 rows, 0 different; 35 of 35 plants red on the same rows on both
programs-73, leg 4, AMD EPYC 9V74: 112 programs, 0 need a feature that it lacks; 73 print a summary and agree, 23048 rows, 0 different; 35 of 35 plants red on the same rows on both
programs-73, leg 5, AMD EPYC 9V74: 112 programs, 0 need a feature that it lacks; 73 print a summary and agree, 23048 rows, 0 different; 34 of 35 plants red on the same rows on both, 1 ran out of time on the model
programs-73, leg 6, Intel Xeon Platinum 8370C: 112 programs, 0 need a feature that it lacks; 73 print a summary and agree, 23048 rows, 0 different; 35 of 35 plants red on the same rows on both
programs-73, leg 7, Intel Xeon Platinum 8573C: 112 programs, 0 need a feature that it lacks; 73 print a summary and agree, 23048 rows, 0 different; 35 of 35 plants red on the same rows on both
programs-39, part 0a, AMD EPYC 9V45: 14 programs, 14 lines differ, each printing CPUID or XCR0
programs-39, part 0b, AMD EPYC 9V74: 14 programs, 14 lines differ, each printing CPUID or XCR0; bitstr_probe stopped by the clock after 2340 of 2946 lines, the same until there
programs-39, part 1a, AMD EPYC 9V74: 13 programs, 13 lines differ, each printing CPUID or XCR0
programs-39, part 1b, AMD EPYC 9V74: 13 programs, 13 lines differ, each printing CPUID or XCR0
programs-39, part 2a, AMD EPYC 9V45: 12 programs, 14 lines differ, each printing CPUID or XCR0
programs-39, part 2b, Intel Xeon 6975P-C: 12 programs, 14 lines differ, each printing CPUID or XCR0
programs-39 together: 39 programs, 15846 rows with a verdict of their own; 3 of them print readings and no verdict, 1466 lines
the two runs together: 112 programs
programs-9, leg 0, AMD EPYC 9V74: 9 of 9 programs asked, all agree, 1626 rows, 0 different, each plant red on the same one row on both; 4 lines differ, each printing CPUID or XCR0
programs-9, leg 1, AMD EPYC 7763: 8 of 9 programs asked, all agree, 1614 rows, 0 different, each plant red on the same one row on both; 3 lines differ, each printing CPUID or XCR0
programs-9, leg 2, AMD EPYC 7763: 8 of 9 programs asked, all agree, 1614 rows, 0 different, each plant red on the same one row on both; 3 lines differ, each printing CPUID or XCR0
programs-9, leg 3, AMD EPYC 9V74: 8 of 9 programs asked, all agree, 1614 rows, 0 different, each plant red on the same one row on both; 3 lines differ, each printing CPUID or XCR0
programs-9, leg 4, Intel Xeon 6973P-C: 9 of 9 programs asked, all agree, 1626 rows, 0 different, each plant red on the same one row on both; 4 lines differ, each printing CPUID or XCR0
programs-9, leg 5, AMD EPYC 7763: 8 of 9 programs asked, all agree, 1614 rows, 0 different, each plant red on the same one row on both; 3 lines differ, each printing CPUID or XCR0
programs-9 together: 9 programs, 1626 rows; designed_evexk needs AVX-512 and was asked on 2 machines
```

## What these files do not show

- **Undefined results are not compared.** Where x86lean marks a result undefined, `cases/compare.py` leaves it out; a probe program judges only what the manual defines. `int_probe`, one of the 73, prints undefined flags too, and those lines can differ although every row agrees.
- **The eight vectors with one state** are AVX-512 forms whose answers were worked out by hand from the rules and not by x86lean.
- **737 of the 23,048 rows could agree with themselves.** `evexkw_probe` (362 rows), `evexkv_probe` (226) and `evexlo_probe` (149) run two forms of an instruction and compare them with each other, so on the model both sides are the model's.
- **`programs-73/` keeps counts, not outputs.** The lab kept the summary, the names of the rows that failed and a few lines for each program.
- **For the approximate reciprocals** (`bound_probe`, `evexbound_probe`) the model has tables fitted to processors, by its own documentation. That the outputs are equal says that the fit is good, and nothing about the manual.
- **The run of the cases is marked failed** by the hosting service. The comparison had ended; a later step, which asked Lean's kernel to check one instruction of the model, failed.
- The nine programs were meant to be in the first two runs. The lab ran what stood in a directory and compared it with no list, so nothing went red. The last run asks a closed list, where a program without an answer is red.

Licence: Apache-2.0, as x86lean (`LICENSE`).
