#!/usr/bin/env python3
"""artifact/README.md tells a reviewer what each command prints. This holds that text to what the image printed.

Why it exists: the image of run 45587612290 was built, run and measured, and the README inside it still gave the figures of the image
before it: another case count for both tables, another declaration count, another job count. Every step of the workflow was green,
because no step read the README.

Five figures are read out of the README and out of the logs, each by a pattern of its own. A pattern must match at least once on each
side, and every match on one side must give the same value:
  jobs          "Build completed successfully (N jobs)"
  declarations  the axiom gate's CLEAN line, "every one of the N declarations"
  suite         the whole suite's case count, `cases=N` on the comparer's own line
  main          the main table's line, every field of it
  absent        the declared divergences that belong to the further tables and so do not occur in the main one

usage: python3 artifact/check_expected.py README LOG [LOG ...]     rc 0 all five agree, 1 a figure differs, 2 a figure could not be read
       python3 artifact/check_expected.py --readme-only README     the README alone: each of the five can be read, with one value. The workflow
                                                                   asks this first, because the logs take 40 minutes (a smoke test had
                                                                   given `jobs` a second value, and only the last step would have said so)
No log and no --readme-only is a usage error (rc 2): a list of logs that came out empty is not a clean page.
It does not read the README's times, sizes or hashes, nor its smoke test (artifact/check_smoke.py does).
"""
import argparse
import re
import sys

FIELDS = r"matched=\d+ explained=\d+ unexplained=\d+ oracle-divergence=\d+ oracle-leaks=\d+ missing=\d+"
WANT = {   # name: (the README's pattern, the logs' pattern)
    "jobs": (r"Build completed successfully \((\d+) jobs\)", r"^Build completed successfully \((\d+) jobs\)"),
    "declarations": (r"declaration count it read \(([\d,]+) at the pin", r"^axiom-gate: CLEAN\b.*?every one of the (\d+) declarations"),
    "suite": (r"the whole suite, which has ([\d,]+) cases", r"^cases=(\d+) " + FIELDS),
    "absent": (r"reason: (\d+) declared divergences", r"^MEASURE main-table divergences-not-in-it=(\d+)$"),
    "main": (r"^(cases=\d+ " + FIELDS + r")$", r"^MEASURE main-table compare rc=\d+ (cases=\d+ " + FIELDS + r")"),
}


def one(pattern, text, what):
    """the single value the pattern reads in the text; a list of the values otherwise"""
    got = sorted({m.replace(",", "") for m in re.findall(pattern, text, re.M)})
    if len(got) != 1:
        print(f"UNREAD {what}: {len(got)} different values {got}, want exactly one")
        return None
    return got[0]


def main():
    ap = argparse.ArgumentParser(description="hold artifact/README.md's expected output to the logs of the image")
    ap.add_argument("--readme-only", action="store_true", help="read the README and no log")
    ap.add_argument("readme")
    ap.add_argument("logs", nargs="*")
    a = ap.parse_args()
    if a.readme_only == bool(a.logs):
        ap.error("give the logs, or --readme-only and no log")
    readme = open(a.readme, encoding="utf-8").read()
    logs = "\n".join(open(p, encoding="utf-8", errors="replace").read() for p in a.logs)
    rc = 0
    for name, (in_readme, in_log) in WANT.items():
        if not a.logs:
            says = one(in_readme, readme, f"{name} in the README")
            rc = 2 if says is None else rc
            continue
        says, printed = one(in_readme, readme, f"{name} in the README"), one(in_log, logs, f"{name} in the logs")
        if says is None or printed is None:
            rc = 2
        elif says != printed:
            print(f"DIFFERS {name}: the README says {says}\n        {' ' * len(name)}  the image printed {printed}")
            rc = max(rc, 1)
        else:
            print(f"ok      {name}: {says}")
    print("check_expected: " + ("" if a.logs else "the README alone: ") + ("CLEAN" if rc == 0 else f"FAILED (rc {rc})"))
    return rc


if __name__ == "__main__":
    sys.exit(main())
