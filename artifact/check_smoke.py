#!/usr/bin/env python3
"""The smoke test of artifact/README.md: runs its five command lines as they stand there, and holds what each prints to the list below them.

The lines are the first fenced block under "## Smoke test"; the list is the numbered items after it, item N for line N. What an item
wants is read from the item itself, before its time "(NN s": every text in backquotes ("..." in one stands for anything), and "counts N jobs"
as "(N jobs)". A line that exits with another code than 0 is a failure whatever it printed. The times are printed and held to nothing.

usage: python3 artifact/check_smoke.py README                 run in the directory that holds x86lean-artifact.tar.gz; needs docker, and the
                                                              network for one figure of the last line. rc 0 as the README says, 1 not so
       python3 artifact/check_smoke.py --readme-only README   runs nothing: is there an item with something to look for, for each line?
                                                              rc 2 if not (either form)
"""
import argparse
import re
import subprocess
import sys
import time


def read(text):
    """[(command, [regular expression, ...]), ...] from the README's text, or None with the reason printed"""
    m = re.search(r"^## Smoke test.*?^```\n(.*?)^```\n(.*?)(?=^## |\Z)", text, re.M | re.S)
    if not m:
        print("UNREAD: no fenced block under '## Smoke test'")
        return None
    commands = [c for c in m[1].splitlines() if c.strip()]
    items = re.findall(r"^(\d+)\. (.*?)(?=^\d+\. |^$|\Z)", m[2], re.M | re.S)
    if not commands or [int(n) for n, _ in items] != list(range(1, len(commands) + 1)):
        print(f"UNREAD: {len(commands)} commands, items {[int(n) for n, _ in items]}")
        return None
    out = []
    for command, (n, item) in zip(commands, items):
        says, timed, _ = re.sub(r"\s+", " ", item).partition(re.search(r"\(\d+ s\b|$", re.sub(r"\s+", " ", item))[0] or "\0")
        want = [".*".join(map(re.escape, t.split("..."))) for t in re.findall(r"`([^`]+)`", says)]
        want += [re.escape(f"({j} jobs)") for j in re.findall(r"counts (\d+) jobs", says)]
        if not timed or not want:
            print(f"UNREAD: item {n} has {'nothing to look for' if timed else 'no time'}")
            return None
        out.append((command, want))
    return out


def main():
    ap = argparse.ArgumentParser(description="run the smoke test of artifact/README.md and hold its output to the README")
    ap.add_argument("--readme-only", action="store_true", help="read the README and run nothing")
    ap.add_argument("readme")
    a = ap.parse_args()
    lines = read(open(a.readme, encoding="utf-8").read())
    if lines is None:
        print("check_smoke: FAILED (rc 2)")
        return 2
    bad = 0
    for n, (command, want) in enumerate(lines, 1):
        if a.readme_only:
            print(f"{n}. {command}\n   wants {want}")
            continue
        start = time.time()
        p = subprocess.run(["bash", "-c", command], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
        missing = [w for w in want if not re.search(w, p.stdout)]
        wrong = ([f"EXIT {p.returncode}"] if p.returncode else []) + ([f"NOT PRINTED {missing}"] if missing else [])
        bad += bool(wrong)
        print(f"SMOKE {n} secs={time.time() - start:.0f} {', '.join(wrong) or 'ok'} :: {command}")
        for line in [t for t in p.stdout.splitlines() if t.strip()][-3:]:
            print("    " + line[:200])
    what = "the README alone: " if a.readme_only else f"{len(lines)} commands: "
    print("check_smoke: " + what + ("CLEAN" if not bad else f"FAILED, {bad} not as the README says (rc 1)"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
