#!/usr/bin/env python3
"""scripts/preflight_flags.py — D587 (row 297): every python command of ci.yml's BUILD job is ACCOUNTED FOR by the preflight.

THE HOLE. preflight.sh reads ci.yml three times, and each reader takes a SHAPE: `… --check*`, `… --selftest` or a `.sh` or bare probe,
and a bare `check_*`. A build-job command with any other flag was neither run nor declared. Measured 2026-12-18: 14 of them, and one,
`primitive_census.py --silicon-join`, was red on six branches with the preflight green and nothing said.

THE RULE. Each `python3 scripts|hwprobe/<x>.py …` at a command position in the build job is exactly one of
  READ    a line of stdin (what the other readers took or ran), or a command preflight.sh's own text runs;
  RUN     its flag is in RUN_FLAGS: read-only and cheap, so the preflight runs it, its `--work "$RUNNER_TEMP/…"` dropped;
  SKIP    a prefix in SKIPS, with the reason, printed;
  UNREAD  none of these: the preflight FAILS and names it. An unknown command is never run to find out what it does.
A SKIPS prefix or a RUN flag that meets no command is STALE, and fails too: an excuse cannot outlive its command.

    preflight_flags.py --plan        stdin: the commands already read, one a line; stdout: RUN, SKIP, UNREAD and STALE lines, then the count
    preflight_flags.py --selftest    each rule against a plant, and the real ci.yml as the control

NOT SEEN: a `lake env` binary (preflight.sh declares those), a command inside another script, and the other jobs (they profile or shard).
LANE. Personal lane, public sources only."""
import os
import re
import sys

import portable as P

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RUN_FLAGS = ("--reach", "--silicon-join")
SKIPS = (
    ("python3 scripts/vacuity_census.py", "a report, never a gate, in ci.yml (continue-on-error), over a built tree; its selftest runs here"),
    ("python3 scripts/kernel_delta_history.py --register-budget", "ci.yml diffs the file it writes; preflight.sh runs the pair itself, into a temporary file"),
)
CMD = re.compile(r"(?:^\s*(?:-\s*)?(?:run:\s*)?|[;&|(]\s*)(python3\s+(?:scripts|hwprobe)/[\w.-]+\.py[^;&|>)\n]*)")


def commands(yml):
    """The build job's python commands in order, each once: `\\` continuations joined, comment lines dropped, blanks normalised."""
    out, in_build, held = [], False, ""
    for line in yml.split("\n"):
        j = re.match(r"^  ([a-z][\w-]*):\s*$", line)
        if j:
            in_build, held = j.group(1) == "build", ""
            continue
        if not in_build or line.lstrip().startswith("#"):
            continue
        line = held + line
        if line.rstrip().endswith("\\"):
            held = line.rstrip()[:-1] + " "
            continue
        held = ""
        for c in CMD.findall(line):
            c = " ".join(c.split())
            if c not in out:
                out.append(c)
    return out


def own_text(sh):
    """preflight.sh's non-comment text: a command found there is run, or named, by the script itself."""
    return "\n".join(x for x in sh.split("\n") if not x.lstrip().startswith("#"))


def plan(yml, already, own):
    """[(kind, command, reason)], STALE rows last; a READ command gives no row."""
    read = {" ".join(x.replace("ABOVE ", "", 1).split()) for x in already if x.strip()}
    rows, used = [], set()
    for c in commands(yml):
        t = c[len("python3 "):]
        if c in read or re.search(re.escape(t) + r"(?![\w-])", own):
            continue
        skip = next(((p, why) for p, why in SKIPS if c == p or c.startswith(p + " ")), None)
        if skip:
            used.add(skip[0])
            rows.append(("SKIP", c, skip[1]))
            continue
        bare = re.sub(r'\s--work "\$RUNNER_TEMP/[^"]*"', "", c)
        flag = next((f for f in RUN_FLAGS if f in bare.split()), None)
        if flag and "$" not in bare:
            used.add(flag)
            rows.append(("RUN", bare, ""))
        else:
            rows.append(("UNREAD", c, "a shell variable" if "$" in bare else "no reader takes it and no rule names it"))
    return rows + [("STALE", k, "no build-job command needs this rule") for k in [p for p, _w in SKIPS] + list(RUN_FLAGS) if k not in used]


FIX = """jobs:
  scrub:
    steps:
      - run: python3 scripts/other_job.py --odd
  build:
    steps:
      # python3 scripts/in_a_comment.py --odd
      - run: python3 hwprobe/mk_a_rows.py --selftest
      - run: |
          python3 hwprobe/mk_a_rows.py --set-b --reach
          rc=0; python3 scripts/primitive_census.py --silicon-join --work "$RUNNER_TEMP/pc"
          python3 scripts/vacuity_census.py plants
          python3 scripts/kernel_delta_history.py --register-budget /tmp/x.txt \\
            --readings docs/y.jsonl
"""


def selftest():
    ok = True

    def arm(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)
    done = ["python3 hwprobe/mk_a_rows.py --selftest"]
    base = plan(FIX, done, "")
    kinds = sorted(k for k, _c, _w in base)
    arm(kinds == ["RUN", "RUN", "SKIP", "SKIP"], "the fixture: two RUN, two SKIP, nothing unread, nothing stale (%s)" % kinds)
    arm(("RUN", "python3 scripts/primitive_census.py --silicon-join", "") in base, "a RUN command's `--work \"$RUNNER_TEMP/…\"` is dropped")
    arm(any(k == "SKIP" and c.endswith("--readings docs/y.jsonl") for k, c, _w in base), "a continued line is read whole")
    arm(not any("other_job" in c or "in_a_comment" in c for _k, c, _w in base), "another job's command and a comment's are not read")

    def kind(extra, already=done, own=""):
        return [(k, c) for k, c, _w in plan(FIX + "          " + extra + "\n", already, own) if c.startswith(extra[:24]) and "odd" in c]
    odd = "python3 scripts/new_gate.py --odd-flag"
    arm(kind(odd) == [("UNREAD", odd)], "a planted command with an unknown flag is UNREAD")
    arm(kind(odd, done + [odd]) == [], "the same command, once a reader has taken it, gives no row")
    arm(kind(odd, done + ["ABOVE " + odd]) == [], "and so does one the parser marked ABOVE")
    arm(kind(odd, done, "if python3 scripts/new_gate.py --odd-flag; then") == [], "and one preflight.sh's own text runs")
    arm(kind(odd, done, "python3 scripts/new_gate.py --odd-flag-two") == [("UNREAD", odd)], "but not one whose flag only begins the same")
    arm(kind('python3 scripts/new_gate.py --odd --reach "$X"') == [("UNREAD", 'python3 scripts/new_gate.py --odd --reach "$X"')],
        "a RUN flag beside another shell variable is UNREAD, never run")
    arm([c for k, c, _w in plan(FIX.replace("--register-budget", "--selftest"), done, "") if k == "STALE"] == [SKIPS[1][0]],
        "a SKIP rule whose command is gone is STALE")
    arm([c for k, c, _w in plan(FIX.replace(" --reach", " --selftest"), done, "") if k == "STALE"] == ["--reach"], "and so is a RUN flag")
    real = open(os.path.join(ROOT, ".github", "workflows", "ci.yml"), encoding="utf-8").read()
    cmds = commands(real)
    rows = plan(real, [c for c in cmds if re.search(r"--check|--self-?test|\bselftest\b", c) or c.endswith(".py")], "")
    arm(len(cmds) > 100 and not [r for r in rows if r[0] in ("UNREAD", "STALE")] and sum(r[0] == "RUN" for r in rows) >= 10,
        "the real ci.yml: %d build-job commands; beyond the other readers' shapes %d RUN, %d SKIP, 0 UNREAD, 0 STALE%s" % (
            len(cmds), sum(r[0] == "RUN" for r in rows), sum(r[0] == "SKIP" for r in rows),
            "".join("\n        " + " ".join(r[:2]) for r in rows if r[0] in ("UNREAD", "STALE"))))
    print("✅ preflight_flags selftest" if ok else "⛔ preflight_flags selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--plan" not in argv:
        print(__doc__)
        return 2
    yml = open(os.path.join(ROOT, ".github", "workflows", "ci.yml"), encoding="utf-8").read()
    sh = open(os.path.join(ROOT, "scripts", "preflight.sh"), encoding="utf-8").read()
    rows = plan(yml, sys.stdin.read().split("\n"), own_text(sh))
    for k, c, why in rows:
        print("%s %s%s" % (k, c, " :: " + why if why else ""))
    print("COUNT %d" % len(commands(yml)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
