#!/usr/bin/env python3
"""scripts/preflight_flags.py — D587 (row 297), D591 (row 300): every python command of ci.yml's BUILD job is ACCOUNTED FOR by the preflight.

THE HOLE. preflight.sh reads ci.yml three times, and each reader takes a SHAPE: `… --check*`, `… --selftest` or a `.sh` or bare probe,
and a bare `check_*`. A build-job command with any other flag was neither run nor declared. Measured 2026-12-18: 14 of them, and one,
`primitive_census.py --silicon-join`, was red on every branch that carried it with the preflight green and nothing said.

THE RULE. Each python command of the build job is exactly one of
  READ    a line of stdin: what the other readers took or ran;
  RUN     one of RUNS, spelled whole: read-only and cheap, so the preflight runs it, its `--work "$RUNNER_TEMP/…"` dropped;
  SKIP    one of SKIPS, spelled whole, with the reason, printed; a report's step must still say `continue-on-error: true`;
  UNREAD  none of these: the preflight FAILS and names it. An unknown command is never run to find out what it does.
A RUNS or SKIPS entry that meets no command is STALE, and fails too: an excuse cannot outlive its command.

⭐ THE CONTROL (D591; kent's read of #280). `commands` knows a few shapes, so a command in another (`python3 -m x`, `timeout 60 python3 …`, `./scripts/x.py`)
gave no row at all: nineteen planted shapes passed. Now every `python` WORD of the job's run lines, and every path to one of this repository's
`.py` files that no `python` precedes, must lie inside a command that was read; one that does not is UNREAD, with its line. The reader need
not know every shape: it must know when it has met one it does not.

    preflight_flags.py --plan        stdin: the commands already read, one a line; stdout: RUN, SKIP, UNREAD and STALE lines, then the count
    preflight_flags.py --selftest    each rule against a plant, and the real ci.yml as the control

NOT SEEN: an interpreter that is not spelled `python` as a word (`"$PY"`, `/usr/bin/python3`, `${PYTHON:-python3}`), a `.py` file outside scripts, hwprobe, tools and
paper run by its path, and a `#` on a line inside a string that spans lines (kent's L2 on #280); a `lake env` binary (preflight.sh declares those), a `.sh` (its second reader takes them), a command inside another script, and the
other jobs (they profile or shard); and what a gate's own shell text does with its code (`|| true`, `set +e`), which is for its reader. The selftest's real-ci arm GUESSES what the three readers take; the preflight itself is the check.
LANE. Personal lane, public sources only."""
import os
import re
import sys

import portable as P

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RUNS = ("python3 scripts/primitive_census.py --silicon-join",) + tuple(
    "python3 hwprobe/%s_rows.py %s--reach" % (g, s) for g, sets in (("mk_simda", ("--set-d ", "--set-e ", "--set-f ")),
                                                                    ("mk_mmxsil", ("", "--set-b ", "--set-c ", "--set-d ", "--set-e ", "--set-f "))) for s in sets)
BUILT = "a gate over a built tree: ci.yml's build job runs it; its selftest runs here"
REPORT = "a report, never a gate, in ci.yml (continue-on-error), over a built tree; its selftest runs here"
SETUP = "the runner's own set-up; this box has the module or the gates that need it say so"
SKIPS = {
    "python3 scripts/vacuity_census.py plants": BUILT,
    'python3 scripts/vacuity_census.py census --out "$P/head"': BUILT,
    'python3 scripts/vacuity_census.py gate --head "$P/head" --base-ref "origin/$BASE"': BUILT,
    "python3 scripts/kernel_delta_history.py --register-budget /tmp/kdb-check.txt --readings docs/kernel-delta-history-2026-09-04.jsonl":
        "ci.yml diffs the file it writes; preflight.sh runs the pair itself, into a temporary file",
    'python3 -c "import yaml"': SETUP,
    "python3 -m pip install --quiet pyyaml": SETUP,
}
# A command position: a line's start, after `run:` or an operator, and behind the shell words that keep one.
CMD = re.compile(r"(?:^\s*(?:-\s*)?(?:run:\s*)?|[;&|({]\s*)(?:(?:if|then|elif|else|do|while|until|!|time)\s+|\w+=\S*\s+)*"
                 r"(python3\s+(?:scripts|hwprobe)/[\w.-]+\.py(?:(?!\s\d?>)[^;&|>)}\n])*)")
WORD = re.compile(r"(?<![\w./-])python[\d.]*(?![\w.-])|(?<![\w/.-])(?:\./)?(?:scripts|hwprobe|tools|paper)/[\w./-]+\.py(?![\w-])")


def uncomment(line):
    """The line without its shell comment: from a `#` that begins a word outside quotes. A line whose quotes do not close keeps everything (it fails closed)."""
    quote, cut, at, dollar = "", None, 0, False         # `dollar`: the character before is a `$` that bash has not used already, as in `\\$` and `$$`
    while at < len(line):
        ch = line[at]
        if quote:
            if ch == "\\" and quote in ('"', "$"):
                at += 1
            elif ch == ("'" if quote == "$" else quote):
                quote = ""
        elif ch == "$":
            dollar = not dollar
            at += 1
            continue
        elif ch == "\\":                        # outside quotes a backslash takes the next character: `\"` opens nothing
            at += 1
        elif ch in "'\"":
            quote = "$" if ch == "'" and dollar else ch          # $'...' has escapes, '...' has none
        elif ch == "#" and (at == 0 or line[at - 1].isspace()):
            cut = at
            break
        dollar = False
        at += 1
    return line if cut is None else line[:cut].rstrip()


# What may stand on a step of the build job that runs something, on the job, and at the file's top. Any other key is refused, and not only the ones known
# to soften a gate (`if:`, `continue-on-error:`, `needs:` on a job that may be skipped, `shell:` without -e, `defaults:`).
STEP_KEYS = {"name", "id", "env", "run", "timeout-minutes"}
JOB_KEYS = {"runs-on", "concurrency", "permissions", "timeout-minutes", "steps"}
TOP_KEYS = {"name", "on", True, "concurrency", "permissions", "jobs"}           # `on` is a truth value to YAML 1.1, and so to this parser


def parsed(yml):
    """(the file, its build job, the job's steps) as a YAML parser reads them. Until D668's third read the structure was read by column, and three valid
    spellings of `if: false` went by it (a header that ends in a backslash, a job's keys at another depth, a bare `-`)."""
    import yaml
    doc = yaml.safe_load(yml)
    job = doc["jobs"]["build"]
    if not isinstance(job["steps"], list) or not all(isinstance(st, dict) for st in job["steps"]):
        raise ValueError("a step of the build job is no mapping")
    return doc, job, job["steps"]


def odd(keys, known):
    """The entries of a mapping that `known` does not hold; `continue-on-error: false` says what no key says."""
    return ["%s: %s" % ("on" if k is True else k, str(v).split("\n")[0][:60]) for k, v in keys.items() if k not in known and not (k == "continue-on-error" and v is False)]


def shell(run):
    """The lines of a step's shell text: `\\` continuations joined, comments (`uncomment`) dropped."""
    out, held = [], ""
    for line in str(run or "").split("\n"):
        line = held + uncomment(line)
        held = ""
        if line.rstrip().endswith("\\"):
            held = line.rstrip()[:-1] + " "
        else:
            out.append(line)
    return out + ([held] if held else [])


def label(st):
    return str(st.get("name") or str(st.get("run") or st.get("uses") or st).split("\n")[0])


def read_line(line):
    """(the commands of one line, the `python` words no command covers)."""
    cmds, covered = [], []
    for lit in SKIPS:                       # the set-up commands have no script path for CMD to know them by
        at = line.find(lit)
        # whole: nothing but an operator or the end may follow, so one more argument is another command
        if at >= 0 and "/" not in lit.split()[1] and re.match(r"\s*(?:[;&|)}]|\d?>|$)", line[at + len(lit):]):
            cmds.append(lit)
            covered.append((at, at + len(lit)))
    for m in CMD.finditer(line):
        cmds.append(" ".join(m.group(1).split()))
        covered.append(m.span(1))
    return cmds, [m.group(0) for m in WORD.finditer(line) if not any(a <= m.start() < b for a, b in covered)]


def commands(yml):
    """The build job's python commands in order, each once."""
    return list(dict.fromkeys(c for st in parsed(yml)[2] for line in shell(st.get("run")) for c in read_line(line)[0]))


def plan(yml, already):
    """[(kind, command, reason)], STALE rows last; a READ command gives no row."""
    read = {" ".join(x.replace("ABOVE ", "", 1).split()) for x in already if x.strip()}
    rows, used = [], set()
    try:
        doc, job, steps = parsed(yml)
    except ImportError:
        return [("UNREAD", "ci.yml", "no YAML parser here (`python3 -m pip install pyyaml`), so nothing of it is read")]
    except Exception as e:  # noqa: BLE001 (the parser's errors, and a file without the job)
        return [("UNREAD", "ci.yml", "not read as a workflow with a build job: %s" % " ".join(str(e).split())[:200])]
    rows += [("UNREAD", key, "on %s: a key this reader does not know may let the whole job go red, or not run, so none of its steps is a gate" % where)
             for where, keys, known in (("the file", doc, TOP_KEYS), ("the build job", job, JOB_KEYS)) for key in odd(keys, known)]
    for st in steps:
        lines = shell(st.get("run"))
        kinds = [SKIPS.get(c) for line in lines for c in read_line(line)[0]]
        # each step that runs something is a gate, whether the preflight runs it too or not (the axiom gate is a `.sh`). Only one whose every command is
        # a report may be soft, and that one must be; a step that is a `uses:` alone may carry what it likes
        report = bool(kinds) and all(k == REPORT for k in kinds)
        extra = [] if "uses" in st and "run" not in st else odd({k: v for k, v in st.items() if not (report and k == "continue-on-error" and v is True)}, STEP_KEYS)
        if extra:
            rows.append(("UNREAD", label(st), "a step that runs something carries %s, which may let it go red or not run at all, so it is no gate" % ", ".join("`%s`" % k for k in extra)))
        for line in lines:
            cmds, left = read_line(line)
            if left:
                rows.append(("UNREAD", line.strip(), "%s in a shape this reader does not know" % ", ".join("`%s`" % w for w in left)))
            for c in cmds:
                bare = re.sub(r'\s--work "\$RUNNER_TEMP/[^"]*"', "", c)
                if c in read:
                    continue
                if c in SKIPS:
                    used.add(c)
                    if SKIPS[c] == REPORT and st.get("continue-on-error") is not True:
                        rows.append(("UNREAD", c, "its step is a gate now (no continue-on-error), so `a report` no longer excuses it"))
                    else:
                        rows.append(("SKIP", c, SKIPS[c]))
                elif bare in RUNS and not re.search(r"(?:!|\b\w+=[^\s;&|]*)\s+" + re.escape(c), " ".join(line.split())):     # inverted, or given a variable: not the bare command
                    used.add(bare)
                    rows.append(("RUN", bare, ""))
                else:
                    rows.append(("UNREAD", c, "no reader takes it and no rule names it"))
    return list(dict.fromkeys(rows)) + [("STALE", k, "no build-job command needs this rule") for k in [*SKIPS, *RUNS] if k not in used]


def fixture():
    """A build job holding every RUNS and SKIPS command, a read one, a comment, and another job's command."""
    body = ["          python3 hwprobe/mk_a_rows.py --selftest"]
    body += ["          " + c for c in RUNS[1:] + tuple(c for c in SKIPS if SKIPS[c] != REPORT and "--readings" not in c)]
    body += ['          rc=0; python3 scripts/primitive_census.py --silicon-join --work "$RUNNER_TEMP/pc"',
             "          python3 scripts/kernel_delta_history.py --register-budget /tmp/kdb-check.txt \\",
             "            --readings docs/kernel-delta-history-2026-09-04.jsonl"]
    report = ["      - name: a report", "        continue-on-error: true", "        run: |"] + ["          " + c for c in SKIPS if SKIPS[c] == REPORT]
    return "\n".join(["jobs:", "  scrub:", "    steps:", "      - run: python3 scripts/other_job.py --odd", "  build:", "    steps:",
                      "      # python3 -m in_a_comment --odd"] + report + ["      - run: |"] + body) + "\n"


SHAPES = ("python3 -m newgate --odd", "python3 -c 'import newgate'", "python3 - <<'EOF'", "FOO=1 python3 scripts/new_gate.py --odd", "env FOO=1 python3 scripts/new_gate.py --odd",
          "python scripts/new_gate.py --odd", "if python3 scripts/new_gate.py --odd; then true; fi", "! python3 scripts/new_gate.py --odd",
          "for i in 1; do python3 scripts/new_gate.py --odd; done", "timeout 60 python3 scripts/new_gate.py --odd", "time python3 scripts/new_gate.py --odd",
          "{ python3 scripts/new_gate.py --odd; }", "python3 -u scripts/new_gate.py --odd", "python3 ./scripts/new_gate.py --odd",
          'python3 "scripts/new_gate.py" --odd', "python3 tools/new_gate.py --odd", "./scripts/new_gate.py --odd", "cd scripts && python3 new_gate.py --odd",
          "X=$(python3 scripts/new_gate.py --odd)", "true && python3 scripts/new_gate.py --odd", "python3 scripts/new_gate.py --odd 2>&1 | tee x",
          "python3 scripts/new_writer.py --write --reach", "python3 scripts/new_gate.py --check --strict", "python3 hwprobe/mk_mmxsil_rows.py --set-z --reach",
          "python3 scripts/vacuity_census.py newgate --strict")


def selftest():
    ok = True

    def arm(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)
    # no step of ci.yml is a report since D668 (the vacuity census was the last), so its rule is driven on two planted ones until the real file is read
    planted = ("python3 scripts/a_report.py plants", "python3 scripts/a_report.py gate --report-only")
    SKIPS.update((c, REPORT) for c in planted)
    fix, done = fixture(), ["python3 hwprobe/mk_a_rows.py --selftest"]

    def bad(yml, already=done):
        return [(k, c) for k, c, _w in plan(yml, already) if k in ("UNREAD", "STALE")]
    base = plan(fix, done)
    n = {k: sum(r[0] == k for r in base) for k in ("RUN", "SKIP", "UNREAD", "STALE")}
    arm(n == {"RUN": len(RUNS), "SKIP": len(SKIPS), "UNREAD": 0, "STALE": 0}, "the fixture: every RUNS and SKIPS command met, nothing unread, nothing stale (%s)" % n)
    arm(("RUN", RUNS[0], "") in base, "a RUN command's `--work \"$RUNNER_TEMP/…\"` is dropped")
    arm(not any("other_job" in c or "in_a_comment" in c for _k, c, _w in base), "another job's command and a comment's are not read")
    for s in SHAPES:
        got = bad(fix + "          " + s + "\n")
        arm(len(got) == 1 and got[0][0] == "UNREAD" and got[0][1] in s, "planted and UNREAD, once: %s" % s)
    odd = "python3 scripts/new_gate.py --odd-flag"
    arm(not bad(fix + "          " + odd + "\n", done + [odd]), "a command a reader has taken gives no row")
    arm(not bad(fix + "          " + odd + "\n", done + ["ABOVE " + odd]), "and so does one the parser marked ABOVE")
    for shape in ("X=$(%s)", "if %s; then true; fi", "FOO=1 %s", "%s 2>&1 | tee x"):
        arm(not bad(fix + "          " + shape % odd + "\n", done + [odd]), "nor does one a reader has taken, as %s" % (shape % "…"))
    arm(bad(fix + "          " + odd + "-two\n", done + [odd]) == [("UNREAD", odd + "-two")], "but not one whose flag only begins the same")
    arm(bad(fix + "          echo x  # python3 -m newgate\n") == [], "a `python` in a trailing comment is not a command")
    arm(bad(fix + "          python3 hwprobe/mk_mmxsil_rows.py --reach  # a note\n") == [], "and the comment is not part of the command before it")
    # ⭐ D598: kent's N1, L1, L3 and L4 on #280. Each protection of D591 has a plant that its loosening lets through.
    for s in ('echo "row # 3" && python3 scripts/new_gate.py --odd', "echo 'a # b'; python3 -m newgate --odd", 'echo "it\'s # 3" && python3 scripts/new_gate.py --odd'):
        arm([k for k, _c in bad(fix + "          " + s + "\n")] == ["UNREAD"], "a `#` inside quotes does not end the line: %s" % s)
    arm([k for k, _c in bad(fix + "          python3 hwprobe/mk_a_rows.py --selftest && python3 -m newgate --odd\n")] == ["UNREAD"], "a command that is read does not excuse another `python` word on its line")
    for c in (RUNS[1], *[c for c in SKIPS if SKIPS[c] != REPORT]):
        got = bad(fix.replace("          " + c + "\n", "          " + c + " newarg\n", 1) if "--readings" not in c else fix.replace("2026-09-04.jsonl", "2026-09-04.jsonl newarg", 1))
        arm(("UNREAD" in [k for k, _c in got]) and ("STALE", c) in got, "a rule is a WHOLE command, so one more argument is UNREAD and the rule STALE: %s" % c[:70])
    gate = "      - name: a gate\n        continue-on-error: %s\n        run: |\n          %s\n"
    rep = next(c for c in SKIPS if SKIPS[c] == REPORT)
    for flag, why in (("false", "`continue-on-error: false` is not true"), ("${{ matrix.soft }}", "nor is an expression")):
        arm(("UNREAD", rep) in bad(fix.replace("          " + rep + "\n", "", 1) + gate % (flag, rep)), "a report's excuse is its own step's, and %s" % why)
    for s in ("! " + RUNS[1], "FOO=1 " + RUNS[1]):
        arm([k for k, _c in bad(fix.replace("          " + RUNS[1] + "\n", "          " + s + "\n", 1))] == ["UNREAD", "STALE"], "a RUN command that ci.yml inverts or gives a variable is not run as the bare one: %s" % s[:40])
    folded = fix + "      - run: >\n          python3 scripts/new_gate.py --odd\n          --strict\n"
    arm(bad(folded) == [("UNREAD", "python3 scripts/new_gate.py --odd --strict")] and not bad(folded, done + ["python3 scripts/new_gate.py --odd --strict"]), "a folded run block is one command, as YAML folds it")
    # kent's read of #282: the shapes bash runs and the first cut of D598 did not see, and the protections that had no arm
    odd = "python3 scripts/new_gate.py --odd"
    for text, what in ((r'echo \" && echo " # 3" && ' + odd, 'a `\\"` outside quotes opens nothing'), (r"echo $'it\'s' && echo ' # 3' && " + odd, "`$'...'` has escapes"),
                       (r"echo \$'a\' && echo ' # 3' && " + odd, "but not after an escaped `$`"), (r"echo $$'a\' && echo ' # 3' && " + odd, "nor after `$$`"),
                       (r"echo $x'a\' && echo ' # 3' && " + odd, "nor where the `$` began a variable's name"),
                       (r'echo "a \" # b" && ' + odd, 'a `\\"` inside double quotes closes nothing'), ('echo "open # ' + odd, "a line whose quote does not close keeps everything")):
        arm(odd in uncomment(text) and (odd in text and uncomment(text) == text), what)
    arm(uncomment("echo a # b") == "echo a" and uncomment(r"echo \\ # b") == r"echo \\", "a comment is still cut, after an escaped backslash too")
    arm(WORD.findall("python -m x; python3 -m y") == ["python", "python3"], "the count sees a bare `python` as well as `python3`")
    two = "jobs:\n  build:\n    steps:\n      - name: a\n        run: python3 hwprobe/mk_mmxsil_rows.py --reach\n          --strict\n"
    arm(any(k == "UNREAD" and "--strict" in c for k, c, _w in plan(two, [])) and ("RUN", RUNS[4], "") in plan(two.replace("          --strict", "        env: x"), []),
        "a one-line `run:` that YAML folds with the next line is one command, and another than its first line")
    arm([k for k, _c in bad(fix.replace("        continue-on-error: true\n", ""))] == ["UNREAD"] * len(planted), "a report whose step became a gate is UNREAD, both")
    arm(bad(fix.replace(" --report-only", ""))[0][0] == "UNREAD", "and so is one whose `--report-only` went")
    # reader-gemini, three times (586e309c, a890e9d3, 0b15ae0c): a step that runs something, its job, or the file, with a key that may let it go red or not
    # run. The first two cures read YAML by column, and each time another spelling went by; a parser reads it now, and these are arms on what it means.
    def why(yml, already=done):
        return [(c, w) for k, c, w in plan(yml, already) if k in ("UNREAD", "STALE")]
    built, axiom = next(c for c in SKIPS if SKIPS[c] == BUILT), "./scripts/a_gate.sh"
    keys = (("continue-on-error: true", "continue-on-error: True"), ("continue-on-error: ${{ matrix.soft }}", "continue-on-error: ${{"), ("continue-on-error: 'true'", "continue-on-error: true"), ('"continue-on-error": true', "continue-on-error: True"),
            ("if: false", "if: False"), ("if: github.event_name == 'push'", "if: github.event_name"), ("'if': false", "if: False"), ("if : false", "if: False"), ("? if\n%s: false", "if: False"),
            ("continue-on-error: false", None), ("timeout-minutes: 20", None))
    for run in (built, axiom, done[0], "echo x"):
        for key, said in keys + (("shell: bash {0}", "shell: bash {0}"), ("working-directory: x", "working-directory: x"), ("env: {A: b}", None), ("id: x", None)):
            got = why(fix.replace("          " + run + "\n", "", 1) + "      - name: a gate\n        %s\n        run: |\n          %s\n" % (key.replace("%s", " " * 8), run), done)
            arm(len(got) == 1 and got[0][0] == "a gate" and said in got[0][1] if said else not got, "a step that runs `%s` with `%s`: %s" % (run[:40], key.replace("\n%s", " "), "refused" if said else "still a gate"))
    for at, head in (("the build job", "  build:\n    %s\n"), ("the build job", "  build:\n# a comment in column 0\n    %s\n"), ("the build job", "  build:\n\n  # one in column 2\n    %s\n")):
        for key, said in keys + (("needs: scrub", "needs: scrub"), ("defaults: {run: {shell: 'bash {0}'}}", "defaults: "), ("strategy: {fail-fast: false}", "strategy: "), ("runs-on: ubuntu-latest", None)):
            got = why(fix.replace("  build:\n", head % key.replace("%s", "    "), 1))
            arm(len(got) == 1 and got[0][0].startswith(said) and at in got[0][1] if said else not got, "%s with `%s`: %s" % (at, key.replace("\n%s", " "), "refused" if said else "still a gate"))
    got = why("defaults:\n  run:\n    shell: bash {0}\n" + fix)
    arm(len(got) == 1 and got[0][0].startswith("defaults: ") and "the file" in got[0][1], "the file's `defaults:` is refused")
    arm(not bad(fix.replace("  scrub:\n", "  scrub:\n    if: false\n", 1)), "another job's `if:` is not the build job's")
    arm(not bad(fix + "      - name: x\n        if: always()\n        continue-on-error: true\n        uses: actions/upload-artifact@v4\n"), "an upload may carry `if:`")
    arm([c for c, _w in why(fix + "      - {name: x, if: false, run: ./scripts/a_gate.sh}\n")] == ["x"], "a step written on one line is read")
    # LOW-2 at 0b15ae0c: what excuses a report is for a report alone
    soft = "      - name: a mix\n        continue-on-error: true\n        run: |\n          %s\n          %s\n"
    arm([c for c, _w in why(fix.replace("          " + rep + "\n", "", 1) + soft % (rep, odd), done + [odd])] == ["a mix"], "a gate that shares a report's soft step is refused")
    arm([c for c, _w in why(fix.replace("        continue-on-error: true\n", "        continue-on-error: true\n        if: false\n", 1))] == ["a report"], "a report that need not run is refused")
    for broken, what in (("jobs: [", "a file that does not parse"), ("jobs:\n  scrub: {}\n", "a file without a build job"), (fix + "      -\n", "an empty step")):
        arm([c for c, _w in why(broken)] == ["ci.yml"], "%s is refused" % what)
    for c in (RUNS[3], "python3 -m pip install --quiet pyyaml"):
        arm(bad(fix.replace("          " + c + "\n", "", 1)) == [("STALE", c)], "a rule whose command is gone is STALE: %s" % c)
    sh = open(os.path.join(ROOT, "scripts", "preflight.sh"), encoding="utf-8").read()
    arm(all(re.search(r"^    %s\\ \*\).*rc=1 ;;$" % k, sh, re.M) for k in ("UNREAD", "STALE")), "preflight.sh fails (rc=1) on an UNREAD and on a STALE row")
    arm(re.search(r"^      if TMPDIR=\"\$ftmp\" \$cmd </dev/null >/dev/null 2>&1;", sh, re.M), "and runs a RUN command with no stdin (the plan is the loop's) and its own TMPDIR")
    for c in planted:
        del SKIPS[c]
    have, sys.modules["yaml"] = sys.modules.get("yaml"), None          # makes `import yaml` raise ImportError
    try:
        arm([(k, c) for k, c, _w in plan(fix, done)] == [("UNREAD", "ci.yml")], "without a YAML parser nothing is read, and that is refused")
    finally:
        sys.modules["yaml"] = have
    # the reader's five edits of the real file, and one that is none
    real = open(os.path.join(ROOT, ".github", "workflows", "ci.yml"), encoding="utf-8").read()
    mine = [c for c in commands(real) if re.search(r"--check\S*$|--self-?test\S*$|\bselftest$", c) or re.fullmatch(r"python3 \S+", c)]
    vac, axi = "      - name: Vacuity census and gate (O114)\n        id: vacuity\n", "      - name: Axiom allowlist over the model library\n"
    deep = re.search(r"(?m)^    runs-on: .*\n    concurrency:\n(?:      .*\n)+    steps:\n", real[real.index("  build:\n"):]).group(0)
    six = re.sub(r"(?m)^      (?=\S)", " " * 9, deep)
    six = re.sub(r"(?m)^    (?=\S)", " " * 6, six).replace("      steps:\n", "      if: false\n      continue-on-error: true\n      steps:\n")
    step = real[real.index(vac):real.index("      - name: Upload the vacuity census tables")]
    dash = "      -\n" + "".join((" " + ln if ln.strip() else ln) for ln in step.replace("      - name", "        name", 1).replace("        id: vacuity\n", "        id: vacuity\n        if: false\n", 1).splitlines(True))
    for what, old, new, want in (("no edit", vac, vac, []), ("a name that ends in a backslash, then `if:`", vac, vac.replace("(O114)", "(O114) \\").replace("        id", "        if: false\n        id"), ["Vacuity census and gate (O114) \\"]),
                                 ("an id that ends in a backslash, then `continue-on-error:`", vac, vac.replace("id: vacuity", "id: vacuity \\\n        continue-on-error: true"), ["Vacuity census and gate (O114)"]),
                                 ("the axiom gate's name that ends in a backslash, then `if:`", axi, axi.replace("\n", " \\\n        if: false\n"), ["Axiom allowlist over the model library \\"]),
                                 ("the job's keys two columns deeper", deep, six, ["if: False", "continue-on-error: True"]), ("a bare dash, and its keys one column deeper", step, dash, ["Vacuity census and gate (O114)"])):
        got = why(real.replace(old, new, 1), mine)
        arm(old in real and (new != old) == bool(want) and [c for c, _w in got] == want, "the real file, %s: %s" % (what, "refused" if want else "nothing to say"))
    cmds = commands(real)
    rows = plan(real, [c for c in cmds if re.search(r"--check\S*$|--self-?test\S*$|\bselftest$", c) or re.fullmatch(r"python3 \S+", c)])
    words = sum(len(WORD.findall(re.sub(r"(?<=python3 )\S+\.py", "", line))) for st in parsed(real)[2] for line in shell(st.get("run")))
    arm(len(cmds) > 100 and not [r for r in rows if r[0] in ("UNREAD", "STALE")], "the real ci.yml: %d commands, %d python words, every one inside a command; beyond the other readers' shapes "
        "%d RUN, %d SKIP, 0 UNREAD, 0 STALE%s" % (len(cmds), words, sum(r[0] == "RUN" for r in rows), sum(r[0] == "SKIP" for r in rows),
                                                  "".join("\n        " + " ".join(r) for r in rows if r[0] in ("UNREAD", "STALE"))))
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
    for k, c, why in plan(yml, sys.stdin.read().split("\n")):
        print("%s %s%s" % (k, c, " :: " + why if why else ""))
    print("COUNT %d" % len(commands(yml)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
