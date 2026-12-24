#!/usr/bin/env python3
"""scripts/every_command.py — D688 (row 438): run EVERY command of a CI step, and name each red one.

THE HOLE. GitHub runs a step's `run:` as `bash -e`, which ends at the first red line. So a step of many commands named one red and hid the
rest: the kernel pins have 315 in one step. D685 made every STEP report; this makes every COMMAND of a step report.

ci.yml names it as the step's shell, so the commands stay in ci.yml, where the other readers want them:

        shell: python3 scripts/every_command.py {0}
        run: |
          python3 scripts/check_x.py --selftest
          python3 scripts/check_x.py

⛔ IT IS NOT A SHELL. A line is one command, `python3 scripts/….py` or `python3 hwprobe/….py` and plain words after it (WORD), or a comment that
fills its line. Anything else (a variable, a pipe, `&&`, `|| true`, a quote, a redirect, a line that goes on) is REFUSED with rc 2 before any
command runs: run past a red, a script would go on with what the red line did not make. Such a step stays `bash -e`, and check 16 of
check_ci_shards.py names it and says why.
⛔ SO THE COMMANDS OF A STEP MUST NOT NEED EACH OTHER. That is not checked here. With `--jobs N` they also run side by side, so no two may
write one file: ci.yml asks that of the pins alone, where it was measured (D688).

rc 0: every command green. rc 1: at least one red, each named at the end with its own rc, and in one annotation. rc 2: refused, nothing ran.

    every_command.py [--jobs N] FILE        FILE holds the step's text, as GitHub writes it for `{0}`
    every_command.py --selftest
LANE. Personal lane, public sources only."""
import concurrent.futures
import os
import re
import subprocess
import sys
import tempfile
import time

import portable as P

WORD = r"[A-Za-z0-9_./-]+"
COMMAND = re.compile(r"python3 (?:scripts|hwprobe)/[A-Za-z0-9_-]+\.py(?: %s)*" % WORD)
SHELL = "python3 scripts/every_command.py {0}"                                  # as ci.yml spells it; check 16 asks for it to the letter
SHELL_JOBS = "python3 scripts/every_command.py --jobs %d {0}"
MAX_JOBS = 16


def lines(text):
    """The lines that are not blank and not a comment, as they stand."""
    return [ln.rstrip() for ln in text.split("\n") if ln.strip() and not ln.lstrip().startswith("#")]


def refused(text):
    """The lines that are not one plain command."""
    return [ln for ln in lines(text) if not COMMAND.fullmatch(ln)]


def said(rc):
    return "rc %d" % rc if rc >= 0 else "killed by signal %d" % -rc


def one(cmd, keep):
    t = time.time()
    if keep:
        r = subprocess.run(cmd.split(" "), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return cmd, r.returncode, time.time() - t, r.stdout.decode("utf-8", "replace")
    print("▶ " + cmd, flush=True)
    return cmd, subprocess.run(cmd.split(" "), stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT).returncode, time.time() - t, None


def run(text, jobs=1):
    cmds, odd = lines(text), refused(text)
    if odd or not cmds:
        print("⛔ every_command: REFUSED, and nothing ran: " + ("this step has no command" if not cmds else "%d line(s) are not one plain command each" % len(odd)))
        for ln in odd:
            print("     " + ln)
        return 2
    red, t = [], time.time()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for cmd, rc, dt, out in pool.map(lambda c: one(c, jobs > 1), cmds):     # in the step's order, whichever ends first
            if out is not None:
                print("▶ " + cmd + "\n" + out.rstrip("\n"), flush=True)
            if rc:
                red.append((cmd, rc, dt))
                print("⛔ %s: %s" % (said(rc), cmd), flush=True)
    print("\n%s every_command: %d command(s) ran, %d red, %.0f s%s" % ("⛔" if red else "✅", len(cmds), len(red), time.time() - t, ", %d at a time" % jobs if jobs > 1 else ""))
    for cmd, rc, dt in red:
        print("     %-24s %4.0f s  %s" % (said(rc), dt, cmd))
    if red and os.environ.get("GITHUB_ACTIONS"):                                # one annotation for all: GitHub shows ten of a step at most
        print("::error title=%d of %d commands red::%s" % (len(red), len(cmds), "%0A".join("%s: %s" % (said(rc), cmd) for cmd, rc, _dt in red)))
    sys.stdout.flush()
    return 1 if red else 0


def selftest():
    good = True

    def arm(ok, what):
        nonlocal good
        print(("  ✔ " if ok else "  ⛔ ") + what)
        good = good and bool(ok)
    me = os.path.abspath(__file__)
    with tempfile.TemporaryDirectory(prefix="x86lean-") as tmp:
        os.mkdir(os.path.join(tmp, "scripts"))
        for nm, body in (("ok", "import sys; print('ok says', *sys.argv[1:])"), ("red", "import sys; print('red says', sys.argv[1]); sys.exit(int(sys.argv[1]))"),
                         ("err", "import sys; print('to stderr', file=sys.stderr); sys.exit(1)"), ("die", "import os; os.kill(os.getpid(), 9)"),
                         ("nap", "import time; time.sleep(0.5); print('nap ends')"), ("mark", "import sys; open(sys.argv[1], 'w', encoding='utf-8').close()"),
                         ("ask", "import sys; print('stdin has', len(sys.stdin.read()))")):
            open(os.path.join(tmp, "scripts", nm + ".py"), "w", encoding="utf-8").write(body + "\n")

        def drive(text, *flags, ci=False):
            step = os.path.join(tmp, "step")
            open(step, "w", encoding="utf-8").write(text)
            env = {k: v for k, v in os.environ.items() if k != "GITHUB_ACTIONS"}
            r = subprocess.run([sys.executable, me, *flags, step], cwd=tmp, env=dict(env, GITHUB_ACTIONS="true") if ci else env, input=b"seven..", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            return r.returncode, r.stdout.decode("utf-8", "replace")
        ok, red = "python3 scripts/ok.py %s\n", "python3 scripts/red.py %d\n"
        two = ok % "a" + red % 3 + ok % "b" + red % 5 + ok % "c"
        bash = subprocess.run(["bash", "-e", "-c", two], cwd=tmp, stdout=subprocess.PIPE).stdout.decode()
        arm("red says 3" in bash and "ok says b" not in bash and "red says 5" not in bash, "the hole: `bash -e` stops at the first of two reds, and says nothing of the other")
        for flags in ((), ("--jobs", "4")):
            how = " ".join(flags) or "one at a time"
            rc, out = drive(two, *flags)
            tail = out[out.rfind("every_command:"):]
            arm(rc == 1 and all(x in out for x in ("ok says a", "red says 3", "ok says b", "red says 5", "ok says c")), "%s: every command runs, past both reds; rc 1" % how)
            arm("5 command(s) ran, 2 red" in tail and "rc 3 " in tail and "rc 5 " in tail and "scripts/red.py 3" in tail and "scripts/red.py 5" in tail and "ok.py" not in tail,
                "%s: the end names both reds with their own rc, and no green one" % how)
            arm([out.index(x) for x in ("ok says a", "red says 3", "ok says b")] == sorted(out.index(x) for x in ("ok says a", "red says 3", "ok says b")), "%s: the output keeps the step's order" % how)
            rc, out = drive(ok % "a" + "\n# a comment\n" + ok % "b --flag x/y.md", *flags)
            arm(rc == 0 and "2 command(s) ran, 0 red" in out and "ok says b --flag x/y.md" in out, "%s: all green is rc 0; a blank line and a comment are no command" % how)
            rc, out = drive("python3 scripts/err.py\npython3 scripts/die.py\npython3 scripts/gone.py\n", *flags)
            arm(rc == 1 and "3 red" in out and "to stderr" in out and "killed by signal 9" in out and "rc 2 " in out, "%s: stderr is shown; a killed command and a script that is not there are red" % how)
            rc, out = drive("python3 scripts/ask.py\n", *flags)
            arm(rc == 0 and "stdin has 0" in out, "%s: a command that reads its input gets none" % how)
        t = time.time(); rc, out = drive("python3 scripts/nap.py\n" * 4, "--jobs", "4"); side = time.time() - t
        t = time.time(); drive("python3 scripts/nap.py\n" * 4); row = time.time() - t
        arm(rc == 0 and out.count("nap ends") == 4 and row >= 2.0 and side < row - 0.5, "--jobs 4 runs side by side (%.1f s against %.1f s)" % (side, row))
        arm("::error title=2 of 5 commands red::rc 3: python3 scripts/red.py 3%0Arc 5: python3 scripts/red.py 5\n" in drive(two, ci=True)[1] and "::error" not in drive(two)[1] + drive(ok % "a", ci=True)[1],
            "on GitHub one annotation names every red; none here, and none on green")
        mark = "python3 scripts/mark.py ran\n"
        for s in ("python3 scripts/ok.py || true", "python3 scripts/ok.py && python3 scripts/red.py 1", "python3 scripts/ok.py; python3 scripts/ok.py", "python3 scripts/ok.py | cat", "python3 scripts/ok.py > x",
                  "python3 scripts/ok.py $X", "python3 scripts/ok.py `x`", 'python3 scripts/ok.py "a"', "python3 scripts/ok.py 'a'", "python3 scripts/ok.py \\", "  --folded", "  python3 scripts/ok.py", "X=1 python3 scripts/ok.py",
                  "! python3 scripts/red.py 1", "set +e", "if true; then", "python3 scripts/ok.py *", "python3 scripts/ok.py ~", "python3 scripts/ok.py {a,b}", "python3 scripts/ok.py &", "python3 scripts/ok.py # a note", "python3  scripts/ok.py",
                  "python3 -m ok", "python3 -c pass", "python3 ok.py", "python scripts/ok.py", "./scripts/ok.sh", "lake test", "true", "python3 scripts/ok.py\ta", "python3 scripts/ok.py é"):
            rc, out = drive(mark + s + "\n")
            arm(rc == 2 and "REFUSED" in out and s.strip() in out and not os.path.exists(os.path.join(tmp, "ran")), "refused before anything runs: %r" % s)
        arm(drive(mark)[0] == 0 and os.path.exists(os.path.join(tmp, "ran")), "the control: the command before each of those does run by itself")
        arm([drive(x)[0] for x in ("", "\n\n", "# a comment only\n")] == [2, 2, 2], "a step with no command is refused, not green")
        for flags in (("--jobs", "0"), ("--jobs", "x"), ("--jobs", str(MAX_JOBS + 1)), ("--job", "4"), ("--jobs",), ("more",)):
            rc, out = drive(ok % "a", *flags)
            arm(rc != 0 and "ok says" not in out, "refused, and nothing runs: %s FILE" % " ".join(flags))
        arm(subprocess.run([sys.executable, me], stdout=subprocess.DEVNULL).returncode == 2 and subprocess.run([sys.executable, me, os.path.join(tmp, "nowhere")], stdout=subprocess.DEVNULL).returncode == 2,
            "no file, and a file that is not there, are rc 2")
    print("✅ every_command selftest" if good else "⛔ every_command selftest FAILED")
    return 0 if good else 1


def main(argv):
    P.utf8_stdio()
    P.strict_flags(__file__, argv)
    if argv == ["--selftest"]:
        return selftest()
    jobs, rest = 1, argv
    if argv[:1] == ["--jobs"]:
        if len(argv) < 2 or not re.fullmatch(r"[0-9]{1,2}", argv[1]) or not 1 <= int(argv[1]) <= MAX_JOBS:
            print("⛔ every_command: --jobs takes a number from 1 to %d" % MAX_JOBS)
            return 2
        jobs, rest = int(argv[1]), argv[2:]
    if len(rest) != 1 or not os.path.isfile(rest[0]):
        print("⛔ every_command: it takes one file, the step's text; got %r\n\n%s" % (rest, __doc__))
        return 2
    return run(open(rest[0], encoding="utf-8").read(), jobs)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
