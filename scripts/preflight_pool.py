#!/usr/bin/env python3
"""THE PREFLIGHT'S OWN COMMANDS, SIDE BY SIDE, AND A GATE THAT DID NOT RUN IS CALLED UNREAD (D602, row 313).

⛔ WHY. `preflight.sh` runs some 370 commands one after another. Run side by side they would all want the build lock at once, so the
pool this replaces gave the gates that elaborate Lean a lock that refuses them, and their reds were read against a list of "expected"
ones. One real red sat in that list through four branches. An expected red is a gate nobody has read, and the list was the only
place that said so.

THE RULE. A command's reading is one of:
  OK          it exited 0, and no build it asked for was refused
  RED         it exited nonzero, here and again alone in a fresh copy of the tree
  CONTENTION  it exited nonzero beside the others and 0 alone: read, and green
  UNREAD      a build it asked for NEVER STARTED, whatever it then exited with: it is not a red and not a green
  NO READING  nothing ran it: a worker died. It is never green, and nothing can accept it
Whether a build started is recorded by `lean_route.py`, the one door every elaboration here goes through
(`X86LEAN_ROUTE_REFUSALS`), and not guessed from what the gate printed or from its exit code. A build that ran and cannot be used (imports
that do not build) is recorded too, and its gate is RED, whatever it exited with.

EXIT: 1 if anything is RED or has NO READING, or a `--accept-unread` names a command that is not UNREAD; else 3 if a command is UNREAD and
not accepted; else 0. 2 is this tool refusing to start. The count is of the LIST, never of the results.

USAGE
  python3 scripts/preflight_pool.py [--workers N] [--only TEXT] [--logs DIR]     the lock refused: the Lean gates come back UNREAD, by name
  python3 scripts/preflight_pool.py --read-lean                                  then each UNREAD command, alone, on the build lock
  python3 scripts/preflight_pool.py --accept-unread '<the whole command>'        an UNREAD one you answer for, by name (repeatable)
  python3 scripts/preflight_pool.py --list                                       the commands, none run
  python3 scripts/preflight_pool.py --selftest

THE LIST IS THE PREFLIGHT'S OWN: `preflight.sh` is run in a copy of the tree with every script call intercepted and written down, so a
gate added there is here with no second list. Each worker has its own copy, because a selftest may rewrite a tracked file; a command that
leaves one changed is named, and its worker takes a fresh copy, so the next command does not read what it left.

The check `preflight.sh` makes in its own shell (an uncommitted `.lean` file) it makes while the list is written: its FAIL line is printed and
counts as RED. The delta budget's two lines there, a derivation and a diff, are one command here.

⚠️ NOT READ HERE, AND SAID SO: master's last CI verdict, which is `preflight.sh`'s second half and needs the forge. And an accepted UNREAD
command may have found something besides the build it was refused: its exit code and its log are printed beside the acceptance.
"""
import argparse
import os
import queue
import re
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lean_route                                   # noqa: E402
import scratch                                      # noqa: E402
from portable import strict_flags, utf8_stdio       # noqa: E402

ROOT = os.path.dirname(HERE)
REFUSALS = lean_route.REFUSALS_ENV
ANCHOR = 'cd "$(dirname "$0")/.."\n'
LAST = "── master's LAST CI VERDICT"
DRIVER = os.path.join(".lake", "build", "bin", "x86lean-diff")


# Started first, so that the last worker is not left alone with one of them: minutes each, where the median command takes under a second. An
# order only: a name here that the list does not hold does nothing, and nothing is left out by it.
LONG = ("census_redprobe.py", "kernel_drift_selftest_gate.sh", "oracle_availability.py --check-encodings", "claimed_forms.py --selftest",
        "check_private_paths.py --history", "check_claims.py --selftest", "kernel_drift.py --gap")


def copy_tree(src, dst, skip=()):
    """A copy of the tree, its untracked files included, less the top-level names in `skip`; copy-on-write where the file system has it."""
    flags = ["-cR"] if sys.platform == "darwin" else ["-a", "--reflink=auto"]
    os.mkdir(dst)
    subprocess.run(["cp", *flags, *[os.path.join(src, f) for f in sorted(os.listdir(src)) if f not in skip], dst], check=True)


def derive(tree, tmp):
    """(the preflight's own command list, the FAIL lines of the checks it makes in its own shell). Nothing it names is run."""
    cp, out = os.path.join(tmp, "derive"), os.path.join(tmp, "list.txt")
    copy_tree(tree, cp, skip=(".lake", "run", "vendor"))
    open(out, "w", encoding="utf-8").close()
    for d in ("scripts", "hwprobe"):
        folder = os.path.join(cp, d)
        for f in sorted(os.listdir(folder)) if os.path.isdir(folder) else []:
            if f.endswith(".sh") and f != "preflight.sh":
                p = os.path.join(folder, f)
                with open(p, "w", encoding="utf-8") as fh:
                    fh.write(f'#!/bin/bash\necho "./{d}/{f}${{*:+ $*}}" >> "{out}"\n')
                os.chmod(p, 0o755)
    p = os.path.join(cp, "scripts", "preflight.sh")
    s = open(p, encoding="utf-8").read()
    if s.count(ANCHOR) != 1:
        raise SystemExit(f"preflight_pool REFUSED: preflight.sh has {s.count(ANCHOR)} lines `{ANCHOR.strip()}`, not 1: the calls cannot be intercepted")
    s = s.replace(ANCHOR, ANCHOR + f'''
python3() {{ case "$*" in -|-\\ *|-c\\ *|"scripts/preflight_flags.py --plan") command python3 "$@" ;; *) echo "python3 $*" >> "{out}"; return 0 ;; esac; }}
bash() {{ echo "bash $*" >> "{out}"; return 0; }}
lake() {{ echo "lake $*" >> "{out}"; return 0; }}
gh() {{ return 1; }}
''')
    open(p, "w", encoding="utf-8").write(s)
    # The lock is refused here too: a call the interception missed RUNS, and it must not reach a build (a mutant of this file did, D602 §2).
    # GH answers 1, so a whole run ends at the forge's refusal, after the local half's last line.
    r = subprocess.run(["/bin/bash", "scripts/preflight.sh"], cwd=cp, capture_output=True, text=True, stdin=subprocess.DEVNULL, env=dict(os.environ, SALTBUILD_LOCK=""))
    cmds = list(dict.fromkeys(x.strip() for x in open(out, encoding="utf-8") if x.strip()))
    if LAST not in r.stdout:
        raise SystemExit(f"preflight_pool REFUSED: preflight.sh did not reach `{LAST}` while its list was written, so the list is cut short:\n" + (r.stdout + r.stderr)[-800:])
    # `--register-budget FILE` writes a temporary file, and preflight.sh's next word is its diff: the two are one command here.
    cmds = [re.sub(r"^(.*--register-budget) \S+(.*)$", r't=$(mktemp) && \1 "$t"\2 > /dev/null && diff scripts/kernel_delta_budget.txt "$t"', c) for c in cmds]
    if not cmds:
        raise SystemExit("preflight_pool REFUSED: the preflight's list came back EMPTY, so there is nothing to read:\n" + (r.stdout + r.stderr)[-800:])
    own = [ln.strip() for ln in r.stdout.split("\n") if "⛔ FAIL" in ln and "kernel_delta_budget" not in ln]
    return cmds, own


class Pool:
    """Runs commands in copies of `tree`; `results[cmd]` is (reading, exit code, seconds)."""

    def __init__(self, tree, tmp, logs, say=print):
        logs = os.path.abspath(logs)                # a command runs in its own copy, where a relative path is another folder
        self.tree, self.tmp, self.logs, self.say, self.results = tree, tmp, logs, say, {}
        self.n, self.lock, self.dead, self.log_of = 0, threading.Lock(), [], {}
        # `preflight.sh` makes a merge commit while the list is written. A linked worktree shares its object store; a plain clone's copy has its
        # own, so every command here may read the list copy's.
        store = os.path.join(tmp, "derive", ".git", "objects")
        self.store = store if os.path.isdir(store) else None
        os.makedirs(logs, exist_ok=True)

    def once(self, cmd, cwd, lean, tag):
        """(exit code, seconds, "" or "NEVER-STARTED" or "FAILED") of one run. `lean` False refuses the build lock, by the wrapper's own rule."""
        base = self.log_of[cmd] = os.path.join(self.logs, tag)
        env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", **{REFUSALS: base + ".refused"})
        if self.store:
            env["GIT_ALTERNATE_OBJECT_DIRECTORIES"] = os.pathsep.join(x for x in (self.store, env.get("GIT_ALTERNATE_OBJECT_DIRECTORIES", "")) if x)
        if not lean:
            env["SALTBUILD_LOCK"] = ""              # set and empty: the wrapper exits 76 before it takes the lock
        elif env.get("SALTBUILD_LOCK") == "":
            del env["SALTBUILD_LOCK"]               # the caller's own lock path stays; an empty one would refuse again
        if os.path.exists(env[REFUSALS]):
            os.remove(env[REFUSALS])
        t = time.time()
        with open(base + ".log", "w", encoding="utf-8") as fh:
            fh.write("$ " + cmd + "\n")
            fh.flush()
            rc = subprocess.call(["/bin/bash", "-c", cmd], cwd=cwd, stdout=fh, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, env=env)
        kinds = [ln.split(" ", 1)[0] for ln in open(env[REFUSALS], encoding="utf-8")] if os.path.exists(env[REFUSALS]) else []
        return rc, time.time() - t, "FAILED" if "FAILED" in kinds else "NEVER-STARTED" if kinds else ""

    def changed(self, cwd):
        """The tracked files a copy has changed, or "" where there is no git to ask."""
        return subprocess.run(["git", "status", "--porcelain", "--untracked-files=no"], cwd=cwd, capture_output=True, text=True, env=dict(os.environ, GIT_OPTIONAL_LOCKS="0")).stdout

    def put(self, cmd, reading, rc, sec, total):
        with self.lock:
            self.results[cmd] = (reading, rc, sec)
            self.n += 1
            self.say(f"  {self.n}/{total} {reading} rc={rc} {sec:.0f}s {cmd}")

    def first(self, cmds, workers):
        q = queue.Queue()
        for item in sorted(enumerate(cmds), key=lambda t: not any(x in t[1] for x in LONG)):
            q.put(item)
        failed = []

        def loop(k):
            cwd, gen = os.path.join(self.tmp, f"w{k}"), 0
            copy_tree(self.tree, cwd)
            clean = self.changed(cwd)
            while True:
                try:
                    i, c = q.get_nowait()
                except queue.Empty:
                    return
                rc, sec, build = self.once(c, cwd, False, "%03d" % i)
                bad = build == "FAILED" or (rc and not build)
                if bad:
                    failed.append((i, c))
                self.put(c, "FAILED" if bad else "UNREAD" if build else "OK", rc, sec, len(cmds))
                if self.changed(cwd) != clean:
                    self.say(f"  ⚠️  it left a tracked file changed, so this worker takes a fresh copy: {c}")
                    gen += 1
                    cwd = os.path.join(self.tmp, f"w{k}-{gen}")
                    copy_tree(self.tree, cwd)

        def work(k):
            try:
                loop(k)
            except Exception as e:                  # noqa: BLE001 — whatever it was, the commands it did not read must be named
                with self.lock:
                    self.dead.append(f"worker {k + 1}: {type(e).__name__}: {str(e)[:200]}")
        ts = [threading.Thread(target=work, args=(k,)) for k in range(max(1, min(workers, len(cmds))))]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        for i, c in sorted(failed):                 # each failure again, ALONE, in a fresh copy
            cwd = os.path.join(self.tmp, f"solo{i}")
            copy_tree(self.tree, cwd)
            rc, sec, build = self.once(c, cwd, False, "%03d-solo" % i)
            self.results[c] = ("RED" if build == "FAILED" else "UNREAD" if build else "RED" if rc else "CONTENTION", rc, sec)
            self.say(f"  {self.results[c][0]} rc={rc} {sec:.0f}s, alone: {c}")

    def read_lean(self):
        """Each UNREAD command, alone and on the real build lock."""
        cwd = os.path.join(self.tmp, "lean")
        todo = [c for c, r in self.results.items() if r[0] == "UNREAD"]
        if todo:
            copy_tree(self.tree, cwd)
        for k, c in enumerate(todo):
            rc, sec, build = self.once(c, cwd, True, "lean-%02d" % k)
            self.results[c] = ("RED" if build == "FAILED" else "UNREAD" if build else "RED" if rc else "OK", rc, sec)
            self.say(f"  {self.results[c][0]} rc={rc} {sec:.0f}s, on the build lock: {c}")


def verdict(cmds, results, accepted, own=(), dead=(), logs=None, say=print):
    """Print what was not read and what is red, by name; return the exit code. `cmds` is the LIST: one with no result has NO READING."""
    by = {}
    for c in cmds:
        by.setdefault(results.get(c, ("NO READING",))[0], []).append(c)
    unread = by.get("UNREAD", [])
    left = [c for c in unread if c not in accepted]
    stale = [c for c in accepted if c not in unread]
    say("── " + ", ".join(f"{len(by[k])} {k}" for k in ("OK", "CONTENTION", "RED", "UNREAD", "NO READING", "FAILED") if k in by) + f", of {len(cmds)} commands")
    for d in dead:
        say(f"  ⛔ A WORKER DIED, {d}")
    lost = by.get("NO READING", []) + by.get("FAILED", [])      # FAILED is a first reading whose second never came
    for c in lost:
        say(f"  ⛔ NO READING, nothing finished it, so it is not green: {c}")
    for c in left:
        say(f"  ⛔ UNREAD, its build was refused, so this is neither red nor green: {c}")
    for c in unread:
        if c in accepted:
            say(f"  ⚠️  UNREAD, accepted by name; it exited {results[c][1]}, and anything it found besides the refused build is in {(logs or {}).get(c, 'its log')}.log: {c}")
    if left:
        say("     read them: python3 scripts/preflight_pool.py --read-lean   (or each command above, alone)")
    for c in by.get("RED", []):
        say(f"  ⛔ RED: {c}")
    for ln in own:
        say(f"  ⛔ RED, preflight.sh's own check: {ln}")
    for c in stale:
        say(f"  ⛔ --accept-unread names a command that is not UNREAD: {c}")
    return 1 if by.get("RED") or own or stale or lost or dead or not cmds else 3 if left else 0


def cli(tmp, arm):
    """The real command line over a small tree of its own: planted gates, a planted preflight.sh, a wrapper that refuses an empty lock and can be told that the
    imports do not build. kent's read of #282: ten of seventeen mutants passed while the arms called the parts and never the whole."""
    fleet = os.path.join(tmp, "cli")
    repo = os.path.join(fleet, "repo")
    os.makedirs(os.path.join(repo, "scripts"))
    os.makedirs(os.path.join(repo, os.path.dirname(DRIVER)))
    open(os.path.join(repo, DRIVER), "w", encoding="utf-8").close()
    for f in ("preflight_pool.py", "lean_route.py", "scratch.py", "portable.py"):
        with open(os.path.join(HERE, f), encoding="utf-8") as a, open(os.path.join(repo, "scripts", f), "w", encoding="utf-8") as b:
            b.write(a.read())
    w = os.path.join(fleet, "saltbuild.sh")
    with open(w, "w", encoding="utf-8") as fh:
        fh.write('#!/bin/bash\nif [ -n "${SALTBUILD_LOCK+x}" ] && [ -z "$SALTBUILD_LOCK" ]; then echo "saltbuild EXIT=76 (empty lock)"; exit 76; fi\n'
                 'if [ "${1##*/}" = imports.lean ]; then printf "saltbuild: audit: building the imports first:\\nsaltbuild: ⛔ the imports did NOT build\\nsaltbuild EXIT=1\\n"; exit 1; fi\n'
                 '[ "$1" = busy ] && { echo "saltbuild EXIT=75 (lock wait)"; exit 75; }\necho "lock=${SALTBUILD_LOCK-default}"; echo "saltbuild EXIT=0"\n')
    os.chmod(w, 0o755)
    route = 'import subprocess, sys\nr = subprocess.run([sys.executable, "scripts/lean_route.py", %s], capture_output=True, text=True)\n'
    gates = {"ok": "", "red": "raise SystemExit(1)\n", "lean": route % '"build", "X86"' + "raise SystemExit(r.returncode)\n",
             "imports": route % '"lean", "imports.lean"' + "raise SystemExit(r.returncode)\n", "imports_swallowed": route % '"lean", "imports.lean"',
             "busy": route % '"build", "busy"', "caller_lock": route % '"build", "X86"' + 'raise SystemExit("lock=/mine" not in r.stdout)\n',
             "argv_swallowed": route % '"build", "X.lean"',
             "flip": 'import os\nif "solo" not in os.getcwd():\n    raise SystemExit(1)\n' + route % '"build", "X86"' + "raise SystemExit(r.returncode)\n",
             "writes": 'open("data.txt", "w").write("changed")\n', "reads": 'raise SystemExit(open("data.txt").read() != "as committed")\n',
             "solo1": 'import os\nraise SystemExit("solo" not in os.getcwd() or os.path.exists("left"))\n', "fresh": 'import os\nopen("left", "w").close()\nraise SystemExit("solo" not in os.getcwd())\n'}
    for g, body in gates.items():
        with open(os.path.join(repo, "scripts", f"g_{g}.py"), "w", encoding="utf-8") as fh:
            fh.write(body)
    with open(os.path.join(repo, "data.txt"), "w", encoding="utf-8") as fh:
        fh.write("as committed")
    git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "core.hooksPath=/dev/null", "-c", "gc.auto=0", "-c", "maintenance.auto=false", "-C", repo]
    for a in (["init", "-q"], ["add", "scripts", "data.txt"], ["commit", "-q", "-m", "planted"]):
        subprocess.run([*git, *a], check=True, capture_output=True)

    def run(names, *args, shell="", cut=False, env=None):
        with open(os.path.join(repo, "scripts", "preflight.sh"), "w", encoding="utf-8") as fh:
            fh.write("#!/bin/bash\n" + ANCHOR + shell + "".join(f"python3 scripts/g_{n}.py\n" for n in names) + ("set -u; echo $nowhere\n" if cut else "") + f'echo "{LAST} (planted)"\n')
        r = subprocess.run([sys.executable, "scripts/preflight_pool.py", "--workers", "2", *args], cwd=repo, capture_output=True, text=True,
                           env={**{k: v for k, v in os.environ.items() if k != "SALTBUILD_LOCK"}, **(env or {})})
        return r.returncode, r.stdout + r.stderr
    g = "python3 scripts/g_%s.py"
    rc, out = run(["ok", "lean"])
    arm("CLI: an unread gate exits 3 and is named", rc == 3 and "UNREAD, its build" in out and g % "lean" in out, (rc, out[-300:]))
    rc, out = run(["ok", "lean"], "--read-lean")
    arm("CLI: read on the lock, it exits 0", rc == 0 and "2 OK, of 2 commands" in out, (rc, out[-300:]))
    rc, out = run(["ok", "lean"], "--accept-unread", g % "lean")
    arm("CLI: accepted by name it exits 0, and the line says what it exited with", rc == 0 and "accepted by name; it exited 2" in out, (rc, out[-300:]))
    rc, out = run(["ok", "red"], "--accept-unread", g % "red")
    arm("CLI: a RED is not excused by an acceptance", rc == 1 and "RED: " + g % "red" in out, (rc, out[-300:]))
    rc, out = run(["imports", "imports_swallowed"], "--read-lean")
    arm("CLI: a gate whose imports do not build is RED on the lock, a swallowed one too", rc == 1 and "2 RED, of 2 commands" in out, (rc, out[-300:]))
    rc, out = run(["busy"], "--read-lean")
    arm("CLI: a gate refused on the lock itself stays UNREAD, though it exits 0", rc == 3 and "1 UNREAD, of 1" in out, (rc, out[-300:]))
    rc, out = run(["caller_lock"], "--read-lean", env={"SALTBUILD_LOCK": "/mine"})
    arm("CLI: the caller's own lock path is kept", rc == 0, (rc, out[-300:]))
    rc, out = run(["ok"], shell='echo "  ⛔ FAIL uncommitted .lean change(s)"\n')
    arm("CLI: a check preflight.sh makes itself is RED", rc == 1 and "preflight.sh's own check" in out, (rc, out[-300:]))
    rc, out = run(["ok", "ok2"], cut=True)
    arm("CLI: a preflight.sh that dies while its list is written is refused", rc not in (0, 3) and "cut short" in out, (rc, out[-300:]))
    rc, out = run(["writes", "reads"], "--workers", "1")
    arm("CLI: what one command writes the next does not read", rc == 0 and "fresh copy: " + g % "writes" in out, (rc, out[-300:]))
    rc, out = run(["argv_swallowed"])
    arm("CLI: a build that could not be asked for is RED at once, though its gate exits 0", rc == 1 and "1 RED, of 1" in out, (rc, out[-300:]))
    rc, out = run(["flip"])
    arm("CLI: a gate refused only in its second run is UNREAD, not RED", rc == 3 and "1 UNREAD, of 1" in out, (rc, out[-300:]))
    rc, out = run(["fresh", "solo1"], "--workers", "1")
    arm("CLI: each failure is run again in a copy of its own", rc == 0 and "2 CONTENTION" in out, (rc, out[-300:]))
    logs = os.path.join(tmp, "old-logs")
    os.makedirs(logs)
    with open(os.path.join(logs, "000.refused"), "w", encoding="utf-8") as fh:
        fh.write("NEVER-STARTED an older run\n")
    rc, out = run(["ok"], "--logs", logs)
    arm("CLI: an older run's record colours nothing", rc == 0 and "1 OK, of 1" in out, (rc, out[-300:]))
    rc, out = run(["ok"], shell="python3 scripts/g_ok.py $(git commit-tree HEAD^{tree} -p HEAD -m planted)\n")
    sha = re.search(r"g_ok.py ([0-9a-f]{40})", out)
    with open(os.path.join(repo, "scripts", "g_sees.py"), "w", encoding="utf-8") as fh:
        fh.write('import subprocess, sys\nraise SystemExit(subprocess.run(["git", "cat-file", "-e", sys.argv[1]]).returncode)\n')
    rc, out = run([], shell="python3 scripts/g_sees.py $(git commit-tree HEAD^{tree} -p HEAD -m planted)\n")
    arm("CLI: a commit preflight.sh makes while its list is written is readable by the gates, in a plain clone", sha is not None and rc == 0, (rc, out[-300:]))
    lock = os.path.join(repo, ".lake", "unreadable")
    with open(lock, "w", encoding="utf-8") as fh:
        fh.write("x")
    os.chmod(lock, 0)
    rc, out = run(["ok", "red"])
    if os.access(lock, os.R_OK):
        print("  ·  (this user reads every file, so a failing copy is planted by a missing `cp` instead)")
        rc, out = run(["ok", "red"], env={"PATH": os.path.dirname(sys.executable) + os.pathsep + "/nonexistent"})
    os.chmod(lock, 0o600)
    arm("CLI: when every worker dies the run is not green, each worker is named and so is each command", rc == 1 and out.count("A WORKER DIED") == 2 and out.count("NO READING, nothing") == 2, (rc, out[-400:]))


def selftest():
    tmp = scratch.mkdtemp("x86lean-ppool-")
    bad = 0

    def arm(name, ok, got=""):
        nonlocal bad
        bad += not ok
        print(f"  {'✔' if ok else '⛔'} {name}" + ("" if ok else f"   GOT {got}"))
    # A tree with its own wrapper beside it: refuses an empty lock as the fleet's does, and otherwise builds (`red` fails).
    tree = os.path.join(tmp, "t", "repo")
    os.makedirs(os.path.join(tree, "scripts"))
    for f in ("lean_route.py",):
        with open(os.path.join(HERE, f), encoding="utf-8") as a, open(os.path.join(tree, "scripts", f), "w", encoding="utf-8") as b:
            b.write(a.read())
    run = os.path.join(tmp, "run")
    os.makedirs(run)
    w = os.path.join(run, "saltbuild.sh")           # the copies live under `run`, so their sibling wrapper is this one
    with open(w, "w", encoding="utf-8") as fh:
        fh.write('#!/bin/bash\nif [ -n "${SALTBUILD_LOCK+x}" ] && [ -z "$SALTBUILD_LOCK" ]; then echo "saltbuild EXIT=76 (empty lock)"; exit 76; fi\n'
                 'r=0; [ "$1" = red ] && r=1; echo "saltbuild EXIT=$r"; exit $r\n')
    os.chmod(w, 0o755)
    gate = "python3 scripts/lean_route.py build "
    ok, red = "true", "echo a finding; exit 1"
    refused, swallowed, hidden = gate + "X86", gate + "Tests || true", gate + "red"
    crowd = 'case "$PWD" in */solo*) exit 0 ;; *) exit 1 ;; esac'
    os.chdir(tmp)                                   # so that `logs` is a relative path, as `--logs DIR` may be
    p = Pool(tree, run, "logs", say=lambda _s: None)
    p.first([ok, red, refused, swallowed, hidden, crowd], 3)
    r = {c: v[0] for c, v in p.results.items()}
    arm("a command that exits 0 is OK", r[ok] == "OK", r[ok])
    arm("a command that fails, twice, is RED", r[red] == "RED", r[red])
    arm("a gate whose build was refused is UNREAD, not RED", r[refused] == "UNREAD", r[refused])
    arm("a gate that swallows the refusal and exits 0 is UNREAD, not OK", r[swallowed] == "UNREAD", r[swallowed])
    arm("a gate that would be red is UNREAD while its build is refused, the shape that hid one", r[hidden] == "UNREAD", r[hidden])
    arm("a command that fails only beside the others is CONTENTION", r[crowd] == "CONTENTION", r[crowd])
    said = []
    v = lambda res, acc=(), own=(): verdict(list(res), {c: (x, 0, 0) for c, x in res.items()}, list(acc), own, (), None, said.append)
    arm("a RED exits 1, beside an UNREAD one too", v(r) == 1)
    arm("every UNREAD command is named in the report", all(any(c in s for s in said) for c in (refused, swallowed, hidden)), said)
    arm("an UNREAD one alone exits 3", v({ok: "OK", refused: "UNREAD"}) == 3)
    arm("an UNREAD one accepted by its whole name exits 0", v({ok: "OK", refused: "UNREAD"}, [refused]) == 0)
    said.clear()
    arm("a part of the name accepts nothing: the gate is still named UNREAD", v({ok: "OK", refused: "UNREAD"}, [gate.strip()]) == 1 and any("neither red nor green" in s and refused in s for s in said), said)
    arm("accepting a command that was read exits 1", v({ok: "OK"}, [ok]) == 1)
    arm("a check preflight.sh makes itself counts as RED", v({ok: "OK"}, (), ["⛔ FAIL uncommitted .lean change(s)"]) == 1)
    arm("all read and green exits 0", v({ok: "OK", crowd: "CONTENTION"}) == 0)
    p.read_lean()
    r = {c: v_[0] for c, v_ in p.results.items()}
    arm("on the lock, the refused gate reads OK", r[refused] == "OK", r[refused])
    arm("on the lock, the hidden red is RED", r[hidden] == "RED", r[hidden])
    cli(tmp, arm)
    # The list is the real preflight's.
    ltmp = scratch.mkdtemp("x86lean-ppool-list-")
    cmds, _own = derive(ROOT, ltmp)
    sh = open(os.path.join(HERE, "preflight.sh"), encoding="utf-8").read()
    arm(f"the real preflight's list is read ({len(cmds)} commands)", len(cmds) > 100, len(cmds))
    for c, why in (("python3 scripts/check_evex_elem.py", "a Lean gate read from ci.yml"), ("./scripts/segment_redprobe.sh", "a shell probe"),
                   ("python3 scripts/primitive_census.py --silicon-join", "a command preflight_flags.py plans"),
                   ("bash scripts/kernel_drift_selftest_gate.sh", "a `bash` call")):
        arm(f"the list holds {why}: {c}", c in cmds)
    loop = re.search(r"for g in (check_claims[^;]*); do", sh)
    names = re.findall(r"check_\w+", loop.group(1)) if loop else []
    arm(f"the list holds each of the hand loop's {len(names)} gates", len(names) > 10 and all(f"python3 scripts/{g}.py" in cmds for g in names))
    budget = [c for c in cmds if "--register-budget" in c]
    cp = os.path.join(ltmp, "derive")
    go = lambda: subprocess.run(["/bin/bash", "-c", budget[0]], cwd=cp, capture_output=True).returncode if budget else None
    first = go()
    with open(os.path.join(cp, "scripts", "kernel_delta_budget.txt"), "a", encoding="utf-8") as fh:
        fh.write("# planted\n")
    arm("the delta budget's derivation and its diff are one command, green on this tree and red on a changed budget", len(budget) == 1 and first == 0 and go() == 1, (budget, first))
    arm("no command is listed twice", len(cmds) == len(set(cmds)))
    print("preflight_pool selftest:", "PASS" if not bad else f"FAIL, {bad} arm(s)")
    return 1 if bad else 0


def main():
    utf8_stdio()
    strict_flags(__file__)
    ap = argparse.ArgumentParser(description="the preflight's own commands, side by side; a gate that did not run is UNREAD")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--only", default="", help="only the commands that contain this text")
    ap.add_argument("--logs", default="", help="keep one log a command here (default: a temporary folder, removed)")
    ap.add_argument("--read-lean", action="store_true")
    ap.add_argument("--accept-unread", action="append", default=[], metavar="COMMAND")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    tmp = scratch.mkdtemp("x86lean-ppool-")
    cmds, own = derive(ROOT, tmp)
    cmds = [c for c in cmds if a.only in c]
    if a.list:
        print("\n".join(cmds))
        return 0
    if not cmds:
        print(f"preflight_pool REFUSED: no command of the preflight contains {a.only!r}", file=sys.stderr)
        return 2
    how, exe = lean_route.route(ROOT)
    if how != "wrapper":
        print(f"preflight_pool REFUSED: {lean_route.describe(how, exe)}; with no lock to refuse, {a.workers} workers would elaborate at once. Run scripts/preflight.sh.", file=sys.stderr)
        return 2
    if not os.path.exists(os.path.join(ROOT, DRIVER)):
        print(f"preflight_pool REFUSED: {DRIVER} is not built, and a gate that runs it would fail for that alone: python3 scripts/lean_route.py build x86lean-diff", file=sys.stderr)
        return 2
    # The copies sit in a folder with the wrapper beside them, so a copy takes the route the tree takes.
    os.symlink(os.path.realpath(exe), os.path.join(tmp, "saltbuild.sh"))
    say = lambda s: print(s, flush=True)
    say(f"preflight_pool: {len(cmds)} commands of preflight.sh, {a.workers} workers, the build lock refused")
    p = Pool(ROOT, tmp, a.logs or os.path.join(tmp, "logs"), say)
    p.first(cmds, a.workers)
    if a.read_lean:
        p.read_lean()
    return verdict(cmds, p.results, a.accept_unread, own, p.dead, p.log_of, say)


if __name__ == "__main__":
    sys.exit(main())
