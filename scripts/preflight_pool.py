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
  UNREAD      a build it asked for was REFUSED, whatever it then exited with: it is not a red and not a green
Whether a build was refused is recorded by `lean_route.py`, the one door every elaboration here goes through
(`X86LEAN_ROUTE_REFUSALS`), and not guessed from what the gate printed or from its exit code.

EXIT: 1 if anything is RED or a `--accept-unread` names a command that is not UNREAD; else 3 if a command is UNREAD and not accepted;
else 0. 2 is this tool refusing to start.

USAGE
  python3 scripts/preflight_pool.py [--workers N] [--only TEXT] [--logs DIR]     the lock refused: the Lean gates come back UNREAD, by name
  python3 scripts/preflight_pool.py --read-lean                                  then each UNREAD command, alone, on the build lock
  python3 scripts/preflight_pool.py --accept-unread '<the whole command>'        an UNREAD one you answer for, by name (repeatable)
  python3 scripts/preflight_pool.py --list                                       the commands, none run
  python3 scripts/preflight_pool.py --selftest

THE LIST IS THE PREFLIGHT'S OWN: `preflight.sh` is run in a copy of the tree with every script call intercepted and written down, so a
gate added there is here with no second list. Each worker has its own copy, because a selftest may rewrite a tracked file.

⚠️ NOT READ HERE, AND SAID SO: master's last CI verdict, which is `preflight.sh`'s second half and needs the forge; and the checks
`preflight.sh` makes in its own shell (the uncommitted `.lean` file, the budget's diff), which it makes while the list is written: their
FAIL lines are printed and count as RED.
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
    r = subprocess.run(["/bin/bash", "scripts/preflight.sh"], cwd=cp, capture_output=True, text=True, stdin=subprocess.DEVNULL, env=dict(os.environ, SALTBUILD_LOCK=""))
    cmds = list(dict.fromkeys(x.strip() for x in open(out, encoding="utf-8") if x.strip()))
    # `register-budget` writes a temporary file of preflight.sh's and is judged by its diff there, so it is that shell's own check.
    cmds = [c for c in cmds if "--register-budget" not in c]
    if not cmds:
        raise SystemExit("preflight_pool REFUSED: the preflight's list came back EMPTY, so there is nothing to read:\n" + (r.stdout + r.stderr)[-800:])
    own = [ln.strip() for ln in r.stdout.split("\n") if "⛔ FAIL" in ln and "kernel_delta_budget" not in ln]
    return cmds, own


class Pool:
    """Runs commands in copies of `tree`; `results[cmd]` is (reading, exit code, seconds)."""

    def __init__(self, tree, tmp, logs, say=print):
        logs = os.path.abspath(logs)                # a command runs in its own copy, where a relative path is another folder
        self.tree, self.tmp, self.logs, self.say, self.results = tree, tmp, logs, say, {}
        self.n, self.lock = 0, threading.Lock()
        os.makedirs(logs, exist_ok=True)

    def once(self, cmd, cwd, lean, tag):
        """(exit code, seconds, was a build refused) of one run. `lean` False refuses the build lock, by the wrapper's own rule."""
        base = os.path.join(self.logs, tag)
        env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", **{REFUSALS: base + ".refused"})
        env.pop("SALTBUILD_LOCK", None)
        if not lean:
            env["SALTBUILD_LOCK"] = ""              # set and empty: the wrapper exits 76 before it takes the lock
        if os.path.exists(env[REFUSALS]):
            os.remove(env[REFUSALS])
        t = time.time()
        with open(base + ".log", "w", encoding="utf-8") as fh:
            fh.write("$ " + cmd + "\n")
            fh.flush()
            rc = subprocess.call(["/bin/bash", "-c", cmd], cwd=cwd, stdout=fh, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, env=env)
        return rc, time.time() - t, os.path.exists(env[REFUSALS])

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

        def work(k):
            cwd = os.path.join(self.tmp, f"w{k}")
            copy_tree(self.tree, cwd)
            while True:
                try:
                    i, c = q.get_nowait()
                except queue.Empty:
                    return
                rc, sec, refused = self.once(c, cwd, False, "%03d" % i)
                if rc and not refused:
                    failed.append((i, c))
                self.put(c, "UNREAD" if refused else "FAILED" if rc else "OK", rc, sec, len(cmds))
        ts = [threading.Thread(target=work, args=(k,)) for k in range(max(1, min(workers, len(cmds))))]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        for i, c in sorted(failed):                 # each failure again, ALONE, in a fresh copy
            cwd = os.path.join(self.tmp, f"solo{i}")
            copy_tree(self.tree, cwd)
            rc, sec, refused = self.once(c, cwd, False, "%03d-solo" % i)
            self.results[c] = ("UNREAD" if refused else "RED" if rc else "CONTENTION", rc, sec)
            self.say(f"  {self.results[c][0]} rc={rc} {sec:.0f}s, alone: {c}")

    def read_lean(self):
        """Each UNREAD command, alone and on the real build lock."""
        cwd = os.path.join(self.tmp, "lean")
        todo = [c for c, r in self.results.items() if r[0] == "UNREAD"]
        if todo:
            copy_tree(self.tree, cwd)
        for k, c in enumerate(todo):
            rc, sec, refused = self.once(c, cwd, True, "lean-%02d" % k)
            self.results[c] = ("UNREAD" if refused else "RED" if rc else "OK", rc, sec)
            self.say(f"  {self.results[c][0]} rc={rc} {sec:.0f}s, on the build lock: {c}")


def verdict(results, accepted, own=(), say=print):
    """Print what was not read and what is red, by name; return the exit code."""
    by = {}
    for c, (reading, rc, _s) in results.items():
        by.setdefault(reading, []).append(c)
    unread = by.get("UNREAD", [])
    left = [c for c in unread if c not in accepted]
    stale = [c for c in accepted if c not in unread]
    say("── " + ", ".join(f"{len(by[k])} {k}" for k in ("OK", "CONTENTION", "RED", "UNREAD") if k in by) + f", of {len(results)} commands")
    for c in left:
        say(f"  ⛔ UNREAD, its build was refused, so this is neither red nor green: {c}")
    for c in unread:
        if c in accepted:
            say(f"  ⚠️  UNREAD, accepted by name: {c}")
    if left:
        say("     read them: python3 scripts/preflight_pool.py --read-lean   (or each command above, alone)")
    for c in by.get("RED", []):
        say(f"  ⛔ RED: {c}")
    for ln in own:
        say(f"  ⛔ RED, preflight.sh's own check: {ln}")
    for c in stale:
        say(f"  ⛔ --accept-unread names a command that is not UNREAD: {c}")
    return 1 if by.get("RED") or own or stale else 3 if left else 0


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
    v = lambda res, acc=(), own=(): verdict({c: (x, 0, 0) for c, x in res.items()}, list(acc), own, said.append)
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
    # The list is the real preflight's.
    cmds, _own = derive(ROOT, scratch.mkdtemp("x86lean-ppool-list-"))
    sh = open(os.path.join(HERE, "preflight.sh"), encoding="utf-8").read()
    arm(f"the real preflight's list is read ({len(cmds)} commands)", len(cmds) > 100, len(cmds))
    for c, why in (("python3 scripts/check_evex_elem.py", "a Lean gate read from ci.yml"), ("./scripts/segment_redprobe.sh", "a shell probe"),
                   ("python3 scripts/primitive_census.py --silicon-join", "a command preflight_flags.py plans"),
                   ("bash scripts/kernel_drift_selftest_gate.sh", "a `bash` call")):
        arm(f"the list holds {why}: {c}", c in cmds)
    loop = re.search(r"for g in (check_claims[^;]*); do", sh)
    names = re.findall(r"check_\w+", loop.group(1)) if loop else []
    arm(f"the list holds each of the hand loop's {len(names)} gates", len(names) > 10 and all(f"python3 scripts/{g}.py" in cmds for g in names))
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
    return verdict(p.results, a.accept_unread, own, say)


if __name__ == "__main__":
    sys.exit(main())
