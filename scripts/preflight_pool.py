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
  python3 scripts/preflight_pool.py --checks                                     the short list before a push: each `… --check` and each bare check_*.py
  python3 scripts/preflight_pool.py --selftest

THE LIST IS THE PREFLIGHT'S OWN: `preflight.sh` is run in a copy of the tree with every script call intercepted and written down, so a
gate added there is here with no second list. Each worker has its own copy, because a selftest may rewrite a tracked file; a command that
leaves a file changed or a new one behind is named, and the next command gets a fresh copy, on the build lock too.

`--checks` (D751, row 505) is a part of that list and no second one. Because it is what a head runs before a push, it asks a second reader first: `named`
reads ci.yml and scrub.yml by their text alone, every job, and a gate that one of them names and the list does not hold is a refusal, rc 2, by name.
So is a line that names one in a shape `named` can not read (a variable, a quoted word, any word before `python3` in its command: D764). A `check_*.py --verbose` is a bare one (D756): the word
changes what is printed. What the short list leaves out, of the preflight and of every job of the two workflows, is counted when it starts, and printed by name when it ends, but for
the self-tests.

The check `preflight.sh` makes in its own shell (an uncommitted `.lean` file) it makes while the list is written: its FAIL line is printed and
counts as RED. The delta budget's two lines there, a derivation and a diff, are one command here.

⚠️ NOT READ HERE, AND SAID SO:
  - master's last CI verdict, which is `preflight.sh`'s second half and needs the forge;
  - what an accepted UNREAD command found besides the build it was refused: its exit code and the end of its log are printed beside the acceptance;
  - whether a build whose wrapper was KILLED had begun: it gave no verdict, so it counts as never started;
  - a build asked for through another door than `lean_route.py`, or by a child whose environment lost the variable, in a gate that swallows the failure;
  - a build that a caller of `lean_route.run` cut short with `timeout=`, in a gate that swallows that (no call passes one);
  - what a command leaves in a file git ignores, or in `.lake`, `run` or `vendor`. And the copies of a linked worktree share its objects, refs, config, hooks and
    worktree list: each has an index and a HEAD of its own, so no command's `git add`, `git diff` or commit reaches the caller's, but one that writes a ref by name, a
    setting, a hook or a worktree does.
"""
import argparse
import hashlib
import os
import queue
import re
import shlex
import shutil
import socket
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lean_route                                   # noqa: E402
import scratch                                      # noqa: E402
from portable import drop_callers_git, strict_flags, utf8_stdio   # noqa: E402

ROOT = os.path.dirname(HERE)
REFUSALS = lean_route.REFUSALS_ENV
ANCHOR = 'cd "$(dirname "$0")/.."\n'
LAST = "── master's LAST CI VERDICT"
DRIVER = os.path.join(".lake", "build", "bin", "x86lean-diff")


# Started first, so that the last worker is not left alone with one of them: minutes each, where the median command takes under a second. An
# order only: a name here that the list does not hold does nothing, and nothing is left out by it.
LONG = ("census_redprobe.py", "kernel_drift_selftest_gate.sh", "oracle_availability.py --check-encodings", "claimed_forms.py --selftest",
        "check_private_paths.py --history", "check_claims.py --selftest", "kernel_drift.py --gap")


# A differential's raw records (7 GB for one run). No fresh clone has the folder, so no gate may need it; and a copy of it, though it shares its blocks,
# HOLDS them: the caller's own delete gave nothing back while a pool ran (row 342, 12-18).
RAW = ("run",)


def copy_tree(src, dst, skip=()):
    """A copy of the tree, its untracked files included, less the top-level names in `skip`; copy-on-write where the file system has it."""
    flags = ["-cR"] if sys.platform == "darwin" else ["-a", "--reflink=auto"]
    os.mkdir(dst)
    subprocess.run(["cp", *flags, *[os.path.join(src, f) for f in sorted(os.listdir(src)) if f not in skip], dst], check=True)
    # A relative link that leaves the tree (`vendor/k-x86-64` in a worktree that shares another's) would point at nothing from the copy.
    for d in ("", "vendor"):
        for f in os.listdir(os.path.join(dst, d)) if os.path.isdir(os.path.join(dst, d)) else ():
            here, there = os.path.join(src, d, f), os.path.join(dst, d, f)
            if os.path.islink(there) and not os.path.isabs(os.readlink(there)) and os.path.exists(here) and not os.path.exists(there):
                os.remove(there)
                os.symlink(os.path.realpath(here), there)
    own_git(src, os.path.join(dst, ".git"))


def own_git(src, link):
    """A linked worktree's `.git` is a FILE that names its git directory, so a plain copy of the tree would have its caller's index and branch, and any
    `git diff` in it writes that index (kent's F1, D602 §7). The copy gets a git directory of its own: that one's files, with HEAD at the same commit and
    on no branch. Objects, refs, config, hooks and the list of worktrees stay shared, through `commondir`.
    ⛔ Not `diff.autoRefreshIndex=false`: under it git lists a file whose time alone changed, so every `.lean` file of a fresh copy reads as uncommitted."""
    if not os.path.isfile(link):
        return
    r = subprocess.run(["git", "rev-parse", "--path-format=absolute", "--git-dir", "--git-common-dir", "HEAD"], cwd=src, capture_output=True, text=True)
    here, common, head = (r.stdout.split("\n") + ["", "", ""])[:3]
    if r.returncode or here == common:
        raise SystemExit(f"preflight_pool REFUSED: {src}/.git is a file and not a linked worktree's, so a copy would write its caller's index: {(r.stderr or here).strip()}")
    if subprocess.run(["git", "config", "--get", "extensions.refstorage"], cwd=src, capture_output=True, text=True).stdout.strip() not in ("", "files"):
        raise SystemExit(f"preflight_pool REFUSED: {src}'s refs are not files, so a HEAD written in a copy detaches nothing and a commit there would move its caller's branch")
    os.remove(link)
    # a lock the caller holds is not the copy's; and a socket (git's file-system monitor keeps one there) cannot be copied
    shutil.copytree(here, link, ignore=lambda d, names: [n for n in names if n.endswith(".lock") or not (os.path.isfile(os.path.join(d, n)) or os.path.isdir(os.path.join(d, n)))])
    for name, text in (("commondir", common), ("HEAD", head)):
        with open(os.path.join(link, name), "w", encoding="utf-8") as fh:
            fh.write(text + "\n")


def derive(tree, tmp):
    """(the preflight's own command list, the FAIL lines of the checks it makes in its own shell). Nothing it names is run."""
    cp, out = os.path.join(tmp, "derive"), os.path.join(tmp, "list.txt")
    copy_tree(tree, cp, skip=(".lake", "vendor", *RAW))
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
    both = r'''t=$(mktemp "${TMPDIR:-/tmp}/x86lean-kdb.XXXXXX") && trap 'rm -f "$t"' EXIT && \1 "$t"\2 > /dev/null && diff scripts/kernel_delta_budget.txt "$t"'''
    cmds = [re.sub(r"^(.*--register-budget) \S+(.*)$", both, c) for c in cmds]
    if not cmds:
        raise SystemExit("preflight_pool REFUSED: the preflight's list came back EMPTY, so there is nothing to read:\n" + (r.stdout + r.stderr)[-800:])
    own = [ln.strip() for ln in r.stdout.split("\n") if "⛔ FAIL" in ln and "kernel_delta_budget" not in ln]
    return cmds, own


# What scrub.yml puts in `$BASE` on a pull request into the default branch (D773).
BASE = "--base refs/remotes/origin/master"


def is_check(cmd):
    """Is it a gate of the short list: `--check` as a word of its own, or a check_*.py with no argument but `--verbose` and the base of a pull request? `--check-window` and `--tree` are neither."""
    return "--check" in cmd.split() or re.search(r"/check_\w+\.py( --verbose( " + BASE + ")?)?$", cmd) is not None


def is_selftest(cmd):
    return re.search(r"(?<!\S)(?!--no-)[\w-]*self-?test(-[\w-]+)?(?!\S)|_selftest(_gate)?\.sh", cmd) is not None


# D756, D764: a script's name, or a mode, that a matrix fills in, and any word that is cut and goes on in the next line: which gate it is, is not in
# the text. A `${{ … }}` behind a `--flag` is that flag's value, and is let through. D783: a `$` in the script's own name, which a loop of the shell fills in, the same, and D791: for `sh`, `-m` and a path alone too.
_LOST = re.compile(r"python3\s+\S*\$\{\{|python3\s.*\\ |python3\s.*\s--\$\{\{|python3\s(?:.*\s)?(?!-)\S+\s+\$\{\{"
                   r"|python3\s+[\"']?(?:\./)?(?:scripts|hwprobe)/[\w./-]*\$|(?<![\w./-])(?:\./)?(?:scripts|hwprobe)/check_\w*\$"
                   r"|(?:(?<![\w./-])(?:ba)?sh\s+[\"']?(?:\./)?|(?<![\w.])\./)(?:scripts|hwprobe)/[\w./-]*\$|python3\s+-m\s+(?:scripts|hwprobe)\.[\w.]*\$")

# D764: where a command may begin. With any other word before it (`FOO=1`, `FOO="a b"`, `env`, `timeout 60`, `echo`) a gate is refused by its line, whatever
# the word: each rule that named the words let one through.
_OPEN = re.compile(r"(?:^|[;&|({!]|(?<!\S)(?:run:|then|do|else|if|elif|while|until))\s*$")
# What these set reaches every command behind them, so a gate there is not the bare one (rows 549, 560).
_EXPORT = re.compile(r"(?<![\w./-])(?:export\s|(?:declare|typeset)\s(?:[^;&|]*\s)?-\w*x|set\s(?:[^;&|]*\s)?-(?:\w*a\w*(?![^\s;&|])|\w*o\s+allexport))")

# D772: a gate's file as the value of an option that says so, behind a script that is not one: `gate_scan.py push --paths-gate scripts/check_private_paths.py`.
# The command is the script in front, and `left_out` names it.
_HANDED = re.compile(r"(?<!\S)--[\w-]+-gate\s+scripts/check_\w+\.py(?!\S)")
_TAKES = re.compile(r"\s*python3 [\w./-]+\.py\s")


def named(texts):
    """(the gates of the short list that these workflow texts name, the lines that name one in a shape not read here). It reads text and no YAML: a
    line that goes on with `\\` is one line, a comment line is none and takes no line with it, and a step's name or its `if:` is not a command.
    `$BASE` behind a gate is scrub.yml's word for `--base`, which only a pull request has: the gate is read without it and with it, as two (D773). NOT READ: a step's `env:`, so
    a gate that such a block changes is named without the change; an `export` in a line before it, the same. REFUSED though sound, and loud: a branch of a `case` (`a) …`), a line with
    `${{` or `\\ ` behind its gate, `python3 ./scripts/…`, and a gate behind a bracket that has closed over an `export`."""
    cmds, unread = [], []
    for text in texts:
        text = re.sub(r"(?m)^[ \t]*#.*$", "", text)
        for ln in re.sub(r"\\\n\s*", " ", re.sub(r"(?<=\S)\\\n\s*", "\\\\ ", text)).splitlines():
            if re.match(r"\s*(-\s+)?(name|if):", ln):
                continue
            ln = re.sub(r"(python3 scripts/check_\w+\.py --verbose) \$BASE(?=\s*$)", r"\1; \1 " + BASE, ln)
            if _LOST.search(ln):
                unread.append(ln.strip())
                continue
            rest = ln
            for m in re.finditer(r"python3\s+(?:scripts|hwprobe)/[\w./-]+\.py(?:[ \t]+[\w./=,:-]+(?=[\s;&|)]|$))*", ln):
                after = ln[m.end():].lstrip(" \t")
                if not _OPEN.search(ln[:m.start()]) or _EXPORT.search(ln[:m.start()]):
                    continue
                if is_check(" ".join(m[0].split())) and (not after or after[0] in "#;&|)>" or re.match(r"\d>", after)):
                    cmds.append(" ".join(m[0].split()))
                    rest = rest[:m.start()] + " " * len(m[0]) + rest[m.end():]  # that one, not the first of its text (row 560)
            if _TAKES.match(rest):
                rest = _HANDED.sub(" ", rest)
            if re.search(r"(?<!\S)--check(?![\w-])|(?<![\w.-])check_\w+\.py( --verbose)?(?=\s*($|[;&|>)$\"'`]))", rest):
                unread.append(ln.strip())
    return list(dict.fromkeys(cmds)), unread


def short(cmds, tree):
    """(the short list, what refuses it). `cmds` is the preflight's own list; `named` over the two workflows of `tree` is the second reader."""
    texts = []
    for y in ("ci.yml", "scrub.yml"):
        with open(os.path.join(tree, ".github", "workflows", y), encoding="utf-8") as fh:
            texts.append(fh.read())
    want, unread = named(texts)
    why = [f"a workflow names it and the preflight's list does not hold it: {c}" for c in want if c not in cmds] + [f"a line that names a gate in a shape not read: {ln}" for ln in unread]
    if not want:
        why.append("the two workflows name no gate at all: nothing was read")
    return [c for c in cmds if is_check(c)], why


# a command of a workflow that is a script of this repository, or its own binary, to the end of that command. A script that is called by its path alone,
# and one that `-m` names, are such commands too (D783): with a word behind it, `./scripts/check_b.py x` was told nowhere.
_RUNS = re.compile(r"(?<![\w./\"-])(?:(?:python3|bash|sh)\s+(?:\./)?[\w.][\w./-]*\.(?:py|sh)|python3\s+-m\s+(?:scripts|hwprobe)(?:\.\w+)+|\./[\w./-]+\.(?:py|sh)|lake env \.lake/[\w./-]+)(?![\w.-])(?:(?!\s\d>)[^\n;&|>)])*")


def left_out(cmds, part, tree):
    """(how many self-tests, the names of the rest) of what `--checks` does not run: the preflight's other commands, and each command of ci.yml and
    scrub.yml, whatever its job, that no local list has (D764). A name is the script and its flags; a word that the runner fills in stands as it is written. NOT NAMED: what is no script of
    ours, `lake build` and the `git diff --exit-code` behind a generated file."""
    forge = []
    for y in ("ci.yml", "scrub.yml"):
        with open(os.path.join(tree, ".github", "workflows", y), encoding="utf-8") as fh:
            text = re.sub(r"(?m)(^|[ \t])#.*$|^[ \t]*(- )?(name|if|shell):.*$", "", fh.read())
        forge += [re.sub(r" \$BASE$", "", " ".join(m[0].split())) for m in _RUNS.finditer(re.sub(r"\\\n\s*", " ", text))]
    bare = lambda c: re.sub(r"^(python3|bash|sh) (\./)?|^\./", "", " ".join(c.split()))
    here = set(map(bare, cmds))
    rest = [c for c in cmds if c not in part]
    tests = [c for c in rest if is_selftest(c)]
    other = [c for c in rest if c not in tests] + [c for c in dict.fromkeys(forge) if bare(c) not in here and not is_selftest(c)]
    name = lambda c: bare(re.sub(r"^t=\$\(mktemp.*?(python3 \S+ --register-budget).*$", r"\1", c)).replace("scripts/", "")
    return len(tests), list(dict.fromkeys(name(c) for c in other))


class Copy:
    """One worker's copy of the tree; `after(cmd)` replaces it when the command left something behind that the next one would read."""

    def __init__(self, pool, name):
        self.pool, self.name, self.gen = pool, name, 0
        self.make()

    def make(self):
        self.cwd = os.path.join(self.pool.tmp, self.name + (f"-{self.gen}" if self.gen else ""))
        copy_tree(self.pool.tree, self.cwd, skip=RAW)
        self.clean = self.pool.state(self.cwd)

    def after(self, cmd):
        if self.pool.state(self.cwd) != self.clean:
            self.pool.say(f"  ⚠️  it left a file changed or a new one, so the next command takes a fresh copy: {cmd}")
            self.gen += 1
            self.make()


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
        sec = time.time() - t
        if not os.path.exists(env[REFUSALS]):
            return rc, sec, ""
        with open(env[REFUSALS], encoding="utf-8") as fh:       # a record cut short, an empty one too, is still a record: never green
            return rc, sec, "FAILED" if any(ln.startswith("FAILED ") for ln in fh) else "NEVER-STARTED"

    def state(self, cwd):
        """What a copy holds: its commit, the files changed or new, the text of every change, each new file's size and time, and its folders. Empty where there is no git to ask.
        `git diff` writes the index it refreshes: the copy's own (`own_git`)."""
        ask = lambda *a, must=True: subprocess.run(["git", *a], cwd=cwd, capture_output=True, check=must, env=dict(os.environ, GIT_OPTIONAL_LOCKS="0")).stdout
        if not ask("rev-parse", "--git-dir", must=False):
            return None
        names = ask("status", "--porcelain", "-z", "--untracked-files=all")     # a git that fails before and after would read "nothing changed" (D804)
        new = [os.path.join(os.fsencode(cwd), x[3:]) for x in names.split(b"\0") if x.startswith(b"?? ")]
        folders = sorted(d for top in os.listdir(cwd) if top not in (".git", ".lake", "run", "vendor") for d, _s, _f in os.walk(os.path.join(cwd, top)) if "__pycache__" not in d)
        return (ask("rev-parse", "HEAD"), names, hashlib.sha256(ask("diff", "HEAD", "--binary")).digest(),
                [(os.lstat(f).st_size, os.lstat(f).st_mtime_ns) for f in new if os.path.lexists(f)], folders)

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
            copy = Copy(self, f"w{k}")
            while True:
                try:
                    i, c = q.get_nowait()
                except queue.Empty:
                    return
                rc, sec, build = self.once(c, copy.cwd, False, "%03d" % i)
                bad = build == "FAILED" or (rc and not build)
                if bad:
                    failed.append((i, c))
                self.put(c, "FAILED" if bad else "UNREAD" if build else "OK", rc, sec, len(cmds))
                copy.after(c)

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
            copy_tree(self.tree, cwd, skip=RAW)
            rc, sec, build = self.once(c, cwd, False, "%03d-solo" % i)
            self.results[c] = ("RED" if build == "FAILED" else "UNREAD" if build else "RED" if rc else "CONTENTION", rc, sec)
            self.say(f"  {self.results[c][0]} rc={rc} {sec:.0f}s, alone: {c}")

    def read_lean(self):
        """Each UNREAD command, alone and on the real build lock."""
        todo = [c for c, r in self.results.items() if r[0] == "UNREAD"]
        copy = Copy(self, "lean") if todo else None
        for k, c in enumerate(todo):
            rc, sec, build = self.once(c, copy.cwd, True, "lean-%02d" % k)
            self.results[c] = ("RED" if build == "FAILED" else "UNREAD" if build else "RED" if rc else "OK", rc, sec)
            self.say(f"  {self.results[c][0]} rc={rc} {sec:.0f}s, on the build lock: {c}")
            if c != todo[-1]:
                copy.after(c)


def found(base, kept, say, most=40, wide=300):
    """What a command printed: where its log is, if the caller keeps logs, else the end of it, each line cut at `wide`, for the folder is removed when this tool ends."""
    if kept:
        say(f"       its log: {base}.log")
        return
    with open(base + ".log", encoding="utf-8", errors="replace") as fh:
        lines = fh.read().splitlines()[1:]          # the first is the command
    say(f"       the last {min(most, len(lines))} of the {len(lines)} line(s) it printed (`--logs DIR` keeps them whole):")
    for ln in lines[-most:]:
        say("       | " + ln[:wide] + (f" ... ({len(ln) - wide} more characters)" if len(ln) > wide else ""))


def verdict(cmds, results, accepted, own=(), dead=(), logs=None, say=print, kept=False, same=""):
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
            say(f"  ⚠️  UNREAD, accepted by name; it exited {results[c][1]}, and it may have found more than the refused build: {c}")
            if c in (logs or {}):
                found(logs[c], kept, say)
    if left:
        say(f"     read them: python3 scripts/preflight_pool.py{same} --read-lean   (or each command above, alone)")
    for c in by.get("RED", []):
        say(f"  ⛔ RED: {c}")
        if c in (logs or {}):
            found(logs[c], kept, say)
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
                 '[ "$1" = busy ] && { echo "saltbuild EXIT=75 (lock wait)"; exit 75; }\n[ "$1" = killed ] && kill -9 $$\necho "lock=${SALTBUILD_LOCK-default}"; echo "saltbuild EXIT=0"\n')
    os.chmod(w, 0o755)
    route = 'import subprocess, sys\nr = subprocess.run([sys.executable, "scripts/lean_route.py", %s], capture_output=True, text=True)\n'
    gates = {"vendored": 'import os\nraise SystemExit(not os.path.isdir("vendor/shared"))\n', "ok": "", "red": "raise SystemExit(1)\n", "lean": route % '"build", "X86"' + "raise SystemExit(r.returncode)\n",
             "imports": route % '"lean", "imports.lean"' + "raise SystemExit(r.returncode)\n", "imports_swallowed": route % '"lean", "imports.lean"',
             "busy": route % '"build", "busy"', "caller_lock": route % '"build", "X86"' + 'raise SystemExit("lock=/mine" not in r.stdout)\n',
             "argv_swallowed": route % '"build", "X.lean"',
             "flip": 'import os\nif "solo" not in os.getcwd():\n    raise SystemExit(1)\n' + route % '"build", "X86"' + "raise SystemExit(r.returncode)\n",
             "writes": 'open("data.txt", "w").write("changed")\n', "reads": 'raise SystemExit(open("data.txt").read() != "as committed")\n',
             "leaves": 'open("new.txt", "w").close()\n', "misses": 'import os\nraise SystemExit(os.path.exists("new.txt"))\n',
             "rewrites": 'open("data.txt", "w").write("dirty, and changed")\n', "rereads": 'raise SystemExit(open("data.txt").read() != "dirty already")\n',
             "loose_writes": 'open("loose.txt", "w").write("a longer text")\n', "loose_reads": 'raise SystemExit(open("loose.txt").read() != "loose")\n',
             "commits": 'import subprocess\nopen("data.txt", "w").write("in a commit")\nsubprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "core.hooksPath=/dev/null", "commit", "-qam", "x"], check=True)\n',
             "diffs": 'import subprocess\nsubprocess.run(["git", "diff", "--quiet", "HEAD"])\nsubprocess.run(["git", "add", "data.txt"], check=True)\n',
             "folder": 'import os\nos.mkdir("empty")\n', "no_folder": 'import os\nraise SystemExit(os.path.exists("empty"))\n', "ok3": "",
             "many": 'print("\\n".join("line %d" % i for i in range(100)))\nprint("w" * 5000)\nraise SystemExit(1)\n',
             "lean_writes": route % '"build", "X86"' + 'open("data.txt", "w").write("changed")\nraise SystemExit(r.returncode)\n',
             "lean_reads": route % '"build", "X86"' + 'raise SystemExit(r.returncode or open("data.txt").read() != "as committed")\n',
             "mixed": 'print("a finding of its own", flush=True)\n' + route % '"build", "X86"' + "raise SystemExit(r.returncode)\n", "says": 'print("what is wrong")\nraise SystemExit(1)\n',
             "killed": route % '"build", "killed"', "both": route % '"lean", "imports.lean"' + route % '"build", "busy"',
             "cut_record": 'import os\nopen(os.environ["%s"], "w").close()\n' % REFUSALS,
             "raw": 'import os\nraise SystemExit(os.path.exists("run"))\n', "raw_solo": 'import os\nraise SystemExit("solo" not in os.getcwd() or os.path.exists("run"))\n',
             "solo1": 'import os\nraise SystemExit("solo" not in os.getcwd() or os.path.exists("left"))\n', "fresh": 'import os\nopen("left", "w").close()\nraise SystemExit("solo" not in os.getcwd())\n'}
    for g, body in gates.items():
        with open(os.path.join(repo, "scripts", f"g_{g}.py"), "w", encoding="utf-8") as fh:
            fh.write(body)
    with open(os.path.join(repo, "data.txt"), "w", encoding="utf-8") as fh:
        fh.write("as committed")
    git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "core.hooksPath=/dev/null", "-c", "gc.auto=0", "-c", "maintenance.auto=false", "-C", repo]
    for a in (["init", "-q"], ["add", "scripts", "data.txt"], ["commit", "-q", "-m", "planted"]):
        subprocess.run([*git, *a], check=True, capture_output=True)

    def run(names, *args, shell="", cut=False, env=None, at=repo):
        with open(os.path.join(at, "scripts", "preflight.sh"), "w", encoding="utf-8") as fh:
            fh.write("#!/bin/bash\n" + ANCHOR + shell + "".join(f"python3 scripts/g_{n}.py\n" for n in names) + ("set -u; echo $nowhere\n" if cut else "") + f'echo "{LAST} (planted)"\n')
        r = subprocess.run([sys.executable, "scripts/preflight_pool.py", "--workers", "2", *args], cwd=at, capture_output=True, text=True, env={**bare, **(env or {})})
        return r.returncode, r.stdout + r.stderr
    # No git identity and no guessing one, as on a CI runner: an arm that leans on its author's reads red on the author's machine too.
    bare = {k: v for k, v in os.environ.items() if k not in ("SALTBUILD_LOCK", "EMAIL") and not k.startswith(("GIT_AUTHOR_", "GIT_COMMITTER_", "GIT_CONFIG"))}
    bare.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="user.useConfigOnly", GIT_CONFIG_VALUE_0="true")
    r = subprocess.run(["git", "commit-tree", "HEAD^{tree}", "-m", "planted"], cwd=repo, capture_output=True, text=True, env=bare)
    arm("CLI: the planted tree is read with no git identity, as a runner has none", r.returncode != 0 and not r.stdout, (r.returncode, r.stdout))
    made = "$(git -c user.name=t -c user.email=t@example.invalid commit-tree HEAD^{tree} -p HEAD -m planted)"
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
    flows = os.path.join(repo, ".github", "workflows")
    os.makedirs(flows)
    check, red_check = g % "ok" + " --check", g % "red" + " --check"
    for ask, ci, scrub, want, said in (
            ("the short list runs the gates and nothing else", check, red_check, 1, f"1 OK, 1 RED, of 2 commands"),
            ("a gate of scrub.yml that the preflight does not run is refused by name", check, g % "ok2" + " --check", 2, "does not hold it: " + g % "ok2" + " --check"),
            ("a gate with a variable is refused by its line", check, check + ' "$X"', 2, "in a shape not read: " + check + ' "$X"'),
            ("workflows that name no gate are refused", "true", "true", 2, "nothing was read")):
        for y, body in (("ci.yml", ci), ("scrub.yml", scrub)):
            with open(os.path.join(flows, y), "w", encoding="utf-8") as fh:
                fh.write(f"      - run: |\n          {body}\n")
        rc, out = run(["ok3"], "--checks", shell=check + "\n" + red_check + "\n")
        arm(f"CLI: --checks: {ask}", rc == want and said in out and g % "ok3" not in out, (rc, out[-300:]))
        if want == 1:
            arm("CLI: --checks: it says of how many commands, how many self-tests it leaves out, and names the rest", "2 commands of preflight.sh's 3 (--checks)" in out
                and "NOT ASKED by --checks: 0 self-tests, and by name: g_ok3.py\n" in out, (rc, out[-600:]))
    with open(os.path.join(flows, "scrub.yml"), "w", encoding="utf-8") as fh:
        fh.write("      - run: python3 scripts/g_forge.py --tree  # python3 scripts/g_no.py\n      - run: python3 scripts/g_forge.py --self-test\n")
    with open(os.path.join(flows, "ci.yml"), "w", encoding="utf-8") as fh:
        fh.write(f"      - run: {g % 'lean'} --check\n")
    rc, out = run(["ok3"], "--checks", "--only", "g_", shell=g % "lean" + " --check\n" + g % "ok" + " --selftest\n")
    arm("CLI: --checks: a self-test is counted, and a gate of scrub.yml alone is named", "1 self-tests, and by name: g_ok3.py · g_forge.py --tree\n" in out, (rc, out[-600:]))
    arm("CLI: --checks: the line that says how to read an UNREAD gate asks for the same list", rc == 3 and "preflight_pool.py --checks --only g_ --read-lean " in out, (rc, out[-600:]))
    rc, out = run(["lean"])
    arm("CLI: and for the whole list where that was asked, of which nothing is left out", rc == 3 and "preflight_pool.py --read-lean " in out and "NOT ASKED" not in out and "1 commands of preflight.sh's 1," in out, (rc, out[-600:]))
    shutil.rmtree(os.path.join(repo, ".github"))
    rc, out = run(["ok", "ok2"], cut=True)
    arm("CLI: a preflight.sh that dies while its list is written is refused", rc not in (0, 3) and "cut short" in out, (rc, out[-300:]))
    rc, out = run(["writes", "reads"], "--workers", "1")
    arm("CLI: what one command writes the next does not read", rc == 0 and "fresh copy: " + g % "writes" in out, (rc, out[-300:]))
    rc, out = run(["leaves", "misses"], "--workers", "1")
    arm("CLI: nor a new file it leaves", rc == 0 and "fresh copy: " + g % "leaves" in out, (rc, out[-300:]))
    with open(os.path.join(repo, "data.txt"), "w", encoding="utf-8") as fh:
        fh.write("dirty already")
    rc, out = run(["rewrites", "rereads"], "--workers", "1")
    arm("CLI: nor a second change to a file that was changed already", rc == 0 and "fresh copy: " + g % "rewrites" in out, (rc, out[-300:]))
    with open(os.path.join(repo, "data.txt"), "w", encoding="utf-8") as fh:
        fh.write("as committed")
    with open(os.path.join(repo, "loose.txt"), "w", encoding="utf-8") as fh:
        fh.write("loose")
    rc, out = run(["loose_writes", "loose_reads"], "--workers", "1")
    arm("CLI: nor a change to a file git does not track", rc == 0 and "fresh copy: " + g % "loose_writes" in out, (rc, out[-300:]))
    os.remove(os.path.join(repo, "loose.txt"))
    rc, out = run(["commits", "reads"], "--workers", "1")
    arm("CLI: nor what it commits", rc == 0 and "fresh copy: " + g % "commits" in out, (rc, out[-300:]))
    os.mkdir(os.path.join(repo, "run"))
    with open(os.path.join(repo, "run", "lean.txt"), "w", encoding="utf-8") as fh:
        fh.write("a differential's records")
    rc, out = run(["raw"], "--workers", "1")
    arm("CLI: a worker's copy has no run/, so a delete of the caller's gives its blocks back", rc == 0 and "1 OK, of 1 commands" in out, (rc, out[-300:]))
    rc, out = run(["raw_solo"], "--workers", "1")
    arm("CLI: nor has the copy a failure is asked in again, alone", "CONTENTION" in out and "1 RED" not in out, (rc, out[-300:]))
    arm("CLI: and the caller's own is as it was", os.listdir(os.path.join(repo, "run")) == ["lean.txt"])
    os.remove(os.path.join(repo, "run", "lean.txt"))
    os.rmdir(os.path.join(repo, "run"))
    rc, out = run(["folder", "no_folder"], "--workers", "1")
    arm("CLI: nor an empty folder", rc == 0 and "fresh copy: " + g % "folder" in out, (rc, out[-300:]))
    rc, out = run(["ok", "ok3", "writes", "reads"], "--workers", "1")
    arm("CLI: after the third command as after the first", rc == 0 and "fresh copy: " + g % "writes" in out, (rc, out[-300:]))
    rc, out = run(["lean", "lean_writes", "lean_reads"], "--read-lean", "--workers", "1")
    arm("CLI: and after the second on the build lock", rc == 0 and "3 OK, of 3 commands" in out, (rc, out[-300:]))
    os.mkdir(os.path.join(repo, "vendor"))
    os.mkdir(os.path.join(fleet, "shared"))
    os.symlink(os.path.join("..", "..", "shared"), os.path.join(repo, "vendor", "shared"))
    rc, out = run(["vendored"], "--workers", "1")
    arm("CLI: a link out of the tree is followed from the copy too", rc == 0 and "1 OK, of 1 commands" in out, (rc, out[-300:]))
    shutil.rmtree(os.path.join(repo, "vendor"))
    linked = os.path.join(fleet, "linked")
    subprocess.run([*git, "worktree", "add", "-q", "--detach", linked], check=True, capture_output=True)
    index = os.path.join(repo, ".git", "worktrees", "linked", "index")
    copy_tree(os.path.join(repo, ".lake"), os.path.join(linked, ".lake"))
    with open(os.path.join(linked, "data.txt"), "w", encoding="utf-8") as fh:
        fh.write("dirty already")
    held = lambda: (open(index, "rb").read(), os.stat(index).st_mtime_ns)
    at = lambda *a: subprocess.run([*git[:-1], linked, *a], check=True, capture_output=True, text=True).stdout.strip()
    was = held()
    rc, out = run(["rewrites", "rereads"], "--workers", "1", at=linked)
    arm("CLI: in a linked worktree the caller's index is read and never written, and a second change is still seen",
        rc == 0 and "fresh copy: " + g % "rewrites" in out and was == held(), (rc, out[-300:]))
    open(index + ".lock", "w", encoding="utf-8").close()
    rc, out = run(["diffs"], at=linked)
    os.remove(index + ".lock")
    arm("CLI: nor by a gate's own `git diff` and `git add`, which a lock the caller holds does not stop", rc == 0 and was == held(), (rc, out[-300:]))
    with open(os.path.join(linked, "data.txt"), "w", encoding="utf-8") as fh:
        fh.write("as committed")
    rc, out = run(["ok"], at=linked, shell='for f in $(git diff --name-only HEAD -- data.txt); do echo "  ⛔ FAIL uncommitted $f"; done\n')
    arm("CLI: nor by preflight.sh's while the list is written, and an unchanged file of a fresh copy is not read as changed", rc == 0 and was == held(), (rc, out[-300:]))
    at("checkout", "-q", "-b", "planted")
    was = held(), at("rev-parse", "planted")
    rc, out = run(["commits", "reads"], "--workers", "1", at=linked)
    arm("CLI: and a commit made in a copy of it does not move the caller's branch", rc == 0 and "fresh copy: " + g % "commits" in out and was == (held(), at("rev-parse", "planted")), (rc, out[-300:]))
    gitdir = os.path.dirname(index)
    was = held(), at("rev-parse", "planted")
    rc, out = run(["commits", "reads", "diffs"], "--workers", "1", at=linked, env={"GIT_DIR": gitdir, "GIT_INDEX_FILE": index, "GIT_WORK_TREE": linked})
    arm("CLI: nor where the caller's GIT_DIR is exported, as an alias and `rebase -x` do", rc == 0 and was == (held(), at("rev-parse", "planted")), (rc, out[-300:]))
    here = os.getcwd()
    os.chdir(gitdir)                                # a socket's whole path is at most 104 bytes
    with socket.socket(socket.AF_UNIX) as sock:
        sock.bind("ipc")
        os.chdir(here)
        rc, out = run(["ok"], at=linked)
    os.remove(os.path.join(gitdir, "ipc"))
    arm("CLI: a socket in its git directory does not stop the run", rc == 0 and "1 OK, of 1" in out, (rc, out[-300:]))
    table = os.path.join(fleet, "table")
    if subprocess.run([*git[:-2], "init", "-q", "--ref-format=reftable", table], capture_output=True).returncode:
        print("  ·  (this git has no reftable, so the arm that refuses one is not run)")
    else:
        copy_tree(os.path.join(repo, "scripts"), os.path.join(table, "scripts"))
        tgit = [*git[:-1], table]
        for a in (["add", "scripts"], ["commit", "-q", "-m", "planted"], ["worktree", "add", "-q", "--detach", table + "-linked"]):
            subprocess.run([*tgit, *a], check=True, capture_output=True)
        rc, out = run(["ok"], "--list", at=table + "-linked")
        arm("CLI: a linked worktree whose refs are not files is refused", rc not in (0, 3) and "refs are not files" in out, (rc, out[-300:]))
    apart = os.path.join(fleet, "apart")
    subprocess.run([*git[:-2], "clone", "-q", "--separate-git-dir", os.path.join(fleet, "apart.git"), repo, apart], check=True, capture_output=True)
    rc, out = run(["ok"], "--list", at=apart)
    arm("CLI: a `.git` file that is not a linked worktree's is refused", rc not in (0, 3) and "not a linked worktree's" in out, (rc, out[-300:]))
    rc, out = run(["many"])
    arm("CLI: the END of a long output is printed, 40 lines, and no line whole that is wider than 300",
        rc == 1 and "the last 40 of the 101 line(s)" in out and "| line 61\n" in out and "| line 60\n" not in out and "| " + "w" * 300 + " ... (4700 more characters)" in out, (rc, out[-300:]))
    rc, out = run(["lean_writes", "lean_reads"], "--read-lean", "--workers", "1")
    arm("CLI: nor, on the build lock, what the one before it wrote", rc == 0 and "2 OK, of 2 commands" in out, (rc, out[-300:]))
    rc, out = run(["mixed"], "--accept-unread", g % "mixed")
    arm("CLI: what an accepted command found is printed beside the acceptance", rc == 0 and "| a finding of its own" in out, (rc, out[-300:]))
    rc, out = run(["says"])
    arm("CLI: and what a RED one said", rc == 1 and "| what is wrong" in out, (rc, out[-300:]))
    rc, out = run(["mixed"], "--accept-unread", g % "mixed", "--logs", os.path.join(tmp, "kept-logs"))
    log = re.search(r"its log: (\S+)", out)
    text = open(log.group(1), encoding="utf-8").read() if log and os.path.exists(log.group(1)) else ""
    arm("CLI: with --logs the log it names is there after the run", rc == 0 and "a finding of its own" in text, (rc, out[-300:]))
    rc, out = run(["killed"], "--read-lean")
    arm("CLI: a gate whose wrapper was killed has no verdict: UNREAD, though it exits 0", rc == 3 and "1 UNREAD, of 1" in out, (rc, out[-300:]))
    rc, out = run(["both"], "--read-lean")
    arm("CLI: one build failed and one never started: RED", rc == 1 and "1 RED, of 1" in out, (rc, out[-300:]))
    rc, out = run(["cut_record"])
    arm("CLI: an empty record is a record: UNREAD, though its gate exits 0", rc == 3 and "1 UNREAD, of 1" in out, (rc, out[-300:]))
    rc, out = run(["lean"], "--read-lean", env={"SALTBUILD_LOCK": ""})
    arm("CLI: a caller's empty lock does not refuse the second reading", rc == 0 and "1 OK, of 1" in out, (rc, out[-300:]))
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
    rc, out = run(["ok"], shell=f"python3 scripts/g_ok.py {made}\n")
    sha = re.search(r"g_ok.py ([0-9a-f]{40})", out)
    with open(os.path.join(repo, "scripts", "g_sees.py"), "w", encoding="utf-8") as fh:
        fh.write('import subprocess, sys\nraise SystemExit(subprocess.run(["git", "cat-file", "-e", sys.argv[1]]).returncode)\n')
    rc, out = run([], shell=f"python3 scripts/g_sees.py {made}\n")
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
    drop_callers_git()      # D779: before the first `git init`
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
    arm("a command of the list with no result exits 1, though no worker is known to have died", verdict([ok, red], {ok: ("OK", 0, 0)}, [], say=said.append) == 1)
    arm("a worker that died after its last reading exits 1, though every command was read", verdict([ok], {ok: ("OK", 0, 0)}, [], dead=["worker 1"], say=said.append) == 1)
    p.read_lean()
    r = {c: v_[0] for c, v_ in p.results.items()}
    arm("on the lock, the refused gate reads OK", r[refused] == "OK", r[refused])
    arm("on the lock, the hidden red is RED", r[hidden] == "RED", r[hidden])
    cli(tmp, arm)
    # The short list, and the second reader that it is held to (D751).
    step = lambda body: "jobs:\n  b:\n    steps:\n      - name: python3 scripts/check_name.py --check\n        run: |\n" + "".join("          " + x + "\n" for x in body)
    arm("named: a line of a step's body, one after `;` and `&&`, one that goes on, one with its output sent away",
        named([step(["set -e", "python3 scripts/a.py --check", "echo x; python3 scripts/check_b.py", "true && python3 hwprobe/c.py --set-b --check > /dev/null",
                     "python3 scripts/d.py \\", "  --check", "python3 scripts/check_e.py 2>&1 | tail -1"])])
        == (["python3 scripts/a.py --check", "python3 scripts/check_b.py", "python3 hwprobe/c.py --set-b --check", "python3 scripts/d.py --check", "python3 scripts/check_e.py"], []))
    arm("named: `run:` on one line", named(["      - run: python3 scripts/a.py --check\n"]) == (["python3 scripts/a.py --check"], []))
    arm("named: no self-test, no other flag, no comment, no step's name",
        named([step(["python3 scripts/a.py --selftest", "python3 scripts/check_b.py --tree", "python3 scripts/c.py --check-window", "# python3 scripts/d.py --check"])]) == ([], []))
    for bad_line in ('python3 scripts/a.py --check --base "$BASE"', "python3 scripts/a.py --only 'x y' --check", 'python3 scripts/check_b.py "$ARG"', "python3 scripts/check_b.py $ARG",
                     "python3 -B scripts/a.py --check", "./scripts/check_b.py", "python3 tools/a.py --check", 'python3 scripts/a.py --check="$X"',
                     "FOO=1 python3 scripts/a.py --check", "FOO=1 python3 scripts/check_b.py", "cd scripts && python3 check_b.py", "cd scripts && python3 a.py --check",
                     "python3 scripts/check_${{ matrix.name }}.py", "python3 ${{ matrix.script }} --all", "python3 scripts/a.py --${{ matrix.mode }}",
                     'FOO="a b" python3 scripts/a.py --check', "FOO='a b' python3 scripts/check_b.py", "FOO=a\\ b python3 scripts/check_b.py", "FOO=$(git rev-parse HEAD) python3 scripts/check_b.py",
                     "env FOO=1 python3 scripts/check_b.py", "timeout 60 python3 scripts/a.py --check", "echo python3 scripts/check_b.py", "python3 scripts/a.py ${{ matrix.mode }}", "python3 scripts/a.py list ${{ matrix.mode }}",
                     "python3 scripts/check_b.py --verbose $OTHER", "python3 scripts/a.py --verbose $BASE --check",
                     "export FOO=1; python3 scripts/check_b.py", "true && export FOO=1 && python3 scripts/a.py --check", "if export FOO; then python3 scripts/check_b.py; fi",
                     "declare -x FOO=1; python3 scripts/check_b.py", "typeset -rx FOO=1 && python3 scripts/check_b.py", "declare -r -x FOO=1; python3 scripts/a.py --check",
                     "set -a; FOO=1; python3 scripts/check_b.py", "set -e -ua; FOO=1; python3 scripts/check_b.py", "set -eo allexport; FOO=1; python3 scripts/check_b.py"):
        got = named([step([bad_line, "python3 scripts/ok.py --check"])])
        arm(f"named: a shape not read is said, and never run cut short: {bad_line}", got == (["python3 scripts/ok.py --check"], [bad_line]), got)
    arm("named: a gate behind its own self-test is the gate, and what sets nothing for the next command changes none (row 560)",
        named([step(["python3 scripts/check_b.py --selftest && python3 scripts/check_b.py", "python3 scripts/a.py --selftest; python3 scripts/a.py --check", "declare -a X; python3 scripts/check_c.py",
                     "set -euo pipefail; python3 scripts/check_d.py", "declare X=a-x; python3 scripts/check_e.py", "set -e; echo -a; python3 scripts/check_f.py"])])
        == (["python3 scripts/check_b.py", "python3 scripts/a.py --check", *(f"python3 scripts/check_{x}.py" for x in "cdef")], []))
    arm("named: the changed one of two is still said", named([step(["python3 scripts/check_b.py; FOO=1 python3 scripts/check_b.py"])]) == (["python3 scripts/check_b.py"], ["python3 scripts/check_b.py; FOO=1 python3 scripts/check_b.py"]))
    arm("named: a word that goes on in the next line is not cut, in a flag or in the script's name",
        named([step(["python3 scripts/a.py --check --flag=foo\\", "bar", "python3 scripts/check_\\", "b.py", "python3 scripts/a.py --che\\", "ck"])])
        == ([], ["python3 scripts/a.py --check --flag=foo\\ bar", "python3 scripts/check_\\ b.py", "python3 scripts/a.py --che\\ ck"]))
    arm("named: a gate behind a separator or a word of the shell is one, an assignment that ended before it too",
        named([step(["X=1; python3 scripts/a.py --check", "if ! python3 scripts/check_b.py; then python3 scripts/check_c.py; else python3 scripts/check_d.py; fi", "(python3 scripts/check_e.py)",
                     "for x in 1 2; do python3 scripts/check_f.py; done", "{ python3 scripts/check_g.py; }", "false || python3 scripts/check_h.py | cat",
                     "if python3 scripts/check_i.py; then :; fi", "if false; then :; elif python3 scripts/check_j.py; then :; fi", "while python3 scripts/check_k.py; do break; done",
                     "until python3 scripts/check_l.py; do break; done"])])
        == (["python3 scripts/a.py --check"] + [f"python3 scripts/check_{x}.py" for x in "bcdefghijkl"], []))
    handed = "python3 .githooks/scan.py push --a-gate scripts/check_b.py --c-gate scripts/check_d.py \"$RANGE\""
    arm("named: a gate's file that is handed to another script is an argument of that one (D772)", named([step([handed, "python3 scripts/a.py --check"])]) == (["python3 scripts/a.py --check"], []))
    for bad_line in ("python3 .githooks/scan.py --a-gate scripts/check_b.py scripts/check_d.py", "python3 .githooks/scan.py --a scripts/check_b.py", "python3 .githooks/scan.py --a-gate scripts/check_b.py --check",
                     'python3 scripts/check_b.py --a-gate scripts/check_d.py "$X"', "FOO=1 python3 .githooks/scan.py --a-gate scripts/check_b.py", "echo --a-gate scripts/check_b.py",
                     "python3 .githooks/scan.py --a-gate scripts/check_b.py; echo scripts/check_d.py", "python3 .githooks/scan.py --a-gate scripts/check_b.py; echo done",
                     "for g in b c; do python3 scripts/check_$g.py; done", 'python3 "scripts/check_${g}.py" --verbose', "for t in a b; do python3 scripts/$t; done", "./scripts/check_$g.py x",
                     "sh scripts/$g.sh", "bash ./scripts/${g}_gate.sh", "python3 -m scripts.check_$g", "for g in b c; do ./scripts/$g.sh; done"):
        got = named([step([bad_line])])
        arm(f"named: and only there: {bad_line}", got == ([], [bad_line]), got)
    arm("named: a word behind a script's name that the shell fills in is let through", named([step(["bash scripts/a.sh $X", "cat scripts/$g.txt"])]) == ([], []))
    arm("named: a flag's value that a matrix fills in is let through", named([step(["python3 scripts/a.py --shard ${{ matrix.shard }}/8 --out s-${{ matrix.shard }}.json"])]) == ([], []))
    arm("named: `--verbose` changes what is printed, so the gate is a bare one, and scrub.yml's $BASE behind it asks it twice, as a push and as a pull request",
        named([step(["python3 scripts/check_b.py --verbose", "python3 scripts/check_c.py --verbose $BASE"])]) == (["python3 scripts/check_b.py --verbose", "python3 scripts/check_c.py --verbose", "python3 scripts/check_c.py --verbose --base refs/remotes/origin/master"], []))
    arm("named: a comment that ends in a backslash takes no command with it, and an `if:` that names a gate's file is no command",
        named([step(["# a note \\", "python3 scripts/a.py --check"]) + "      - if: contains(github.event.head_commit.message, 'scripts/check_b.py')\n        run: python3 scripts/check_c.py\n"
               + "        if: hashFiles('scripts/check_d.py')\n"]) == (["python3 scripts/a.py --check", "python3 scripts/check_c.py"], []))
    for c, want in (("python3 scripts/a.py --selftest", True), ("python3 scripts/a.py --self-test", True), ("python3 scripts/a.py selftest", True), ("python3 hwprobe/a.py --selftest-static", True),
                    ("bash scripts/kernel_drift_selftest_gate.sh", True), ("./scripts/axiom_gate_selftest.sh", True), ("lake env x compare-index-selftest", True), ("python3 scripts/selftest_skip.py --decide", False), ("python3 scripts/check_b.py --tree", False),
                    ("python3 scripts/a.py --no-selftest", False), ("python3 scripts/a.py --no-self-test", False), ("python3 scripts/a.py --notes-selftest", True)):
        arm(f"a self-test is told from a gate: {c}", is_selftest(c) == want)
    d = scratch.mkdtemp("x86lean-ppool-left-")
    os.makedirs(os.path.join(d, ".github", "workflows"))
    for y, runs in (("ci.yml", ["./scripts/check_b.py x", "python3 -m scripts.check_c x"]), ("scrub.yml", ["./scripts/d.sh", "echo ./e.py.txt", "python3 -m scripts.vacuity.f"])):
        with open(os.path.join(d, ".github", "workflows", y), "w", encoding="utf-8") as fh:
            fh.write(step(runs))
    got = left_out([], [], d)
    arm("a script that a workflow calls by its path alone, or by `-m`, is named with its words", got == (0, ["check_b.py x", "-m scripts.check_c x", "d.sh", "-m scripts.vacuity.f"]), got)
    # The list is the real preflight's.
    ltmp = scratch.mkdtemp("x86lean-ppool-list-")
    cmds, _own = derive(ROOT, ltmp)
    sh = open(os.path.join(HERE, "preflight.sh"), encoding="utf-8").read()
    arm(f"the real preflight's list is read ({len(cmds)} commands)", len(cmds) > 100, len(cmds))
    part, why = short(cmds, ROOT)
    arm(f"the short list holds every gate that ci.yml and scrub.yml name ({len(part)} commands)", len(part) > 100 and not why, (len(part), why[:3]))
    lost = [c for c in part if short([x for x in cmds if x != c], ROOT)[1] == []]
    arm("and a list that lost any one of them is refused", not lost, lost[:3])
    tests, others = left_out(cmds, part, ROOT)
    arm("each command is asked, counted as a self-test or named", len(part) + tests + sum(any(o in c.replace("scripts/", "") for o in others) for c in cmds if c not in part and not is_selftest(c)) == len(cmds),
        (len(cmds), len(part), tests, len(others)))
    arm("and scrub.yml's gates that no local list has are named, each with its flag, and not the two that are asked",
        {"check_infra_names.py --history", "check_pr_descriptions.py --open"} <= set(others) and sum(o.startswith(".githooks/gate_scan.py push --trailers-gate ") for o in others) == 1 and not [o for o in others if "--verbose" in o or is_selftest(o)], others)
    arm("so are ci.yml's, whatever their job, a hook's proof, and a command of the driver; a step's `shell:` is none, and `2>` is no word of one",
        {"kernel_drift.py --verify-ledger-all", ".githooks/prove_pre_push.sh", "axiom_gate.sh", "lake env .lake/build/bin/x86lean-diff undefined-column"} <= set(others) and not [o for o in others if "{0}" in o or o.endswith(" 2")], others)
    for c, why in (("python3 scripts/check_evex_elem.py", "a Lean gate read from ci.yml"), ("./scripts/segment_redprobe.sh", "a shell probe"),
                   ("python3 scripts/primitive_census.py --silicon-join", "a command preflight_flags.py plans"),
                   ("bash scripts/kernel_drift_selftest_gate.sh", "a `bash` call"), ("python3 scripts/check_infra_names.py --tree", "a gate of scrub.yml with its flag (D794)"),
                   ("python3 scripts/check_commit_trailers.py --range HEAD", "another, which the forge requires"),
                   ("python3 scripts/check_pr_descriptions.py --history", "a third"), ("python3 scripts/check_infra_names.py --range HEAD", "and the fourth")):
        arm(f"the list holds {why}: {c}", c in cmds)
    loop = re.search(r"for g in (check_claims[^;]*); do", sh)
    names = re.findall(r"check_\w+", loop.group(1)) if loop else []
    arm(f"the list holds each of the hand loop's {len(names)} gates", len(names) > 10 and all(f"python3 scripts/{g}.py" in cmds for g in names))
    budget = [c for c in cmds if "--register-budget" in c]
    cp = os.path.join(ltmp, "derive")
    own_tmp = os.path.join(ltmp, "tmp")
    os.mkdir(own_tmp)
    go = lambda: subprocess.run(["/bin/bash", "-c", budget[0]], cwd=cp, capture_output=True, env=dict(os.environ, TMPDIR=own_tmp)).returncode if budget else None
    first = go()
    with open(os.path.join(cp, "scripts", "kernel_delta_budget.txt"), "a", encoding="utf-8") as fh:
        fh.write("# planted\n")
    arm("the delta budget's derivation and its diff are one command, green on this tree and red on a changed budget", len(budget) == 1 and first == 0 and go() == 1, (budget, first))
    arm("and its temporary file is gone after each", "${TMPDIR" in "".join(budget) and not os.listdir(own_tmp), (budget, os.listdir(own_tmp)))
    arm("no command is listed twice", len(cmds) == len(set(cmds)))
    print("preflight_pool selftest:", "PASS" if not bad else f"FAIL, {bad} arm(s)")
    return 1 if bad else 0


def main():
    utf8_stdio()
    strict_flags(__file__)
    ap = argparse.ArgumentParser(description="the preflight's own commands, side by side; a gate that did not run is UNREAD")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--only", default="", help="only the commands that contain this text")
    ap.add_argument("--logs", default="", help="keep one log a command here (default: none is kept, and the end of a red or an accepted one is printed)")
    ap.add_argument("--read-lean", action="store_true")
    ap.add_argument("--accept-unread", action="append", default=[], metavar="COMMAND")
    ap.add_argument("--checks", action="store_true", help="only the short list before a push: each `--check` and each bare check_*.py")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    # What `git rebase -x`, an alias or a hook exports would aim the git of every copy at the caller's own repository, whatever folder it runs in.
    drop_callers_git()
    tmp = scratch.mkdtemp("x86lean-ppool-")
    cmds, own = derive(ROOT, tmp)
    whole, tests, others = len(cmds), 0, []
    if a.checks:
        part, why = short(cmds, ROOT)
        tests, others = left_out(cmds, part, ROOT)
        cmds = part
        if why:
            print("\n".join(["preflight_pool REFUSED: the short list is not whole:"] + ["  ⛔ " + x for x in why]), file=sys.stderr)
            return 2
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
    say(f"preflight_pool: {len(cmds)} commands of preflight.sh's {whole}{' (--checks)' if a.checks else ''}, {a.workers} workers, the build lock refused")
    p = Pool(ROOT, tmp, a.logs or os.path.join(tmp, "logs"), say)
    p.first(cmds, a.workers)
    if a.read_lean:
        p.read_lean()
    if a.checks:
        say(f"── NOT ASKED by --checks: {tests} self-tests, and by name: " + " · ".join(others))
    same = (" --checks" if a.checks else "") + (" --only " + shlex.quote(a.only) if a.only else "")
    return verdict(cmds, p.results, a.accept_unread, own, p.dead, p.log_of, say, bool(a.logs), same)


if __name__ == "__main__":
    sys.exit(main())
