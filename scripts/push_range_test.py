#!/usr/bin/env python3
"""push_range_test.py -- drive the "Scan the pushed delta" step of .github/workflows/scrub.yml on scratch repos.

WHY THIS EXISTS (row 280's siblings, 2026-12-20). Adapted from saltbench's scripts/push_range_test.py (main a20fccdc), which drives the
same range logic there; this repo's step has a different shape, so the cases and their expectations are this file's own. On saltbench
an old branch merged the default branch in (`gh pr update-branch`); the push's range BEFORE..HEAD then spanned 1,132 mainline commits,
and the private-paths scan went red on three lines the mainline's own ratchets (--tree, --history) hold as ACCEPTED. A push that brings
the mainline in must scan what the BRANCH adds over it, never the mainline again. Here that arm is the first one (a reachable, ancestor
BEFORE): it passes BEFORE..HEAD to check_private_paths.py and check_pr_descriptions.py.

A second member of the same class (saltbench #532 and #533, read by kent): a merge-base taken against the bare name "origin/<default>".
A TAG or local head of that name outranks refs/remotes/origin/<default> in `git merge-base`, so it chooses the range. Here that is the
else arm's subject range (and, after the fix, the first arm's merge-in test).

HOW: the run block of the step named "Scan the pushed delta" is cut out of the workflow file BY ITS OWN BYTES (never retyped), the
`${{ github.event.repository.default_branch }}` expression is replaced by the default branch's name (`main`, then
`master`: every case runs for both), and the block runs under `bash -e` (the runner's shell)
in a scratch clone, with `python3` on PATH a stub that records its arguments and exits 0. Each case asserts the exit code and what each
scanner received: check_private_paths.py `--range R` or `--tree`; check_pr_descriptions.py `--range R` or no range call at all.
No network: the "origin" is a bare repo under a temp dir. The clone keeps NO local default branch, as a runner's checkout of a feature
branch holds none, and refs/remotes/origin/main is re-fetched so its reflog holds its tip only, as one fetch leaves it.

Not driven, declared: a push that merges main in AND adds a branch commit in the same push; a merge of a sibling branch that had merged
main; a branch fast-forwarded to the main tip; refs/remotes/origin/<default> absent on the runner (the first arm then keeps BEFORE..HEAD,
and the else arm's `MB=$(git merge-base ...)` fails the step); the prose-lean job's `--base`, outside this step.

usage: python3 scripts/push_range_test.py [workflow]   (rc 0 all pass, 1 a case failed, 2 the block could not be found)
"""
import argparse, hashlib, os, re, shutil, subprocess, sys, tempfile

WF = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".github", "workflows", "scrub.yml")   # main() takes another path
STEP = "- name: Scan the pushed delta"
PP, PD = "scripts/check_private_paths.py", "scripts/check_pr_descriptions.py"


def blocks(path, D):
    """The literal run blocks of the steps named STEP, dedented, in file order."""
    lines = open(path, encoding="utf-8").read().split("\n")
    out = []
    for i, l in enumerate(lines):
        if l.strip() == STEP:
            j = i + 1
            while j < len(lines) and not lines[j].strip().startswith("run: |"):
                j += 1
            if j == len(lines):
                continue   # the step has no `run: |`: no block, and scenario() refuses on the count
            run_ind = len(lines[j]) - len(lines[j].lstrip())
            body, k = [], j + 1
            while k < len(lines) and (lines[k].strip() == "" or len(lines[k]) - len(lines[k].lstrip()) > run_ind):
                body.append(lines[k]); k += 1
            bi = min(len(b) - len(b.lstrip()) for b in body if b.strip())
            text = "\n".join(b[bi:] if b.strip() else "" for b in body)
            out.append(text.replace("${{ github.event.repository.default_branch }}", D))
    return out


def git(cwd, *a, env=None, inp=None):
    return subprocess.run(["git", *a], cwd=cwd, capture_output=True, text=True, check=True, env=env, input=inp).stdout.strip()


def commit(cwd, msg, fname, text):
    with open(os.path.join(cwd, fname), "a", encoding="utf-8") as f:
        f.write(text + "\n")
    git(cwd, "add", fname)
    git(cwd, "commit", "-q", "-m", msg)
    return git(cwd, "rev-parse", "HEAD")


def scenario(D):
    bs = blocks(WF, D)
    if len(bs) != 1:
        print(f"FAIL: found {len(bs)} '{STEP[8:]}' run block(s) in {WF}; want exactly one (the private-paths job)")
        return 2
    b = bs[0]
    td = tempfile.mkdtemp(prefix="x86lean-push-range-")
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.invalid", GIT_COMMITTER_NAME="t",
               GIT_COMMITTER_EMAIL="t@example.invalid", GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
               GIT_CEILING_DIRECTORIES=td)
    os.environ.update({k: v for k, v in env.items() if k.startswith("GIT_")})
    stub = os.path.join(td, "bin"); os.makedirs(stub)
    with open(os.path.join(stub, "python3"), "w", encoding="utf-8") as f:
        f.write('#!/bin/bash\nprintf "%s\\n" "$*" >> "$PYLOG"\nexit 0\n')
    os.chmod(os.path.join(stub, "python3"), 0o755)
    try:
        bare = os.path.join(td, "origin.git"); w = os.path.join(td, "w")
        git(td, "init", "-q", "--bare", "-b", D, bare)
        git(td, "clone", "-q", bare, w)
        git(w, "checkout", "-q", "-b", D)
        c1 = commit(w, "c1", "base.txt", "base")
        git(w, "push", "-q", "origin", D)
        # the branch: c1 <- f1 <- f2
        git(w, "checkout", "-q", "-b", "feat")
        f1 = commit(w, "f1", "feat.txt", "f1"); f2 = commit(w, "f2", "feat.txt", "f2")
        # the mainline moves on: c1 <- m1 (m1 is what a merge of main brings in)
        git(w, "checkout", "-q", D); m1 = commit(w, "m1", "main.txt", "mainline line, ACCEPTED residue"); git(w, "push", "-q", "origin", D)
        # the branch merges main in: f2 + m1 -> M ; then one more branch commit: M <- f3
        git(w, "checkout", "-q", "feat"); git(w, "merge", "-q", "--no-edit", D); M = git(w, "rev-parse", "HEAD")
        f3 = commit(w, "f3", "feat.txt", "f3")
        git(w, "fetch", "-q", "origin")
        # no local default branch, as on a runner that checked out a feature branch; only refs/remotes/origin/<default> remains,
        # with the one reflog entry a single fetch writes.
        git(w, "checkout", "-q", "--detach", f3); git(w, "branch", "-q", "-D", D)
        git(w, "update-ref", "-d", f"refs/remotes/origin/{D}"); git(w, "fetch", "-q", "origin")
        # a pull_request run checks out a merge of the PR head into the base tip, first parent the base.
        git(w, "checkout", "-q", "--detach", m1); git(w, "merge", "-q", "--no-ff", "--no-edit", f2); PM = git(w, "rev-parse", "HEAD")
        # a root commit with no common history: no reachable before-sha, no merge-base.
        R0 = git(w, "commit-tree", git(w, "hash-object", "-t", "tree", "-w", "--stdin", inp=""), "-m", "r0")
        Z = "0" * 40
        T, B = "tag", "branch"
        TREE = "--tree"
        cases = [
            # (label, HEAD, BEFORE, want rc, want check_private_paths arg, want check_pr_descriptions range ("-": no range call),
            #  a decoy ref NAMED origin/<default>: None, or (tag|branch, the commit it names))
            ("ordinary push on a branch", f2, f1, 0, f"--range {f1}..HEAD", f"{f1}..HEAD", None),
            ("a new branch (before-sha zeros)", f2, Z, 0, TREE, f"{c1}..HEAD", None),
            ("a before-sha that is not in the repo", f2, "1" * 40, 0, TREE, f"{c1}..HEAD", None),
            ("a rewind (before is not under HEAD)", f1, f2, 0, TREE, f"{c1}..HEAD", None),
            ("a no-op push (before == HEAD)", f2, f2, 0, TREE, f"{c1}..HEAD", None),
            ("⭐ a push that MERGES the mainline in (row 280)", M, f2, 0, f"--range {m1}..HEAD", f"{m1}..HEAD", None),
            ("the push after that merge (control: the before-sha again)", f3, M, 0, f"--range {M}..HEAD", f"{M}..HEAD", None),
            ("an ordinary push to the default branch (control)", m1, c1, 0, f"--range {c1}..HEAD", f"{c1}..HEAD", None),
            ("a rewritten default branch (tree; no subject range: HEAD adds nothing over the default branch)", m1, "1" * 40, 0, TREE, "-", None),
            # a TAG named origin/<default> on f1, the first commit of a push that adds f1 and f2 over c1: want BEFORE..HEAD, not f1..HEAD.
            ("⭐ a tag named origin/<default> on the push's first new commit", f2, c1, 0, f"--range {c1}..HEAD", f"{c1}..HEAD", (T, f1)),
            # the else arm's subject range, with the same decoys
            ("⭐ a new branch, a tag named origin/<default> on its first commit", f2, Z, 0, TREE, f"{c1}..HEAD", (T, f1)),
            ("⭐ a pull_request-shaped run (empty before-sha), the same tag", f2, "", 0, TREE, f"{c1}..HEAD", (T, f1)),
            ("⭐ a new branch, a tag named origin/<default> on its head", f2, Z, 0, TREE, f"{c1}..HEAD", (T, f2)),
            ("⭐ a new branch, a local head named origin/<default> at its head", f2, Z, 0, TREE, f"{c1}..HEAD", (B, f2)),
            ("⭐ a pull_request merge commit (empty before-sha), a tag named origin/<default> on the PR head", PM, "", 0, TREE, f"{m1}..HEAD", (T, f2)),
            ("a pull_request merge commit, no decoy (control)", PM, "", 0, TREE, f"{m1}..HEAD", None),
            # no merge-base at all: the tree arm runs, then `MB=$(git merge-base ...)` fails the step under bash -e (fail-closed).
            ("a root commit with no common history (the step fails closed after the tree arm)", R0, Z, 1, TREE, "-", None),
        ]
        fails = 0

        def run(label, head, before, want_rc, want_pp, want_pd, decoy):
            git(w, "checkout", "-q", "--detach", head)
            if decoy: git(w, decoy[0], f"origin/{D}", decoy[1])
            log = os.path.join(td, "py.log")
            if os.path.exists(log): os.remove(log)
            e = dict(os.environ, BEFORE=before, PYLOG=log, PATH=stub + ":" + os.environ["PATH"], GITHUB_REF_NAME="feat")
            # a child bash sources $BASH_ENV (on a workstation it can put a real python3 ahead of the stub); the runner has neither
            e.pop("BASH_ENV", None); e.pop("ENV", None)
            e.pop("GITHUB_HEAD_REF", None)
            r = subprocess.run(["bash", "-e", "-c", b], cwd=w, env=e, capture_output=True, text=True)
            calls = open(log, encoding="utf-8").read().split("\n") if os.path.exists(log) else []
            pp = sorted(set(c[len(PP) + 1:] for c in calls if c.startswith(PP + " ")))
            pd = sorted(set(m for c in calls if c.startswith(PD + " ") for m in re.findall(r"--range (\S+)", c)))
            ref = any(c == f"{PD} --ref feat" for c in calls)
            if decoy: git(w, decoy[0], "-d" if decoy[0] == T else "-D", f"origin/{D}")
            got = f"rc{r.returncode} pp[{','.join(pp)}] pd[{','.join(pd) or '-'}]"
            want = f"rc{want_rc} pp[{want_pp}] pd[{want_pd}]"
            # the branch-name call runs last, so it is asserted only where the step reaches its end
            ok = got == want and (ref or want_rc != 0)
            print(f"  {'PASS' if ok else 'FAIL'} [{D}] {label}: want [{want}] got [{got}]{'' if ref or want_rc != 0 else ' (no --ref call)'}")
            return not ok

        def fixture(tip, phase):
            """The premise every case above stands on, checked, so it cannot silently lapse."""
            heads = git(w, "for-each-ref", "--format=%(refname)", f"refs/heads/{D}"); rmain = git(w, "for-each-ref", "--format=%(refname)", f"refs/remotes/origin/{D}")
            rlog = git(w, "reflog", "show", "--format=%H", f"refs/remotes/origin/{D}").split()
            decoys = git(w, "for-each-ref", "--format=%(refname)", "refs/tags/origin", "refs/heads/origin")
            fx = heads == "" and rmain == f"refs/remotes/origin/{D}" and rlog == [tip] and decoys == ""
            print(f"  {'PASS' if fx else 'FAIL'} [{D}] ({phase}) the clone holds no local {D}, holds refs/remotes/origin/{D} with one reflog entry "
                  f"(its tip), and no decoy is left ([{heads}] [{rmain}] reflog {len(rlog)} {'tip' if rlog == [tip] else rlog} decoys [{decoys}])")
            return not fx

        for c in cases:
            fails += run(*c)
        fails += fixture(m1, "main at m1")
        # MAIN MOVES ON after the branch merged it (m1 <- m2 lands before the push's run), so the merged commit is no longer the tip.
        git(w, "checkout", "-q", "--detach", m1); m2 = commit(w, "m2", "main.txt", "mainline moves on")
        git(w, "push", "-q", "origin", f"{m2}:refs/heads/{D}")
        git(w, "update-ref", "-d", f"refs/remotes/origin/{D}"); git(w, "fetch", "-q", "origin")
        moved = [
            ("⭐ a push that merges the mainline in, main moved on before the run", M, f2, 0, f"--range {m1}..HEAD", f"{m1}..HEAD", None),
            ("the push after that merge, main moved on (control)", f3, M, 0, f"--range {M}..HEAD", f"{M}..HEAD", None),
            ("a new branch, main moved on (control)", f2, Z, 0, TREE, f"{c1}..HEAD", None),
        ]
        for c in moved:
            fails += run(*c)
        fails += fixture(m2, "main moved to m2")
        # positive control of the extraction: the block is the workflow's bytes, and it calls both scanners and the branch-name gate
        ctl = all(n in b for n in (f"python3 {PP} --range", f"python3 {PP} --tree", f"python3 {PD} --range", f"python3 {PD} --ref"))
        print(f"  {'PASS' if ctl else 'FAIL'} [{D}] the extracted block calls both scanners with --range, the tree arm, and the --ref gate")
        fails += not ctl
        print(f"push_range_test [{D}]: {len(cases) + len(moved) + 3 - fails} passed, {fails} failed")
        return 1 if fails else 0
    finally:
        shutil.rmtree(td, ignore_errors=True)



def digest(d):
    """every file under d, by path and bytes"""
    h = hashlib.sha256()
    for root, ds, fs in os.walk(d):
        ds.sort()
        for f in sorted(fs):
            q = os.path.join(root, f); h.update(os.path.relpath(q, d).encode() + b"\0")
            with open(q, "rb") as fh:
                h.update(fh.read())
    return h.hexdigest()


def main():
    """Every case for a default branch named main and one named master: this repository's own is master, and a step that hardcodes
    either name is the same bytes to the other's run (paris's read of #287)."""
    global WF
    ap = argparse.ArgumentParser(description="drive scrub.yml's \"Scan the pushed delta\" step on scratch repos")
    ap.add_argument("workflow", nargs="?", default=WF)
    WF = ap.parse_args().workflow   # an unknown flag refuses here, before any scratch repo is made; an import parses nothing
    # git hands a hook GIT_DIR and GIT_INDEX_FILE, and any caller can export them; a git call here that inherits them builds these
    #   scratch repositories inside the CALLER's. So a repository is planted under those two names, and it must not change.
    #   The victim's own build could write there as well, so a second repository, `outer`, stands under the two names while it is built.
    td = tempfile.mkdtemp(prefix="x86lean-push-range-victim-")
    try:
        return planted(td)
    finally:
        shutil.rmtree(td, ignore_errors=True)


def build(d, env):
    for a in (["init", "-q", d], ["-C", d, "-c", "user.name=v", "-c", "user.email=v@example.invalid", "-c", "commit.gpgsign=false", "-c", "core.hooksPath=" + os.devnull,
                                 "-c", "gc.auto=0", "-c", "maintenance.auto=false", "commit", "-q", "--allow-empty", "-m", "the victim's only commit"]):
        subprocess.run(["git", *a], check=True, env=env, stdout=subprocess.DEVNULL)
    return digest(d)


def planted(td):
    o, v = os.path.join(td, "outer"), os.path.join(td, "v")
    outer = build(o, {k: os.environ[k] for k in ("PATH", "HOME", "TMPDIR", "SYSTEMROOT") if k in os.environ})   # nothing of the caller's but these
    os.environ.update(GIT_DIR=os.path.join(o, ".git"), GIT_INDEX_FILE=os.path.join(o, ".git", "index"))
    try:
        before = build(v, {k: x for k, x in os.environ.items() if not k.startswith("GIT_")})
    except (subprocess.CalledProcessError, OSError) as e:
        print("FAIL: the victim could not be built under a caller's GIT_DIR:", e)
        return 1
    if digest(o) != outer or not os.path.isdir(os.path.join(v, ".git")):
        print("FAIL: building the victim WROTE to the repository the caller's GIT_DIR named")
        return 1
    os.environ.update(GIT_DIR=os.path.join(v, ".git"), GIT_INDEX_FILE=os.path.join(v, ".git", "index"))
    for k in [k for k in os.environ if k.startswith("GIT_")]:   # THE DROP: every case below sets the GIT_* it needs itself
        del os.environ[k]
    try:
        rcs = [scenario(D) for D in ("main", "master")]
    except subprocess.CalledProcessError as e:
        print("FAIL: a git call of a case failed under a caller's GIT_DIR:", e); rcs = [1]
    if digest(v) != before:
        print("FAIL: this test WROTE to the repository the caller's GIT_DIR named (the planted victim changed)"); rcs.append(1)
    else:
        print("push_range_test: the repository planted in GIT_DIR and GIT_INDEX_FILE is unchanged")
    return 2 if 2 in rcs else (1 if 1 in rcs else 0)


if __name__ == "__main__":
    sys.exit(main())
