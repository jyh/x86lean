#!/usr/bin/env python3
"""KERNEL-COST MEASUREMENT AND CEILING (plan v1 §3.3, §3.7).

⚠️ WHAT THIS MEASURES, PRECISELY.  Lean's profiler reports `type checking`
separately from `elaboration` and `tactic execution`.  `type checking` is the
KERNEL: the time the trusted checker spends replaying what the elaborator
produced.  It is the number plan v1 §3.7 asks to be measured and capped, because
it is the one that explodes when a proof leans on defeq across a
composite-routine boundary — and it is NOT the number that dominates the build,
so a wall-clock ceiling would not notice the blow-up until it was enormous.

The §3.3 MEASUREMENT the plan asks for is the per-module kernel time on the
twenty forms.  It measures the cost of the three-axiom route.  It does NOT
choose an axiom base: that was fixed by the helm's ruling (TRUSTBASE.md), and
the measurement is reported, not obeyed.

CEILINGS live in `scripts/kernel_ceilings.txt`.  A module over its ceiling, or
with no ceiling registered, FAILS — that is the "fail on a registered ceiling"
of §3.7.  Raising a ceiling is a decision to record in docs/DECISIONS.md.

Usage:  kernel_cost.py [--register]   (--register rewrites the ceiling file)
"""
import os, re, subprocess, sys, glob, json, time, tempfile

# ⛔ REFUSE AN UNKNOWN FLAG BEFORE ANY WORK HAPPENS. This script dispatched on
# `"--x" in sys.argv` and otherwise fell through to its main path, so a mistyped
# flag did not fail — it RAN. Measured 2026-09-09: `threads_ab.py` given a bogus
# flag started `lake env lean -D profiler=true`, saturated a core for 300+ s on a
# shared machine, and orphaned past its caller. See portable.strict_flags.
if __name__ == "__main__":
    import os as _os, sys as _sys
    _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
    from portable import strict_flags as _strict_flags
    _strict_flags(__file__)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from portable import child_cpu, sub_cpu  # noqa: E402
import lean_route  # noqa: E402  desk MB: routed through scripts/lean_route.py (fleet lock on a shared seat, bare lake on a runner)

# ⭐⭐ P2 BATCH 25 (D123) — THE ROOT IS A SEAM, AND IT EXISTS SO THAT ONE
# MEASUREMENT IMPLEMENTATION SERVES BOTH GATES.  `kernel_delta.py` profiles a
# SECOND tree (a detached worktree at the parent commit) and must get its
# numbers from the SAME code that produces the ceiling gate's numbers — two
# copies of a profiler agree until the next ordinary append to one of them, and
# then they disagree silently in whichever direction nobody is looking.  So the
# delta gate runs THIS script, with `--root <the other tree>`, rather than
# carrying its own `lean -D profiler=true` invocation.
#
# ⚠️ The script that runs is always the CURRENT tree's, never the other tree's:
# a delta measured by two different measuring programs is not a delta.
def _root_arg():
    for i, a in enumerate(sys.argv):
        if a == "--root" and i + 1 < len(sys.argv):
            return os.path.abspath(sys.argv[i + 1])
        if a.startswith("--root="):
            return os.path.abspath(a.split("=", 1)[1])
    return None

root = _root_arg() or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)
# ⭐⭐ P2 BATCH 1 (D75) — THE CEILINGS PATH IS A SEAM, AND IT IS A SEAM BECAUSE A
# COMMIT SHIPPED A PLANTED DEFECT.  `--selftest` used to mutate this file IN THE
# TREE and restore it afterwards; `afcde4a` was staged inside that window and
# pushed `@decl vectorCoverageXX` — the exact string the third arm plants — to
# both remotes.  ⇒ A PROBE THAT EDITS THE TREE MAKES `git add -A` A RACE, and
# the window is invisible: this script's output says nothing about the tree, and
# the planted line is one character from a legitimate one.  With the seam the
# probe writes only under TMPDIR and the repository is never touched, which is
# the same move the P1 seal made for `scripts/sharing_redprobe.sh` (a467a22).
CEIL_FILE = os.environ.get("X86LEAN_CEIL_FILE", "scripts/kernel_ceilings.txt")
# The registry's machine column. ONE FILE FORMAT, THREE PARSERS: this one,
# `kernel_delta.read_ceilings` and `kernel_delta.gated_declarations`.
MACHINE_TAG = "@on"
RUNNER_POOL = "runner-pool"


# ⭐ ROW 82 (2026-11-22): GitHub's `ubuntu-latest` is drawn from TWO clouds. The Azure half is named `runnervm*`; the AWS
# half carries the EC2-default hostname `ip-<n>-<n>-<n>-<n>` (#206's kernel-delta job 137336385208 ran on ip-10-0-131-128:
# runner group "GitHub Actions", label ubuntu-latest, the repository has 0 self-hosted runners; systems @108,967,892).
# A FULL match on four decimal groups, never the prefix `ip-10-`: GitHub's VPC block can change, and a prefix would also
# take `ip-10-foo`. ⚠️ LIMIT: n = 3 AWS jobs, on three hosts. The first (#206, job 137336385208, ip-10-0-131-128) read
#   0.82-0.86x Azure's time over 34 units (range 0.70-0.97) against Azure jobs at OTHER heads. The other two are SAME-TREE
#   PAIRS, read as AWS/Azure over the units whose Azure reading is >= 50 ms (FLOOR_MS):
#     #207: Azure job 137452575396 on runnervm0hi8g and AWS job 137539562033 on ip-10-0-135-5, both reading base
#       1a0592671 and head 06d399fe6. Base n = 45, median 0.787, range 0.699-0.913; head n = 45, median 0.771, range
#       0.653-0.894 (the head column was first read 2026-12-01).
#     7c88e35b6: Azure job 142331130591 on runnervm3lb7s read it as HEAD, and AWS job 142399553848 on ip-10-0-135-96 as
#       BASE. n = 41, median 1.360, range 1.256-1.509. AWS was SLOWER on this draw, so the ratio's direction belongs to
#       the draw, not to the cloud (row 83, read 2026-12-01).
#   THE PRICE, BOTH WAYS, over the span 0.653-1.509: a 3x line read on AZURE is 3/1.509-3/0.653 = 1.99-4.59x of an AWS
#   reading, and a 3x line read on AWS is 3 x 0.653-3 x 1.509 = 1.96-4.53x of an Azure one. So a line read on either
#   cloud can hide a regression beyond the 3x when the other cloud is drawn: up to 53 % (1/0.653 - 1) for an Azure-read
#   line, up to 51 % (1.509 - 1) for an AWS-read one. That is the QUIET direction. It is present at EVERY ratio on the far
#   side of 1: 1/ratio - 1 for an Azure-read line, ratio - 1 for an AWS-read one. In the other direction the headroom
#   shrinks to about 2x.
#   A FALSE REFUSAL needs an AWS/Azure ratio above 3 (an Azure-read line, measured on AWS) or below 1/3 (an AWS-read
#   line, measured on Azure); neither is near the measured span (paper's NIT on #207, the earlier sentence was wrong).
#   ⇒ No "register from Azure only" rule: the refusal prints the host it read on, and the registrant copies that host
#   into the line's comment, so the source of every pool line is on record.
#   WHAT WOULD SHOW THE CLASS WRONG: a same-tree Azure/AWS job pair with any unit's ratio outside 1/3-3 (the headroom).
#   A unit outside 0.653-1.509 widens this comment's range, nothing more; every kernel-delta job prints its host.
_EC2_HOST = re.compile(r"ip-[0-9]{1,3}-[0-9]{1,3}-[0-9]{1,3}-[0-9]{1,3}")  # [0-9], not \d: \d is Unicode-aware (paper's LOW on #207)


def machine_class(machine):
    """`runner-pool` for a GitHub-hosted runner VM (`runnervm*`, or since row 82 the AWS half's `ip-<n>-<n>-<n>-<n>`),
    else None (D396). The ONE definition: kernel_delta delegates here (row 69), so the registry's two parsers cannot learn
    different classes."""
    if not machine:
        return None
    if machine.startswith("runnervm") or _EC2_HOST.fullmatch(machine):
        return RUNNER_POOL
    return None


_THIS_MACHINE = None


def this_machine():
    """The box this process is on, spelled as the registry spells it.

    Cached: `read_ceilings` consults it once per machine-named line, and a
    syscall per registry line is a cost the parse has no reason to pay.
    """
    global _THIS_MACHINE
    if _THIS_MACHINE is None:
        import socket as _s
        _THIS_MACHINE = _s.gethostname()
    return _THIS_MACHINE
# Headroom over the measured baseline.  Generous enough that ordinary noise on a
# loaded machine does not fail a build, tight enough that a real regression does.
HEADROOM = 3.0
FLOOR_MS = 50   # below this, timing noise dominates and a ratio is meaningless

# ⭐⭐ QUEUE ITEM 7 (D151) — THE CONDITIONS LINE RECORDED A LOAD, AND A LOAD IS
# NOT THE QUANTITY A WALL-CLOCK READING COMPETES WITH.
#
# D149 measured it on this box: a 1-minute load of 282 with `top` reading 0.0%
# idle, 44% user / 55% SYSTEM and exactly one `lean` at 160% CPU — the load was
# dominated by short-lived runnable processes, not by compute.  A reading taken
# at "load 282" and one taken at "load 40" can describe the same machine, which
# is precisely why D142's two afternoons could not be told apart.
#
# ⛔ THE PROBE IS NOT REIMPLEMENTED HERE.  `threads_ab.idle_pct` already exists,
# already returns `None` rather than a default on a failed read, and a second
# copy of it would agree with the first until the next ordinary append to either.
# [[feedback-duplicate-born-in-agreement]]
# ⚠️ The delegation is the direction it is for a reason: importing THIS module
# from elsewhere would run its module-level `os.chdir(root)` and re-parse the
# IMPORTER's argv for `--root`.  The dependency points at the side-effect-free
# module.  (The `type checking` parse is still duplicated in `threads_ab`; the
# two are behaviourally identical today and `--selftest` now holds them to that.)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import threads_ab as _tab

# ⭐ THE PROFILER'S VALUE, ONE SPELLING (row 67). Lean prints `type checking` times through C `%g`, so a value
# that rounds to 1000 ms arrives as `1e+03ms`; a pattern without the exponent reads it as NO READING. Every copy
# of this parse in scripts/ spells this group pair, and ARM 8 reds the old one anywhere.
PROFILER_VALUE = r'([\d.]+(?:e[+-]?\d+)?)(ms|s)'


def profiler_ms(m):
    """ms from a match of PROFILER_VALUE (group 1 the number, group 2 the unit)."""
    v = float(m.group(1))
    return v * 1000 if m.group(2) == "s" else v


# ⭐⭐ QUEUE ITEM 8 (D151) — A TIMING RUN MUST FIRST LOOK FOR THE SEAT'S OWN
# ORPHANS.  A `ci_local --job build` from a dead session was found running 47
# minutes at ppid 1 (D149), and no instrument this seat owned could see it: it
# contributed to every wall-clock reading taken beside it and to none of their
# recorded conditions.  A relight kills the SESSION, not the processes, and the
# survivors are exactly the long-lived ones.
#
# ⛔ ATTRIBUTE BY CWD, NEVER BY COMMAND NAME.  The orphan found at this seat's
# last exit had a command line identical to the seat's OWN armed bus watch, so a
# `pkill -f` on the pattern would have reaped another seat's live process.  This
# reports; it never kills.  [[feedback-enumerate-is-not-attribute]]
# [[feedback-a-process-filter-matches-its-own-waiter]]
# ⭐⭐⭐ QUEUE ITEM 10 (D156) — WHICH TREES ARE *MINE*, IN ONE PLACE.
#
# ⛔⛔ THE BUG THIS REPLACES, MEASURED RATHER THAN REASONED. `foreign_builds`
# excluded temp trees by the substring `"x86lean-history"` — the prefix of ONE of
# the THIRTEEN `mkdtemp` producers in `scripts/`. The merge gate's and the drift
# gate's own worktrees use `x86lean-delta-`, so a fake `lean` run in one was
# counted as ANOTHER CAMPAIGN'S BUILD (measured: history excluded, delta counted,
# budgetprobe counted, a genuinely foreign tree counted — the last two are the
# probe's controls). Two consequences, and the second is item 10's whole subject:
#   * any reading taken from the repo root while a delta run profiles a worktree
#     is stamped CONTENDED by this seat's own children;
#   * an orphan left in a worktree by a KILLED timing job was invisible to
#     `repo_orphans` (whose test was cwd == the repo root, exactly) while being
#     counted as someone else's build — backwards in both directions at once.
# 🔑 A declared list's gaps all fall the way its default points, and here the
# default was "foreign". [[feedback-a-declared-list-inherits-its-default]]
#
# The primary test is STRUCTURAL and name-free: a detached worktree of this
# repository carries a `.git` FILE whose `gitdir:` points inside this repo's own
# common git directory. The name test is a FALLBACK, and it is here for the case
# that matters after a kill — a worktree whose directory has already been removed,
# where nothing structural survives to be read.
TMP_PREFIX = "x86lean-"

# ⚠️ FIXTURES THAT DELIBERATELY IMPERSONATE ANOTHER CAMPAIGN'S TREE, each with a
# reason — the same shape as `NOT_AN_AVAILABILITY_QUESTION` in the census. The
# convention arm below requires every `mkdtemp` prefix in `scripts/` to start
# with TMP_PREFIX *or* to be declared here, and it also refuses a STALE entry
# that no longer appears in the source, so this list cannot quietly grow.
FOREIGN_FIXTURES = {
    "some-other-campaign-":
        "the positive control that a genuinely foreign tree IS counted; if this "
        "started with TMP_PREFIX the control would test nothing",
}

# ⭐⭐ PORT-5 (2026-09-13) — THE PRODUCERS ARE READ FROM THE SYNTAX TREE, EVERY CALL SHAPE.
# Arm 3e used to be the regex `mkdtemp\(prefix="…"`, so its population was ONE SPELLING:
# a bare `tempfile.mkdtemp()` (tmpXXXX, unattributable) was not an offender, it was not
# a ROW. Measured on the tree at 4b65e58: 4 bare `mkdtemp()` and 5 bare
# `TemporaryDirectory()` sat outside it while the arm printed "all 20 prefixes" — plus
# one shell `mktemp -d`. And they leak: 355 `tmp*` dirs holding `led.jsonl` / `v.s` in
# /T, from two tools `scratch.py`'s audit lists as cleaning up.
# ⇒ 🔑 A CONVENTION GATE WHOSE MATCHER IS THE CONFORMING SPELLING CAN ONLY EVER FIND
#   CONFORMING CALLS. [[feedback-a-declared-list-inherits-its-default]]
# ⚠️ POSITIONAL MEANING DIFFERS BY CALLEE, AND A NAIVE READER GETS IT BACKWARDS:
# `tempfile.mkdtemp(suffix, prefix, dir)` and `TemporaryDirectory(suffix, prefix, …)`
# take the SUFFIX first; `scratch.mkdtemp(prefix)` takes the PREFIX first and defaults it.
# FILE producers (`mkstemp`, `NamedTemporaryFile`) are out of scope — no process can have a
# file as its cwd, which is what `_own_tree` attributes — and are COUNTED, not dropped.
# ⛔ EACH ENTRY NAMES THE LITERAL PREFIXES IT EXCUSES, and `()` excuses only BARE calls. Until
# 2026-09-16 a declaration could excuse bare calls alone, so the second port to arrive —
# `check_pr_descriptions.py` (desk QA, jas's bytes, blob a2da038a in salt · saltworks ·
# saltbench · x86lean), whose selftest names its three fixture repos `pr-gate-selftest-*` — was
# an OFFENDER that no declaration could clear. CI's kernel-cost-selftest found it on PR #27; the
# local preflight did not run this arm then (it does since D778, by `--selftest-static`). The only other fix would edit the shared bytes here.
# ⛔ A `None` LISTED AMONG THE LITERALS NAMES THE FILE'S prefix-None ROWS (2026-12-02, PR #227). The GIT_* victim
# block of salt #882 gave `check_commit_trailers.py` a literal (`selftest-victim-`) beside the two bare
# `TemporaryDirectory()` calls it already held, and a file that declares literals has no excuse left for a
# bare call (the R2 rule in `scratch_convention`), so NO declaration could clear that file: the same
# shape as the `check_pr_descriptions.py` case above. CI's kernel-cost-selftest found it, again; the local
# preflight did not run this arm yet. `None` is read by the code that was already here (`prefix in
# literals`), so no rule moved: a file that does not list it keeps R2. WHAT A `None` NAMES is every row
# whose prefix reads None, and `scratch_producers` sets that for SEVERAL routes, among them a bare call, a
# prefix that is not a literal, a file that does not parse, and a `scratch.mkdtemp()` whose default prefix
# cannot be read from scratch.py. `()` has always excused every one of them, so a `None` widens nothing
# that `()` did not (systems' reads of 5e13e8b9 and 6eac12cf). A `None` with no such row left
# is STALE by name (`check_commit_trailers.py:None`).
PORTED_VERBATIM = {
    "check_commit_trailers.py": (("selftest-victim-", None),
        "the fleet's trailer gate, byte-identical to salt/saltworks/saltbench; its two bare "
        "`TemporaryDirectory()`s (named by `None`) and its `selftest-victim-` `mkdtemp` (the GIT_* victim "
        "block of salt #882, PR #227) each hold a git-only fixture repo (no `lean` ever runs there) and "
        "an `x86lean-` prefix would fork a shared port for a name that is wrong in the other three"),
    "check_pr_descriptions.py": (("pr-gate-selftest-", "pr-gate-selftest-empty-",
                                  "pr-gate-selftest-shallow-", "pr-gate-selftest-wf-",
                                  "selftest-victim-"),
        "the fleet's forge-prose gate (desk QA), byte-identical to salt/saltworks/saltbench; its "
        "three `mkdtemp`s hold git-only fixture repos and a clone (no `lean` ever runs there), and "
        "renaming them here would fork the shared port; the GIT_* victim block of salt #882 (PR #227) "
        "adds `selftest-victim-`, a git-only fixture too"),
    "check_verification_claims.py": (("vclaims-", "selftest-victim-"),
        "the claim-citation gate (council 2026-10-06 ruling 1, desk AAN), byte-identical in "
        "salt/saltworks/saltbench/jas; its self-test's `mkdtemp` holds git-only fixture repos "
        "(no `lean` ever runs there), and renaming it here would fork the shared port; the GIT_* "
        "victim block of salt #882 (PR #227) adds `selftest-victim-`, a git-only fixture too"),
    "check_prose_lean.py": (("prose-lean-", "prose-lean-base-", "prose-lean-bview-",
                             "prose-lean-headthird-", "prose-lean-head-", "selftest-victim-"),
        "the prose-claim gate (council 2026-10-20 ruling 1b, desk AAN's sibling), byte-identical in "
        "salt/saltworks/saltbench/jas; its self-test's `mkdtemp` holds git-only fixture repos "
        "(no `lean` ever runs there), and renaming it here would fork the shared port; since epoch 3 "
        "(#124) its ratchet also checks out the base tree into `prose-lean-base-` and `prose-lean-bview-` "
        "(git-only, no `lean`), declared here when master's kernel-cost-selftest went red on them; "
        "epoch 4 (desk AEG) adds `prose-lean-headthird-` and `prose-lean-head-` (the sandboxed "
        "head-checker fixtures, git-only, no `lean`), declared in the same change that brings them; "
        "the GIT_* victim block of salt #882 (PR #227) adds `selftest-victim-`, a git-only fixture too"),
    "check_infra_names.py": (("selftest-victim-", "infra-names-memarm-", "infra-names-selftest-", "infra-stage-selftest-", None),
        "the fleet's infra-name gate (saltbench's, ported 2026-12-04 with its message arm), byte-identical in "
        "the family except its needle list, which it imports from this repository's infra_names.py; its "
        "self-test's `infra-names-selftest-` and `infra-names-memarm-` directories hold git-only fixture repos "
        "(no `lean` ever runs there), the GIT_* victim block of salt #882 adds `selftest-victim-`, a git-only "
        "fixture too, and an `x86lean-` prefix would fork a shared port; declared in the same change that "
        "brings the file (kernel-cost-selftest went red on it at x86lean#234's first head); row 522 brings two of the "
        "family's arms: `infra-stage-selftest-`, git-only fixtures too, and one bare `TemporaryDirectory()` (the `None`), "
        "which holds a baseline file (red at x86lean#296's first head)"),
    "check_private_paths.py": (("selftest-victim-",),
        "x86lean's own private-paths gate (its bytes are not saltworks's or saltbench's), whose every "
        "other temp prefix already starts `x86lean-`; the one exception is the GIT_* victim block of "
        "salt #882 (PR #227), whose `selftest-victim-` `mkdtemp` holds a git-only fixture (no `lean` "
        "ever runs there), declared in the same change that brings it; a bare call here stays an offender"),
    "push_shapes_test.py": (("push-shapes-",),
        "the fleet's test of what the pre-push hook lets through (saltbench's bytes, row 407; check_flag_strictness.py "
        "names their blob); its one `mkdtemp` holds git-only fixture repos (no `lean` ever runs there), and an `x86lean-` "
        "prefix would fork the shared port; kernel-cost-selftest went red on it at x86lean#293's first head"),
}
_DIR_PRODUCERS = ("mkdtemp", "TemporaryDirectory")
_FILE_PRODUCERS = ("mkstemp", "NamedTemporaryFile", "SpooledTemporaryFile", "TemporaryFile")


def _scratch_default_prefix(scripts_dir):
    """`scratch.mkdtemp`'s default prefix, READ from its def — never retyped here."""
    import ast
    try:
        tree = ast.parse(open(os.path.join(scripts_dir, "scratch.py"), encoding="utf-8").read())
    except (OSError, SyntaxError):
        return None
    for n in tree.body:
        if isinstance(n, ast.FunctionDef) and n.name == "mkdtemp":
            names = [a.arg for a in n.args.args]
            defaults = dict(zip(names[len(names) - len(n.args.defaults):], n.args.defaults))
            d = defaults.get("prefix")
            return d.value if isinstance(d, ast.Constant) and isinstance(d.value, str) else None
    return None


def scratch_producers(scripts_dir=None, sources=None):
    """Every temp-DIRECTORY producer in `scripts/`, one row per CALL in the syntax tree.

    Returns (rows, files_excluded). A row is {file, line, callee, prefix, why} where
    `prefix` is the literal prefix the call produces (None when it has none or it cannot
    be read) and `why` says how it was resolved. `sources` ({name: text}) replaces the
    directory, which is how the arms plant a call without writing a file."""
    import ast
    scripts_dir = scripts_dir or os.path.dirname(os.path.abspath(__file__))
    if sources is None:
        sources = {os.path.basename(p): open(p, encoding="utf-8").read()
                   for p in sorted(glob.glob(os.path.join(scripts_dir, "*.py")))}
        sources.update({"hwprobe/" + os.path.basename(p): open(p, encoding="utf-8").read()             # line 225: they run beside the others and leave the same
                        for p in sorted(glob.glob(os.path.join(scripts_dir, "..", "hwprobe", "*.py")))})
    scratch_default = _scratch_default_prefix(scripts_dir)
    rows, files_excluded = [], 0
    for name in sorted(sources):
        try:
            tree = ast.parse(sources[name])
        except SyntaxError as e:
            rows.append({"file": name, "line": e.lineno or 0, "callee": "?", "prefix": None,
                         "why": "does not parse — no producer in it can be read"})
            continue
        from_scratch = {a.asname or a.name for n in ast.walk(tree)
                        if isinstance(n, ast.ImportFrom) and n.module == "scratch"
                        for a in n.names}
        wrapper_calls = set()
        for fn in ast.walk(tree):
            if name == "scratch.py" and isinstance(fn, ast.FunctionDef) and fn.name == "mkdtemp":
                wrapper_calls = {id(c) for c in ast.walk(fn) if isinstance(c, ast.Call)}
        for n in ast.walk(tree):
            if not isinstance(n, ast.Call):
                continue
            f = n.func
            attr = f.attr if isinstance(f, ast.Attribute) else f.id if isinstance(f, ast.Name) else ""
            if attr in _FILE_PRODUCERS:
                files_excluded += 1
                continue
            if attr not in _DIR_PRODUCERS:
                continue
            is_scratch = attr == "mkdtemp" and (
                (isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name)
                 and f.value.id == "scratch")
                or (isinstance(f, ast.Name) and f.id in from_scratch))
            callee = ("scratch." if is_scratch else "tempfile.") + attr
            kw = {k.arg: k.value for k in n.keywords if k.arg}
            node = kw.get("prefix")
            pos = 0 if is_scratch else 1
            if node is None and len(n.args) > pos:
                node = n.args[pos]
            if node is None:
                if is_scratch:
                    prefix, why = scratch_default, "scratch's default prefix, read from its def"
                else:
                    prefix, why = None, "NO PREFIX — the directory is tmpXXXX"
            elif isinstance(node, ast.Constant) and isinstance(node.value, str):
                prefix, why = node.value, "literal"
            elif id(n) in wrapper_calls and isinstance(node, ast.Name) and node.id == "prefix":
                prefix, why = scratch_default, "the scratch.mkdtemp wrapper, forwarding its default"
            else:
                prefix, why = None, "a prefix that is not a literal cannot be checked"
            rows.append({"file": name, "line": n.lineno, "callee": callee,
                         "prefix": prefix, "why": why})
    return rows, files_excluded


def scratch_convention(rows):
    """(offenders, stale) for rows from `scratch_producers`. An offender produces a
    directory `_own_tree`'s name fallback cannot recognise and is neither an impersonation
    fixture nor a ported-verbatim file; a STALE declaration names something no longer there."""
    offenders = []
    for r in rows:
        if r["prefix"] is not None and (r["prefix"].startswith(TMP_PREFIX)
                                        or r["prefix"] in FOREIGN_FIXTURES):
            continue
        # A bare (prefix-less) call is excused ONLY in a ported file that declares NO literals: once a file
        # declares literals, a bare call in it is a call the declaration does not name (systems' R2 read, LOW).
        if r["file"] in PORTED_VERBATIM and ((r["prefix"] is None and not PORTED_VERBATIM[r["file"]][0])
                                             or r["prefix"] in PORTED_VERBATIM[r["file"]][0]):
            continue
        offenders.append(f"{r['file']}:{r['line']} {r['callee']} ({r['why']}"
                         + (f": {r['prefix']!r}" if r["prefix"] is not None else "") + ")")
    prefixes = {r["prefix"] for r in rows}
    stale = [k for k in FOREIGN_FIXTURES if k not in prefixes]
    # ⚠️ A ported file with nothing to excuse is STALE: the declaration would otherwise
    # outlive its reason and quietly excuse whatever the next sync brings in.
    # (A call inside a string run by `python -c` — scratch.py's selftest has two, both
    # conforming — is not in the syntax tree and not in this census. Stated, not solved.)
    stale += [k for k, (lits, _why) in PORTED_VERBATIM.items() if not lits
              and not any(r["file"] == k and r["prefix"] is None for r in rows)]
    # ...and a declared LITERAL that the file no longer produces is stale by name, so the
    # declaration cannot keep excusing a prefix the next sync brings back for another reason.
    stale += [f"{k}:{lit}" for k, (lits, _why) in PORTED_VERBATIM.items() for lit in lits
              if not any(r["file"] == k and r["prefix"] == lit for r in rows)]
    return offenders, stale


def shell_scratch_producers(scripts_dir=None):
    """[(file, line, template-or-None)] for each `mktemp` in `scripts/*.sh`, comments
    skipped. TEXT, not a parse — shell has no syntax tree here — so it is a narrower claim
    than the Python census, and a `mktemp` hidden behind a variable is invisible to it."""
    scripts_dir = scripts_dir or os.path.dirname(os.path.abspath(__file__))
    out = []
    for p in sorted(glob.glob(os.path.join(scripts_dir, "*.sh"))):
        for i, line in enumerate(open(p, encoding="utf-8"), 1):
            code = line.split("#", 1)[0] if not line.lstrip().startswith("#") else ""
            for m in re.finditer(r"\bmktemp\b((?:\s+-[a-zA-Z]+)*)(?:\s+(\"[^\"]*\"|'[^']*'|[^\s;)|&]+))?",
                                 code):
                t = m.group(2)
                out.append((os.path.basename(p), i, t.strip("\"'") if t else None))
    return out


def scratch_arm(scripts_dir=None):
    """(whether each temporary directory of the scripts is named so that a killed job's is found again, the sentence). """
    rows, files_excluded = scratch_producers(scripts_dir)
    offenders, stale = scratch_convention(rows)
    sh_rows = shell_scratch_producers(scripts_dir)
    offenders += [f"{f}:{ln} mktemp ({'template ' + repr(t) if t else 'NO TEMPLATE — tmp.XXXX'})"
                  for f, ln, t in sh_rows if not (t and TMP_PREFIX in t)]
    return (bool(rows) and not offenders and not stale,
            f"all {len(rows)} temp-directory calls in scripts/*.py and hwprobe/*.py and {len(sh_rows)} shell "
            f"`mktemp` produce {TMP_PREFIX!r}, or are declared impersonation fixtures "
            f"({len(FOREIGN_FIXTURES)}) / ported-verbatim files ({len(PORTED_VERBATIM)}); "
            f"{files_excluded} temp-FILE calls counted and not checked (no cwd lives in a file)"
            + (f" — OFFENDERS: {offenders}" if offenders else "")
            + (f" — STALE declarations: {stale}" if stale else ""))


_COMMON_GITDIR = None


def _common_gitdir():
    global _COMMON_GITDIR
    if _COMMON_GITDIR is None:
        try:
            r = subprocess.run(["git", "rev-parse", "--git-common-dir"],
                               capture_output=True, text=True, timeout=10)
            _COMMON_GITDIR = (os.path.realpath(r.stdout.strip())
                              if r.returncode == 0 and r.stdout.strip() else "")
        except Exception:
            _COMMON_GITDIR = ""
    return _COMMON_GITDIR


def _under_tmp(rp):
    for base in {tempfile.gettempdir(), "/tmp", "/private/tmp", "/var/folders"}:
        try:
            b = os.path.realpath(base)
        except OSError:
            continue
        if rp == b or rp.startswith(b + os.sep):
            return True
    return False


def _own_tree(rp, want):
    """True if `rp` is this repository, a worktree of it, or its scratch space."""
    if rp == want or rp.startswith(want + os.sep):
        return True
    cg = _common_gitdir()
    dotgit = os.path.join(rp, ".git")
    # ⭐ AND THE RELATION IS SYMMETRIC. `want` is the tree being profiled, which
    # during a delta run is a WORKTREE — so without this the MAIN repository
    # counts as another campaign's tree while its own gate profiles a worktree of
    # it. The main tree is the parent of the common git directory.
    try:
        if cg and os.path.realpath(os.path.dirname(cg)) == rp:
            return True
    except OSError:
        pass
    try:
        if cg and os.path.isfile(dotgit):
            line = open(dotgit, encoding="utf-8").read().strip()
            if line.startswith("gitdir:"):
                gd = os.path.realpath(line.split(":", 1)[1].strip())
                if gd == cg or gd.startswith(cg + os.sep):
                    return True
    except OSError:
        pass
    # ⚠️ NAME-BASED, LAST, AND ONLY WHERE NOTHING STRUCTURAL CAN SURVIVE — the
    # directory is GONE. A live tree that is really ours answers test 2; if the
    # directory still exists and carries no `gitdir:` into this repo, it is not
    # ours however it is named.
    # ⛔ THE FIRST SPELLING DROPPED THAT CONDITION and claimed EVERY `x86lean-*`
    # temp directory. It promptly reclassified this selftest's own foreign
    # fixture (`x86lean-fake-lean-`, a scratch dir that deliberately impersonates
    # another campaign) as this seat's, turning a passing arm red — the arm was
    # right and the rule was too broad. A refusal is a design hint before it is
    # an exemption. [[feedback-a-gate-that-refuses-names-a-cheaper-build]]
    if _under_tmp(rp) and not os.path.isdir(rp):
        for part in os.path.normpath(rp).split(os.sep):
            if part.startswith(TMP_PREFIX):
                return True
    return False


def _lsof_cwd_rows(stdout):
    """(pid, cwd) for each row of `lsof -a -d cwd -p …` stdout; None when there is no header,
    because "lsof printed nothing parseable" and "no such processes" must not read alike.

    ⛔⛔ D227 (2026-09-13): NAME IS READ AT THE HEADER'S COLUMN, NOT AS THE NINTH FIELD. This
    used `line.split(None, 8)[8]`. On Linux, a root daemon whose cwd `lsof` may not read prints
    `systemd-j 157 root cwd unknown /proc/157/cwd (readlink: Permission denied)` — the TYPE
    reads `unknown` and DEVICE, SIZE/OFF and NODE are blank — so the ninth field is `denied)`.
    `os.path.realpath("denied)")` resolves against the PROBE'S OWN cwd, which is this
    repository, and the post-flight probe named every such daemon on the CI runner as an
    orphan of MINE (twelve of them, `systemd-journal` to `systemd-logind`). macOS never lists
    another user's processes here, so it never showed.
    ⇒ And a cwd that is not ABSOLUTE is never returned: a relative string can only resolve
    against the caller's directory, which for this tool is exactly the tree it attributes."""
    lines = stdout.splitlines()
    hdr = next((i for i, l in enumerate(lines)
                if l.startswith("COMMAND") and " NAME" in l), None)
    if hdr is None:
        return None
    col = lines[hdr].index(" NAME") + 1
    rows = []
    for line in lines[hdr + 1:]:
        fields = line.split()
        if len(fields) < 2 or len(line) <= col:
            continue
        name = line[col:].strip()
        if os.path.isabs(name):
            rows.append((fields[1], name))
    return rows


def repo_orphans(root=None):
    """Processes whose cwd is this repository and whose session is gone (ppid 1).

    Returns a list of dicts, or None if the probe itself could not run — a
    conditions field that reads "no orphans" because `lsof` was missing is worse
    than an absent one.  [[feedback-probe-silence-has-two-causes]]"""
    want = os.path.realpath(root or os.getcwd())
    try:
        ps = subprocess.run(["ps", "-eo", "pid,ppid,etime,comm"],
                            capture_output=True, text=True, timeout=20)
        if ps.returncode != 0:
            return None
        cand = {}
        me = str(os.getpid())
        for line in ps.stdout.splitlines()[1:]:
            parts = line.split(None, 3)
            # ⛔ NEVER THE CALLER ITSELF. A probe run as a BACKGROUND job is
            # reparented to init like any other, so without this it names its own
            # process as an orphan — and the caller, reading a report it asked
            # for, is exactly the reader least likely to doubt it.
            if (len(parts) == 4 and parts[1] == "1"
                    and parts[0] != "1" and parts[0] != me):
                cand[parts[0]] = {"etime": parts[2], "comm": parts[3].strip()}
        if not cand:
            return []
        lf = subprocess.run(["lsof", "-a", "-d", "cwd", "-p", ",".join(cand)],
                            capture_output=True, text=True, timeout=60)
        # ⚠️ `lsof` exits non-zero when ANY named pid is gone, which is routine
        # over a 1,100-pid list.  Its stdout is still valid, so the exit code is
        # not a refusal here; an empty stdout with no header is.
        rows = _lsof_cwd_rows(lf.stdout)
        if rows is None:
            return None
        out = []
        for pid, cwd in rows:
            if pid in cand and _own_tree(os.path.realpath(cwd), want):
                out.append({"pid": int(pid), "cwd": cwd, **cand[pid]})
        return out
    except Exception:
        return None


# ⭐⭐ THE HELM'S RULE OF 2026-09-05, AS CODE RATHER THAN AS ETIQUETTE.
#
# Ruled after two campaigns collided on this box: *"when two campaigns contend
# for a box, the party whose numbers contention merely SLOWS yields to the party
# whose numbers contention INVALIDATES"*, and — the half this function exists for
# — a reading taken under contention **must be marked CONTENDED in its own
# receipt**, because a number reported without that label is the reassuring
# direction again.
#
# ⛔ A LABEL THAT DEPENDS ON SOMEONE REMEMBERING IS NOT A LABEL.  The seat that
# takes the reading is the seat least able to see the other campaign: my own
# tools recorded load and idle% all evening and could not say that the load WAS
# another seat's salt build in `seats/math/salt`.  "The box was busy" and "the
# box was busy with two other trees" are the difference between a number you can
# compare and a number you can only quote.
#
# ⚠️ THE TWO FILTERS DO DIFFERENT JOBS AND THE DISTINCTION IS THE WHOLE DESIGN.
# The COMMAND NAME answers *what kind of work is this* (a Lean build); the CWD
# answers *whose it is*.  `repo_orphans` above must never filter by command name
# because it feeds a decision about KILLING, and this seat's own tools carry the
# same command lines as the processes it hunts.  This function only COUNTS, and
# it kills nothing.  [[feedback-enumerate-is-not-attribute]]
def foreign_builds(root=None):
    """Lean/lake processes whose cwd is OUTSIDE this repository.

    Returns a list of {pid, cwd}, or None if the probe could not run — never []
    on failure, because "no other builds" and "could not look" must not be the
    same reading.  [[feedback-probe-silence-has-two-causes]]"""
    want = os.path.realpath(root or os.getcwd())
    try:
        ps = subprocess.run(["ps", "-eo", "pid,comm,args"],
                            capture_output=True, text=True, timeout=20)
        if ps.returncode != 0:
            return None
        pids = []
        for line in ps.stdout.splitlines()[1:]:
            parts = line.split(None, 2)
            if len(parts) < 3:
                continue
            pid, args = parts[0], parts[2]
            if re.search(r"(^|/)(lean|lake)( |$)", args) and pid != str(os.getpid()):
                pids.append(pid)
        if not pids:
            return []
        lf = subprocess.run(["lsof", "-a", "-d", "cwd", "-p", ",".join(pids)],
                            capture_output=True, text=True, timeout=60)
        rows = _lsof_cwd_rows(lf.stdout)
        if rows is None:
            return None
        out, seen = [], set()
        for pid, cwd in rows:
            rp = os.path.realpath(cwd)
            # ⚠️ "outside" means outside this repo AND outside every tree of it —
            # the delta gate, the drift gate, the history walk and ten other
            # producers all profile detached worktrees under TMPDIR. `_own_tree`
            # is the single place that decides; naming one producer here is what
            # made this filter wrong for the other twelve.
            if _own_tree(rp, want):
                continue
            if (pid, rp) in seen:
                continue
            seen.add((pid, rp))
            out.append({"pid": int(pid), "cwd": rp})
        return out
    except Exception:
        return None


def _sentinel(v):
    """-1.0 for an unreadable load, for the legacy top-level fields only."""
    return -1.0 if v is None else v


def conditions(root=None):
    """The conditions a reading must be quoted with.  `None` never a default."""
    try:
        la1, la5, _ = os.getloadavg()
    except (AttributeError, OSError):
        # ⛔ AttributeError, NOT JUST OSError: on Windows `os.getloadavg` does not
        # EXIST, so the old clause did not catch the case the second machine
        # actually produces. `None` stays the value, per this function's own rule.
        la1, la5 = None, None
    fb = foreign_builds(root)
    return {"load1": la1, "load5": la5, "idle_pct": _tab.idle_pct(),
            "orphans": repo_orphans(root),
            "foreign_builds": fb,
            # ⭐ the stamp itself. `None` where the probe could not look — an
            # unknown is not a clean bill.
            "contended": None if fb is None else bool(fb)}


# ⛔⛔ THE OTHER HALF OF "WHAT DID I LEAVE BEHIND", ADDED 2026-09-06 (D163).
# `kernel_delta.measure()` adds TWO detached worktrees per run and removes them
# on its way out. A run that is KILLED does not get there — and killing a timing
# run is the ordinary case, not the exotic one, because it is the longest thing
# a seat starts. The registrations then survive in `.git/worktrees` and the
# checkouts survive on disk.
# ⚠️ IT HAS HAPPENED AT LEAST TWICE AND WAS FILED AS HOUSEKEEPING BOTH TIMES.
# `docs/DIFFERENTIAL-P2-BATCH19.md` records `x86lean-delta-9ceaj7ek/{base,head}`
# plus `/private/tmp/x86ci` as *"housekeeping, not a complaint"*; on 09/06 this
# seat found `/private/tmp/x86ci` STILL THERE (149 MB, from the batch-12 era)
# beside four more it had just made — **293 MB across five stale checkouts**.
# ⇒ 🔑 **A LEAK FILED AS HOUSEKEEPING IS A LEAK NOBODY OWNS**, and the instrument
# a head actually runs to ask the question answered an ADJACENT one: `post_flight`
# said `✅ nothing of mine is running detached` — true, and read as "nothing of
# mine is left behind". Its own header says "orphan check".
# ⛔ REPORTS, NEVER REMOVES, for the same reason the process half does not kill:
# a LIVE `kernel_delta` legitimately holds two of these, and this probe cannot
# tell a live one from a stranded one any more than `ppid 1` can. It names the
# ambiguity. [[feedback-enumerate-is-not-attribute]]
# [[feedback-a-tool-has-no-concept-of-not-applicable]]
def stale_worktrees(root=None):
    """[{path, rev, exists}] — checkouts registered to this repo besides the main
    one. None if git could not look (an absence of evidence, not a clean bill)."""
    want = os.path.realpath(root or os.getcwd())
    try:
        r = subprocess.run(["git", "worktree", "list", "--porcelain"], cwd=want,
                           capture_output=True, text=True, timeout=20)
        if r.returncode != 0:
            return None
    except Exception:
        return None
    out, cur, first = [], {}, True
    for line in r.stdout.splitlines() + [""]:
        if not line.strip():
            if cur:
                if first:
                    first = False           # the main working tree is not stale
                else:
                    pth = cur.get("worktree", "")
                    out.append({"path": pth, "rev": cur.get("HEAD", "")[:9],
                                "exists": os.path.isdir(pth)})
            cur = {}
            continue
        k, _, v = line.partition(" ")
        cur[k] = v
    return out


# ⭐⭐⭐ QUEUE ITEM 10, THE HALF THAT WAS MISSING — THE **POST**-FLIGHT PROBE.
#
# The pre-flight half has run since D151: a timing run looks for orphans before
# it believes its own numbers. But orphans are not made before a job, they are
# made when one is KILLED — a relight kills the SESSION, not the processes, and
# the survivors are exactly the long-lived ones (D149 found a `ci_local --job
# build` at ppid 1 after 47 minutes). The probe therefore has to run at the one
# moment nobody was running it.
#
# ⛔⛔ IT REPORTS AND NEVER KILLS, and that is not squeamishness. Every seat on
# this box runs identical command lines from identical paths — the fleet's shared
# bus-watch script (`bus_watch.sh`, run from the kit) is byte-for-byte the same at
# six seats —
# so a name-matched sweep at one seat's exit selects the whole fleet's watches,
# silently, discoverable only at the next boot (math, 2026-09-05 22:45, one
# command away from doing it). The seats are distinguishable ONLY by cwd.
# ⇒ This prints pids and cwds and stops. Anything killed is killed by a human or
# by `TaskStop`, which scopes to its own task.
# [[feedback-enumerate-is-not-attribute]] [[feedback-a-process-filter-matches-its-own-waiter]]
def post_flight(root=None):
    """(rc, lines) — orphans this seat left behind, and other campaigns' builds.

    rc 0 nothing of mine · 1 my orphans survive · 2 a probe could not look."""
    want = os.path.realpath(root or os.getcwd())
    mine, others = repo_orphans(want), foreign_builds(want)
    trees = stale_worktrees(want)
    lines = [f"── POST-FLIGHT orphan check · {want}"]
    if mine is None or others is None or trees is None:
        # ⛔ "could not look" and "nothing there" must never print the same.
        # [[feedback-probe-silence-has-two-causes]]
        lines.append("⛔ the probe could NOT LOOK (ps or lsof unavailable or "
                     "refused), so this is not a clean bill — it is an absence "
                     f"of evidence: repo_orphans={'ok' if mine is not None else 'FAILED'} "
                     f"foreign_builds={'ok' if others is not None else 'FAILED'} "
                     f"stale_worktrees={'ok' if trees is not None else 'FAILED'}")
        return 2, lines
    for o in mine:
        lines.append(f"⚠️  MINE, ppid 1  pid {o['pid']:>7}  up {o['etime']:>12}  "
                     f"{o['comm']}  cwd {o['cwd']}")
    for o in others:
        lines.append(f"   another tree    pid {o['pid']:>7}  cwd {o['cwd']}")
    for t in trees:
        lines.append(f"⚠️  WORKTREE      {t['rev']}  "
                     f"{'' if t['exists'] else '(DIRECTORY GONE) '}{t['path']}")
    lines.append(f"   {len(mine)} ppid-1 process(es) in my trees · {len(others)} "
                 f"build(s) in other trees · {len(trees)} extra worktree(s) "
                 f"registered · NOTHING WAS KILLED OR REMOVED")
    if trees:
        # ⛔ THE SAME AMBIGUITY AS `ppid 1`, NAMED RATHER THAN RESOLVED.
        lines.append("⚠️  A RUNNING `kernel_delta` HOLDS TWO OF THESE legitimately, so "
                     "this list cannot tell a live measurement from a killed one's "
                     "leavings. Check that no timing run is in flight first.")
        lines.append("⛔ Then, per path: `git worktree remove --force <path>`. "
                     "`git worktree prune` alone drops only registrations whose "
                     "DIRECTORY is already gone, and these usually still exist — "
                     "the disk is the larger half (293 MB across five on 09/06).")
    if mine:
        # ⛔⛔ "ppid 1" IS NOT "ORPHANED", AND THIS TOOL LEARNED THAT BY NEARLY
        # COSTING ME A LIVE JOB. Every background job in this harness is launched
        # from a shell that then exits, so a RUNNING, WANTED job is reparented to
        # init exactly like a stranded one. The first version of this report
        # labelled them "MINE, ORPHANED" and said "these survived a job of mine";
        # minutes later it said that about the selftest that was at that moment
        # running, and the reading is indistinguishable from the real orphan it
        # had correctly caught one minute earlier.
        # ⇒ The report names the AMBIGUITY it cannot resolve instead of asserting
        # the reading it happens to have. [[feedback-enumerate-is-not-attribute]]
        lines.append("⚠️  ppid 1 means the launching shell exited — which is TRUE OF "
                     "EVERY DELIBERATELY BACKGROUNDED JOB as well as of every "
                     "orphan. This list cannot tell them apart.")
        lines.append("⛔ Before killing any of these: confirm it is not a job you "
                     "still want, then kill BY PID — never by a name pattern, "
                     "which at this box selects other seats' live processes.")
        return 1, lines
    if trees:
        return 1, lines
    lines.append("✅ nothing of mine is running detached, and no worktree of mine "
                 "is registered beyond the main checkout.")
    return 0, lines


def modules():
    fs = sorted(glob.glob("X86/*.lean")) + ["X86.lean", "X86Native.lean"] \
         + sorted(glob.glob("Tests/*.lean")) + ["Tests.lean"]
    return [f for f in fs if os.path.exists(f)]


# ⚠️ D505: A SECOND TEST SEAM THAT ANNOUNCES ITSELF, AND THIS ONE COULD LOOSEN A VERDICT, SO IT CANNOT PASS.
# `--selftest` ran the WHOLE-TREE profile once per arm: eight full runs, 195-211 min of its 310-minute step on master
# (runs 47699225983, 47777093497, 47816470497). Each arm's subject is narrower than the tree: the four ceiling arms are
# about Tests.Coverage's `@decl`/`@tail` lines, and the three load arms about the load reading, not any module. Z1's 14
# modules add ~1,743 s of runner wall to every full run, so eight of them do not fit in one job (run 47944944026).
# `X86LEAN_ONLY_MODULES=<file>,<file>` restricts `main()`'s profile, and the per-declaration block, to those files.
# It acts in `main()` only: `modules()`, `emit_json` and every kernel-delta reading are untouched. A restricted run
# prints that it is a PROBE on every run, `--register` under it REFUSES (rc 2: it would rewrite the whole file from a
# subset), and a restricted run that would read CLEAN returns rc 4, PROBE, never 0. So it can make a run refuse and
# never make one pass. The positive control keeps the whole tree.
CEIL_ARM_SUBJECT = "Tests/Coverage.lean"   # the module whose `@decl`/`@tail` lines the four ceiling arms plant
LOAD_ARM_SUBJECT = "X86/Flags.lean"        # any one small module: the load arms are about the load, not a module


def module_file_list(v, what):
    """`v` (comma-separated module files) as a list, or ValueError naming `what` when the list is empty or names a
    file `modules()` does not list. One parser for both restrictions: `X86LEAN_ONLY_MODULES` and `--only-files`."""
    want = [x.strip() for x in v.split(",") if x.strip()]
    have = modules()
    missing = [w for w in want if w not in have]
    if not want or missing:
        raise ValueError(f"{what}={v!r} names {missing if missing else 'no file'}; it takes module files "
                         f"`modules()` lists, comma-separated")
    return want


def only_modules():
    """`X86LEAN_ONLY_MODULES` as a list of module files, or None when unset. Refuses (ValueError) an empty list or a
    file `modules()` does not list."""
    v = os.environ.get("X86LEAN_ONLY_MODULES")
    return None if v is None else module_file_list(v, "X86LEAN_ONLY_MODULES")


# ⚠️ D506: `--emit-json --only-files <file>,<file>` profiles those files and builds only what they import. It is
# an ARGUMENT, not an environment variable, so a variable left set in a job cannot narrow a real reading. It has
# THREE callers, each through `kernel_delta.profile`: `ku_delta.py --selftest-measure` (D506), whose arms are about
# three modules (A′'s ms units, one of them the planted one) and which read the WHOLE tree six times on Z1 (~410 min
# against its step's 310, run 47944944026); the ku-delta GATE's ms half since D508 (`ku_delta.measure` profiles A′'s
# ms units alone); and, since row 213 (D511), ARM 2 of `kernel_delta.py --selftest-measure`, which reads its plant's
# module (X86.Syntax) alone. The kernel-delta gate never passes it. The JSON says `"only"`, so a reader can always see
# that a reading is partial: `kernel_delta.verdict` refuses (rc 2) a scoped reading unless its caller declares it
# scoped (D511), and `ku_delta.verdict` judges a subject-scoped record only with the per-run ceilings its red-first
# derives (D506). ⚠️ This paragraph said "its one caller is `ku_delta.py --selftest-measure`" from D506 until D511,
# and, in its first D511 form, "The gates themselves (the kernel-delta and ku-delta jobs) never pass it": both false
# since D508 (kent's reads of #250, LOW 2 and the delta read's NOTE 1).
ONLY_FLAG = "--only-files"


def only_scope(argv, want, shard):
    """None when `argv` has no `--only-files`; else (files, build targets, `want` kept to those files), or ValueError.
    A pure function, so `ku_delta.py --selftest` arms it without starting a build. Refused: the flag with no value
    (it would read the whole tree under a name that promised a part), the flag beside `--shard`, an empty list, and
    a file `modules()` does not list."""
    if ONLY_FLAG not in argv:
        return None
    i = argv.index(ONLY_FLAG)
    v = argv[i + 1] if i + 1 < len(argv) else None
    if v is None or shard is not None:
        raise ValueError(f"{ONLY_FLAG} takes module files and does not combine with --shard "
                         f"(given: {v!r}, --shard {shard!r})")
    files = module_file_list(v, ONLY_FLAG)
    names = {mod_name(f) for f in files}
    # `lake build <module>` builds what the module imports, and nothing only the other files need.
    return files, sorted(names), [m for m in want if m in names]


# ⭐ D474 (F2): THE SHARD PLAN. kernel-delta's runner job ran 5 h 26 m at the stack's landing (run 47129355822:
# 12 base passes at a 502 s mean, 12 head passes at 1,106 s), and once master carries that tree both sides are
# ~1,106 s, so 24 passes need ~7.4 h against GitHub's 360-min job cap: every later run would be CANCELLED, a gate
# disabled without one red. A pass is one `lean --profile` per module FILE (emit_json below), so a partition of the
# files across jobs leaves every unit's readings, band and verdict unchanged; only the wall clock is divided.
# ⛔ THE PARTITION IS A TOTAL FUNCTION, SO NO MODULE CAN FALL OUT OF EVERY SHARD: an explicit `<module> <i>` line
# in kernel_delta_shards.txt if there is one, else crc32(name) mod N. A module nobody listed is still MEASURED (in
# its hash shard); a forgotten line can only cost balance, never coverage. The explicit lines exist for balance.
SHARD_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "kernel_delta_shards.txt")


def parse_shard(spec):
    """`i/N` -> (i, N), 1 <= i <= N. Anything else raises ValueError naming the spec."""
    m = re.fullmatch(r"([0-9]+)/([0-9]+)", spec or "")
    if not m or not (1 <= int(m.group(1)) <= int(m.group(2))):
        raise ValueError(f"--shard takes i/N with 1 <= i <= N, not {spec!r}")
    return int(m.group(1)), int(m.group(2))


def read_shard_plan(path=SHARD_FILE):
    """(N, {module: shard}). Refuses (ValueError) a file with no `@shards N`, a shard outside 1..N, a module
    listed twice, or a line of any other shape: a plan that cannot be read is not a plan with defaults."""
    n, explicit = None, {}
    with open(path, encoding="utf-8") as fh:
        for k, line in enumerate(fh, 1):
            s = line.split("#", 1)[0].strip()
            if not s:
                continue
            m = re.fullmatch(r"@shards ([0-9]+)", s)
            if m:
                if n is not None:
                    raise ValueError(f"{path}:{k}: a second @shards line")
                n = int(m.group(1))
                continue
            m = re.fullmatch(r"([A-Za-z0-9_.]+) ([0-9]+)", s)
            if not m:
                raise ValueError(f"{path}:{k}: not `<module> <shard>` or `@shards N`: {s!r}")
            if m.group(1) in explicit:
                raise ValueError(f"{path}:{k}: {m.group(1)} listed twice")
            explicit[m.group(1)] = int(m.group(2))
    if not n or n < 1:
        raise ValueError(f"{path}: no `@shards N` line (N >= 1)")
    bad = sorted(mod for mod, i in explicit.items() if not 1 <= i <= n)
    if bad:
        raise ValueError(f"{path}: shard outside 1..{n} for {bad}")
    return n, explicit


def shard_of(mod, n, explicit):
    """The one shard a module is measured in: its explicit line, else crc32(name) mod N + 1."""
    import zlib
    if mod in explicit:
        return explicit[mod]
    return zlib.crc32(mod.encode("utf-8")) % n + 1


def shard_files(files, spec, path=SHARD_FILE):
    """The files of `files` in shard `spec`. Refuses (ValueError) an N that is not the plan's own."""
    i, n = parse_shard(spec)
    plan_n, explicit = read_shard_plan(path)
    if n != plan_n:
        raise ValueError(f"--shard {spec}: the plan in {os.path.basename(path)} has @shards {plan_n}, not {n}")
    return [f for f in files if shard_of(mod_name(f), n, explicit) == i]


def shard_targets(files):
    """The build targets of a shard's pass: its own modules, so `lake build` compiles them and what they import, and
    nothing only another shard needs (D550). Until then every shard built the whole tree on both sides: 75 to 129 minutes
    of each job of run 48758446075, over modules it never read. ⚠️ WHAT STANDS IN FOR "the tree compiles": `lean` on a
    file reads that file's imports' oleans and no other module's, so the readings do not move; and the shards
    PARTITION the tree (`shard_files`), so each module is still compiled, in the one shard that reads it, and one
    that does not compile fails that shard's build and refuses the verdict as a missing shard. An import-only module
    (`import_only_file`: the roots `X86` and `Tests`) is not a target: `lake build Tests` is the whole tree again, for a
    file that type-checks nothing. Its reading is 0.0 from its source (`emit_json`), and the `build` job compiles it."""
    return sorted(mod_name(f) for f in files if not import_only_file(f))


def import_only_file(f):
    with open(f, encoding="utf-8") as fh:
        return reexport_only(fh.read())


def read_targets(files, root="."):
    """What must be compiled BEFORE `files` are read: the modules of this repository that they import, and nothing else (D614).

    Reading a file IS elaborating it, so a module nobody imports is compiled by its own read, and building it first compiles it twice.
    On the Z2 tree that is 120 of 155 files: the whole-tree build took 79 of one job's minutes, and then the control read every
    module again. ⚠️ WHAT STANDS IN FOR "the tree compiles": a file that does not is refused by name at its own read
    (`profile_module`, and `deterministic_cost.measure`), and one that another imports fails this build. NOT covered here, and
    covered by the `build` job: the roots `X86` and `Tests` import everything at once, so a name that two leaves both declare is
    seen only there. An import-only file of `files` adds nothing: its reading comes from its source."""
    out = set()
    for f in files:
        with open(os.path.join(root, f), encoding="utf-8") as fh:
            src = fh.read()
        if not reexport_only(src):
            out |= {m for m in re.findall(r"^import (\S+)", _strip_lean_comments(src), re.M)
                    if os.path.exists(os.path.join(root, m.replace(".", os.sep) + ".lean"))}
    return sorted(out)


def mod_name(f):
    """`X86/Basic.lean` -> `X86.Basic`. A LOGICAL name, not a path.

    ⛔⛔ THIS READ `f[:-5].replace("/", ".")` UNTIL 2026-09-09 AND WAS WRONG ON
    WINDOWS IN THE QUIETEST POSSIBLE WAY. `glob.glob("X86/*.lean")` returns
    `os.sep`-joined paths, so on kenai every module came back as `X86\\Basic`,
    `Tests\\Coverage`. Measured in the smoke test that preceded the fourth
    calibration night:
        {"modules": {"X86\\Basic": 109.0, ..., "Tests\\Anchors": 704.0, ...}}
    ⇒ The keys of a kenai walk would not have matched the keys of a yukon walk,
    and `--decl-modules Tests.Coverage` is matched against THIS function's output
    (line ~846), so the declaration set would have come back EMPTY.
    ⇒ 🔑 **A NAME DERIVED FROM A PATH CARRIES THE PLATFORM'S SEPARATOR INTO A
    NAMESPACE THAT HAS NONE** — and the walk would have completed, written a full
    corpus, and compared as though it had measured nothing.
    [[feedback-a-route-cannot-see-its-subject]]
    """
    return f[:-5].replace("\\", "/").replace("/", ".")

# ⭐⭐⭐ QUEUE ITEM 4d (D151) — THE PER-UNIT CPU TIME WAS IN EVERY PASS ALREADY.
#
# This function runs ONE `lean` process per module, so the CPU that process
# burns is ALREADY a per-unit quantity: `getrusage(RUSAGE_CHILDREN)` differenced
# across the `subprocess.run` costs nothing, needs no second invocation, and
# belongs to exactly the pass whose milliseconds sit beside it.  D150 measured
# it against the number this gate reads, five profiles of ONE unchanged tree:
#
#     profiler `type checking`   51,400 / 42,700 / 28,900 / 31,000 / 42,700 ms
#     child `user` CPU               56.99 / 58.05 / 55.98 / 56.69 / 57.24 s
#
# — a 52.7% range against a 3.6% one, policing a 1,764 ms budget.
#
# ⛔ RECORDING IT IS NOT GATING ON IT, and that difference is the whole of item
# 4d.  `user` charges ELABORATION AND KERNEL where the gated number charges the
# kernel alone, so it is a DIFFERENT QUANTITY, not a better reading of the same
# one: every budget in `kernel_ceilings.txt` and `kernel_delta_budget.txt` would
# have to be re-derived from a SECOND SOURCE before it could carry a gate, and
# deriving one from the runs that recommended it would be deriving the allowance
# from the thing it checks.
# [[feedback-widening-a-gate-needs-a-second-source]]
#
# ⚠️ RUSAGE_CHILDREN IS CUMULATIVE over every descendant this process has
# reaped, so this difference is THIS invocation's only because the profiling
# loop is sequential and reaps nothing else inside the window.  If that loop is
# ever parallelised, the field silently attributes one module's CPU to whichever
# module happened to be differencing — it must then move to a per-child `wait4`
# or be deleted.  A reading whose precondition has quietly lapsed is worse than
# no reading, because it still prints.
def profile_module(f, decls=False):
    """One profiler pass over one module.

    Returns {"ms", "user_s", "sys_s", "real_s"}.  `kernel_ms` is the thin
    wrapper the ceiling gate and the delta gate both call, so there is exactly
    ONE `lean` invocation per module and exactly one implementation of the
    parse — a second copy of either agrees until the next ordinary append.

    ⭐ D550: `decls=True` (a GATED module) reads the per-declaration times from the SAME run and returns them as
    `decls`. The per-declaration flags (`PER_DECL_FLAGS`) print the cumulative block too, on stderr, so the module total and
    its declarations come from one elaboration. Until D550 `--emit-json` ran `lean` a second time over a gated module:
    Tests.Coverage, the longest module in the tree, was read twice in every pass, and its `@residue` subtracted one run's
    declarations from another run's total.
    """
    u0, s0, _cpu_src = child_cpu()
    t0 = time.time()
    # ⚠️ desk MB: on the wrapper route `real_s` includes any wait for the fleet lock and the CPU
    # figures include the wrapper's shell; the gated `ms` is the profiler's own and moves with neither.
    r = lean_route.run("lean", (PER_DECL_FLAGS if decls else
                                ["-D", "profiler=true", "-D", "profiler.threshold=100000"]) + [f])
    real_s = time.time() - t0
    u1, s1, _ = child_cpu()
    # ⛔ ABSENT, NOT ZERO — and `real_s` is unaffected because `time.time()` is
    # everywhere. So off POSIX this reading loses its CPU companions and keeps
    # the wall clock AND the gated `ms`, which is the whole point.
    cpu = {"user_s": sub_cpu(u0, u1), "sys_s": sub_cpu(s0, s1),
           "real_s": real_s, "cpu_source": _cpu_src}
    if r.returncode != 0:
        print(f"⛔ {f} did not compile:\n{r.stdout}\n{r.stderr}")
        sys.exit(2)
    # ⚠️ The profiler writes to STDERR, not stdout.  The first draft of this
    # script searched stdout only, measured 0.0ms for every module, and printed
    # "kernel-cost gate: CLEAN" — a gate that cannot see its subject reports a
    # pass. Both streams are searched now, and a module that yields NO reading
    # is an error rather than a zero.
    blob = r.stdout + "\n" + r.stderr
    if "cumulative profiling times" not in blob:
        print(f"⛔ {f}: the profiler produced no cumulative block at all. "
              f"A missing reading is not a zero.")
        sys.exit(2)
    with open(f, encoding="utf-8") as fh:
        src = fh.read()
    cpu["ms"] = parse_type_checking_ms(blob, src)
    if cpu["ms"] is None:
        # ⛔ NO READING, NEVER A ZERO (STATUS row 61; paper's finding on #172, 2026-11-10): one head pass of a
        # kernel_delta run read X86.Syntax = 0.0 against 922–1250 on the other 23, and that one value widened the
        # row's band from ±71.5 to ±226.2 and made it UNMEASURABLE. This branch used to score ANY cumulative block
        # without a `type checking` line as a real zero. It is a real zero only for a re-export module; for a
        # module that declares things it is a pass that did not see its subject. The caller decides: the ceiling
        # gate refuses, and the delta walk OMITS that pass's reading and says so — one bad pass must not end a
        # five-hour run, and must not be averaged in either. What made the line go missing is UNMEASURED.
        cpu["unread"] = ("a cumulative block with no `type checking` line, and the module declares things — "
                         "no reading, not a zero")
        tail = "\n".join(blob.strip().splitlines()[-12:])
        sys.stderr.write(f"⛔ {f}: {cpu['unread']}. The profiler output's last lines:\n{tail}\n")
    if decls:
        cpu["decl_rows"] = parse_per_declaration(r.stdout, src, f)      # with their lines, for `main()` (row 335)
        cpu["decls"] = {name: ms for _l, name, ms in cpu["decl_rows"]}
    return cpu


def _strip_lean_comments(src):
    """`src` with every `--` line comment and every (nested) `/- … -/` block removed. Strings are not tracked:
    a module whose only content is imports and comments has no string literal to confuse this."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            if src[i] == "\n":
                out.append("\n")
            i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(src[i]); i += 1
    return "".join(out)


def reexport_only(src):
    """True iff the module is nothing but `import` lines (and comments): the one shape that type-checks nothing."""
    lines = [l.strip() for l in _strip_lean_comments(src).splitlines() if l.strip()]
    return all(l.startswith("import ") for l in lines)


def parse_type_checking_ms(blob, src):
    """The profiler's cumulative `type checking` in ms; 0.0 for a re-export module whose block has no such line;
    None — NO READING — for any other module whose block lacks it."""
    m = re.search(r'^\s*type checking\s+' + PROFILER_VALUE + r'\s*$', blob, re.M)
    if m:
        return profiler_ms(m)
    # ⛔ ROW 61b (paper's read of #187, driven): with NO cumulative block at all this returned 0.0 for a re-export
    # source while threads_ab returned None. profile_module exits 2 before reaching it, so the gate never did; but a
    # zero needs a BLOCK that lacks the line, not the absence of any block, and ARM 4 now holds the two to that.
    if "cumulative profiling times" not in blob:
        return None
    return 0.0 if reexport_only(src) else None


def read_or_refuse(f, decls=False):
    """`profile_module`'s reading, or a refusal, rc 2, when the pass gave no total (row 61)."""
    r = profile_module(f, decls=decls)
    if r["ms"] is None:
        print(f"⛔ {f}: no `type checking` reading on this pass (see stderr). A missing reading is not a zero.")
        sys.exit(2)
    return r


def kernel_ms(f):
    """The gated quantity, unchanged: the profiler's cumulative `type checking`. No reading REFUSES (row 61)."""
    return read_or_refuse(f)["ms"]

# ⭐ THE DENOMINATOR FOR A TABLE-DRIVEN MODULE, AND WHY IT CAN BE TRUSTED.
#
# `Tests.Coverage` type-checks `decide` over the coverage TABLE: its kernel cost
# is linear in the number of rows, and the roster grows every batch by
# construction.  An absolute-millisecond ceiling on such a module is a gate that
# must be RAISED EVERY BATCH — and a gate relaxed on schedule is not a gate, it
# is a chore that trains its owner to raise it.  Batches 3 and 14 both raised
# this one; batch 10 recorded 2.4x headroom as "room to do this properly rather
# than under pressure", and by batch 14 the headroom was 1.09x.  So the ceiling
# for such a module is registered PER ROW and multiplied by the live row count.
#
# ⚠️ The row count is not counted by this script.  It is read from the LITERAL
# in `theorem roster_size_is_N : rosterSize = N := by decide` — and that literal
# is kernel-pinned to the table by `table_row_count : tableP0.length =
# rosterSize`, so the denominator this gate divides by is a number Lean PROVES
# is the table's length, not a number this script counted and could get wrong.
# A missing or unparseable literal is an ERROR, never a default: a denominator
# guessed at is a ceiling that means nothing.
PER_ROW_TAG = "@perRow"
DECL_TAG    = "@decl"     # ⭐ an ABSOLUTE ceiling on one named declaration
TAIL_TAG    = "@tail"     # ⭐ an ABSOLUTE ceiling on everything else in the module

# ⭐⭐ THE PER-DECLARATION GATE (P1 seal, D68) — THE UNIT PROBLEM, ENDED.
#
# The helm, 13:37: *"a number measured in the wrong unit and applied with care is
# still the wrong number."*  `Tests.Coverage` was gated PER ROW, and D62 had
# already proved the row is not the unit: after D63 one declaration is half the
# module and is barely row- or vector-driven.  Every refinement since batch 14
# went into the MARGIN (x1.6, worst-of-N, loads recorded) and none into the
# DENOMINATOR.
#
# ⇒ An ABSOLUTE millisecond ceiling on a NAMED DECLARATION has no denominator, so
# it cannot be in the wrong unit.  D62 designed exactly this and recorded it as
# blocked; D63 removed the reason it looked hard.
#
# ⛔ AND THE MEASUREMENT REFUSED THE NAIVE VERSION OF IT, which was to gate every
# declaration.  Four profiles on a quiet machine (one-minute loads 3.25-5.37):
#
#     memDestSweep                       11 800 · 12 100 · 11 900 · 11 900   2.5%
#     pre_states_have_a_returnable_frame  1 800 ·  1 800 ·  1 690 ·  1 820   7.7%
#     vectorCoverage                      1 440 ·  1 410 ·  1 410 ·  1 450   2.8%
#     ---------------------------------------------------------------- gateable
#     table_mnemonics_subset_roster          708 ·   513 ·     …             38%
#     bitcnt_encodable_forms_…               912 ·   809 ·   844 ·    919    13%
#     (and the COUNT of attributed declarations moved 26 / 27 / 28 between runs)
#
# ⇒ 🔑 **A PER-DECLARATION CEILING IS SOUND ONLY FOR DECLARATIONS BIG ENOUGH TO
# MEASURE.**  Below about a second the run-to-run noise is larger than any
# sensible margin, and a gate there would need relaxing on somebody's schedule —
# which is the chore D62 warned about, one layer down.
#
# So: the three declarations above a second are gated INDIVIDUALLY, and
# everything else is gated as ONE ABSOLUTE TAIL (module total minus the gated
# declarations).  Neither number divides by anything.
# ⚠️ A gated declaration MISSING from the profile is an ERROR, never a pass: a
# declaration that has been renamed or deleted takes its ceiling with it, and a
# gate that cannot find its subject reports a pass.

def roster_size():
    src = open("Tests/Coverage.lean", encoding="utf-8").read()
    ms = re.findall(r'rosterSize\s*=\s*(\d+)\s*:=\s*by\s+decide', src)
    if len(ms) != 1:
        print(f"⛔ could not read a unique kernel-pinned `rosterSize = N` from "
              f"Tests/Coverage.lean (found {len(ms)}). A per-row ceiling "
              f"without a trustworthy denominator is not a gate.")
        sys.exit(2)
    return int(ms[0])


# ⭐⭐ P1 BATCH 20 — THE DENOMINATOR BATCH 17 SAID COULD BE PINNED, PINNED.
# `vectorCount` is proved equal to `vectors.length` in Tests/Coverage.lean, so
# this is a number Lean checks and not a number this script counted.  The same
# refusal as `roster_size`: a missing literal is an ERROR, never a default.
def vector_count():
    src = open("Tests/Coverage.lean", encoding="utf-8").read()
    ms = re.findall(r'vectorCount\s*=\s*(\d+)\s*:=\s*by\s+decide', src)
    if len(ms) != 1:
        print(f"⛔ could not read a unique kernel-pinned `vectorCount = N` from "
              f"Tests/Coverage.lean (found {len(ms)}). A per-declaration ceiling "
              f"without a trustworthy denominator is not a gate.")
        sys.exit(2)
    return int(ms[0])


# ⭐⭐⭐ PER-DECLARATION KERNEL TIME — THE MEASUREMENT BATCH 17 RECORDED AS
# BLOCKED, AND THE BLOCK WAS ONE SENTENCE TOO WIDE.
#
# Batch 17 wrote: "A vector count could be pinned the same way; an ASSERTION
# count cannot be, because it is a property of the file's text and not of any
# term in it."  Both halves are TRUE.  What was not noticed for three batches is
# what they rule out: they block gating the module's TOTAL in an
# (assertions x vectors) unit.  They say nothing about gating EACH
# DECLARATION — and a per-declaration gate needs no assertion count at all,
# because dividing by the number of declarations is the only thing the assertion
# count was ever for.
#
# ⇒ 🔑 A BLOCKED REPAIR BLOCKS A DESIGN, NOT A GOAL.
#
# The mechanism: `lean --json -D profiler.threshold=N` emits one
# `type checking took X` message PER DECLARATION, carrying `fileName` and
# `pos.line`, so a failure names the declaration instead of the module.  Plain
# (non-JSON) output carries the same timings with NO position, which is why the
# first attempt at this looked impossible too.
PER_DECL_FLAGS = ["--json", "-D", "profiler=true", "-D", "profiler.threshold=100"]


def per_declaration(f):
    """[(line, name, ms)] for one module, kernel time attributed by source line."""
    r = lean_route.run("lean", PER_DECL_FLAGS + [f])
    if r.returncode != 0:
        print(f"⛔ {f} did not compile under the per-declaration profiler:\n{r.stderr}")
        sys.exit(2)
    return parse_per_declaration(r.stdout, open(f, encoding="utf-8").read(), f)


def parse_per_declaration(stdout, src, f):
    """[(line, name, ms)], largest first, from one `PER_DECL_FLAGS` run's stdout. One parse for both callers (D550)."""
    src = src.splitlines()
    # A declaration's header is the nearest `theorem`/`def`/`example` at or
    # before the message's line — the message sits on the declaration's own line
    # for a term-mode proof and on its tactic block for others.
    def name_at(line):
        for k in range(line, 0, -1):
            m = re.match(r'\s*(?:private\s+)?(theorem|def|example|lemma)\s+(\S+)',
                         src[k - 1])
            if m:
                return m.group(2)
        return "?"
    out = []
    for ln in stdout.splitlines():
        if not ln.startswith("{"):
            continue
        try:
            m = json.loads(ln)
        except json.JSONDecodeError:
            continue
        g = re.match(r'type checking took ' + PROFILER_VALUE, m.get("data", ""))
        if not g:
            continue
        v = profiler_ms(g)
        out.append((m["pos"]["line"], name_at(m["pos"]["line"]), v))
    if not out:
        print(f"⛔ {f}: the per-declaration profiler produced no `type checking` "
              f"message at all. A gate that cannot see its subject reports a pass.")
        sys.exit(2)
    return sorted(out, key=lambda t: -t[2])

# ⭐⭐ P1 BATCH 17 — THE GROWTH LAW, MEASURED AND REPORTED RATHER THAN
# REDISCOVERED, AND THE LOAD AVERAGE BESIDE IT.
#
# The per-row ceiling was introduced by batch 14 precisely so that a gate would
# not need raising every batch (D38).  It has not needed raising since — and the
# DENSITY it gates has climbed every batch anyway: 266 -> 339 -> 363 ms/row
# across batches 14 to 16, so the headroom went 1.77x -> 1.39x -> 1.30x.
#
# ⛔ AND THE SERIES CANNOT BE EXTENDED HONESTLY, BECAUSE NONE OF THOSE READINGS
# RECORDS WHETHER THE MACHINE WAS IDLE.  This file's own comment knows that it
# matters — it records "measured on an IDLE machine (81.8 / 81.4 across two
# runs)" for `Tests.Nonvacuity`, and notes that a reading taken during the
# selftest was ~15% high — and the line beside it, the per-row figure handed
# from batch to batch, records nothing.  ⇒ A MEASUREMENT WHOSE CONDITIONS ARE
# NOT RECORDED CANNOT BE COMPARED WITH A LATER ONE; the discipline was written
# down once and not applied to the number that is actually tracked.  So this
# script now prints the one-minute LOAD AVERAGE beside every figure it reports,
# and a head reading a batch record can tell whether the trend is real.
#
# ⛔ SO THE ROW IS NOT THE UNIT EITHER.  `Tests.Coverage`'s cost is linear in
# (ASSERTIONS x VECTORS), and neither factor is the roster size: a batch adds
# theorems and vectors faster than it adds mnemonics.  Batch 16 -> 17 moves
# +2.6% in the flat unit (688.6 -> 706.6 ns) and +8.9% per row (362.7 -> 394.9).
# ⚠️ ONE PAIR IS NOT A SERIES, and it is offered as one pair: batch 17's reading
# records its load (two runs at 2.20 and 4.08, both 31 200 ms) and batch 16's
# records none, so this is the FIRST comparison in the repository that could be
# checked at all.
#
# ⚠️ AND THE SOUND REPAIR IS BLOCKED, WHICH IS WHY THIS PRINTS AND DOES NOT
# GATE.  The per-row ceiling can be trusted because its denominator is
# KERNEL-PINNED — `roster_size_is_N` is proved equal to the table's length, so
# it is a number Lean checks rather than a number this script counted.  A vector
# count could be pinned the same way; an ASSERTION count cannot be, because it
# is a property of the file's text and not of any term in it.  Registering a
# ceiling in a unit whose denominator this script greps for would trade a proven
# denominator for a guessed one — the exact thing the note above says makes a
# ceiling mean nothing.
#
# So the figure is REPORTED on every run, in the unit that is actually flat, so
# that the growth law is observed each batch instead of being reconstructed from
# git by whoever finally hits the ceiling.
#
# ⛔⛔ P1 BATCH 20 MEASURED THAT UNIT AND IT IS NOT FLAT.  "Linear in
# (assertions x vectors)" was inferred from two whole-module totals, and a total
# cannot tell a linear module from a super-linear one.  Profiled PER
# DECLARATION at 700 and again at 775 vectors -- the same code, minutes apart --
# three declarations grow FASTER than their input:
#
#     vectors_cover_the_roster   x1.645        (vectors x1.107)
#     every_row_has_a_vector     x1.324
#     every_vector_has_a_row     x1.321
#
# and the reason is in the source rather than in the timings: `vectorMnemonics`
# is `(vectors.map Vec.mnemonic).eraseDups`, and `List.eraseDups` is QUADRATIC.
# The two theorems above then run `contains` over its result once per row.
#
# ⭐⭐ P1 BATCH 21 PRICED THAT REPAIR BEFORE TAKING IT, AND IT WAS THE SMALLER
# OF THE TWO.  The dedup is real -- `vectorMnemonics.length = 83` costs 935 ms
# against a 69 ms control forcing the same 775 projections with no dedup -- but
# it is 2.8 s of a 37 900 ms module (7%).  What was never measured is that the
# kernel's reduction cache SPANS A DECLARATION AND NOT TWO, so the three
# mem-dest sweeps were paid three times over: 10 600 + 9 720 + 5 250 = 25 570 ms
# apart, 11 200 ms in one declaration.  Stating each group's claims in ONE
# reduction (`memDestSweep`, `vectorCoverage`) and DERIVING the original
# theorems from it, statements byte-for-byte unchanged, took the module
# 37 900 -> 22 400 ms.  ⇒ 🔑 A COST MODEL THAT ONLY KNOWS ABOUT THE ARTIFACT
# CANNOT SEE THE COST OF ASKING TWICE.  See D63.
#
# ⛔ AND THE TECHNIQUE IS NOT GENERAL, WHICH WAS MEASURED RATHER THAN LEFT TO BE
# OVER-APPLIED.  NINETEEN theorems here reduce `preStates 1 8` -- more sharing by
# count than the six that were merged -- and merging four of them saves 7%
# (786 -> 733 ms, back to back).  ⇒ 🔑 SHARING PAYS WHERE THE SHARED SUBJECT'S
# REDUCTION IS EXPENSIVE, NOT WHERE THE SUBJECT IS MERELY SHARED.  A dedup or a
# character sweep costs seconds; 86 records built from simple constructors do
# not, and the per-state PREDICATE, which is where those theorems' time goes,
# is different in each and cannot be shared at all.  D63 §5.
#
# ⚠️ AND THE TWO DECLARATIONS THAT DOMINATE THE MODULE ARE BARELY VECTOR-DRIVEN
# AT ALL -- `mem_dest_rewrite_changed_exactly_the_three_operand_rows` x1.050 and
# `mem_dest_claims_are_backed` x1.077, most of even that being the SHAPES prose
# this batch lengthened rather than the vectors it added.  Together they are 53%
# of the module.
#
# ⇒ A PER-VECTOR DENOMINATOR WOULD HAVE GONE SLACK EXACTLY WHERE THE COST IS,
# and slack is the direction nobody polices.  The gate that was going to replace
# the per-row ceiling is therefore NOT INSTALLED: its own second source refused
# it (D62).  What IS installed is the measurement that refused it, printed on
# every run, because the next design needs this table and not another two
# batches of whole-module totals.
def coverage_growth_denominator():
    """(assertions, vectors) for Tests.Coverage — REPORTED, never gated."""
    thms = len(re.findall(r'^theorem\s', open("Tests/Coverage.lean", encoding="utf-8").read(), re.M))
    vecs = len(re.findall(r'\{\s*id\s*:=\s*"', open("Tests/Vectors.lean", encoding="utf-8").read()))
    return thms, vecs

# ⭐⭐⭐ P2 BATCH 25 (D123) — THE RAW-READING MODE THE DELTA GATE CONSUMES.
#
# `kernel_delta.py` needs the SAME numbers this gate reads, taken in ONE session,
# from TWO trees.  It gets them by running this script twice with `--root`, and
# this mode is the interface: no ceilings, no verdict, no load refusal — the
# readings and the conditions they were taken under, and nothing that pretends
# to be a judgement about a commit.
#
# ⛔ `--decl-modules` IS AN ARGUMENT AND NOT A LOOKUP, ON PURPOSE.  If each tree
# read its OWN ceiling file for the list of per-declaration modules, the two
# sides of a delta could be asked different questions — and the answer would
# still be two numbers that subtract.  The caller passes one list to both.
#
# ⛔ A NAMED MODULE WITH NO SOURCE FILE IS REPORTED, NEVER SKIPPED.  A module
# that exists on one side of the delta and not the other is a real change, and
# the caller has to decide what it means; a skip here would decide it silently
# in the direction of "no difference".
def emit_json():
    want, shard = [], None
    for i, a in enumerate(sys.argv):
        if a == "--decl-modules" and i + 1 < len(sys.argv):
            want = [x for x in sys.argv[i + 1].split(",") if x]
        if a == "--shard" and i + 1 < len(sys.argv):
            shard = sys.argv[i + 1]
    files, targets = modules(), ["X86", "Tests", "X86Native"]
    try:
        scope = only_scope(sys.argv, want, shard)
    except ValueError as e:
        sys.stderr.write(f"⛔ {e}\n")
        return 2
    if scope is not None:
        files, targets, want = scope
    if shard is not None:
        # D474: the plan is read from THIS script's tree (the current one), so both sides of a delta share it.
        try:
            files = shard_files(files, shard)
        except ValueError as e:
            sys.stderr.write(f"⛔ {e}\n")
            return 2
        if not files:
            sys.stderr.write(f"⛔ --shard {shard}: no module of {os.getcwd()} is in this shard. An empty pass is "
                             f"not a reading of nothing; it is a plan that cannot cover this tree.\n")
            return 2
        names = {mod_name(f) for f in files}
        want = [m for m in want if m in names]
        targets = shard_targets(files)
    b = lean_route.run("build", targets)
    if b.returncode != 0:
        sys.stderr.write(f"⛔ {os.getcwd()}: `lake build` failed, so every reading "
                         f"below would be about a tree that does not compile.\n"
                         f"{b.stdout}\n{b.stderr}\n")
        return 2
    # ⭐ The conditions are sampled BEFORE the measurement and again after it,
    # and both are recorded.  D150: a sample taken before a 56-second reading
    # describes a different minute — round 0 began at 40.1% idle, ended with the
    # box at 0.0%, and was the highest of five readings on one tree.  One sample
    # cannot say which minute the number belongs to; two bound it.
    cond_before = conditions()
    mods, cpu, decls, unread = {}, {}, {}, []
    for f in files:
        if shard is not None and import_only_file(f):
            # D550: 0.0 by the rule `parse_type_checking_ms` already applies to this shape, read from the source and
            # not from a run, because the run needs the oleans of the whole tree and has nothing to type-check.
            mods[mod_name(f)] = 0.0
            cpu[mod_name(f)] = {"user_s": 0.0, "sys_s": 0.0, "real_s": 0.0}
            continue
        gated = mod_name(f) in want
        r = profile_module(f, decls=gated)
        if gated:                           # D550: the same run's declarations, not a second run's
            decls[mod_name(f)] = r["decls"]
        if r["ms"] is None:                 # row 61: omitted and NAMED, never written as 0.0
            unread.append(mod_name(f))
            continue
        mods[mod_name(f)] = r["ms"]
        cpu[mod_name(f)] = {k: r[k] for k in ("user_s", "sys_s", "real_s")}
    missing = [m for m in want if m not in decls]
    cond_after = conditions()
    print(json.dumps({"root": os.getcwd(),
                      # ⚠️ `load1`/`load5` KEEP their place, their meaning (the
                      # load BEFORE the pass) AND their -1.0 sentinel.
                      # `docs/kernel-delta-history-2026-09-04.jsonl` is read by
                      # `--analyse`, and a field that changes place between two
                      # halves of one corpus is a corpus that cannot be analysed
                      # as one.
                      # [[feedback-a-positional-index-bets-the-record-wont-grow]]
                      # ⛔ AND THE SENTINEL IS NOT "TIDIED" TO `None` HERE, even
                      # though D149's rule (`None`, never a default) is the right
                      # one and the new `conditions_*` fields obey it.  Three
                      # analysers format this field with `:.2f`
                      # (`kernel_delta.py:412,444`, `kernel_delta_history.py:136,532`)
                      # and would raise on a `None` — a probe failure would then
                      # surface as a crash in a DIFFERENT tool reading the corpus
                      # months later.  The honest `None` lives in
                      # `conditions_before/after`, which no formatter touches.
                      "load1": _sentinel(cond_before["load1"]),
                      "load5": _sentinel(cond_before["load5"]),
                      "t": time.time(), "modules": mods, "unread": unread, "decls": decls,
                      "missing": missing,
                      # ⭐ QUEUE item 4d's candidate quantity, and items 7/8's
                      # conditions.  Additive: nothing above changed meaning.
                      "cpu": cpu,
                      "conditions_before": cond_before,
                      "conditions_after": cond_after,
                      # ⭐ desk MB, additive: the route is a CONDITION — the wrapper caps
                      # LEAN_NUM_THREADS at 4, so readings on either side of 2026-09-14
                      # are different conditions and this field says which.
                      "lean_route": lean_route.route()[0],
                      # D474, additive: which shard of the plan this pass read (None = every module).
                      "shard": shard,
                      # D506, additive: the files an --only-files pass was restricted to (None = every module).
                      "only": files if scope is not None else None}))
    return 0


_CEIL_NUM = re.compile(r"[0-9]+(?:\.[0-9]+)?")


def parse_ceilings(path=None, text=None):
    """THE ONE READER of `kernel_ceilings.txt` (D778): [(kind, module, declaration, value, machine, line number, the line)],
    kind one of abs, perRow, decl, tail. `read_ceilings`, `generous_ceilings` and `unwritable_entries` here and
    `read_ceilings` and `gated_declarations` in kernel_delta.py all go through it.

    Five loops read this file until then, and on fourteen odd lines they did not agree: one dropped a line that it did not
    know, so a gated declaration was gated no more, and one took the last of two numbers for a key.
    ⇒ 🔑 A FORMAT CHANGE IS A CLAIM ABOUT EVERY PARSER OF THAT FORMAT: D194 taught the `@on` column to one of three.

    A LINE THAT IS NOT UNDERSTOOD STOPS THE RUN, rc 2, with the file and the line. A comment is a '#' at the start of a line
    or after a space, so `1#63` is a bad number and not the number 1. `nan` and `inf` are no numbers: no reading is over them.
    A KEY NAMES WHERE THE VALUE LANDS (D199): a module's own ceiling (abs or perRow), its @tail, one @decl of it, each for one
    machine or for none. Two lines with one key disagree about one number, and nothing can choose between them."""
    src = path or CEIL_FILE
    if text is None:
        if not os.path.exists(src):
            return []
        with open(src, encoding="utf-8") as fh:
            text = fh.read()

    def die(n, why):
        print(f"⛔ {src}:{n}: {why}", file=sys.stderr)
        sys.exit(2)

    out, seen = [], {}
    for n, raw in enumerate(text.splitlines(), 1):
        body = re.split(r"(?:^|\s)#", raw, maxsplit=1)[0].strip()
        if not body:
            continue
        p, mach = body.split(), None
        if len(p) >= 2 and p[-2] == MACHINE_TAG:
            mach, p = p[-1], p[:-2]
        if len(p) == 4 and p[1] == DECL_TAG:
            kind, mod, decl, val = "decl", p[0], p[2], p[3]
        elif len(p) == 3 and p[1] in (TAIL_TAG, PER_ROW_TAG):
            kind, mod, decl, val = "tail" if p[1] == TAIL_TAG else "perRow", p[0], None, p[2]
        elif len(p) == 2:
            kind, mod, decl, val = "abs", p[0], None, p[1]
        else:
            die(n, f"unparseable ceiling line: {body!r}")
        if "#" in mod + (decl or "") + (mach or ""):
            die(n, f"a '#' inside a name, and no space before it: {body!r}")
        if not _CEIL_NUM.fullmatch(val):
            die(n, f"unparseable ceiling line, {val!r} is not a number: {body!r}")
        key = ("mod" if kind in ("abs", "perRow") else kind, mod, decl, mach)
        if key in seen:
            die(n, f"DUPLICATE CEILING for {' '.join(x for x in (mod, decl and DECL_TAG, decl, kind == 'tail' and TAIL_TAG) if x)!r} on "
                   f"{'no machine' if mach is None else repr(mach)}: line {seen[key][0]} says {seen[key][1]} and line {n} says {val}. Delete one.")
        seen[key] = (n, val)
        out.append((kind, mod, decl, float(val), mach, n, raw.strip()))
    return out


def unwritable_entries(path):
    """Registry lines `--register` cannot reproduce, as (line, why) strings.

    ⛔ A SEPARATE FUNCTION ON PURPOSE. Written inline inside `main()` it sat
    behind a `lake build`, so the only way to exercise it was a full profiling
    run — and a gate with no callable surface cannot be armed, which means in
    practice it is never driven red. [[feedback-a-gate-with-no-callable-surface]]
    """
    why = {"decl": "@decl ceiling", "tail": "@tail ceiling"}
    return [f"{raw}   ({'machine column' if mach is not None else why[kind]})"
            for kind, _, _, _, mach, _, raw in parse_ceilings(path=path) if mach is not None or kind in why]


def _fake_lean_link(d, body="import sys, time\ntime.sleep(float(sys.argv[1]))\n"):
    """A process that LOOKS like a Lean build for as long as it lives: a script named `lean`
    run by THIS interpreter (`#!<sys.executable>`). Run it as `[path, "40"]`; `ps` shows
    `…python3 …/lean 40` for the whole life of ONE process.
    ⛔ It was a SYMLINK named `lean` to `sleep` until 2026-10-26 (D227's form), and that broke on the
    `ubuntu-26.04` runner image: its `sleep` is a multicall coreutils binary that dispatches on
    argv[0], so invoked as `lean` it exits at once. The fixture died before the first `ps`, both
    "IS counted" arms went red, and the "is NOT counted" arms beside them passed VACUOUSLY.
    (D227's other constraints still hold: no shell `exec` that renames it, no copied binary.)
    `body` lets the selftest plant a fixture that dies at once."""
    fk = os.path.join(d, "lean")
    with open(fk, "w", encoding="utf-8") as fh:
        fh.write(f"#!{sys.executable}\n{body}")
    os.chmod(fk, 0o755)
    return fk


def generous_ceilings(text, factor=100):
    """The selftest control's probe file (D227): one machine-less line per ceiling key, at
    `factor` times the largest value any line gives that key. Comments are dropped; a `@perRow`
    line is kept as it stands, because its number is not in ms of the whole module. It goes where the
    module has a number in ms too: both would be for no machine, and the reader refuses two lines for one key (D783)."""
    best, other = {}, []
    for kind, mod, decl, val, mach, _, raw in parse_ceilings(text=text):
        if kind == "perRow":
            other.append((mach is None and mod, re.split(r"\s#", raw, maxsplit=1)[0].rstrip()))
            continue
        k = f"{mod} {DECL_TAG} {decl}" if kind == "decl" else f"{mod} {TAIL_TAG}" if kind == "tail" else mod
        best[k] = max(best.get(k, 0.0), val)
    return "\n".join([ln for mod, ln in other if mod not in best] + [f"{k} {int(v * factor)}" for k, v in best.items()]) + "\n"


def read_ceilings():
    """Returns ({module: (kind, value)}, {module: {decl: ms}}, {module: tail_ms}), for this box.

    A line for ANOTHER box is no bound here and is passed over; a line for no box holds everywhere; a line for a CLASS of
    boxes (`@on runner-pool`, D396, row 69) holds on a hosted runner. Of the lines for one destination the most specific
    wins wherever it stands in the file: this host, then its class, then none. Equals can not meet: the reader refuses them."""
    me, cls, best = this_machine(), machine_class(this_machine()), {}
    for kind, mod, decl, val, mach, _, _ in parse_ceilings():
        if mach is not None and mach not in (me, cls):
            continue
        rank = 0 if mach is None else 2 if mach == me else 1
        dest = ("mod" if kind in ("abs", "perRow") else kind, mod, decl)
        if dest not in best or rank > best[dest][0]:
            best[dest] = (rank, kind, val)
    d, decls, tails = {}, {}, {}
    for (where, mod, decl), (_, kind, val) in best.items():
        if where == "decl":
            decls.setdefault(mod, {})[decl] = val
        elif where == "tail":
            tails[mod] = val
        else:
            d[mod] = (kind, val)
    return d, decls, tails

# ⭐⭐ THE ARMS FOR THE THREE THINGS ADDED BY QUEUE ITEMS 4d / 7 / 8 (D151).
#
# All four are IN-PROCESS and cost under five seconds together, which is the
# only reason they can live inside a ~6-minute selftest rather than beside it in
# a step nobody runs.  A gate behind a step that is skipped is silent, and
# silence reads as green.  [[feedback-a-gate-behind-a-failing-step-is-silent]]
# [[feedback-make-the-probe-cheap]]
def conditions_selftest():
    """Returns a list of (ok, name).  Each arm creates the condition it tests."""
    out = []

    # ⛔⛔ ARM 0 — THE PRECEDENCE KEY IS THE DESTINATION (helm diff read, D199).
    # A machine-specific `@tail` and a machine-LESS plain ceiling for the same
    # module land in DIFFERENT dicts and must not contend. The first cut keyed
    # precedence off the line's arity, so both hashed to `parts[0]` and the
    # `@tail` suppressed the plain ceiling — driven below, and it returned
    # `d={}` where a ceiling of 50 belongs. Not reachable on the shipped
    # registry, which is why it needed an arm rather than a sighting.
    def _parse(body):
        # ⚠️ shutil is imported LOCALLY here on purpose. This function already
        # does `import ... shutil as _sh` further down its own body, which makes
        # `_sh` a function-scoped name that is UNBOUND at this point — an arm
        # placed above that import sees a free variable, not the module. Caught
        # by running these arms directly instead of waiting for the 18-minute
        # suite to reach them. [[feedback-make-the-probe-cheap]]
        import tempfile as _t, shutil as _sh2
        _d = _t.mkdtemp(prefix="x86lean-ceilprec-")
        _f = os.path.join(_d, "kernel_ceilings.txt")
        with open(_f, "w", encoding="utf-8") as fh:
            fh.write(body)
        global CEIL_FILE
        _saved, CEIL_FILE = CEIL_FILE, _f
        try:
            return read_ceilings()
        finally:
            CEIL_FILE = _saved
            _sh2.rmtree(_d, ignore_errors=True)

    _m = this_machine()
    a = _parse(f"Tests.Coverage @tail 12420 @on {_m}\nTests.Coverage 50\n")
    b = _parse(f"Tests.Coverage 50\nTests.Coverage @tail 12420 @on {_m}\n")
    out.append((a[0].get("Tests.Coverage") == ("abs", 50.0)
                and a[2].get("Tests.Coverage") == 12420.0,
                "a machine-specific @tail does NOT suppress a machine-less PLAIN "
                "ceiling for the same module (different destinations, different keys)"))
    out.append((a == b, "…and the two line ORDERS give the identical parse"))
    # ⭐ THE CONTROL, so the arm above cannot pass by the precedence rule being
    # dead: a machine-specific PLAIN entry must still beat a machine-less one.
    c = _parse(f"X86.Basic 163\nX86.Basic 999 @on {_m}\n")
    d_ = _parse(f"X86.Basic 999 @on {_m}\nX86.Basic 163\n")
    out.append((c[0].get("X86.Basic") == ("abs", 999.0)
                and d_[0].get("X86.Basic") == ("abs", 999.0),
                "CONTROL — a machine-specific PLAIN ceiling still beats a "
                "machine-less one, in either order"))
    # ⛔ AND A FOREIGN box is ABSENT, not a loose bound.
    e = _parse("X86.Basic 163\nX86.Basic 999 @on SOMEOTHERBOX\n")
    out.append((e[0].get("X86.Basic") == ("abs", 163.0),
                "a ceiling named for ANOTHER box is skipped, leaving the "
                "machine-less one in force"))
    # ⛔ ARM 0b — D396's `runner-pool` CLASS, IN THIS PARSER TOO (row 69, paper's LOW on #189). Before it, a pool
    # line was "another box" here and was skipped on every runner. Precedence: exact host > its class > none.
    global _THIS_MACHINE
    _saved_m = _THIS_MACHINE
    try:
        _THIS_MACHINE = "runnervmzz123"
        p1 = _parse("X86.Basic 163\nX86.Basic 999 @on runner-pool\n")
        p2 = _parse("X86.Basic 50 @on runnervmzz123\nX86.Basic 999 @on runner-pool\n")
        p3 = _parse("X86.Basic 999 @on runner-pool\nX86.Basic 50 @on runnervmzz123\n")
        _THIS_MACHINE = "katmai"
        p4 = _parse("X86.Basic 163\nX86.Basic 999 @on runner-pool\n")
        # ⭐ ROW 82: the AWS half of `ubuntu-latest` (EC2-default hostname), by a FULL match only
        _THIS_MACHINE = "ip-10-0-131-128"
        p5 = _parse("X86.Basic 163\nX86.Basic 999 @on runner-pool\n")
        _THIS_MACHINE = "kip-10-0-1-2"
        p6 = _parse("X86.Basic 163\nX86.Basic 999 @on runner-pool\n")
    finally:
        _THIS_MACHINE = _saved_m
    out.append((p1[0].get("X86.Basic") == ("abs", 999.0),
                "a `@on runner-pool` ceiling applies on a runner VM, over a machine-less one"))
    out.append((p2[0].get("X86.Basic") == ("abs", 50.0) and p3[0].get("X86.Basic") == ("abs", 50.0),
                "…an exact-host ceiling beats the pool line, in either order"))
    out.append((p4[0].get("X86.Basic") == ("abs", 163.0),
                "…and on katmai the pool line is ANOTHER box's, leaving the machine-less one"))
    out.append((p5[0].get("X86.Basic") == ("abs", 999.0) and machine_class("ip-10-0-131-128") == RUNNER_POOL,
                "row 82: on an AWS-hosted runner (ip-10-0-131-128) the pool line applies"))
    out.append((p6[0].get("X86.Basic") == ("abs", 163.0) and machine_class("kip-10-0-1-2") is None
                and machine_class("ip-10-0-131") is None and machine_class("ip-10-0-131-128x") is None
                and machine_class("ip-\u0661\u0660-0-131-128") is None,
                "…and `kip-10-0-1-2`, `ip-10-0-131`, `ip-10-0-131-128x` and an Arabic-Indic-digit host are not "
                "(a full match on four ASCII-digit groups)"))

    # ⛔ ARM 0c (D778) — ONE READER. `read_ceilings`, `generous_ceilings` and `unwritable_entries` read this file three ways:
    # the last two dropped a line that they did not know, and this one took the last of two numbers for one key.
    def _refuses(fn, body, want):
        import contextlib as _cx, io as _io, tempfile as _t2
        with _t2.TemporaryDirectory(prefix="x86lean-ceilone-") as _dd:
            _p = os.path.join(_dd, "kernel_ceilings.txt")
            with open(_p, "w", encoding="utf-8") as fh:
                fh.write(body)
            global CEIL_FILE
            _s, CEIL_FILE, _b = CEIL_FILE, _p, _io.StringIO()
            try:
                with _cx.redirect_stdout(_b), _cx.redirect_stderr(_b):
                    fn(_p, body)
            except SystemExit as e:
                return e.code == 2 and want in _b.getvalue()
            finally:
                CEIL_FILE = _s
            return want is None
    _readers = {"read_ceilings": lambda p, b: read_ceilings(), "generous_ceilings": lambda p, b: generous_ceilings(b),
                "unwritable_entries": lambda p, b: unwritable_entries(p)}
    for _what, _body, _want in (("a word after the number", "X86.Flags 5\nX86.Basic 163 extra\n", "kernel_ceilings.txt:2: "),
                                ("two numbers for one module", "X86.Basic 163\nX86.Basic 999\n", "DUPLICATE CEILING"),
                                ("`nan`", "X86.Basic nan\n", "kernel_ceilings.txt:1: "),
                                ("a '#' inside a number", "X86.Basic 1#63\n", "kernel_ceilings.txt:1: ")):
        _no = [k for k, fn in _readers.items() if not _refuses(fn, _body, _want)]
        out.append((not _no, f"D778: {_what} is refused with the file and the line by each of the three readers here" + (f" (not by {', '.join(_no)})" if _no else "")))
    out.append((all(_refuses(fn, "X86.Basic 163  # why\nX86.Syntax @perRow 2.5\nX86.Basic @decl f 9 @on katmai\n", None) for fn in _readers.values()),
                "CONTROL: a comment, a `@perRow` line and a line for another box are read by all three"))
    _g = generous_ceilings("X86.Basic 163  # why\nX86.Basic 200 @on katmai\nX86.Syntax @perRow 2.5\nX86.Basic @decl f 9 @on katmai\n")
    out.append((sorted(_g.split("\n")) == ["", "X86.Basic 20000", "X86.Basic @decl f 900", "X86.Syntax @perRow 2.5"],
                "`generous_ceilings`: 100 times the largest of each key, no machine, and the `@perRow` line as it stood"))
    _g = generous_ceilings("X86.Basic @perRow 2.5\nX86.Basic 163 @on katmai\nX86.Syntax 5\nX86.Syntax @perRow 7 @on katmai\n")
    out.append((sorted(_g.split("\n")) == ["", "X86.Basic 16300", "X86.Syntax 500", "X86.Syntax @perRow 7 @on katmai"] and all(_refuses(fn, _g, None) for fn in _readers.values()),
                "and what it writes is read by all three: a `@perRow` line for no machine goes where the module has a number in ms (D783)"))

    # ⛔ ARM 1 — THE DELEGATION IS REAL, NOT A COMMENT SAYING SO.  `conditions()`
    # claims to get its idle % from `threads_ab.idle_pct` rather than from a
    # second copy.  A comment naming a delegate reads AS the delegation.  So the
    # delegate is STUBBED and the answer must MOVE.
    # [[feedback-a-citation-is-an-ungated-claim]]
    real = _tab.idle_pct
    try:
        _tab.idle_pct = lambda: 424242.0
        moved = conditions()["idle_pct"] == 424242.0
    finally:
        _tab.idle_pct = real
    out.append((moved, "the idle % is really read through threads_ab.idle_pct "
                       "(delegate stubbed; the answer must move)"))

    # ⭐ ARM 1b — D227: THE LSOF PARSE, ON THE ROW SHAPE THAT BROKE IT. The CI runner lists
    # root daemons whose cwd lsof may not read; their row has blank middle columns, and the
    # old ninth-field parse returned `denied)`, which resolved INTO this repository. The
    # fixture is that row, aligned as lsof aligns it, beside an ordinary one.
    _hdr = "COMMAND    PID   USER   FD      TYPE DEVICE SIZE/OFF    NODE NAME"
    _c = _hdr.index(" NAME") + 1
    _deny = "systemd-j  157   root  cwd   unknown"
    _ok = "python3   4242 runner  cwd       DIR    8,1     4096 1234567"
    _fix = "\n".join([_hdr,
                      _deny.ljust(_c) + "/proc/157/cwd (readlink: Permission denied)",
                      _ok.ljust(_c) + "/home/runner/work/x86lean/x86lean"]) + "\n"
    _rows = _lsof_cwd_rows(_fix)
    _naive = [l.split(None, 8)[8] for l in _fix.splitlines()[1:] if len(l.split(None, 8)) >= 9]
    out.append((_rows == [("157", "/proc/157/cwd (readlink: Permission denied)"),
                          ("4242", "/home/runner/work/x86lean/x86lean")]
                and "denied)" in _naive
                and _lsof_cwd_rows("no header at all\n") is None,
                "an lsof row with an UNREADABLE cwd keeps its whole NAME (never `denied)`, "
                "which the old ninth-field parse returned and which resolved into this "
                "repository), and output with no header is None, not empty"))

    # ⭐ ARM 2 — THE ORPHAN PROBE CREATES ITS OWN CONDITION.  A probe that finds
    # nothing on a clean box has told you nothing: it cannot distinguish "no
    # orphans" from "cannot see orphans".  So make a REAL one — a child whose
    # parent exits, leaving it reparented to pid 1 with its cwd in this
    # repository — and require the probe to name it BY PID.
    # [[feedback-a-probe-must-create-its-condition]] [[feedback-probe-silence-has-two-causes]]
    orphan_pid, found = None, False
    try:
        r = subprocess.run(["sh", "-c", "sleep 45 >/dev/null 2>&1 & echo $!"],
                           capture_output=True, text=True, cwd=root, timeout=20)
        orphan_pid = int(r.stdout.strip())
        for _ in range(30):            # reparenting is not instantaneous
            got = repo_orphans()
            if got is not None and any(o["pid"] == orphan_pid for o in got):
                found = True
                break
            time.sleep(0.2)
    except Exception:
        found = False
    finally:
        # ⛔ KILLED BY PID, the pid THIS arm created and no other.  Never
        # `pkill -f` a pattern — the seat's own tools carry the same patterns as
        # the processes it is hunting, which is how a sweep reaps a live seat.
        # [[feedback-a-process-filter-matches-its-own-waiter]]
        if orphan_pid:
            try:
                os.kill(orphan_pid, 9)
            except Exception:
                pass
    out.append((found, "the orphan probe FINDS a real orphan it created "
                       "(ppid 1, cwd = this repo), by pid"))

    # ⚠️ ARM 3 — THE HELD-OUT ARM, and it is the one that keeps the probe usable.
    # A probe that reported every process whose cwd is this repository would
    # name the seat's OWN live tools on every reading, and a conditions field
    # that always fires is one nobody reads.  This process is itself a live,
    # properly-parented process with its cwd in the repo, so it is the control
    # the probe must NOT report.  [[feedback-a-control-can-share-the-blind-spot]]
    got = repo_orphans()
    quiet = got is not None and not any(o["pid"] == os.getpid() for o in got)
    out.append((quiet, "the orphan probe does NOT report this live, parented "
                       "process whose cwd is also this repo"))

    # ⭐⭐ ARM 3b / 3c — THE CONTENTION STAMP, DRIVEN BOTH WAYS BY A REAL PROCESS.
    # A stamp that is never exercised is a field, not a label. These create a
    # process that LOOKS like a Lean build (the command name says WHAT) and put
    # it first outside this repository and then inside it (the cwd says WHOSE),
    # requiring the stamp to flip. Without the second arm a probe that reported
    # every Lean process anywhere would pass — and it would mark this seat's own
    # profiling run CONTENDED on every reading, which is a label nobody reads.
    # [[feedback-a-probe-must-create-its-condition]]
    # [[feedback-a-control-can-share-the-blind-spot]]
    import tempfile, shutil as _sh
    d = tempfile.mkdtemp(prefix="x86lean-fake-lean-")
    seen_out = seen_in = None
    try:
        # ⛔ NOT a copy of /bin/sleep: macOS kills a copied PLATFORM BINARY on
        # exec because the copy has lost its code signature, so the first version
        # of this arm launched a process that was dead within milliseconds. Both
        # arms then "passed" the way a probe passes when its subject never
        # existed — and the OUT arm's red is the only reason I looked.
        # [[feedback-a-probe-must-create-its-condition]]
        # ⛔ `exec`, so the shell is REPLACED by the sleep. A plain `sleep`
        # leaves the shell as a parent whose death reparents the sleep to
        # init, so this fixture leaked a ppid-1 process for 40 s on every
        # arm that used it — caught by the post-flight probe D156 added,
        # in the two arms that PREDATE it. Measured: sh 54864 -> child
        # 55138; kill 54864 and 55138 survives with ppid 1.
        # ⛔⛔ D227 (2026-09-13): AND `exec` ERASED THE NAME THE PROBE LOOKS FOR. After the exec
        # `ps` reports `sleep 40`, which `foreign_builds`'s `(lean|lake)` pattern cannot match —
        # measured on this box, fixture alive: `in foreign_builds: False`. The arm passed on
        # macOS only when a poll caught bash 3.2 BEFORE its exec, as `/bin/sh …/lean`; on the
        # CI runner dash execs faster than the first `ps`, and the arm and its control went red.
        # ⇒ A SYMLINK to `sleep`: exec runs the SIGNED binary (a copy is killed, above), argv[0]
        # stays `…/lean` for the whole life of the process, and there is one process to kill.
        fake = _fake_lean_link(d)
        for label, cwd_ in (("out", d), ("in", root)):
            pr = subprocess.Popen([fake, "40"], cwd=cwd_,
                                  stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            try:
                hit = False
                for _ in range(25):
                    fb = foreign_builds()
                    if fb is not None and any(o["pid"] == pr.pid for o in fb):
                        hit = True
                        break
                    time.sleep(0.2)
                # ⛔ A DEAD FIXTURE IS NOT AN ANSWER: `hit = False` from a process that already exited
                # would pass the "in" arm vacuously (the ubuntu-26.04 case), so it reads None.
                if not hit and pr.poll() is not None:
                    hit = None
                if label == "out":
                    seen_out = hit
                else:
                    seen_in = hit
            finally:
                pr.kill()
                pr.wait()
    except Exception:
        pass
    finally:
        _sh.rmtree(d, ignore_errors=True)
    out.append((seen_out is True,
                "a Lean-looking build OUTSIDE this repo is counted, and the "
                "reading is stamped CONTENDED"))
    out.append((seen_in is False,
                "the same binary run INSIDE this repo is NOT counted (the seat's "
                "own work must not mark its own reading contended)"))

    # ⭐⭐⭐ ARM 3d — EVERY TEMP TREE PRODUCER, NOT THE ONE THAT WAS NAMED (D156).
    # The filter this replaces excluded the literal `"x86lean-history"`, which is
    # ONE of thirteen `mkdtemp` prefixes in `scripts/`; a fake `lean` in the merge
    # gate's own `x86lean-delta-` worktree was counted as another campaign's
    # build. Each producer gets a real process here, and the last row is the
    # POSITIVE CONTROL that a genuinely foreign tree is still counted — without
    # it, "nothing is foreign" would pass by the filter having stopped looking.
    def _fake_lean_in(d):
        # D227: a symlink to `sleep`, for the reason on the other fixture — a
        # shell that execs loses the `lean` name the probe matches.
        return subprocess.Popen([_fake_lean_link(d), "40"], cwd=d,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def _is_foreign(pr, tries=25):
        """True / False, or None when the fixture had already EXITED, which answers neither."""
        for _ in range(tries):
            fb = foreign_builds()
            if fb is not None and any(o["pid"] == pr.pid for o in fb):
                return True
            time.sleep(0.2)
        return None if pr.poll() is not None else False

    # (a) A REAL detached worktree of this repo, which is what the merge gate and
    # the drift gate actually profile. This exercises the STRUCTURAL test; a
    # plain temp directory would not, and an arm that passed on one would be
    # asserting the name rule while claiming to assert the structural one.
    wt_a = tempfile.mkdtemp(prefix="x86lean-delta-")
    wt_tree = os.path.join(wt_a, "base")
    pr_a = None
    try:
        subprocess.run(["git", "worktree", "add", "--detach", wt_tree, "HEAD"],
                       cwd=root, capture_output=True, text=True, timeout=120)
        pr_a = _fake_lean_in(wt_tree)
        out.append((_is_foreign(pr_a) is False,
                    "a Lean build in a REAL detached worktree of this repo "
                    "(x86lean-delta-, what the merge and drift gates profile) is "
                    "NOT counted as another campaign's build"))
    finally:
        if pr_a:
            pr_a.kill()
            pr_a.wait()
        subprocess.run(["git", "worktree", "remove", "--force", wt_tree],
                       cwd=root, capture_output=True, text=True)
        _sh.rmtree(wt_a, ignore_errors=True)

    # (b) THE POSITIVE CONTROL. Without it "nothing is foreign" passes by the
    # filter having stopped looking. Its prefix is declared in FOREIGN_FIXTURES.
    d_b = tempfile.mkdtemp(prefix="some-other-campaign-")
    pr_b = None
    try:
        pr_b = _fake_lean_in(d_b)
        out.append((_is_foreign(pr_b) is True,
                    "a genuinely foreign tree IS counted as another campaign's "
                    "build (the control that keeps the row above honest)"))
    finally:
        if pr_b:
            pr_b.kill()
            pr_b.wait()
        _sh.rmtree(d_b, ignore_errors=True)

    # (b′) A FIXTURE THAT DIES AT ONCE IS REPORTED DEAD, NEVER AS AN ANSWER — the ubuntu-26.04 case,
    # planted: a `lean` that exits immediately must make `_is_foreign` return None, so neither an
    # "IS counted" nor an "is NOT counted" arm can pass on it.
    d_d = tempfile.mkdtemp(prefix="some-other-campaign-")
    pr_d = None
    try:
        pr_d = subprocess.Popen([_fake_lean_link(d_d, body="import sys\nsys.exit(0)\n"), "40"], cwd=d_d,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        # ⛔ wait for the exit FIRST: a Python that is still starting up is alive, and is (rightly) seen.
        pr_d.wait(timeout=30)
        out.append((_is_foreign(pr_d, tries=5) is None,
                    "a fixture that EXITS at once reads as dead (None), not as \"not counted\" "
                    "(the multicall-`sleep` image, planted)"))
    finally:
        if pr_d:
            pr_d.kill()
            pr_d.wait()
        _sh.rmtree(d_d, ignore_errors=True)

    # (c) THE POST-KILL CASE THE NAME FALLBACK EXISTS FOR: the process is alive
    # and its worktree DIRECTORY HAS BEEN REMOVED, so nothing structural is left
    # to read. ⚠️ If `lsof` no longer reports a cwd for a process whose directory
    # is gone, this arm has no input and is reported INAPPLICABLE rather than
    # green — an assertion no input reaches is not a second gate.
    # [[feedback-an-implied-assertion-is-not-a-second-gate]]
    d_c = tempfile.mkdtemp(prefix="x86lean-delta-")
    pr_c, reachable = None, False
    try:
        pr_c = _fake_lean_in(d_c)
        time.sleep(0.5)
        _sh.rmtree(d_c, ignore_errors=True)
        for _ in range(15):
            fb = foreign_builds()
            lf = subprocess.run(["lsof", "-a", "-d", "cwd", "-p", str(pr_c.pid)],
                                capture_output=True, text=True, timeout=30)
            if "COMMAND" in lf.stdout and str(pr_c.pid) in lf.stdout:
                reachable = True
                out.append((fb is not None
                            and not any(o["pid"] == pr_c.pid for o in fb),
                            "a process whose worktree DIRECTORY WAS REMOVED is "
                            "still recognised as this seat's (the name fallback's "
                            "only job)"))
                break
            time.sleep(0.2)
        if not reachable:
            print("  ⚠️  INAPPLICABLE: lsof reports no cwd for a process whose "
                  "directory was removed, so the deleted-worktree arm has no "
                  "input on this platform and is NOT counted as passing")
    finally:
        if pr_c:
            pr_c.kill()
            pr_c.wait()
        _sh.rmtree(d_c, ignore_errors=True)

    # ⭐⭐ ARM 3e — THE CONVENTION IS DERIVED FROM THE SOURCE, NOT TYPED HERE.
    # `_own_tree`'s name fallback recognises this repository's scratch space by
    # `TMP_PREFIX`. That is only sound while every producer obeys it, so this
    # reads every temp-DIRECTORY producer in `scripts/` — each CALL in the syntax
    # tree, whatever its spelling (PORT-5; see `scratch_producers`), and each shell
    # `mktemp` — and requires it. A producer with no prefix or a foreign one reds
    # this arm instead of silently becoming another campaign's build.
    # [[feedback-a-declared-list-inherits-its-default]]
    # ⚠️ The planted arms come FIRST: the census below is only as good as a reader
    # that can tell a call from a citation and a suffix from a prefix.
    _plant_rows, _plant_files = scratch_producers(sources={
        "a.py": 'import tempfile\nd = tempfile.mkdtemp()\n',
        "b.py": 'import tempfile\nwith tempfile.TemporaryDirectory() as t:\n    pass\n',
        "c.py": 'import tempfile\nd = tempfile.mkdtemp("x86lean-oops-")\n',
        "d.py": 'import scratch\nd = scratch.mkdtemp("x86lean-ok-")\ne = scratch.mkdtemp()\n',
        "e.py": '"""doc: tempfile.mkdtemp() is how NOT to do it"""\n# tempfile.mkdtemp()\n',
        "f.py": 'import tempfile as _t\nd = _t.mkdtemp(prefix=P)\n'
                'g = __import__("tempfile").TemporaryDirectory(prefix="x86lean-g-")\n',
        "g.py": 'import tempfile\nfd, p = tempfile.mkstemp(suffix=".x")\n',
        "h.py": 'from scratch import mkdtemp\nd = mkdtemp()\n',
    })
    _plant_off, _ = scratch_convention(_plant_rows)
    _off_at = {o.split(" ")[0] for o in _plant_off}
    out.append((_off_at == {"a.py:2", "b.py:2", "c.py:2", "f.py:2"}
                and not any(r["file"] == "e.py" for r in _plant_rows) and _plant_files == 1,
                "arm 3e's reader, planted: a bare `mkdtemp()`, a bare `TemporaryDirectory()`, a "
                "prefix passed in SUFFIX position and a non-literal prefix are offenders; "
                "`scratch.mkdtemp` positional or defaulted, an aliased receiver and "
                "`from scratch import mkdtemp` conform; a docstring/comment is not a call; a "
                "file producer is counted, not checked" + ("" if _off_at == {"a.py:2", "b.py:2",
                "c.py:2", "f.py:2"} else f" — GOT offenders {sorted(_off_at)}")))

    # ⭐ THE PORTED-LITERAL RULE, PLANTED (2026-09-16): a declared literal excuses only ITS FILE,
    # a declared file excuses only ITS literals, and a declared literal that vanished is STALE.
    def _pv_row(f, pfx, ln=1):
        return {"file": f, "line": ln, "callee": "mkdtemp", "prefix": pfx, "why": "literal"}
    # (the impersonation fixtures ride along, or their declarations read stale in the plant)
    _pv_base = [_pv_row("check_commit_trailers.py", None)] + [
        _pv_row(k, lit) for k, (lits, _w) in PORTED_VERBATIM.items() for lit in lits] + [
        _pv_row("fixture.py", k) for k in FOREIGN_FIXTURES]
    _pv_off, _pv_stale = scratch_convention(_pv_base + [
        _pv_row("check_pr_descriptions.py", "pr-gate-selftest-other-", 9),
        _pv_row("a_native_tool.py", "pr-gate-selftest-", 7)])
    _gone = next(lit for k, (lits, _w) in PORTED_VERBATIM.items() for lit in lits if lit is not None)
    _pv_off2, _pv_stale2 = scratch_convention([r for r in _pv_base if r["prefix"] != _gone])
    # a bare mkdtemp in a ported file that DECLARES literals is an offender; in one that declares none, it is excused
    _pv_off3, _ = scratch_convention(_pv_base + [_pv_row("check_pr_descriptions.py", None, 11)])
    _pv_ok = ({o.split(" ")[0] for o in _pv_off} == {"check_pr_descriptions.py:9", "a_native_tool.py:7"}
              and not _pv_stale and not _pv_off2
              and any(s.endswith(":" + _gone) for s in _pv_stale2)
              and {o.split(" ")[0] for o in _pv_off3} == {"check_pr_descriptions.py:11"})
    out.append((_pv_ok,
                "a ported file's declared literals are excused, an UNDECLARED literal in that file "
                "and a declared literal in ANOTHER file are offenders, and a declared literal the "
                "file no longer produces is STALE by name"
                + ("" if _pv_ok else f" — GOT offenders {_pv_off} stale {_pv_stale} / "
                   f"{_pv_off2} {_pv_stale2} / {_pv_off3}")))

    # ⭐ `None` AMONG THE DECLARED LITERALS NAMES THE FILE'S prefix-None ROWS (2026-12-02, PR #227): a bare call,
    # and, as `()` always did, every other route to a None prefix (this arm DRIVES the bare call only; the
    # routes are listed above PORTED_VERBATIM). A file that lists it has those rows excused as well as its literals, a `None` with no such row left is
    # STALE by name, and a file that does not list it still has a bare call refused (R2, planted above and again here).
    _nones = [k for k, (lits, _w) in PORTED_VERBATIM.items() if None in lits]
    _nb_ok, _nb_got = False, "no declaration lists None"
    if _nones:
        _nf = _nones[0]
        _no_none = next(k for k, (lits, _w) in PORTED_VERBATIM.items() if lits and None not in lits)
        _nb_off1, _nb_stale1 = scratch_convention(_pv_base + [_pv_row(_nf, None, 13)])
        _nb_off2, _nb_stale2 = scratch_convention(
            [r for r in _pv_base if not (r["file"] == _nf and r["prefix"] is None)])
        _nb_off3, _ = scratch_convention(_pv_base + [_pv_row(_no_none, None, 14)])
        _nb_ok = (not _nb_off1 and not _nb_stale1 and not _nb_off2
                  and f"{_nf}:None" in _nb_stale2
                  and {o.split(" ")[0] for o in _nb_off3} == {f"{_no_none}:14"})
        _nb_got = f"GOT {_nb_off1} {_nb_stale1} / {_nb_off2} {_nb_stale2} / {_nb_off3}"
    out.append((_nb_ok,
                "a ported file that lists `None` among its declared literals has its prefix-None rows excused "
                "as well as its literals (a bare call is driven here; `()` always excused a non-literal prefix "
                "and an unparseable file too), a `None` with no such row left is STALE by name, and a file that "
                "does not list it still has a bare call refused"
                + ("" if _nb_ok else f" — {_nb_got}")))

    out.append(scratch_arm())
    _hw = [r["file"] for r in scratch_producers()[0] if r["file"].startswith("hwprobe/")]
    out.append((len(_hw) > 9, f"the temporary directories of hwprobe/*.py are asked too, {len(_hw)} calls (line 225)"))

    # ⭐⭐⭐ ARM 3f — QUEUE ITEM 10 ITSELF: an orphan in a WORKTREE, which is what a
    # killed timing job actually leaves, must be reported as MINE. Under the old
    # filter this process was invisible to `repo_orphans` (whose test was cwd ==
    # the repo root, exactly) AND counted as somebody else's build.
    wt_root = tempfile.mkdtemp(prefix="x86lean-delta-")
    wt = os.path.join(wt_root, "base")
    opid, mine_seen, other_seen = None, False, False
    try:
        # ⛔ A REAL worktree, not a bare temp directory: since the name fallback
        # was narrowed to REMOVED directories, an existing scratch dir is
        # correctly NOT this seat's, and an arm built on one would be asserting
        # the old, too-broad rule.
        subprocess.run(["git", "worktree", "add", "--detach", wt, "HEAD"],
                       cwd=root, capture_output=True, text=True, timeout=120)
        r = subprocess.run(["sh", "-c", "sleep 45 >/dev/null 2>&1 & echo $!"],
                           capture_output=True, text=True, cwd=wt, timeout=20)
        opid = int(r.stdout.strip())
        for _ in range(30):
            got = repo_orphans()
            if got is not None and any(o["pid"] == opid for o in got):
                mine_seen = True
                break
            time.sleep(0.2)
        fb = foreign_builds()
        other_seen = fb is not None and any(o["pid"] == opid for o in fb)
    except Exception:
        pass
    finally:
        # ⛔ BY PID, the pid this arm created. Never a name pattern.
        if opid:
            try:
                os.kill(opid, 9)
            except Exception:
                pass
            # ⛔ WAIT FOR IT TO ACTUALLY GO. The next arm asks whether any orphan
            # of mine is alive, and a SIGKILLed process lingers in the table until
            # init reaps it — the first spelling read that lingering pid and the
            # control went red against a correct tool.
            for _ in range(50):
                try:
                    os.kill(opid, 0)
                except OSError:
                    break
                time.sleep(0.1)
        subprocess.run(["git", "worktree", "remove", "--force", wt],
                       cwd=root, capture_output=True, text=True)
        _sh.rmtree(wt_root, ignore_errors=True)
    out.append((mine_seen, "an orphan in a delta-gate WORKTREE is reported as "
                           "MINE (the case a killed timing job leaves behind)"))
    out.append((other_seen is False, "...and the same orphan is NOT also counted "
                                     "as another campaign's build"))

    # ⛔⛔ THE BASELINE, AND WHY THESE ARMS NO LONGER ASSERT AN ABSOLUTE ZERO.
    # Three arms below read `stale_worktrees() == []` and `post_flight() in (0,2)`.
    # Both are claims about THE WHOLE REPOSITORY, and another seat may legitimately
    # hold a worktree here — `evidence` did on 2026-09-09, and three arms went red
    # for a reason that had nothing to do with this code.
    # ⇒ 🔑 **A SELFTEST WHOSE VERDICT DEPENDS ON WHAT ANOTHER SEAT IS DOING IS NOT A
    # SELFTEST OF THIS CODE.** So they measure the DELTA THIS SELFTEST CAUSES against
    # a baseline taken first, which is the quantity they were always about.
    # ⛔ The baseline is NOT filtered to "foreign" checkouts: `stale_worktrees` reports
    # and never removes precisely because it cannot tell a live one from a stranded
    # one, and a selftest may not invent a distinction the tool declines to make.
    # [[feedback-enumerate-is-not-attribute]] [[feedback-a-complete-count-of-a-subset]]
    _wt_paths = lambda: {os.path.realpath(t["path"]) for t in (stale_worktrees() or [])}
    _base_wt = _wt_paths()
    _nbase = len(_base_wt)

    # ⚠️ ARM 3g — the post-flight probe's own HELD-OUT control: with no orphan of
    # mine alive it must return 0 and say so. A checker that reported trouble
    # unconditionally would pass every arm above.
    rc_clean, _pf_lines = post_flight()
    if not _base_wt:
        # ⛔ D227: this arm went red on the CI runner and printed nothing else, so the
        # reading that failed was unrecoverable. A gate that refuses must say what it saw.
        if rc_clean not in (0, 2):
            for _l in _pf_lines:
                print("     " + _l)
        out.append((rc_clean in (0, 2),
                    "the post-flight probe returns 0 (or 2 if it could not look) when "
                    "nothing of mine is left detached — the caller's own pid included, "
                    "since a backgrounded probe is itself ppid 1"))
    else:
        # ⛔ SCOPED, AND IT SAYS SO. The zero control cannot be taken while the
        # repository legitimately holds a checkout this selftest did not make, so the
        # probe is held to the weaker true statement instead of a false strong one.
        out.append((rc_clean == 1,
                    f"the post-flight probe REPORTS the {_nbase} worktree(s) already "
                    f"registered here by something other than this selftest — ⚠️ the "
                    f"ZERO control could not be taken on this box, so this arm is "
                    f"weaker than the one it replaces and is not evidence the probe "
                    f"can return 0"))

    # ⚠️ ARM 3h — THE WORKTREE HALF (D163), CONTROL FIRST AND THEN PLANTED. The
    # arm above is the control: with no extra checkout registered, `stale_worktrees`
    # is empty and the probe is clean. ⛔ Without the plant below that silence has
    # two causes, and "the repo happens to have no worktrees" is the likelier one.
    # [[feedback-a-probe-must-create-its-condition]]
    import shutil as _sh_wt
    out.append((_wt_paths() == _base_wt,
                f"CONTROL — the probe reports exactly the {_nbase} worktree(s) present "
                f"before this selftest ran and no others, so what it says next is about "
                f"the PLANT and not about the repository"))
    _wt = tempfile.mkdtemp(prefix="x86lean-postflight-arm-")
    _wtp = os.path.join(_wt, "wt")
    try:
        subprocess.run(["git", "worktree", "add", "--detach", _wtp, "HEAD"],
                       cwd=root, capture_output=True, text=True, timeout=120)
        out.append((_wt_paths() == _base_wt | {os.path.realpath(_wtp)},
                    "a registered extra worktree IS FOUND and named by path, and it is "
                    "the ONLY thing that appeared — the leaving `kernel_delta` makes "
                    "two of these when it is killed"))
        rc_wt, ln_wt = post_flight()
        out.append((rc_wt == 1 and any("WORKTREE" in l for l in ln_wt),
                    "...and the post-flight VERDICT goes to 1 for it, so a stale "
                    "checkout can no longer ride under `nothing of mine is running "
                    "detached` — which was TRUE while 293 MB sat in five of them"))
    finally:
        subprocess.run(["git", "worktree", "remove", "--force", _wtp],
                       cwd=root, capture_output=True, text=True, timeout=120)
        _sh_wt.rmtree(_wt, ignore_errors=True)
    # ⭐ AND THE OTHER SHAPE, or the report has a branch nothing reaches. A
    # registration whose DIRECTORY is gone is the only case `git worktree prune`
    # alone would clear, and the message above distinguishes it — so it needs an
    # input. The plant above sits under $TMPDIR exactly like the real leak, which
    # is why this second one varies the dimension that plant holds fixed.
    # [[feedback-a-control-can-share-the-blind-spot]]
    # [[feedback-an-implied-assertion-is-not-a-second-gate]]
    _wt2 = tempfile.mkdtemp(prefix="x86lean-postflight-gone-")
    _wtp2 = os.path.join(_wt2, "wt")
    _wtp2_reg = os.path.realpath(_wtp2)                  # re-resolved after the add, below
    try:
        subprocess.run(["git", "worktree", "add", "--detach", _wtp2, "HEAD"],
                       cwd=root, capture_output=True, text=True, timeout=120)
        # The path git REGISTERED, resolved while the directory still exists: on macOS $TMPDIR is /var/folders/…, a
        # symlink to /private/var/…, and git stores the resolved form. Once the directory is gone the link cannot be
        # followed, and `git worktree remove /var/…` fails "is not a working tree" (rc 128, driven 11-14).
        _wtp2_reg = os.path.realpath(_wtp2)
        _sh_wt.rmtree(_wt2, ignore_errors=True)          # the directory, not the registration
        gone = [t for t in (stale_worktrees() or [])
                if os.path.realpath(t["path"]) == os.path.realpath(_wtp2)]
        out.append((len(gone) == 1 and gone[0]["exists"] is False,
                    "a registration whose DIRECTORY IS GONE is found and flagged as "
                    "such — the one case `git worktree prune` alone would clear"))
    finally:
        # ⛔ REMOVE THE PLANT'S OWN REGISTRATION, NEVER `git worktree prune`. A prune clears EVERY registration whose
        # directory is gone, so a stranded worktree another party left here before this run (in the baseline) was
        # deleted by the cleanup and the restore arm below read red: 36/37 at 3c71bb8 and again at d5b46b8 (11-13),
        # the evidence gone with the prune. `remove --force` on a path whose directory is gone drops that one
        # registration and no other (driven on git 2.48.1 with a foreign stranded registration beside it).
        # ⛔ BY THE REGISTERED PATH (`_wtp2_reg`): the unresolved one left the plant registered and redded the restore
        # arm on the planted run of 11-13/14, while the foreign plant beside it survived as intended.
        _rm2 = subprocess.run(["git", "worktree", "remove", "--force", _wtp2_reg], cwd=root,
                              capture_output=True, text=True, timeout=120)
        if _rm2.returncode != 0:
            print(f"     ⚠️ removing the gone-directory plant failed, rc {_rm2.returncode}: {_rm2.stderr.strip()[:300]}")
        _sh_wt.rmtree(_wt2, ignore_errors=True)

    # ⛔ AND THE RESTORE IS ITSELF AN ARM: an arm that leaves its plant behind
    # makes every later run of this selftest report the plant as a finding.
    _wt_end = _wt_paths()
    out.append((_wt_end == _base_wt,
                "...and the plant is REMOVED — the registry is back to the baseline, so "
                "this selftest does not leave the very leak it was written to catch"
                + ("" if _wt_end == _base_wt else
                   f" — ⛔ ADDED {sorted(_wt_end - _base_wt)} · REMOVED {sorted(_base_wt - _wt_end)}")))

    # ⛔ ARM 4 — THE DUPLICATED PARSE HAS NOT DIVERGED.  `threads_ab` carries its
    # own copy of the `type checking` parse (its docstring says "copied from
    # kernel_cost.kernel_ms").  The copy cannot simply be deleted: importing
    # THIS module would run its module-level `os.chdir(root)` and re-read the
    # importer's argv for `--root`.  So the two are held to agreement instead,
    # on the cases that differ between plausible implementations — the `s` vs
    # `ms` unit, the real zero, and the missing block that must NOT read as one.
    # [[feedback-duplicate-born-in-agreement]] [[feedback-two-readings-are-not-two-witnesses]]
    # ⛔ ROW 61b (paper's LOW 2 on #185): `mine` is THIS module's real parse, `parse_type_checking_ms`, not a
    # re-typed copy. Until 61b it was a copy of the OLD rule, so it agreed with threads_ab by construction and the arm
    # could not see the gate move away from both; and no case lacked the `type checking` line with a declaring source.
    _rex = "/- doc -/\nimport X86.Basic\n-- note\nimport X86.Syntax\n"
    _decl = "import X86.Basic\n\ndef foo : Nat := 1\n"
    cases = [
        ("cumulative profiling times\n    type checking 1.5s\n", _decl, 1500.0),
        ("cumulative profiling times\n    type checking 250ms\n", _decl, 250.0),
        ("cumulative profiling times\n    elaboration 3ms\n", _rex, 0.0),     # a real zero: a re-export module
        ("cumulative profiling times\n    elaboration 3ms\n", _decl, None),   # NO READING: a declaring module
        ("lean: something exploded\n", _decl, None),                          # NOT a zero
        ("lean: something exploded\n", _rex, None),   # NOT a zero, even for a re-export source (paper, #187)
        # ⛔ ROW 67 (kent's read of #188's red, job 132693891080): the profiler prints a value that rounds to
        # 1000 ms in C `%g` form, `1e+03ms`. Read as NO READING, it refused a real module by value, not by tree.
        ("cumulative profiling times\n    type checking 1e+03ms\n", _decl, 1000.0),
        ("cumulative profiling times\n    type checking 1.5e+00s\n", _decl, 1500.0),
    ]
    agree = True
    for blob, src, want in cases:
        mine = parse_type_checking_ms(blob, src)
        theirs = _tab.parse_type_checking(blob, src)
        if mine != want or theirs != want:
            agree = False
    out.append((agree, "kernel_cost's and threads_ab's `type checking` parses "
                       "still agree (units, a real zero, a missing block, and a `%g` exponent)"))

    # ⛔ ARM 8 — NO PROFILER-VALUE REGEX WITHOUT AN EXPONENT, ANYWHERE IN scripts/ (row 67). The defect was one
    # pattern copied into SEVEN files, so fixing the three a reader named would leave four; the per-declaration
    # parse (`type checking took …`) is driven too, through the one constant every copy now spells.
    _old = "([\\d.]+)(ms|s)"
    _hits = []
    for _f in sorted(glob.glob(os.path.join(root, "scripts", "*.py"))):
        with open(_f, encoding="utf-8") as _fh:
            for _n, _ln in enumerate(_fh, 1):
                if _old in _ln and "_old = " not in _ln:
                    _hits.append(f"{os.path.basename(_f)}:{_n}")
    _pd = re.match(r'type checking took ' + PROFILER_VALUE, "type checking took 1e+03ms")
    _pd_ok = bool(_pd) and profiler_ms(_pd) == 1000.0
    out.append((not _hits and _pd_ok,
                "every profiler-value regex in scripts/ accepts a `%g` exponent (`1e+03ms` reads 1000.0, "
                f"per-declaration too){'' if not _hits else ' — the old pattern at ' + ', '.join(_hits)}"))

    # ⛔ ARM 8b — EVERY KNOWN PARSER IS DRIVEN, NOT GREPPED (row 68, paper's LOW on #190). ARM 8 matches one
    # literal spelling, so a copy spelled `([0-9.]+)(ms|s)` passed it (paper's M3). This arm feeds each parse
    # the `%g` form and reads the number back; it cannot see a parser it does not name, which ARM 8 still covers
    # for the one spelling the defect had.
    import importlib as _il
    _cum = "cumulative profiling times:\n    type checking 1e+03ms\n"
    _took = "type checking took 1e+03ms"
    _drives = [("kernel_cost (cumulative)", lambda: parse_type_checking_ms(_cum, _decl)),
               ("threads_ab", lambda: _tab.parse_type_checking(_cum, _decl))]
    for _mn in ("ku_constructor_plant", "ku_kind_plants", "ku_module_census"):
        _drives.append((_mn, (lambda _m: lambda: (lambda g: g and float(g.group(1)) *
                                                  (1000 if g.group(2) == "s" else 1))(
            _il.import_module(_m).TC.match(_took)))(_mn)))
    _drives.append(("p2_batch_size", lambda: _il.import_module("p2_batch_size").parse_cumulative_ms(_cum)))
    _bad = []
    for _n, _fn in _drives:
        try:
            if _fn() != 1000.0:
                _bad.append(_n)
        except Exception as _e:
            _bad.append(f"{_n} ({type(_e).__name__})")
    out.append((not _bad, f"each of the {len(_drives)} known profiler parsers, DRIVEN on `1e+03ms`, reads 1000.0"
                + ("" if not _bad else " — not: " + ", ".join(_bad))))

    # ⚠️ ARM 5 — THE LEGACY SENTINEL SURVIVES A FAILED PROBE.  Three analysers
    # format the top-level `load1` with `:.2f`; a `None` there would surface as a
    # crash in a different tool reading the corpus months later.
    try:
        sentinel_ok = (_sentinel(None) == -1.0 and f"{_sentinel(None):.2f}" == "-1.00"
                       and _sentinel(3.5) == 3.5)
    except Exception:
        sentinel_ok = False
    out.append((sentinel_ok, "an unreadable load still formats for the legacy "
                             "`:.2f` readers (-1.0, not None)"))

    # ⭐ D614 — WHAT A READ NEEDS COMPILED FIRST. The expected side is a second reading of the import lines, by line and not by `read_targets`.
    tree, imported = modules(), set()
    for f in tree:
        if mod_name(f) not in ("X86", "Tests"):
            with open(f, encoding="utf-8") as fh:
                imported |= {l.split()[1] for l in fh.read().splitlines() if l.startswith("import ")}
    want = sorted(imported & {mod_name(f) for f in tree})
    out.append((read_targets(tree) == want and "Tests" not in want and len(want) < len(tree) / 2,
                f"a read of the whole tree builds the {len(want)} modules that some module imports, not the {len(tree)} it reads, "
                f"and never the root `Tests` (D614)"))
    out.append((read_targets(["Tests.lean"]) == [] and "Tests.Vectors" in read_targets([CEIL_ARM_SUBJECT]),
                "an import-only root needs nothing built, since it is not read; `Tests/Coverage.lean` needs what it imports (D614)"))
    class _R:
        def __init__(self, rc, stdout="", stderr=""):
            self.returncode, self.stdout, self.stderr = rc, stdout, stderr

    def _drive(reply, **env):
        """`main()` in process with every Lean call answered by `reply(what, args)`: (rc, what it printed, the calls it made)."""
        import io
        ran, real, argv, so = [], lean_route.run, sys.argv, sys.stdout
        kept = {k: os.environ.get(k) for k in env}
        lean_route.run = lambda what, args, **kw: (ran.append((what, list(args))), reply(what, list(args)))[1]
        sys.argv, sys.stdout = ["kernel_cost.py"], io.StringIO()
        os.environ.update(env)
        try:
            try:
                rc = main()
            except SystemExit as e:
                rc = e.code
            return rc, sys.stdout.getvalue(), ran
        finally:
            sys.stdout, lean_route.run, sys.argv = so, real, argv
            for k, v in kept.items():
                if v is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = v

    rc, said, ran = _drive(lambda what, args: _R(1, "stub: did not build"), X86LEAN_ONLY_MODULES=LOAD_ARM_SUBJECT)
    out.append((rc == 2 and ran == [("build", read_targets([LOAD_ARM_SUBJECT]))] and "REFUSED" in said and "stub: did not build" in said,
                "a build that fails REFUSES, rc 2, with its output, before any file is read; its return code was dropped until D614"))

    # ⭐ ROW 335 (D622) — ONE ELABORATION OF A GATED MODULE. `main()` read `Tests/Coverage.lean` three times in every run: its total, its gated
    # declarations, and the growth law's. The stub answers a read with a run whose one message per gated declaration is worth 1,000 ms and whose
    # total is 9,000, so the verdict, the tail and the growth law are all derived from that one answer and can be checked by hand.
    subj = CEIL_ARM_SUBJECT
    gated = sorted(read_ceilings()[1].get(mod_name(subj), {}))
    with open(subj, encoding="utf-8") as fh:
        at = {m.group(1): i for i, l in enumerate(fh, 1) for m in [re.match(r"theorem (\S+)", l)] if m}
    msgs = "\n".join(json.dumps({"pos": {"line": at.get(g, 1)}, "data": f"type checking took {i}.00s"}) for i, g in enumerate(gated, 1))
    rc, said, ran = _drive(lambda what, args: _R(0, msgs, "cumulative profiling times\n\ttype checking 9.00s\n"),
                           X86LEAN_ONLY_MODULES=subj, X86LEAN_FAKE_LOADAVG="1.00")
    reads = [a for w, a in ran if w == "lean"]
    top = f"({gated[-1]}) is {100.0 * len(gated) / 9:.0f}% of the module" if gated else "no gated declaration"
    tail = re.search(r"everything else in the module\)\s+(\d+)", said)
    one_ok = (len(gated) >= 2 and len(reads) == 1 and reads[0][-1] == subj and rc in (1, 4) and "NOT FOUND" not in said and top in said
              and tail is not None and int(tail.group(1)) == 9000 - sum(range(1, len(gated) + 1)) * 1000)
    out.append((one_ok, f"one run reads `{subj}` ONCE: its total, its {len(gated)} gated declarations, its tail and the growth law come from one "
                        f"elaboration (row 335)" + ("" if one_ok else f" — {len(reads)} read(s), rc {rc}")))

    # ⚠️ ARM 6 — A MODULE NAME IS LOGICAL AND CARRIES NO PLATFORM SEPARATOR.
    # `glob` returns `os.sep`-joined paths, so before 2026-09-09 every module on
    # Windows came back as `X86\Basic` and `--decl-modules Tests.Coverage`
    # matched NOTHING. The walk would still have completed and written a corpus.
    # ⛔ THE BACKSLASH CASES ARE THE ARM: the forward-slash ones passed for the
    # whole life of the defect, so a probe built only from them proves nothing.
    bs = chr(92)
    name_ok = (mod_name("X86/Basic.lean") == "X86.Basic"
               and mod_name(f"X86{bs}Basic.lean") == "X86.Basic"
               and mod_name(f"Tests{bs}Coverage.lean") == "Tests.Coverage"
               and mod_name("X86.lean") == "X86")
    out.append((name_ok, "a module name is the same on both platforms — "
                         f"`X86{bs}Basic.lean` and `X86/Basic.lean` both give X86.Basic"))

    # ⛔ ARM 7 — NO READING IS NOT A ZERO (STATUS row 61, paper's finding on #172). A cumulative block with no
    # `type checking` line is 0.0 ONLY for a re-export module; for a module that declares things it is None.
    blk = "cumulative profiling times\n    elaboration 3ms\n"
    rexp = "/-\n# a doc /- nested, with def inside -/ still comment\n-/\nimport X86.Basic\n-- def not_code\nimport X86.Syntax\n"
    decl = "/- header -/\nimport X86.Basic\n\ndef foo : Nat := 1\n"
    parse_ok = (parse_type_checking_ms(blk, rexp) == 0.0
                and parse_type_checking_ms(blk, decl) is None
                and parse_type_checking_ms(blk + "    type checking 1.01s\n", decl) == 1010.0
                and parse_type_checking_ms(blk, "import A\n/- unclosed -/ theorem t : True := trivial\n") is None)
    out.append((parse_ok, "a block with no `type checking` line reads 0.0 for a re-export module and NO READING "
                          "(None) for a declaring one; a nested comment holding `def` does not make code"))
    # ⛔ AND THE POPULATION: on THIS tree the re-export rule must license exactly the modules that legitimately read
    # 0.0 (X86 and Tests at #172's run), so the classifier is checked against the tree, not only against fixtures.
    rex = sorted(mod_name(f) for f in modules() if reexport_only(open(f, encoding="utf-8").read()))
    # A typed list, kept as a TRIPWIRE: a new re-export module reds this arm on purpose. Read the new module first
    # (imports and comments only?), then add it here; never add a module that declares anything.
    out.append((rex == ["Tests", "X86"], f"the re-export modules of this tree are exactly Tests and X86 (read {rex})"
                + ("" if rex == ["Tests", "X86"] else " — a NEW re-export module: read it, and add it to this list only "
                   "if it holds nothing but `import` lines and comments")))
    return out


def selftest_static():
    """(how many, the red ones) of the arms that profile nothing, printed. ⛔ `--selftest-static` asks these alone (row 451, D705): half a minute, and
    they stood only behind 46 minutes of Lean, where 52 of 83 red runs of `kernel-cost-selftest` were red in these arms and in no other."""
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git worktree add`
    arms = conditions_selftest()
    for ok, name in arms:
        print(("  ✔ " if ok else "  ⛔ ") + name)
    return len(arms), [name for ok, name in arms if not ok]


def selftest():
    """⛔ DRIVE THE PER-DECLARATION GATE RED, EACH FAILURE MODE ALONE.

    A ceiling gate is the easiest kind to have and not have: it passes when the
    numbers are fine, and it also passes when it has stopped looking. This one
    has FOUR ways to stop looking and each is planted separately, in the CEILING
    FILE rather than in the model — a probe that edits its subject can leave it
    edited."""
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git init`
    import shutil, tempfile
    saved = open(CEIL_FILE, encoding="utf-8").read()
    probe_dir = tempfile.mkdtemp(prefix="x86lean-ceilprobe-")
    probe_ceil = os.path.join(probe_dir, "kernel_ceilings.txt")
    arms = [
        ("a declaration OVER its ceiling",
         lambda t: re.sub(r"(@decl memDestSweep )\S+", r"\g<1>100", t),
         "OVER"),
        ("the TAIL over its ceiling",
         lambda t: re.sub(r"(@tail )\S+", r"\g<1>100", t), "OVER"),
        # ⛔ the arm that matters most: a gated declaration that is renamed or
        # deleted takes its ceiling with it, and a gate that cannot find its
        # subject must not report a pass.
        ("a gated declaration that is NOT in the profile",
         lambda t: t.replace("@decl vectorCoverage ", "@decl vectorCoverageXX "),
         "NOT FOUND"),
        # ⛔ and the way this design could be used to become ungated: gate a few
        # declarations, omit the tail, and the rest of the module is free.
        ("declarations gated with NO tail ceiling",
         lambda t: re.sub(r"^.*@tail.*$", "", t, flags=re.M), "no @tail"),
    ]
    # ⭐ THE FIFTH ARM CREATES ITS OWN CONDITION.  The refusal branch fires on a
    # machine state, not on a file, so it cannot be planted in the ceiling file
    # like the four above; the load is overridden instead, and the arm requires
    # the word UNMEASURABLE and a non-zero exit.  Without it the branch would be
    # shipped untested on any machine quiet enough to run the selftest.
    load_arms = [("the load OUTSIDE the calibrated band", "9.99", "UNMEASURABLE"),
                 # ⚠️ AND THE HELD-OUT ARM: at a load INSIDE the band the refusal
                 # must NOT fire, or the gate has simply stopped gating.
                 ("the load INSIDE the band (must NOT refuse)", "1.00", None)]
    # ⭐ A SIXTH ARM, ON ITS OWN SEAM: a platform with NO load average at all.
    #    ⛔ It exists because the branch it drives was, for about ten minutes,
    #    written so that an unknown load fell through to `if fail:` — reporting
    #    "FAILED (over ceiling)" when a ceiling was breached and, with none
    #    breached, it would have returned **CLEAN** for a reading whose conditions
    #    are unknown. That is the exact defect the branch was added to fix,
    #    reintroduced one line below it, and only DRIVING it showed that.
    noload_arms = [("a platform with NO load average is UNMEASURABLE, not CLEAN",
                    "UNMEASURABLE")]
    bad = []
    try:
        for name, mutate, expect in arms:
            # ⛔ THE MUTATION GOES TO A TEMP FILE AND THE CHILD IS POINTED AT IT.
            # Nothing under the repository is written; see D75 and the note on
            # CEIL_FILE for the commit that paid for this line.
            open(probe_ceil, "w", encoding="utf-8").write(mutate(saved))
            r = subprocess.run([sys.executable, os.path.abspath(__file__)],
                               capture_output=True, text=True,
                               env=dict(os.environ, X86LEAN_CEIL_FILE=probe_ceil,
                                        X86LEAN_ONLY_MODULES=CEIL_ARM_SUBJECT))
            out = r.stdout + r.stderr
            ok = r.returncode != 0 and expect in out
            print(("  ✔ " if ok else "  ⛔ ") + name +
                  ("" if ok else f"   (rc={r.returncode}, expected {expect!r})"))
            if not ok:
                bad.append(name)
        for name, fake, expect in load_arms:
            r = subprocess.run([sys.executable, os.path.abspath(__file__)],
                               capture_output=True, text=True,
                               env=dict(os.environ, X86LEAN_FAKE_LOADAVG=fake,
                                        X86LEAN_ONLY_MODULES=LOAD_ARM_SUBJECT))
            out = r.stdout + r.stderr
            if expect is None:
                ok = "UNMEASURABLE" not in out
            else:
                ok = r.returncode != 0 and expect in out
            print(("  ✔ " if ok else "  ⛔ ") + name +
                  ("" if ok else f"   (rc={r.returncode}, expected {expect!r})"))
            if not ok:
                bad.append(name)
        for name, expect in noload_arms:
            env = dict(os.environ, X86LEAN_NO_LOADAVG="1", X86LEAN_ONLY_MODULES=LOAD_ARM_SUBJECT)
            env.pop("X86LEAN_FAKE_LOADAVG", None)   # the fake would SUPPLY a load
            r = subprocess.run([sys.executable, os.path.abspath(__file__)],
                               capture_output=True, text=True, env=env)
            out = r.stdout + r.stderr
            # ⛔ rc 3 SPECIFICALLY, not merely non-zero: rc 1 is "over ceiling",
            # and the whole point is that an unknown-conditions run must NOT be
            # reported as a verdict about the commit.
            ok = r.returncode == 3 and expect in out and "no load average" in out
            print(("  ✔ " if ok else "  ⛔ ") + name +
                  ("" if ok else f"   (rc={r.returncode}, wanted 3 + {expect!r})"))
            if not ok:
                bad.append(name)
    finally:
        shutil.rmtree(probe_dir, ignore_errors=True)
    # ⭐ THE POSITIVE CONTROL: four reds prove the gate can fail; only this proves
    # it can pass.
    #
    # ⚖️⚖️ D227 (2026-09-13): IT NOW PASSES AGAINST A GENEROUS PROBE FILE, NOT THE SHIPPED
    # CEILINGS. It used to run the real tree against `kernel_ceilings.txt` itself, and
    # D123 §7 retired that file as a gate on 09/04 (the gate is `kernel_delta.py`): at a
    # measurable load on the development box the tree is over three of its lines
    # (X86.Syntax 254/200, vectorCoverage 1920/1760, the Coverage residue 15060/12420),
    # so this arm was RED wherever it could measure and green only as UNMEASURABLE. It
    # was also the one arm a runner could not pass (1.7x-3.1x slower, ci.yml's table).
    # ⇒ The question it exists for is "can this gate reach CLEAN on the real tree", and
    # that needs a ceiling the tree meets, not the retired numbers. `generous_ceilings`
    # writes every line at 100x its largest value with the machine pins removed, so the
    # same real profile must read CLEAN on any machine this repository runs on — and the
    # four arms above, over the SAME parser, still prove it can fail.
    # ⚠️ The shipped file is still read, byte-compared and left untouched: it is the
    # regression guard if the seam is ever removed (D75).
    # ⛔⛔ THIS CONTROL WAS WRITTEN ONCE WITH `X86LEAN_FAKE_LOADAVG="1.00"` AND
    # THAT WAS A DEFECT, CAUGHT BY ITS OWN FAILURE.  Forcing the load suppresses
    # the VERDICT but not the CONDITION, so it runs at the REAL load and admits:
    #     rc 0  CLEAN                                 → the control did its job
    #     rc 3  UNMEASURABLE at this load             → it could not, and SAYS SO
    #     rc 1  over a 100x ceiling, or unregistered  → FAIL
    ctl_dir = tempfile.mkdtemp(prefix="x86lean-ceilprobe-")
    ctl_ceil = os.path.join(ctl_dir, "kernel_ceilings.txt")
    try:
        open(ctl_ceil, "w", encoding="utf-8").write(generous_ceilings(saved))
        ctl_env = dict(os.environ, X86LEAN_CEIL_FILE=ctl_ceil)
        ctl_env.pop("X86LEAN_ONLY_MODULES", None)   # D505: the control is the WHOLE tree, whatever the caller set
        r = subprocess.run([sys.executable, os.path.abspath(__file__)],
                           capture_output=True, text=True, env=ctl_env)
        # ⛔ D505: THE SEAM CANNOT PASS. The same generous ceilings over one small file, at a load inside the band:
        # everything that would make a whole-tree run CLEAN is present, so only the seam's own rule stands between
        # this run and rc 0. It must read PROBE, rc 4.
        rs = subprocess.run([sys.executable, os.path.abspath(__file__)], capture_output=True, text=True,
                            env=dict(os.environ, X86LEAN_CEIL_FILE=ctl_ceil, X86LEAN_FAKE_LOADAVG="1.00",
                                     X86LEAN_ONLY_MODULES=LOAD_ARM_SUBJECT))
    finally:
        shutil.rmtree(ctl_dir, ignore_errors=True)
    outs = rs.stdout + rs.stderr
    sok = rs.returncode == 4 and "kernel-cost gate: PROBE" in outs and "kernel-cost gate: CLEAN" not in outs
    print(("  ✔ " if sok else "  ⛔ ") + "a run restricted by X86LEAN_ONLY_MODULES that would be CLEAN reads PROBE, rc 4, "
          "never 0 (D505)" + ("" if sok else f"   (rc={rs.returncode})"))
    if not sok:
        bad.append("seam cannot pass")
    out0 = r.stdout + r.stderr
    untouched = open(CEIL_FILE, encoding="utf-8").read() == saved
    unmeas = r.returncode == 3 and "UNMEASURABLE" in out0
    clean = r.returncode == 0 and "kernel-cost gate: CLEAN" in out0
    ok = untouched and (clean or unmeas)
    print(("  ✔ " if ok else "  ⛔ ") +
          "control: the real tree reaches CLEAN against a 100x probe of the ceilings, "
          "and the shipped file is UNTOUCHED" +
          ("  ⚠️ UNMEASURABLE at this load — the control PASSED WITHOUT CHECKING; "
           "the only thing it verified today is that the gate refused rather than "
           "guessed" if unmeas else ""))
    # ⛔⛔ AND WHEN IT FAILS, PRINT WHY.  This arm used to DISCARD `r.stdout`, so a
    # CI log said only "a control failed" and never named the declaration that
    # was over its ceiling — the reading a developer actually needs, and the one
    # that cannot be recovered from a remote runner afterwards (D94).
    # ⇒ 🔑 A GATE THAT REFUSES MUST SAY WHAT IT SAW.
    if not ok:
        if not untouched:
            print("     (the SHIPPED ceiling file was MODIFIED during the selftest)")
        print("     ── the failing run's own output ──")
        for line in out0.splitlines():
            print("     " + line)
        bad.append("control")
    # ⭐ the conditions/CPU/orphan arms (items 4d, 7, 8) — cheap and in-process
    n_cond, bad_cond = selftest_static()
    bad += bad_cond
    n = len(arms) + len(load_arms) + len(noload_arms) + 2 + n_cond   # D505: the no-load arm was never counted
    if bad:
        print(f"kernel-cost selftest: FAIL ({len(bad)} of {n} arms)")
        return 1
    print(f"kernel-cost selftest: PASS ({n} arms — every way this gate "
          f"could stop looking, driven separately, plus the control)")
    return 0


def main():
    if "--selftest" in sys.argv:
        return selftest()
    if "--selftest-static" in sys.argv:
        n, bad = selftest_static()
        print(f"kernel-cost selftest, the arms that profile nothing: " + (f"FAIL ({len(bad)} of {n} arms)" if bad else f"PASS ({n} arms; NOT RUN: those that profile a module, --selftest)"))
        return 1 if bad else 0
    if "--post-flight" in sys.argv:
        rc, lines = post_flight()
        print("\n".join(lines))
        return rc
    if "--emit-json" in sys.argv:
        return emit_json()
    register = "--register" in sys.argv
    try:
        only = only_modules()
    except ValueError as e:
        print(f"⛔ {e}. REFUSED.")
        return 2
    if only is not None:
        print(f"⚠️ MODULES RESTRICTED by X86LEAN_ONLY_MODULES to {len(only)} of {len(modules())} file(s): {', '.join(only)}"
              f" — this run is a PROBE, its verdict covers only those, and it cannot exit 0 (D505).")
        if register:
            print("⛔ --register under X86LEAN_ONLY_MODULES would rewrite the WHOLE ceiling file from a subset. REFUSED.")
            return 2
    # D614: what the files to be read import, not the whole tree; each file is compiled by its own read (`read_targets`).
    files = only if only is not None else modules()
    targets = read_targets(files)
    if targets:
        b = lean_route.run("build", targets)
        if b.returncode != 0:
            # ⛔ This return code was dropped until D614: a tree that did not build was found at the first file that needed it, or not at all.
            print(f"⛔ `lake build` of what these files import failed, so every reading would be about a tree that does not compile. "
                  f"REFUSED.\n{b.stdout[-3000:]}\n{b.stderr[-3000:]}")
            return 2
    ceil, decl_ceils, tail_ceils = read_ceilings()
    nrows = roster_size()
    nvecs = vector_count()
    rows, total, fail = [], 0.0, False
    # ⭐ Row 335 (D622): a gated module is elaborated ONCE, as `--emit-json` has done since D550. Its total, its declarations and the growth law
    # below come from this one run; until then each was a run of its own, three of the longest module in the tree, in every run of this gate.
    decl_rows = {}                       # module -> [(line, name, ms)], largest first

    def decls_of(f):
        n = mod_name(f)
        if n not in decl_rows:           # a module with no gated declaration of its own: read when asked for, and once
            decl_rows[n] = per_declaration(f)
        return decl_rows[n]

    for f in files:
        n = mod_name(f)
        if import_only_file(f):
            ms = 0.0                     # an import-only root type-checks nothing, and reading it needs the whole tree
        else:
            r = read_or_refuse(f, decls=n in decl_ceils)
            ms = r["ms"]
            if n in decl_ceils:
                decl_rows[n] = r["decl_rows"]
        total += ms
        rows.append((n, ms))
    if register:
        # ⛔⛔ --register REWRITES THE WHOLE FILE FROM TODAY'S MEASUREMENTS, and it
        # writes exactly one plain `<module> <ms>` line per module. Anything the
        # registry carries that this loop cannot reproduce is DESTROYED: `@decl`
        # and `@tail` ceilings (pre-existing, which is why the delta gate's own
        # refusal says "DO NOT RUN `kernel_cost.py --register` TO CLEAR THIS"),
        # and now `@on` machine columns.
        # ⚠️ THE `@on` SAFETY USED TO BE ACCIDENTAL: this tool could not PARSE a
        # machine column, so it exited 2 before reaching the writer. Teaching the
        # parser the column above removed that accident, so the refusal is made
        # EXPLICIT here — otherwise the parse fix would convert a loud failure
        # into silent data loss, which is strictly worse than the bug it repairs.
        # ⇒ 🔑 A FIX THAT REMOVES AN ACCIDENTAL SAFEGUARD OWES AN EXPLICIT ONE.
        unwritable = unwritable_entries(CEIL_FILE)
        if unwritable:
            print("⛔ --register REFUSES: it rewrites this file from today's "
                  "measurements and can only write plain `<module> <ms>` and "
                  "`@perRow` lines, so it would DELETE the following:")
            for _u in unwritable:
                print(f"     {_u}")
            print("   Edit the line you mean by hand. Re-deriving every ceiling "
                  "from one box to change a few is how a registry gets loosened "
                  "wholesale, and the machine columns cannot be re-derived at "
                  "all — a reading taken here says nothing about another box.")
            sys.exit(2)
        with open(CEIL_FILE, "w", encoding="utf-8") as fh:
            fh.write("# Registered KERNEL (type-checking) ceilings, milliseconds.\n")
            fh.write("# Generated by scripts/kernel_cost.py --register on the P0 baseline.\n")
            fh.write(f"# Ceiling = max(measured x {HEADROOM}, {FLOOR_MS}ms): below the floor,\n")
            fh.write("# timing noise dominates and a ratio would fail on a loaded machine.\n")
            for n, ms in rows:
                prev = ceil.get(n)
                if prev and prev[0] == "perRow":
                    fh.write(f"{n} {PER_ROW_TAG} "
                             f"{max(ms * HEADROOM / nrows, FLOOR_MS / nrows):.1f}\n")
                else:
                    fh.write(f"{n} {max(ms * HEADROOM, FLOOR_MS):.0f}\n")
        print(f"registered {len(rows)} ceilings → {CEIL_FILE}")
        ceil, decl_ceils, tail_ceils = read_ceilings()

    # ⭐⭐⭐ P2 BATCH 14 (D111) — THE BAND THIS TOOL'S OWN EFFECT MEASUREMENT
    # COVERS, AND THE VERDICT IT IS ALLOWED TO REACH OUTSIDE IT.
    #
    # The note printed below is a real measurement and it is a measurement AT
    # FOUR LOADS: 2.20, 3.42, 3.88, 4.08.  It says nothing whatever about load
    # 7.9, and this gate spent batch 14 asserting a 740 ms overrun and a
    # +1,490 ms regression at loads of 6.5-7.9 — of which the regression was
    # ~0 and the overrun belonged to the PARENT COMMIT.  Measured, by
    # alternating the two trees in one session:
    #
    #     parent 144e9a3   12,970 · 13,030 · 13,060   (loads 5.2 · 6.7 · 7.3)
    #     + batch 14       13,040 · 13,160 · 13,680   (loads 6.6 · 6.5 · 7.9)
    #     the same parent, measured earlier the same day        11,670
    #
    # ⇒ 🔑 A CEILING WHOSE MARGIN IS UNDER THE MACHINE'S OWN SPREAD REPORTS THE
    # MACHINE, NOT THE CODE.  The margin was 6.4%; the across-session shift at
    # ONE commit is 11%.
    #
    # ⛔ SO THE CEILING IS NOT RAISED — deriving a gate's new allowance from the
    # thing it checks is how a gate stops being one.  What changes is the VERDICT
    # this tool is entitled to reach: outside the calibrated band it reports
    # UNMEASURABLE and names the load it saw, instead of naming a commit.  It
    # still exits NON-ZERO; a refusal is not a pass, and the per-declaration
    # `OVER ⛔` markers below are printed unchanged so the readings are visible.
    #
    # ⚠️ THE HONEST COST, STATED: on a machine that is never this quiet, this gate
    # is now SILENT.  That is worse than a gate that works and better than one
    # that lies.  The repair is to gate the DELTA between two trees measured in
    # ONE session — the instrument the table above was produced by hand — and it
    # is a batch with its own red probes, not a tack-on.
    CALIBRATED_LOAD = (0.0, 4.1)
    faked = os.environ.get("X86LEAN_FAKE_LOADAVG")
    # ⚠️ A SECOND TEST SEAM, SAME DOCTRINE AS THE ONE BELOW: it can only make the
    # verdict STRICTER (UNMEASURABLE), never turn a red into a pass, and it prints
    # itself. It exists because the no-load-average branch fires on a PLATFORM,
    # which this machine cannot become — so without it the branch is shipped
    # tested-once-by-hand, which is what it was for about ten minutes.
    if os.environ.get("X86LEAN_NO_LOADAVG"):
        print("⚠️ LOAD AVERAGE SUPPRESSED by X86LEAN_NO_LOADAVG — this run is a PROBE "
              "of the unknown-conditions branch and its figures are not a measurement.")
        la1, la5, load_known = -1.0, -1.0, False
    else:
        try:
            la1, la5, _ = os.getloadavg()
            load_known = True
        except (AttributeError, OSError):
            # ⛔ AttributeError too, not just OSError: on Windows `os.getloadavg`
            # does not EXIST, so the original clause did not catch the case the
            # second machine actually produces.
            la1, la5 = -1.0, -1.0
            load_known = False
    if faked is not None:
        # ⚠️ A TEST SEAM THAT ANNOUNCES ITSELF.  `--selftest` needs to CREATE the
        # high-load condition rather than wait for one, so it can drive the
        # refusal red like every other arm.  The override is printed on every run
        # that uses it, so a measurement taken under it can never be quoted as a
        # clean one — and it can only make the verdict STRICTER (UNMEASURABLE),
        # never turn a red into a pass, so it is not an escape hatch.
        la1 = float(faked)
        print(f"⚠️ LOAD AVERAGE OVERRIDDEN by X86LEAN_FAKE_LOADAVG={faked} — this "
              f"run is a PROBE and its figures are not a measurement of anything.")
    if faked is not None:
        load_known = True          # the override SUPPLIES a load, and announces itself
    load = "unavailable" if not load_known else f"{la1:.2f} (1 min) / {la5:.2f} (5 min)"
    # ⛔⛔ AN UNKNOWN LOAD IS UNMEASURABLE, NOT MEASURABLE. This line read
    # `unmeasurable = la1 > CALIBRATED_LOAD[1]` alone, and with the -1.0 sentinel
    # that made a platform with NO load average come out as `False` -- i.e. FINE.
    # ⇒ 🔑 THE ABSENCE OF A CONDITION WOULD HAVE READ AS THE MOST FAVOURABLE
    #   POSSIBLE VALUE OF IT, in a gate whose whole purpose is to refuse readings
    #   taken under conditions it cannot vouch for. This function's own docstring
    #   two hundred lines up already says it: "the conditions a reading must be
    #   quoted with. `None` never a default."
    unmeasurable = (not load_known) or la1 > CALIBRATED_LOAD[1]
    # ⚠️ WHAT THIS LINE SAYS IS MEASURED, NOT INHERITED.  A first version quoted
    # scripts/kernel_ceilings.txt's "~15% high under load" — and batch 17 then
    # measured it: ordinary background load moves `Tests.Coverage` by NOTHING
    # (31 200 / 31 200 / 31 000 / 31 300 ms at one-minute loads of 2.20 / 4.08 / 3.42 / 3.88),
    # while CONTENTION WITH THE 56-ARM SELFTEST — a CPU-saturating Lean-and-ACL2
    # mix — moved it 4%-8% (32 500 and 33 600).  So the rule is not "load", it is
    # "contention for the same resource", and printing the inherited figure would
    # have been this repository's own D47 in the line added to prevent it.
    print(f"⚠️ LOAD AVERAGE DURING THIS MEASUREMENT: {load}. Measured effect on "
          f"Tests.Coverage: ordinary background load, none (four runs within "
          f"1% at loads 2.2-4.1); contention with the full selftest, 4%-8%. "
          f"A figure quoted without this line cannot be compared with another.")
    print(f"coverage-table rows (kernel-pinned rosterSize): {nrows}")
    print(f"{'MODULE':<24}{'KERNEL(ms)':>12}{'CEILING(ms)':>13}   VERDICT")
    for n, ms in rows:
        e = ceil.get(n)
        if e is None and n in decl_ceils:
            # ⚠️ NOT unregistered: gated PER DECLARATION below, which is a
            # stronger statement than a module total and is why the module total
            # has no ceiling of its own. The tail ceiling covers the remainder,
            # and the block below REFUSES if a module gates declarations without
            # one — so this branch cannot become a way to be ungated.
            v, cs = "gated per declaration ↓", "-"
        elif e is None:
            v, fail = "UNREGISTERED ⛔", True
            cs = "-"
        else:
            kind, val = e
            c = val * nrows if kind == "perRow" else val
            if ms > c:
                v, fail = "OVER CEILING ⛔", True
            else:
                v = "ok" if kind == "abs" else f"ok ({val:.1f}/row x {nrows})"
            cs = f"{c:.0f}"
        print(f"{n:<24}{ms:>12.1f}{cs:>13}   {v}")
    # ⭐⭐ THE PER-DECLARATION GATE.  No denominator anywhere in it.
    for mod, want in sorted(decl_ceils.items()):
        if only is not None and not any(mod_name(x) == mod for x in only):
            print(f"--- {mod}: per-declaration ceilings NOT READ (outside X86LEAN_ONLY_MODULES; a PROBE)")
            continue
        f = [x for x in modules() if mod_name(x) == mod]
        if not f:
            print(f"⛔ {mod} has per-declaration ceilings but no source file.")
            fail = True
            continue
        got = {name: ms for _l, name, ms in decls_of(f[0])}
        total = dict(rows).get(mod)
        print(f"--- {mod}: per-declaration ceilings (ABSOLUTE ms, no denominator)")
        named = 0.0
        for name, c in sorted(want.items(), key=lambda kv: -kv[1]):
            ms = got.get(name)
            if ms is None:
                # ⛔ A MISSING READING IS NOT A ZERO.  A renamed or deleted
                # declaration takes its ceiling with it, and this gate must not
                # go quiet when its subject leaves.
                print(f"  ⛔ {name:44s} NOT FOUND in the profile — renamed, "
                      f"deleted, or now below the profiler threshold")
                fail = True
                continue
            named += ms
            v = "OVER ⛔" if ms > c else "ok"
            if ms > c:
                fail = True
            print(f"  {name:44s}{ms:>9.0f}{c:>9.0f}   {v}")
        tc = tail_ceils.get(mod)
        if tc is not None and total is not None:
            tail = total - named
            v = "OVER ⛔" if tail > tc else "ok"
            if tail > tc:
                fail = True
            print(f"  {'(everything else in the module)':44s}{tail:>9.0f}"
                  f"{tc:>9.0f}   {v}")
        elif tc is None:
            print(f"  ⛔ {mod} gates declarations but has no {TAIL_TAG} ceiling, "
                  f"so the rest of the module is ungated.")
            fail = True

    print("---")
    cov = dict(rows).get("Tests.Coverage")
    if cov:
        thms, vecs = coverage_growth_denominator()
        if thms and vecs:
            print(f"Tests.Coverage growth law (REPORTED, not gated): {cov:.0f}ms "
                  f"= {cov/nrows:.1f} ms/row over {nrows} rows, "
                  f"{cov/nvecs:.2f} ms/vector over {nvecs} kernel-pinned vectors "
                  f"({thms} assertions)")
            # ⛔ THIS SENTENCE USED TO NAME `memDestSweep` AS "~half the module"
            # AS A LITERAL, and P2 batch 11 took it from 18 500 to 4 400 ms —
            # 23% — while the sentence went on saying half.  A gate's own OUTPUT
            # is prose too, and prose in a tool nobody re-reads is exactly the
            # ungated claim this repository keeps paying for (D65, D94, D102).
            # ⇒ The share and the name are DERIVED from the profile now, so the
            # warning cannot describe a distribution the tool is not seeing.
            decls = decls_of("Tests/Coverage.lean")
            top_ms, top_name = (decls[0][2], decls[0][1]) if decls else (0.0, "?")
            print(f"  ⚠️  NEITHER unit is flat: the largest single declaration "
                  f"({top_name}) is {100.0*top_ms/cov:.0f}% of the module on its "
                  f"own. See D62, D63 and D103 and the per-declaration table "
                  f"below; do not gate on a whole-module density.")
            for line, name, ms in decls[:8]:
                print(f"    {ms:9.0f} ms  {name}  (Tests/Coverage.lean:{line})")
    print(f"total kernel time across the development: {total:.1f}ms")
    # ⛔ THE REFUSAL COMES FIRST, because at a load outside the calibrated band
    # this tool cannot tell a regression from an afternoon — and a red that names
    # the wrong culprit is worse than no red, since it trains a reader to
    # discount the next one.
    if unmeasurable and not load_known:
        print("⛔ kernel-cost gate UNMEASURABLE — this platform has no load average, "
              "so the CONDITIONS of the reading are unknown. The readings above are "
              "printed and are NOT a verdict: a gate that refuses readings taken "
              "under conditions it cannot vouch for cannot make an exception for "
              "conditions it cannot SEE. Gate the DELTA between two trees measured "
              "in one session instead (D111).")
        # ⛔⛔ `return 3` — THE SAME EXIT CODE AS THE OTHER UNMEASURABLE BRANCH, and
        # it is here because I left it out on the first write. Without it this
        # branch FELL THROUGH to `if fail:` — so an unknown-conditions run reported
        # rc 1 "FAILED (over ceiling)" when a ceiling was breached, and, worse,
        # would have returned 0 "CLEAN" when none was. ⇒ 🔑 **I REINTRODUCED, ONE
        # LINE BELOW, THE EXACT DEFECT THIS BRANCH WAS ADDED TO FIX**: an absent
        # condition resolving to the most favourable available verdict. Caught by
        # driving the branch instead of reading it.
        return 3
    elif unmeasurable:
        print(f"⛔ kernel-cost gate UNMEASURABLE — one-minute load was {la1:.2f}, "
              f"outside the band this tool's own effect measurement covers "
              f"(loads {CALIBRATED_LOAD[0]:.1f}-{CALIBRATED_LOAD[1]:.1f}). The "
              f"readings above are printed and are NOT a verdict about this "
              f"commit: at load 6.5-7.9 the unchanged parent of P2 batch 14 read "
              f"550ms over this same ceiling. Re-run on a quiet machine, or gate "
              f"the DELTA between two trees measured in one session (D111).")
        return 3
    if fail:
        print("⛔ kernel-cost gate FAILED (over ceiling, or unregistered).")
        return 1
    if only is not None:
        print(f"kernel-cost gate: PROBE — nothing over a ceiling in the {len(only)} restricted file(s), and that is NOT a "
              f"verdict on the tree (X86LEAN_ONLY_MODULES; rc 4, never 0).")
        return 4
    print("kernel-cost gate: CLEAN")
    return 0


# ⛔⛔ THE GUARD IS LOAD-BEARING (D151).  Without it, `import kernel_cost` RAN THE
# WHOLE GATE — a two-minute profiling pass and a `sys.exit` — so the module could
# not be imported by its own selftest, by a probe, or by any future tool.  I hit
# this while writing the arms below and the symptom was a probe that appeared to
# hang: it was profiling the development.  `kernel_delta.py` was given the same
# guard by D148 for the same reason, which is the tell — the defect was already
# named once in this repository and its sibling was never swept for.
# [[feedback-naming-a-defect-is-not-finding-its-siblings]]
if __name__ == "__main__":
    sys.exit(main())
