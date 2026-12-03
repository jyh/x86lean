#!/usr/bin/env python3
"""THE ONE DOOR: every Lean ELABORATION this repository starts goes through here (desk MB).

⛔⛔ THE FLEET RULE, ratified 2026-08-06 after TWO OOM INCIDENTS IN ONE MORNING: a single
elaboration on a heavy file reaches 6-9 GB, and five seats at default parallelism exhausted
64 GB plus 8 GB of swap on the box this repository shares. Every `lake build` and every
`lake env lean FILE` on a shared seat goes through `../saltbuild.sh`, which takes the fleet's
one-heavy-job lock, caps `LEAN_NUM_THREADS` at 4, passes `-M 24000`, and appends a line to the
fleet audit log. Until 2026-09-14 x86lean's CLAUDE.md did not carry that rule and 19 call
sites in 14 scripts called `lake` directly (math's sibling sweep, 09/13, found it; the count is
`check_lean_route.py`'s red-first run, which found more than the three sites the desk row named).

⚖️ A CONDITIONAL, NOT A SUBSTITUTION — salt PR #128's shape. `saltbuild.sh` lives OUTSIDE this
tree, so it does not travel with a clone and a CI runner has none. There the bare call is
REQUIRED, and it is also harmless: a runner is a private box with one job. The route is chosen
from THIS FILE'S checkout (`<root>/../saltbuild.sh`), never from the working directory, so a
profiler pointed at a detached worktree in a scratch directory still takes the lock.
EITHER WAY THE ROUTE IS PRINTED (to stderr, so no parsed stdout moves): a gate that silently
picks one of two paths reports the same green for both.

⚠️ WHAT THE WRAPPER ROUTE CHANGES FOR A MEASUREMENT, declared rather than discovered:
  * `LEAN_NUM_THREADS=4` instead of the machine default. D150 measured `--threads 1` moving the
    gated `type checking` level to 0.76x; 4 threads sits between. Every delta tool compares two
    trees under the SAME route, and A′'s yukon ceilings carry a x3 margin, so neither can red
    on this — but a reading taken before 2026-09-14 and one taken after are different
    conditions, and a caller that records conditions records `route()` with them.
  * a child's WALL time now includes any wait for the fleet lock, and its child CPU includes
    the wrapper's own shell (`git status`, `shasum`: tens of ms). No gate reads either.
  * the profiler's own numbers, and ku, are unaffected by the lock by construction.

⚠️ WHAT IS NOT ROUTED, BECAUSE IT IS NOT AN ELABORATION (measured 2026-09-14, /usr/bin/time -l):
  `lake env .lake/build/bin/<binary> …` runs compiled code — x86lean-axioms peaked at 0.35 GB,
  x86lean-diff `emit` at 1.19 GB, against 6-9 GB for the elaborations the rule exists for — and
  `lake env lean --version` elaborates nothing. `check_lean_route.py` prints both classes as
  EXEMPT rather than ignoring them, so the exemption is visible where the gate runs.

THE WRAPPER'S STDOUT GRAMMAR, which `unwrap` reads and REFUSES when it does not hold:
    (saltqueue:… | saltbuild:…)*          before Lean starts; after a `saltqueue: still queued`
                                           line, indented census rows until the next prefixed line
    [Lake's prebuild stdout, through       only after `saltbuild: audit: building the imports first:`
     `Build completed successfully …`]     (a .lean audit); CUT, onto the result's `.prebuild` (D450 §8 (b))
    <Lean's own stdout, byte for byte>
    saltbuild EXIT=<rc>                   last line, and <rc> is the process's exit status
  Exit 75/76 means THE WRAPPER NEVER STARTED LEAN (lock-wait abort / refused configuration):
  that is not a failure of the tree, and it is reported as its own refusal.

USAGE
    import lean_route
    r = lean_route.run("build", ["X86", "Tests"], cwd=wt)         # lake build X86 Tests
    r = lean_route.run("lean", [f, "-D", "profiler=true"])         # lake env lean f -D …
    # r is a CompletedProcess: text stdout (wrapper lines removed), stderr, returncode
  from a shell script:
    python3 scripts/lean_route.py build X86 x86lean-axioms
    python3 scripts/lean_route.py lean "$FILE" -D profiler=true
    python3 scripts/lean_route.py --route          # print the route this checkout takes
    python3 scripts/lean_route.py --selftest
"""
import os
import re
import stat
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

NEVER_STARTED = (75, 76)
_PREFIXES = ("saltqueue:", "saltbuild:")
_CENSUS_OPENER = "saltqueue: still queued"
_TRAILER = re.compile(r"^saltbuild EXIT=(\d+)\b")
# the audit arm's prebuild (desk AHM), read by `unwrap_parts`: the wrapper's two lines and Lake's terminal one
_AUDIT_OPENER = "saltbuild: audit: building the imports first:"
_PREBUILD_FAILED = "saltbuild: ⛔ the imports did NOT build"
_LAKE_OK = re.compile(r"^Build completed successfully\b")


class RouteRefused(SystemExit):
    """The wrapper did something this module cannot read, or never started Lean.

    ⛔ A SystemExit WITH CODE 2, NOT A PLAIN EXCEPTION. Uncaught, a plain exception exits 1 — and
    rc 1 is `ku_delta`'s and `kernel_delta`'s code for YOUR CHANGE FAILED. A route that could not be
    read is a structural refusal, which is rc 2 in every gate here, and it says why on stderr.
    """
    loud = True

    def __init__(self, msg):
        super().__init__(2)
        self.msg = msg
        if RouteRefused.loud:
            print(f"⛔ lean_route REFUSED (rc 2, never a verdict about the tree): {msg}",
                  file=sys.stderr, flush=True)

    def __str__(self):
        return self.msg


def wrapper_path(root=ROOT):
    return os.path.normpath(os.path.join(root, os.pardir, "saltbuild.sh"))


def lake_path():
    p = os.path.expanduser("~/.elan/bin/lake")
    return p if os.path.exists(p) else "lake"


def route(root=ROOT):
    """('wrapper', path) when `<root>/../saltbuild.sh` is executable, else ('bare', lake)."""
    w = wrapper_path(root)
    if os.path.isfile(w) and os.access(w, os.X_OK):
        return "wrapper", w
    return "bare", lake_path()


def describe(how, exe):
    if how == "wrapper":
        return (f"lean-route: via {exe} (fleet lock · LEAN_NUM_THREADS=4 · -M 24000 · audit log)")
    return (f"lean-route: via bare {exe} (no ../saltbuild.sh beside this checkout — "
            f"expected on a CI runner, a defect on a shared seat)")


def argv(kind, args, root=ROOT):
    """The command for one elaboration, and the route it takes."""
    how, exe = route(root)
    args = list(args)
    if kind == "build":
        if args and args[0].endswith(".lean"):
            # the wrapper reads a leading `.lean` as an AUDIT, not a build target
            raise RouteRefused(f"build target {args[0]!r} looks like a file; use kind 'lean'")
        return ([exe, *args] if how == "wrapper" else [exe, "build", *args]), how
    if kind == "lean":
        files = [i for i, a in enumerate(args) if a.endswith(".lean")]
        if len(files) != 1:
            raise RouteRefused(f"kind 'lean' needs exactly one .lean file, got {len(files)}: {args!r}")
        if how == "bare":
            return [exe, "env", "lean", *args], how
        # the wrapper dispatches on "$1" being a .lean file, so the file goes FIRST; the
        # other arguments keep their order, which keeps every `-D key=value` pair intact.
        # Measured 2026-09-14: `lean FILE -D profiler=true` and `lean FILE --json` honour
        # options placed after the file (profiler output present; absent in the no-flag control).
        i = files[0]
        return [exe, args[i], *args[:i], *args[i + 1:]], how
    raise RouteRefused(f"unknown kind {kind!r} (expected 'build' or 'lean')")


def unwrap(stdout, returncode):
    """Lean's own stdout out of the wrapper's. Refuses when the grammar does not hold."""
    return unwrap_parts(stdout, returncode)[0]


def unwrap_parts(stdout, returncode):
    """(Lean's own stdout, the audit prebuild's stdout). Refuses when the grammar does not hold.

    THE AUDIT ARM'S PREBUILD (desk AHM, 2026-11-25; diagnosed here as D450 §8, fixed as its (b)): for a `.lean`
    argument the wrapper prints `saltbuild: audit: building the imports first: <mods>`, runs `lake build <mods>`
    on THE SAME STDOUT, and only on a green prebuild runs `lake env lean`. So Lean's stdout arrives behind Lake's:
    `⚠ [n/N] Replayed M` lines, each replayed message's FREE TEXT (it can look like anything, JSON included), and
    Lake's terminal `Build completed successfully (N jobs).` A strict reader (`deterministic_cost.read_messages`)
    refused the whole stream on jaoquin, and would on any shared box whose tree carries one warning.
      * THE CUT IS GRAMMAR, NOT CONTENT: only after the wrapper's own opener line, and through the FIRST line
        that starts `Build completed successfully`. A green prebuild always prints that line, and it precedes
        everything Lean prints, so the first one can never be Lean's — while a later one may be (a text-mode run
        whose file prints it), which is why the cut is never at the last. Nothing is judged by whether it parses.
      * A FAILED PREBUILD IS NOT CUT: the wrapper says so on its own line (`saltbuild: ⛔ the imports did NOT
        build`), Lean never ran, and Lake's error text is the caller's only evidence. It stays in the body.
      * AN OPENER WITH NEITHER LINE IS REFUSED (rc 2): Lake's grammar has changed, and a guessed cut could eat
        Lean's output — the same rule as the trailer's.
      * THE CUT TEXT IS RETURNED, NEVER DISCARDED, AND NEVER MIXED INTO LEAN'S: `run` hangs it on the result as
        `.prebuild` and says so once per process. It is kept out of stderr too, so the wrapper route returns what
        the bare route (a CI runner) returns: callers that search stdout + stderr for `error` or `sorry`
        (`check_readme_lean`) would otherwise read every import's replayed messages, on a shared box only.
    """
    lines = stdout.split("\n")
    end = len(lines)
    while end > 0 and lines[end - 1] == "":
        end -= 1
    if returncode in NEVER_STARTED:
        tail = "\n".join(lines[max(0, end - 5):end])
        raise RouteRefused(f"the wrapper exited {returncode}: Lean NEVER STARTED (lock-wait abort or a "
                           f"refused configuration). NOT a failure of this tree — retry.\n{tail}")
    m = _TRAILER.match(lines[end - 1]) if end else None
    if not m or int(m.group(1)) != returncode:
        tail = "\n".join(lines[max(0, end - 5):end]) or "(empty stdout)"
        raise RouteRefused(f"the wrapper's last stdout line is not `saltbuild EXIT={returncode}` — its "
                           f"output grammar has changed, and a guessed strip could eat Lean's output. "
                           f"Last lines seen:\n{tail}")
    i, census, audit = 0, False, False
    while i < end - 1:
        ln = lines[i]
        if ln.startswith(_PREFIXES):
            census = ln.startswith(_CENSUS_OPENER)
            audit = audit or ln.startswith(_AUDIT_OPENER)
        elif not (census and ln.startswith("  ")):
            break
        i += 1
    body, pre = lines[i:end - 1], []
    if audit and not any(ln.startswith(_PREBUILD_FAILED) for ln in body):
        done = next((k for k, ln in enumerate(body) if _LAKE_OK.match(ln)), None)
        if done is None:
            tail = "\n".join(body[:5]) or "(nothing after the opener)"
            raise RouteRefused(f"the wrapper announced an audit prebuild, and neither Lake's `Build completed "
                               f"successfully` line nor the wrapper's `the imports did NOT build` line follows "
                               f"— Lake's output grammar has changed, and a guessed cut could eat Lean's output. "
                               f"First lines after the opener:\n{tail}")
        pre, body = body[:done + 1], body[done + 1:]
    return _joined(body), _joined(pre)


def _joined(ls):
    return "\n".join(ls) + ("\n" if ls else "")


_said = set()
PREBUILD_NOTE = ("lean-route: an audit's prebuild output (Lake's replayed messages of the file's IMPORTS, through "
                 "`Build completed successfully`) is cut from Lean's stdout and stderr, so this route returns what "
                 "bare `lake env lean` returns; it rides on each result as `.prebuild` (D450 §8 (b))")


def run(kind, args, *, cwd=None, root=ROOT, timeout=None, announce=True):
    """subprocess.run(capture_output=True, text=True) over the routed command."""
    cmd, how = argv(kind, args, root)
    if announce and (how, cmd[0]) not in _said:
        _said.add((how, cmd[0]))
        print(describe(how, cmd[0]), file=sys.stderr, flush=True)
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    pre = ""
    if how == "wrapper":
        body, pre = unwrap_parts(r.stdout, r.returncode)
        r = subprocess.CompletedProcess(r.args, r.returncode, body, r.stderr)
        if pre and announce and "prebuild" not in _said:
            _said.add("prebuild")
            print(PREBUILD_NOTE, file=sys.stderr, flush=True)
    r.prebuild = pre
    return r


# ── selftest ───────────────────────────────────────────────────────────────────────────────
def selftest() -> int:
    out = []
    RouteRefused.loud = False

    def arm(name, ok):
        out.append((bool(ok), name))

    def refuses(fn, needle):
        try:
            fn()
        except RouteRefused as e:
            return needle in str(e)
        return False

    def safe_run(*a, **k):
        # likewise for `run`: a refusal becomes a result no arm can mistake for a pass
        try:
            return run(*a, **k)
        except RouteRefused as e:
            return subprocess.CompletedProcess(a, 2, f"REFUSED: {e}", f"REFUSED: {e}")

    def u(stdout, rc):
        # an unwrap whose REFUSAL is a value, so a mutant that refuses reds the arm by name, never the run
        try:
            return unwrap(stdout, rc)
        except RouteRefused as e:
            return f"REFUSED: {e}"

    with tempfile.TemporaryDirectory(prefix="x86lean-leanroute-") as tmp:
        repo = os.path.join(tmp, "repo")
        os.makedirs(repo)
        w = os.path.join(tmp, "saltbuild.sh")

        # ROUTE — absent, present-but-not-executable, executable
        arm("route: no sibling saltbuild.sh -> bare", route(repo)[0] == "bare")
        open(w, "w", encoding="utf-8").write("#!/bin/sh\nexit 0\n")
        arm("route: a NON-executable saltbuild.sh -> bare", route(repo)[0] == "bare")
        os.chmod(w, os.stat(w).st_mode | stat.S_IXUSR)
        arm("route: an executable sibling saltbuild.sh -> wrapper", route(repo) == ("wrapper", w))
        # (the first spelling used tmp/elsewhere, whose parent IS tmp — it holds the wrapper, and the
        # arm went red on its own fixture. The sibling test is exactly one level: ../saltbuild.sh.)
        arm("route: only the IMMEDIATE parent counts — a wrapper two levels up -> bare",
            route(os.path.join(tmp, "deeper", "repo"))[0] == "bare")

        # ARGV
        c, h = argv("build", ["X86", "Tests"], repo)
        arm("argv: wrapper build passes targets straight through", c == [w, "X86", "Tests"])
        c, h = argv("lean", ["-D", "profiler=true", "--json", "F.lean"], repo)
        arm("argv: wrapper lean puts the file FIRST and keeps -D pairs in order",
            c == [w, "F.lean", "-D", "profiler=true", "--json"])
        arm("argv: two .lean files refuse", refuses(lambda: argv("lean", ["a.lean", "b.lean"], repo), "exactly one"))
        arm("argv: no .lean file refuses", refuses(lambda: argv("lean", ["--version"], repo), "exactly one"))
        arm("argv: a .lean build target refuses", refuses(lambda: argv("build", ["X.lean"], repo), "looks like a file"))
        os.chmod(w, 0o644)
        c, h = argv("lean", ["-D", "x=1", "F.lean"], repo)
        arm("argv: bare lean keeps the caller's order under `lake env lean`",
            h == "bare" and c[1:] == ["env", "lean", "-D", "x=1", "F.lean"])
        c, h = argv("build", [], repo)
        arm("argv: bare build with no targets is `lake build`", c[1:] == ["build"])

        # UNWRAP — every mutation asserts its own difference from the control
        plain = "saltqueue: ticket P2 seat=root pid=1\n{\"data\":\"42\"}\nsaltbuild EXIT=0\n"
        arm("unwrap: control — ticket, one line, trailer", u(plain, 0) == "{\"data\":\"42\"}\n")
        queued = ("saltqueue: ticket P2 seat=root pid=1\n"
                  "saltqueue: QUEUED behind 1 ticket(s) — waiting (no timeout, by ruling)\n"
                  "saltqueue: still queued (300s) —\n"
                  "  CLASS  AGE        SEAT         PID\n"
                  "  P1     310s       math         777\n"
                  "saltqueue: HEAD OF QUEUE after 305s — attempting acquisition\n"
                  "saltbuild: waiting on the fleet lock (300s)\n"
                  "  type checking 12ms\n"
                  "done\n"
                  "saltbuild EXIT=1\n")
        arm("unwrap: census rows removed, an INDENTED Lean line after them kept",
            u(queued, 1) == "  type checking 12ms\ndone\n")
        indented_first = "saltqueue: ticket P2 seat=root pid=1\n  indented lean line\nsaltbuild EXIT=0\n"
        arm("unwrap: an indented FIRST Lean line is kept when no census opened",
            u(indented_first, 0) == "  indented lean line\n")
        arm("unwrap: silent Lean -> empty string",
            u("saltqueue: ticket P2 seat=root pid=1\nsaltbuild EXIT=0\n", 0) == "")
        no_queue = "saltbuild: saltqueue.sh NOT FOUND at /x — running UNQUEUED\nout\nsaltbuild EXIT=0\n"
        arm("unwrap: the unqueued banner is a wrapper line", u(no_queue, 0) == "out\n")
        arm("unwrap: trailer rc DISAGREES with the process rc -> refuse",
            refuses(lambda: unwrap(plain, 1), "grammar has changed"))
        arm("unwrap: no trailer -> refuse", refuses(lambda: unwrap("out\n", 0), "grammar has changed"))
        arm("unwrap: empty stdout -> refuse, naming it", refuses(lambda: unwrap("", 0), "(empty stdout)"))
        abort = ("saltqueue: ticket P2 seat=root pid=1\nsaltbuild EXIT=75 (LOCK-WAIT ABORT: the build "
                 "NEVER STARTED - this is NOT a build failure; RETRY the same command)\n")
        arm("unwrap: rc 75 -> NEVER STARTED, not a tree failure", refuses(lambda: unwrap(abort, 75), "NEVER STARTED"))
        arm("unwrap: rc 76 with an empty stdout -> NEVER STARTED", refuses(lambda: unwrap("", 76), "NEVER STARTED"))

        # THE AUDIT ARM'S PREBUILD (D450 §8 (b)): the wrapper runs `lake build <imports>` before `lake env lean`,
        # on the same stdout. Fixtures in the shape of jaoquin's refused run (22:49 PST 2026-12-02, 842 Lake lines).
        opener = "saltqueue: ticket P2 seat=root pid=1\nsaltbuild: audit: building the imports first: X86 Tests\n"
        lake_ok = ("⚠ [4/97] Replayed X86.Value\n"
                   "warning: X86/Value.lean:266:10: This simp argument is unused:\n"
                   "  writeView_getLsbD_b\n"
                   "\n"
                   "Hint: Omit it from the simp argument list.\n"
                   "  simp [w̵r̵i̵t̵e̵V̵i̵e̵w̵, writeView_q]\n"
                   "{\"severity\":\"error\",\"data\":\"free text in a replayed message\"}\n"
                   "Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`\n"
                   "Build completed successfully (97 jobs).\n")
        j_info = '{"data":"HBCOUNT a 5","severity":"information","pos":{"line":1,"column":0}}\n'
        j_err = '{"data":"boom","severity":"error","pos":{"line":9,"column":0}}\n'
        arm("prebuild: Lake's lines through its success line are cut; Lean's JSON is kept",
            u(opener + lake_ok + j_info + "saltbuild EXIT=0\n", 0) == j_info)
        arm("prebuild: an up-to-date prebuild (the success line alone) is cut",
            u(opener + "Build completed successfully (97 jobs).\n" + j_info + "saltbuild EXIT=0\n", 0) == j_info)
        arm("PLANT: a Lean ERROR after the cut is never dropped (rc 1, error first)",
            u(opener + lake_ok + j_err + j_info + "saltbuild EXIT=1\n", 1) == j_err + j_info)
        arm("PLANT: the cut is at the FIRST success line; Lean text that repeats it is kept",
            u(opener + lake_ok + "Build completed successfully (fake)\nlean says\nsaltbuild EXIT=0\n", 0)
            == "Build completed successfully (fake)\nlean says\n")
        failed = ("✖ [5/97] Building X86.Value\nerror: X86/Value.lean:1:0: boom\nerror: build failed\n"
                  "saltbuild: ⛔ the imports did NOT build (lake rc 1): the audit did NOT run, because it would "
                  "read stale or missing oleans\n")
        got_failed = u(opener + failed + "saltbuild EXIT=1\n", 1)
        arm("prebuild FAILED (the wrapper's ⛔ line): nothing is cut, Lake's error reaches the caller",
            got_failed == failed)
        arm("prebuild opener, rc 0, NO success line -> REFUSED (Lake's grammar changed)",
            refuses(lambda: unwrap(opener + "⚠ [4/97] Replayed X86.Value\n" + j_info + "saltbuild EXIT=0\n", 0),
                    "Build completed successfully"))
        arm("CONTROL: no audit opener (the build arm) -> Lake's success line is Lean-side output, kept",
            u("saltqueue: ticket P2 seat=root pid=1\nBuild completed successfully (3 jobs).\nsaltbuild EXIT=0\n", 0)
            == "Build completed successfully (3 jobs).\n")

        # END TO END through a fake wrapper that records its argv and speaks the grammar
        rec = os.path.join(tmp, "argv.txt")
        open(w, "w", encoding="utf-8").write(
            "#!/bin/sh\n"
            f"printf '%s\\n' \"$@\" > '{rec}'\n"
            "echo 'saltqueue: ticket P2 seat=root pid=1'\n"
            "echo payload-out\n"
            "echo payload-err >&2\n"
            "echo 'saltbuild EXIT=3'\n"
            "exit 3\n")
        os.chmod(w, 0o755)
        r = safe_run("lean", ["-D", "a=b", "P.lean"], root=repo, announce=False)
        arm("run: stdout unwrapped, stderr passed through, rc preserved",
            (r.stdout, r.stderr, r.returncode) == ("payload-out\n", "payload-err\n", 3))
        arm("run: the wrapper received the file first",
            open(rec, encoding="utf-8").read().split("\n")[:3] == ["P.lean", "-D", "a=b"])
        open(w, "w", encoding="utf-8").write(
            "#!/bin/sh\n"
            "echo 'saltqueue: ticket P2 seat=root pid=1'\n"
            "echo 'saltbuild: audit: building the imports first: X86'\n"
            "echo '⚠ [4/97] Replayed X86.Value'\n"
            "echo 'warning: X86/Value.lean:266:10: unused'\n"
            "echo 'Build completed successfully (97 jobs).'\n"
            "echo '{\"severity\":\"information\",\"data\":\"x\"}'\n"
            "echo lean-err >&2\n"
            "echo 'saltbuild EXIT=0'\n"
            "exit 0\n")
        os.chmod(w, 0o755)
        r = safe_run("lean", ["--json", "P.lean"], root=repo, announce=False)
        arm("run: the prebuild leaves stdout AND stderr (the bare route's output) and is KEPT as .prebuild",
            r.stdout == '{"severity":"information","data":"x"}\n' and r.stderr == "lean-err\n"
            and getattr(r, "prebuild", "").startswith("⚠ [4/97] Replayed X86.Value\n")
            and r.prebuild.endswith("Build completed successfully (97 jobs).\n") and r.returncode == 0)
        open(w, "w", encoding="utf-8").write("#!/bin/sh\necho 'saltbuild EXIT=75 (LOCK-WAIT ABORT)'\nexit 75\n")
        arm("run: a wrapper abort surfaces as RouteRefused",
            refuses(lambda: run("build", ["X86"], root=repo, announce=False), "NEVER STARTED"))
        try:
            raise RouteRefused("probe")
        except SystemExit as e:
            arm("refusal: a SystemExit whose code is 2 (REFUSED), never 1 (a failed change)",
                isinstance(e, RouteRefused) and e.code == 2 and str(e) == "probe")

    bad = [n for ok, n in out if not ok]
    for ok, n in out:
        print(f"  {'✔' if ok else '⛔'} {n}")
    print(f"lean_route selftest: {len(out) - len(bad)}/{len(out)} arms")
    return 1 if bad else 0


def main(argv_=None):
    a = list(sys.argv[1:] if argv_ is None else argv_)
    if a and a[0] in ("build", "lean"):
        try:
            r = run(a[0], a[1:])
        except RouteRefused:
            return 2          # the reason is already on stderr
        sys.stdout.write(r.stdout)
        sys.stderr.write(r.stderr)
        return r.returncode
    sys.path.insert(0, HERE)
    from portable import strict_flags
    strict_flags(__file__, a)
    if "--selftest" in a:
        return selftest()
    if "--route" in a:
        print(describe(*route()))
        return 0
    print(__doc__.split("USAGE", 1)[1].rstrip())
    return 2


if __name__ == "__main__":
    sys.exit(main())
