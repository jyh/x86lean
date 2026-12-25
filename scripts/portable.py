#!/usr/bin/env python3
"""THE THREE THINGS THAT BREAK WHEN A SECOND MACHINE APPEARS.

⛔⛔ WHY THIS FILE EXISTS. On 2026-09-09 the Captain allocated a second machine
for QUEUE item 4b. Every measurement tool in this repository had been written on
one box, and the walk failed on the other THREE TIMES IN A ROW, each time one
line further in:

    1. `open(src).read()`      UnicodeDecodeError -- Python's default text
                               encoding is LOCALE-dependent (utf-8 here,
                               cp1252 on Windows) and Lean sources are unicode.
    2. `print("⚠️ …")`         UnicodeEncodeError -- the SAME defect on the
                               output side. Repairing the read half bought
                               exactly one more line of progress.
    3. `os.getloadavg()`       AttributeError -- POSIX only.

⇒ 🔑 **A PORTABILITY DEFECT IS INVISIBLE UNTIL THE SECOND MACHINE EXISTS, AND
THEN IT IS THE FIRST THING THAT BREAKS.** And they arrive one at a time, each
looking like the last one, which is what makes "I fixed it" premature three
times running [[feedback-naming-a-defect-is-not-finding-its-siblings]].

⭐ THEY LIVE HERE, IN ONE FILE, SO THE FIX HAS ONE HOME. The alternative — the
same two lines pasted into each tool — is how the third instance happens again
in the fourth tool.

⚠️ SCOPE, MEASURED AND DECLARED RATHER THAN QUIETLY WIDENED. This is imported by
the tools that actually run on a second machine. **Of ~25 scripts here that print
unicode, most still do not import it**, and unencoded `open()` calls run from 1 to
22 per file. That is a real, repo-wide condition and it is NAMED rather than
churned: a blanket rewrite of tools that only ever run on this Mac would be
change without a measurement behind it.
"""
import contextlib
import functools
import io
import os
import subprocess
import sys


def utf8_stdio():
    """Make stdout/stderr utf-8 whatever the platform's locale says.

    Guarded: a stream without `.reconfigure` (a pipe replaced by a test, an old
    Python) must not turn a measurement tool into a crash.
    """
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8")
        except (AttributeError, ValueError):
            pass


GIT_IDENTITY = tuple(f"GIT_{who}_{what}" for who in ("AUTHOR", "COMMITTER") for what in ("NAME", "EMAIL", "DATE"))


def drop_callers_git():
    """Drop every GIT_* variable of the caller but the identity: the FIRST act of a self-test in a file that makes a repository (D779).

    With the caller's GIT_DIR set, `git init` in a temporary directory acts on the repository that GIT_DIR names. On 2026-12-25 two self-tests
    ran so with this repository's own .git, and wrote fixture commits, an identity and a sparse checkout into it.
    It is a call inside the function and no reading of the flag, because argparse takes `--selft` for `--selftest`. It drops them ALL, because
    a list by hand has gaps: GIT_CONFIG, which sends `git config` to another file, was missing from ours. Outside a self-test a caller's
    GIT_DIR is honoured as before. `check_selftests_run.py` asks for the call.
    """
    for k in [k for k in os.environ if k.startswith("GIT_") and k not in GIT_IDENTITY]:
        del os.environ[k]


def loadavg():
    """(1-min, 5-min, source), or (None, None, reason) where there is no such thing.

    ⛔⛔ NEVER ZERO ON FAILURE, AND THIS IS THE ONE THAT WOULD HAVE COST SOMETHING.
    The obvious repair for a POSIX-only API is `except: return 0.0`. That writes
    **load1 = 0.0** into every reading taken on the second machine — and `load1`
    is exactly the covariate this campaign's usability rules are argued over.
    ⇒ 🔑 **A MISSING MEASUREMENT DEFAULTED TO ZERO DOES NOT READ AS MISSING. IT
    READS AS THE MOST FAVOURABLE POSSIBLE OBSERVATION** — a perfectly idle box,
    on the machine chosen precisely because it is quiet.
    [[feedback-a-tool-has-no-concept-of-not-applicable]]
    """
    try:
        a, b, _ = os.getloadavg()
        return a, b, "os.getloadavg"
    except (AttributeError, OSError) as e:
        return None, None, f"unavailable on this platform ({type(e).__name__})"


def fmt_load(v, width=0):
    """Format a load reading for HUMAN OUTPUT, where the reading may not exist.

    ⛔⛔ THIS EXISTS BECAUSE `loadavg()` WAS PORTED AND ITS CONSUMERS WERE NOT.
    `loadavg()` returns `None` off POSIX deliberately, and its own selftest
    asserts that the reason is named *"so a consumer sees the absence"*. Four
    consumers in two files then wrote `f"{r['load1']:.2f}"` — and
    `format(None, '.2f')` raises `TypeError`, so on Windows the walk died on its
    FIRST reading, after writing that reading to disk.
    ⇒ 🔑 **MAKING A PRODUCER HONEST ABOUT AN ABSENCE MOVES THE DEFECT TO EVERY
    CONSUMER THAT STILL ASSUMES THE OLD CONTRACT.** The port was measured at the
    producer and declared done; nothing checked who read it.
    [[feedback-a-tool-has-no-concept-of-not-applicable]]

    Renders `None` as `none` — never `0.00`, for the reason `loadavg()` gives.
    """
    if v is None:
        return "none".rjust(width) if width else "none"
    return f"{v:{width}.2f}" if width else f"{v:.2f}"


def require_utf8_mode(what="this tool"):
    """REFUSE where Python's default text encoding is not UTF-8. Returns the encoding.

    ⛔⛔ THIS EXISTS BECAUSE THE REMEDY WAS OTHERWISE A THING SOMEONE HAS TO REMEMBER.
    193 `open()` calls in `scripts/` (42 on the calibration night's own route) pass no
    `encoding=`, so they inherit the locale's — UTF-8 on macOS and Linux, **cp1252 on
    Windows**. This repository's sources are full of non-ASCII, so on kenai
    `per_declaration()` died with
        UnicodeDecodeError: 'charmap' codec can't decode byte 0x8f
    `PYTHONUTF8=1` (PEP 540 UTF-8 Mode) fixes all 193 at once and makes Windows behave
    exactly as the machine the corpus is compared against — which is what a
    cross-machine measurement wants. But an env var is a DISCIPLINE, and the first
    person who forgets it switches the remedy off.
    ⇒ 🔑 **A PRECONDITION THAT LIVES IN SOMEONE'S MEMORY IS NOT A PRECONDITION.** So the
    tool asks, and refuses with the remedy in the message.
    [[feedback-a-gate-whose-precondition-is-a-discipline]]

    ⚠️ THE FAILURE DIRECTION WITHOUT THIS IS LOUD, NOT SILENT — a pure-ASCII file reads
    correctly under cp1252 and a non-ASCII one raises. That is why it went unnoticed for
    the life of the repo and why it is survivable: it cannot produce a WRONG NUMBER, only
    a crash. Contrast `mod_name`, found the same hour, which silently produced an empty
    declaration set. Stated so the two are not filed as one severity.
    """
    import locale
    enc = (locale.getpreferredencoding(False) or "").lower().replace("_", "-")
    if enc not in ("utf-8", "utf8"):
        raise SystemExit(
            f"⛔ {what}: Python's default text encoding here is {enc!r}, not UTF-8.\n"
            f"   REFUSING rather than reading this repository's non-ASCII sources through\n"
            f"   a codec that cannot represent them — 193 open() calls in scripts/ pass no\n"
            f"   encoding= and would inherit it.\n"
            f"   REMEDY: set PYTHONUTF8=1 (PEP 540). PowerShell: $env:PYTHONUTF8=\"1\"")
    return enc


def child_cpu():
    """Cumulative reaped-child (user_s, sys_s, source), or (None, None, reason).

    ⛔⛔ THE SECOND CONSUMER-SIDE PORT HOLE, AND IT KILLED A RUN BEFORE IT STARTED.
    `resource` is a POSIX-only module, imported at MODULE level by `kernel_cost.py`
    and `threads_ab.py`, so on Windows they died at `import` — before `main()`, and
    therefore before any of the careful per-reading guards they contain could run:
        ModuleNotFoundError: No module named 'resource'
    ⇒ 🔑 **A MODULE-LEVEL IMPORT OF A PLATFORM-ONLY MODULE IS A PORTABILITY DEFECT
    THAT NO AMOUNT OF CARE INSIDE THE FILE CAN REACH.**

    ⚠️ AND WHAT IT MEASURES IS NOT THE GATED QUANTITY, WHICH IS WHY THIS IS SAFE.
    The gated number is `type checking` parsed from Lean's own profiler output
    (`kernel_cost.kernel_ms`). `user_s`/`sys_s` are the CPU-time companions. So an
    absent rusage costs a diagnostic, never the gate — checked before writing this,
    not assumed.

    ⛔ NEVER ZERO, for `loadavg`'s reason one level over: 0.0 s of child CPU is not
    "unknown", it is "the compiler did no work" — the most favourable reading
    available, on the machine chosen because it is fast.
    [[feedback-a-tool-has-no-concept-of-not-applicable]]

    ⚠️ There is no stdlib substitute on Windows: `os.times()` reports children_user
    and children_system as 0.0 there by documented design — i.e. the one obvious
    replacement IS the defect this docstring forbids.
    """
    try:
        import resource
    except ImportError as e:
        return None, None, f"unavailable on this platform ({type(e).__name__})"
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    return ru.ru_utime, ru.ru_stime, "resource.getrusage"


def sub_cpu(a, b):
    """b - a for two child_cpu() readings, absent if either end is absent.

    ⛔ An absent endpoint makes the DIFFERENCE absent. Treating a missing baseline
    as zero would report the whole cumulative total as this invocation's cost.
    """
    if a is None or b is None:
        return None
    return b - a


def machine_id(root=None):
    """What machine and toolchain produced a reading.

    A reading that does not name its origin cannot be checked for the one failure
    that makes a cross-machine claim vacuous: two readings from the SAME machine
    agree because they share an origin.
    [[feedback-two-readings-are-not-two-witnesses]]
    """
    import platform
    lean = ""
    try:
        lean = subprocess.run(["lake", "env", "lean", "--version"], cwd=root,
                              capture_output=True, text=True, timeout=60).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        pass
    return {"node": platform.node(), "platform": platform.platform(),
            "machine": platform.machine(), "python": platform.python_version(),
            "lean": lean}


def strict_flags(source_file, argv=None):
    """Refuse a `--flag` this script does not mention ANYWHERE in its own source.

    ⛔⛔ WHY, AND IT IS WORSE THAN A FALSE GREEN. 22 of 42 scripts here dispatch on
    `"--selftest" in sys.argv` and otherwise fall through to their main path. Given
    a flag they do not know, they do not refuse — they RUN. Measured 2026-09-09:
    `threads_ab.py --definitely-not-a-real-flag-xyz` started
    `lake env lean -D profiler=true` on `Tests/Coverage.lean`, saturated a core for
    over 300 seconds on a machine six other seats were using, and **survived its
    caller's timeout as an orphan** that had to be killed by pid.
    ⇒ 🔑 **A SCRIPT THAT FALLS THROUGH ON AN UNKNOWN FLAG DOES NOT MERELY REPORT
    SUCCESS — IT EXECUTES ITS MAIN JOB.** For a gate that is a green about the
    wrong subject; for a profiler it is minutes of somebody else's CPU.
    *(This was found by a census that invoked its subjects. **A census that invokes
    is not read-only** — I caused the incident I am documenting.)*

    ⭐ THE KNOWN SET IS DERIVED FROM THE SOURCE, WHICH IS WHY ADOPTING THIS CANNOT
    BREAK A WORKING INVOCATION. Any flag a script handles must appear in it as a
    literal, so "mentioned nowhere in this file" is a sound test for "not mine". A
    hand-typed allowlist beside each call site would be a second roster that goes
    stale against the code [[feedback-a-duplicate-born-in-agreement]].
    ⚠️⚠️ DECLARED BLIND SPOTS, BOTH MEASURED, BECAUSE THIS GUARD IS SAFETY-BIASED
    AND NOT PRECISE:
      (a) A flag assembled at run time (`"--" + name`) is not a literal and WOULD
          be refused. No script here does that; if one ever does, it must pass its
          own set rather than this being loosened.
      (b) ⛔ THE SET IS EVERY QUOTED `--x` IN THE FILE, INCLUDING ONES IN TEST
          FIXTURES AND EXAMPLES. Measured on this very file: `portable.py --bogus`
          is ACCEPTED, because `"--bogus"` appears in an arm below. So the guard
          admits some flags a script does not actually implement.
    ⇒ 🔑 **THAT ASYMMETRY IS THE DESIGN, NOT AN OVERSIGHT.** The failure this exists
    to stop is a script RUNNING WORK it was not asked for; the failure it must never
    cause is refusing a call that works. Erring permissive costs a missed typo;
    erring strict breaks production. It catches the case that actually happens — a
    flag that appears NOWHERE in the file — which is every instance measured today.
    ⭐ D760: A FLAG WITHOUT ITS DASHES IS NOT A WORD. `check_encoding.py selftest` and `-selftest` ran the gate, and its
    green line reads as the self-test's. So a word that is one of this script's own flags but for its dashes is refused,
    and so is an unknown word behind one dash. Accepted: a word that the source quotes as it stands (a subcommand, `-n`,
    also as `-n5`), and the word behind a `--flag`, which may be that flag's value. A script that builds an argparse parser
    has `-h` and `--help` too, which its source does not quote.
    ⚠️ It is therefore NOT a substitute for a real parser. A script that wants exact
    flags should use `argparse` with `parse_args()`, which refuses by construction.
    """
    import re as _re
    argv = list(sys.argv[1:] if argv is None else argv)
    try:
        text = open(source_file, encoding="utf-8").read()
    except OSError:
        return                      # cannot read our own source: refuse nothing
    known = set(_re.findall(r'"(--[A-Za-z][A-Za-z0-9-]*)"', text))
    known |= set(_re.findall(r"'(--[A-Za-z][A-Za-z0-9-]*)'", text))
    quoted = {w for q in ('"', "'") for w in _re.findall(q + r"(-?[A-Za-z][\w-]*)" + q, text)}
    names = {k.replace("-", "") for k in known}
    if _re.search(r"\bArgumentParser\(", text):
        known, quoted = known | {"--help"}, quoted | {"-h"}

    def slip(before, a):
        if a.startswith("--") or a in quoted or (before.startswith("--") and "=" not in before):
            return False
        return a.replace("-", "") in names or bool(_re.match(r"-[A-Za-z]", a) and a[:2] not in quoted)
    unknown = [a for before, a in zip([""] + argv, argv)
               if (a.startswith("--") and a.split("=", 1)[0] not in known) or slip(before, a)]
    if unknown:
        name = os.path.basename(source_file)
        raise SystemExit(
            f"⛔ {name}: unknown flag(s) {' '.join(unknown)}.\n"
            f"   REFUSING rather than falling through to this script's main path — "
            f"which for a gate prints a green about the wrong subject, and for a "
            f"profiler starts minutes of work nobody asked for.\n"
            f"   Flags this script mentions: {' '.join(sorted(known)) or '(none)'}")


FIRST_LINE = []   # what `first_line` was given in the run that `finding_first` holds now


def first_line(where, cause, step, others=0):
    """The sentence for the first line of a red run: the file, the cause, the next step. The first call of a run is the one that counts.

    A long cause is cut so that the line has 200 characters; `where` and `step`, the caller's own words, never are, so together they must be shorter than that.
    The rest of a finding stands below, in the check's own words."""
    cause = " ".join(str(cause).split())
    more = f" (and {others} more)" if others > 0 else ""
    room = max(0, 200 - len(f"FAIL {where}: {more}. {step}."))
    cause = cause if len(cause) <= room else cause[:max(0, room - 1)] + "…"
    FIRST_LINE.append((where, f"{cause}{more}. {step}."))


def printed(text):
    """The lines that a check printed, for an arm that counts them: without the `::error` line that `finding_first` adds on GitHub alone (D804)."""
    return [ln for ln in text.splitlines() if not ln.startswith("::error ")]


def finding_first(fn):
    """For the function of a check that prints and returns the exit code: a red run says first what is wrong (D782).

    Of 33 checks that were driven red, nine printed what they had read before what they had found, one of them under 229 lines. What `fn`
    prints is held here (stdout and stderr); when it ends red, one line goes out before it: what `first_line` was given, or else the first
    held stdout or stderr line that begins with ⛔, or else the text of a `SystemExit` or an uncaught `Exception`. Nothing held is dropped,
    each stream goes back to its own stream, and a run that ends with 0 prints what it printed. In GitHub Actions the line is an error command
    too, so it stands on the run's page before the log can be opened.
    LIMITS: a run that is killed loses what was held; what an uncaptured child process writes directly to a file descriptor comes before it.
    So do not put it on a `main` that also runs the self-test.
    """
    @functools.wraps(fn)
    def held(*a, **k):
        out, err, red, outer, exit_msg = io.StringIO(), io.StringIO(), True, FIRST_LINE[:], None
        FIRST_LINE.clear()
        try:
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = fn(*a, **k)
            red = rc not in (0, None)
            return rc
        except SystemExit as e:
            red = e.code not in (0, None)
            if isinstance(e.code, str):
                exit_msg = next((x.strip().lstrip("⛔ \t").strip() for x in e.code.splitlines() if x.strip().lstrip("⛔ \t").strip()), None)
            raise
        except Exception as e:
            detail = " ".join(str(e).split())
            exit_msg = f"{type(e).__name__}: {detail}" if detail else type(e).__name__
            raise
        finally:
            text, etext = out.getvalue(), err.getvalue()
            if red:
                def _bang(s):
                    return next((x.strip().lstrip("⛔ \t").strip() for x in s.splitlines() if x.strip().startswith("⛔") and x.strip().lstrip("⛔ \t").strip()), None)
                where, said = FIRST_LINE[0] if FIRST_LINE else (None, _bang(text) or _bang(etext) or exit_msg)
                if said:
                    print(f"FAIL {where}: {said}" if where else f"FAIL {said}")
                    if os.environ.get("GITHUB_ACTIONS") == "true":
                        name, _, line = (where or "").partition(":")
                        at = f" file={name}" + (f",line={line}" if line.isdigit() else "") if where else ""
                        print(f"::error{at}::" + said.replace("%", "%25"))
            sys.stdout.write(text)
            sys.stdout.flush()
            sys.stderr.write(etext)
            FIRST_LINE[:] = outer
    return held


def need_input(root, *paths, made_by):
    """End with rc 2 and one sentence when a file that git does not hold is not here (D760): a traceback named the file and
    not how to get it, and `rc 1` read like an arm that failed."""
    gone = [p for p in paths if not os.path.exists(os.path.join(root, p))]
    if gone:
        print(f"⛔ REFUSED: {' and '.join(gone)}: not here, and not in git. {made_by}", file=sys.stderr)
        sys.exit(2)


def selftest() -> int:
    utf8_stdio()
    bad = []

    def ok(cond, what):
        print(f"   {'ok  ' if cond else '⛔ FAIL'} {what}")
        if not cond:
            bad.append(what)

    real = os.getloadavg if hasattr(os, "getloadavg") else None

    def boom():
        raise AttributeError("simulated: no getloadavg on this platform")

    if real:
        try:
            os.getloadavg = boom
            a, b, src = loadavg()
            ok(a is None and b is None, "no getloadavg -> (None, None), NEVER 0.0")
            ok("unavailable" in src, "and the reason is NAMED, so a consumer sees the absence")
        finally:
            os.getloadavg = real
        a, b, src = loadavg()
        ok(isinstance(a, float) and src == "os.getloadavg",
           "CONTROL - restored, a real reading returns floats (else the arms above "
           "would pass on a function that always returns None)")
    else:
        ok(loadavg()[0] is None, "on a platform without getloadavg, the value is None")

    # ---- drop_callers_git: the names come from git itself, so a variable that a new git adds is asked for too ----
    names = subprocess.run(["git", "rev-parse", "--local-env-vars"], capture_output=True, text=True).stdout.split()
    saved = {k: v for k, v in os.environ.items() if k.startswith("GIT_")}
    try:
        os.environ.update(dict.fromkeys([*names, *GIT_IDENTITY], "planted"))
        drop_callers_git()
        left = sorted(k for k in os.environ if k.startswith("GIT_"))
        ok({"GIT_DIR", "GIT_CONFIG"} <= set(names) and left == sorted(GIT_IDENTITY),
           f"drop_callers_git drops each of the {len(names)} variables that git calls local to a repository, and keeps the identity")
    finally:
        for k in [k for k in os.environ if k.startswith("GIT_")]:
            del os.environ[k]
        os.environ.update(saved)

    # ---- fmt_load: the consumers' half of the loadavg port -----------------
    ok(fmt_load(None) == "none",
       "fmt_load(None) -> 'none' — the absence SURVIVES into the output")
    ok("0" not in fmt_load(None),
       "and it is NEVER 0.00 — a defaulted zero reads as a perfectly idle box")
    ok(fmt_load(None, 5) == " none" and len(fmt_load(None, 5)) == 5,
       "an absent reading still occupies its column, so a table stays aligned")
    ok(fmt_load(1.239) == "1.24" and fmt_load(12.3, 6) == " 12.30",
       "CONTROL - a real reading still formats to 2dp, padded on request (else "
       "every arm above would pass on a function that always returns 'none')")
    planted = False
    try:
        f"{None:.2f}"          # the EXACT expression at the four repaired sites
    except TypeError:
        planted = True
    ok(planted,
       "PLANTED RED - the pre-repair expression f\"{None:.2f}\" really does raise "
       "TypeError, so the four guards are covering a live crash and not a "
       "hypothetical one [[feedback-a-probe-must-create-its-condition]]")

    # ---- child_cpu / sub_cpu: the rusage half of the same port -------------
    u, s_, src = child_cpu()
    if sys.platform != "win32":
        ok(isinstance(u, float) and isinstance(s_, float) and src == "resource.getrusage",
           "CONTROL - on POSIX child_cpu returns real floats (else every arm "
           "below would pass on a function that always returns None)")
    _saved = sys.modules.get("resource", "absent")
    try:
        sys.modules["resource"] = None      # makes `import resource` raise ImportError
        a, b, why = child_cpu()
        ok(a is None and b is None,
           "no `resource` module -> (None, None), NEVER 0.0 - a zero here reads "
           "as 'the compiler did no work'")
        ok("unavailable" in why, "and the reason is NAMED, as loadavg's is")
    finally:
        if _saved == "absent":
            sys.modules.pop("resource", None)
        else:
            sys.modules["resource"] = _saved
    # ---- require_utf8_mode ------------------------------------------------
    import locale as _loc
    _real_enc = _loc.getpreferredencoding
    try:
        _loc.getpreferredencoding = lambda do_setlocale=True: "cp1252"
        refused = False
        try:
            require_utf8_mode("probe")
        except SystemExit as e:
            refused = "PYTHONUTF8=1" in str(e) and "cp1252" in str(e)
        ok(refused,
           "PLANTED RED - a cp1252 default is REFUSED, and the message names BOTH what "
           "it saw and the remedy [[feedback-a-gate-that-refuses-must-say-what-it-saw]]")
        _loc.getpreferredencoding = lambda do_setlocale=True: "UTF-8"
        ok(require_utf8_mode("probe") == "utf-8",
           "CONTROL - a UTF-8 default passes and is normalised, so the arm above is a "
           "measurement and not a function that always refuses")
    finally:
        _loc.getpreferredencoding = _real_enc

    ok(sub_cpu(1.0, 3.5) == 2.5, "sub_cpu differences two present readings")
    ok(sub_cpu(None, 3.5) is None and sub_cpu(1.0, None) is None,
       "an ABSENT endpoint makes the DIFFERENCE absent - treating a missing "
       "baseline as 0 would report the whole cumulative total as this call's cost")
    ok(sub_cpu(None, 3.5) != 0.0 and sub_cpu(None, 3.5) is not False,
       "PLANTED RED - and it is None rather than any falsy stand-in, so a "
       "consumer's `or 0.0` is the only way a zero can come back")

    ok(utf8_stdio() is None, "utf8_stdio is idempotent and returns nothing")

    class Dumb:
        pass
    _o, _e = sys.stdout, sys.stderr
    try:
        sys.stdout = sys.stderr = Dumb()          # no .reconfigure at all
        utf8_stdio()
        crashed = False
    except Exception:
        crashed = True
    finally:
        sys.stdout, sys.stderr = _o, _e
    ok(not crashed, "a stream WITHOUT .reconfigure must not crash the tool")

    mid = machine_id()
    ok(all(mid.get(k) for k in ("node", "machine", "platform")),
       "machine_id names node, machine and platform, none of them blank")

    # ---- finding_first / first_line (D782): what a red run says first, and that nothing is lost ----
    def run_held(body, ci=False):
        """(rc, the lines printed) of `body` under finding_first."""
        out, was = io.StringIO(), os.environ.pop("GITHUB_ACTIONS", None)
        try:
            if ci:
                os.environ["GITHUB_ACTIONS"] = "true"
            with contextlib.redirect_stdout(out):
                try:
                    rc = finding_first(body)()
                except SystemExit as e:
                    rc = ("exit", e.code)
                except ZeroDivisionError:
                    rc = "died"
        finally:
            os.environ.pop("GITHUB_ACTIONS", None)
            if was is not None:
                os.environ["GITHUB_ACTIONS"] = was
        return rc, out.getvalue().splitlines()

    def says(rc, *calls, end=None):
        def body():
            print("  ok  read")
            for c in calls:
                first_line(*c)
            print("  ⛔ held finding")
            if end:
                end()
            return rc
        return body
    read = ["  ok  read", "  ⛔ held finding"]
    one, two = ("docs/A.md:7", "says 9,\n derives 12 at 50%", "Correct it"), ("docs/B.md", "x", "y")
    ok(run_held(says(1, one, two)) == (1, ["FAIL docs/A.md:7: says 9, derives 12 at 50%. Correct it.", *read]),
       "a red run begins with the first sentence it was given, on one line, and what was held stands below it")
    first_line("docs/OLD.md", "of an earlier run", "y")
    ok(run_held(says(1)) == (1, ["FAIL held finding", *read]), "a red run that was given none begins with its first ⛔ line, and not with an earlier run's sentence")
    ok(run_held(says(0, one)) == (0, read) and run_held(says(None, one)) == (None, read), "CONTROL - a run that ends with 0 prints what it printed")
    ok(run_held(says(0, one, end=lambda: sys.exit(2))) == (("exit", 2), ["FAIL docs/A.md:7: says 9, derives 12 at 50%. Correct it.", *read])
       and run_held(says(1, one, end=lambda: sys.exit(0))) == (("exit", 0), read), "a run that ends by an exit is red by the exit's code")
    ok(run_held(says(0, end=lambda: 1 / 0)) == ("died", ["FAIL held finding", *read]), "a run that dies loses nothing of what it had printed")
    ok(run_held(says(1, one), ci=True)[1][1] == "::error file=docs/A.md,line=7::says 9, derives 12 at 50%25. Correct it."
       and run_held(says(1, two), ci=True)[1][1] == "::error file=docs/B.md::x. y." and run_held(says(1), ci=True)[1][1] == "::error::held finding"
       and run_held(says(0, one), ci=True)[1] == read, "in GitHub Actions the line is an error command too, with the file and the line, and only when red")
    ok(run_held(says(1, one, end=sys.exit)) == (("exit", None), read), "an exit without a code is no red")
    inner = finding_first(says(0, two))
    ok(run_held(says(1, one, end=inner))[1][0] == "FAIL docs/A.md:7: says 9, derives 12 at 50%. Correct it.", "a held check that runs another one keeps its own first sentence")
    ok(run_held(lambda: print("  ⛔  \n  ⛔ the finding") or 1) == (1, ["FAIL the finding", "  ⛔  ", "  ⛔ the finding"]), "a line of the mark alone is no finding, and hides none")
    ok(run_held(lambda: (print("  ok  read"), sys.exit("⛔ docs/source-roles.tsv:9: expected 5 fields, got 2")), ci=True)
       == (("exit", "⛔ docs/source-roles.tsv:9: expected 5 fields, got 2"),
           ["FAIL docs/source-roles.tsv:9: expected 5 fields, got 2",
            "::error::docs/source-roles.tsv:9: expected 5 fields, got 2",
            "  ok  read"]),
       "a string SystemExit with nothing else given becomes the FAIL and ::error line")
    ok(run_held(lambda: sys.exit("  ⛔  \n  first real line\n  second line"))[1] == ["FAIL first real line"],
       "a multi-line SystemExit skips a bare-mark line and keeps one line")
    ok(run_held(says(0, one, end=lambda: sys.exit("⛔ tail")))[1][0] == "FAIL docs/A.md:7: says 9, derives 12 at 50%. Correct it."
       and run_held(says(0, end=lambda: sys.exit("⛔ tail")))[1][0] == "FAIL held finding",
       "CONTROL - an explicit first_line or held ⛔ line wins over SystemExit text")
    ok(run_held(lambda: sys.exit(2))[1] == [] and run_held(lambda: sys.exit("  ⛔  "))[1] == [] and run_held(lambda: sys.exit(""))[1] == [],
       "CONTROL - an integer or empty/mark-only SystemExit prints no bare FAIL line")

    def run_held_both(fn, ci=False):
        buf, ebuf, was = io.StringIO(), io.StringIO(), os.environ.get("GITHUB_ACTIONS")
        if ci:
            os.environ["GITHUB_ACTIONS"] = "true"
        else:
            os.environ.pop("GITHUB_ACTIONS", None)
        try:
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(ebuf):
                try:
                    rc = finding_first(fn)()
                except SystemExit as e:
                    rc = ("exit", e.code)
                except Exception as e:
                    rc = ("exc", type(e).__name__)
        finally:
            os.environ.pop("GITHUB_ACTIONS", None) if was is None else os.environ.__setitem__("GITHUB_ACTIONS", was)
        return rc, buf.getvalue().splitlines(), ebuf.getvalue().splitlines()

    def _stderr_refuse():
        print("  ok  read")
        print("⛔ check_referee_outs: nope is no folder", file=sys.stderr)
        raise SystemExit(2)

    ok(run_held_both(_stderr_refuse, ci=True)
       == (("exit", 2),
           ["FAIL check_referee_outs: nope is no folder",
            "::error::check_referee_outs: nope is no folder",
            "  ok  read"],
           ["⛔ check_referee_outs: nope is no folder"]),
       "a stderr ⛔ line with an integer SystemExit becomes FAIL and ::error, and stderr keeps its line")
    ok(run_held_both(lambda: (print("  ok  read"), print("plain warning", file=sys.stderr), sys.exit(2)))
       == (("exit", 2), ["  ok  read"], ["plain warning"]),
       "CONTROL - non-⛔ stderr text with an integer SystemExit prints no FAIL line")
    ok(run_held_both(lambda: (print("  ok  read"), (_ for _ in ()).throw(ValueError("bad\n  row"))), ci=True)
       == (("exc", "ValueError"),
           ["FAIL ValueError: bad row", "::error::ValueError: bad row", "  ok  read"],
           []),
       "an uncaught Exception becomes a single-line FAIL and ::error before held stdout")
    ok(run_held_both(lambda: (_ for _ in ()).throw(KeyError()))[1] == ["FAIL KeyError"],
       "an uncaught Exception with no message names its type")
    ok(run_held_both(lambda: (print("  ⛔ held stdout"), print("⛔ held stderr", file=sys.stderr), (_ for _ in ()).throw(ValueError("boom"))))[1][0]
       == "FAIL held stdout",
       "CONTROL - held stdout ⛔ wins over stderr ⛔ and uncaught Exception")
    ok(run_held_both(lambda: (print("note", file=sys.stderr), 0)[1]) == (0, [], ["note"]),
       "CONTROL - a green run keeps its stderr untouched and prints no FAIL line")
    long = run_held(says(1, ("docs/A.md", "c" * 500, "Correct it", 3)))[1][0]
    ok(len(long) == 200 and long.endswith("c… (and 3 more). Correct it."), "a long cause is cut to 200 characters in all, and the step is kept")

    def ends(*paths):
        try:
            need_input(os.path.dirname(os.path.abspath(__file__)), *paths, made_by="By nobody.")
            return None
        except SystemExit as e:
            return e.code
    ok(ends("portable.py") is None, "CONTROL - need_input lets a file that is here pass")
    ok(ends("portable.py", "no-such-file") == 2, "need_input ends with rc 2, and not 1, when one of its files is not here")

    # ⛔ strict_flags, driven on a REAL temp file so the source-derived known set is
    #    exercised the way production uses it, not from a string fixture.
    import tempfile
    fd, fx = tempfile.mkstemp(suffix=".py")
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        fh.write('if "--selftest" in sys.argv: pass\n'
                 'ap.add_argument("--readings")\n'
                 'ap.add_argument("-n")\nif argv[0] == "plants": pass\nap.add_argument("--plants")\n'
                 "ap.add_argument('--single-quoted')\n")
    try:
        def refuses(argv):
            try:
                strict_flags(fx, argv)
                return False
            except SystemExit:
                return True
        ok(not refuses(["--selftest"]), "a flag the source MENTIONS is accepted")
        ok(not refuses(["--readings", "x.jsonl"]),
           "a flag with a VALUE is accepted, and its value is not mistaken for a flag")
        ok(not refuses(["--readings=x.jsonl"]), "the `--flag=value` form is accepted")
        ok(not refuses(["--single-quoted"]),
           "a SINGLE-quoted literal counts — missing that idiom would refuse working calls")
        ok(refuses(["--self-test"]),
           "a flag the source does not mention is REFUSED (the misspelling that started this)")
        ok(refuses(["--readings", "x", "--bogus"]),
           "one unknown flag among known ones still refuses")
        ok(not refuses([]), "no flags at all is not a refusal")
        ok(not refuses(["positional", "args"]), "positional arguments are not flags")
        for w in ("selftest", "-selftest", "self-test", "-self-test"):
            ok(refuses([w]), f"D760: `{w}`, a flag of the script but for its dashes, is REFUSED: it ran the main path")
        ok(refuses(["x", "readings"]), "D760: so is any other flag's name, wherever it stands")
        ok(refuses(["-bogus"]), "D760: an unknown word behind ONE dash is REFUSED")
        ok(refuses(["-h"]) and refuses(["--help"]), "CONTROL - `-h` is refused by a script without a parser: it would run the main path")
        with open(fx, "a", encoding="utf-8") as fh:
            fh.write("ap = argparse.Argument" + "Parser()\n")
        ok(not refuses(["-h"]) and not refuses(["--help"]), "D763: a script with an argparse parser gives its help")
        ok(refuses(["-bogus"]), "and still refuses an unknown word behind one dash")
        ok(not refuses(["plants"]), "a subcommand that the source quotes is accepted, though a flag has its name")
        ok(not refuses(["-n", "5"]) and not refuses(["-n5"]), "a short flag that the source quotes is accepted, with its value in either form")
        ok(not refuses(["--readings", "selftest"]), "the word behind a flag may be its value")
        ok(not refuses(["-1", "-"]), "a negative number and a lone dash are not flags")
        # ⛔ CONTROL: an unreadable source must refuse NOTHING rather than refuse
        #    everything — a guard that cannot read itself must not become a wall.
        ok(not refuses.__call__(["--anything"]) if False else
           (strict_flags("/nonexistent/nope.py", ["--anything"]) is None),
           "CONTROL — an unreadable source refuses nothing, never everything")
    finally:
        os.unlink(fx)

    if bad:
        return 1
    print("portable SELF-TEST: OK (load absence is None and NAMED, never 0.0, with the "
          "restored-call control; utf8_stdio survives a stream with no .reconfigure; "
          "machine_id is populated)")
    return 0


if __name__ == "__main__":
    # ⛔ THE HELPER HOLDS ITSELF TO ITS OWN RULE. A guard whose own tool is exempt
    # is the shape this repository has recorded before: the anti-staleness gate
    # with a stale literal in its own selftest.
    strict_flags(__file__)
    sys.exit(selftest())
