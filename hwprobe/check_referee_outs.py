#!/usr/bin/env python3
"""hwprobe/check_referee_outs.py — D785 (row 559): every output file of the job `referee` came to its end.

A step of hwprobe.yml sends a probe's lines into a file, tests the program's exit code and prints parts of the file. A program whose output could not
be written ends with 0 all the same, and paris-gemini counted 45 files that could be empty, or stop in the middle, in a green job. This is the last step
of that job, and it asks one thing of each file, whatever the file is for (a reading, a plant, a refusal):

- it holds something, its last line is whole, and that line is one that a program prints LAST, or a refusal.
- it is there, if a step that ran on this machine writes it. The `if:` of a step is asked of the same environment that the forge asked, and a name that a
  loop fills in is written out for each of the loop's words (D799).

Nothing is typed here about a file or a set. Which files there are, which step writes each and how, is read from hwprobe.yml. What a program prints last is
read from the programs: in each `*probe.c` the last `printf` or `puts` (all arms of its `if`), each one with a `return` or an `exit` behind it, and each refusal; in a Python program that
writes such a file, each `print` with a `return` behind it. A line of one row (`DIFF`, or a word that the program fills in) is no end. A file that is
written by `--cpuid` may end in a line of that report, and no other file may. A file that a step writes with `echo` is asked for one word alone: legs_ran.py reads those.
A program that prints its last line in a loop must have printed it as often as the loop turns. A program that prints, before its end, a line that would be read as
an end is REFUSED here (rc 2), for a file of it could stop there unseen.

NOT ASKED: what a file says. How many rows disagree is asked by the step that writes it. A report of `--cpuid` may stop between two of its lines unseen, and a
program that refuses several rows between two refusals. A last line is held to the lines of all the programs, not to those of its own: a cut leaves no line that a
program does not print, so words that no program prints (`rows 1 disagreements 0 and more`) are not looked for.

usage: check_referee_outs.py DIR        DIR is the folder where the steps of `referee` wrote their files
       check_referee_outs.py --selftest
rc: 0 each file came to its end; 1 one did not, or is missing; 2 refused (no such folder, or a workflow or a program that is not to be read)"""
import ast
import contextlib
import glob
import io
import itertools
import os
import re
import shlex
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FLOW = os.path.join(os.path.dirname(HERE), ".github", "workflows", "hwprobe.yml")
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
import portable as P  # noqa: E402

STRING = r'"(?:[^"\\]|\\.)*"'
PRINTF = re.compile(r"(?<![\w])(printf|puts)\s*\(\s*((?:%s|PRI\w+|\s)+)((?:%s|[^\";])*?)\)\s*;\s*(return\b|_?exit\b)?" % (STRING, STRING))
ELSE = re.compile(r"\s*\}?\s*#?\s*else\b[^;]*")   # between two `printf` that stand in the arms of one `if` or `#if`
COMMENT = re.compile(r"(%s)|/\*.*?\*/|//[^\n]*" % STRING, re.S)
TURNS = re.compile(r"for\s*\(\s*\w+\s+(\w+)\s*=\s*0\s*;\s*\1\s*<\s*(\d+)\s*;\s*\1\+\+\s*\)")   # a loop in C whose turns can be read
ROW = re.compile(r"DIFF\b|%")           # how the line of one row begins, where a program prints one and returns
FIELD = re.compile(r"%%|%[-+ 0#]*[\d.*]*(?:hh|ll|[hlzjt])?([a-zA-Z])")


def refuse(why):
    sys.stderr.write("⛔ check_referee_outs: %s\n" % why)
    raise SystemExit(2)


def slurp(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        return f.read()


def pattern(fmt):
    """The lines that a format can print, as a regular expression. A `%s` that touches a letter before it adds nothing, or words behind a blank."""
    out, at = "", 0
    for m in FIELD.finditer(fmt):
        out += re.escape(fmt[at:m.start()]) + ("%" if m[0] == "%%" else r"(?:\s.*)?" if m[1] == "s" and fmt[:m.start()][-1:].isalnum() else ".*" if m[1] in "sc" else r" *-?[0-9a-fA-Fx.+-]+")
        at = m.end()
    return out + re.escape(fmt[at:])


def loops_at(text):
    """The heads of the loops in C whose body begins where `text` ends. An `if (...)` between them is stepped over; an `else` is not."""
    while text.rstrip().endswith(")"):
        text = text.rstrip()
        depth, i = 1, len(text) - 1
        while depth and i:
            i -= 1
            depth += (text[i] == ")") - (text[i] == "(")
        word = re.search(r"\w*\s*$", text[:i])
        if word[0].strip() in ("for", "while"):
            yield text[word.start():]
        elif word[0].strip() != "if":
            return
        text = text[:word.start()]
    if re.search(r"\bdo\s*$", text):
        yield "do"


def turns(name, text, at, back):
    """How often a program prints what stands at `at`: once, or as often as the loops around it turn. With a `return` behind it (`back`) a loop with braces
    ends there; one without them ends before the `return`."""
    text = re.sub(STRING + r"|'(?:[^'\\]|\\.)'", lambda m: "_" * len(m[0]), text[:at])
    depth, bodies, times = 0, [text], 1
    for i in () if back else range(len(text) - 1, -1, -1):
        depth += (text[i] == "}") - (text[i] == "{")
        if depth < 0:
            depth = 0
            bodies.append(text[:i])
    for head in itertools.chain.from_iterable(map(loops_at, bodies)):
        n = TURNS.fullmatch(head)
        if not n:
            refuse("%s prints its last line in a loop, and how often is not to be read: %s" % (name, " ".join(head.split())))
        times *= int(n[2])
    return times


def ends_of(programs):
    """({format: (how often it is printed, the program)} that may stand last, the same for the report of `--cpuid`), from {name: text}."""
    ends, report, before = {}, {}, []
    for name, text in sorted(programs.items()):
        if name.endswith(".c"):
            text = COMMENT.sub(lambda m: m[1] or re.sub(r"[^\n]", " ", m[0]), text)
            said, found = [], list(PRINTF.finditer(text))
            for m in found:
                fmt = "".join(s[1:-1] if s[0] == '"' else "d" for s in re.findall(STRING + r"|PRI\w+", m[2]))
                fmt = fmt.replace("%", "%%") if m[1] == "puts" else fmt
                said.append((re.sub(r"\\(.)", lambda e: {"n": "\n", "t": "\t"}.get(e[1], e[1]), fmt).rstrip("\n").rpartition("\n")[2], bool(m[4])))
            tail = len(found) - 1               # the last one, and those in the other arms of its `if`
            while tail > 0 and ELSE.fullmatch(text[found[tail - 1].end():found[tail].start()]):
                tail -= 1
            last = {i: (f, 1 if f.startswith("REFUSED") else turns(name, text, found[i].start(), back)) for i, (f, back) in enumerate(said) if (i >= tail or back or f.startswith("REFUSED")) and not ROW.match(f)}
            before += [(f, name) for i, (f, _) in enumerate(said) if i not in last]
            last = list(last.values())
        else:
            said, last = [], []
            for node in ast.walk(ast.parse(text)):
                for block in (getattr(node, k, None) for k in ("body", "orelse", "finalbody")):
                    for a, b in zip(block, block[1:]) if isinstance(block, list) else ():
                        arg = a.value.args[0] if isinstance(a, ast.Expr) and isinstance(a.value, ast.Call) and getattr(a.value.func, "id", "") == "print" and a.value.args else None
                        arg = arg.left if isinstance(arg, ast.BinOp) and isinstance(arg.op, ast.Mod) else None
                        if isinstance(b, ast.Return) and isinstance(arg, ast.Constant) and isinstance(arg.value, str):
                            last.append((arg.value, 1))
        if not [f for f, _ in last if f.strip() and not f.startswith("REFUSED")]:
            refuse("%s: no line is found that it prints last" % name)
        for f, times in last:
            if f.strip() and not f.startswith("cpuid"):
                if ends.get(f, (times,))[0] != times:
                    refuse("%s and %s both print %r last, one of them in a loop" % (ends[f][1], name, f))
                ends[f] = (times, name)
        report.update((f, (1, name)) for f, _ in said if f.startswith("cpuid"))
    for f, name in before:
        line = FIELD.sub(lambda m: "%" if m[0] == "%%" else "1", f)
        for e, (_, other) in ends.items() if f.strip() else ():
            if re.fullmatch(pattern(e), line):
                refuse("%s prints %r before its end, and %s prints such a line last: a file that stops there would be taken for a whole one" % (name, f, other))
    return ends, report


# How `hwprobe.yml` says when a step runs, and how a loop in a step passes over a word that this machine has not the processor for.
IF = re.compile(r"(?:\$\{\{ )?(?:(always\(\)|!cancelled\(\))|env\.(\w+) (==|!=) '(\w+)')(?: \}\})?")
PASS = re.compile(r"""if \[ \$(\w+) = (\w+) \] && \[ "\$(\w+)" != (\w+) \]; then [^\n]*?\bcontinue; fi""")
LOOP = re.compile(r"\bfor (\w+) in ([^;\n]*);\s*do\b|\b(?:while|until)\b[^\n]*?;\s*do\b|(?:^|;)\s*(done)\b", re.M)


def names_of(name, code):
    """[(the name of a file, [(variable, is or is not, value)] that must hold too)] of a name in a step's text `code`, one for each turn of the loops around its end."""
    around = []
    for m in LOOP.finditer(code):
        around = around[:-1] if m[3] else around + [(m[1], m[2] or "")]
    used = [(v, w) for v, w in around if v and re.search(r"\$(?:%s\b|\{%s\})" % (v, v), name)]
    out = []
    for words in itertools.product(*(shlex.split(w) for _, w in used)):
        turn, one = dict(zip((v for v, _ in used), words)), name
        for v, w in turn.items():
            one = re.sub(r"\$(?:%s\b|\{%s\})" % (v, v), lambda _: w, one)
        out.append((one, [(m[3], True, m[4]) for m in PASS.finditer(code) if turn.get(m[1]) == m[2]]))
    if any("$" in one for one, _ in out) or not out:
        refuse("hwprobe.yml writes %s, and what fills in the name is not to be read" % name)
    if around and re.search(r"\b(?:continue|break)\b", PASS.sub("", code)):
        refuse("hwprobe.yml writes %s in a loop that may end early in a way that is not read" % name)
    return out


def wanted(when, env):
    """Whether one of the steps that write a file ran on this machine."""
    return any(all((env.get(v, "") == value) == same for v, same, value in step) for step in when)


def writers(text):
    """({file: ("ends", "report" or "said", [what must hold in the environment, for each step that writes it])}, the Python programs that write one), from the
    job `referee` of hwprobe.yml."""
    job = re.search(r"^  referee:\n(.*?)(?=^  [\w-]+:\n|\Z)", text, re.M | re.S)
    if not job:
        refuse("hwprobe.yml has no job `referee`")
    files, programs = {}, set()
    for step in re.split(r"^      - ", job[1], flags=re.M)[1:]:
        code = "\n".join("" if ln.lstrip().startswith("#") else ln for ln in step.splitlines())
        when = re.search(r"^(?:        )?if: *(.*?) *$", code, re.M)
        ran = when and IF.fullmatch(when[1])
        for m in re.finditer(r"(?:>|\btee\b)\s*([^\s;|&)]*\.out)\b", code):
            before = re.split(r"\n|;|&&|\|", code[:m.start()])[-1].strip()
            if not re.fullmatch(r"[\w${}-]+\.out", m[1]):
                refuse("hwprobe.yml writes %s, and a plain name is read alone" % m[1])
            python = re.match(r"python3 (\w+\.py) ", before)
            if not (python or re.match(r"echo |\./[\w${}-]+(?: |$)", before)):
                refuse("hwprobe.yml writes %s by `%s`: a probe, a Python program or an `echo` is read" % (m[1], before[:80]))
            if when and not ran:
                refuse("hwprobe.yml writes %s in a step with `if: %s`, and that is not read" % (m[1], when[1]))
            if python:
                programs.add(python[1])
            kind = "said" if before.startswith("echo ") else "report" if "--cpuid" in before.split() else "ends"
            for name, turn in names_of(m[1], code[:m.start()]):
                if files.get(name, (kind,))[0] != kind:
                    refuse("hwprobe.yml writes %s in two ways" % name)
                files.setdefault(name, (kind, []))[1].append(([(ran[2], ran[3] == "==", ran[4])] if ran and ran[2] else []) + turn)
    if not files:
        refuse("no step of `referee` writes a file")
    return files, sorted(programs)


def judge(name, body, kind, ends, report):
    """What is wrong with one file, or ""."""
    lines = body.splitlines()
    if not body.strip():
        return "it is empty"
    if not body.endswith("\n"):
        return "its last line is cut off: %r" % lines[-1][-120:]
    mine = [(times, program) for p, times, program in ends + (report if kind == "report" else []) if p.fullmatch(lines[-1])]
    if kind == "said" or any(times == 1 for times, _ in mine):
        return ""
    for times, program in mine:
        got = sum(any(p.fullmatch(ln) for p, n, of in ends if (n, of) == (times, program)) for ln in lines)
        return "" if got >= times else "it does not come to an end; %s prints %d lines like its last one, %r, and %d stand here" % (program, times, lines[-1][:120], got)
    return "it does not come to an end; its last line is %r" % lines[-1][:120]


def known(text):
    """What `main` needs of the repository: the writers, and the two lists of patterns."""
    files, python = writers(text)
    here = [os.path.basename(p) for p in glob.glob(os.path.join(HERE, "*probe.c"))] + python
    ends, report = ends_of({n: slurp(os.path.join(HERE, n)) for n in here})
    return files, *([(re.compile(pattern(f)), *whose) for f, whose in some.items()] for some in (ends, report))


@P.finding_first
def main(top, knows=None, env=os.environ):
    if not os.path.isdir(top):
        refuse("%s is no folder" % top)
    files, ends, report = knows or known(slurp(FLOW))        # here, so that a refusal has a first line too
    there = sorted(f for f in os.listdir(top) if f.endswith(".out"))
    here = sorted(f for f, (_, when) in files.items() if wanted(when, env))
    faults = [(f, "a step that ran on this machine writes it, and it is not there") for f in here if f not in there]
    for f in there:
        why = judge(f, slurp(os.path.join(top, f)), files.get(f, ("ends",))[0], ends, report)
        faults += [(f, why)] if why else []
    for f, why in faults:
        print("⛔ %s: %s" % (f, why))
        P.first_line("hwprobe/" + f, why, "read the step of hwprobe.yml that writes it", len(faults) - 1)
    print("check_referee_outs: %d output files, %d faults; %d of the %d that hwprobe.yml names must be there on this machine; %d lines are known that a program prints last" % (
        len(there), len(faults), len(here), len(files), len(ends)))
    return 1 if faults else 0


# The lines of `packss_mm_probe`, which prints its last line once for each of two mnemonics (run 51787354468).
PAIR = ["VERDICT packsswb oracle (88 of 88)\n", "VERDICT packssdw mixed (model 0, oracle 45, of 88)\n"]
# The last lines of run 51761446901 (2026-12-25, both machines), one for each shape; and the last four, of runs 51776700464 and 51778703354, of files that no step uploads. They are a record, held against what is read from the programs.
SEEN = """rows 148 disagreements 1
rows 960 (fault 24, run 936) disagreements 0
rows 38 disagreements 0 skipped 2
rows 35 faulted 9 disagreements 0
lanes 3861 out 0
rows 60 (run 48, ud 4, pf 4, resumed 4) disagreements 0
rows 24 (run 8, gp 6, ud 6, pf 4) disagreements 2
lanes 9000 (exact 8000, claimed 900, halted 100 READ on 3 rc0 lines) out 0
rows 396 forms 12
rows 396 forms 12 faulted 4
exact mode: 3861 of 3861 lanes read, 3072 normal lanes differ from the canonical value
exact mode: 900 claimed lanes read, 700 differ from the canonical value
REFUSED: this processor lacks SHA-NI
REFUSED p_cvtsi2sd: the bytes at +10 are not the declared instruction
REFUSED p_mulps: the bytes at +28 are not the declared instruction
REFUSED: a control failed, so no store reading is evidence
REFUSED addps: byte 1 at its _at label is 58, not the declared 59 (0f 59 43 08)""".splitlines()


def selftest():
    bad = []

    def say(ok, what):
        print("  %s %s" % ("ok  " if ok else "⛔ FAIL", what))
        if not ok:
            bad.append(what)

    def refused(fn, *a):
        try:
            with contextlib.redirect_stderr(io.StringIO()) as err:
                fn(*a)
        except SystemExit as e:
            return err.getvalue() if e.code == 2 else ""
        return ""

    text = slurp(FLOW)
    knows = files, ends, report = known(text)
    unread = [s for s in SEEN if judge("x.out", "a row\n" + s + "\n", "ends", ends, report)]
    say(not unread, "each of the %d last lines that a run printed is read as an end%s" % (len(SEEN), "".join("; not %r" % s for s in unread)))
    kinds = [k for k, _ in files.values()]
    say(min(kinds.count(k) for k in ("ends", "report", "said")) > 0, "hwprobe.yml: %d files end, %d hold a report, %d are written by `echo`" % (kinds.count("ends"), kinds.count("report"), kinds.count("said")))
    asked = {v for _, when in files.values() for step in when for v, _, _ in step}
    all_of, none_of = dict.fromkeys(asked, "present"), dict.fromkeys(asked, "absent")
    must = {k: {f for f, (_, when) in files.items() if wanted(when, env)} for k, env in (("all", all_of), ("none", none_of), ("bare", {}))}
    say(must["all"] == set(files) and must["none"] < set(files) and must["none"] == must["bare"], "a machine that has all of %s must write each of the %d files, and one that has none %d, whether it says so or not" % (
        ", ".join(sorted(asked)), len(files), len(must["none"])))
    named = set(re.findall(r"^(?! *#).*?> *([\w-]+\.out)\b", text.partition("\n  legs-ran:")[0], re.M))
    say(named <= set(files), "each file that a line of `referee` writes by its name is among them%s" % "".join("; not " + n for n in sorted(named - set(files))))

    end, cpuid = SEEN[0] + "\n", "cpuid.07.ebx f1bf2fbb xcr0 000600e7  AVX512F=1 DQ=1 BW=1 VL=1 XCR0.SSE+AVX+K+ZMM=1 AVX2(control)=1\n"
    some = {k: next(f for f, (kind, when) in files.items() if kind == k and [] in when) for k in ("ends", "report", "said")}

    def run(change=None, env=all_of):
        """main's rc and output over a folder where each file that the machine `env` must write came to its end, but for what `change` does."""
        with tempfile.TemporaryDirectory(prefix="x86lean-outs-") as td:
            for f, (kind, when) in files.items():
                if not wanted(when, env):
                    continue
                with open(os.path.join(td, f), "w", encoding="utf-8") as h:
                    h.write({"ends": "brand Some Processor\nok   row 1\n" + end, "report": "REFUSED: this processor lacks SHA-NI\n", "said": "RAN Some Processor\n"}[kind])
            if change:
                change(td)
            with contextlib.redirect_stdout(io.StringIO()) as out:
                rc = main(td, knows, env)
            return rc, out.getvalue()

    def write(name, body):
        def go(td):
            with open(os.path.join(td, name), "w", encoding="utf-8") as h:
                h.write(body)
        return go
    rc, out = run()
    say(rc == 0 and "%d output files, 0 faults" % len(files) in out, "each file came to its end: rc 0")
    rc, out = run(env=none_of)
    say(rc == 0 and "%d output files, 0 faults; %d of the" % ((len(must["none"]),) * 2) in out, "a machine without them, and no file of a step that did not run there: rc 0")
    for what, find in (("a step that asks for the processor", lambda when: all(step for step in when)), ("each turn of a loop", lambda when: 0), ("a step that runs unless the job is cancelled", lambda when: 0)):
        names = [f for f, (_, when) in files.items() if find(when)] if what.startswith("a step that asks") else ["vexsild_plant-f.out", "designed_evexk_plant.out"] if "turn" in what else ["pk_plant.out", "mmx87.out"]
        hits = [run(lambda td: os.remove(os.path.join(td, f))) for f in names[:2]]
        say(len(hits) == 2 and all(rc == 1 and out.count("⛔") == 1 and "⛔ %s: a step that ran on this machine writes it" % f in out for f, (rc, out) in zip(names, hits)), "a file is missing that %s writes (%s): rc 1" % (what, ", ".join(names[:2])))
    say(run(write("of_no_step.out", "ok\n" + end))[0] == 0, "a file that no step names came to its end: rc 0")
    say(run(write("pk_plant.out", "controls: ok (88 packuswb rows)\n" + "ROW a\n".join(PAIR)))[0] == 0, "a program that prints its last line in a loop of two came to its end: rc 0")
    say(run(write(some["report"], cpuid))[0] == 0, "a report of `--cpuid` ends in a line of the report: rc 0")
    for what, name, body in (
            ("an empty file", some["ends"], ""), ("a file with one blank line", some["ends"], "\n"), ("an empty file that `echo` wrote", some["said"], ""), ("an empty report", some["report"], ""),
            ("a file that stops behind its head", some["ends"], "brand Some Processor\n"), ("behind a good row", some["ends"], "brand P\nok   row 1\n"),
            ("behind a row that disagrees", some["ends"], "DIFF row 2 got 1 want 0\n"), ("behind a report of the processor", some["ends"], cpuid),
            ("in its last line", some["ends"], "ok   row 1\n" + end[:-1]), ("in the middle of its last line", some["ends"], "ok   row 1\n" + end[:9] + "\n"),
            ("a line behind the end", some["ends"], end + "ok   row 9\n"), ("a row in the same line as the end", some["ends"], end[:-1] + "ok   row 9\n"), ("a file that no step names, and it stops", "of_no_step.out", "ok   row 1\n"),
            ("one of the two last lines of a loop", "pk_plant.out", "controls: ok (88 packuswb rows)\n" + PAIR[0]), ("a line that `bitstr` prints before its last one", "bitstr.out", "x86isa-rule agreement 10 of 12; rows where the rules differ 2, silicon took the SDM's value on 2\n")):
        rc, out = run(write(name, body))
        hit = [ln for ln in out.splitlines() if ln.startswith("⛔")]
        say(rc == 1 and len(hit) == 1 and hit[0].startswith("⛔ %s: " % name) and out.startswith("FAIL hwprobe/%s: " % name), "%s: rc 1, and that file alone is named" % what)
    rc, out = run(lambda td: os.remove(os.path.join(td, some["ends"])))
    say(rc == 1 and "⛔ %s: a step that ran on this machine writes it" % some["ends"] in out, "a file is missing that each machine writes: rc 1")
    rc, out = run(lambda td: [os.remove(os.path.join(td, f)) for f in os.listdir(td)], none_of)
    say(rc == 1 and out.count("⛔") == len(must["none"]), "an empty folder: rc 1, and each file that must be there is named")

    step = "      - name: x\n        run: |\n          "
    flow = "jobs:\n  referee:\n    steps:\n" + step
    say(writers(flow + "./a_probe > a.out; rc=$?\n" + step + "set +e\n          # ./b > b.out\n          ./c --cpuid > c.out\n  next:\n" + step + "./d > d.out\n")[0] == {"a.out": ("ends", [[]]), "c.out": ("report", [[]])}, "a comment writes nothing, and another job is not read")
    got = {w: writers(flow + "./a > a.out\n" + step.replace("run:", "if: %s\n        run:" % w) + "./b > b.out\n")[0]["b.out"][1] for w in ("env.X == 'present'", "env.X != 'present'", "${{ !cancelled() }}", "always()")}
    say([[wanted(when, env) for env in ({"X": "present"}, {"X": "absent"}, {})] for when in got.values()] == [[True, False, False], [False, True, True], [True] * 3, [True] * 3], "a file of a step with an `if:` must be there where the `if:` holds")
    both = step.replace("run:", "if: env.X == 'present'\n        run:") + "echo a > a.out\n" + step.replace("run:", "if: env.X != 'present'\n        run:") + "echo b > a.out\n"
    say([wanted(writers(flow + "true\n" + both)[0]["a.out"][1], {"X": x}) for x in ("present", "absent")] == [True, True], "a file that one of two steps writes, whichever runs, must be there")
    say("that is not read" in refused(writers, flow + "true\n" + step.replace("run:", "if: failure()\n        run:") + "./b > b.out\n"), "a step with an `if:` of another form is refused")
    loop = "for s in a b; do\n            if [ $s = b ] && [ \"$X\" != present ]; then echo no; continue; fi\n            for v in \"\" _p; do\n              gcc $v\n            done\n            ./x > d_$s.out; ./y > d_${s}_q.out\n          done\n          ./z > z.out\n"
    got = writers(flow + loop)[0]
    say({f: wanted(when, {}) for f, (_, when) in got.items()} == {"d_a.out": True, "d_a_q.out": True, "d_b.out": False, "d_b_q.out": False, "z.out": True} and wanted(got["d_b.out"][1], {"X": "present"}), "a loop writes a file for each of its words, but for a word that this machine passes over")
    say(sorted(writers(flow + "for s in a b; do for v in \"\" _p; do\n ./x > d_$s$v.out; done; done\n")[0]) == ["d_a.out", "d_a_p.out", "d_b.out", "d_b_p.out"], "a loop in a loop writes a file for each pair")
    for what, line in (("a name that no loop fills in", "./x > d_$s.out\n"), ("a loop over words that are worked out", "for s in $(ls); do\n ./x > d_$s.out; done\n"), ("a loop that has ended", "for s in a; do true; done; ./x > d_$s.out\n"),
                       ("a loop that may end early", "for s in a b; do test $s = a || break\n ./x > d_$s.out; done\n")):
        say("not to be read" in refused(writers, flow + line) or "not read" in refused(writers, flow + line), "%s is refused" % what)
    for what, line in (("a path", "./a > hwprobe/a.out"), ("a pipe into `tee`", "./a | tee a.out"), ("another program", "sort a > a.out"), ("two ways", "./a > a.out; echo x > a.out")):
        say(bool(refused(writers, flow + line + "\n")), "a file that is written by %s is refused" % what)
    say("no job `referee`" in refused(writers, text.replace("\n  referee:\n", "\n  other:\n")), "a workflow without the job is refused")
    say("writes a file" in refused(writers, flow + "true\n"), "and one where the job writes no file")
    say("prints last" in refused(ends_of, {"a_probe.c": 'int main(void) { printf("DIFF %d\\n", 1); return 1; }'}), "a program whose last line is that of a row is refused")
    got = ends_of({"a_probe.c": 'printf("ok %d\\n", 1); if (x) { printf("REFUSED: %s\\n", y); z(); } printf("DIFF a\\n"); return 1; printf("half; %" PRIu64 "%%\\n", n ? "a;b" : ""); return 0; printf("rows %zu\\n", n);}'})[0]
    say(sorted(got) == ["REFUSED: %s", "half; %d%%", "rows %zu"], "of a C program: its last line, one with a `return` behind it and a refusal, and no line of a row: %s" % sorted(got))
    got = ends_of({"a_probe.c": 'if (a) printf("ok row\\n"); else printf("no row\\n"); puts("REFUSED: 5%"); if (b) printf("V one %d\\n", b);\n  else if (c) { printf("V two\\n"); }\n  else { printf("V three\\n"); x = 1; }'})[0]
    say(sorted(got) == ["REFUSED: 5%%", "V one %d", "V three", "V two"], "of a C program: what `puts` says, and each arm of the last `if`, but not those of an earlier one: %s" % sorted(got))
    got = ends_of({"a.py": 'def f():\n    print("brand %s" % 1)\n    if x:\n        print("sum %d" % 2)\n        return 1\n    print("plant %d" % 3)\n    print("all %d" % 4)\n    return 0\n'})[0]
    say(sorted(got) == ["all %d", "sum %d"], "of a Python program: a line with a `return` behind it: %s" % sorted(got))
    got = ends_of({"a_probe.c": '#ifdef A\n  printf("one %d\\n", 1);\n#else\n  printf("two\\n");\n#endif\n  /* printf("three\\n"); */ return 0; // printf("four\\n");'})[0]
    say(sorted(got) == ["one %d", "two"], "of a C program: each arm of the last `#if`, and nothing of a comment: %s" % sorted(got))
    tail = 'if (n) { puts("{"); } %s { if (a) { b("}"); } if (n) printf("V %%s\\n", c); else { printf("W\\n"); d = \'}\'; }\n  }\n  return 0;'
    say(ends_of({"a_probe.c": tail % "for (int k = 0; k < 3; k++)"})[0] == {"V %s": (3, "a_probe.c"), "W": (3, "a_probe.c")} and ends_of({"a_probe.c": tail % "if (x)"})[0]["W"][0] == 1
        and ends_of({"a_probe.c": 'for (int i = 0; i < 2; i++) for (size_t k = 0; k < 4; k++) if (f(k)) printf("V\\n"); return 0;'})[0]["V"][0] == 8 and ends_of({"a_probe.c": 'for (int i = 0; i < 2; i++) { f(i); } printf("V\\n"); }'})[0]["V"][0] == 1
        and ends_of({"a_probe.c": 'for (int i = 0; i < n; i++) { if (f(i)) { printf("V\\n"); return 1; } } printf("W\\n"); }'})[0] == {"V": (1, "a_probe.c"), "W": (1, "a_probe.c")},
        "of a C program: how often a last line in a loop is printed")
    for head in ("for (size_t k = 0; k < n; k++)", "while (n--)", "do"):
        say("in a loop" in refused(ends_of, {"a_probe.c": tail % head}), "and a loop whose turns are not to be read is refused: %s" % head)
    say("one of them in a loop" in refused(ends_of, {"a_probe.c": tail % "for (int k = 0; k < 3; k++)", "b_probe.c": 'printf("W\\n"); return 0;'}), "two programs with one last line, one of them in a loop, are refused")
    for what, more in (("of its own", {}), ("of another program", {"b_probe.c": 'printf("sum %zu of %s\\n", n, s); return 0;'})):
        say("before its end" in refused(ends_of, {"a_probe.c": 'printf("sum %d of 3\\n", 1); f(); printf("' + ("sum %zu of %s" if not more else "all %d") + '\\n", n); return 0;', **more}), "a program that prints, before its end, a last line %s is refused" % what)
    print("✅ check_referee_outs selftest" if not bad else "⛔ check_referee_outs selftest: %d arm(s) red" % len(bad))
    return 1 if bad else 0


if __name__ == "__main__":
    P.strict_flags(__file__)
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    if len(sys.argv) != 2 or sys.argv[1].startswith("-"):
        sys.stderr.write(__doc__ + "\n")
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
