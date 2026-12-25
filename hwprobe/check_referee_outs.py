#!/usr/bin/env python3
"""hwprobe/check_referee_outs.py — D785 (row 559): every output file of the job `referee` came to its end.

A step of hwprobe.yml sends a probe's lines into a file, tests the program's exit code and prints parts of the file. A program whose output could not
be written ends with 0 all the same, and paris-gemini counted 45 files that could be empty, or stop in the middle, in a green job. This is the last step
of that job, and it asks one thing of each file, whatever the file is for (a reading, a plant, a refusal):

- it holds something, its last line is whole, and that line is one that a program prints LAST, or a refusal.
- it is there, if a step without an `if:` writes it.

Nothing is typed here about a file or a set. Which files there are, which step writes each and how, is read from hwprobe.yml. What a program prints last is
read from the programs: in each `*probe.c` the last `printf` or `puts` (all arms of its `if`), each one with a `return` or an `exit` behind it, and each refusal; in a Python program that
writes such a file, each `print` with a `return` behind it. A line of one row (`DIFF`, or a word that the program fills in) is no end. A file that is
written by `--cpuid` may end in a line of that report, and no other file may. A file that a step writes with `echo` is asked for one word alone: legs_ran.py reads those.

NOT ASKED: what a file says. How many rows disagree is asked by the step that writes it. A program that prints two such lines may stop between them unseen
(`bitstr`, and a report of `--cpuid`). A file that a step WITH an `if:` writes may be missing, since the step may not have run: legs_ran.py asks that of the ten
sets that a processor may refuse.

usage: check_referee_outs.py DIR        DIR is the folder where the steps of `referee` wrote their files
       check_referee_outs.py --selftest
rc: 0 each file came to its end; 1 one did not, or is missing; 2 refused (no such folder, or a workflow or a program that is not to be read)"""
import ast
import contextlib
import glob
import io
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FLOW = os.path.join(os.path.dirname(HERE), ".github", "workflows", "hwprobe.yml")
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
import portable as P  # noqa: E402

STRING = r'"(?:[^"\\]|\\.)*"'
PRINTF = re.compile(r"(?<![\w])(printf|puts)\s*\(\s*((?:%s|PRI\w+|\s)+)((?:%s|[^\";])*?)\)\s*;\s*(return\b|_?exit\b)?" % (STRING, STRING))
ELSE = re.compile(r"\s*\}?\s*else\b[^;]*")       # between two `printf` that stand in the arms of one `if`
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


def ends_of(programs):
    """({format: the program} that may stand last, the same for the report of `--cpuid`), from {name: text}."""
    ends, report = {}, {}
    for name, text in sorted(programs.items()):
        if name.endswith(".c"):
            said, found = [], list(PRINTF.finditer(text))
            for m in found:
                fmt = "".join(s[1:-1] if s[0] == '"' else "d" for s in re.findall(STRING + r"|PRI\w+", m[2]))
                fmt = fmt.replace("%", "%%") if m[1] == "puts" else fmt
                said.append((re.sub(r"\\(.)", lambda e: {"n": "\n", "t": "\t"}.get(e[1], e[1]), fmt).rstrip("\n").rpartition("\n")[2], bool(m[4])))
            tail = len(found) - 1               # the last one, and those in the other arms of its `if`
            while tail > 0 and ELSE.fullmatch(text[found[tail - 1].end():found[tail].start()]):
                tail -= 1
            last = [f for i, (f, back) in enumerate(said) if (i >= tail or back or f.startswith("REFUSED")) and not ROW.match(f)]
        else:
            said, last = [], []
            for node in ast.walk(ast.parse(text)):
                for block in (getattr(node, k, None) for k in ("body", "orelse", "finalbody")):
                    for a, b in zip(block, block[1:]) if isinstance(block, list) else ():
                        arg = a.value.args[0] if isinstance(a, ast.Expr) and isinstance(a.value, ast.Call) and getattr(a.value.func, "id", "") == "print" and a.value.args else None
                        arg = arg.left if isinstance(arg, ast.BinOp) and isinstance(arg.op, ast.Mod) else None
                        if isinstance(b, ast.Return) and isinstance(arg, ast.Constant) and isinstance(arg.value, str):
                            last.append(arg.value)
        if not [f for f in last if f.strip() and not f.startswith("REFUSED")]:
            refuse("%s: no line is found that it prints last" % name)
        ends.update((f, name) for f in last if f.strip() and not f.startswith("cpuid"))
        report.update((f, name) for f, _ in said if f.startswith("cpuid"))
    return ends, report


def writers(text):
    """({file: ("ends", "report" or "said", a step without an `if:` writes it)}, the Python programs that write one), from the job `referee` of hwprobe.yml."""
    job = re.search(r"^  referee:\n(.*?)(?=^  [\w-]+:\n|\Z)", text, re.M | re.S)
    if not job:
        refuse("hwprobe.yml has no job `referee`")
    files, programs = {}, set()
    for step in re.split(r"^      - ", job[1], flags=re.M)[1:]:
        code = "\n".join("" if ln.lstrip().startswith("#") else ln for ln in step.splitlines())
        always = not re.search(r"^(?:        )?if:", code, re.M)
        for m in re.finditer(r"(?:>|\btee\b)\s*([^\s;|&)]*\.out)\b", code):
            before = re.split(r"\n|;|&&|\|", code[:m.start()])[-1].strip()
            if not re.fullmatch(r"[\w${}-]+\.out", m[1]):
                refuse("hwprobe.yml writes %s, and a plain name is read alone" % m[1])
            python = re.match(r"python3 (\w+\.py) ", before)
            if not (python or re.match(r"echo |\./[\w${}-]+(?: |$)", before)):
                refuse("hwprobe.yml writes %s by `%s`: a probe, a Python program or an `echo` is read" % (m[1], before[:80]))
            if python:
                programs.add(python[1])
            kind = "said" if before.startswith("echo ") else "report" if "--cpuid" in before.split() else "ends"
            if "$" not in m[1]:
                if files.get(m[1], (kind,))[0] != kind:
                    refuse("hwprobe.yml writes %s in two ways" % m[1])
                files[m[1]] = (kind, always or files.get(m[1], (kind, False))[1])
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
    if kind == "said" or any(p.fullmatch(lines[-1]) for p in ends + (report if kind == "report" else [])):
        return ""
    return "it does not come to an end; its last line is %r" % lines[-1][:120]


def known(text):
    """What `main` needs of the repository: the writers, and the two lists of patterns."""
    files, python = writers(text)
    here = [os.path.basename(p) for p in glob.glob(os.path.join(HERE, "*probe.c"))] + python
    ends, report = ends_of({n: slurp(os.path.join(HERE, n)) for n in here})
    return files, [re.compile(pattern(f)) for f in ends], [re.compile(pattern(f)) for f in report]


@P.finding_first
def main(top, knows):
    if not os.path.isdir(top):
        refuse("%s is no folder" % top)
    files, ends, report = knows
    there = sorted(f for f in os.listdir(top) if f.endswith(".out"))
    faults = [(f, "a step without an `if:` writes it, and it is not there") for f, (_, always) in sorted(files.items()) if always and f not in there]
    for f in there:
        why = judge(f, slurp(os.path.join(top, f)), files.get(f, ("ends",))[0], ends, report)
        faults += [(f, why)] if why else []
    for f, why in faults:
        print("⛔ %s: %s" % (f, why))
        P.first_line("hwprobe/" + f, why, "read the step of hwprobe.yml that writes it", len(faults) - 1)
    print("check_referee_outs: %d output files, %d faults; %d of the %d that hwprobe.yml names must be there on each machine; %d lines are known that a program prints last" % (
        len(there), len(faults), sum(a for _, a in files.values()), len(files), len(ends)))
    return 1 if faults else 0


# The last lines of run 51761446901 (2026-12-25, both machines), one for each shape; and the last five, of runs 51776700464 and 51778703354, of files that no step uploads. They are a record, held against what is read from the programs.
SEEN = """rows 148 disagreements 1
rows 960 (fault 24, run 936) disagreements 0
rows 38 disagreements 0 skipped 2
rows 35 faulted 9 disagreements 0
lanes 3861 out 0
rows 60 (run 48, ud 4, pf 4, resumed 4) disagreements 0
rows 24 (run 8, gp 6, ud 6, pf 4) disagreements 2
lanes 9000 (exact 8000, claimed 900, halted 100 READ on 3 rc0 lines) out 0
x86isa-rule agreement 10 of 12; rows where the rules differ 2, silicon took the SDM's value on 2
rows 396 forms 12
rows 396 forms 12 faulted 4
exact mode: 3861 of 3861 lanes read, 3072 normal lanes differ from the canonical value
exact mode: 900 claimed lanes read, 700 differ from the canonical value
REFUSED: this processor lacks SHA-NI
REFUSED p_cvtsi2sd: the bytes at +10 are not the declared instruction
REFUSED p_mulps: the bytes at +28 are not the declared instruction
REFUSED: a control failed, so no store reading is evidence
VERDICT packssdw model (88 of 88)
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
    say(min(kinds.count(k) for k in ("ends", "report", "said")) > 0 and len({a for _, a in files.values()}) == 2, "hwprobe.yml: %d files end, %d hold a report, %d are written by `echo`; %d are written on each machine" % (
        kinds.count("ends"), kinds.count("report"), kinds.count("said"), sum(a for _, a in files.values())))
    named = set(re.findall(r"^(?! *#).*?> *([\w-]+\.out)\b", text.partition("\n  legs-ran:")[0], re.M))
    say(named <= set(files), "each file that a line of `referee` writes by its name is among them%s" % "".join("; not " + n for n in sorted(named - set(files))))

    end, cpuid = SEEN[0] + "\n", "cpuid.07.ebx f1bf2fbb xcr0 000600e7  AVX512F=1 DQ=1 BW=1 VL=1 XCR0.SSE+AVX+K+ZMM=1 AVX2(control)=1\n"
    some = {k: next(f for f, (kind, a) in files.items() if kind == k and (a or k != "ends")) for k in ("ends", "report", "said")}

    def run(change=None):
        """main's rc and output over a folder where each file that must be there came to its end, but for what `change` does."""
        with tempfile.TemporaryDirectory(prefix="x86lean-outs-") as td:
            for f, (kind, _) in files.items():
                with open(os.path.join(td, f), "w", encoding="utf-8") as h:
                    h.write({"ends": "brand Some Processor\nok   row 1\n" + end, "report": "REFUSED: this processor lacks SHA-NI\n", "said": "RAN Some Processor\n"}[kind])
            if change:
                change(td)
            with contextlib.redirect_stdout(io.StringIO()) as out:
                rc = main(td, knows)
            return rc, out.getvalue()

    def write(name, body):
        def go(td):
            with open(os.path.join(td, name), "w", encoding="utf-8") as h:
                h.write(body)
        return go
    rc, out = run()
    say(rc == 0 and "%d output files, 0 faults" % len(files) in out, "each file came to its end: rc 0")
    for f in [f for f, (_, a) in files.items() if not a][:1]:
        say(run(lambda td: os.remove(os.path.join(td, f)))[0] == 0, "a file is missing that a step with an `if:` writes: rc 0")
    say(run(write("of_a_loop.out", "ok\n" + end))[0] == 0, "a file whose name a loop fills in came to its end: rc 0")
    say(run(write(some["report"], cpuid))[0] == 0, "a report of `--cpuid` ends in a line of the report: rc 0")
    for what, name, body in (
            ("an empty file", some["ends"], ""), ("a file with one blank line", some["ends"], "\n"), ("an empty file that `echo` wrote", some["said"], ""), ("an empty report", some["report"], ""),
            ("a file that stops behind its head", some["ends"], "brand Some Processor\n"), ("behind a good row", some["ends"], "brand P\nok   row 1\n"),
            ("behind a row that disagrees", some["ends"], "DIFF row 2 got 1 want 0\n"), ("behind a report of the processor", some["ends"], cpuid),
            ("in its last line", some["ends"], "ok   row 1\n" + end[:-1]), ("in the middle of its last line", some["ends"], "ok   row 1\n" + end[:9] + "\n"),
            ("a line behind the end", some["ends"], end + "ok   row 9\n"), ("a row in the same line as the end", some["ends"], end[:-1] + "ok   row 9\n"), ("a file of a loop that stops", "of_a_loop.out", "ok   row 1\n")):
        rc, out = run(write(name, body))
        hit = [ln for ln in out.splitlines() if ln.startswith("⛔")]
        say(rc == 1 and len(hit) == 1 and hit[0].startswith("⛔ %s: " % name) and out.startswith("FAIL hwprobe/%s: " % name), "%s: rc 1, and that file alone is named" % what)
    rc, out = run(lambda td: os.remove(os.path.join(td, some["ends"])))
    say(rc == 1 and "⛔ %s: a step without an `if:` writes it" % some["ends"] in out, "a file is missing that each machine writes: rc 1")
    rc, out = run(lambda td: [os.remove(os.path.join(td, f)) for f in os.listdir(td)])
    say(rc == 1 and out.count("⛔") == sum(a for _, a in files.values()), "an empty folder: rc 1, and each file that must be there is named")

    step = "      - name: x\n        run: |\n          "
    flow = "jobs:\n  referee:\n    steps:\n" + step
    say(writers(flow + "./a_probe > a.out; rc=$?\n" + step + "set +e\n          # ./b > b.out\n          ./c --cpuid > c.out\n  next:\n" + step + "./d > d.out\n")[0] == {"a.out": ("ends", True), "c.out": ("report", True)}, "a comment writes nothing, and another job is not read")
    say(writers(flow + "./a > a.out\n" + step.replace("run:", "if: env.X == 'present'\n        run:") + "./b > b.out\n")[0]["b.out"] == ("ends", False), "a file of a step with an `if:` need not be there")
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
    print("✅ check_referee_outs selftest" if not bad else "⛔ check_referee_outs selftest: %d arm(s) red" % len(bad))
    return 1 if bad else 0


if __name__ == "__main__":
    P.strict_flags(__file__)
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    if len(sys.argv) != 2 or sys.argv[1].startswith("-"):
        sys.stderr.write(__doc__ + "\n")
        sys.exit(2)
    sys.exit(main(sys.argv[1], known(slurp(FLOW))))
