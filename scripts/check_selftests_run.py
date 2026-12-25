#!/usr/bin/env python3
"""EVERY SELF-TEST THAT THIS REPOSITORY HOLDS IS RUN BY A WORKFLOW, or stands below with the reason why not (D760, item 73).

WHY. On 2026-12-24 a reader found twelve self-tests that no workflow ran. Nine passed when they were run at last. Three open files that
git does not hold, and with those files two of the three were RED, since nobody knew when: vectors had been added and the counts had not
moved with them. A self-test that nothing runs says nothing, and reads like one that does.

HAS A SELF-TEST: a tracked `.py` whose syntax tree has a function `selftest` or `self_test` (`cmd_` before it or not), or holds the word `--selftest` or
`--self-test` as a string of its own, wherever it stands, but for a list that names another script or `sys.executable` before it: that runs ANOTHER
one's. A tracked `.sh` that compares with the word, on either side, or has it in a `case`. A file named `*_redprobe` or `*_selftest` is one as a
whole: it knows no flag. A comment or a docstring is none.
IS RUN: a command of a workflow that begins with `python3`, `sh`, `bash` or `./` (comments and step names taken out) names the file and then the flag
or the subcommand `selftest`; for a file that is one as a whole, the file alone. A command whose failure the shell passes over does not count: one with
`&&`, `|`, `&` or `||` behind it, but for `|| rc=$?`, `|| exit` and `|| {`. A line with `if false`, `if: false`, `false &&` or `true ||` is refused
wherever it stands. What is NOT asked: whether the step's job runs (another `if:`, a path filter), what is done with an `rc`, and whether the self-test
is a good one. A step with a `working-directory:` names its file in another way, so it does not count: that errs to the red side.

    check_selftests_run.py              rc 0 · rc 1 a self-test that nothing runs, or an entry below that has nothing to excuse
    check_selftests_run.py --selftest
"""
import ast
import os
import re
import subprocess
import sys

if __name__ == "__main__":
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from portable import strict_flags, utf8_stdio
    utf8_stdio()
    strict_flags(__file__)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FLAG = re.compile(r"--self-?test\Z")
BARE = ("scripts/scratch.py",)          # its main path IS its self-test, and it knows no flag
RUN_INPUT = "it reads files of run/, which git does not hold (a run of the differential makes them); without them it says so and ends with rc 2"
WHOLE = re.compile(r"_(redprobe|selftest)\.(py|sh)\Z")     # so is that of each file with such a name
ORACLE = "it runs ACL2 x86isa, which no workflow builds (the head of ci.yml says so); "
EXCUSED = {
    "hwprobe/cvt2si_reach.py": RUN_INPUT,
    "hwprobe/packed_reach.py": RUN_INPUT,
    "hwprobe/sqrt_reach.py": RUN_INPUT,
    "hwprobe/reach_table.py": "two of its three arms read run/reach_streams.out, not in git; CI runs the third, --selftest-static",
    "hwprobe/evexpins.py": "a class and no script: its method runs as the --selftest of the generators that import it, and CI runs those",
    "hwprobe/draw_env.sh": "it hands the flag on to the script that it wraps",
    "scripts/oracle_availability.py": ORACLE + "its arms on the parser run first, and CI plants faults in them: oa_parse_redprobe.py",
    "scripts/check_driver_cr4.py": ORACLE + "its arms on the parser stand behind that run, and CI drives them without it: cr4_parse_redprobe.py",
    "scripts/p2_batch_size.py": "it times Lean, and its arms are about the clock of the box; CI runs --check, which reads its inputs",
}


def has_selftest(path, text):
    if WHOLE.search(path):
        return True
    if path.endswith(".sh"):
        word = r"[\"']?--self-?test(?![\w-])[\"']?"
        return any(re.search(rf"=\s*{word}|(?<![\w-]){word}\s*!?=|^\s*\(?([\w-]+\|)*{word}(\|[\w-]+)*\)", ln) for ln in text.splitlines() if not ln.lstrip().startswith("#"))
    try:
        tree = ast.parse(text)
    except SyntaxError:
        return True                     # it cannot be read, so it is asked for
    flag = lambda n: isinstance(n, ast.Constant) and isinstance(n.value, str) and FLAG.match(n.value)
    script = lambda n: isinstance(n, ast.Constant) and isinstance(n.value, str) and n.value.endswith((".py", ".sh")) or isinstance(n, ast.Attribute) and n.attr == "executable"
    others = {id(e) for n in ast.walk(tree) if isinstance(n, ast.List) for i, e in enumerate(n.elts) if any(map(script, n.elts[:i]))}
    return any((isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name in ("selftest", "self_test", "cmd_selftest", "cmd_self_test"))
               or (flag(n) and id(n) not in others) for n in ast.walk(tree))


START = re.compile(r"\s*(- )?(run:\s*)?(\w+=\S*\s+)*((python3|bash|sh)\s|\./)")
KEPT = re.compile(r"\s*(rc=\$\?|exit\b|\{)")
DEAD = re.compile(r"(?<![\w-])(if:?\s*(\$\{\{\s*)?false(?![\w-])|false\s*&&|true\s*\|\|)")


def lines_of(workflows):
    """The workflows' lines without comments and step names, a line that goes on with a backslash made one."""
    for text in workflows:
        text = re.sub(r"(?m)(^|[ \t])#.*$|^[ \t]*(- )?name:.*$", "", text)
        yield from re.sub(r"\\\n[ \t]*", " ", text).splitlines()


def commands(workflows):
    """The commands that begin with a program that runs a script, but for those whose failure ends nothing."""
    out = []
    for ln in lines_of(workflows):
        part = re.split(r"(&&|\|\||[;|&])", re.sub(r"\d*>&\d|&>", ">", ln)) + ["", ""]
        for c, sep, then in zip(part[::2], part[1::2], part[2::2]):
            if START.match(c) and (sep in ("", ";") or sep == "||" and KEPT.match(then)):
                out.append(c)
    return out


def is_run(path, cmds, bare=False):
    name = re.compile(r"(?<![\w./-])(?:\./)?" + re.escape(path) + r"(?![\w.-])(.*)")
    for c in cmds:
        m = name.search(c)
        if m and (bare or re.search(r"(?<![\w-])(--self-?test|selftest)(?![\w-])", m[1])):
            return True
    return False


def judge(files, workflows, bare, excused):
    """(what is wrong, the files that have a self-test)"""
    cmds, bad = commands(workflows), [f"a workflow's line never runs what stands on it: {ln.strip()[:120]}" for ln in lines_of(workflows) if DEAD.search(ln)]
    have = [p for p, t in sorted(files.items()) if has_selftest(p, t)]
    for p in have:
        run = is_run(p, cmds, p in bare or WHOLE.search(p))
        if not run and p not in excused:
            bad.append(f"{p}: its self-test is run by no workflow: name it in one, or say in EXCUSED why not")
        if run and p in excused:
            bad.append(f"{p}: a workflow runs its self-test, so its excuse has nothing to excuse: take it out")
    bad += [f"{p}: excused here, and no tracked file of that name has a self-test: take it out" for p in excused if p not in have]
    return bad, have


def selftest():
    py, flag = "def selftest():\n    return 0\n", 'import sys\nif "--selftest" in sys.argv:\n    pass\n'
    wf = "      - run: |\n          python3 scripts/a.py --selftest\n"
    arms = [  # what, files, workflow, bare, excused, how many are wrong
        ("control: it is run", {"scripts/a.py": py}, wf, (), {}, 0),
        ("no workflow names it", {"scripts/b.py": py}, wf, (), {}, 1),
        ("a flag and no function of that name", {"scripts/b.py": flag}, wf, (), {}, 1),
        ("the other spelling", {"scripts/b.py": flag.replace("selftest", "self-test")}, wf, (), {}, 1),
        ("a method counts as a function", {"scripts/b.py": "class A:\n    def selftest(self): pass\n"}, wf, (), {}, 1),
        ("argparse's flag", {"scripts/b.py": 'ap.add_argument("--self-test", action="store_true")\n'}, wf, (), {}, 1),
        ("a script that runs another's", {"scripts/b.py": 'run(["python3", "scripts/a.py", "--selftest"])\nrun([sys.executable, A, "--selftest"])\n'}, wf, (), {}, 0),
        ("the whole argv compared", {"scripts/b.py": 'if sys.argv[1:] == ["--selftest"]:\n    pass\n'}, wf, (), {}, 1),
        ("flags in a tuple that another module reads", {"scripts/b.py": 'FLAGS = ("--check", "--selftest")\n'}, wf, (), {}, 1),
        ("a subcommand's function", {"scripts/b.py": "def cmd_selftest(_a):\n    return 0\n"}, wf, (), {}, 1),
        ("a file that is one as a whole", {"scripts/b_redprobe.py": "x = 1\n", "scripts/c_selftest.sh": "x=1\n"}, wf, (), {}, 2),
        ("and it is run by its name alone", {"scripts/b_redprobe.py": "x = 1\n"}, "run: python3 scripts/b_redprobe.py\n", (), {}, 0),
        ("a shell script that runs another's", {"scripts/b.sh": "python3 scripts/a.py --selftest\n"}, wf, (), {}, 0),
        ("a comment that names the flag is no self-test", {"scripts/b.py": "# --selftest\nx = 1\n"}, wf, (), {}, 0),
        ("a docstring that names it is none", {"scripts/b.py": '"""b.py --selftest runs it"""\n'}, wf, (), {}, 0),
        ("a file that does not parse is asked for", {"scripts/b.py": "def (\n"}, wf, (), {}, 1),
        ("the workflow names it without the flag", {"scripts/a.py": py}, "run: python3 scripts/a.py\n", (), {}, 1),
        ("the flag belongs to the next command", {"scripts/a.py": py}, "run: python3 scripts/a.py && python3 scripts/c.py --selftest\n", (), {}, 1),
        ("the line is a comment", {"scripts/a.py": py}, "# python3 scripts/a.py --selftest\n", (), {}, 1),
        ("a comment behind the command", {"scripts/a.py": py}, "run: python3 scripts/a.py  # --selftest\n", (), {}, 1),
        ("the line goes on", {"scripts/a.py": py}, "python3 scripts/a.py \\\n    --selftest\n", (), {}, 0),
        ("a step's name is no command", {"scripts/a.py": py}, "- name: python3 scripts/a.py --selftest\n  run: true\n", (), {}, 1),
        ("nor is an echo", {"scripts/a.py": py}, "run: echo python3 scripts/a.py --selftest\n", (), {}, 1),
        ("nor another program that is given the line", {"scripts/a.py": py}, "run: grep -F python3 scripts/a.py --selftest\n", (), {}, 1),
        ("nor `env` with an echo", {"scripts/a.py": py}, "run: env X=1 echo python3 scripts/a.py --selftest\n", (), {}, 1),
        ("nor the shell's `:`", {"scripts/a.py": py}, "run: : python3 scripts/a.py --selftest\n", (), {}, 1),
        ("behind a variable of its own", {"scripts/a.py": py}, "run: X=1 python3 scripts/a.py --selftest\n", (), {}, 0),
        ("behind another command", {"scripts/a.py": py}, "rc=0; python3 scripts/a.py --selftest > a.out 2>&1 || rc=$?\n", (), {}, 0),
        ("its failure is kept by an exit", {"scripts/a.py": py}, "python3 scripts/a.py --selftest || exit 1\n", (), {}, 0),
        ("before another command", {"scripts/a.py": py}, "python3 scripts/a.py --selftest; ls\n", (), {}, 0),
        ("its failure is passed over", {"scripts/a.py": py}, "python3 scripts/a.py --selftest || true\n", (), {}, 1),
        ("its failure is passed over by `&&`", {"scripts/a.py": py}, "python3 scripts/a.py --selftest && ls\n", (), {}, 1),
        ("its failure is lost in a pipe", {"scripts/a.py": py}, "python3 scripts/a.py --selftest | tail -1\n", (), {}, 1),
        ("it is left in the background", {"scripts/a.py": py}, "python3 scripts/a.py --selftest &\n", (), {}, 1),
        ("behind `if false`, on one line", {"scripts/a.py": py}, "if false; then python3 scripts/a.py --selftest; fi\n", (), {}, 2),
        ("and on two", {"scripts/a.py": py}, "if false; then\n  python3 scripts/a.py --selftest\nfi\n", (), {}, 1),
        ("a step with `if: false`", {"scripts/a.py": py}, "- if: ${{ false }}\n  run: python3 scripts/a.py --selftest\n", (), {}, 1),
        ("behind `true ||`", {"scripts/a.py": py}, "run: true || python3 scripts/a.py --selftest\n", (), {}, 1),
        ("behind `false &&`", {"scripts/a.py": py}, "run: false && python3 scripts/a.py --selftest\n", (), {}, 1),
        ("a word that only holds `false`", {"scripts/a.py": py}, wf + "if: x == 'false-y'\nfail-fast: false\n", (), {}, 0),
        ("a subcommand", {"scripts/a.py": py}, "run: python3 scripts/a.py selftest\n", (), {}, 0),
        ("a longer name is another file", {"scripts/a.py": py}, "run: python3 scripts/a.py.bak --selftest\nrun: python3 x/scripts/a.py --selftest\n", (), {}, 1),
        ("a shell script", {"scripts/a.sh": "if [ x = --selftest ]; then :; fi\n"}, wf, (), {}, 1),
        ("a shell script with a case", {"scripts/a.sh": "case $1 in\n  -t|--selftest) t ;;\nesac\n"}, wf, (), {}, 1),
        ("a shell script, the word first", {"scripts/a.sh": 'if [ "--selftest" = "$1" ]; then :; fi\n'}, wf, (), {}, 1),
        ("a case with its opening bracket", {"scripts/a.sh": "case $1 in\n  (--selftest) t ;;\nesac\n"}, wf, (), {}, 1),
        ("a pattern in a shell script is no case", {"scripts/a.sh": "m = re.match(r'(x --selftest)?')\n"}, wf, (), {}, 0),
        ("a shell script, run", {"scripts/a.sh": "if [ x = --selftest ]; then :; fi\n"}, "run: ./scripts/a.sh --selftest\n", (), {}, 0),
        ("a bare one, run", {"scripts/a.py": py}, "run: python3 scripts/a.py\n", ("scripts/a.py",), {}, 0),
        ("an excuse", {"scripts/b.py": py}, wf, (), {"scripts/b.py": "why"}, 0),
        ("an excuse for one that is run", {"scripts/a.py": py}, wf, (), {"scripts/a.py": "why"}, 1),
        ("an excuse for a file that is gone", {"scripts/a.py": py}, wf, (), {"scripts/b.py": "why"}, 1),
    ]
    red = 0
    for what, files, w, bare, excused, want in arms:
        got = judge(files, [w], bare, excused)[0]
        print(("  ✔ " if len(got) == want else "  ⛔ ") + what + ("" if len(got) == want else f"   GOT {got}"))
        red += len(got) != want
    print(f"check_selftests_run selftest: {'PASS' if not red else 'FAIL'} ({len(arms)} arms, {red} red)")
    return 1 if red else 0


def main():
    if sys.argv[1:]:
        if sys.argv[1:] == ["--selftest"]:
            return selftest()
        print(f"⛔ check_selftests_run REFUSED: it knows --selftest alone, not {' '.join(sys.argv[1:])}: nothing was checked")
        return 2
    names = subprocess.run(["git", "ls-files", "-z", "*.py", "*.sh", ".github/workflows/*.yml"], cwd=ROOT, capture_output=True, check=True).stdout.decode("utf-8").split("\0")
    text = {}
    for p in filter(None, names):
        with open(os.path.join(ROOT, p), encoding="utf-8") as fh:
            text[p] = fh.read()
    workflows = [t for p, t in text.items() if p.endswith(".yml")]
    files = {p: t for p, t in text.items() if not p.endswith(".yml")}
    bad, have = judge(files, workflows, BARE, EXCUSED)
    if not have or not workflows:
        print(f"⛔ check_selftests_run REFUSED: {len(have)} self-tests and {len(workflows)} workflows read: nothing was checked")
        return 2
    for b in bad:
        print("⛔ " + b)
    cmds = commands(workflows)
    print(f"check_selftests_run: {'CLEAN' if not bad else 'FAIL'} — {len(have)} of {len(files)} tracked scripts have a self-test, "
          f"{sum(is_run(p, cmds, p in BARE or WHOLE.search(p)) for p in have)} run by one of {len(workflows)} workflows, {len(EXCUSED)} excused by name")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
