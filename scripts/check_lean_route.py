#!/usr/bin/env python3
"""NO SCRIPT IN THIS REPOSITORY STARTS A LEAN ELABORATION EXCEPT THROUGH `lean_route` (desk MB).

⛔ WHY A GATE AND NOT ONLY A RULE. The fleet's never-bare-lake rule (2026-08-06, after two OOM
incidents in one morning) was law for five weeks while 19 call sites in 14 scripts here called `lake` directly,
because the rule lived in files a script author does not read while writing a subprocess call.
The rule is now in CLAUDE.md; THIS is where the next author meets it — as a red naming the line.

WHAT IS AN OFFENDER, read from the SOURCE and never by running it (a census that invokes is not
read-only — `check_flag_strictness.py` records the incident):
  Python, from the syntax tree:
    * a list/tuple literal opening "lake", "build"           — `lake build …`
    * a list/tuple literal opening "lake", "env", "lean"     — `lake env lean FILE …`
    * a string (plain or f-string) opening `lake build` / `lake env lean`   — shell=True forms
    * a string naming `.elan/bin/lake`                         — the binary by path
  Shell, per code line (a line whose first non-blank character is `#` is a comment):
    * `lake build` or `lake env lean` in command position (line start, or after `exec`, `;`, `&&`,
      `||`, `|`, `(`, `{`, `then`, `do`, `$(`)

EXEMPT, AND PRINTED AS EXEMPT (a tool with no concept of "not applicable" hides what it skipped):
  * `lake env lean --version`         — elaborates nothing
  * `lake env <path to a binary> …`   — compiled code, not an elaboration; peaks measured
                                        2026-09-14 at 0.35 GB (axioms) and 1.19 GB (diff emit;
                                        6.1 GB on 2026-12-26, with 205,972 cases)
  * `scripts/lean_route.py`           — the door itself
  * `scripts/check_lean_route.py`     — this gate: its selftest fixtures ARE the offending shapes
  * `.github/workflows/*.yml`         — a CI runner has no wrapper and one job; not scanned

⚠️ WHAT THIS GATE DOES NOT CLAIM: a command assembled at run time from pieces that are not
literals (`[LAKE] + sub`) is invisible to it. Nothing here does that today; the population it
reads is every tracked `.py` and `.sh` in the repository, and the count is printed.
"""
import ast
import os
import re
import subprocess
import sys
import tempfile

import portable

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
DOOR = "scripts/lean_route.py"
# the door, and this gate (whose selftest fixtures are the offending shapes, as strings)
BY_NAME = (DOOR, "scripts/check_lean_route.py")

if __name__ == "__main__":
    sys.path.insert(0, HERE)
    from portable import strict_flags, utf8_stdio
    utf8_stdio()
    strict_flags(__file__)

# ⛔ ROW 70: A LEADING RUN OF WRAPPERS IS SKIPPED BEFORE `lake` IS MATCHED. Until 2026-11-15 a call in command position
# was matched only when `lake` was its FIRST word, so `/usr/bin/time -v lake build`, `nice lake build`, `env A=1 lake
# build` and `A=1 lake build` read as no call at all. A wrapper is a known command name (by basename), a flag, a bare
# number (`nice -n 10`, `timeout 60`) or a VAR=value assignment; any other word ends the prefix, so `echo lake build`
# is still not a call.
WRAPPERS = ("time", "nice", "env", "sudo", "command", "nohup", "timeout", "gtimeout", "stdbuf", "caffeinate",
            "arch", "ionice", "taskset", "chrt")
# A bare number may carry a duration suffix (`timeout 1h`), and a FLAG may consume ONE following word that is not
# `lake` (`sudo -u root`, `env -u FOO`, `nice -n 10`): kent's read of #193 found that a flag's word argument ended
# the prefix, so `lake` was never reached.
_NUM = r"\d+(?:\.\d+)?[smhd]?"
_WRAP_TOK = (r"(?:(?:\S*/)?(?:" + "|".join(WRAPPERS) + r")|-\S+|" + _NUM + r"|[A-Za-z_][A-Za-z0-9_]*=\S*)")
_FLAG_ARG = r"(?:\s+(?!lake\b)(?!-)[^\s;&|()]+)?"
_PREFIX = r"(?:(?:-\S+" + _FLAG_ARG + r"|" + _WRAP_TOK + r")\s+)*"
_SH_CMD = re.compile(r"(?:^|[;&|({]|\$\(|\bexec\s|\bthen\s|\bdo\s)\s*" + _PREFIX + r"lake\s+(build\b|env\s+(\S+))")
_STR_CMD = re.compile(r"^\s*" + _PREFIX + r"lake\s+(build\b|env\s+(\S+))")
_WRAP_ONE = re.compile(r"^" + _WRAP_TOK + r"$")


def _strip_wrappers(lits):
    """A literal argv with its leading wrapper tokens removed (row 70)."""
    i = 0
    while i < len(lits) and lits[i] != "lake" and _WRAP_ONE.match(lits[i]):
        flag = lits[i].startswith("-")
        i += 1
        if flag and i < len(lits) and lits[i] != "lake" and not lits[i].startswith("-"):
            i += 1                      # the flag's one argument (kent's read of #193)
    return lits[i:]


def _classify_env(target, rest=""):
    if target == "lean":
        return "EXEMPT version probe" if rest.strip().startswith("--version") else "OFFENDER"
    return "EXEMPT binary"


def scan_python(src, path):
    """[(line, class, text)] for one Python source."""
    out = []
    try:
        tree = ast.parse(src, filename=path)
    except SyntaxError as e:
        return [(e.lineno or 0, "OFFENDER", f"unparseable, so unscanned: {e.msg}")]
    for node in ast.walk(tree):
        if isinstance(node, (ast.List, ast.Tuple)):
            lits = []
            for el in node.elts:
                if isinstance(el, ast.Constant) and isinstance(el.value, str):
                    lits.append(el.value)
                else:
                    break
            lits = _strip_wrappers(lits)
            if lits[:1] == ["lake"] and len(lits) >= 2:
                if lits[1] == "build":
                    out.append((node.lineno, "OFFENDER", " ".join(lits)))
                elif lits[1] == "env" and len(lits) >= 3:
                    cls = _classify_env(lits[2], " ".join(lits[3:]))
                    out.append((node.lineno, cls, " ".join(lits)))
        elif isinstance(node, ast.JoinedStr):
            head = node.values[0] if node.values else None
            if isinstance(head, ast.Constant) and isinstance(head.value, str):
                m = _STR_CMD.match(head.value)
                if m:
                    cls = "OFFENDER" if m.group(1) == "build" else _classify_env(
                        m.group(2), head.value[m.end():])
                    out.append((node.lineno, cls, head.value.strip()[:80]))
        elif isinstance(node, ast.Constant) and isinstance(node.value, str):
            m = _STR_CMD.match(node.value)
            if m:
                cls = "OFFENDER" if m.group(1) == "build" else _classify_env(
                    m.group(2), node.value[m.end():])
                out.append((node.lineno, cls, node.value.strip()[:80]))
            elif ".elan/bin/lake" in node.value:
                out.append((node.lineno, "OFFENDER", node.value.strip()[:80]))
    # f-string heads are also visited as plain Constants by ast.walk: keep one row per (line, text)
    seen, uniq = set(), []
    for row in sorted(out):
        if (row[0], row[2]) not in seen:
            seen.add((row[0], row[2]))
            uniq.append(row)
    return uniq


def scan_shell(src):
    out = []
    for i, ln in enumerate(src.split("\n"), 1):
        if ln.lstrip().startswith("#"):
            continue
        for m in _SH_CMD.finditer(ln):
            cls = "OFFENDER" if m.group(1) == "build" else _classify_env(
                m.group(2), ln[m.end():])
            out.append((i, cls, ln.strip()[:100]))
    return out


def population(root=ROOT):
    r = subprocess.run(["git", "ls-files", "*.py", "*.sh"], cwd=root, capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f"⛔ check_lean_route: `git ls-files` failed (rc {r.returncode}), so the "
                         f"population is unknown and a clean result would mean nothing:\n{r.stderr}")
    return [p for p in r.stdout.split("\n") if p]


def check(root=ROOT):
    files = population(root)
    rows = []
    for p in files:
        if p in BY_NAME:
            continue
        src = open(os.path.join(root, p), encoding="utf-8", errors="replace").read()
        found = scan_python(src, p) if p.endswith(".py") else scan_shell(src)
        rows += [(p, *r) for r in found]
    return files, rows


def selftest() -> int:
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git init`
    out = []

    def arm(name, ok):
        out.append((bool(ok), name))

    def classes(rows):
        return [r[1] for r in rows]

    py = lambda s: classes(scan_python(s, "t.py"))  # noqa: E731
    sh = lambda s: classes(scan_shell(s))            # noqa: E731
    arm("control: a script with no lake call -> nothing", py("import os\nprint(1)\n") == [] and sh("echo hi\n") == [])
    arm("py list `lake build` -> OFFENDER", py('subprocess.run(["lake", "build", "X86"])\n') == ["OFFENDER"])
    arm("py list `lake env lean FILE` -> OFFENDER", py('r = ["lake", "env", "lean", f]\n') == ["OFFENDER"])
    arm("py list `lake env lean` with no file (threads_ab's shape) -> OFFENDER",
        py('cmd = ["lake", "env", "lean"]\n') == ["OFFENDER"])
    arm("py tuple form -> OFFENDER", py('c = ("lake", "build")\n') == ["OFFENDER"])
    arm("py shell string `lake build x` -> OFFENDER", py('run("lake build x86lean-diff")\n') == ["OFFENDER"])
    arm("py f-string `lake env lean {f}` -> OFFENDER (one row, not two)",
        py('run(f"lake env lean {f} -D a=b")\n') == ["OFFENDER"])
    arm("py `~/.elan/bin/lake` by path -> OFFENDER", py('p = os.path.expanduser("~/.elan/bin/lake")\n') == ["OFFENDER"])
    arm("py `lake env lean --version` -> EXEMPT",
        py('subprocess.run(["lake", "env", "lean", "--version"])\n') == ["EXEMPT version probe"])
    arm("py f-string `lake env .lake/build/bin/x …` -> EXEMPT binary",
        py('run(f"lake env .lake/build/bin/x86lean-diff {m}")\n') == ["EXEMPT binary"])
    arm("py prose naming `lake build` mid-string is not a command",
        py('raise SystemExit(f"⛔ `lake build` failed in {wt}")\n# lake build X\n') == [])
    arm("sh `lake build X >/dev/null` -> OFFENDER", sh("lake build X86 x86lean-axioms >/dev/null\n") == ["OFFENDER"])
    arm("sh `exec lake env lean` -> OFFENDER", sh('exec lake env lean "$F"\n') == ["OFFENDER"])
    arm("sh inside a function body -> OFFENDER", sh('run() { lake env lean "$1" 2>&1; }\n') == ["OFFENDER"])
    arm("sh `exec lake env <binary>` -> EXEMPT binary",
        sh("exec lake env .lake/build/bin/x86lean-axioms $MODS\n") == ["EXEMPT binary"])
    arm("sh comment line -> nothing", sh("# lake build X86 is what used to run here\n") == [])
    arm("sh a routed call -> nothing", sh("python3 scripts/lean_route.py build X86\n") == [])
    arm("py unparseable -> OFFENDER, never a silent skip", py("def (:\n")[:1] == ["OFFENDER"])
    # ⛔ ROW 70: A WRAPPER IN FRONT OF `lake` HID THE CALL. Found writing artifact/measure.sh (2026-11-15): each shape
    # below read "nothing" through scan_shell, so the fleet's one-heavy-job lock could be bypassed by a prefix.
    for pre in ("/usr/bin/time -v ", "time ", "nice ", "nice -n 10 ", "env A=1 ", "A=1 ", "sudo ", "command ",
                "nohup ", "/usr/bin/arch -x86_64 "):
        arm(f"sh `{pre}lake build` -> OFFENDER", sh(f"{pre}lake build X86\n") == ["OFFENDER"])
    arm("sh `nice lake env lean F` -> OFFENDER", sh("nice lake env lean F.lean\n") == ["OFFENDER"])
    arm("sh `time lake env <binary>` -> EXEMPT binary, the prefix does not change the class",
        sh("time lake env .lake/build/bin/x86lean-diff emit\n") == ["EXEMPT binary"])
    arm("py list `[nice, lake, build]` -> OFFENDER", py('subprocess.run(["nice", "lake", "build"])\n') == ["OFFENDER"])
    arm("py list `[/usr/bin/time, -v, lake, build]` -> OFFENDER",
        py('subprocess.run(["/usr/bin/time", "-v", "lake", "build"])\n') == ["OFFENDER"])
    arm("py string `time lake build` -> OFFENDER", py('os.system("time lake build X86")\n') == ["OFFENDER"])
    # ⛔ kent's read of #193 (bus @103,696,373): a flag's WORD argument, or a duration, ended the prefix.
    # …and paper's read of the same head (bus @103,697,978): a seconds or decimal duration, `time -o FILE`, `time -f %e`.
    for pre in ("timeout 1h ", "sudo -u root ", "env -u FOO ", "nice -n 10 time -v ",
                "timeout 60s ", "timeout 1.5 ", "/usr/bin/time -o t.txt ", "/usr/bin/time -f %e "):
        arm(f"sh `{pre}lake build` -> OFFENDER (a flag's argument does not end the prefix)",
            sh(f"{pre}lake build X86\n") == ["OFFENDER"])
    arm("py list `[sudo, -u, root, lake, build]` -> OFFENDER",
        py('subprocess.run(["sudo", "-u", "root", "lake", "build"])\n') == ["OFFENDER"])
    arm("py list `[timeout, 1h, lake, build]` -> OFFENDER",
        py('subprocess.run(["timeout", "1h", "lake", "build"])\n') == ["OFFENDER"])
    # ⭐ THE CONTROLS: a non-wrapper word in front is not a prefix, and a wrapper around the DOOR is allowed.
    arm("sh `echo lake build` -> nothing (echo is not a wrapper)", sh("echo lake build X86\n") == [])
    arm("sh `/usr/bin/time -v python3 scripts/lean_route.py build` -> nothing",
        sh("/usr/bin/time -v python3 scripts/lean_route.py build X86\n") == [])

    # END TO END over a throwaway git repository: population, the door's exemption, and the count
    with tempfile.TemporaryDirectory(prefix="x86lean-checkroute-") as tmp:
        g = lambda *a: subprocess.run(["git", *a], cwd=tmp, capture_output=True, text=True)  # noqa: E731
        g("init", "-q")
        os.makedirs(os.path.join(tmp, "scripts"))
        open(os.path.join(tmp, DOOR), "w", encoding="utf-8").write('X = ["lake", "build"]\n')
        open(os.path.join(tmp, "scripts", "ok.sh"), "w", encoding="utf-8").write("python3 scripts/lean_route.py build X\n")
        open(os.path.join(tmp, "scripts", "bad.py"), "w", encoding="utf-8").write('import subprocess\nsubprocess.run(["lake", "build"])\n')
        open(os.path.join(tmp, "untracked.sh"), "w", encoding="utf-8").write("lake build\n")
        g("add", DOOR, "scripts/ok.sh", "scripts/bad.py")
        files, rows = check(tmp)
        arm("e2e: population is the TRACKED files (3), the untracked plant unread", len(files) == 3)
        arm("e2e: the door is exempt and the plant is named",
            [(r[0], r[2]) for r in rows] == [("scripts/bad.py", "OFFENDER")])
        import contextlib
        import io
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            rc = verdict(files, [("scripts/ok.py", 1, "EXEMPT version probe", "lake env lean --version"), *rows])
        said = portable.printed(printed.getvalue())
        arm("e2e: a red run says first the file, the line and what to do, and the exempt calls stand below (D782)",
            rc == 1 and said[0].startswith("FAIL scripts/bad.py:2: a bare call of Lean, ") and said[0].endswith(". Send it through scripts/lean_route.py.")
            and "EXEMPT" in said[1] and len(said) == 5)

    bad = [n for ok, n in out if not ok]
    for ok, n in out:
        print(f"  {'✔' if ok else '⛔'} {n}")
    print(f"check_lean_route selftest: {len(out) - len(bad)}/{len(out)} arms")
    return 1 if bad else 0


def main():
    if "--selftest" in sys.argv:
        return selftest()
    return verdict(*check())


@portable.finding_first
def verdict(files, rows):
    off = [r for r in rows if r[2] == "OFFENDER"]
    ex = [r for r in rows if r[2] != "OFFENDER"]
    for p, ln, cls, txt in ex:
        print(f"  ·  {cls:<22} {p}:{ln}  {txt}")
    for p, ln, cls, txt in off:
        print(f"  ⛔ {cls:<22} {p}:{ln}  {txt}")
    print(f"check_lean_route: {len(files)} tracked .py/.sh files read · exempt by name, unread: "
          f"{', '.join(p for p in BY_NAME if p in files) or '(neither is tracked)'} · {len(ex)} exempt "
          f"call(s) printed above · {len(off)} offender(s)")
    if off:
        portable.first_line(f"{off[0][0]}:{off[0][1]}", f"a bare call of Lean, {off[0][3]}", "Send it through scripts/lean_route.py", len(off) - 1)
        print("⛔ route each offender through scripts/lean_route.py (the fleet lock on a shared seat, bare "
              "lake on a CI runner, and the route printed either way).")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
