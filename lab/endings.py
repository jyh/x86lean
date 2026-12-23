"""Row 410, the revision by deletion: every finding driven through the real CLI and the step's real text.
usage: drive410h.py TREE   (a checkout; copied into a throwaway git repository, never written to)
Each case prints what the CI step would do: its rc, and whether it speaks as a VERDICT or as COULD NOT RUN."""
import os, re, shutil, subprocess, sys, tempfile

TREE = os.path.abspath(sys.argv[1])
G = ["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null"]
THDR = "name\tuser\tmodule\tclass\tnProp\tnSub\tnStr\thidden\tuses\ttyHash\n"
BHDR = "bundle\tkind\tmodule\tarity\tuses\tusesClosed\tinhU\tinhC\trefU\talarms\tbodyHash\tsampleUse\tsampleInh\tsampleRef\tsampleAlarm\tusesNested\talarmsNested\tsampleNested\tusesGated\tsampleGated\n"
BROW = "Inh\tDEF\tX86\t1\t1\t0\t1\t0\t0\t0\t7\tu\ti\t\t\t0\t0\t\t0\t\n"
row = lambda n, uses, h: f"{n}\t{n}\tX86\tH\t1\t0\t0\t0\t{uses}\t{h}\n"
USES = """import X86
namespace X86.Tests.Used
theorem alpha_used : 1 = 1 := (alpha .q).trans rfl
theorem beta_used : 1 = 1 := (EvexMov.beta .q).trans rfl
end X86.Tests.Used
"""
yml = open(os.path.join(TREE, ".github/workflows/ci.yml"), encoding="utf-8").read()
i = yml.index("        id: vacuity")
step = yml[yml.index("        run: |\n", i) + 15:yml.index("      - name: Upload the vacuity census tables")]
step = "\n".join(l[10:] for l in step.split("\n"))
SHIM = '''import os,shutil,sys
if sys.argv[1] in ("selftest","plants"): sys.exit(0)
if sys.argv[1]=="census":
    p=sys.argv[sys.argv.index("--out")+1]
    for k in ("theorems","bundles","modules"): shutil.copy(os.environ["TABLES"]+"-"+k+".tsv",p+"-"+k+".tsv")
    sys.exit(0)
os.execv(sys.executable,[sys.executable,os.path.join(os.path.dirname(os.path.abspath(__file__)),"real_census.py")]+sys.argv[1:])
'''


def case(what, want, rows, listed=(("8", "X86.debt"),), uses=USES, base_uses=USES, head_list=None, stand_in=None, mods=None, header="tyHash\tname", edit=None, summary=None, declared="", nested=None):
    with tempfile.TemporaryDirectory(prefix="x86lean-d410b-") as d:
        r = os.path.join(d, "repo")
        os.makedirs(r + "/Tests")
        shutil.copytree(os.path.join(TREE, "scripts"), r + "/scripts", ignore=shutil.ignore_patterns("__pycache__"))
        os.rename(r + "/scripts/vacuity_census.py", r + "/scripts/real_census.py")
        open(r + "/scripts/vacuity_census.py", "w").write(SHIM)
        w = lambda p, t: open(os.path.join(r, p), "w", encoding="utf-8").write(t)
        w("scripts/vacuity/baseline-theorems.tsv", "tyHash\tname\n" + "".join(f"{h}\t{n}\n" for h, n in listed))
        w("scripts/vacuity/baseline-bundles.tsv", "bundle\tkind\tuses\tinhC\tbodyHash\n")
        w("X86.lean", "")
        w("scripts/vacuity/DECLARED-UNUSED.tsv", "theorem\ttyHash\treason\treader\tdate\n")
        if base_uses is not None:
            w("Tests/TheoremsUsed.lean", base_uses)
        for c in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "base"], ["update-ref", "refs/remotes/origin/master", "HEAD"]):
            subprocess.run(G + ["-C", r] + c, check=True, capture_output=True)
        if uses is None:
            if os.path.exists(r + "/Tests/TheoremsUsed.lean"):
                os.remove(r + "/Tests/TheoremsUsed.lean")
        else:
            w("Tests/TheoremsUsed.lean", uses)
        if declared:
            w("scripts/vacuity/DECLARED-UNUSED.tsv", "theorem\ttyHash\treason\treader\tdate\n" + declared)
        if head_list is not None:
            w("scripts/vacuity/baseline-theorems.tsv", header + "\n" + "".join("\t".join(r) + "\n" for r in head_list))
        if head_list == ():
            os.remove(r + "/scripts/vacuity/baseline-theorems.tsv")
        if stand_in:
            w("scripts/vacuity_census.py", SHIM.split("os.execv")[0] + stand_in)
        if nested is not None:
            w("scripts/vacuity/baseline-nested.tsv", nested)
        open(d + "/t-theorems.tsv", "w").write(THDR + "".join(rows))
        open(d + "/t-bundles.tsv", "w").write(BHDR + BROW)
        third = [("X86", len(rows), 1), *([("Tests.TheoremsUsed", 0, 0)] if uses is not None else [])] if mods is None else mods
        open(d + "/t-modules.tsv", "w").write("module\ttheorems\tbundles\n" + "".join("%s\t%s\t%s\n" % m for m in third))
        os.makedirs(d + "/rt")
        open(d + "/step.sh", "w").write(step)
        p = subprocess.run(["bash", "-eo", "pipefail", d + "/step.sh"], cwd=r, capture_output=True, text=True,
                           env=dict(os.environ, TABLES=d + "/t", RUNNER_TEMP=d + "/rt", GITHUB_STEP_SUMMARY=summary or d + "/sum", BASE="master"))
        said = "COULD NOT RUN" if "COULD NOT RUN" in p.stdout else "GREEN" if p.returncode == 0 else "RED" if re.search(r"^vacuity gate: RED:", p.stdout, re.M) else "red, no words"
        ok = said == want
        why = [l for l in p.stdout.splitlines() if re.match(r"RED |vacuity gate: (UNMEASURED|control)", l)]
        print(f"{'ok  ' if ok else 'DIFF'} {what}: rc {p.returncode}, {said} (wanted {want})" + ("" if ok else "\n       " + " | ".join(why)[:330]))
        return ok



both = [row("X86.alpha", 1, "1"), row("X86.EvexMov.beta", 1, "2"), row("X86.debt", 0, "8")]
orphan, D, LIST = row("X86.fresh", 0, "9"), row("X86.debt", 0, "8"), (("8", "X86.debt"),)
R = []
R.append(case("CONTROL clean", "GREEN", both))
R.append(case("CONTROL an orphan", "RED", both + [orphan]))
R.append(case("H1a an orphan, and the nested list has lost its header", "COULD NOT RUN", both + [orphan], nested="bndle\tx\nFoo\t1\n"))
R.append(case("H1b clean, the summary file can not be written", "GREEN", both, summary="/nonexistent/dir/sum"))
R.append(case("H1b an orphan, the summary file can not be written", "RED", both + [orphan], summary="/nonexistent/dir/sum"))
R.append(case("H1b no verdict, the summary file can not be written", "COULD NOT RUN", [], summary="/nonexistent/dir/sum"))
R.append(case("H1c a declared name that holds a line of its own and a verdict", "COULD NOT RUN", both + [orphan], declared='"T\nvacuity gate: RED: B=1"\t9\topen\tmath\t12-22\n', nested="bndle\tx\nFoo\t1\n"))
bare = [row("X86.alpha", 0, "1"), both[1], D]
R.append(case("a use is lost, the uses file with it", "RED", bare, uses=None))
R.append(case("a use is lost, its line stands", "RED", bare))
R.append(case("a use is lost, and was in no uses file", "RED", bare, uses=USES.replace("alpha_used", "x_used"), base_uses=USES.replace("alpha_used", "x_used")))
R.append(case("a use is lost, and a row is written for it", "RED", bare, head_list=LIST + (("1", "X86.alpha"),)))
R.append(case("a use is lost, and it is declared", "GREEN", bare, declared="X86.alpha\t1\topen\tmath\t12-22\n"))
R.append(case("a use is lost, and it was declared with another statement", "RED", bare, declared="X86.alpha\t77\topen\tmath\t12-22\n"))
R.append(case("a second theorem with the statement of a listed one", "RED", both + [row("X86.twin", 0, "8")]))
R.append(case("the same, and a second row with that hash", "RED", both + [row("X86.twin", 0, "8")], head_list=LIST + (("8", "X86.twin"),)))
R.append(case("the listed theorem has a use, its row stands", "RED", both[:2] + [row("X86.debt", 1, "8")]))
R.append(case("the same, its row deleted", "GREEN", both[:2] + [row("X86.debt", 1, "8")], listed=()))
R.append(case("the listed theorem is renamed", "RED", both[:2] + [row("X86.debit", 0, "8")]))
DEBIT = (("8", "X86.debit"),)
R.append(case("the listed theorem is renamed, and its row", "RED", both[:2] + [row("X86.debit", 0, "8")], head_list=DEBIT))
R.append(case("the listed theorem is renamed, its row pruned, the new name declared", "GREEN", both[:2] + [row("X86.debit", 0, "8")], head_list=[], declared="X86.debit\t8\topen\tmath\t12-22\n"))
R.append(case("the listed theorem has a use, and its row goes to another of its statement", "RED", both[:2] + [row("X86.debt", 1, "8"), row("X86.debit", 0, "8")], head_list=DEBIT))
R.append(case("the listed theorem is declared, and its row goes to a new one of its statement", "RED", both + [row("X86.debit", 0, "8")], head_list=DEBIT, declared="X86.debt\t8\topen\tmath\t12-22\n"))
R.append(case("a declared name with a space at its end", "COULD NOT RUN", both + [orphan], declared="X86.fresh \t9\topen\tmath\t12-22\n"))
R.append(case("a reason that nobody can see", "COULD NOT RUN", both + [orphan], declared="X86.fresh\t9\t\u200b\tmath\t12-22\n"))
R.append(case("a row for a new theorem behind a second column of the same name", "COULD NOT RUN", both + [orphan], header="tyHash\ttyHash\tname", head_list=(("8", "8", "X86.debt"), ("8", "9", "X86.fresh"))))
R.append(case("the listed theorem is restated", "RED", both[:2] + [row("X86.debt", 0, "88")]))
R.append(case("the list is deleted", "COULD NOT RUN", both, head_list=()))
R.append(case("another namespace has the use, ours has none", "RED", [both[0], row("X86.EvexMov.beta", 0, "2"), row("Other.beta", 1, "2"), D]))
W = [("X86", 3, 1), ("Tests.TheoremsUsed", 0, 0)]
R.append(case("another tree", "COULD NOT RUN", both, mods=[("Z", 3, 1)]))
R.append(case("the tests are not in the census", "COULD NOT RUN", both, mods=W[:1]))
R.append(case("the listed rows and one bundle, and nothing else of a whole census", "COULD NOT RUN", [D], mods=W))
R.append(case("a module that has no file here", "COULD NOT RUN", both, mods=[*W, ("X86.Gone", 0, 0)]))
R.append(case("a reason that is a dash", "COULD NOT RUN", both + [orphan], declared="X86.fresh\t9\t-\tmath\t12-22\n"))
R.append(case("a module twice in the table", "COULD NOT RUN", both, mods=[("X86", 999, 999), *W]))
R.append(case("a class that is not known", "RED", both + [orphan.replace("\tH\t", "\tODD\t")]))
R.append(case("an empty census", "COULD NOT RUN", []))
R.append(case("an empty census, an empty list", "COULD NOT RUN", [], listed=()))
R.append(case("no census table", "COULD NOT RUN", both, stand_in='if sys.argv[1]=="gate": os.remove(sys.argv[sys.argv.index("--head")+1]+"-theorems.tsv")\nos.execv(sys.executable,[sys.executable,os.path.join(os.path.dirname(os.path.abspath(__file__)),"real_census.py")]+sys.argv[1:])\n'))
for what, text, want in (("a gate that is killed", "print('vacuity gate: GREEN: x', flush=True); import signal; os.kill(os.getpid(), signal.SIGKILL)", "COULD NOT RUN"),
                         ("a traceback after a finding", "print('vacuity gate: RED: B=1'); print('x'); raise SystemExit(1)", "COULD NOT RUN"), ("a verdict that does not fit its code", "print('vacuity gate: GREEN: B=0'); raise SystemExit(1)", "COULD NOT RUN"),
                         ("a stand-in that says GREEN", "print('vacuity gate: GREEN: B=0')", "GREEN")):
    R.append(case(what, want, both, stand_in=text + "\n"))
print("SUM", sum(R), "of", len(R))
