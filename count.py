"""Every number of README.md that comes from a run, counted again from the files beside it.
usage: python3 count.py           print the counts
       python3 count.py --check   and refuse (exit 1) unless README.md holds exactly these lines
A row of a program is one starting state with its wanted result. `chip` is the processor, `model` the released model."""
import collections, glob, json, os, re, subprocess, sys
os.chdir(os.path.dirname(os.path.abspath(__file__))); out = []; bad = []
say = out.append
text = lambda p: open(p, encoding="utf-8", errors="replace").read()
MACHINE = dict(l.split("\t") for l in text("MACHINES.tsv").rstrip("\n").split("\n"))
def need(ok, what): ok or bad.append(what)
def lines(stem):
    a, b = text(stem + ".chip").split("\n"), text(stem + ".model").split("\n"); return a, b, [(p, q) for p, q in zip(a, b) if p != q]
FEATURE = re.compile(r"cpuid|xcr0", re.I)

# 1. the cases: the comparison itself, run again
r = subprocess.run([sys.executable, "cases/compare.py", "cases/cases.txt", "cases/out.txt"], capture_output=True, text=True)
need(r.returncode == 0 and r.stdout == text("cases/report.txt"), "cases: compare.py does not give report.txt")
p = subprocess.run([sys.executable, "cases/compare.py", "cases/cases.txt", "cases/out.txt", "--plant"], capture_output=True, text=True).stdout
planted = int(re.search(r"does not agree: (\d+)", p)[1]); need(planted > 0, "cases: the plant is not seen")
v = collections.Counter(l.split()[1].rsplit("/", 1)[0] for l in text("cases/out.txt").split("\n") if l.startswith("OUT "))
four = [n for n in v if v[n] == 4]; m = re.search(r"(\d+)  agree\n +(\d+)  both refuse", r.stdout)
need(int(m[1]) + int(m[2]) == sum(v.values()), "cases: a third answer")
say(f"cases: {sum(v.values())} on {len(v)} vectors, {4 * len(four)} of them on {len(four)} vectors with four states each; {m[1]} agree, in {m[2]} both refuse, 0 differ; with a wrong rip planted, {planted} vectors differ")

# 2. the programs that print a summary line
whole = {}
for f in sorted(glob.glob("programs-73/*.jsonl")):
    leg = os.path.basename(f)[3:-6]; R = [json.loads(l) for l in open(f)]; S = [x for x in R if not x["name"].endswith("_plant")]; P = [x for x in R if x["name"].endswith("_plant") and "model" in x]
    ran = [x for x in S if "model" in x and x["chip_rows"] and x["name"] != "bitstr_probe"]
    ok = [x for x in ran if x["chip"] == x["model"] == 0 and x["chip_rows"] == x["model_rows"] and x["chip_rows"][1] == "0"]; need(ok == ran, f"programs-73 leg {leg}: a program does not agree")
    same = [x for x in P if x["chip"] == x["model"] != 0 and x["same_diffs"]]; slow = [x["name"] for x in P if x["model"] == "TIME"]; need(len(same) + len(slow) == len(P), f"programs-73 leg {leg}: a plant")
    whole[leg] = {x["name"]: int(x["chip_rows"][0]) for x in ok}
    say(f"programs-73, leg {leg}, {MACHINE['programs-73/' + leg]}: {len(S)} programs, {len(S) - sum('model' in x for x in S)} need a feature that it lacks; {len(ok)} print a summary and agree, {sum(whole[leg].values())} rows, 0 different; {len(same)} of {len(P)} plants red on the same rows on both" + (f", {len(slow)} ran out of time on the model" if slow else ""))

# 3. the programs that do not, by their whole output
N = collections.defaultdict(dict); READ = {"bound_probe", "evexbound_probe", "packss_mm_probe"}
for f in sorted(glob.glob("programs-39/*/*.chip")):
    d, n = f.split("/")[1], os.path.basename(f)[:-5]; a, b, diff = lines(f[:-5]); cut = len(a) != len(b)
    if cut: need(n == "bitstr_probe" and MACHINE["programs-39/" + d] and len(b) < len(a) and diff == [(a[len(b) - 1], b[-1])], f"{f}: other lengths"); diff = []
    need(all(FEATURE.search(p) for p, _ in diff), f"{f}: a line differs that prints no CPUID or XCR0"); N[d][n] = (sum(l.split()[:1] == ["ok"] for l in a), len(a) - (a[-1] == ""), len(diff), len(b) - 1 if cut else None)
for d in sorted(N):
    c = [f"{n} stopped by the clock after {x[3]} of {x[1]} lines, the same until there" for n, x in N[d].items() if x[3] is not None]
    say(f"programs-39, part {d}, {MACHINE['programs-39/' + d]}: {len(N[d])} programs, {sum(x[2] for x in N[d].values())} lines differ, each printing CPUID or XCR0" + ("; " + c[0] if c else ""))
one = {n: x for d in ("0a", "1a", "2a") for n, x in N[d].items()}; need(len(one) == 39 and not set(one) & set(whole["1"]), "programs-39: the list")
say(f"programs-39 together: {len(one)} programs, {sum(x[0] for x in one.values())} rows with a verdict of their own; {len(READ)} of them print readings and no verdict, {sum(one[n][1] for n in READ if n in one)} lines")
say(f"the two runs together: {len(one) + len(whole['1'])} programs")

# 4. the nine programs that the first two runs left out
def rows(o):
    m = re.search(r"^rows (\d+) disagreements (\d+)", o, re.M)
    if m: return int(m[1]), int(m[2])
    m = re.search(r"^VERDICT rule: (\d+) of (\d+) rows agree", o, re.M)
    if m and m[1] == m[2]: return int(m[1]), 0
    m = re.search(r"^VERDICT disagree: (\d+) of (\d+) rows", o, re.M)
    return (int(m[2]), int(m[1])) if m else None
NINE = ["mmxsil_probe" + s for s in ("", "_b", "_c", "_d", "_e", "_f")] + ["designed_vexfp", "designed_fma", "designed_evexk"]; asked = collections.defaultdict(list); size = {}
for d in sorted(os.listdir("programs-9")):
    k = r9 = nd = 0
    for n in NINE:
        s = f"programs-9/{d}/{n}"
        if not os.path.exists(s + ".model"): need("AVX512F=0" in text(s + ".chip") and "avx512f" not in text(f"programs-9/{d}/CPU"), f"{s}: not asked, and no reason"); continue
        a, b, diff = lines(s)
        x, y = rows("\n".join(a)), rows("\n".join(b)); need(x == y and x and x[1] == 0 and all(FEATURE.search(p) for p, _ in diff) and len(a) == len(b), f"{s}: does not agree")
        pa, pb, pd = lines(s + "_plant"); need(rows("\n".join(pa)) == rows("\n".join(pb)) == (x[0], 1) and all(FEATURE.search(p) for p, _ in pd), f"{s}: the plant")
        k += 1; r9 += x[0]; nd += len(diff); asked[n].append(d); size[n] = x[0]
    say(f"programs-9, leg {d}, {MACHINE['programs-9/' + d]}: {k} of 9 programs asked, all agree, {r9} rows, 0 different, each plant red on the same one row on both; {nd} lines differ, each printing CPUID or XCR0")
need(set(asked) == set(NINE), "programs-9: a program that no machine was asked")
say(f"programs-9 together: {len(asked)} programs, {sum(size.values())} rows; designed_evexk needs AVX-512 and was asked on {len(asked['designed_evexk'])} machines")
print("\n".join(out))
if "--check" in sys.argv:
    block = re.search(r"```counts\n(.*?)\n```", text("README.md"), re.S); need(block and block[1] == "\n".join(out), "README.md: its counts are not these")
print("\n".join("REFUSED: " + b for b in bad) if bad else "every file agrees with its count"); sys.exit(bool(bad))
