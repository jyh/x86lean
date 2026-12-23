# the programs whose output has no `rows N disagreements M` line, and the slow one: the whole output of the model beside the processor's, line by line. usage: run2.py MODEL DIR PART OF OUTDIR
import collections, json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
MODEL, D, PART, OF, OUT = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]; os.makedirs(OUT, exist_ok=True)
def run(cmd, lim):
    t = time.time()
    try: r = subprocess.run(cmd, capture_output=True, text=True, errors="replace", timeout=lim); return r.returncode, r.stdout, r.stderr, time.time() - t
    except subprocess.TimeoutExpired as e: return "TIME", (e.stdout or b"").decode("utf-8", "replace"), "", time.time() - t
chip = {}
def ask(n): chip[n] = run([f"{D}/{n}"], 60)
sub = sorted(n for n in os.listdir(D) if n.endswith("probe"))
with ThreadPoolExecutor(4) as ex: list(ex.map(ask, sub))
todo = [n for n in sub if n == "bitstr_probe" or chip[n][0] != 3 and not re.search(r"^rows \d+ disagreements", chip[n][1], re.M)]
mine = [n for i, n in enumerate([n for n in todo if n != "bitstr_probe"]) if i % OF == PART] + (["bitstr_probe"] if PART == 0 else [])
word = lambda l: (l.split() or [""])[0]
def one(n):
    a, b = chip[n], run([MODEL, f"{D}/{n}"], 700 if n == "bitstr_probe" else 200); A, B = a[1].split("\n"), b[1].split("\n")
    d = [(x, y) for x, y in zip(A, B) if x != y]; open(f"{OUT}/{n}.chip", "w").write(a[1]); open(f"{OUT}/{n}.model", "w").write(b[1])
    x = dict(name=n, chip=a[0], model=b[0], lines=[len(A), len(B)], ok=[sum(word(l) == "ok" for l in A), sum(word(l) == "ok" for l in B)], differ=len(d) + abs(len(A) - len(B)), first=[[p[:150], q[:150]] for p, q in d[:4]],
             words=collections.Counter(word(l)[:14] for l in A if word(l) != "ok").most_common(4), err=b[2][:200], secs=round(b[3], 1)); return x
with ThreadPoolExecutor(4) as ex, open(f"{OUT}/part.jsonl", "w") as o:
    for x in ex.map(one, mine):
        o.write(json.dumps(x) + "\n"); o.flush(); print(x["name"], "rc", x["chip"], x["model"], "lines", *x["lines"], "ok", *x["ok"], "| lines that differ", x["differ"], x["words"], x["secs"], "s", x["err"][:90].replace("\n", " "), flush=True)
        for p, q in x["first"][:2]: print("      chip ", p); print("      model", q)
