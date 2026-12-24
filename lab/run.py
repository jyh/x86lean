# each program on this processor and on the model. usage: run.py MODEL DIR LEG OUT ; a program that this processor lacks the features for (rc 3) is not asked of the model
import json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
MODEL, D, LEG, OUT = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
def run(cmd, lim):
    t = time.time()
    try: r = subprocess.run(cmd, capture_output=True, text=True, errors="replace", timeout=lim); return r.returncode, r.stdout, r.stderr, time.time() - t
    except subprocess.TimeoutExpired: return "TIME", "", "", time.time() - t
rows = lambda o: (re.findall(r"^rows (\d+) disagreements (\d+)", o, re.M) or [None])[-1]
diffs = lambda o: sorted(l.split()[1] for l in o.split("\n") if l.startswith("DIFF "))
def one(n):
    p = f"{D}/{n}"; a = run([p], 60); x = dict(name=n, chip=a[0], chip_rows=rows(a[1]), chip_diffs=diffs(a[1])[:5], chip_said=a[1][:160] if rows(a[1]) is None else "")
    if a[0] == 3: return x
    b = run([MODEL, p], 240); x.update(model=b[0], model_rows=rows(b[1]), n_diffs=len(diffs(b[1])), model_diffs=diffs(b[1])[:40], same_diffs=diffs(a[1]) == diffs(b[1]), err=b[2][:300], secs=round(b[3], 1), tail=b[1][-200:] if rows(b[1]) is None else "")
    return x
N = sorted(os.listdir(D)); sub = [n for n in N if n.endswith("probe")]; pl = [n for n in N if n.endswith("_plant")]; todo = sub + [n for i, n in enumerate(pl) if i % 3 == LEG % 3]
with ThreadPoolExecutor(4) as ex, open(OUT, "w") as o:
    for x in ex.map(one, todo): o.write(json.dumps(x) + "\n"); o.flush()
R = [json.loads(l) for l in open(OUT)]; S = [r for r in R if r["name"].endswith("probe")]; P = [r for r in R if r["name"].endswith("_plant")]; ran = [r for r in S if "model" in r]
ok = [r for r in ran if r["chip"] == 0 and r["model"] == 0 and r["model_rows"] and r["model_rows"] == r["chip_rows"] and r["model_rows"][1] == "0"]
print(len(S), "sets;", len(S) - len(ran), "lack a feature here;", len(ok), "agree whole,", sum(int(r["model_rows"][0]) for r in ok), "rows;", len(ran) - len(ok), "do not:")
for r in ran:
    if r not in ok: print("  ", r["name"], "chip rc", r["chip"], r["chip_rows"], "| model rc", r["model"], r["model_rows"], "DIFF", r["n_diffs"], r["model_diffs"][:6], r["err"][:140].replace("\n", " "), r["tail"][:120].replace("\n", " "), r["secs"], "s")
q = [r for r in P if "model" in r]; print(len(q), "plants asked;", sum(r["same_diffs"] and r["n_diffs"] == 1 for r in q), "red on the one planted row and no other;", [r["name"] for r in q if not (r["same_diffs"] and r["n_diffs"] == 1)][:8])
