# the nine programs, each on this processor and on the model: whole output kept, compared line by line, and the plant red on both at the same row. A name of NINE that gives no answer is red.
# usage: run9.py MODEL DIR OUTDIR
import json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
MODEL, D, OUT = sys.argv[1:4]; os.makedirs(OUT, exist_ok=True)
NINE = ["mmxsil_probe" + s for s in ("", "_b", "_c", "_d", "_e", "_f")] + ["designed_vexfp", "designed_fma", "designed_evexk"]
WANT = dict(l.split() for l in open(f"{D}/ROWS"))
def run(cmd):
    try: r = subprocess.run(cmd, capture_output=True, text=True, errors="replace", timeout=400); return r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired as e: return "TIME", (e.stdout or b"").decode("utf-8", "replace"), ""
def rows(o):
    m = re.search(r"^rows (\d+) disagreements (\d+)", o, re.M)
    if m: return int(m[1]), int(m[2])
    m = re.search(r"^VERDICT rule: (\d+) of (\d+) rows agree", o, re.M)
    if m and m[1] == m[2]: return int(m[1]), 0
    m = re.search(r"^VERDICT disagree: (\d+) of (\d+) rows", o, re.M)
    return (int(m[2]), int(m[1])) if m else None
def one(n):
    x = dict(name=n)
    for v in ("", "_plant"):
        a = run([f"{D}/{n}{v}"]); open(f"{OUT}/{n}{v}.chip", "w").write(a[1])
        if a[0] == 3: x["lacks"] = True; return x
        b = run([MODEL, f"{D}/{n}{v}"]); open(f"{OUT}/{n}{v}.model", "w").write(b[1]); A, B = a[1].split("\n"), b[1].split("\n")
        x["plant" if v else "ref"] = dict(chip=a[0], model=b[0], chip_rows=rows(a[1]), model_rows=rows(b[1]), differ=sum(p != q for p, q in zip(A, B)) + abs(len(A) - len(B)), first=[[p[:140], q[:140]] for p, q in zip(A, B) if p != q][:3], err=b[2][:200])
    return x
with ThreadPoolExecutor(4) as ex: R = list(ex.map(one, NINE))
json.dump(R, open(f"{OUT}/nine.json", "w"), indent=0); bad = []
for x in R:
    if x.get("lacks"): print(x["name"], "NOT ASKED: this processor lacks a feature"); continue
    r, p = x["ref"], x["plant"]; n = WANT.get(x["name"])
    ok = r["chip"] == 0 == r["model"] and r["chip_rows"] == r["model_rows"] and r["chip_rows"] and r["chip_rows"][1] == 0 and (n is None or int(n) == r["chip_rows"][0]) and p["chip"] == 1 == p["model"] and p["chip_rows"] == p["model_rows"] and p["chip_rows"][1] == 1
    print(x["name"], "AGREES" if ok else "DOES NOT", "| rows, disagreements", r["chip_rows"], r["model_rows"], "| lines that differ", r["differ"], r["first"], "| plant", p["chip_rows"], p["model_rows"], "lines", p["differ"], r["err"], p["err"]); ok or bad.append(x["name"])
print(len(R), "programs;", sum("lacks" not in x for x in R), "asked;", len(bad), "do not agree:", bad); sys.exit(bool(bad))
