# every command of one step of ci.yml's build job, past each red, N at a time. usage: step.py CI.YML STEP-NAME-PART WORKERS
import concurrent.futures as cf, subprocess, sys, time, yaml
st = [s for s in yaml.safe_load(open(sys.argv[1], encoding="utf-8").read())["jobs"]["build"]["steps"] if sys.argv[2] in str(s.get("name"))]; assert len(st) == 1, len(st)
cmds = [l.strip() for l in st[0]["run"].split("\n") if l.strip() and not l.strip().startswith("#")]
def one(c):
    t = time.time(); r = subprocess.run(["bash", "-c", c], stdout=subprocess.PIPE, stderr=subprocess.STDOUT); return c, r.returncode, time.time() - t, r.stdout.decode("utf-8", "replace")
bad = 0
with cf.ThreadPoolExecutor(int(sys.argv[3])) as ex:
    for c, rc, dt, out in ex.map(one, cmds):
        if rc: bad += 1; print(f"RED rc={rc} {dt:.0f}s {c}"); print("\n".join("      " + l[:260] for l in out.strip().split("\n") if any(k in l for k in ("✘", "⛔", "FAIL", "Error", "DIFFERS", "No such")))[:1500])
print(f"STEP {len(cmds)} commands, {bad} red"); sys.exit(bool(bad))
