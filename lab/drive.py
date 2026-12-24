# one shard of a drive, that goes on when a moved model never ends or ends the process. usage: drive.py OUT QUIET-SECONDS COMMAND...
# A moved number can make a loop endless or a number too large to hold. The last `AT n` line names it: it is reported as STOPPED, and the drive goes on after it.
import subprocess, sys, threading, time, queue
out, quiet, cmd = sys.argv[1], float(sys.argv[2]), sys.argv[3:]
first, stops, f = 0, 0, open(out, "w", encoding="utf-8")
while True:
    p = subprocess.Popen(cmd + (["--from", str(first)] if first else []), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
    q = queue.Queue(); threading.Thread(target=lambda: ([q.put(l) for l in p.stdout], q.put(None)), daemon=True).start()
    at, ended, t0 = None, False, time.time()
    while True:
        # the control says BEAT while it goes on, so a slow box ends nothing (a fixed limit of twenty minutes ended seven processes on 12-23)
        try: l = q.get(timeout=quiet)
        except queue.Empty: p.kill(); why = f"no line for {quiet:.0f} s" if at is not None else "the control did not end"; break
        if l is None: why = f"rc {p.wait()}"; break
        if l.startswith("BEAT"): continue
        if l.startswith("AT\t"): at = int(l.split("\t")[1]); continue
        ended = ended or l.startswith("END"); f.write(l); f.flush()
    p.wait()
    if ended: f.write(f"PROCESS rc {p.returncode} stopped {stops}\n"); f.close(); sys.exit(p.returncode)
    if at is None or stops >= 40: f.write(f"PROCESS FAILED at {at}: {why}\n"); f.close(); sys.exit(3)
    stops += 1; first = at + 1; f.write(f"STOPPED\t{at - (at + 1) % 2}\t{'in' if at % 2 else 'out'}\t{why}\n"); f.flush()
