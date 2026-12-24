# Row 472: the shards of a drive of RunSame, each gone on with when a moved model never ends, ends the process, or takes too much memory. usage: samedrive.py OUTDIR WANT A|B STATES-A STATES-B SEED SHARDS WORKERS
import subprocess, sys, os, threading, time, concurrent.futures as cf
out, want, pop, sa, sb, seed, N, W = sys.argv[1:9]; N, W = int(N), int(W)
exe = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '.lake/build/bin/runsame')
QUIET, RSS = 90.0, 5e6   # seconds without a line; KiB
def one(k):
    f = open(f'{out}/{pop}{k}.tsv', 'w', encoding='utf-8'); at = f'{out}/{pop}{k}.at'; first, skip, stops = 0, [], 0
    while True:
        p = subprocess.Popen([exe, want, at, str(k), str(N), sa, sb, seed, pop, str(first), ','.join(skip) or '-'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors='replace')
        st = {'t': time.time() + 600, 'end': False, 'why': None, 'peak': 0}
        def watch():
            while p.poll() is None:
                r = subprocess.run(['ps', '-o', 'rss=', '-p', str(p.pid)], capture_output=True, text=True).stdout.strip()
                if r: st['peak'] = max(st['peak'], int(r))
                if r and int(r) > RSS: st['why'] = f'memory {int(r) >> 10} MB'; p.kill()
                elif time.time() > st['t'] + QUIET: st['why'] = 'no line'; p.kill()
                time.sleep(0.3)
        threading.Thread(target=watch, daemon=True).start()
        for l in p.stdout:
            st['t'] = time.time()
            if l.startswith('I\t'): first = int(l.split('\t')[1]) + 1
            st['end'] |= l.startswith('END\t'); f.write(l); f.flush()
        p.wait()
        if st['end']: f.write(f"PROCESS rc {p.returncode} stops {stops} peak-MB {st['peak'] >> 10}\n"); f.close(); return k, p.returncode, stops
        a = (open(at).read().split() + ['?'] * 3)[:3] if os.path.exists(at) else ['?'] * 3
        stops += 1; f.write(f"STOPPED\t{a[0]}\t{a[1]}\t{a[2]}\t{st['why'] or 'rc %d' % p.returncode}\n"); f.flush()
        if a[0] in ('0', '?') or stops > 60: f.write('PROCESS FAILED\n'); f.close(); return k, 'FAILED', stops
        skip.append(f'{a[0]}:{a[1]}')
t = time.time()
with cf.ThreadPoolExecutor(W) as P: rs = list(P.map(one, range(N)))
open(f'{out}/{pop}.end', 'w').write(f'DRIVE ENDED {pop} after {time.time() - t:.0f} s: {rs}\n')
