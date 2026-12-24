# D730: the emission at this tree beside record 70's (../old, built from its commit). A vector's states below record 70's own count of them must be record 70's bytes, on the
# model's side and in the file that x86isa reads; the new ones go into the artifact, and are counted by class. usage: emit.py
import collections, hashlib, json, re, subprocess, sys
OLD = json.load(open('lab/old_counts.json'))
ps = [subprocess.Popen(['.lake/build/bin/x86lean-diff', c, f], cwd=d) for d in ('.', '../old') for c, f in (('emit', 'lean.txt'), ('emit-acl2', 'cases.lsp'))]
rc = [p.wait() for p in ps]; print('emit rc', rc); bad = any(rc)
for f, pat in (('lean.txt', rb'CASE id=([^/\s]+)/(\d+)'), ('cases.lsp', rb'\s*\(:id "([^/"]+)/(\d+)')):
    P = re.compile(pat); h = hashlib.sha256(); on = False; n = [0, 0]; ids = collections.Counter(); o0 = 0; w = hashlib.sha256()
    with open('../old/' + f, 'rb') as g:
        for l in g: w.update(l); o0 += bool(P.match(l))
    with open(f, 'rb') as g, open('new-' + f, 'wb') as o:
        for l in g:
            m = P.match(l)
            if m: v = m[1].decode(); on = int(m[2]) >= OLD.get(v, 0); n[on] += 1; ids[v] += on
            elif f == 'cases.lsp' and l.strip() == b'))': on = False
            o.write(l) if on else h.update(l)
    ids = +ids; ok = h.hexdigest() == w.hexdigest() and n[0] == o0 == sum(OLD.values()); by = collections.defaultdict(list)
    for v, c in ids.items(): by[c].append(v)
    k = {c: len(x) for c, x in by.items()}; good = k.get(1) == 34 + 28 and k.get(2) == 24 and len(k) == 3 and [x for c, x in by.items() if c > 2] == [['mmx_movq_ld_w']]; bad |= not ok or not good
    print(f'{f}: old cases {n[0]}, new {n[1]} of {len(ids)} vectors; by count {k} (as sealed: {good}); record 70 has {o0} and they are its bytes: {ok}')
    for c, x in sorted(by.items()): print(' ', c, ' '.join(sorted(x)))
sys.exit(bad)
