# D711: the emission at this tree beside record 69's (../old, built from its commit). A vector's states below OLD must be record 69's bytes, on the model's side and in the
# file x86isa reads; the new ones go into the artifact. usage: emit.py
import collections, hashlib, re, subprocess, sys
OLD = dict.fromkeys('mov_ld_l mov_st_b cmovne_rm_q sqrtps_m shld_mi16_w shrd_mi16_w'.split(), 0)       # every state of the six is new
ps = [subprocess.Popen(['.lake/build/bin/x86lean-diff', c, f], cwd=d) for d in ('.', '../old') for c, f in (('emit', 'lean.txt'), ('emit-acl2', 'cases.lsp'))] + [subprocess.Popen(['.lake/build/bin/x86lean-diff', 'emit-asm', 'all.s', 'all'])]
rc = [p.wait() for p in ps]; print('emit rc', rc); bad = any(rc)
for f, pat in (('lean.txt', rb'CASE id=([^/\s]+)/(\d+)'), ('cases.lsp', rb'\s*\(:id "([^/"]+)/(\d+)')):
    P = re.compile(pat); h = hashlib.sha256(); on = False; n = [0, 0]; ids = collections.Counter(); o0 = 0; w = hashlib.sha256()
    with open('../old/' + f, 'rb') as g:
        for l in g: w.update(l); o0 += bool(P.match(l))
    with open(f, 'rb') as g, open('new-' + f, 'wb') as o:
        for l in g:
            m = P.match(l)
            if m: v = m[1].decode(); on = int(m[2]) >= OLD.get(v, 10**9); n[on] += 1; ids[v] += on
            elif f == 'cases.lsp' and l.strip() == b'))': on = False
            o.write(l) if on else h.update(l)
    ids = +ids; ok = h.hexdigest() == w.hexdigest() and n[0] == o0; k = set(ids) == set(OLD); bad |= not ok or not k
    print(f'{f}: old cases {n[0]}, new {n[1]} of {len(ids)} vectors (the named ones: {k}); by count {dict(collections.Counter(ids.values()))}; record 69 has {o0} and they are its bytes: {ok}')
sys.exit(bad)
