# D687: the emission at this tree beside record 68's (../old, built from its commit). A vector's states below OLD must be record 68's bytes, on the model's side and in the
# file x86isa reads; the new ones go into the artifact. usage: emit.py
import collections, hashlib, re, subprocess, sys
PAIR = 'mulsd_x1_x0 mulsd_x8_x0 mulss_x1_x0 mulss_x8_x0 addsd_x1_x0 subsd_x1_x0 divsd_x1_x0 divsd_x13_x0 addss_x1_x0 subss_x1_x0 divss_x1_x0 divss_x13_x0 mulps_x15_x0 mulps_x7_x0 mulpd_x15_x0 addps_x15_x0 addps_x7_x0 addpd_x15_x0 subps_x15_x0 subps_x2_x0 subpd_x15_x0 divpd_x15_x0 divpd_x5_x0 fm_divps_rr'.split()
MEM = 'comiss_m_x1 comisd_m_x1 ucomiss_m_x1 ucomisd_m_x1'.split(); assert (len(PAIR), len(MEM)) == (24, 4)
OLD = {**{v: 103 for v in PAIR}, **{v: 95 for v in MEM}}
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
    print(f'{f}: old cases {n[0]}, new {n[1]} of {len(ids)} vectors (the named ones: {k}); by count {dict(collections.Counter(ids.values()))}; record 68 has {o0} and they are its bytes: {ok}')
sys.exit(bad)
