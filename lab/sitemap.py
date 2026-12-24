"""A row of READ-NUM-2026-12-23.tsv has the number of the build that made it, and `same_row N` the number of THIS build: 2,829 of the 3,024 differ (D744: 14 rows were first asked at the wrong sites).
    python3 lab/sitemap.py SITE ..      each site of the table, its number here, its definition and its text
The sites are read from the built lab/Moved/Values; the join is that of lab/samewant.py, by order, each step held to the definition, the kind and the text."""
import re,sys
def sitemap(R):
    b=open(f'{R}/.lake/build/lib/lean/Moved/Values.olean','rb').read()
    N=sorted({(int(i),n.decode().split('.0.')[-1].removeprefix('X86.'),k.decode(),t.decode('utf-8')) for i,n,k,t in re.findall(rb'(?<![0-9])(\d+)\t([^\t\x00]+)\t([a-z]+)\t([^\x00]*)\x00',b)})
    tab=[l.rstrip('\n').split('\t') for l in open(f'{R}/lab/READ-NUM-2026-12-23.tsv',encoding='utf-8') if l[0].isdigit()]
    old=list(dict.fromkeys((int(r[0]),r[3],r[4],r[5]) for r in tab))
    if len(old)!=len(N): raise SystemExit(f'{len(old)} in the table, {len(N)} in the build')
    key=lambda x:(x[1],x[2],x[3].replace('\u21a6','=>')[:36])
    M={}
    for o,n in zip(old,N):
        if key(o)!=key(n): raise SystemExit(f'no place for {o}: {n} stands there')
        M[o[0]]=(n[0],n[1],n[3])
    return M
if __name__=='__main__':
    import os
    M=sitemap(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); print(len(M),'joined;',sum(k!=v[0] for k,v in M.items()),'have another number')
    for k in map(int,sys.argv[1:]): print(k,'->',*M[k])
