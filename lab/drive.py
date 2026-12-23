# the built binary and the new checker on record 65's declared vectors: the plants of D673 point 1, a drift, and the list itself; four at a time
import subprocess,concurrent.futures as cf,sys,os,tempfile
X='.lake/build/bin/x86lean-diff'; T=tempfile.mkdtemp(); K=[sys.executable,'scripts/check_declared_values.py']
for f in 'lo': subprocess.run(['zstd','-dqf',f'lab/{f}.zst','-o',f'{T}/{f}.txt'],check=True)
subprocess.run([X,'declared',T+'/d.txt'],check=True); same=sorted(open(T+'/d.txt'))==sorted(open('lab/decl.txt')); print('the list as the binary holds it is the list read from the text:',same)
L=open(T+'/l.txt').read().split('\n'); O={}
for l in open(T+'/o.txt'):
    if l.startswith('CASE '): c=l.split('id=')[1].split()[0]
    elif l.startswith('POST '): O[c]=dict(x.split('=',1) for x in l.split()[1:] if '=' in x)
SH='psllw_x pslld_x psllq_x psrlw_x psrld_x psrlq_x psraw_x psrad_x'; CO='comisd_x1_x0 comisd_x0_x0 comiss_x1_x0 comiss_x5_x3 comiss_m_x1 comiss_m_x9 comisd_m_x1 comisd_m_x9'
inv=lambda o,c,f:''.join('%x'%(15-int(h,16)) for h in o); lit=lambda v:lambda o,c,f:v; orc=lambda o,c,f:O[c][f]
# name, vectors, field, states, new value, (compare's rc, its unexplained; None: not said), the checker's rc and findings
P=[('control','psllw_x','xmm0',{7},lambda o,c,f:o,0,0,0,0),
 ('the 8 register-count shifts wrong at every state',SH,'xmm0',None,inv,1,736,1,744),
 ('VANDPS ymm computes 0 in the low lane','vandps_yyy vandps_yym','xmm0',None,lit('0'*32),0,0,1,168),
 ('MOVD/MOVQ to xmm wrong at every state','movd_to_x movq_to_x movd_ld_x0','xmm0',None,inv,1,18,1,279),
 ('COMIS raises IE always',CO,'mxcsr.ie',None,lit('1'),1,None,1,495),
 ('PMADDWD wrong at three listed states','mmx_pmaddwd_rr','mm0',{1,2,3},inv,0,0,1,3),
 ('TOP reads 3 after an MMX store at two listed states','mmx_movd_from mmx_movq_from','fptop',{20,21},lit('3'),0,0,1,4),
 ('a field no entry names','psllw_x','rax',{5},inv,1,1,0,0),
 ('a state that is not listed','mmx_pmaddwd_rr','mm0',{17},inv,1,1,1,1),
 ('the model drifts to the value of x86isa at one listed state','psllq_x','xmm0',{79},orc,1,0,1,None)]
def go(i):
    name,vs,f,st,fn,rc,un,vrc,vn=P[i]; vs=set(vs.split()); on=False; n=0; out=[]
    for l in L:
        if l.startswith('CASE '): c=l.split('id=')[1].split()[0]; v,s=c.split('/'); on=v in vs and (st is None or int(s) in st)
        elif on and l.startswith('POST '):
            t=l.split(' '); j=next(j for j,x in enumerate(t) if x.startswith(f+'=')); o=t[j].split('=',1)[1]; w=fn(o,c,f); n+=w!=o; t[j]=f+'='+w; l=' '.join(t)
        out.append(l)
    q=f'{T}/l{i}.txt'; open(q,'w').write('\n'.join(out)); p=subprocess.run([X,'compare',q,T+'/o.txt'],capture_output=True,text=True); k=subprocess.run(K+[q,T+'/o.txt',T+'/d.txt'],capture_output=True,text=True); os.remove(q)
    h=dict(x.split('=',1) for x in p.stdout.split('\n')[0].split() if '=' in x); u=int(h['unexplained']); m=int(k.stdout.split('findings ')[1].split()[0])
    ok=p.returncode==rc and un in(None,u) and k.returncode==vrc and vn in(None,m)
    stale=[x.strip()[:70] for x in p.stdout.split('\n') if ' at states [' in x]
    return ok,f"{'ok ' if ok else 'NOT AS WANTED'} {name}: changed {n}; compare rc {p.returncode} unexplained {u} declared {h['oracle-divergence']}{' dead '+str(stale) if stale else ''}; checker rc {k.returncode} findings {m}"
with cf.ThreadPoolExecutor(4) as ex: R=list(ex.map(go,range(len(P))))
print('\n'.join(r for _,r in R)); g=sum(o for o,_ in R)+same; print(f'SUM {g} of {len(P)+1}'); sys.exit(g!=len(P)+1)
