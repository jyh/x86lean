"""Row 504 (a), D742: the rows of D741 whose definition is the same function only under a condition on a free number, each asked under it and outside it; and the Bound rows of the rules ARITH and FUEL by numbers. `class`: the lemma on shiftOut under D742's statement. usage: cond.py toy|real|dn|bound|class"""
import sys, random
M64=(1<<64)-1
def fields(ew,mw,x): return (x>>mw)&((1<<ew)-1), x&((1<<mw)-1), (x>>(ew+mw))&1
def sent(ew,a,b): return max(a**ew-b,0)                                   # `a ^ ew - b` on naturals
def bias(ew): return max(2**max(ew-1,0)-1,0)
def shl(v,n): return (v<<n)&M64 if n<64 else 0
def tint(ew,mw,w,x,a=2,b=1):
    e,m,s=fields(ew,mw,x); B=bias(ew); ind=shl(1,max(w-1,0))
    if e==sent(ew,a,b): return ind
    if e<B: return 0
    k=e-B
    if w<=k: return ind
    sg=m|shl(1,mw); n=shl(sg,k-mw) if mw<=k else sg>>(mw-k)
    if s: return ((-n&M64)&((1<<w)-1))&M64 if n<=ind else ind
    return n if n<ind else ind
def tfl(ew,mw,w,x,a=2,b=1):
    e,m,s=fields(ew,mw,x); B=bias(ew); ind=shl(1,max(w-1,0))
    if e==sent(ew,a,b): return 1
    if e<B: return 0 if e==0 and m==0 else 32
    k=e-B
    if w<=k: return 1
    sg=m|shl(1,mw); n=shl(sg,k-mw) if mw<=k else sg>>(mw-k); fr=mw>k and sg&((1<<(mw-k))-1)!=0
    return 1 if not (n<=ind if s else n<ind) else 32 if fr else 0
def cvt(ew,mw,w,x,a=2,b=1,z=0,rc=0):
    e,m,s=fields(ew,mw,x); B=bias(ew); ind=shl(1,max(w-1,0))
    if e==sent(ew,a,b) or B+w<=e: return ind,1
    if e==0 and m==0: return 0,0
    m+=z if e==0 else 1<<mw; sh=B+mw-max(e,1)
    if sh<=0: q,r,h=m<<-sh,0,0
    else: t=min(sh,max(m.bit_length()-1,0)+2); q,r,h=m>>t,m&((1<<t)-1),1<<(t-1)
    n=q+(r!=0 and ((r>h or (r==h and q&1)) if rc==0 else s if rc==1 else 1-s if rc==2 else 0)); T=1<<max(w-1,0)
    return (((-(n&M64)&M64)&((1<<w)-1))&M64 if s else n&M64, 32 if r else 0) if (n<=T if s else n<T) else (ind,1)
def sat():
    rows=[('2365i/2407i/2431i  2^ew -> 3^ew',dict(a=3)),('2367i/2409i/2433i  -1 -> -2',dict(b=2)),('2367o/2409o/2433o  -1 -> -0',dict(b=0)),('2441i  0 -> 1',dict(z=1))]
    fm=[(e,m) for e in range(0,6) for m in range(0,5)] if sys.argv[1]=='toy' else [(8,23),(11,52)]; rnd=random.Random(1)
    for name,mv in rows:
        for fn in ([cvt] if 'z' in mv else [tint,tfl,cvt]):
            in_c=out_same=out_mv=0; red=[]
            for ew,mw in fm:
                X=range(1<<(1+ew+mw)) if sys.argv[1]=='toy' else [(s<<(ew+mw))|(e<<mw)|m for s in (0,1) for e in (0,1,2,bias(ew)-1,bias(ew),bias(ew)+30,bias(ew)+31,bias(ew)+63,bias(ew)+64,2**ew-3,2**ew-2,2**ew-1) for m in (0,1,2,(1<<mw)-1,1<<(mw-1),(1<<(mw-1))-1,rnd.getrandbits(mw))]
                for w in (range(0,70) if sys.argv[1]=='toy' else (8,16,32,64,100,127,128,129,200,1023,1024,1025)):
                    cond = bias(ew)>=3 if 'z' in mv else w<=bias(ew)
                    bad=next((hex(x) for x in X if any(fn(ew,mw,w,x,**({'rc':rc} if fn is cvt else {}))!=fn(ew,mw,w,x,**mv,**({'rc':rc} if fn is cvt else {})) for rc in (range(4) if fn is cvt else (0,)))),None)
                    if cond: in_c+=1; bad and red.append((ew,mw,w,bad))
                    elif bad: out_mv+=1; last=(ew,mw,w,bad)
                    else: out_same+=1
            print(f'{name:34}{fn.__name__:5} under the condition: {in_c} (format, w), red {len(red)} {red[:2]} | outside: moves {out_mv}, same {out_same}', (f'e.g. {last}' if out_mv else ''),flush=True)
def dnlane():
    sg=lambda v,f:(v&((1<<f)-1))-((1<<f) if f and (v>>(f-1))&1 else 0)
    def dn(f,t,x,o=1):
        p=2**max(t-1,0)
        if sg(x,f)<sg(-p,f): return -p&((1<<t)-1)
        if sg(max(p-o,0),f)<sg(x,f): return (p-1)&((1<<t)-1)
        return x&((1<<t)-1)
    i=[0,0];o=[0,0];e=None
    for f in range(0,10):
        for t in range(0,12):
            b=[x for x in range(1<<f) if dn(f,t,x)!=dn(f,t,x,2)]
            if t<=f: i[bool(b)]+=1
            else: o[bool(b)]+=1; e=e or (b and (f,t,b[0]))
    print('4589i under t<=f: same',i[0],'moves',i[1],'| outside: same',o[0],'moves',o[1],'first (f,t,x)',e)
    u=lambda f,t,x,o=1:(1<<t)-1 if max(2**t-o,0)<x else x&((1<<t)-1)
    print('4605i at every (f,t): moves',sum(u(f,t,x)!=u(f,t,x,2) for f in range(11) for t in range(12) for x in range(1<<f)))
def bound():
    import random, math
    r=random.Random(2); n=0; bad={}
    def ck(k,a,b,w):
        nonlocal n; n+=1
        if a!=b: bad.setdefault(k,w)
    bs=math.isqrt
    for i in range(150000):
        x=r.choice([r.getrandbits(32),r.getrandbits(40),(r.randrange(256)<<23)|r.choice([0,1,2,(1<<23)-1,1<<22])]); E=(x>>23)%256; m=(1<<23)+x%(1<<23); q=bs(2**72//(2*m if E%2 else m))
        f=lambda a=2,b=2: (max(189-max(E-E%a,0)//2,0)*2**23+max(q-2**23,0)) if q<2**24 else (max(190-max(E-E%b,0)//2,0)*2**23+max(q//2-2**23,0))
        ck('1617o/1633o one of them',f(),f(a=1),x); ck('1633o',f(),f(b=1),x)
        x=r.choice([r.getrandbits(64),r.getrandbits(70),(r.randrange(2048)<<52)|r.choice([0,1,2,(1<<52)-1])]); E=(x>>52)%2048; m=(1<<52)+x%(1<<52); q=bs(2**158//(m if E%2 else 2*m))
        g=lambda a=1,b=2,c=2**52: (max(1534-(E+1)//2,0)*2**52+max(q-2**52,0)) if q<2**53 else (max(1535-(E+a)//2,0)*2**52+max(q//b-c,0))
        ck('3881i',g(),g(a=2),x); ck('3889i',g(),g(b=3),x); ck('3891i',g(),g(c=2**52+1),x)
    def go(f,n,lo,hi):
        while f and lo+1<hi:
            c=(lo+hi)//2; lo,hi=(c,hi) if c*c<=n else (lo,c); f-=1
        return lo
    for k in range(0,20000):
        w=go(k+1,k,0,k+1); ck('1663i',w,go(k+2,k,0,k+1),k); ck('1663o',w,go(k,k,0,k+1),k); ck('1667i',w,go(k+1,k,0,k+2),k); ck('control 1667o',w,go(k+1,k,0,k),k)
    print(n,'asked; moved:',bad or 'none')
def cls():
    n=red=out=0
    for m in range(0,200):
        for j in range(1,6):
            for d in range(1,1<<j):
                for z in range(-3,13):                        # the shift of m; the pair is shifted by z + j
                    if z+j<=0: continue
                    M=(m<<j)+d; t=min(z+j,max(M.bit_length()-1,0)+2); q,r,h=M>>t,M&((1<<t)-1),1<<(t-1)
                    ok=z>=1 and q==m>>z and r!=0 and r!=h and (r>h)==bool(m>>(z-1)&1) if z>=1 else None
                    if z>=1: n+=1; red+=not ok
                    else: out+=1
    print('shiftOut (m*2^j+d) (z+j), 0<d<2^j, 1<=z: asked',n,'red',red)
{'class': cls, 'toy': sat, 'real': sat, 'dn': dnlane, 'bound': bound}[sys.argv[1]]()
