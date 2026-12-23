# each fault planted in Main.lean, elaborated alone, two at a time: a guard of the file must refuse it
import subprocess,concurrent.futures as cf,sys
t=open('Main.lean').read()
PAIR="    && (d.pair.map (fun p => if d.anyLane then lanePairMatches p x y else pairMatches p x y)).getD true\n"
i=t.index('def excuses '); j=t.index('/-- ⚠️ `divs` IS A PARAMETER'); a=t.index('def deadStates '); b=t.index("/-! ### `deadStates`' arms")
def ed(lo,hi,x,y): s=t[lo:hi]; assert s.count(x)==1,(s.count(x),x); return t[:lo]+s.replace(x,y)+t[hi:]
M=[('control',t),('excuses: the pair is not asked',ed(i,j,PAIR,'')),('excuses: the states are not asked',ed(i,j,'\n    && d.states.contains (caseState id)','')),
 ('excuses: an empty list is every state',ed(i,j,'d.states.contains (caseState id)','(d.states.isEmpty || d.states.contains (caseState id))')),
 ('excuses: `refused` by the general rule',ed(i,j,'if field == "refused" then refusedDeclared id x y d\n  else ','')),
 ('deadStates: any entry that fired there will do',ed(a,b,'!used.contains (i, n)','!used.toList.any (·.2 == n)')),
 ('deadStates: an entry with no states is alive',ed(a,b,'d.states.isEmpty || ','')),
 ('deadStates: the last entry that excuses',ed(a,b,'divs.findIdx? (excuses d.id d.field d.lhs d.rhs)','(divs.zipIdx.reverse.find? (fun e => excuses d.id d.field d.lhs d.rhs e.1)).map (·.2)'))]
def go(k):
    f=f'LabMut{k}.lean'; open(f,'w').write(M[k][1]); p=subprocess.run(['lake','env','lean',f],capture_output=True,text=True); e=[l for l in (p.stdout+p.stderr).split('\n') if ': error' in l]
    ok=(p.returncode==0 and not e) if k==0 else (bool(e) and all('error' in x for x in e)); return ok,f"{'ok ' if ok else 'NOT AS WANTED'} {M[k][0]}: rc {p.returncode}, {len(e)} errors; {e[0][:150] if e else ''}"
with cf.ThreadPoolExecutor(2) as ex: R=list(ex.map(go,range(len(M))))
print('\n'.join(r for _,r in R)); g=sum(o for o,_ in R); print(f'SUM {g} of {len(M)}'); sys.exit(g!=len(M))
