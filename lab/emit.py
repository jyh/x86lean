# D677: the emission at this tree. The old cases must be record 65's bytes, on the model's side and in the file x86isa reads; the new ones go into the artifact.
import subprocess,hashlib,re,sys
B='.lake/build/bin/x86lean-diff'; new=set(open('lab/new.txt').read().split())
WANT={'lean.txt':'29dbeef58cedcef1e996b5a0ce913134df678dedbcf9b60bcac7f2aae8056aaf','cases.lsp':'7937493e9d8a64d512b71c0481d9a37476381ce380696851b7e030331c0e8517'}
ps=[subprocess.Popen([B,'emit','lean.txt']),subprocess.Popen([B,'emit-acl2','cases.lsp']),subprocess.Popen([B,'emit-asm','all.s','all'])]
rc=[p.wait() for p in ps]; print('emit rc',rc); bad=any(rc)
for f,pat in (('lean.txt',rb'CASE id=([^/\s]+)/'),('cases.lsp',rb'\s*\(:id "([^/"]+)/')):
    P=re.compile(pat); h=hashlib.sha256(); on=False; n=[0,0]; ids=set()
    with open(f,'rb') as g, open('new-'+f,'wb') as o:
        for l in g:
            m=P.match(l)
            if m: v=m[1].decode(); on=v in new; n[on]+=1; ids|={v} if on else set()
            elif f=='cases.lsp' and l.strip()==b'))': on=False
            o.write(l) if on else h.update(l)
    ok=h.hexdigest()==WANT[f]; bad|=not ok or len(ids)!=len(new); print(f'{f}: old cases {n[0]}, new {n[1]} of {len(ids)} vectors; the old are record 65\'s bytes: {ok}')
sys.exit(bad)
