# D683: the emission at this tree. The old cases (a vector's states below OLD) must be record 67's bytes, on the model's side and in the file x86isa reads; the new ones go into the artifact.
import subprocess,hashlib,re,sys,collections
B='.lake/build/bin/x86lean-diff'
WANT={'lean.txt':'ba244fc02a6f177e332c8e5f65e5742509d3e1fa93e8af446d7f44a78f709971','cases.lsp':'52dfd71078be6c89267560d786fcc09df4e4e560e5b1fd0501bd933aa749a8b1'}
OLD={v:93 for v in 'comisd_x1_x0 comiss_x1_x0 ucomisd_x1_x0 ucomiss_x1_x0 comisd_x0_x0 comiss_x5_x3 ucomisd_x5_x3 ucomiss_x3_x5 comiss_m_x1 comiss_m_x9 comisd_m_x1 comisd_m_x9 ucomiss_m_x1 ucomiss_m_x9 ucomisd_m_x1 ucomisd_m_x9 cvttss2si_x4_eax cvttss2si_x12_ecx cvttss2si_x0_eax cvttss2si_x3_rax cvttss2si_x5_r9 cvttsd2si_x0_eax cvttsd2si_x3_rax cvttsd2si_x5_r10d cvttsd2si_x9_rdx mulsd_x1_x0 mulsd_x8_x0 mulss_x1_x0 mulss_x8_x0 addsd_x1_x0 subsd_x1_x0 divsd_x1_x0 divsd_x13_x0 addss_x1_x0 subss_x1_x0 divss_x1_x0 divss_x13_x0 cvtsd2ss_x1_x0 mulps_x15_x0 mulps_x7_x0 mulpd_x15_x0 addps_x15_x0 addps_x7_x0 addpd_x15_x0 subps_x15_x0 subps_x2_x0 subpd_x15_x0 divpd_x15_x0 divpd_x5_x0 fm_divps_rr cvtsd2si_x0_eax cvtsd2si_x11_r9d cvtsd2si_x0_rax cvtsd2si_x11_r9 cvtss2si_x0_eax cvtss2si_x11_r9d cvtss2si_x0_rax cvtss2si_x11_r9 cvtpd2ps_x2_x1 cvtpd2ps_x9_x10'.split()}  # D683's 60 vectors, by constructor; states 0 to 92 are record 67's
ps=[subprocess.Popen([B,'emit','lean.txt']),subprocess.Popen([B,'emit-acl2','cases.lsp']),subprocess.Popen([B,'emit-asm','all.s','all'])]
rc=[p.wait() for p in ps]; print('emit rc',rc); bad=any(rc)
for f,pat in (('lean.txt',rb'CASE id=([^/\s]+)/(\d+)'),('cases.lsp',rb'\s*\(:id "([^/"]+)/(\d+)')):
    P=re.compile(pat); h=hashlib.sha256(); on=False; n=[0,0]; ids=collections.Counter()
    with open(f,'rb') as g, open('new-'+f,'wb') as o:
        for l in g:
            m=P.match(l)
            if m:
                v=m[1].decode(); on=int(m[2])>=OLD.get(v,10**9); n[on]+=1; ids[v]+=on
            elif f=='cases.lsp' and l.strip()==b'))': on=False
            o.write(l) if on else h.update(l)
    ids=+ids; ok=h.hexdigest()==WANT[f]; k=set(ids)==set(OLD); bad|=not ok or not k
    print(f'{f}: old cases {n[0]}, new {n[1]} of {len(ids)} vectors (the named ones: {k}); by count {dict(collections.Counter(ids.values()))}; the old are record 67\'s bytes: {ok}')
sys.exit(bad)
