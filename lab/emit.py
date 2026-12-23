# D678 to D681: the emission at this tree. The old cases (a vector's states below OLD) must be record 66's bytes, on the model's side and in the file x86isa reads; the new ones go into the artifact.
import subprocess,hashlib,re,sys,collections
B='.lake/build/bin/x86lean-diff'
WANT={'lean.txt':'0be9455e11f4f8a1674d13383c5cb26536153555466f9c28f820a29f1f18f37c','cases.lsp':'43be1bca438558ed29f196da45b46c66beaf832419f62e737240fecad519c4c2'}
BR=set('jmp_ind call_ind jmp_m call_m retq fm_rep_retq call_rsp call_m_rsp bt_mr_q'.split())
DV=set('div_b div_w div_l div_q div_mb div_mq idiv_b idiv_w idiv_l idiv_q idiv_mb idiv_mq xr_div_r15 xr_idiv_r14 xr_div_rbp xr_idiv_rsi fm_idiv_m_l fm_div_m_l fm_div_m_w div_rax_q div_al_b idiv_rdx_l'.split())
OLD={**{v:93 for v in BR},**{v:113 for v in DV},**{v:93 for v in 'mmx_psllw_rr mmx_psllw_rm mmx_pslld_rr mmx_pslld_rm mmx_psllq_rr mmx_psllq_rm mmx_psrlw_rr mmx_psrlw_rm mmx_psrld_rr mmx_psrld_rm mmx_psrlq_rr mmx_psrlq_rm mmx_psraw_rr mmx_psraw_rm mmx_psrad_rr mmx_psrad_rm psllw_x psllw_m pslld_x pslld_m psllq_x psllq_m psrlw_x psrlw_m psrld_x psrld_m psrlq_x psrlq_m psraw_x psraw_m psrad_x psrad_m psrad_x2x3 psraw_m_disp'.split()},**{v:98 for v in 'shl_r_cl_b shr_r_cl_b sar_r_cl_b rol_r_cl_b ror_r_cl_b shr_cl_cl_b ror_cl_ch_b'.split()},**{v:98 for v in 'shl_m_cl_b shr_m_cl_b sar_m_cl_b rol_m_cl_b ror_m_cl_b'.split()},**{v:130 for v in 'rcl_r_cl_b rcr_r_cl_b rcl_m_cl_b rcr_m_cl_b'.split()}}
ps=[subprocess.Popen([B,'emit','lean.txt']),subprocess.Popen([B,'emit-acl2','cases.lsp']),subprocess.Popen([B,'emit-asm','all.s','all'])]
rc=[p.wait() for p in ps]; print('emit rc',rc); bad=any(rc)
for f,pat in (('lean.txt',rb'CASE id=([^/\s]+)/(\d+)'),('cases.lsp',rb'\s*\(:id "([^/"]+)/(\d+)')):
    P=re.compile(pat); h=hashlib.sha256(); on=False; n=[0,0]; ids=collections.Counter(); low=collections.Counter()
    with open(f,'rb') as g, open('new-'+f,'wb') as o:
        for l in g:
            m=P.match(l)
            if m:
                v=m[1].decode(); on=int(m[2])>=OLD.get(v,10**9); n[on]+=1; ids[v]+=on
            elif f=='cases.lsp' and l.strip()==b'))': on=False
            if not on and l.startswith(b'UNDEF') and b'rax.lo16' in l:  # D679: the one change of an old record; undone here, and counted
                low[v]+=1; l=l.replace(b'rax.lo16',b'rax')
            o.write(l) if on else h.update(l)
    print(f, 'lines named by the low part among the old:', sum(low.values()), dict(low)); bad|=sum(low.values())!=(171 if f=='lean.txt' else 0)
    ids=+ids; ok=h.hexdigest()==WANT[f]; k=set(ids)==set(OLD); bad|=not ok or not k
    print(f'{f}: old cases {n[0]}, new {n[1]} of {len(ids)} vectors (the named ones: {k}); by count {dict(collections.Counter(ids.values()))}; the old are record 66\'s bytes: {ok}')
sys.exit(bad)
