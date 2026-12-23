# run/cases.lsp into K runs of whole cases, each a file x86isa reads, and its driver
import re,sys
K=int(sys.argv[1]); P=re.compile(r'\s*\(:id "'); C=[]
for l in open('run/cases.lsp'):
    if P.match(l): C.append([])
    if C and l.strip()!='))': C[-1].append(l)
n=len(C); print('cases',n)
for k in range(K):
    open(f'run/part{k}.lsp','w').write('(in-package "X86ISA")\n\n(defconst *x86lean-cases*\n \'(\n'+''.join(''.join(c) for c in C[k*n//K:(k+1)*n//K])+'\n  ))\n')
    open(f'run/drive{k}.lsp','w').write('(include-book "projects/x86isa/tools/execution/init-state" :dir :system :ttags :all)\n(include-book "projects/x86isa/machine/x86" :dir :system :ttags :all)\n'
     '(set-fmt-hard-right-margin 100000 state)\n(set-fmt-soft-right-margin 99000 state)\n(ld "scripts/x86isa_driver.lisp")\n'+f'(ld "run/part{k}.lsp")\n(in-package "X86ISA")\n(x86l-run-all *x86lean-cases* x86 state)\n')
