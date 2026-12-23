#!/bin/bash
# D695: the whole differential at this tree, and the lists by vector. The commands of scripts/run_differential.sh, with x86isa in four processes over four runs of cases, the three checkers side by side, and without the kernel-cost readings.
set -uo pipefail; mkdir -p run; B=.lake/build/bin/x86lean-diff; T=$(date +%s); say(){ echo "[$(( $(date +%s) - T )) s] $*"; }
docker run --rm x86lean-artifact bash scripts/check_oracle_revision.sh || exit 2
$B emit run/lean.txt & a=$!; $B emit-acl2 run/cases.lsp & b=$!; $B emit-asm run/all.s all & c=$!; $B declared run/declared.txt & d=$!
r=0; for p in $a $b $c $d; do wait $p || r=1; done; [ $r = 0 ] || { say EMIT FAILED; exit 2; }
say emitted; python3 lab/cut.py 4 || exit 2
for k in 0 1 2 3; do docker run --rm -v "$PWD:/w" -w /w x86lean-artifact bash -c "/x86lean/vendor/acl2/saved_acl2 < run/drive$k.lsp > run/acl2.$k.out 2>&1" & done; wait
for k in 0 1 2 3; do grep -aE '^(CASE|POST) ' run/acl2.$k.out; done > run/oracle.txt; rm -f run/part*.lsp
say "x86isa: $(grep -c '^CASE ' run/oracle.txt) case records"; echo "sha256 lean.txt $(sha256sum < run/lean.txt | cut -c1-64)"; echo "sha256 cases.lsp $(sha256sum < run/cases.lsp | cut -c1-64)"
$B compare run/lean.txt run/oracle.txt > c0.log 2>&1 & p0=$!; python3 scripts/check_declared_values.py run/lean.txt run/oracle.txt run/declared.txt > c1.log 2>&1 & p1=$!
python3 scripts/check_sse_arith.py run/lean.txt run/oracle.txt run/all.s --by-vector sse.tsv > c2.log 2>&1 & p2=$!; python3 scripts/check_int_cases.py run/lean.txt run/oracle.txt run/all.s --by-vector int.tsv > c3.log 2>&1 & p3=$!
R=0; i=0; for p in $p0 $p1 $p2 $p3; do q=0; wait $p || q=$?; [ $q = 0 ] || R=1; say "check $i rc $q"; i=$((i+1)); done
for i in 0 1 2 3; do echo "== c$i"; tail -25 c$i.log | cut -c1-400; done
python3 artifact/main_table.py run && { $B compare run/main-lean.txt run/main-oracle.txt > m.log 2>&1; echo "MAIN compare rc $? (1 is expected: the other tables' declared entries)"; grep -E '^cases=|vectors ·|spec:' m.log | cut -c1-300; }
cp run/all.s all.s; wc -l sse.tsv int.tsv all.s; say end; exit $R
