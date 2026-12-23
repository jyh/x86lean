set -e
gcc -O0 -Wall -o mmx87_probe mmx87_probe.c
gcc -O0 -Wall -DPLANT -o mmx87_probe_plant mmx87_probe.c
./mmx87_probe --cpuid
set +e
./mmx87_probe_plant > mmx87_plant.out; rc_plant=$?
./mmx87_probe > mmx87.out; rc=$?
set -e
cat mmx87_plant.out
cat mmx87.out
echo "mmx87 plant rc=$rc_plant (want 2) · probe rc=$rc (want 0)"
test "$rc_plant" = 2
grep -q '^DIFF ld_movd_p0 ' mmx87_plant.out
test "$rc" = 0
grep -E '^VERDICT (rule|x86isa) ' mmx87.out
# ⭐ D410: EMMS judged with TOP (from P7: every tag empty AND TOP 0, silicon's reading at run 46404610508). The line is
# printed, then GATED: the model writes fpTop := 0, so a runner reading DIFF here (TOP kept, or tags not emptied)
# disagrees with the model, and this step reds (paper's read of #223, LOW-2). The two plants (emms as a touching movq;
# as ffree st(0), tags empty but TOP KEPT at 7) must each read DIFF, or the judgement cannot fail.
grep -E '^(RULE|DIFF) emms_j7 ' mmx87.out
grep -q '^RULE emms_j7 ' mmx87.out
gcc -O0 -Wall -DPLANT_EMMS_TOUCH -o mmx87_probe_et mmx87_probe.c
gcc -O0 -Wall -DPLANT_EMMS_TOPKEPT -o mmx87_probe_e0 mmx87_probe.c
set +e
./mmx87_probe_et > mmx87_et.out; ./mmx87_probe_e0 > mmx87_e0.out
set -e
grep -E '^(RULE|DIFF) emms_j7 ' mmx87_et.out mmx87_e0.out
grep -q '^DIFF emms_j7 ' mmx87_et.out
grep -q '^DIFF emms_j7 ' mmx87_e0.out
# ⭐ D411 prediction 3: the touch after PMOVMSKB and MOVNTQ (no MMX register written), from P7. REPORTED like emms_j7;
# the plant runs a non-MMX add in both places and must read DIFF on both, or the judgement cannot fail.
grep -E '^(RULE|DIFF) pmovmskb_j7 ' mmx87.out
grep -E '^(RULE|DIFF) movntq_j7 ' mmx87.out
gcc -O0 -Wall -DPLANT_D411_NOTOUCH -o mmx87_probe_nt mmx87_probe.c
set +e
./mmx87_probe_nt > mmx87_nt.out
set -e
grep -E '^(RULE|DIFF) (pmovmskb|movntq)_j7 ' mmx87_nt.out
grep -q '^DIFF pmovmskb_j7 ' mmx87_nt.out
grep -q '^DIFF movntq_j7 ' mmx87_nt.out
# ⭐ D415 prediction 3 (f): the touch after PINSRW (writes %mm0) and PEXTRW (writes a GPR), from P7. REPORTED like
# D411's; the plant runs a non-MMX add in both places and must read DIFF on both.
grep -E '^(RULE|DIFF) pinsrw_j7 ' mmx87.out
grep -E '^(RULE|DIFF) pextrw_j7 ' mmx87.out
gcc -O0 -Wall -DPLANT_D415_NOTOUCH -o mmx87_probe_nt415 mmx87_probe.c
set +e
./mmx87_probe_nt415 > mmx87_nt415.out
set -e
grep -E '^(RULE|DIFF) (pinsrw|pextrw)_j7 ' mmx87_nt415.out
grep -q '^DIFF pinsrw_j7 ' mmx87_nt415.out
grep -q '^DIFF pextrw_j7 ' mmx87_nt415.out
# ⭐ D436 §5 (o)/(p): the touch after MOVQ2DQ (reads %mm1) and MOVDQ2Q (writes %mm0), from P7. REPORTED like
# D415's; the plant runs a non-MMX add in both places and must read DIFF on both.
grep -E '^(RULE|DIFF) movq2dq_j7 ' mmx87.out
grep -E '^(RULE|DIFF) movdq2q_j7 ' mmx87.out
gcc -O0 -Wall -DPLANT_D436_NOTOUCH -o mmx87_probe_nt436 mmx87_probe.c
set +e
./mmx87_probe_nt436 > mmx87_nt436.out
set -e
grep -E '^(RULE|DIFF) (movq2dq|movdq2q)_j7 ' mmx87_nt436.out
grep -q '^DIFF movq2dq_j7 ' mmx87_nt436.out
grep -q '^DIFF movdq2q_j7 ' mmx87_nt436.out

