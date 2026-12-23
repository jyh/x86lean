set -e
gcc -O0 -Wall -o pmaddwd_mm_probe pmaddwd_mm_probe.c
gcc -O0 -Wall -DPLANT -o pmaddwd_mm_probe_plant pmaddwd_mm_probe.c
./pmaddwd_mm_probe --cpuid
set +e
./pmaddwd_mm_probe_plant > pm_plant.out; rc_plant=$?
./pmaddwd_mm_probe > pm.out; rc=$?
set -e
cat pm_plant.out
cat pm.out
echo "pmaddwd plant rc=$rc_plant (want 3) · probe rc=$rc (want 0)"
test "$rc_plant" = 3
grep -q '^VERDICT mixed (model 0, oracle 0' pm_plant.out
test "$rc" = 0
grep -E '^VERDICT (model|oracle) ' pm.out

