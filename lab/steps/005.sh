set -e
gcc -O0 -Wall -o packss_mm_probe packss_mm_probe.c
gcc -O0 -Wall -DPLANT -o packss_mm_probe_plant packss_mm_probe.c
./packss_mm_probe --cpuid
set +e
./packss_mm_probe_plant > pk_plant.out; rc_plant=$?
./packss_mm_probe > pk.out; rc=$?
set -e
grep -E '^(controls|VERDICT|REFUSED)' pk_plant.out
cat pk.out
echo "packss plant rc=$rc_plant (want 0 or 3, never 2) · probe rc=$rc (want 0)"
test "$rc_plant" != 2 && test "$rc_plant" != 4
grep -q '^VERDICT packsswb oracle (88 of 88)' pk_plant.out
if grep -q '^VERDICT packssdw model' pk_plant.out; then echo 'plant read packssdw MODEL'; exit 1; fi
test "$rc" = 0
grep -E '^VERDICT packsswb (model|oracle) ' pk.out
grep -E '^VERDICT packssdw (model|oracle) ' pk.out

