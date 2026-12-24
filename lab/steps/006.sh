set -e
python3 mk_mmxsil_rows.py > mmxsil_rows.h
python3 mk_mmxsil_rows.py --plant > mmxsil_rows_plant.h
cc -O1 -Wall -o mmxsil_probe mmxsil_probe.c
cc -O1 -Wall -DPLANT -o mmxsil_probe_plant mmxsil_probe.c
set +e
./mmxsil_probe_plant > mmxsil_plant.out; rc_plant=$?
./mmxsil_probe > mmxsil.out; rc=$?
set -e
cat mmxsil_plant.out
cat mmxsil.out
echo "mmxsil plant rc=$rc_plant (want 1) · probe rc=$rc (want 0)"
test "$rc_plant" = 1
grep -q '^VERDICT disagree: 1 of ' mmxsil_plant.out
test "$rc" = 0
grep -E '^VERDICT rule: [0-9]+ of [0-9]+ rows agree' mmxsil.out

