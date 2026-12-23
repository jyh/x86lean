set -e
python3 mk_mmxsil_rows.py --set-c > mmxsil_rows_c.h
python3 mk_mmxsil_rows.py --set-c --plant > mmxsil_rows_c_plant.h
cc -O1 -Wall -DSETC -o mmxsil_probe_c mmxsil_probe.c
cc -O1 -Wall -DSETC -DPLANT -o mmxsil_probe_c_plant mmxsil_probe.c
set +e
./mmxsil_probe_c_plant > mmxsil_c_plant.out; rc_plant=$?
./mmxsil_probe_c > mmxsil_c.out; rc=$?
set -e
cat mmxsil_c_plant.out
cat mmxsil_c.out
echo "mmxsil set C plant rc=$rc_plant (want 1) · probe rc=$rc (want 0)"
test "$rc_plant" = 1
grep -q '^VERDICT disagree: 1 of ' mmxsil_c_plant.out
test "$rc" = 0
grep -E '^VERDICT rule: [0-9]+ of [0-9]+ rows agree' mmxsil_c.out

