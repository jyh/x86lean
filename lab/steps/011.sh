set -e
python3 mk_mmxsil_rows.py --set-f > mmxsil_rows_f.h
python3 mk_mmxsil_rows.py --set-f --plant > mmxsil_rows_f_plant.h
cc -O1 -Wall -DSETF -o mmxsil_probe_f mmxsil_probe.c
cc -O1 -Wall -DSETF -DPLANT -o mmxsil_probe_f_plant mmxsil_probe.c
set +e
./mmxsil_probe_f_plant > mmxsil_f_plant.out; rc_plant=$?
./mmxsil_probe_f > mmxsil_f.out; rc=$?
set -e
cat mmxsil_f_plant.out
cat mmxsil_f.out
echo "mmxsil set F plant rc=$rc_plant (want 1) · probe rc=$rc (want 0)"
test "$rc_plant" = 1
grep -q '^VERDICT disagree: 1 of ' mmxsil_f_plant.out
test "$rc" = 0
grep -E '^VERDICT rule: 54 of 54 rows agree' mmxsil_f.out

