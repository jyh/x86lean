set -e
python3 mk_mmxsil_rows.py --set-e > mmxsil_rows_e.h
python3 mk_mmxsil_rows.py --set-e --plant > mmxsil_rows_e_plant.h
cc -O1 -Wall -DSETE -o mmxsil_probe_e mmxsil_probe.c
cc -O1 -Wall -DSETE -DPLANT -o mmxsil_probe_e_plant mmxsil_probe.c
set +e
./mmxsil_probe_e_plant > mmxsil_e_plant.out; rc_plant=$?
./mmxsil_probe_e > mmxsil_e.out; rc=$?
set -e
cat mmxsil_e_plant.out
cat mmxsil_e.out
echo "mmxsil set E plant rc=$rc_plant (want 1) · probe rc=$rc (want 0)"
test "$rc_plant" = 1
grep -q '^VERDICT disagree: 1 of ' mmxsil_e_plant.out
test "$rc" = 0
grep -E '^VERDICT rule: [0-9]+ of [0-9]+ rows agree' mmxsil_e.out

