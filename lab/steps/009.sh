set -e
python3 mk_mmxsil_rows.py --set-d > mmxsil_rows_d.h
python3 mk_mmxsil_rows.py --set-d --plant > mmxsil_rows_d_plant.h
cc -O1 -Wall -DSETD -o mmxsil_probe_d mmxsil_probe.c
cc -O1 -Wall -DSETD -DPLANT -o mmxsil_probe_d_plant mmxsil_probe.c
set +e
./mmxsil_probe_d_plant > mmxsil_d_plant.out; rc_plant=$?
./mmxsil_probe_d > mmxsil_d.out; rc=$?
set -e
cat mmxsil_d_plant.out
cat mmxsil_d.out
echo "mmxsil set D plant rc=$rc_plant (want 1) · probe rc=$rc (want 0)"
test "$rc_plant" = 1
grep -q '^VERDICT disagree: 1 of ' mmxsil_d_plant.out
test "$rc" = 0
grep -E '^VERDICT rule: [0-9]+ of [0-9]+ rows agree' mmxsil_d.out

