set -e
python3 mk_mmxmov_rows.py > mmxmov_rows.h
python3 mk_mmxmov_rows.py --plant > mmxmov_rows_plant.h
gcc -O1 -Wall -o mmxmov_probe mmxmov_probe.c
gcc -O1 -Wall -DPLANT -o mmxmov_probe_plant mmxmov_probe.c
set +e
./mmxmov_probe_plant > mmxmov_plant.out; prc=$?
./mmxmov_probe > mmxmov.out; rc=$?
set -e
echo "mmxmov plant rc=$prc (want 1) · DIFF $(grep -c '^DIFF' mmxmov_plant.out) (want 1)"
test "$prc" = 1
test "$(grep -c '^DIFF' mmxmov_plant.out)" = 1
grep -q '^DIFF movq2dq_s3 ' mmxmov_plant.out
grep -E '^DIFF|^REFUSED' mmxmov.out || true
tail -1 mmxmov.out
echo "mmxmov probe rc=$rc (want 0)"
test "$rc" = 0

