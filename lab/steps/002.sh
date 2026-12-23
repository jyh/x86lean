set -e
for v in "" plant plant-op plant-hi; do
  python3 mk_vexsilbm_rows.py ${v:+--$v} > vexsilbm_rows${v:+_$v}.h
  sed "s/\"vexsile_rows.h\"/\"vexsilbm_rows${v:+_$v}.h\"/" vexsile_probe.c > vexsilbm_build${v:+_$v}.c
  gcc -O1 -o vexsilbm_probe${v:+_$v} vexsilbm_build${v:+_$v}.c vexsilbm_ops.S
done
set +e
./vexsilbm_probe_plant > vexsilbm_plant.out; rc_plant=$?
./vexsilbm_probe_plant-op > vexsilbm_plant-op.out; rc_op=$?
./vexsilbm_probe_plant-hi > vexsilbm_plant-hi.out; rc_hi=$?
./vexsilbm_probe > vexsilbm.out; rc=$?
set -e
grep -h '^DIFF' vexsilbm_plant.out vexsilbm_plant-hi.out || true
grep '^REFUSED' vexsilbm_plant-op.out || true
echo "vexsilbm plant rc=$rc_plant (want 1) · plant-op rc=$rc_op (want 2) · plant-hi rc=$rc_hi (want 1)"
test "$rc_plant" = 1
test "$(grep -c '^DIFF' vexsilbm_plant.out)" = 1
grep -q '^DIFF vpblendd256_m5a_s1 ' vexsilbm_plant.out
test "$rc_hi" = 1
test "$(grep -c '^DIFF' vexsilbm_plant-hi.out)" = 1
grep -q '^DIFF vpblendvb128_mk3_s1 ' vexsilbm_plant-hi.out
test "$rc_op" = 2
grep -q '^REFUSED x_vpblendd128_m5a:' vexsilbm_plant-op.out
head -1 vexsilbm.out
grep -v '^ok  ' vexsilbm.out || true
n=$(python3 mk_vexsilbm_rows.py --summary | sed -n 's/^rows \([0-9][0-9]*\) functions .*/\1/p')
echo "vexsilbm probe rc=$rc (want 0) · rows the generator derives: ${n:-NONE}"
test "$rc" = 0
test -n "$n"
grep -q "^rows $n disagreements 0\$" vexsilbm.out

