set -e
gcc -O1 -Wall -o cet_probe cet_probe.c cet_ops.S
set +e
./cet_probe --plant > cet_plant.out; prc=$?
./cet_probe > cet.out; rc=$?
set -e
echo "cet plant rc=$prc (want 1) · DIFF $(grep -c '^DIFF' cet_plant.out) (want 4)"
test "$prc" = 1
test "$(grep -c '^DIFF' cet_plant.out)" = 4
cat cet.out
echo "cet probe rc=$rc (want 0)"
test "$rc" = 0

