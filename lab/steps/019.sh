set -e
python3 mk_cmp_rows.py > cmp_rows.h
gcc -O1 -Wall -o cmp_probe cmp_probe.c cmp_ops.S
for v in plant plant-op; do
  python3 mk_cmp_rows.py --$v > cmp_rows_$v.h
  sed "s/\"cmp_rows.h\"/\"cmp_rows_$v.h\"/" cmp_probe.c > cmp_probe_$v.c
  gcc -O1 -Wall -o cmp_probe_$v cmp_probe_$v.c cmp_ops.S
done

