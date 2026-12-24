set -e
python3 mk_movmsk_rows.py > movmsk_rows.h
gcc -O1 -Wall -o movmsk_probe movmsk_probe.c movmsk_ops.S
for v in plant plant-op; do
  python3 mk_movmsk_rows.py --$v > movmsk_rows_$v.h
  sed "s/\"movmsk_rows.h\"/\"movmsk_rows_$v.h\"/" movmsk_probe.c > movmsk_probe_$v.c
  gcc -O1 -Wall -o movmsk_probe_$v movmsk_probe_$v.c movmsk_ops.S
done

