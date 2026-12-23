set -e
python3 mk_resid_rows.py > resid_rows.h
gcc -O1 -Wall -o resid_probe resid_probe.c resid_ops.S
for v in plant plant-op; do
  python3 mk_resid_rows.py --$v > resid_rows_$v.h
  sed "s/\"resid_rows.h\"/\"resid_rows_$v.h\"/" resid_probe.c > resid_probe_$v.c
  gcc -O1 -Wall -o resid_probe_$v resid_probe_$v.c resid_ops.S
done

