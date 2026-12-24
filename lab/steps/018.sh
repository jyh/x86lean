set -e
python3 mk_fma_rows.py > fma_rows.h
gcc -O1 -Wall -o fma_probe fma_probe.c fma_ops.S
for v in plant plant-op; do
  python3 mk_fma_rows.py --$v > fma_rows_$v.h
  sed "s/\"fma_rows.h\"/\"fma_rows_$v.h\"/" fma_probe.c > fma_probe_$v.c
  gcc -O1 -Wall -o fma_probe_$v fma_probe_$v.c fma_ops.S
done

