set -e
python3 mk_vexfp_rows.py > vexfp_rows.h
gcc -O1 -Wall -o vexfp_probe vexfp_probe.c vexfp_ops.S
for v in plant plant-op; do
  python3 mk_vexfp_rows.py --$v > vexfp_rows_$v.h
  sed "s/\"vexfp_rows.h\"/\"vexfp_rows_$v.h\"/" vexfp_probe.c > vexfp_probe_$v.c
  gcc -O1 -Wall -o vexfp_probe_$v vexfp_probe_$v.c vexfp_ops.S
done

