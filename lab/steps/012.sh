set -e
python3 mk_mxcsr_rows.py > mxcsr_rows.h
gcc -O1 -Wall -o mxcsr_probe mxcsr_probe.c mxcsr_ops.S mxcsr_main.S
for v in plant plant-vendor plant-op; do
  python3 mk_mxcsr_rows.py --$v > mxcsr_rows_$v.h
  sed "s/\"mxcsr_rows.h\"/\"mxcsr_rows_$v.h\"/" mxcsr_probe.c > mxcsr_probe_$v.c
  gcc -O1 -Wall -o mxcsr_probe_$v mxcsr_probe_$v.c mxcsr_ops.S mxcsr_main.S
done

