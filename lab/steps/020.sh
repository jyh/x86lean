set -e
python3 mk_cvt_rows.py > cvt_rows.h
gcc -O1 -Wall -o cvt_probe cvt_probe.c cvt_ops.S
for v in plant plant-op; do
  python3 mk_cvt_rows.py --$v > cvt_rows_$v.h
  sed "s/\"cvt_rows.h\"/\"cvt_rows_$v.h\"/" cvt_probe.c > cvt_probe_$v.c
  gcc -O1 -Wall -o cvt_probe_$v cvt_probe_$v.c cvt_ops.S
done

