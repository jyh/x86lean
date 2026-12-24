set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexcd_rows.py ${v:+--$v} > evexcd_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexcd_rows${v:+_$v}.h\"/" evexmov_probe.c > evexcd_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexcd_probe${v:+_$v} evexcd_probe${v:+_$v}.c evexcd_ops.S
done

