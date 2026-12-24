set -e
for v in "" plant plant-op; do
  python3 mk_resfp_rows.py ${v:+--$v} > resfp_rows${v:+_$v}.h
  sed "s/\"vexfp_rows.h\"/\"resfp_rows${v:+_$v}.h\"/" vexfp_probe.c > resfp_probe${v:+_$v}.c
  gcc -O1 -Wall -o resfp_probe${v:+_$v} resfp_probe${v:+_$v}.c resfp_ops.S
done

