set -e
for v in "" plant plant-op; do
  python3 mk_pcmp_rows.py ${v:+--$v} > pcmp_rows${v:+_$v}.h
  sed "s/\"vexfp_rows.h\"/\"pcmp_rows${v:+_$v}.h\"/" vexfp_probe.c > pcmp_probe${v:+_$v}.c
  gcc -O1 -Wall -o pcmp_probe${v:+_$v} pcmp_probe${v:+_$v}.c pcmp_ops.S
done

