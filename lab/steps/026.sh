set -e
for v in "" plant plant-op; do
  python3 mk_tail_rows.py ${v:+--$v} > tail_rows${v:+_$v}.h
  sed "s/\"vexfp_rows.h\"/\"tail_rows${v:+_$v}.h\"/" vexfp_probe.c > tail_probe${v:+_$v}.c
  gcc -O1 -Wall -o tail_probe${v:+_$v} tail_probe${v:+_$v}.c tail_ops.S
done

