set -e
for v in "" plant plant-flags plant-op; do
  python3 mk_klogic_rows.py ${v:+--$v} > klogic_rows${v:+_$v}.h
  sed "s/\"kmask_rows.h\"/\"klogic_rows${v:+_$v}.h\"/" kmask_probe.c > klogic_build${v:+_$v}.c
  gcc -O1 -Wall -o klogic_probe${v:+_$v} klogic_build${v:+_$v}.c klogic_ops.S
done

