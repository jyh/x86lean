set -e
for v in "" plant plant-op; do
  python3 mk_kmask_rows.py ${v:+--$v} > kmask_rows${v:+_$v}.h
  sed "s/\"kmask_rows.h\"/\"kmask_rows${v:+_$v}.h\"/" kmask_probe.c > kmask_build${v:+_$v}.c
  gcc -O1 -Wall -o kmask_probe${v:+_$v} kmask_build${v:+_$v}.c kmask_ops.S
done

