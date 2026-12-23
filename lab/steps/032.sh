set -e
for v in "" plant plant-op; do
  python3 mk_evexbc_rows.py ${v:+--$v} > evexbc_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexbc_rows${v:+_$v}.h\"/" evexmov_probe.c > evexbc_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexbc_probe${v:+_$v} evexbc_probe${v:+_$v}.c evexbc_ops.S
done

