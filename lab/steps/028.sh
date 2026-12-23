set -e
for v in "" plant plant-op; do
  python3 mk_evexb_rows.py ${v:+--$v} > evexb_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexb_rows${v:+_$v}.h\"/" evexmov_probe.c > evexb_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexb_probe${v:+_$v} evexb_probe${v:+_$v}.c evexb_ops.S
done

