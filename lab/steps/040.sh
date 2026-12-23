set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexperm2_rows.py ${v:+--$v} > evexperm2_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexperm2_rows${v:+_$v}.h\"/" evexmov_probe.c > evexperm2_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexperm2_probe${v:+_$v} evexperm2_probe${v:+_$v}.c evexperm2_ops.S
done

