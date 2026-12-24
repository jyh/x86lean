set -e
for v in "" plant plant-op; do
  python3 mk_evexperm_rows.py ${v:+--$v} > evexperm_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexperm_rows${v:+_$v}.h\"/" evexmov_probe.c > evexperm_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexperm_probe${v:+_$v} evexperm_probe${v:+_$v}.c evexperm_ops.S
done

