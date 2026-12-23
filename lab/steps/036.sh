set -e
for v in "" plant plant-op; do
  python3 mk_evexfp_rows.py ${v:+--$v} > evexfp_rows${v:+_$v}.h
  if [ -n "$v" ]; then sed "s/\"evexfp_rows.h\"/\"evexfp_rows_$v.h\"/" evexfp_probe.c > evexfp_probe_$v.c; fi
  gcc -O1 -Wall -o evexfp_probe${v:+_$v} evexfp_probe${v:+_$v}.c evexfp_ops.S
done

