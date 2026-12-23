set -e
for v in "" plant plant-gpr plant-mem plant-op; do
  python3 mk_evexc4_rows.py ${v:+--$v} > evexc4_rows${v:+_$v}.h
  if [ -n "$v" ]; then sed "s/\"evexc4_rows.h\"/\"evexc4_rows_$v.h\"/" evexc4_probe.c > evexc4_probe_$v.c; fi
  gcc -O1 -Wall -o evexc4_probe${v:+_$v} evexc4_probe${v:+_$v}.c evexc4_ops.S
done

