set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexvbmi2_rows.py ${v:+--$v} > evexvbmi2_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexvbmi2_rows${v:+_$v}.h\"/" evexmov_probe.c > evexvbmi2_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexvbmi2_probe${v:+_$v} evexvbmi2_probe${v:+_$v}.c evexvbmi2_ops.S
done

