set -e
for v in "" plant plant-op; do
  python3 mk_evexlo_rows.py ${v:+--$v} > evexlo_rows${v:+_$v}.h
  sed "s/\"evexlo_rows.h\"/\"evexlo_rows${v:+_$v}.h\"/" evexlo_probe.c > evexlo_build${v:+_$v}.c
  gcc -O1 -Wall -o evexlo_probe${v:+_$v} evexlo_build${v:+_$v}.c evexlo_ops.S
done

