set -e
for v in "" plant plant-op; do
  python3 mk_evexk_rows.py ${v:+--$v} > evexk_rows${v:+_$v}.h
  sed "s/\"evexk_rows.h\"/\"evexk_rows${v:+_$v}.h\"/" evexk_probe.c > evexk_build${v:+_$v}.c
  gcc -O1 -Wall -o evexk_probe${v:+_$v} evexk_build${v:+_$v}.c evexk_ops.S
done

