set -e
for v in "" plant plant-op; do
  python3 mk_evexkw_rows.py ${v:+--$v} > evexkw_rows${v:+_$v}.h
  sed "s/\"evexkw_rows.h\"/\"evexkw_rows${v:+_$v}.h\"/" evexkw_probe.c > evexkw_build${v:+_$v}.c
  gcc -O1 -Wall -o evexkw_probe${v:+_$v} evexkw_build${v:+_$v}.c evexkw_ops.S
done

