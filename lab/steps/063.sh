set -e
for v in "" plant plant-op; do
  python3 mk_evexkv_rows.py ${v:+--$v} > evexkv_rows${v:+_$v}.h
  sed "s/\"evexkw_rows.h\"/\"evexkv_rows${v:+_$v}.h\"/" evexkw_probe.c > evexkv_build${v:+_$v}.c
  gcc -O1 -Wall -o evexkv_probe${v:+_$v} evexkv_build${v:+_$v}.c evexkv_ops.S
done

