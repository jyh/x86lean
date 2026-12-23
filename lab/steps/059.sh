set -e
for v in "" plant plant-op; do
  python3 mk_evexfk_rows.py ${v:+--$v} > evexfk_rows${v:+_$v}.h
  sed "s/\"evexkf_rows.h\"/\"evexfk_rows${v:+_$v}.h\"/" evexkf_probe.c > evexfk_build${v:+_$v}.c
  gcc -O1 -Wall -DKF_ZOUT -o evexfk_probe${v:+_$v} evexfk_build${v:+_$v}.c evexfk_ops.S
done

