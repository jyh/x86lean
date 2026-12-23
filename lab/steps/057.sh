set -e
for v in "" plant plant-op; do
  python3 mk_evexkb_rows.py ${v:+--$v} > evexkb_rows${v:+_$v}.h
  sed "s/\"evexkf_rows.h\"/\"evexkb_rows${v:+_$v}.h\"/" evexkf_probe.c > evexkb_build${v:+_$v}.c
  gcc -O1 -Wall -DKF_ZOUT -o evexkb_probe${v:+_$v} evexkb_build${v:+_$v}.c evexkb_ops.S
done

