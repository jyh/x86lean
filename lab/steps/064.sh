set -e
for v in "" plant plant-op; do
  python3 mk_evexkd_rows.py ${v:+--$v} > evexkd_rows${v:+_$v}.h
  sed "s/\"evexkf_rows.h\"/\"evexkd_rows${v:+_$v}.h\"/" evexkf_probe.c > evexkd_build${v:+_$v}.c
  gcc -O1 -Wall -DKF_ZOUT -o evexkd_probe${v:+_$v} evexkd_build${v:+_$v}.c evexkd_ops.S
done

