set -e
for v in "" plant plant-op; do
  python3 mk_evexrs_rows.py ${v:+--$v} > evexrs_rows${v:+_$v}.h
  sed "s/\"evexkf_rows.h\"/\"evexrs_rows${v:+_$v}.h\"/" evexkf_probe.c > evexrs_build${v:+_$v}.c
  gcc -O1 -Wall -DKF_ZOUT -o evexrs_probe${v:+_$v} evexrs_build${v:+_$v}.c evexrs_ops.S
done

