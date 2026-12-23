set -e
for v in "" plant plant-op; do
  python3 mk_evexkr_rows.py ${v:+--$v} > evexkr_rows${v:+_$v}.h
  sed "s/\"evexkf_rows.h\"/\"evexkr_rows${v:+_$v}.h\"/" evexkf_probe.c > evexkr_build${v:+_$v}.c
  gcc -O1 -Wall -DKF_ZOUT -o evexkr_probe${v:+_$v} evexkr_build${v:+_$v}.c evexkr_ops.S
done

