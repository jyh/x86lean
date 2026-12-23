set -e
for v in "" plant plant-op; do
  python3 mk_evexsd_rows.py ${v:+--$v} > evexsd_rows${v:+_$v}.h
  sed "s/\"evexkf_rows.h\"/\"evexsd_rows${v:+_$v}.h\"/" evexkf_probe.c > evexsd_build${v:+_$v}.c
  gcc -O1 -Wall -DKF_ZOUT -o evexsd_probe${v:+_$v} evexsd_build${v:+_$v}.c evexsd_ops.S
done

