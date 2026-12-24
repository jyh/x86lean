set -e
for v in "" plant plant-op; do
  python3 mk_evexmd_rows.py ${v:+--$v} > evexmd_rows${v:+_$v}.h
  sed "s/\"evexkf_rows.h\"/\"evexmd_rows${v:+_$v}.h\"/" evexkf_probe.c > evexmd_build${v:+_$v}.c
  gcc -O1 -Wall -DKF_ZOUT -o evexmd_probe${v:+_$v} evexmd_build${v:+_$v}.c evexmd_ops.S
done

