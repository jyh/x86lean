set -e
for v in "" plant plant-op; do
  python3 mk_evexkm_rows.py ${v:+--$v} > evexkm_rows${v:+_$v}.h
  sed "s/\"evexkf_rows.h\"/\"evexkm_rows${v:+_$v}.h\"/" evexkf_probe.c > evexkm_build${v:+_$v}.c
  gcc -O1 -Wall -DKF_ZOUT -DKF_ECX7 -o evexkm_probe${v:+_$v} evexkm_build${v:+_$v}.c evexkm_ops.S
done

