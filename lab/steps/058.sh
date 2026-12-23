set -e
for v in "" plant plant-op; do
  python3 mk_evexcp_rows.py ${v:+--$v} > evexcp_rows${v:+_$v}.h
  sed "s/\"evexkf_rows.h\"/\"evexcp_rows${v:+_$v}.h\"/" evexkf_probe.c > evexcp_build${v:+_$v}.c
  gcc -O1 -Wall -DKF_ZOUT -o evexcp_probe${v:+_$v} evexcp_build${v:+_$v}.c evexcp_ops.S
done

