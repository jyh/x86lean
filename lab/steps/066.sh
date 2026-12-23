set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexmm_rows.py ${v:+--$v} > evexmm_rows${v:+_$v}.h
  sed -e "s/\"evexfp_rows.h\"/\"evexmm_rows${v:+_$v}.h\"/" \
      -e "s/sigaction(SIGILL, &sa, 0) != 0)/sigaction(SIGILL, \&sa, 0) != 0 || sigaction(SIGFPE, \&sa, 0) != 0)/" \
      evexfp_probe.c > evexmm_probe${v:+_$v}.c
  grep -q 'sigaction(SIGFPE' evexmm_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexmm_probe${v:+_$v} evexmm_probe${v:+_$v}.c evexmm_ops.S
done

