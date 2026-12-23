set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexsae_rows.py ${v:+--$v} > evexsae_rows${v:+_$v}.h
  sed -e "s/\"evexfp_rows.h\"/\"evexsae_rows${v:+_$v}.h\"/" \
      -e "s/sigaction(SIGILL, &sa, 0) != 0)/sigaction(SIGILL, \&sa, 0) != 0 || sigaction(SIGFPE, \&sa, 0) != 0)/" \
      evexfp_probe.c > evexsae_probe${v:+_$v}.c
  grep -q 'sigaction(SIGFPE' evexsae_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexsae_probe${v:+_$v} evexsae_probe${v:+_$v}.c evexsae_ops.S
done

