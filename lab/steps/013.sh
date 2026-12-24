set -e
gcc -O1 -Wall -o hlt_probe hlt_probe.c hlt_ops.S
gcc -O1 -Wall -DPLANT_OP -o hlt_probe_plant-op hlt_probe.c hlt_ops.S

