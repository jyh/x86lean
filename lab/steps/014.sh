set -e
gcc -O1 -Wall -o align_probe align_probe.c align_ops.S
gcc -O1 -Wall -DPLANT_OP -o align_probe_plant-op align_probe.c align_ops.S

