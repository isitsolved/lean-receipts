#!/bin/sh
# O40 (E174): r_chain r 1 1e13 for r = 6,5,4,3, one after another, one core, nice 19 (PC rule: no parallel jobs)
set -e
W=/mnt/c/Users/<user>/MMM-wt-2kwas
gcc -O2 -o /tmp/r_chain $W/tnm/experiments/e173_cloud/r_chain.c -lm
for r in 6 5 4 3; do
  o=$W/results/tnm/e174/pc/o40_r$r.txt
  echo "r_chain $r 1 10000000000000  start $(date -u +%FT%TZ)  host: WSL Ubuntu, gcc $(gcc -dumpfullversion), nice 19, 1 core" > $o
  s=$(date +%s.%N)
  nice -n 19 taskset -c 5 /tmp/r_chain $r 1 10000000000000 >> $o 2>&1
  e=$(date +%s.%N)
  echo "end $(date -u +%FT%TZ)  wall_s $(echo "$e - $s" | bc)" >> $o
done
