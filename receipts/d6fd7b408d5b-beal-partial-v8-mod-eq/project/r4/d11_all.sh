#!/bin/bash
cd "$(dirname "$0")"
GP="$HOME/pari_b2/pari-2.19.1/Olinux-x86_64/gp-sta"
for k in 1 2 3 4; do
  nice -n 5 "$GP" -q -s 1000000000 d11_run$k.gp > d11_log$k.txt 2>&1 &
done
wait
cat d11_p23_part1.txt d11_p23_part2.txt d11_p23_part3.txt d11_p23_part4.txt > d11_p23.txt
echo ALLDONE > d11_ranks_done.txt
