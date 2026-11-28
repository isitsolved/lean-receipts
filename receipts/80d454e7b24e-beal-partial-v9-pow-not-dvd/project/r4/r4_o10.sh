#!/bin/bash
# Round 4, O10: (3,4,p) for p = 13..31 to 10^48 on the GPU (o10_gpu), exact checks with o7_check.py.
cd "$(dirname "$0")"
B="$HOME/o10_gpu"
: > r4_o10_out.txt; : > r4_o10_check.txt
for p in 13 17 19 23 29 31; do
  for o in "3 4 $p" "3 $p 4" "4 $p 3"; do
    set -- $o
    f="cand/o10_$1_$2_$3.txt"
    "$B" $1 $2 $3 48 "$f" >> r4_o10_out.txt 2>> r4_o10_err.txt
    python3 o7_check.py "$f" >> r4_o10_check.txt
  done
done
echo ALLDONE >> r4_o10_out.txt
