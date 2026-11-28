#!/bin/bash
# Round 3, re-runs after the corrected Baker bounds: (3,4,157) to 10^24.62 and (3,4,43) to 10^47.22.
cd "$(dirname "$0")"
B="$HOME/o7_wheel3"
: > r3d_out.txt; : > r3d_check.txt
for spec in "157 24.62" "43 47.22"; do
  set -- $spec; p=$1; L=$2
  for o in "3 4 $p" "3 $p 4" "4 $p 3"; do
    set -- $o
    f="cand/d7d_$1_$2_$3.txt"
    OMP_NUM_THREADS=2 $B $1 $2 $3 $L "$f" >> r3d_out.txt 2>> r3d_err.txt
    python3 o7_check.py "$f" >> r3d_check.txt
  done
done
echo ALLDONE >> r3d_out.txt
