#!/bin/bash
# Round 4, O12: (3,5,11) to 10^50 with the bit-parallel wheel.
cd "$(dirname "$0")"
B="$HOME/o7_wheel3"
: > r4_o12_out.txt; : > r4_o12_check.txt
for o in "3 5 11" "3 11 5" "5 11 3"; do
  set -- $o
  f="cand/o12_$1_$2_$3.txt"
  $B $1 $2 $3 50 "$f" >> r4_o12_out.txt 2>> r4_o12_err.txt
  python3 o7_check.py "$f" >> r4_o12_check.txt
done
echo ALLDONE >> r4_o12_out.txt
