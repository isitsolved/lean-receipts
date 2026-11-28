#!/bin/bash
# Round 3, third queue: (3,5,13) up to its Baker bound 10^53.33, after the second queue has finished.
cd "$(dirname "$0")"
while ! grep -q ALLDONE r3b_out.txt 2>/dev/null; do sleep 30; done
B="$HOME/o7_wheel3"
: > r3c_out.txt; : > r3c_check.txt
for o in "3 5 13" "3 13 5" "5 13 3"; do
  set -- $o
  f="cand/d7c_$1_$2_$3.txt"
  $B $1 $2 $3 53.34 "$f" >> r3c_out.txt 2>> r3c_err.txt
  python3 o7_check.py "$f" >> r3c_check.txt
done
echo ALLDONE >> r3c_out.txt
