#!/bin/bash
# Round 3 searches with the wheel sieve.  Each line: x y z L.  Candidates go to cand/, exact checks to r3_check.txt.
cd "$(dirname "$0")"
B="$HOME/o7_wheel"
: > r3_out.txt; : > r3_check.txt
run() {   # three orders of the signature {a, b, c} with c the odd one out: (a,b,c), (a,c,b), (b,c,a)
  local a=$1 b=$2 c=$3 L=$4 tag=$5
  for o in "$a $b $c" "$a $c $b" "$b $c $a"; do
    set -- $o
    f="cand/${tag}_$1_$2_$3.txt"
    $B $1 $2 $3 $L "$f" >> r3_out.txt 2>> r3_err.txt
    python3 o7_check.py "$f" >> r3_check.txt
  done
}
# D7: (3,4,p) up to the Baker bound for p = 53, 47, 43, 41
run 3 4 53 38.77 d7
run 3 4 47 41.81 d7
run 3 4 43 44.79 d7
run 3 4 41 47.57 d7
# O7 and O9: (3,4,p) for p = 13..37 and (3,5,p) for p = 11..19 to 10^40
for p in 13 17 19 23 29 31 37; do run 3 4 $p 40 o7; done
for p in 11 13 17 19; do run 3 5 $p 40 o7; done
# O9: (3,5,7) to 10^38;  O8: (4,5,7) to 10^38
run 3 5 7 38 o9
run 4 5 7 38 o8
echo ALLDONE >> r3_out.txt
