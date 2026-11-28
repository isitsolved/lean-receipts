#!/bin/bash
# Round 3, second queue, with the bit-parallel wheel (o7_wheel3).  Each run: x y z L; exact checks to r3b_check.txt.
cd "$(dirname "$0")"
B="$HOME/o7_wheel3"
: > r3b_out.txt; : > r3b_check.txt
run() {   # the three orders (a,b,c), (a,c,b), (b,c,a)
  local a=$1 b=$2 c=$3 L=$4 tag=$5
  for o in "$a $b $c" "$a $c $b" "$b $c $a"; do
    set -- $o
    f="cand/${tag}_$1_$2_$3.txt"
    $B $1 $2 $3 $L "$f" >> r3b_out.txt 2>> r3b_err.txt
    python3 o7_check.py "$f" >> r3b_check.txt
  done
}
# D7: (3,4,37) up to its Baker bound 10^53.36
run 3 4 37 53.37 d7
# O7 / O9: (3,4,p) for p = 13..31 to 10^44, (3,5,p) for p = 11..19 to 10^44
for p in 13 17 19 23 29 31; do run 3 4 $p 44 o7b; done
for p in 11 13 17 19; do run 3 5 $p 44 o7b; done
# O9: (3,5,7) to 10^42;  O8: (4,5,7) to 10^42
run 3 5 7 42 o9b
run 4 5 7 42 o8b
echo ALLDONE >> r3b_out.txt
