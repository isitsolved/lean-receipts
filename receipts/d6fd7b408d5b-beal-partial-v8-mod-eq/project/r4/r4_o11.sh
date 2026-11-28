#!/bin/bash
# Round 4, O11: near-miss census in open signatures (all three orders each), after O12 has finished.
cd "$(dirname "$0")"
while ! grep -q ALLDONE r4_o12_out.txt 2>/dev/null; do sleep 20; done
gcc -O3 -march=native -fopenmp -o "$HOME/o11_near" o11_near.c -lm
: > r4_o11_out.txt
for spec in "3 4 13 28" "3 4 17 29" "3 4 23 30" "3 5 7 26" "3 5 11 31"; do
  set -- $spec; a=$1; b=$2; c=$3; L=$4
  for o in "$a $b $c" "$a $c $b" "$b $c $a"; do
    set -- $o
    "$HOME/o11_near" $1 $2 $3 $L >> r4_o11_out.txt
  done
done
echo ALLDONE >> r4_o11_out.txt
