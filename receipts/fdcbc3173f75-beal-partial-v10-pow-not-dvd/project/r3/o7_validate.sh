#!/bin/bash
cd "$(dirname "$0")"
B="$HOME/o7_wheel"
: > o7_validate_out.txt
for args in "3 4 7 26" "3 7 4 26" "4 7 3 26" "3 5 7 28" "3 7 5 28" "5 7 3 28" "3 4 11 28" "3 11 4 28" "4 11 3 28" "3 4 13 29" "3 13 4 29" "4 13 3 29"; do
  set -- $args
  $B $1 $2 $3 $4 cand/val_$1_$2_$3.txt >> o7_validate_out.txt 2>> o7_validate_err.txt
done
echo ALLDONE >> o7_validate_out.txt
