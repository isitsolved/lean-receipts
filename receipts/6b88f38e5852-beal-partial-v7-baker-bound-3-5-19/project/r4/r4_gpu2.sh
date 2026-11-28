#!/bin/bash
# Round 4, GPU queue 2: (3,5,19) to 10^56 (D12: Lean bound + search), then (3,4,13) to 10^50 (O10).
cd "$(dirname "$0")"
B="$HOME/o10_gpu"
: > r4_gpu2_out.txt; : > r4_gpu2_check.txt
run() {
  local a=$1 b=$2 c=$3 L=$4 tag=$5
  for o in "$a $b $c" "$a $c $b" "$b $c $a"; do
    set -- $o
    f="cand/${tag}_$1_$2_$3.txt"
    "$B" $1 $2 $3 $L "$f" >> r4_gpu2_out.txt 2>> r4_gpu2_err.txt
    python3 o7_check.py "$f" >> r4_gpu2_check.txt
  done
}
run 3 5 19 56 d12
run 3 4 13 50 o10b
echo ALLDONE >> r4_gpu2_out.txt
