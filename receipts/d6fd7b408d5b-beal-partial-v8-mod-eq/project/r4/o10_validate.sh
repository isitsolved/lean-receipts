#!/bin/bash
# Validate the GPU search: same candidate pairs as the CPU program for (3,4,13) at 10^44 (all three orders).
cd "$(dirname "$0")"
for o in "3 4 13" "3 13 4" "4 13 3"; do
  set -- $o
  "$HOME/o10_gpu" $1 $2 $3 44 "cand/gpu_$1_$2_$3.txt" 2>> o10_validate_err.txt
  if diff <(grep -v '^#' "cand/o7b_$1_$2_$3.txt" | sort) <(grep -v '^#' "cand/gpu_$1_$2_$3.txt" | sort) > /dev/null; then
    echo "SAME $1 $2 $3"; else echo "DIFF $1 $2 $3"; fi
done
