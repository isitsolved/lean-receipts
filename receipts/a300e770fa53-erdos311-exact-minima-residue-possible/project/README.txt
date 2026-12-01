Exact reciprocal-sum minima through 142 for Erdős problem 311

minima-1-142.jsonl has one record per N in increasing order. The witness is a set of distinct denominators. signed_error is their reciprocal sum minus 1. delta is its absolute value.

Run python3 verify_rows.py minima-1-142.jsonl to check every witness and independently exclude all strictly smaller nonzero absolute errors. Run python3 reciprocal_min.py 60 142 to regenerate the extension. The seed in the generator is from the N=60 row in Arhan Canli's results (commit 6a4c61d4b873f9cccc66c903993d319d3d2c1250, 311/results/A_1_60.txt). Both Python programs use the standard library only and produce exact integers and fractions.

For the Lean proof at 61, use the toolchain in lean-toolchain and run lake exe cache get, lake build, and lake env lean audit.lean from the archive root. The main theorem ReciprocalMinimum.delta_61 uses the real infimum over all nonzero reciprocal-sum errors of all subsets of the interval {1,...,61}. It proves equality to 1/65852004707580. The larger table is checked by Python.

Paper: reciprocal-minima.md
