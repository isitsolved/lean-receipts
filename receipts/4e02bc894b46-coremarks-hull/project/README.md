# Two or three minimal spanning intervals per Poisson cluster

Reproduction bundle, 15 December 2026. No external Python dependencies.
Use Lean 4.33.1 with Std and Python 3.11+ with assertions enabled.
Run from the extracted directory.

    lake build
    lake env leanchecker --fresh Marks
    python orders.py
    python finite.py
    python law.py
    python law.py 160 900
    python verify.py

The second command may take several minutes. The theorem list is in receipt-template.json. The 15 checked declarations cover the finite claims of Lemmas 3, 6, 8 and 11. In particular Marks.noFour, Marks.atEnd, Marks.second and Marks.thirdIff prove the abstract frontier claim using the explicit assumptions of Marks.Table. Analytic inputs, the proof that the growth process meets these assumptions, the probability limits and numerical calculations are in the paper and scripts, outside Lean.

orders.py enumerates pairs of first-appearance orders through total deficit six, using symmetry and discarding orders that violate necessary conditions. It calculates the minimal successful pairs by reachability. Columns of orders.log are deficit, total samples including all splits, and counts of anchors with two and three cores.
finite.py checks the literal eight rules against an interval stack on short strips and prints finite.csv. Columns are height, length n, seam (0 for none), number of words with no core, then numbers of clusters of each size 1,...,n across all words. The two closure routines are adapted from iis:2612.01490.
law.py computes by exact fractions. It checks the unmarked recursion against the two-order method for all included levels. Default cutoffs 120,700 give law.log. Cutoffs 160,900 give extended.log. Only the diagnostic uncertainty line uses floats. The certificates are the outward rounded integer ratios. The proof of why two lower bounds suffice, and of why the normalized boundary ray construction applies, is in Sections 5 and 7.
verify.py reruns the three tests including both sets of cutoffs and compares their outputs to the enclosed files. Only the final floating diagnostic is excluded from comparison.

