# Separating shapes

Companion to iis:2612.01492. Read SeparatingShapes.md for notation, proofs,
scope of verification and links. This is a standalone Lake package.
Use Lean and Mathlib v4.33.1 and Python 3.10+ without optimization.

    lake exe cache get
    lake build
    lake env leanchecker -v Separation
    python -B verify.py

The printout for Separation.separate should list only propext, Classical.choice
and Quot.sound. The local proof was compiled using the pinned toolchain and a
pre-existing Mathlib cache. The test script is independent of the earlier
article's code and uses no third-party packages. Expected last lines

    signed two-row tableaux, comparisons 346690 6600
    subset DP to n, comparisons of gcd classes 120 25205

The first test builds standard tableaux as ballot paths and evaluates the
signed descents directly. The second uses inclusion/exclusion of one site at
a time to compute all subset sum counts. Neither test calculates counts by
the Ramanujan formula used in the proof.
