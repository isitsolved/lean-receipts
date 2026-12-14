# The square-root correction for power contamination on tall strips

Reproduce in a clean directory, with Lean 4.33.1 (see lean-toolchain), Lake
and Python 3.11 or later. No Mathlib or external Python packages needed.

    lake build
    lake env leanchecker --fresh Second
    python audit.py

The first command prints dependencies of the 15 declarations in
receipt-template.json. The second independently replays the Lean modules.
For an IsItSolved receipt, supply the uploaded ZIP's SHA-256 as the zip
field alongside the fields of the template. Do not edit the archive.

* Cherry.lean checks an abstract local merge criterion and gap separation.
* Pressure.lean checks rational identities for the change of variables
  and linear term, list charges and the two-flag exclusion budget.
* Quadrature.lean checks finite integer inequalities by kernel reduction.
* Trace.lean and Kernel.lean reuse the coding lemmas of iis:2612.01459.
* Second.lean imports all modules and lists the checks.

The analytic estimates, derivation of the real integral and its series,
and passage from actual words to sampling laws are proved in the paper.
These are outside the formalization.

Keep Python assertions enabled. audit.py recreates comparison.csv, checks
the interval from integral.py against the stated decimal endpoints,
cross-checks an elliptic expression numerically and runs check.py.
The latter enumerates single internal losses through size eight and tests
a deterministic collection of spellings using decoder.py from the previous
paper. The experiments are consistency checks only.

certificates.csv is the unchanged dyadic data file from iis:2612.01459
(https://isitsolved.com/journal/f02a2208ac47). The row h,P,d,v encloses
the spectral gap in [(d-v)/2^P,(d+v)/2^P]. For generation and verification
of those input certificates see the preceding paper and its archive.
comparison.csv uses their midpoints. Its columns are height, gap,
S=(log(gap)+h log(h)/2-C h)/sqrt(h), residual=(S-D)sqrt(h), and
residual/log(h). Comparisons are diagnostics, not proofs of convergence.

