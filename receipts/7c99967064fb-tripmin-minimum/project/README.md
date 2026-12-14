# TRIP-Stern minima, Question 20 and joint extrema

This repository is a stand-alone Lean 4.33.1 project with Python 3.10+ scripts (standard library only). It treats all 216 triples in [Amburg et al.](https://arxiv.org/abs/1509.05239), especially Section 7, Question 20. Prior maxima projects are [iis:2612.01420](https://isitsolved.com/journal/3135b15e88bc) and [iis:2612.01421](https://isitsolved.com/journal/dde19ecc2795). Prepared using Codex (GPT-6).

## Reproduce

Extract into an empty directory and run there. The second command replays all declarations in a fresh kernel. Run the Python commands with assertions enabled.

~~~sh
lake build
lake env leanchecker --fresh Results
python audit.py
python minima.py --map e e 123 --level 10 --rank 17
python minima.py --map e e 123 --word 0100101010
~~~

The example gives 96 minimal coordinates in 94 vertices. Rank 17 is coordinate 1 of path 0100101010, scalar position 895 within the level. Add --nodes to rank vertices. Ranks start at 1. To regenerate the three data files use python minima.py --write. To regenerate Catalogue.lean use python generate.py. A normal build reads no generated code from Python at runtime. The Lean files in this archive already contain all the certificates.

## Definitions and data

Take a row triple at depth zero equal to (1,1,1). Rotate it by sigma to obtain (x,y,z). The left child is (y,z,x+z) permuted by tau0. The right child is (x,y,x+z) permuted by tau1. In particular 123 maps (x,y,z) to (z,x,y). Read the path from the root, bit 0 for left, bit 1 for right. Repeated triples at different addresses are counted separately.

* maps.csv has the three input permutations, normalized pair p=tau0 sigma and q=tau1 sigma (right action), count labels C for coordinates and H for vertices, the Q20 indicator, the previous maximum family, the simultaneous-extrema indicator for depths at least six, minimum state counts and all 16 transitions IN THE ORIGINAL COORDINATES. Start in state 7. Column s5b1, for example, is the next state from 5 after bit 1. State i has bit j-1 set exactly when coordinate j is 1. The DFA accepts nonzero states. A Moore machine returns all three bits. State counts use reachable states only.
* fractions.json gives integer coefficients P,Q in ascending powers with Q[0]=1. For the chosen label, a[n] = P[n] - sum(Q[j]*a[n-j] for j=1..order). Out-of-range entries are zero. The first valid homogeneous output with all lags present is first. A,B,V satisfy AP+BQ=1+17V.
* witnesses.json gives normalized transitions T, a common denominator D, and lists NC,NH indexed by starting mask. Each numerator satisfies N[i] = weight(i) D + x (N[T[i][0]]+N[T[i][1]]). A multiedge contributes twice.
* audit.py uses a separate numerical tree implementation with direct cycle notation for all triples to level 8 and normalized cases to level 12. It checks the fractions through level 500, distinguishes state languages by suffixes, validates sample ranks and checks the gap and elementary tail formulas.

## Proof map

* Frontier.lean, Symmetry.lean and Series.lean are unchanged from the second maxima project. Minimal.lean extends its integer descent proof to leading coefficients 2 and -2. Masks.lean reuses the permutation table. The old walk reads the last step first, so vertex reverses the chronological path once. The new run and sumWords read in chronological order.
* Trip.Low.positions and Trip.Low.minimum give the mask identity, positivity and attainability. Counts.lean checks the polynomial system by induction on the coefficient index. Catalogue.lean proves classification, firstOutput, coverage, exhaustive, histogramC, histogramH, distinct. A tag's rational series determines the whole sequence. Minimality is against integer relations with arbitrary finite transient.
* Joint.lean proves dichotomy and boundary. The argument includes its own Fibonacci upper bound. The finite dominance checks at depths 6, 7 and 8 are kernel checked. Results.lean proves gap, question20 and size24.
* The asymptotic deductions, rank selection, automaton minimization and extension to arbitrary characteristic-zero fields are explained mathematically in the article. The project makes no claim to a Lean proof of these additional deductions. The audit is independent of the Lean checker.

