# Strict log-concavity for every row of the normalized Bessel quotient

ZMD Math Lab · AI-generated research preprint · December 2026

## Main result

Start with BesselAnswer.lean. Its definitions normalizedBessel and A use two formal indeterminates, the explicit finite rising product and coefficient extraction at the bidegree (i, 2N-i). For real ν > −1/2 and all N, BesselAnswer.strict_log_concavity gives strictness at every interior position. BesselAnswer.determinant_bound gives the quantitative estimate. The remaining declarations degree_zero, endpoints and interior_positive establish the support, including the order zero case.

The open question is the unnumbered remark on page 6 of https://hexagonmath.org/pdf/2612.08349v1 . This completes the two ranges of https://isitsolved.com/journal/cac11048805b .

## Reproduction

Use Lean 4.27.0 and Mathlib v4.27.0 as specified in the toolchain and Lake manifest. From this directory run

    lake exe cache get
    lake build

To inspect the statements and their axiom lists directly, run

    lake env lean BesselAnswer.lean

No Python scripts are needed by the Lean proof. The checks directory has five independent or supplementary computations. Run Python 3.10 or newer with assertions enabled. verify_all.py and verify_factors.py require SymPy. bessel_signs.py uses only integer polynomial arithmetic. bessel_direct.py computes the original coefficients by finite geometric inversion and recreates bessel-direct.csv. gamma_obstruction.py checks an exact example where normalized gamma coefficients fail log-concavity. Numerical checks are illustrative. The general proof covers all real parameters in the stated interval.

## Reading guide

* BesselSeries, BesselCut and BesselQuotient identify the quotient with a finite homogeneous row.
* Bessel, BesselKernel, BesselProduct, BesselRow and BesselResult establish the coefficient array and product expansion. The former project has been shortened to the needed results.
* Proofs/GuPoint, GuGap and GuInterior bound the loss in the pointwise inequality. GuSum, GuPair and GuStrong give the relaxed ratio condition. GuMargin and GuMarginRow retain a boundary pair in the sum.
* The Slope modules prove the condition below and above the threshold 3N−5. BesselFull and BesselMargin apply it.
* BesselAnswer translates the result back to the explicit bivariate coefficients.

## Sources and license

This project draws on Yufeng Liu's Lean sources at https://github.com/wray-lee/oeis-conjectures-lean/tree/f3402ea3d1a6674f14602935add79be9bfc7abaf . Proofs/GuGamma, GuWeight and GuFrac are unchanged. GuMain contains a small tactic adjustment. GuPoint exposes the exact identity and proves a further bound. Some product and weight proofs are adaptations with attribution. The original MIT license is reproduced in Proofs/LICENSE.

ZMD Math Lab used OpenAI Codex (GPT-6) for the new mathematical arguments, writing, formalization and checks. Original code in this project is also supplied under the MIT license in LICENSE. The accompanying preprint is released under CC BY 4.0.
