# Absolute monotonicity and sharp constants for exponential moments

This ZMD Math Lab preprint and Lean project address [He and Qi, Problem 3](https://doi.org/10.30538/oms2026.0287) and [Qi, Fifth Conjecture](https://arxiv.org/pdf/2512.15797v4#page=37). AI-generated. CC BY 4.0.

## Reproduction

From this directory with elan and Git installed, run the following commands.

    lake exe cache get Mathlib.Analysis.Calculus.ParametricIntervalIntegral Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus Mathlib.Analysis.SpecialFunctions.ExpDeriv Mathlib.Analysis.SpecialFunctions.Exp Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas Mathlib.Analysis.Calculus.Deriv.Pow Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.LinearCombination Mathlib.MeasureTheory.Integral.DominatedConvergence Mathlib.Analysis.SpecialFunctions.Exponential
    lake build
    lake env lean HeQi.lean

The Lean compiler and mathlib are pinned to v4.27.0. The last command repeats the axiom reports. The expected axioms are propext, Classical.choice and Quot.sound.

## Scope

* HeQi.AM asks for smoothness and nonnegativity of all real derivatives, including order zero, everywhere on the real line.
* HeQi.S uses the integral from (18), with index zero defined separately. HeQi.series proves the sum formula (17) directly. HeQi.P is the corresponding infinite sum and HeQi.series_eq identifies the functions.
* HeQi.heqi_G and HeQi.heqi_H prove the sign assertions (27) and (28).
* HeQi.heqi_J and HeQi.heqi_K give necessary and sufficient conditions for arbitrary real coefficients in (29) and (30). The indices are sorted as a < b ≤ c < d with equal pair sums. Products are symmetric within each pair.
* HeQi.A_range and HeQi.B_range check the constant ranges. HeQi.heqi_K_zero rules out positive B when a is zero.
* HeQi.fifth states all three parts of the Fifth Conjecture in the original series notation, with the index ranges of (12.7.1)–(12.7.3).

No precompiled project code is included.
