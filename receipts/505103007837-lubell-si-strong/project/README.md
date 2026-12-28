# Si's strong Lubell conjecture

This is the Lean project for the ZMD Math Lab preprint on [Yuan Si, Conjecture 1.5](https://arxiv.org/html/2612.37543#S1.Thmtheorem5). The proof is AI-generated. Source is provided under CC BY 4.0.

## Reproduction

With elan and Git installed, run the following commands from this directory.

    lake exe cache get Mathlib.Combinatorics.SetFamily.LYM Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Data.Rat.Cast.Order Mathlib.Data.Nat.Choose.Cast Mathlib.Tactic.Ring
    lake build
    lake env lean Lubell.lean

The toolchain and mathlib are both pinned to v4.27.0. The last command rechecks the file, including both axiom reports. Only propext, Classical.choice and Quot.sound are expected.

## Statements to inspect

* Lubell.Legal directly implements Definition 1.4. Either containment direction counts as comparability. In a forbidden triple the sets must already be distinct.
* Lubell.wt uses rational reciprocals of binomial coefficients. The ground set Fin n has n elements. The numerical indexing starts at zero, which merely relabels the ground set.
* Lubell.interval_bound is the stronger bound on each open Boolean interval.
* Lubell.upper and Lubell.sharp prove the upper bound and exhibit equality respectively.
* Lubell.si_strong joins them for every n at least four. The theorem does not assume any extremal or asymptotic estimate as an input.

The imported LYM inequality is the theorem lubell_yamamoto_meshalkin_inequality_sum_inv_choose in mathlib. No precompiled project code is included.
