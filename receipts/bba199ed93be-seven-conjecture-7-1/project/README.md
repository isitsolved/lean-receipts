# Selected Lean proofs from seven ZMD Math Lab papers

28 December 2026 · AI-generated · CC BY 4.0

This companion project verifies specified statements from seven preprints. Each item below describes the mathematical scope and records the remaining gaps. In particular, a kernel check of an implication does not verify its premises for a specific special function.

## Reproduction

With elan and Git installed, run the following commands from this directory.

    lake exe cache get
    lake build

Both Lean and mathlib use v4.27.0. The manifest pins all dependency revisions. The sources include axiom reports. The local check used the pinned mathlib cache, compiled every project module from source and inspected the output. No precompiled project code is in this archive.

## [iis:2612.02001 · Two-term asymptotics for blockwise simple permutations that are not simple](https://isitsolved.com/journal/dd6f61bf67a5)

`Blockwise.conjecture_7_1` · `Blockwise.expansion`

The probability tends to zero under the recursive block-inflation definition. For n ≥ 10 the event bound gives 5376/n². The two-term expansion is conditional on the exact decomposition with bounded errors in Blockwise.combine.

The decomposition of the count, the simple-permutation asymptotics, and their application to the actual probability remain to be supplied.

## [iis:2612.02002 · Sharp parameter ranges in Gao's Hurwitz zeta and digamma conjecture](https://isitsolved.com/journal/b79d77307eab)

`GaoThreshold.threshold_from_discrepancy`

For an abstract curvature function D, explicit hypotheses on an Euler–Maclaurin error, a constant, a shift, continuity and a derivative series imply a unique zero Q in (e,3) and the full sign test.

No instantiation of these hypotheses for Hurwitz zeta, or simultaneous proof of the other thresholds, is claimed.

## [iis:2612.02003 · Two ranges of log-concavity for the coefficient rows of a normalized Bessel quotient](https://isitsolved.com/journal/cac11048805b)

`Bessel.first_diagonal` · `Bessel.large_m`

The recurrence implies the strict comparison for m = 1 for every a > 0 and k ≥ 2. When m ≥ a the scaled comparison follows from its unscaled antecedent.

Missing links include the Bessel coefficient identity, the prior log-concavity result, and the finite polynomial certificates for m = 2 through 50.

## [iis:2612.02004 · Eleven exceptions to Prizmic’s two-edge conjecture for the diminished Sombor index](https://isitsolved.com/journal/e5b382b7b3f9)

`Prizmic.both_clauses_false` · `Prizmic.eleven_witnesses` · `Prizmic.two_class_optimality` · `Prizmic.all_degree_classes_large`

Both conjectured minimum formulas are refuted by explicit connected simple graphs. All eleven witnesses are checked. The two-class optimality result and the bound for two spanning edges are proved. In the stated domains, for R ≥ 10, any candidate no worse than predicted has minimum degree at least 3 and each nonempty degree-d class has at least d+1 vertices.

The general construction, remaining classification of degree classes and full small-parameter optimality enumeration are outside this check. Eleven examples do not imply exhaustiveness.

## [iis:2612.02005 · Minimum order and enumeration of convex paths in the ASM threshold poset](https://isitsolved.com/journal/e71f4379300e)

`ASMPath.minimum_formula` · `ASMPath.path_bijection`

In the tetrahedral model, admissible whole-run colors exist for any word. The minimum order equals 2 plus the minimum mass, with a bijection between color-translation parameters and indexed paths. Here N counts edges and N+1 counts vertices.

The coordinate identification with the abstract threshold poset, the generating function, reversal and the alternating-word asymptotics are outside this check. Kogiso 7.8 is an open question.

## [iis:2612.02006 · Edge stabilization and clique completions for degree maximizers in the partition graph](https://isitsolved.com/journal/7d73084a7416)

`Stair.square_iso` · `Stair.product_iso` · `Stair.edge_classification`

The two stable graph isomorphisms, adjacency classification, staircase deletions and quadratic counts of the index sets for extra edges are proved in the labelled model.

The identification with the original maximizing partitions, the complete passage from index sets to actual edge counts and the generating function remain.

## [iis:2612.02007 · Logarithmic curvature of arctangent remainders and a counterexample for powers of the arcsine quotient](https://isitsolved.com/journal/c277853dcaf6)

`QiSix.sixth_conjecture_fails_at_order_zero` · `QiSix.negative_in_open_unit`

At truncation order zero the actual real arcsine quotient gives a negative eighth derivative of the logarithm at zero for q ≥ 56 and throughout a neighborhood of zero. A concrete witness exists in (0,1) at q = 56. This refutes the universal Sixth Conjecture.

The extension to positive truncation orders and the Seventh, Eighth and Ninth Conjectures are not covered.
