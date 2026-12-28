# ZMD Math Lab · Seven papers, full proofs of the main results

This supplement extends the initial selection of lemmas. It covers the mathematical statements described below. Examples, run times and intermediate counts in exploratory programs are outside the formal claims. The manuscripts retain their original publication and review status.

In a clean directory run lake exe cache get, then lake build. Lean and mathlib are pinned to 4.27.0. The largest Bessel certificates use substantial memory. On a low-memory machine limit parallel jobs via LEAN_NUM_THREADS=1.

SevenFull.lean imports the project and prints the axioms of 16 selected conclusions. The verification directory contains the separate recompilation and kernel replay logs. The Gao log also describes separate audit modules omitted here. The Bessel replay uses separate environments for modules with overlapping private names.

## [iis:2612.02001](https://isitsolved.com/journal/dd6f61bf67a5)

Two terms of the probability for blockwise simple but nonsimple permutations, including the estimate on simple permutations.

## [iis:2612.02002](https://isitsolved.com/journal/b79d77307eab)

Gao.gao in Gao/Main.lean proves the three thresholds. The source comes from this workspace’s GaoLean/Analysis project. The Lake configuration was made portable and the files were independently rebuilt for this archive.

## [iis:2612.02003](https://isitsolved.com/journal/cac11048805b)

BesselGeneral.coefficient_inequality in BesselComplete.lean, both stated ranges. The homogeneous component of total degree 2N is written as a polynomial at (z,w) = (X,1). PackSound proves soundness of the sign check. PackTransfer and PackComparison connect it to the real coefficient inequalities. Cert/M*.lean use kernel reduction for all m from 2 to 50. The largest checks take substantial memory. Run with LEAN_NUM_THREADS=1 to limit concurrency. The Gu modules and the starting point for the Bessel product argument are from Yufeng Liu, https://github.com/wray-lee/oeis-conjectures-lean/tree/f3402ea3d1a6674f14602935add79be9bfc7abaf . The MIT notice is in Proofs/LICENSE. The analysis here extends the parameter and adds the finite certificates.

## [iis:2612.02004](https://isitsolved.com/journal/e5b382b7b3f9)

Prizmic.complete_minimum and Prizmic.prediction_exact in PrizmicComplete.lean establish the minimum and equality conditions. The finite part uses a verified search over cuts and does not rely on counts reported by the exploratory program.

## [iis:2612.02005](https://isitsolved.com/journal/e71f4379300e)

Kogiso’s open problem 7.8. See PathThreshold, PathMinimum, PathGenerating, PathReversal PathImages and PathAlternating. A path on L vertices has L-1 steps. The finite test program in the article is separate from the mathematical results.

## [iis:2612.02006](https://isitsolved.com/journal/7d73084a7416)

StairBlocks, StairCritical, StairGenerating and StairTotal give the graph isomorphisms, edge differences and enumeration. Power series are checked coefficientwise using every truncation large enough for the coefficient.

## [iis:2612.02007](https://isitsolved.com/journal/c277853dcaf6)

Results for the Sixth through Ninth Conjectures of Qi, with an extension to positive real parameters. See the included module list and verification output.

