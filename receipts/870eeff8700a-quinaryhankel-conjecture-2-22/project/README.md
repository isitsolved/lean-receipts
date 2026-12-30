# A two-bit law for shifted Hankel determinants in base five

ZMD Math Lab · 30 December 2026 UTC · OpenAI Codex (GPT-6)

This project proves Conjecture 2.22, Part O of the concluding list in Guo-Niu Han's arXiv:2612.42464v1, page 270. Let rho be an integer polynomial with constant coefficient exactly 1, congruent coefficient by coefficient modulo 8 to 1 − 3 X − X² + X³ + X⁴. There is no degree restriction. Write G for the infinite product of rho(X^(5^j)) starting at j = 0. The order n determinant H uses coefficients of G in degrees i+j+1 for 0 ≤ i,j < n.

## Theorems

RAnswer.lean imports the complete proof and lists ten axiom checks. All names below are in the FiveHan namespace.

* conjecture_2_22 in RResult.lean is the literal polynomial, product and determinant statement. For every n ≥ 1, the determinant is nonzero and the exponent of 2 dividing it lies between n−1 and n.
* two_bit_residue and exact_valuation give formula (2) of the paper. The continuant D reduces the calculation to a base-five digit recursion.
* not_ultimately_periodic rules out an eventual period for the indicator of orders with valuation n.
* count_powers counts those orders through 5^k, inclusive. The indicator at 0 is defined to be zero.
* sharp_discrepancy gives both optimal bounds and both equality witnesses for the count at orders strictly below N, with 0 ≤ N < 5^k and k ≥ 2. The auxiliary discrepancy lemma also gives a uniform bound for all k.
* upper_density proves a real limit equal to 1/3.
* product_hasProd establishes convergence in the coefficientwise topology. admissible_target exhibits a member of the class.

## Proof structure

RProduct derives the digit law for the original product. RCore, RBits, RStep and RDigit give the two-precision model. RGram, RGramShift and RGramJac evaluate the shifted determinant and RTransfer lifts the congruence. RContBlocks, RContState and RContinuant handle the continuants, while RValuation and RResult recover the original statement. RCountDefs, RCount, RSharp and RExtrema prove the counting and sharp discrepancy identities. RDiscrepancy and RDensity supply uniform bounds and the limiting argument. RAnswer collects the results.

## Reproduction

Use Lean 4.27.0 and Mathlib v4.27.0 pinned by the included Lake manifest. From the project directory run

    lake exe cache get
    lake build
    lake env lean RAnswer.lean

The final command prints the dependencies on propositional extensionality, classical choice and quotient soundness. No external certificate or numerical library is loaded by the proof.

Optional independent arithmetic checks use the Python 3.10+ standard library with assertions enabled.

    python checks/verify_hankel.py
    python checks/verify_counts.py

The first computes exact determinants by fraction-free elimination and tests the continuant rule. The second reconstructs all 30 table entries and verifies the counts and both extrema through the eighth power of five. These finite tests do not enter the Lean proofs.

[Original conjecture on page 270](https://arxiv.org/pdf/2612.42464v1#page=270) · [Author's revised manuscript](https://github.com/GuoniuHan/mahlerhankel/tree/6029029c000933f10a6c16752549b6304736d0b7)

ZMD Math Lab used OpenAI Codex (GPT-6) for the mathematics, code, independent checks and exposition. This code is provided under the MIT license. The accompanying preprint is under CC BY 4.0.
