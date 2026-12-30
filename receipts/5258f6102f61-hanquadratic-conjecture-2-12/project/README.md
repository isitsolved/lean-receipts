# Signs of the shifted Hankel determinants of a quadratic Mahler product

ZMD Math Lab · 30 December 2026 UTC · OpenAI Codex (GPT-6)

This project proves Conjecture 2.12, Part E of the concluding conjectures in Guo-Niu Han's arXiv:2612.42464v1, page 268. The input sequence is the coefficient sequence of X times the infinite product with factors 1 + 2 X^(2^j) + c X^(2^(j+1)), starting at j = 0. The parameter c is an integer at least two, and the matrix order n is at least two. The order-one determinant vanishes. We obtain the signs and an odd-quotient bound at c = 2, c = 3 and all real c ≥ 4.

## Main results

The entry point RAnswer.lean exposes the following declarations.

* BinaryHan.conjecture_2_12 gives the original claim for integers directly on the infinite product.
* BinaryHan.nonvanishing gives its extension on the stated real domain.
* BinaryHan.even_sign and BinaryHan.odd_sign give the signs (-1)^m and (-1)^(m + popcount(m)) at orders 2m and 2m+1 respectively.
* BinaryHan.quotient_bound proves H(2m+2) H(2m) / H(2m+1)^2 ≤ 1 − c for m ≥ 1.
* BinaryHan.binary_hasProd in RProduct.lean establishes convergence in the topology of coefficientwise convergence. The same file proves stabilization of each coefficient and the moment recurrences.

RCore gives the scalar identities. RJac and its dependencies prove the pivot and sign laws. RResult gives low orders and the quotient inequality. RLarge and RThree modules cover c ≥ 4 and c = 3. RBridge supplies the nonlinear recurrence at c = 2. RBox contains its enclosure table. RPoly modules reduce the enclosure assertions to boundary segments and parameter endpoints. RBern, RVal, RReal and RSeg modules certify homogeneous polynomial arithmetic and segment coverage. RTests records the cleared expressions. RWalk and RStates0 through RStates3 evaluate the 330 segments, with all data in the Lean files. RAssemble and RTwo close the induction.

## Reproduction

Use Lean 4.27.0 and the pinned Mathlib v4.27.0 in the Lake manifest. Run in this directory

    lake exe cache get
    lake build
    lake env lean RAnswer.lean

The last command prints the axiom dependencies for all six results. No external certificate or numerical library is loaded by Lean. The optional independent checks use the Python 3.10+ standard library. Run with assertions enabled.

    python checks/verify_hankel.py
    python checks/verify_three.py
    python checks/verify_boundary.py

The first computes integer determinants from the product directly by fraction-free elimination. The second checks the four rectangles at c = 3. The third recomputes the initial values, transitions and exact rational polynomial tests at c = 2. It reconstructs coefficients by interpolation while Lean uses integer convolution. The JSON files contain endpoint data in independent-checker format. The only inputs to the formal proof are the included Lean sources and pinned library dependencies.

Original question [arXiv v1, page 268](https://arxiv.org/pdf/2612.42464v1#page=268).

[Author's updated manuscript](https://github.com/GuoniuHan/mahlerhankel/tree/6029029c000933f10a6c16752549b6304736d0b7).

ZMD Math Lab used OpenAI Codex (GPT-6) for the mathematics, code, independent checks and exposition. Code is supplied under the MIT license. The accompanying preprint is under CC BY 4.0.
