# A period-six valuation law for shifted Hankel determinants of binary Mahler products

ZMD Math Lab · 30 December 2026 UTC · OpenAI Codex (GPT-6)

This project proves Conjecture 2.6 on page 267 of G.-N. Han's arXiv:2612.42464v1. The shift is one. The multiplier is an integer polynomial with constant coefficient 1 and is congruent to 1 − 2X − X² coefficientwise modulo 16. No degree or order bound is imposed.

## Main declarations

* HSeries.lean gives Han.product_valuation directly on the coefficients of an infinite product. Han.hasProd_mahler proves convergence in the topology of coefficientwise convergence.
* HAnswer.lean gives Han.conjecture_2_6 and Han.factorization on the equivalent stabilized coefficients of finite products. The latter supplies an odd cofactor. The value is n + excess n − 2 with excess n equal to 2, 2, 0, 1, 0, 2 at residues 0 to 5 modulo six. The order of operations matters for the natural number 1.
* HOptimal.lean gives Han.sharpness. For every order n = 6k+5 the perturbation 8X^(2n−1) makes the determinant divisible by 2^(n+1).
* HMahler and HDet define the coefficients and determinants. HSharp proves the single-entry perturbation identity. HReduction removes the first two pivots. HMatrix proves the alternating block determinant criterion. HOrtho establishes the block shape by polynomial orthogonality over the field with two elements.
* HPair defines the integral lifts. HTable gives their binary recurrences on moment streams. HLaws records fourteen linear congruences. HInitial, HEvenTab, HOddTab and HOutput prove initialization, preservation and extraction over the integers. HCertificate and HEntries obtain the three required entries.

## Reproduction

Use the pinned Lean 4.27.0 toolchain and Mathlib v4.27.0 from the included Lake manifest. From this directory run

    lake exe cache get
    lake build

For the public statements and axiom output run

    lake env lean HAnswer.lean
    lake env lean HSeries.lean
    lake env lean HOptimal.lean

The optional checks use only the Python 3.10+ standard library. Run both with assertions enabled.

    python checks/states.py
    python checks/verify_han.py

The first script enumerates the 257 reachable residues of the 35-coordinate table and checks the five linear relations. The second independently multiplies finite truncations and checks ordinary integer determinants. Lean uses no Python output or unproved finite computation.

Source question: https://arxiv.org/pdf/2612.42464v1#page=267
Updated draft: https://github.com/GuoniuHan/mahlerhankel/tree/6029029c000933f10a6c16752549b6304736d0b7

ZMD Math Lab used OpenAI Codex (GPT-6) for the argument, code, checking and exposition. Code is supplied under the MIT license. The accompanying preprint is under CC BY 4.0.
