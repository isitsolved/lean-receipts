# Six dissociated elements in every set of 64 real numbers

**Takashi · Research note v1.0.1 · 14 December 2026**

[Read the paper (PDF)](paper/erdos963.pdf) · [LaTeX source](paper/erdos963.tex) · [Final theorem](Erdos963_64_127.lean) · [Axiom checks](Referee.lean)

Every finite set of at least **64 distinct real numbers** contains a six-element subset whose 64 subset sums, including the empty sum, are pairwise distinct.

This establishes the proposed lower bound in [Erdős Problem 963](https://www.erdosproblems.com/963) for **64 ≤ n ≤ 127**, where ⌊log₂ n⌋ = 6. The argument does not give the seven elements required at 128 or settle the general conjecture.

## Proof outline

1. [Model the real set by positive integers](RealReduction.lean). Keep 32 nonzero representatives with distinct absolute values. Encode their rational coordinates so that a dissociated subset of the integer model pulls back to one of the same size.
2. [Use parity](TwoAdicInduction.lean). After removing the common power of two, either 17 odd numbers are available or an odd number extends a dissociated five-element subset of the evens.
3. [Prove the odd case](H17.lean). Normalize signed classes modulo 128. Balanced relations handle single classes. Modular tests and [polynomial certificates](Polynomial.lean) handle selections across classes.
4. Check coverage inside Lean. The [middle](MidCore.lean), [pair](HighPairCore.lean) and [seventeen-class](High17Core.lean) tree checkers have soundness proofs. See Sections 4 and 5 of the paper for a worked coefficient and the case split.

## Reproduce the check

Install Git and [elan](https://github.com/leanprover/elan). Run these commands in a fresh directory. The project uses Lean 4.19.0 and expects mathlib in a local directory named `mathlib`. A first build can take considerable time and disk space.

```sh
git clone --branch v1.0.1 https://gitlab.com/takashi-math/erdos-963.git
cd erdos-963
git clone https://github.com/leanprover-community/mathlib4.git mathlib
git -C mathlib checkout c44e0c8ee63ca166450922a373c7409c5d26b00b
lake build
lake env lean Referee.lean
```

The default target builds 102 project modules. The separate file `Referee.lean` proves injectivity on the powerset together with the inequalities 2^|B| ≤ |A| < 2^(|B|+1). It prints the transitive axiom dependencies of eight declarations. The expected list in each case is

```text
[propext, Classical.choice, Quot.sound]
```

Codex, an AI agent, ran the clean project build and the separate axiom check with external dependencies available. Both commands succeeded. Version 1.0.1 removes five unused Lake targets and updates the documentation. The Lean sources match [the original proof revision](https://gitlab.com/takashi-math/erdos-963/-/commit/c4446d40fea14a5aa0dc492277a97a7da935541e). The proof requires no external certificate generator at build time.

## Citation and disclosure

Takashi. *Six dissociated elements in every set of 64 real numbers*. Research note and Lean 4 proof, v1.0.1 (2026). [Versioned source](https://gitlab.com/takashi-math/erdos-963/-/tree/v1.0.1).

ChatGPT, Codex and Gemini assisted with the mathematics, implementation, verification and writing. This is a machine-checked result with an explanatory preprint. External peer review is welcome. No priority claim is made.
