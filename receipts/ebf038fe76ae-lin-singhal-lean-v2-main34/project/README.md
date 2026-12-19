# Lean 4 project

The project needs Lean 4.24.0, pinned in [`lean-toolchain`](lean-toolchain). It uses only the core library: no Mathlib and no other dependencies.

```sh
cd lean
lake build
```

A clean build takes about 21 minutes on four cores. The largest kernel checks need about 5 GB of memory. [`lean-build-log.txt`](lean-build-log.txt) is the log of a from-scratch build of version 2, and [`LinSinghal/Audit.lean`](LinSinghal/Audit.lean) prints the axioms of the main declarations during the build. No listed declaration depends on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and no declaration uses `sorry` or `native_decide`.

## What is proved

| Declaration | Statement | Kind |
|---|---|---|
| `LS.main34`, `main33`, `main42` | For every `P` satisfying the hypothesis package `Facts d P` and every `a` with `P m a` and `a₀+⋯+a_d ≤ N−r`, the length of `a` is at most `H'_{r-(m-1)}(d,m)` | conditional theorem |
| `LS.main52` | The same for `(5,2)`, also assuming `VFacts P` (rule V) | conditional theorem |
| `cert34`, `cert33`, `cert42`, `cert52` | Every candidate Hilbert function passes the finite test with the bound, or fails it (and, for `(3,4)`, cannot be a least counterexample) | finite certificate (`decide +kernel`) |
| `bridge34` and analogues | From the Artinian inequality to Lin–Singhal's `H'`, computed from their tuples | finite certificate |
| `facts34`, `facts33`, `facts42`, `facts52`, `vfacts52` | The hypothesis packages hold for the monomial models | non-vacuity |
| `satisfiable`, `not_vacuous34` | Each corrected package admits instances, among them the extremal quartic Hilbert function `[1,3,6,10,11,10,7,3,1]` | non-vacuity, regression |
| `main34_extremal` | `main34` applied to that instance gives length at most `H'_2(4,3) = 52`, which is its length | consistency check |

The hypotheses `Facts` and `VFacts` stand for the algebra of Section 3 of the paper. Lean does not prove them for the full class of algebras, and the following stay paper arguments:

- the Artinian reduction (Proposition 2.2);
- the grid construction for the lower bound (Proposition 2.5);
- the rules of Section 3, as statements about all algebras of the class.

## Correction in version 2

In version 1, `Facts 4 P` was satisfied only by the empty predicate. The [audit](https://isitsolved.com/journal/2612.01656/review-of-iis-2612-01655-quartic-counts-confirmed-lean) found that, for every `P`, `Facts 4 P` and any `P m a` imply `False`, so `LS.main34` of version 1 was vacuous. The build succeeded and the axiom list was short, but neither says whether the hypotheses can hold. The [build receipt of version 1](https://isitsolved.com/lean/receipts/5b98075d76b2) applies to the version-1 sources only.

Version 2 makes these changes:

1. **Root cause.** `ciTypes` computed the dimension of `R_e` with natural subtraction, which gave `choose (e-1) 0 = 1` instead of `0` at `m = 0`. That created fictitious complete-intersection types `[2]`, `[3]` in zero variables, whose links led to `P 0 [1,1]`. Mixed types are now generated only for `m ≥ 1` (`Defs.lean`).
2. **Guard.** `Facts.links` is required only for stripped Hilbert functions with at least two entries, as `Facts.socle` already was (`Facts.lean`, `MC.lean`).
3. **Narrower hypotheses.** These changes weaken the hypotheses and so strengthen the theorems:
   - `Facts.growth` is asked only at the padding length that is used.
   - `VFacts.split` is asked only for `2 ≤ m ≤ 5`.
   - `VFacts.mono` is asked only for adding variables up to four.
4. **Independence of the certificates.** The computable part of rule V moved to `VDefs.lean`, so the certificates depend only on definitions, not on `Facts` or `VFacts`.
5. **Monomial models and regression tests** (`Model*.lean`, `Regression.lean`). The Python verifier checks the same hypotheses on the same models independently.

Each of changes 1 and 2 alone removes the contradiction. The outcome of every finite test is unchanged, and every certificate is checked again by the kernel.

## The hypotheses and where they are proved

Lemma numbers refer to the paper.

| Field | Content | Proof |
|---|---|---|
| `head`, `vars`, `stripP` | `a₀ = 1`, `a₁ ≤ m`, trailing zeros | Lemma 3.1(a) |
| `eff` | rule E: an algebra with `e` effective variables lies in the class for `e` variables; for `e = 0` this class is `{𝕜}` | Lemma 3.1(c), Definition 2.1 |
| `ci`, `ciLen`, `len` | bounds from the `(d,…,d)` complete intersection; length at most `d^m` | Lemma 3.1(e) |
| `growth` | Macaulay growth and its strict form from degree `d−1` on | Lemma 3.3 |
| `loc` | rules M, G, L2 (any number of variables), CI, ML (mixed types for `m ≥ 1`) | Lemmas 3.1(e), 3.2, 3.3, 3.5 and Appendix A |
| `links` | links of the algebra and of its truncations, for stripped lists with at least two entries | Lemma 3.4 |
| `socle` | quotient by a socle element of positive top degree | Lemma 3.1(b) |
| `VFacts.split` | rule V for `2 ≤ m ≤ 5` | Lemma 3.6 |
| `VFacts.mono` | adding variables, up to four | Lemma 3.1(d) |

## The monomial models

For each certified `(m,d)` and `k ≤ m`, `Model{md}` lists the Hilbert functions of the monomial algebras `𝕜[x₁,…,x_k]/J` with all `x_i^d ∈ J`. These are algebras of the class.

- **Witnesses.** Every entry comes with an order ideal of `{0,…,d−1}^k`, given by column heights. The kernel recomputes its Hilbert function (`M34_monomial_k` and analogues).
- **Hypotheses.** The kernel checks every field of `Facts` (and `VFacts` for `(5,2)`) over these lists (`facts_of_checks`, `vfacts_of_checks`).
- **Sizes** for `k = 0, …, m`:
  - `(3,4)`: 1, 4, 27, 807, with 9,322 guarded links
  - `(3,3)`: 1, 3, 11, 75
  - `(4,2)`: 1, 2, 4, 9, 25
  - `(5,2)`: 1, 2, 4, 9, 25, 95
- **Splitting.** The quartic model is split into `Model34Data`, `Model34W*` (witnesses), `Model34C*` (field checks) and `Model34`, so that each file fits in memory.
- **Independence from the bound.** The models are defined from order ideals and never use the bound.
- **Generation.** [`verify/gen_lean_models.py`](../verify/gen_lean_models.py) produces the model files and checks the same hypotheses in Python. The generator is not trusted: the kernel re-checks every witness and every hypothesis field.

The models show that the hypotheses hold for genuine members of the class. They do not prove them for the whole class.

## Modules

| Module | Content |
|---|---|
| `Defs`, `Lemmas`, `Box`, `Split`, `VDefs`, `Cases` | the computable test, the enumeration of candidates and their completeness |
| `Cert/*` | the finite certificates, split along prefixes of the enumeration |
| `Facts`, `MC`, `V` | the hypothesis packages and the deductions (soundness of the test, minimal counterexamples, rule V) |
| `Main` | the main theorems and the bridges to `H'` |
| `ModelBasic`, `ModelV`, `Model34*`, `Model33`, `Model42`, `Model52`, `Model` | the monomial models and the non-vacuity theorems |
| `Regression` | regression tests for the vacuity of version 1 |
| `Audit` | `#print axioms` for the main declarations |
