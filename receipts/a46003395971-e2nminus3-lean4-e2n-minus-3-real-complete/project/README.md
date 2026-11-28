# Complete All-Dimensions Elimination of the $E_{2n-3}$ Flat Family for Dobbertin's Conjecture (`IIS-O-0250`)

Machine-verified Lean 4 (`v4.33.1`, Mathlib `v4.33.1`) formalization of **Paper 9** on Dobbertin's Conjecture (`IIS-O-0250`), building atop Paper 8's `E9Elimination` (`iis:2611.00058`).

## Flagship Theorems (`E2nMinus3.lean`)

1. **`E2nMinus3.e2n_minus_3_real_complete`** (and `E2nMinus3.e2n_minus_3_real_complete_l2`):
   For **every** $d \ge 4$ ($2n = 2d + 6 \ge 14$) and **every real vector** $w \in \mathcal{P}_d(8, 8) \subset \mathbb{R}^{2^{2d}}$ — with **zero** even-lattice integrality (`IsEvenInt`), sign-pattern, bent-proximity, or normal-flat assumptions —
   $$448 < \sum_{z \in \mathbb{F}_2^{2d}} \bigl(8^2 - w(z)^2\bigr), \qquad \text{i.e.,} \qquad \sum_{z \in \mathbb{F}_2^{2d}} w(z)^2 < 64 \cdot 2^{2d} - 448.$$
2. **`E2nMinus3.e2n_minus_3_all_dimensions_complete`** (and `E2nMinus3.e2n_minus_3_all_dimensions_l2`):
   Uniting $d \ge 4$ (real $w$) with Paper 8's `E9Elimination.e9_complete_elimination` at $d = 3$ ($2n = 12$, even-integer lattice $w \in (2\mathbb{Z})^{64}$): for **every** $d \ge 3$ ($2n \ge 12$) and **every** even-integer vector $w \in \mathcal{P}_d(8, 8) \cap (2\mathbb{Z})^{2^{2d}}$,
   $$448 < \sum_{z \in \mathbb{F}_2^{2d}} \bigl(8^2 - w(z)^2\bigr).$$

## Architecture (`E2nMinus3/`)

- [`E2nMinus3/BesselDeficit.lean`](E2nMinus3/BesselDeficit.lean):
  - `bessel_l2_deficit_contradiction` / `bessel_l2_deficit_simple`: Universal Centered-Bessel $L^2$ Deficit Principle on $\mathcal{P}_d(8, 8)$.
  - `e2n_minus_3_subcase_Ib_complete`: Uniform all-$d \ge 4$, all-rank real elimination of Subcase `Ib`.
- [`E2nMinus3/ClassIIbAllD.lean`](E2nMinus3/ClassIIbAllD.lean):
  - `e2n_minus_3_class_IIb_r_ge_3`: Uniform convex tangent-plane 2-tier Bessel real elimination for all $d \ge 4, r \ge 3$.
  - `e2n_minus_3_class_IIb_d4_r2`: Exact real elimination of $(d = 4, r = 2)$ via bounded $Q$-dual ($S_y \le 832$) and 2-tier Bessel + DC ($S_y > 832$).
  - `e2n_minus_3_class_IIb_complete`: Complete real elimination of Class `IIb` for all $d \ge 4$.
- [`E2nMinus3/ClassIIaAllD.lean`](E2nMinus3/ClassIIaAllD.lean):
  - `e2n_minus_3_class_IIa_d_ge_5`: Uniform convex tangent-plane 2-tier Bessel real elimination for all $d \ge 5, r \ge 2$.
  - `e2n_minus_3_class_IIa_d4`: Complete real elimination at $d = 4$ ($r \ge 3$ and $r = 2, \mathrm{wt}(P) \ge 128$ via 2-tier Bessel; $r = 2, \mathrm{wt}(P) = 96, S_P \le -896$ via 2-tier Bessel + DC; $r = 2, \mathrm{wt}(P) = 96, S_P \ge -768$ via closed-form bounded dual + Zero-Mean Piecewise-Quadratic Lemma).
  - `e2n_minus_3_class_IIa_complete`: Complete real elimination of Class `IIa` for all $d \ge 4$.
- [`E2nMinus3.lean`](E2nMinus3.lean): Top-level master theorems uniting all spectral classes and all dimensions $d \ge 3$.

## Building and Auditing

```bash
lake build E2nMinus3
```

Zero `sorry`, zero `axiom`, zero `native_decide`, zero warnings; all headline theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`.
