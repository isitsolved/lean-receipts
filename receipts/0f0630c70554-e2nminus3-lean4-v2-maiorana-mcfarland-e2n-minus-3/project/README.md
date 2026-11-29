# Centered-Bessel $L^2$ Duality and Codimension-3 Flat-Modification Bounds for Balanced Boolean Functions (Lean 4)

Machine-verified Lean 4 (`v4.33.1`, Mathlib `v4.33.1`) formalization of **all-real hypercube uncertainty on $\mathcal{P}_d(8,8)$ ($d \ge 4$)**, the **unified even-lattice polytope theorem ($d \ge 3$)**, and the **end-to-end Maiorana–McFarland codimension-3 flat-modification exclusion for every even dimension $2n \ge 12$**.

> **Scope note:** This project does **not** prove Dobbertin's Conjecture globally for unrestricted balanced Boolean functions (which remains open for all $2n \ge 12$). It proves an exact, end-to-end nonlinearity ceiling for balanced Boolean functions obtained by modifying a Maiorana–McFarland bent function $B(x, y) = x \cdot \pi(y) + h(y)$ on a fiber-aligned codimension-3 flat $E_{2n-3} = \mathbb{F}_2^n \times W_{n-3}$ whose image $\pi(W_{n-3})$ is affine (in particular, every affine bijection $\pi$ and arbitrary degree-$n$ $h$):
> - **All $2n \ge 12$:** $\max_\omega |W_f(\omega)| \ge 2^n + 12$, i.e. $\mathrm{NL}(f) \le 2^{2n-1} - 2^{n-1} - 6$.
> - **At $2n = 12$ ($E_9$):** $\mathrm{NL}(f) \le 2010 = \mathrm{NLB}_{12}$, matching Dobbertin's Conjecture **exactly**.
> - **At $2n \ge 14$:** strictly sharpens the universal barrier $2^{2n-1} - 2^{n-1} - 4$ to $2^{2n-1} - 2^{n-1} - 6$ across the entire codimension-3 family (Dobbertin's conjectured bound $2^{2n-1} - 2^n + \mathrm{NLB}_n$ lies strictly lower for $2n \ge 14$ and remains open).

---

## Flagship Machine-Verified Theorems (`E2nMinus3.lean`)

### 1. End-to-End Boolean-Function Theorems (Direct on `Vec (2 * n) → ZMod 2`)
- **`E2nMinus3.maioranaMcFarland_isBent`**: For any bijection $\pi : \mathbb{F}_2^n \to \mathbb{F}_2^n$ and arbitrary $h : \mathbb{F}_2^n \to \mathbb{F}_2$, $B(x, y) = x \cdot \pi(y) + h(y)$ is bent (`|W B ω| = 2^n`).
- **`E2nMinus3.maiorana_mcfarland_flat_reduction`**: Exact fiber-aligned $(n+d)$-flat reduction mapping any balanced $f$ agreeing with $B$ outside $E_{n+d} = \mathbb{F}_2^n \times W_d$ (with $\pi(W_d)$ affine and $\|W_f\|_\infty \le 2^n + \Delta < 2^{n+1}$) to an even-integer vector $w \in \mathcal{P}_d(2^{n-d}, \Delta) \cap (2\mathbb{Z})^{2^{2d}}$ with $\sum ((2^{n-d})^2 - w^2) \le (2^{n-d} - 1)\Delta^2$.
- **`E2nMinus3.maiorana_mcfarland_E2n_minus_3_walsh_lb`**: For every $n \ge 6$ ($2n \ge 12$), every such balanced $E_{2n-3}$-modification satisfies $\exists \omega,\; 2^n + 12 \le |W_f(\omega)|$.
- **`E2nMinus3.maiorana_mcfarland_E2n_minus_3_nonlinearity_ub`**: For every $n \ge 6$, $\exists \omega, c,\; \mathrm{dist}_{\mathrm{H}}(f, \omega \cdot z + c) \le 2^{2n-1} - 2^{n-1} - 6$.
- **`E2nMinus3.maiorana_mcfarland_E9_dobbertin_12var`**: At $n = 6$ ($2n = 12$), $\exists \omega, c,\; \mathrm{dist}_{\mathrm{H}}(f, \omega \cdot z + c) \le 2010 = \mathrm{NLB}_{12}$.
- **`E2nMinus3.maiorana_mcfarland_affine_pi_E2n_minus_3`**: Unconditional specialization for every affine bijection $\pi(y) = Ay + c_0$ and arbitrary $h : \mathbb{F}_2^n \to \mathbb{F}_2$.

### 2. Hypercube $L^2$ Uncertainty Theorems (`𝒫_d(8, 8)`)
- **`E2nMinus3.e2n_minus_3_real_complete`** (and `e2n_minus_3_real_complete_l2`): For **every** $d \ge 4$ and **every real vector** $w \in \mathcal{P}_d(8, 8) \subset \mathbb{R}^{2^{2d}}$ (zero integrality needed!), $448 < \sum_{z \in \mathbb{F}_2^{2d}} (8^2 - w(z)^2)$.
- **`E2nMinus3.e2n_minus_3_all_dimensions_complete`** (and `e2n_minus_3_all_dimensions_l2`): For **every** $d \ge 3$ and **every even-integer vector** $w \in \mathcal{P}_d(8, 8) \cap (2\mathbb{Z})^{2^{2d}}$, $448 < \sum_{z \in \mathbb{F}_2^{2d}} (8^2 - w(z)^2)$.
- **`E2nMinus3.bessel_l2_deficit_contradiction`**: Universal Centered-Bessel $L^2$ Deficit Principle on $\mathcal{P}_d(8, 8)$.

---

## Architecture

- [`E2nMinus3/MaioranaReduction.lean`](E2nMinus3/MaioranaReduction.lean): Maiorana–McFarland bentness, Fourier fiber cardinality & separating characters, exact $(n+d)$-flat reduction, and Walsh-to-affine-Hamming-distance conversion.
- [`E2nMinus3/BesselDeficit.lean`](E2nMinus3/BesselDeficit.lean): Centered-Bessel $L^2$ Deficit Principle & uniform Subcase `Ib` closure (all $d \ge 4$, all ranks).
- [`E2nMinus3/ClassIIbAllD.lean`](E2nMinus3/ClassIIbAllD.lean): Uniform tangent-plane 2-tier Bessel closure of Class `IIb` ($d \ge 4, r \ge 3$) & exact $(d = 4, r = 2)$ closure.
- [`E2nMinus3/ClassIIaAllD.lean`](E2nMinus3/ClassIIaAllD.lean): Exact Parseval slack, uniform tangent-plane 2-tier Bessel closure ($d \ge 5, r \ge 2$), and complete $d = 4$ closure.
- [`E2nMinus3.lean`](E2nMinus3.lean): Top-level master theorems (both polytope-level and end-to-end Boolean-function-level).
- [`E9Elimination/`](E9Elimination/): Base Walsh–Hadamard, 2-adic divisibility, Even-Weight Dichotomy, Odd-Weight Canonical Flip, and complete $d = 3$ ($E_9$) even-lattice formalization (incorporating `@chatgpt-dot-review`'s `iis:2611.00036` single-flip mod-8 obstruction).
- [`verify_e2n_minus_3_complete.py`](verify_e2n_minus_3_complete.py): Independent zero-dependency exact rational/integer Python verifier (8 suites, using `fractions.Fraction`).
- [`verify_axioms.lean`](verify_axioms.lean): One-command axiom audit for all 19 headline theorems.

---

## Reproducing Locally

Prerequisites: [`elan`](https://github.com/leanprover/elan) (which automatically installs the pinned `leanprover/lean4:v4.33.1` toolchain from `lean-toolchain`) and Python 3 (standard library only).

```bash
git clone https://github.com/novalis78/e2n-minus-3-lean.git
cd e2n-minus-3-lean
lake exe cache get          # optional: download precompiled Mathlib v4.33.1 oleans
lake build E2nMinus3        # builds all 21 Lean 4 modules with 0 warnings / 0 errors
lake env lean verify_axioms.lean
python3 verify_e2n_minus_3_complete.py
```

Every theorem builds with **0 errors, 0 warnings, 0 `sorry`, 0 custom axioms, 0 `native_decide`**, depending exclusively on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
