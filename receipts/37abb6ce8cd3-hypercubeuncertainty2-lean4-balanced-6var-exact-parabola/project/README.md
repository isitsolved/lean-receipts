# HypercubeUncertainty2 (Lean 4 Formalization)

Machine-verified Lean 4 (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`) formalization of all five main theorems and corollaries in:

> **Complete Balanced 6-Variable Hypercube Uncertainty, Universal Normal-Flat Parseval $L^2$ Bounds, and Even/Odd Walsh-Spectrum Obstructions for Dobbertin's Conjecture** (`IIS-O-0250`)

## Proved Theorems (Zero `sorry`, Zero `native_decide`, Zero Warnings, Standard Axioms Only)

All theorems live in `namespace HypercubeUncertainty2`:

1. **`balanced_6var_exact_parabola`** (`HypercubeUncertainty2/NormalFlatL2.lean`) — *Theorem 1*:
   For **every** balanced Boolean function `g : Vec 6 → ZMod 2` (with zero bent-proximity hypothesis), **every** `K ≥ 0`, **every** `Δ ≥ 0`, and every `w ∈ 𝒫_3(K, Δ)` sign-compatible with `g`:
   `∑ z : Vec 6, (w z) ^ 2 ≤ 56 * K ^ 2 + (7 / 8) * Δ ^ 2`.
   Proved via exact rank-2 normal-flat rigidity (`m₁₂ = 16`, `wt Q = 24`, bent completion `B₀` vanishing on the 3-flat `E₈ = supp(W Q) × 𝔽₂`), `normal_flat_parseval_l2`, the `E₈` dual `A₈ ≤ 2Δ + R/2`, and the rank-4 dual `‖w‖₁ ≤ 52K + 3Δ`.
2. **`e9_all_balanced_elimination`** (`HypercubeUncertainty2/NormalFlatL2.lean`) — *Corollary 1a*:
   At `K = 8, Δ = 8`, every balanced 6-variable sign pattern `g` satisfies `∑ (8² - w²) ≥ 456 > 448`, unconditionally eliminating all balanced sign patterns for `E₉` at `2n = 12`.
3. **`normal_flat_parseval_l2`** (`HypercubeUncertainty2/NormalFlatL2.lean`) — *Theorem 2a*:
   For every `d ≥ 1`, every normal bent `B` vanishing on an affine `d`-flat `F = x₀ + im(L)`, every `K, Δ ≥ 0`, and every `w ∈ 𝒫_d(K, Δ)` sign-compatible with `B` outside `F` (zero sign restriction on `F`):
   `∑_{v : Vec d} (w (x₀ + L v))² ≤ (1 - 2^{-d}) Δ² + (2Δ / 2^d) R + (2 / 2^d) R²`, where `R = ∑_{z ∉ F} (K - (-1)^{B z} w z)`.
4. **`normal_flat_AF_linear_bound`** & **`normal_flat_exact_parabola_l2`** (`HypercubeUncertainty2/NormalFlatL2.lean`) — *Theorem 2b*:
   Combining `normal_flat_parseval_l2` with the exact `A_F ≤ (1 - 2^{-d}) M_F(S) Δ + γ R` linear bound proves the exact sharp parabola `∑ w² ≤ (2^{2d} - 2^d) K² + (1 - 2^{-d}) Δ²` whenever `((1 - 2^{-d}) M + (1 - γ)) K Δ ≤ (1 - 2^{-d}) Δ² + (1 - γ) (2^d / 2) K²`.
5. **`bent_on_flat_exact_parabola_all_delta`** & **`bent_on_flat_d4_exact_parabola`** (`HypercubeUncertainty2/NormalFlatL2.lean`) — *Corollaries 2a & 2b*:
   For every even `d = 2k ≥ 6` (`k ≥ 3`) and every bent `h` on `𝔽₂^{2k}`, the exact parabola holds for **all** `K, Δ ≥ 0`, matching `wide_parabola_witness` to exact equality across `0 ≤ Δ ≤ (2^{2k}/(2^k + 1)) K`. For `d = 4`, the exact parabola holds across `0 ≤ Δ ≤ (4/3) K`.
6. **`even_weight_walsh_dichotomy`** (`HypercubeUncertainty2/EvenWeightDichotomy.lean`) — *Theorem 3*:
   For every `n ≥ 4` and every even-weight `g : Vec (2*n) → ZMod 2` with `‖W g‖_∞ ≤ 2^n + 4`, if there exists `ω₀` with `|W g ω₀| ≤ 4`, then `∀ ω, 8 ∣ (W g ω - 4)` (unconditionally showing Subcase Ia of `E_{2n-3}` is empty for all `n ≥ 7` and strictly generalizing `balanced_nonlinearity_bound`).
7. **`subcase_Ib_quadratic_rank_ge_two`** (`HypercubeUncertainty2/EvenWeightDichotomy.lean`) — *Corollary 3a*:
   Every Subcase Ib function on `𝔽₂^{2d}` (`d ≥ 4`) has globally quadratic mod-16 quotient `Q` with symplectic half-rank `2 ≤ r ≤ d`.
8. **`subcase_Ib_quadratic_dual_l1`** & **`e2n_minus_3_subcase_Ib_elimination`** (`HypercubeUncertainty2/SubcaseIbAndOdd.lean`) — *Theorem 4 & Corollary 4a*:
   Explicit bounded quadratic dual `H(z) = α (s_g(z) + ((2^d - 4)/2^{2d}) W_Q(z))` (zero sign splits in `Ĥ`) proving an exact `L¹` bound for all `d ≥ 4` and unconditionally eliminating all intermediate ranks `2 ≤ r ≤ d - 1` (`d ≥ 5`) and `r = 2` (`d = 4`) for `E_{2n-3}` (`K = Δ = 8`).
9. **`odd_weight_canonical_flip`**, **`single_flip_dual_transfer`**, & **`e2n_minus_3_case_IIb_elimination`** (`HypercubeUncertainty2/SubcaseIbAndOdd.lean`) — *Theorem 5 & Corollary 5a*:
   Canonical `(x₀, c₀)` mod-8 odd-weight decomposition, exact `+2K` single-flip dual transfer, and unconditional Case IIb `E_{2n-3}` elimination for all `2 ≤ r ≤ d - 1` (`d ≥ 6`) and `r ∈ {2, 3}` (`d = 5`).

## Building & Checking Axioms

```bash
lake build
lake env lean --stdin <<'EOF'
import HypercubeUncertainty2
#print axioms HypercubeUncertainty2.balanced_6var_exact_parabola
#print axioms HypercubeUncertainty2.e9_all_balanced_elimination
#print axioms HypercubeUncertainty2.normal_flat_parseval_l2
#print axioms HypercubeUncertainty2.normal_flat_AF_linear_bound
#print axioms HypercubeUncertainty2.normal_flat_exact_parabola_l2
#print axioms HypercubeUncertainty2.bent_on_flat_exact_parabola_all_delta
#print axioms HypercubeUncertainty2.bent_on_flat_d4_exact_parabola
#print axioms HypercubeUncertainty2.even_weight_walsh_dichotomy
#print axioms HypercubeUncertainty2.subcase_Ib_quadratic_rank_ge_two
#print axioms HypercubeUncertainty2.subcase_Ib_quadratic_dual_l1
#print axioms HypercubeUncertainty2.e2n_minus_3_subcase_Ib_elimination
#print axioms HypercubeUncertainty2.odd_weight_canonical_flip
#print axioms HypercubeUncertainty2.single_flip_dual_transfer
#print axioms HypercubeUncertainty2.e2n_minus_3_case_IIb_elimination
EOF
```
