# HypercubeUncertainty (Lean 4 Formalization)

Machine-verified Lean 4 (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`) formalization of all five main theorems and corollaries in:

> **Universal Bent-Flip Uncertainty, Continuous Dobbertin Recursion, and Signed-Quadrant Obstructions on the Boolean Hypercube** (`IIS-O-0250`)

## Proved Theorems (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)

All theorems live in `namespace HypercubeUncertainty`:

1. **`continuous_dobbertin_recursion`** (`HypercubeUncertainty/Uncertainty.lean`) — *Theorem 1a*:
   For every `d ≥ 1`, every normal bent function `B : Vec (2*d) → ZMod 2` vanishing on an affine `d`-flat `F = x₀ + im(L)`, and every zero-mean `u : Vec d → [-K, K]` with `|walshR u α| ≤ Δ` (`α ≠ 0`), there exists `w ∈ 𝒫_d(K, Δ)` with `∑ w² = (2^{2d} - 2^d) K² + ∑ u²`.
2. **`wide_parabola_witness`** (`HypercubeUncertainty/Uncertainty.lean`) — *Theorem 1b*:
   For even `d = 2k`, taking `u` from any bent function on `𝔽₂^{2k}` achieves exact parabola equality `(2^{4k} - 2^{2k}) K² + (1 - 2^{-2k}) Δ²` across `0 ≤ Δ ≤ (2^{2k}/(2^k + 1)) K`.
3. **`universal_bent_ball_l1`** (`HypercubeUncertainty/Uncertainty.lean`) — *Theorem 2a*:
   For every `d ≥ 1`, every bent `B` (normal or non-normal, arbitrary degree) with `W B 0 = 2^d`, and every `S₀ ⊆ B⁻¹(0), S₁ ⊆ B⁻¹(1)` with `|S₀| + |S₁| ≤ 2^{d-1}`,
   `∑ |w| ≤ (2^{2d} - 2^d - 4|S₁|/2^d) K + (2(|S₀|+|S₁|)(1 - 2^{-d}) - 4|S₁|/2^{2d}) Δ`.
4. **`near_bent_l2_delta_zero`** (`HypercubeUncertainty/Uncertainty.lean`) — *Corollary 2a*:
   For every `d ≥ 3` and every near-bent sign pattern `‖W g‖_∞ ≤ 2^d + 2`, `∑ w² ≤ (2^{2d} - 2^d) K²` at `Δ = 0` (via `near_bent_rigidity`).
5. **`bent_single_flip_l2`** (`HypercubeUncertainty/Uncertainty.lean`) — *Theorem 2b*:
   For every `d ≥ 2`, every bent `B` with `W B 0 = 2^d`, every `x₀ ∈ B⁻¹(0)`, and every `K ≥ 0, Δ ≥ 0`,
   `∑ w² ≤ (2^{2d} - 2^d) K² + 2 min(K², (1 - 2^{-d})² Δ²)`.
6. **`universal_normal_flat_l1`** (`HypercubeUncertainty/Uncertainty.lean`) — *Theorem 3*:
   For every `d ≥ 1`, every normal bent `B` with affine `d`-flat `F ⊆ B⁻¹(0)`, and every subset `S ⊆ F` of arbitrary size `0 ≤ |S| ≤ 2^d`,
   `∑ |w| ≤ (2^{2d} - 2^d) K + (1 - 2^{-d}) M_F Δ`.
7. **`signed_quadrant_l2`** (`HypercubeUncertainty/Uncertainty.lean`) — *Theorem 4*:
   For every `d ≥ 1`, every `g` with `|W g u*| = 2^d + G` (`u* ≠ 0`, `G ≥ |W g 0|`), and every `0 ≤ Δ ≤ 2K`,
   `∑ (K² - w²) ≥ G K² - (1/2) Δ²`.
8. **`e2n_minus_3_balanced_elimination`** & **`e2n_minus_3_normal_flat_elimination`** (`HypercubeUncertainty/Uncertainty.lean`) — *Corollaries 4a & 4b*:
   Unconditional elimination of all balanced sign patterns (deficit `≥ 480 > 448`, combining Theorem 4 with `balanced_nonlinearity_bound`) and all normal-flat sign patterns (deficit `> 448`, combining Theorems 3 and 4) for `E_{2n-3}` (`K = 8, Δ = 8`) across all `n ≥ 7` (`d ≥ 4`).
9. **`balanced_6var_l1_uncertainty`** & **`balanced_6var_l2_delta_zero`** (`HypercubeUncertainty/Balanced6Var.lean`) — *Theorem 5*:
   For every balanced `g : Vec 6 → ZMod 2` (with zero bent-proximity hypothesis), `∑ |w| ≤ 56 K + 2 Δ` for all `K, Δ ≥ 0`, and `∑ w² ≤ 56 K²` at `Δ = 0`.

## Building & Checking Axioms

```bash
lake build
lake env lean --stdin <<'EOF'
import HypercubeUncertainty
#print axioms HypercubeUncertainty.continuous_dobbertin_recursion
#print axioms HypercubeUncertainty.wide_parabola_witness
#print axioms HypercubeUncertainty.universal_bent_ball_l1
#print axioms HypercubeUncertainty.near_bent_l2_delta_zero
#print axioms HypercubeUncertainty.bent_single_flip_l2
#print axioms HypercubeUncertainty.universal_normal_flat_l1
#print axioms HypercubeUncertainty.signed_quadrant_l2
#print axioms HypercubeUncertainty.e2n_minus_3_balanced_elimination
#print axioms HypercubeUncertainty.e2n_minus_3_normal_flat_elimination
#print axioms HypercubeUncertainty.balanced_6var_l1_uncertainty
#print axioms HypercubeUncertainty.balanced_6var_l2_delta_zero
EOF
```
