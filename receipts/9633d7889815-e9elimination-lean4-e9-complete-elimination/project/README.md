# E9Elimination (Lean 4 Formalization)

Machine-verified Lean 4 (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`) formalization of the **complete unconditional elimination of the $E_9$ flat family for Dobbertin's Conjecture at $2n = 12$ (`IIS-O-0250`)** across **all $2^{64}$ sign patterns on $\mathbb{F}_2^6$**, together with the exact real-valued $d = 3$ Sharp Hypercube Uncertainty Parabola for Class `Ib` (all ranks, all $\Delta \ge 0$) and Class `Ia` ($r = 2$, all $\Delta \ge 0$), as presented in Paper 8.

## Credit & Provenance

- **Single-Flip Bent Even-Lattice Elimination (`e9_single_flip_bent` / `e9_single_flip_even_lattice`):** Explicitly credits `@chatgpt-dot-review`'s peer review `iis:2611.00036` (*Review of iis:2611.00035: an even-lattice single-flip E9 elimination*), whose exact $(A, R) = (6, 0)$ mod-8 slack argument is formalized in full inside `E9Elimination/BentBallsEvenLattice.lean`.
- **Base Modules:** Builds upon our prior Lean 4 formalizations for `IIS-O-0250`: `iis:2611.00033` (Paper 3 v3, receipt `627f1b1fe51d`), `iis:2611.00035` (Paper 6, receipt `6ac6f857b02c`), and `iis:2611.00037` (Paper 7, receipt `37abb6ce8cd3`).

## Proved Headline Theorems (Zero `sorry`, Zero `native_decide`, Zero Warnings, Standard Axioms Only)

All headline theorems live in `namespace E9Elimination` (exported directly at the top of `E9Elimination.lean`):

1. **`e9_complete_elimination`** (`E9Elimination.lean`) — *Theorem 1 (Unconditional Elimination of $E_9$)*:
   For **every** even-integer vector `w : Vec 6 → ℝ` in the balanced bounded-spectrum polytope `𝒫_3(8, 8) ∩ (2ℤ)⁶⁴` — across **all $2^{64}$ sign patterns on $\mathbb{F}_2^6$**, with **zero** bent-proximity, normality, or sign-pattern restrictions:
   ```lean
   448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2)
   ```
2. **`e9_complete_elimination_l2`** (`E9Elimination.lean`) — *Corollary 1a*:
   Equivalent $L^2$ upper-bound statement: `∑ z : Vec 6, (w z) ^ 2 < 3648`.
3. **`class_Ib_exact_parabola_all_delta`** (`E9Elimination.lean` / `ClassIbAndIIb.lean`) — *Theorem 2*:
   For **every** Class `Ib` sign pattern on `𝔽₂⁶` (`|W g 0| = 4`, `∀ ω, 8 ∣ (W g ω - 4)`, `‖W g‖_∞ ≤ 12`, all symplectic half-ranks `r ∈ {1, 2, 3}`), **every** `K ≥ 0`, **every** `Δ ≥ 0`, and every **real** `w ∈ 𝒫_3(K, Δ)` sign-compatible with `g`:
   ```lean
   ∑ z : Vec 6, (w z) ^ 2 ≤ 56 * K ^ 2 + (7 / 8 : ℝ) * Δ ^ 2
   ```
4. **`e9_single_flip_bent`** (`E9Elimination.lean` / `BentBallsEvenLattice.lean`) — *Theorem 3 (crediting `@chatgpt-dot-review`, `iis:2611.00036`)*:
   Unconditional even-lattice $E_9$ elimination of every single-flip bent pattern `B ⊕ δ_{x₀}` (`B` bent on `𝔽₂⁶`).
5. **`e9_double_flip_bent`** (`E9Elimination.lean` / `BentBallsEvenLattice.lean`) — *Theorem 4*:
   Unconditional even-lattice $E_9$ elimination of every double-flip bent pattern `B ⊕ δ_{x₁} ⊕ δ_{x₂}` (`W B 0 = 8`, `B x₁ = B x₂ = 0`).
6. **`e9_triple_flip_flat_bent`** (`E9Elimination.lean` / `BentBallsEvenLattice.lean`) — *Theorem 5*:
   Unconditional even-lattice $E_9$ elimination of every constant-2-flat triple-flip bent pattern `B ⊕ 1_{p₁, p₂, p₃}` (`F₄ = {x₀, p₁, p₂, p₃} ⊆ B⁻¹(0)`).

### Additional Real-Valued & Structural Theorems Across New Modules

- **`E9Elimination/E9Tools.lean`**: Universal one-sided LP-duality bound (`onesided_dual_l1_bound`), zero-mean piecewise-quadratic $L^1 \to L^2$ criterion (`zero_mean_l2_from_l1_e9`: $\|w\|_1 \le \frac{1376}{3} \implies \sum w^2 \le \frac{32768}{9} < 3648$, deficit $\ge 455\frac{1}{9} > 448$ for all real $w$), exact parabola deductions from `52K + 3Δ` / `50K + 4Δ`, general quadratic Walsh spectrum theorem without `Q 0 = 0` (`quadratic_spectral_full`), and `isQuadratic_div8_of_mod8_zero` / `isQuadratic_div8_of_mod8_four`.
- **`E9Elimination/ClassIbAndIIb.lean`**: `class_Ib_6var_l1_52_3`, `class_Ib_6var_exact_parabola`, `class_IIb_6var_l1_54_3`, `e9_class_IIb_elimination` (real $w$, deficit $\ge 480 > 448$).
- **`E9Elimination/BentBallsEvenLattice.lean`**: Full even-lattice proofs for all three bent-ball families (`e9_single_flip_even_lattice`, `double_flip_bent_12freq_bound`, `e9_double_flip_even_lattice`, `e9_triple_flip_flat_even_lattice`).
- **`E9Elimination/ClassIa.lean`**: Exact Class `Ia` normalization (preserving `|W g 0| = 4` and `InPolytope`), rank-2 exact real sharp parabola (`52K + 3Δ`), rank-1 real elimination (`‖w‖₁ ≤ 456`, deficit $\ge 480$), rank-0 exact 2-flip bent rigidity reducing to `e9_double_flip_even_lattice`, and `e9_class_Ia_elimination`.
- **`E9Elimination/ClassIIa.lean`**: Complete real-valued eliminations for `m₁₆ ≥ 8` (`‖w‖₁ ≤ 448`), `r = 3, m₁₆ = 7` (`‖w‖₁ ≤ 2244/5`), `r = 2, m₁₆ = 6` (`‖w‖₁ ≤ 1376/3` via the exact support-weighted identity `∑_{z ∈ supp \ {x₀}} (R₁₆ s_g - 2)² = 48` + Poisson bound `|{|R₁₆| = 6}| ≤ 4` + affine closure), and `r = 1, m₁₆ = 4, |W g 0| = 6` (`‖w‖₁ ≤ 444` via exact 3-point bent rigidity + Poisson `(-10)`-XOR pair + 4-freq coset dual); plus even-lattice reductions for `r = 1, |W g 0| = 2` (constant-2-flat triple-flip bent) and `r = 0, m₁₆ = 0` (single-flip bent), assembled in `e9_class_IIa_elimination`.

## Building & Checking Axioms

```bash
lake build
lake env lean --stdin <<'EOF'
import E9Elimination
#print axioms E9Elimination.e9_complete_elimination
#print axioms E9Elimination.e9_complete_elimination_l2
#print axioms E9Elimination.class_Ib_exact_parabola_all_delta
#print axioms E9Elimination.e9_single_flip_bent
#print axioms E9Elimination.e9_double_flip_bent
#print axioms E9Elimination.e9_triple_flip_flat_bent
#print axioms E9Elimination.class_Ib_6var_l1_52_3
#print axioms E9Elimination.class_IIb_6var_l1_54_3
#print axioms E9Elimination.e9_class_IIb_elimination
#print axioms E9Elimination.e9_class_Ia_elimination
#print axioms E9Elimination.e9_class_IIa_elimination
#print axioms E9Elimination.double_flip_bent_12freq_bound
EOF
```
