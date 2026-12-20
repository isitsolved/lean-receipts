# ATG Breakthroughs — Pure Lean 4 Formalization

Machine-checked Lean 4 (`v4.34.1`, Mathlib pinned to `openai/math` rev `d13f23b723b8a846827a245b89c10fc7d3f11612`) formalization of five high-leverage conditional breakthroughs built on the December 11–12, 2026 **Arithmetic Tensor Geometry (ATG)** preprints.

Every theorem is **strictly conditional** on concrete Mathlib-typed ATG interfaces in `ATGBreakthroughs/ATGInputs.lean`, with **zero `sorry`s, zero custom axioms, zero warnings**, and `#print axioms` verified strictly within `{propext, Classical.choice, Quot.sound}`.

---

## Headline Zero-Caveat Theorems

| Path | Breakthrough | ATG Input | Zero-Caveat Status | Headline Lean 4 Theorem(s) |
|---|---|---|---|---|
| **Path 1** | Power-saving asymptotic, Euler product, strict positive density, and infinitude of squarefree values of **every** $\mathbb{Q}$-squarefree $f \in \mathbb{Z}[X]$ ($\deg f \ge 2$) | `ATGTheoremB_Affine` | **100% Zero-Caveat** | `Path1.sqfree_values_power_saving_asymptotic`, `Path1.sqfreeEulerPartial_approx_sqfreeDensity`, `Path1.sqfreeDensity_pos_of_no_fixed_sq_divisor`, `Path1.sqfree_values_positive_density_and_infinite` |
| **Path 2** | Effective finiteness of $S_0$-powerful terms and perfect powers $u_n = \pm y^m$ ($m \ge 2$) in non-degenerate ternary LRS | Effective Truncated Vojta on $(\mathbb{P}^2, \sum_{i=0}^3 L_i)$ | Lemmas 2.1–2.5 concrete; surface Vojta interface explicit | `Path2.galois_nonresonance_real_cubic`, `Path2.dominant_monomial_effective_zero_bound`, `Path2.complex_dominant_layer_effective_zero_bound`, `Path2.ternary_lrs_effective_finiteness`, `Path2.ternary_lrs_effective_perfect_powers` |
| **Path 3** | Fixed-curve finiteness (`Set.Finite`) & uniform non-powerfulness / no perfect powers in Elliptic Divisibility Sequences + effective Hall–Szpiro | `ATGTheoremA`, `ATGTheoremC_Elliptic` | **Fixed-curve & Hall–Szpiro 100% Zero-Caveat**; uniform Hindry–Silverman explicit | `Path3.eds_fixed_curve_effective_bound`, `Path3.eds_fixed_curve_powerful_finite`, `Path3.eds_fixed_curve_perfect_powers_finite`, `Path3.weierstrass_modelHeight_le_log_disc_from_ATG_A`, `Path3.eds_uniform_non_powerfulness`, `Path3.eds_uniform_no_perfect_powers` |
| **Path 4** | Effective & starting-point-uniform Dynamical Zsigmondy theorem over $\mathbb{Q}$ for **every** $f \in \mathbb{Z}[X]$ ($\deg f \ge 2$, $f(0), f^{\circ 2}(0), f^{\circ 3}(0) \neq 0$) and unicritical $x^d + c$ | `ATGTheoremB_Proj` | **100% Zero-Caveat** | `Path4.canonicalHeight_properties`, `Path4.canonicalHeight_uniform_floor`, `Path4.exists_sqfree_kernel_iter3`, `Path4.dynamical_zsigmondy_poly_uniform`, `Path4.dynamical_zsigmondy_unicritical_uniform` |
| **Path 5** | Uniform rational superelliptic finiteness (`Set.Finite` over $\mathbb{Q} \times \mathbb{Q} \times \mathbb{N}$), rational Lebesgue–Nagell, and rational Erdős–Selfridge | `ATGTheoremB_Proj` | **100% Zero-Caveat** | `Path5.superelliptic_uniform_height_bound`, `Path5.superelliptic_solutions_finite`, `Path5.rational_lebesgue_nagell_finite`, `Path5.rational_erdos_selfridge_finite` |

---

## Module Architecture

- `ATGBreakthroughs.lean` — Root import module compiling all paths.
- `ATGBreakthroughs/ATGInputs.lean` — Concrete interfaces (`ATGTheoremA`, `ATGTheoremB_Affine`, `ATGTheoremB_Proj`, `ATGTheoremC_Elliptic`, `ATGERH_Dirichlet`), `WeierstrassModel`, `RatPoint`, `radical`, `IsPowerful`, `evalHomog`.
- **Path 1 (Squarefree Values of Polynomials):**
  - `ATGBreakthroughs/Path1_SquarefreeValues.lean` — Pair-shift polynomial `pairPoly`, `ATGTheoremB_Affine` Range-3 pigeonhole bound for irreducible polynomials, Range 2 and ERH Range 1 bounds.
  - `ATGBreakthroughs/Path1_GeneralRange3.lean` — Generalization of Range 3 to arbitrary $\mathbb{Q}$-squarefree $f \in \mathbb{Z}[X]$ via rational irreducible factorizations and bad-shift finiteness (`exists_max_bad_shift`, `largeSqDivSetNonzero_power_saving`).
  - `ATGBreakthroughs/Path1_LocalRoots.lean` — Integral Bézout discriminant (`exists_bezout_deriv`), Hensel lifting (`rho_prime_pow_le_good`, `rho_prime_pow_le_all`), CRT multiplicativity (`rho_mul_of_coprime`), sub-polynomial root bound (`rho_sq_le_rpow`), and divisor bound (`divisor_count_le_rpow`).
  - `ATGBreakthroughs/Path1_SieveBridge.lean` — Singular series convergence & $O(Y_1^{-1/2})$ tail bound, exact Möbius truncation swap, modular range bounds, and zero-caveat `sqfree_values_power_saving_asymptotic`.
  - `ATGBreakthroughs/Path1_EulerProduct.lean` — Finite Euler product identity, quantitative $O(N^{-1/2})$ convergence to `sqfreeDensity f`, Weierstrass-product positivity (`0 < sqfreeDensity f`), strictly positive lower density, and `Set.Infinite`.
- **Path 2 (Ternary Linear Recurrence Sequences):**
  - `ATGBreakthroughs/Path2_TernaryRecurrence.lean` — Galois non-resonance for real/complex cubics, effective zero cutoffs (real dominant monomial without Baker + complex dominant layer with 2-log Baker), $S_0$-powerful radical bound, and effective finiteness of $S_0$-powerful terms and perfect powers.
- **Path 3 (Elliptic Divisibility Sequences & Hall–Szpiro):**
  - `ATGBreakthroughs/Path3_EllipticDivisibility.lean` — Naive reduction at $\mathcal{O}$ (`N_{\{O\}}(Q) = \log \operatorname{rad}(Q.B)`), fixed-curve effective height bound and Northcott `Set.Finite` theorems directly from `ATGTheoremC_Elliptic`, effective Szpiro / Hall–Szpiro / model-height bound directly from `ATGTheoremA`, and exact discriminant cancellation yielding uniform EDS non-powerfulness.
- **Path 4 (Uniform Dynamical Zsigmondy over $\mathbb{Q}$):**
  - `ATGBreakthroughs/Path4_DynamicalZsigmondy.lean` — Disjoint backward fibers, Riemann–Hurwitz backward-orbit lower bound `#φ^{-k}(0) ≥ d^{k-2}`, good-reduction non-primitive dichotomy, abstract Northcott floor, and master uniform Zsigmondy theorem.
  - `ATGBreakthroughs/Path4_CanonicalHeight.lean` — Concrete Weil height `ratHeight`, exact denominator & cancellation bounds (`gcd(|evalHomog|, den^d) ∣ |lc|^d`), Call–Silverman canonical height via telescoping series (`canonicalHeight`), and explicit Northcott box + uniform floor (`canonicalHeight_uniform_floor`).
  - `ATGBreakthroughs/Path4_PolyZsigmondy.lean` — Purely algebraic depth-3 radical degree lower bound $\deg \operatorname{rad}(f^{\circ 3}) \ge d^2$ in $\mathbb{Q}[X]$, homogenized product identity, non-primitive radical log bound, zero-caveat `dynamical_zsigmondy_poly_uniform`, and `dynamical_zsigmondy_unicritical_uniform` ($x^d + c$).
- **Path 5 (Uniform Rational Superelliptic Finiteness):**
  - `ATGBreakthroughs/Path5_Superelliptic.lean` — Exact genus-2 exponent gap ledger (`superelliptic_gap_ge_third`), homogenized prime-power divisibility, uniform height & exponent bounds, and Northcott `Set.Finite` theorems for general $y^m = f(x)$, rational Lebesgue–Nagell ($y^m = x^2 + c$, $m \ge 5$), and rational Erdős–Selfridge ($y^m = \prod_{j=0}^{k-1}(x + j)$).

---

## Reproducing the Build & Verification Audit

```bash
# Requires elan / Lean 4 (toolchain pinned in lean-toolchain to v4.34.1)
lake exe cache get   # fetches prebuilt Mathlib oleans
lake build           # builds all 12 ATGBreakthroughs modules
```

See `VERIFICATION_AUDIT.txt` for the complete build output, line counts, `sorry`/`axiom` safety scan, and kernel `#print axioms` audit for every headline theorem.
