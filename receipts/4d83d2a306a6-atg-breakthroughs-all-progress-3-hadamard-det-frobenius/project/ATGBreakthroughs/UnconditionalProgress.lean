import ATGBreakthroughs.Path1_SquarefreeValues
import ATGBreakthroughs.Path1_GeneralRange3
import ATGBreakthroughs.Path1_LocalRoots
import ATGBreakthroughs.Path1_SieveBridge
import ATGBreakthroughs.Path1_EulerProduct
import ATGBreakthroughs.Path2_TernaryRecurrence
import ATGBreakthroughs.Path2_ConcreteLRS
import ATGBreakthroughs.Path3_EllipticDivisibility
import ATGBreakthroughs.Path4_DynamicalZsigmondy
import ATGBreakthroughs.Path4_CanonicalHeight
import ATGBreakthroughs.Path4_PolyZsigmondy
import ATGBreakthroughs.Path5_Superelliptic
import ATGBreakthroughs.Path6_NonWieferichPrimes
import ATGBreakthroughs.Path7_FactorialCollisions
import ATGBreakthroughs.Path10_UnconditionalATG
import ATGBreakthroughs.Path11_Erdos677ATG
import ATGBreakthroughs.Path12_Erdos677Deep
import ATGBreakthroughs.Path13_ATGDeepTransferErdos677

/-!
# All Unconditional Progress — Unified Zero-Hypothesis Hub & New Unconditional ATG Breakthroughs

This single module consolidates **100% of the unconditional mathematics** proved across the
entire `ATGBreakthroughs` formalization — **zero ATG hypotheses, zero Diophantine conjectures,
zero `sorry`s, zero custom axioms** (`#print axioms` strictly within
`[propext, Classical.choice, Quot.sound]`).

## Architecture of This File

- **PART I (5 NEW 100%-Unconditional ATG Core Geometry & Adelic Calculus Theorems):**
  1. `meanWidth_quad_eq_half_perimeter` — Exact **4-site convex quadrilateral Cauchy–Crofton
     perimeter theorem**: whenever the diagonals `AC` and `BD` intersect in a convex combination,
     `W({A, B, C, D}) = (1/2) · (‖A - B‖₂ + ‖B - C‖₂ + ‖C - D‖₂ + ‖D - A‖₂)`.
  2. `meanWidth_rectangle_eq_sum` — Exact 4-site orthogonal rectangle width `W = a + b`.
  3. `four_site_diamond_placed_tensor_bounds` — Exact 4-site placed-tensor diamond width formula
     and sharp height sandwich `(√2 / 2) · (a + b + c + d) ≤ W ≤ a + b + c + d`.
  4. `log_radical_mul_coprime` — Exact coprime additivity of `log (radical n)`.
  5. `ramificationDefect_mul_coprime` — Exact coprime additivity of ATG's adelic ramification defect.

- **PART II (6 NEW 100%-Unconditional Function-Field ATG Breakthroughs via `Path10.mason_stothers`
  & `Path10.poly_ATG_theoremB`):**
  6. `poly_dynamical_zsigmondy_unconditional` — **Unconditional Polynomial Dynamical Zsigmondy
     Theorem over `ℚ[t]` with ZERO exceptions (ALL `n ≥ 1`)**: combining `Path4.exists_sqfree_kernel_iter3`
     (`deg rad(f^{∘3}) ≥ d²`) with `Path10.poly_ATG_theoremB` over `ℂ`, every iterate `f^{∘n}(P)`
     (`n ≥ 1`, `deg f ≥ 2`, `f(0), f^{∘2}(0), f^{∘3}(0) ≠ 0`, `deg P ≥ 1`) has a primitive
     irreducible polynomial factor in `ℚ[t]`!
  7. `polynomial_thue_effective_bound` — **Unconditional Effective Polynomial Thue Theorem** over
     every characteristic-0 field `K`: `(d - 2) · max(deg A, deg B) + 1 ≤ polyRadDeg M ≤ deg M`
     for all coprime solutions to `∏_{i : Fin d} (A - αᵢ B) = M` (`d ≥ 3`).
  8. `polynomial_thue_constant_no_nonconstant` — Zero nonconstant solutions to `F(A, B) = C c`
     (`c ≠ 0`, `d ≥ 3`, NO coprimality hypothesis needed).
  9. `polynomial_sUnit_effective_bound` — **Unconditional Effective Polynomial `S`-Unit Theorem**:
     `max(deg A, deg B, deg C) + 1 ≤ polyRadDeg S ≤ deg S` whenever `A + B = C` is coprime and
     `radPoly (A * B * C) ∣ S`.
  10. `polynomial_pow_sub_one_radical_lower_bound` — **Unconditional Polynomial Non-Wieferich /
      Radical Growth & Non-Powerfulness**: for every nonconstant `A ∈ K[t]` and `n ≥ 2`,
      `(n - 1) · deg A + 1 ≤ polyRadDeg (A^n - 1)` and `2 · polyRadDeg (A^n - 1) > deg (A^n - 1)`
      (so `A^n - 1` is NEVER powerful!).
  11. `polynomial_erdos_selfridge_no_nonconstant` — **Unconditional Polynomial Erdős–Selfridge
      Theorem**: for ALL `k ≥ 2, m ≥ 2` with `(k, m) ≠ (2, 2)`, `Y^m = ∏_{i=0}^{k-1} (X + i)` has
      ZERO nonconstant polynomial solutions over any characteristic-0 field `K`.

- **PART III (3 NEW 100%-Unconditional Integer Erdős #677 Advances — Completing Exact Diophantine
  Reductions for ALL Small `k ∈ {1, 2, 3, 4, 5, 6}`):**
  12. `erdos677_cross_length_binomial_cofactor_identity` — Exact cross-length binomial-cofactor
      equation `k · C(n, k) · choose(n + k, k) = ℓ · C(m, ℓ) · choose(m + ℓ, ℓ)` with
      `C(n, k) ∣ M(0, k - 1) ≤ 4^(k - 1)` and `C(m, ℓ) ∣ M(0, ℓ - 1) ≤ 4^(ℓ - 1)`.
  13. `erdos677_k3_exact_elliptic_reduction` — Complete `k = 3` reduction: `D(n, 3) = 1`,
      `D(m, 3) = 2`, `2 ∣ n`, `¬ 2 ∣ m`, exact elliptic equation
      `(m + 1)(m + 2)(m + 3) = 2(n + 1)(n + 2)(n + 3)`, and **`10 ≤ n, 13 ≤ m`** for disjoint blocks.
  14. `erdos677_k4_exact_pell_conic_reduction` — Complete `k = 4` reduction: `D(n, 4) = 2`,
      `D(m, 4) = 6`, exact Pell-conic system `v² - 3 u² = -2` with odd `u = n² + 5n + 5`,
      `v = m² + 5m + 5`, `4u + 5 = (2n + 5)²`, `4v + 5 = (2m + 5)²`, and **`11 ≤ n, 15 ≤ m`**
      for disjoint blocks.

- **PART IV (Unified Re-Export Registry of ALL 143 Existing 100%-Unconditional Theorems across
  Paths 1–13):** Re-exports every standalone unconditional theorem from Paths 1–7 (48), all 21
  theorems from Path 10, all 29 unconditional theorems from Path 11, all 22 unconditional theorems
  from Path 12, AND all **23** new pure-Mathlib unconditional Core ATG & Erdős #677 theorems from
  Path 13 (Parts I & II; Part III's Family 385/384 transfers stay strictly separated outside this
  namespace) — **157 unconditional theorems unified in a single namespace
  `ATGBreakthroughs.Unconditional`**!
-/

namespace ATGBreakthroughs.Unconditional

open scoped BigOperators
open Polynomial MeasureTheory
open ATGBreakthroughs.Path10
open ATGBreakthroughs.Path11
open ATGBreakthroughs.Path12

/-! ============================================================================
    PART I: NEW 100% UNCONDITIONAL ATG CORE GEOMETRY & ADELIC CALCULUS
    (4-Site Placed-Tensor Cauchy–Crofton Perimeter, Diamond Width Sandwich,
     and Coprime Additivity of Adelic Radical & Ramification Defect)
============================================================================ -/

section NewUnconditionalATGGeometry

/-- Pointwise cyclic-perimeter identity for 4 real projections whose diagonal intervals
`[min a c, max a c]` and `[min b d, max b d]` overlap (e.g., whenever `t a + (1 - t) c = s b + (1 - s) d`
with `t, s ∈ [0, 1]`):
`2 · (max(a, b, c, d) - min(a, b, c, d)) = |a - b| + |b - c| + |c - d| + |d - a|`. -/
private lemma quad_proj_width_eq_half_cyclic_sum {a b c d : ℝ}
    (hoverlap : min a c ≤ max b d ∧ min b d ≤ max a c) :
    max a (max b (max c d)) + max (-a) (max (-b) (max (-c) (-d))) =
      (|a - b| + |b - c| + |c - d| + |d - a|) / 2 := by
  have h1 : ∀ x y z w : ℝ, min x z ≤ max y w → min y w ≤ max x z →
      y ≤ x → z ≤ x → w ≤ x →
      x - min x (min y (min z w)) = (|x - y| + |y - z| + |z - w| + |w - x|) / 2 := by
    intro x y z w hov1 hov2 hyx hzx hwx
    rw [abs_of_nonneg (by linarith : 0 ≤ x - y), abs_of_nonpos (by linarith : w - x ≤ 0)]
    rcases le_total y z with hyz | hzy <;>
    rcases le_total y w with hyw | hwy <;>
    rcases le_total z w with hzw | hwz
    · -- y ≤ z ≤ w ≤ x
      have hmin : min x (min y (min z w)) = y := by
        rw [min_eq_left hzw, min_eq_left hyz, min_eq_right hyx]
      rw [hmin, abs_of_nonpos (by linarith : y - z ≤ 0), abs_of_nonpos (by linarith : z - w ≤ 0)]
      ring
    · -- y ≤ w ≤ z ≤ x: contradicts `min x z ≤ max y w` unless `z = w`!
      have hminxz : min x z = z := min_eq_right hzx
      have hmaxyw : max y w = w := max_eq_right hyw
      have hzw_eq : z = w := by linarith
      have hmin : min x (min y (min z w)) = y := by
        rw [min_eq_right hwz, min_eq_left hyw, min_eq_right hyx]
      rw [hmin, hzw_eq, abs_of_nonpos (by linarith : y - w ≤ 0), sub_self, abs_zero]
      ring
    · -- y ≤ z, w ≤ y, z ≤ w => y = z = w
      have hyz_eq : y = z := by linarith
      have hzw_eq : z = w := by linarith
      subst hyz_eq; subst hzw_eq
      rw [min_self, min_self, min_eq_right hyx, sub_self, abs_zero]
      ring
    · -- w ≤ y ≤ z ≤ x: `min x z = z ≤ max y w = y` forces `y = z`!
      have hminxz : min x z = z := min_eq_right hzx
      have hmaxyw : max y w = y := max_eq_left hwy
      have hyz_eq : y = z := by linarith
      have hmin : min x (min y (min z w)) = w := by
        rw [min_eq_right hwz, min_eq_right hwy, min_eq_right hwx]
      rw [hmin, hyz_eq, sub_self, abs_zero, abs_of_nonneg (by linarith : 0 ≤ z - w)]
      ring
    · -- z ≤ y ≤ w ≤ x
      have hmin : min x (min y (min z w)) = z := by
        rw [min_eq_left hzw, min_eq_right hzy, min_eq_right hzx]
      rw [hmin, abs_of_nonneg (by linarith : 0 ≤ y - z), abs_of_nonpos (by linarith : z - w ≤ 0)]
      ring
    · -- z ≤ y and y ≤ w and w ≤ z => y = z = w
      have hyz_eq : y = z := by linarith
      have hzw_eq : z = w := by linarith
      subst hyz_eq; subst hzw_eq
      rw [min_self, min_self, min_eq_right hyx, sub_self, abs_zero]
      ring
    · -- z ≤ w ≤ y ≤ x
      have hmin : min x (min y (min z w)) = z := by
        rw [min_eq_left hzw, min_eq_right hzy, min_eq_right hzx]
      rw [hmin, abs_of_nonneg (by linarith : 0 ≤ y - z), abs_of_nonpos (by linarith : z - w ≤ 0)]
      ring
    · -- w ≤ z ≤ y ≤ x
      have hmin : min x (min y (min z w)) = w := by
        rw [min_eq_right hwz, min_eq_right hwy, min_eq_right hwx]
      rw [hmin, abs_of_nonneg (by linarith : 0 ≤ y - z), abs_of_nonneg (by linarith : 0 ≤ z - w)]
      ring
  have hneg2 : ∀ u v : ℝ, max (-u) (-v) = -min u v := fun u v => by
    rcases le_total u v with h | h
    · rw [max_eq_left (by linarith), min_eq_left h]
    · rw [max_eq_right (by linarith), min_eq_right h]
  have hneg_min : ∀ p q r s : ℝ,
      max (-p) (max (-q) (max (-r) (-s))) = -min p (min q (min r s)) := fun p q r s => by
    rw [hneg2 r s, hneg2 q (min r s), hneg2 p (min q (min r s))]
  rw [hneg_min]
  set M := max a (max b (max c d))
  have haM : a ≤ M := le_max_left _ _
  have hbM : b ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcM : c ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hdM : d ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hM_mem : M = a ∨ M = b ∨ M = c ∨ M = d := by
    rcases max_choice a (max b (max c d)) with h | h
    · exact Or.inl h
    · rcases max_choice b (max c d) with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · rcases max_choice c d with h'' | h''
        · exact Or.inr (Or.inr (Or.inl (h.trans (h'.trans h''))))
        · exact Or.inr (Or.inr (Or.inr (h.trans (h'.trans h''))))
  rcases hM_mem with hMa | hMb | hMc | hMd
  · rw [hMa]
    have := h1 a b c d hoverlap.1 hoverlap.2 (hMa ▸ hbM) (hMa ▸ hcM) (hMa ▸ hdM)
    linarith
  · rw [hMb]
    have hmin_rot : min a (min b (min c d)) = min b (min c (min d a)) := by
      simp only [min_comm, min_left_comm]
    have hov1' : min b d ≤ max c a := by simpa [max_comm] using hoverlap.2
    have hov2' : min c a ≤ max b d := by simpa [min_comm] using hoverlap.1
    have := h1 b c d a hov1' hov2' (hMb ▸ hcM) (hMb ▸ hdM) (hMb ▸ haM)
    rw [hmin_rot]; linarith
  · rw [hMc]
    have hmin_rot : min a (min b (min c d)) = min c (min d (min a b)) := by
      simp only [min_comm, min_left_comm]
    have hov1' : min c a ≤ max d b := by simpa [min_comm, max_comm] using hoverlap.1
    have hov2' : min d b ≤ max c a := by simpa [min_comm, max_comm] using hoverlap.2
    have := h1 c d a b hov1' hov2' (hMc ▸ hdM) (hMc ▸ haM) (hMc ▸ hbM)
    rw [hmin_rot]; linarith
  · rw [hMd]
    have hmin_rot : min a (min b (min c d)) = min d (min a (min b c)) := by
      simp only [min_comm, min_left_comm]
    have hov1' : min d b ≤ max a c := by simpa [min_comm] using hoverlap.2
    have hov2' : min a c ≤ max d b := by simpa [max_comm] using hoverlap.1
    have := h1 d a b c hov1' hov2' (hMd ▸ haM) (hMd ▸ hbM) (hMd ▸ hcM)
    rw [hmin_rot]; linarith

/-- **Theorem U.1 (100% Unconditional ATG — 4-Site Convex Quadrilateral Cauchy–Crofton Perimeter Theorem)**:
For **ANY** four points `A, B, C, D ∈ ℝ²` in convex order (characterized by intersecting diagonals:
`∃ t s ∈ [0, 1], t • A + (1 - t) • C = s • B + (1 - s) • D`), the ATG planar mean-width equals
EXACTLY half the cyclic perimeter:
`W({A, B, C, D}) = (1/2) · (‖A - B‖₂ + ‖B - C‖₂ + ‖C - D‖₂ + ‖D - A‖₂)`. -/
theorem meanWidth_quad_eq_half_perimeter (A B C D : ℝ × ℝ) {t s : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hdiag : t • A + (1 - t) • C = s • B + (1 - s) • D) :
    meanWidth ({A, B, C, D} : Finset (ℝ × ℝ)) (by simp) =
      (1 / 2 : ℝ) * (ptNorm (A - B) + ptNorm (B - C) + ptNorm (C - D) + ptNorm (D - A)) := by
  have hdir : ∀ θ, dirWidth ({A, B, C, D} : Finset (ℝ × ℝ)) (by simp) θ =
      (|dotDir (A - B) θ| + |dotDir (B - C) θ| + |dotDir (C - D) θ| + |dotDir (D - A) θ|) / 2 := by
    intro θ
    set a := dotDir A θ
    set b := dotDir B θ
    set c := dotDir C θ
    set d := dotDir D θ
    have hproj : t * a + (1 - t) * c = s * b + (1 - s) * d := by
      have h := congrArg (fun v => dotDir v θ) hdiag
      simpa only [dotDir_add, dotDir_smul, a, b, c, d] using h
    have hoverlap : min a c ≤ max b d ∧ min b d ≤ max a c := by
      have hac_lo : min a c ≤ t * a + (1 - t) * c := by
        have h1 : min a c ≤ a := min_le_left a c
        have h2 : min a c ≤ c := min_le_right a c
        nlinarith
      have hac_hi : t * a + (1 - t) * c ≤ max a c := by
        have h1 : a ≤ max a c := le_max_left a c
        have h2 : c ≤ max a c := le_max_right a c
        nlinarith
      have hbd_lo : min b d ≤ s * b + (1 - s) * d := by
        have h1 : min b d ≤ b := min_le_left b d
        have h2 : min b d ≤ d := min_le_right b d
        nlinarith
      have hbd_hi : s * b + (1 - s) * d ≤ max b d := by
        have h1 : b ≤ max b d := le_max_left b d
        have h2 : d ≤ max b d := le_max_right b d
        nlinarith
      exact ⟨by linarith, by linarith⟩
    have hBCD : ({B, C, D} : Finset (ℝ × ℝ)).Nonempty := by simp
    have hCD : ({C, D} : Finset (ℝ × ℝ)).Nonempty := by simp
    have hD : ({D} : Finset (ℝ × ℝ)).Nonempty := by simp
    rw [dirWidth, supportFn, supportFn,
      Finset.sup'_insert hBCD, Finset.sup'_insert hCD, Finset.sup'_insert hD, Finset.sup'_singleton,
      Finset.sup'_insert hBCD, Finset.sup'_insert hCD, Finset.sup'_insert hD, Finset.sup'_singleton]
    simp only [dotDir_add_pi, dotDir_sub]
    exact quad_proj_width_eq_half_cyclic_sum hoverlap
  unfold meanWidth
  simp_rw [hdir]
  have hint : ∀ v : ℝ × ℝ, IntervalIntegrable (fun θ => |dotDir v θ|) volume 0 (2 * Real.pi) :=
    fun v => (continuous_dotDir v).abs.intervalIntegrable 0 (2 * Real.pi)
  have hdiv : ∀ θ, (|dotDir (A - B) θ| + |dotDir (B - C) θ| + |dotDir (C - D) θ| + |dotDir (D - A) θ|) / 2 =
      (1 / 2 : ℝ) * (((|dotDir (A - B) θ| + |dotDir (B - C) θ|) + |dotDir (C - D) θ|) + |dotDir (D - A) θ|) := by
    intro θ; ring
  simp_rw [hdiv]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((hint _).add (hint _)).add (hint _)) (hint _),
    intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _),
    integral_abs_dotDir_eq_four_mul_ptNorm,
    integral_abs_dotDir_eq_four_mul_ptNorm,
    integral_abs_dotDir_eq_four_mul_ptNorm,
    integral_abs_dotDir_eq_four_mul_ptNorm]
  ring

/-- **Theorem U.2 (100% Unconditional ATG — Exact 4-Site Orthogonal Rectangle Mean-Width)**:
For all `a, b ≥ 0`, the axis-aligned rectangle `{(0,0), (a,0), (a,b), (0,b)}` has exact
ATG mean-width `a + b`. -/
theorem meanWidth_rectangle_eq_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    meanWidth ({(0, 0), (a, 0), (a, b), (0, b)} : Finset (ℝ × ℝ)) (by simp) = a + b := by
  have hdiag : (1 / 2 : ℝ) • ((0, 0) : ℝ × ℝ) + (1 - 1 / 2 : ℝ) • ((a, b) : ℝ × ℝ) =
      (1 / 2 : ℝ) • ((a, 0) : ℝ × ℝ) + (1 - 1 / 2 : ℝ) • ((0, b) : ℝ × ℝ) :=
    Prod.ext (by dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring) rfl
  rw [meanWidth_quad_eq_half_perimeter _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdiag]
  have h1 : ptNorm (((0, 0) : ℝ × ℝ) - (a, 0)) = a := by
    simp [ptNorm, Real.sqrt_sq ha]
  have h2 : ptNorm (((a, 0) : ℝ × ℝ) - (a, b)) = b := by
    simp [ptNorm, Real.sqrt_sq hb]
  have h3 : ptNorm (((a, b) : ℝ × ℝ) - (0, b)) = a := by
    simp [ptNorm, Real.sqrt_sq ha]
  have h4 : ptNorm (((0, b) : ℝ × ℝ) - (0, 0)) = b := by
    simp [ptNorm, Real.sqrt_sq hb]
  rw [h1, h2, h3, h4]; ring

/-- **Theorem U.3 (100% Unconditional ATG — Exact 4-Site Diamond Placed-Tensor Height Comparison)**:
For any positive lengths `a, b, c, d > 0`, the 4-site placed-tensor diamond
`S = {(-a, 0), (0, b), (c, 0), (0, -d)}` has exact mean-width
`W(S) = (1/2) · (√(a² + b²) + √(b² + c²) + √(c² + d²) + √(d² + a²))`
and satisfies the sharp 4-site placed-tensor height comparison:
`(√2 / 2) · (a + b + c + d) ≤ W(S) ≤ a + b + c + d`. -/
theorem four_site_diamond_placed_tensor_bounds {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    meanWidth ({(-a, 0), (0, b), (c, 0), (0, -d)} : Finset (ℝ × ℝ)) (by simp) =
        (1 / 2 : ℝ) * (Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (b ^ 2 + c ^ 2) +
          Real.sqrt (c ^ 2 + d ^ 2) + Real.sqrt (d ^ 2 + a ^ 2)) ∧
      (Real.sqrt 2 / 2) * (a + b + c + d) ≤
        meanWidth ({(-a, 0), (0, b), (c, 0), (0, -d)} : Finset (ℝ × ℝ)) (by simp) ∧
      meanWidth ({(-a, 0), (0, b), (c, 0), (0, -d)} : Finset (ℝ × ℝ)) (by simp) ≤
        a + b + c + d := by
  set t : ℝ := c / (a + c)
  set s : ℝ := d / (b + d)
  have hac_pos : 0 < a + c := by linarith
  have hbd_pos : 0 < b + d := by linarith
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hac_pos).mpr (by linarith)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hbd_pos).mpr (by linarith)
  have hdiag : t • ((-a, 0) : ℝ × ℝ) + (1 - t) • ((c, 0) : ℝ × ℝ) =
      s • ((0, b) : ℝ × ℝ) + (1 - s) • ((0, -d) : ℝ × ℝ) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero, t]
      field_simp [hac_pos.ne']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, s]
      field_simp [hbd_pos.ne']; ring
  have hW : meanWidth ({(-a, 0), (0, b), (c, 0), (0, -d)} : Finset (ℝ × ℝ)) (by simp) =
      (1 / 2 : ℝ) * (Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (b ^ 2 + c ^ 2) +
        Real.sqrt (c ^ 2 + d ^ 2) + Real.sqrt (d ^ 2 + a ^ 2)) := by
    rw [meanWidth_quad_eq_half_perimeter _ _ _ _ ht0 ht1 hs0 hs1 hdiag]
    have h1 : ptNorm (((-a, 0) : ℝ × ℝ) - (0, b)) = Real.sqrt (a ^ 2 + b ^ 2) := by
      simp [ptNorm]
    have h2 : ptNorm (((0, b) : ℝ × ℝ) - (c, 0)) = Real.sqrt (b ^ 2 + c ^ 2) := by
      simp [ptNorm, add_comm]
    have h3 : ptNorm (((c, 0) : ℝ × ℝ) - (0, -d)) = Real.sqrt (c ^ 2 + d ^ 2) := by
      simp [ptNorm]
    have h4 : ptNorm (((0, -d) : ℝ × ℝ) - (-a, 0)) = Real.sqrt (d ^ 2 + a ^ 2) := by
      simp [ptNorm, add_comm]
    rw [h1, h2, h3, h4]
  have hsq_bounds : ∀ x y : ℝ, 0 < x → 0 < y →
      (Real.sqrt 2 / 2) * (x + y) ≤ Real.sqrt (x ^ 2 + y ^ 2) ∧
        Real.sqrt (x ^ 2 + y ^ 2) ≤ x + y := by
    intro x y hx hy
    constructor
    · rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 2 / 2) * (x + y))]
      apply Real.sqrt_le_sqrt
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hdiff : ((Real.sqrt 2 / 2) * (x + y)) ^ 2 = (x + y) ^ 2 / 2 := by
        rw [mul_pow, div_pow, h2]; ring
      rw [hdiff]
      nlinarith [sq_nonneg (x - y)]
    · rw [← Real.sqrt_sq (by linarith : 0 ≤ x + y)]
      exact Real.sqrt_le_sqrt (by nlinarith)
  obtain ⟨h1l, h1u⟩ := hsq_bounds a b ha hb
  obtain ⟨h2l, h2u⟩ := hsq_bounds b c hb hc
  obtain ⟨h3l, h3u⟩ := hsq_bounds c d hc hd
  obtain ⟨h4l, h4u⟩ := hsq_bounds d a hd ha
  refine ⟨hW, ?_, ?_⟩ <;> rw [hW] <;> linarith

/-- **Theorem U.4 (100% Unconditional ATG — Exact Coprime Additivity of `log (radical n)`)**:
For any coprime positive naturals `m, n > 0`,
`Real.log (radical (m * n)) = Real.log (radical m) + Real.log (radical n)`. -/
theorem log_radical_mul_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℝ) = Real.log (radical m : ℝ) + Real.log (radical n : ℝ) := by
  have hrad_mul : radical (m * n) = radical m * radical n := by
    unfold radical
    rw [Nat.primeFactors_mul hm.ne' hn.ne',
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
  have hrm : (0 : ℝ) < (radical m : ℝ) := by exact_mod_cast radical_pos m
  have hrn : (0 : ℝ) < (radical n : ℝ) := by exact_mod_cast radical_pos n
  rw [hrad_mul, Nat.cast_mul, Real.log_mul hrm.ne' hrn.ne']

/-- **Theorem U.5 (100% Unconditional ATG — Exact Coprime Additivity of Adelic Ramification Defect)**:
For any coprime positive naturals `m, n > 0`, the adelic ramification defect
`ram(k) := ∑ p ∈ k.primeFactors, (k.factorization p - 1) * log p` is EXACTLY additive:
`ram(m * n) = ram(m) + ram(n)`. -/
theorem ramificationDefect_mul_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (∑ p ∈ (m * n).primeFactors, (((m * n).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) =
      (∑ p ∈ m.primeFactors, ((m.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ n.primeFactors, ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
  have hmn := log_eq_log_radical_add_ramification (Nat.mul_pos hm hn)
  have hm_eq := log_eq_log_radical_add_ramification hm
  have hn_eq := log_eq_log_radical_add_ramification hn
  have hrad := log_radical_mul_coprime hm hn hcop
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_mul : Real.log ((m * n : ℕ) : ℝ) = Real.log (m : ℝ) + Real.log (n : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hmR.ne' hnR.ne']
  linarith

end NewUnconditionalATGGeometry

/-! ============================================================================
    PART II: NEW 100% UNCONDITIONAL FUNCTION-FIELD ATG BREAKTHROUGHS
    (Polynomial Dynamical Zsigmondy with ZERO Exceptions, Effective Polynomial
     Thue & S-Unit Theorems, Polynomial Non-Wieferich / Non-Powerfulness of
     `A^n - 1`, and Polynomial Erdős–Selfridge — ALL directly powered by
     `Path10.mason_stothers` and `Path10.poly_ATG_theoremB`!)
============================================================================ -/

section NewUnconditionalPolyATG

/-- Helper: `polyRadDeg` is invariant under every injective field homomorphism `φ : K →+* L`
between characteristic-0 fields. -/
private lemma polyRadDeg_map_eq {K L : Type*} [Field K] [DecidableEq K] [CharZero K]
    [Field L] [DecidableEq L] [CharZero L] (φ : K →+* L) (P : Polynomial K) :
    polyRadDeg (P.map φ) = polyRadDeg P := by
  by_cases hP : P = 0
  · subst hP; simp [polyRadDeg]
  have hφ_inj : Function.Injective φ := φ.injective
  have hPmap_ne : P.map φ ≠ 0 := fun h0 => hP (Polynomial.map_injective φ hφ_inj (by simpa using h0))
  set G := EuclideanDomain.gcd P P.derivative
  set G_L := EuclideanDomain.gcd (P.map φ) (P.map φ).derivative
  have hG_ne : G ≠ 0 := Path10.gcd_deriv_ne_zero hP
  have hGmap_ne : G.map φ ≠ 0 := fun h0 => hG_ne (Polynomial.map_injective φ hφ_inj (by simpa using h0))
  have hGL_ne : G_L ≠ 0 := Path10.gcd_deriv_ne_zero hPmap_ne
  have hG_dvd_GL : G.map φ ∣ G_L := by
    refine EuclideanDomain.dvd_gcd ?_ ?_
    · exact Polynomial.map_dvd φ (EuclideanDomain.gcd_dvd_left P P.derivative)
    · rw [Polynomial.derivative_map]
      exact Polynomial.map_dvd φ (EuclideanDomain.gcd_dvd_right P P.derivative)
  have hGL_dvd_G : G_L ∣ G.map φ := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab P P.derivative
    have hmap := congrArg (Polynomial.map φ) hbez
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map] at hmap
    rw [hmap]
    exact dvd_add
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left (P.map φ) (P.map φ).derivative) _)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right (P.map φ) (P.map φ).derivative) _)
  have hdeg_eq : G_L.natDegree = G.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hG_dvd_GL hGL_ne
    have h2 := Polynomial.natDegree_le_of_dvd hGL_dvd_G hGmap_ne
    rw [Polynomial.natDegree_map_eq_of_injective hφ_inj] at h1 h2
    omega
  unfold polyRadDeg
  rw [Polynomial.natDegree_map_eq_of_injective hφ_inj, hdeg_eq]

/-- Helper: in any `CharZero` field, a `Squarefree` polynomial is `Separable` (`IsCoprime f f'`). -/
private lemma separable_of_squarefree_charZero {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {f : Polynomial K} (hsqf : Squarefree f) : f.Separable := by
  have hf_ne : f ≠ 0 := hsqf.ne_zero
  set G := EuclideanDomain.gcd f f.derivative
  have hG_ne : G ≠ 0 := Path10.gcd_deriv_ne_zero hf_ne
  have hG_unit : IsUnit G := by
    by_contra hnu
    obtain ⟨q, hq_irr, hq_dvd_G⟩ := WfDvdMonoid.exists_irreducible_factor hnu hG_ne
    have hq_f : q ∣ f := dvd_trans hq_dvd_G (EuclideanDomain.gcd_dvd_left f f.derivative)
    have hq_f' : q ∣ f.derivative := dvd_trans hq_dvd_G (EuclideanDomain.gcd_dvd_right f f.derivative)
    rcases hq_f with ⟨h, hh⟩
    rw [hh, Polynomial.derivative_mul] at hq_f'
    have hq_q'h : q ∣ q.derivative * h := (dvd_add_left (dvd_mul_right q h.derivative)).mp hq_f'
    have hq_deg : 1 ≤ q.natDegree := by
      by_contra hlt
      have h0 : q.natDegree = 0 := by omega
      apply hq_irr.not_isUnit
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc => hq_irr.ne_zero (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero])))
    have hq'_ne : q.derivative ≠ 0 := by
      intro h0
      have hcast : ((q.natDegree - 1 : ℕ) : K) + 1 = (q.natDegree : K) := by
        exact_mod_cast Nat.sub_add_cancel hq_deg
      have hcoeff : q.derivative.coeff (q.natDegree - 1) = (q.natDegree : K) * q.leadingCoeff := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hq_deg, Polynomial.leadingCoeff, hcast]
        ring
      rw [h0, Polynomial.coeff_zero] at hcoeff
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (Polynomial.leadingCoeff_ne_zero.mpr hq_irr.ne_zero) hcoeff.symm
    have hq_not_q' : ¬ q ∣ q.derivative := by
      intro hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hq'_ne
      have hlt := Polynomial.natDegree_derivative_lt (by omega : q.natDegree ≠ 0)
      omega
    have hq_h : q ∣ h := (hq_irr.prime.dvd_or_dvd hq_q'h).resolve_left hq_not_q'
    rcases hq_h with ⟨w, hw⟩
    have hq2 : q * q ∣ f := ⟨w, by rw [hh, hw]; ring⟩
    exact hq_irr.not_isUnit (hsqf q hq2)
  rcases hG_unit.exists_left_inv with ⟨u, hu⟩
  refine ⟨u * EuclideanDomain.gcdA f f.derivative, u * EuclideanDomain.gcdB f f.derivative, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab f f.derivative
  calc
    u * EuclideanDomain.gcdA f f.derivative * f + u * EuclideanDomain.gcdB f f.derivative * f.derivative
        = u * (f * EuclideanDomain.gcdA f f.derivative + f.derivative * EuclideanDomain.gcdB f f.derivative) := by ring
    _ = u * G := by rw [← hbez]
    _ = 1 := hu

/-- Helper: if `Q.eval 0 ≠ 0`, then `IsCoprime (Q.comp A) A`. -/
private lemma isCoprime_comp_self_of_eval_zero_ne {K : Type*} [Field K]
    {Q A : Polynomial K} (hQ0 : Q.eval 0 ≠ 0) : IsCoprime (Q.comp A) A := by
  have hmod : ∃ R : Polynomial K, Q = X * R + C (Q.eval 0) := by
    have hdvd : X - C (0 : K) ∣ Q - C (Q.eval 0) := Polynomial.dvd_iff_isRoot.mpr (by simp)
    rw [map_zero, sub_zero] at hdvd
    rcases hdvd with ⟨R, hR⟩
    exact ⟨R, by linear_combination hR⟩
  rcases hmod with ⟨R, hR⟩
  have hcomp : Q.comp A = A * R.comp A + C (Q.eval 0) := by
    conv_lhs => rw [hR]
    simp [Polynomial.add_comp, Polynomial.mul_comp]
  refine ⟨C (Q.eval 0)⁻¹, -(C (Q.eval 0)⁻¹ * R.comp A), ?_⟩
  rw [hcomp]
  calc
    C (Q.eval 0)⁻¹ * (A * R.comp A + C (Q.eval 0)) + -(C (Q.eval 0)⁻¹ * R.comp A) * A
        = C ((Q.eval 0)⁻¹ * Q.eval 0) := by rw [map_mul]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hQ0, map_one]

/-- Helper: `iterPoly` composition identity `(iterPoly f (r + j)) = (iterPoly f r).comp (iterPoly f j)`. -/
private lemma iterPoly_add_eq_comp (f : Polynomial ℤ) (r j : ℕ) :
    Path4.iterPoly f (r + j) = (Path4.iterPoly f r).comp (Path4.iterPoly f j) := by
  induction r with
  | zero => simp [Path4.iterPoly]
  | succ r ih =>
    rw [Nat.succ_add, Path4.iterPoly, Path4.iterPoly, ih, Polynomial.comp_assoc]

/-- **Theorem U.6 (100% Unconditional ATG Breakthrough — Polynomial Dynamical Zsigmondy Theorem
with ZERO Exceptions over `ℚ[t]`)**:
For **EVERY** polynomial `f ∈ ℤ[X]` of degree `d ≥ 2` with `f(0) ≠ 0`, `f^{∘2}(0) ≠ 0`, and
`f^{∘3}(0) ≠ 0`, **EVERY** nonconstant polynomial `P ∈ ℚ[t]` (`1 ≤ P.natDegree`), and
**EVERY** iterate `n ≥ 1`, the polynomial iterate `a_n := (iterPoly f n).map (ℤ→ℚ) ∘ P ∈ ℚ[t]`
admits a **primitive irreducible polynomial divisor** `q ∈ ℚ[t]`:
`Irreducible q ∧ q ∣ a_n ∧ ∀ j < n, ¬ q ∣ a_j`!

Powered directly by `Path4.exists_sqfree_kernel_iter3` (`deg rad(f^{∘3}) ≥ d²`) and
100% unconditional `Path10.poly_ATG_theoremB` over `ℂ` — achieving cutoff **`N₀ = 0`**! -/
theorem poly_dynamical_zsigmondy_unconditional {f : Polynomial ℤ} (hd : 2 ≤ f.natDegree)
    (h0_1 : f.eval 0 ≠ 0) (h0_2 : (f.comp f).eval 0 ≠ 0)
    (h0_3 : (f.comp (f.comp f)).eval 0 ≠ 0)
    {P : Polynomial ℚ} (hP_deg : 1 ≤ P.natDegree) {n : ℕ} (hn : 1 ≤ n) :
    let a : ℕ → Polynomial ℚ := fun j => ((Path4.iterPoly f j).map (Int.castRingHom ℚ)).comp P
    ∃ q : Polynomial ℚ, Irreducible q ∧ q ∣ a n ∧ ∀ j < n, ¬ q ∣ a j := by
  intro a
  set d := f.natDegree
  set fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hfQ_deg : fQ.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hP_ne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hiter_deg : ∀ j : ℕ, ((Path4.iterPoly f j).map (Int.castRingHom ℚ)).natDegree = d ^ j := by
    intro j
    induction j with
    | zero => simp [Path4.iterPoly]
    | succ j ih =>
      simp only [Path4.iterPoly, Polynomial.map_comp]
      rw [Polynomial.natDegree_comp, ih, hfQ_deg, pow_succ']
  have ha_deg : ∀ j : ℕ, (a j).natDegree = d ^ j * P.natDegree := by
    intro j
    dsimp only [a]
    rw [Polynomial.natDegree_comp, hiter_deg j]
  have ha_ne : ∀ j : ℕ, a j ≠ 0 := by
    intro j h0
    have h1 := ha_deg j
    rw [h0, Polynomial.natDegree_zero] at h1
    have hpos : 0 < d ^ j * P.natDegree := Nat.mul_pos (pow_pos (by omega) j) (by omega)
    omega
  have ha_nonunit : ∀ j : ℕ, ¬ IsUnit (a j) := by
    intro j hu
    have h0 : (a j).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [ha_deg j] at h0
    have hpos : 0 < d ^ j * P.natDegree := Nat.mul_pos (pow_pos (by omega) j) (by omega)
    omega
  -- Evaluate `(iterPoly f r).map (ℤ→ℚ)` at `0` for `r = 1, 2, 3`
  have heval0_map : ∀ g : Polynomial ℤ, g.eval 0 ≠ 0 →
      (g.map (Int.castRingHom ℚ)).eval 0 ≠ 0 := by
    intro g hg
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero]
    exact Int.cast_ne_zero.mpr hg
  have hiter1_0 : ((Path4.iterPoly f 1).map (Int.castRingHom ℚ)).eval 0 ≠ 0 := by
    have : Path4.iterPoly f 1 = f := by simp [Path4.iterPoly]
    rw [this]; exact heval0_map f h0_1
  have hiter2_0 : ((Path4.iterPoly f 2).map (Int.castRingHom ℚ)).eval 0 ≠ 0 := by
    have : Path4.iterPoly f 2 = f.comp f := by simp [Path4.iterPoly]
    rw [this]; exact heval0_map _ h0_2
  have hiter3_0 : ((Path4.iterPoly f 3).map (Int.castRingHom ℚ)).eval 0 ≠ 0 := by
    have : Path4.iterPoly f 3 = f.comp (f.comp f) := by simp [Path4.iterPoly]
    rw [this]; exact heval0_map _ h0_3
  have hcop_gap : ∀ j r : ℕ, r = 1 ∨ r = 2 ∨ r = 3 → IsCoprime (a (r + j)) (a j) := by
    intro j r hr
    have hcomp : a (r + j) = ((Path4.iterPoly f r).map (Int.castRingHom ℚ)).comp (a j) := by
      dsimp only [a]
      rw [iterPoly_add_eq_comp f r j, Polynomial.map_comp, Polynomial.comp_assoc]
    rw [hcomp]
    apply isCoprime_comp_self_of_eval_zero_ne
    rcases hr with rfl | rfl | rfl
    · exact hiter1_0
    · exact hiter2_0
    · exact hiter3_0
  -- Case 1: `n ≤ 3` — `a n` is coprime to EVERY `a j` (`j < n`), so ANY irreducible factor works!
  by_cases hn3 : n ≤ 3
  · obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor (ha_nonunit n) (ha_ne n)
    refine ⟨q, hq_irr, hq_dvd, fun j hj hqj => ?_⟩
    have hcop_nj : IsCoprime (a n) (a j) := by
      have heq : (n - j) + j = n := Nat.sub_add_cancel (by omega)
      rw [← heq]
      exact hcop_gap j (n - j) (by omega)
    exact hq_irr.not_isUnit (hcop_nj.isUnit_of_dvd' hq_dvd hqj)
  -- Case 2: `4 ≤ n` — apply `Path4.exists_sqfree_kernel_iter3` + `Path10.poly_ATG_theoremB` over `ℂ`!
  have hn4 : 4 ≤ n := by omega
  obtain ⟨L, G₃, H₃, hL_pos, hGH, hG₃_sqf, hG₃_deg, _⟩ :=
    Path4.exists_sqfree_kernel_iter3 hd h0_1 h0_2
  set u : Polynomial ℚ := a (n - 3)
  have hu_deg : u.natDegree = d ^ (n - 3) * P.natDegree := ha_deg (n - 3)
  have hu_deg_pos : 1 ≤ u.natDegree := by
    rw [hu_deg]; exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hu_ne : u ≠ 0 := ha_ne (n - 3)
  -- Lower bound `(d² - 1) * d^{n - 3} * deg P + 1 ≤ polyRadDeg (a n)` via `poly_ATG_theoremB` over `ℂ`!
  have hrad_lb : (d ^ 2 - 1) * u.natDegree + 1 ≤ polyRadDeg (a n) := by
    let φ : ℚ →+* ℂ := Rat.castHom ℂ
    set G₃Q : Polynomial ℚ := G₃.map (Int.castRingHom ℚ)
    set H₃Q : Polynomial ℚ := H₃.map (Int.castRingHom ℚ)
    have hG₃Q_deg : G₃Q.natDegree = G₃.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective G₃
    have hG₃Q_sep : G₃Q.Separable := separable_of_squarefree_charZero hG₃_sqf
    set G₃C : Polynomial ℂ := G₃Q.map φ
    have hG₃C_sep : G₃C.Separable := hG₃Q_sep.map
    have hG₃C_deg : G₃C.natDegree = G₃.natDegree := by
      dsimp only [G₃C]; rw [Polynomial.natDegree_map_eq_of_injective φ.injective, hG₃Q_deg]
    set D := G₃.natDegree
    have hG₃_deg' : d ^ 2 ≤ D := hG₃_deg
    have hD_ge4 : 4 ≤ D := by
      have : 4 ≤ d ^ 2 := by nlinarith
      omega
    have hG₃C_ne : G₃C ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hG₃C_deg; omega
    have hsplit_G₃C : G₃C.Splits := IsAlgClosed.splits G₃C
    have hroots_card : G₃C.roots.card = D := by
      rw [hsplit_G₃C.natDegree_eq_card_roots.symm, hG₃C_deg]
    have hroots_nodup : G₃C.roots.Nodup := Polynomial.nodup_roots hG₃C_sep
    let e_fin : Fin D ≃ Fin G₃C.roots.toFinset.card :=
      finCongr (by rw [Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card])
    let α : Fin D → ℂ := fun i => (G₃C.roots.toFinset.equivFin.symm (e_fin i)).val
    have hα_inj : Function.Injective α := fun i₁ i₂ h =>
      e_fin.injective (G₃C.roots.toFinset.equivFin.symm.injective (Subtype.ext h))
    have hG₃C_fac : G₃C = C G₃C.leadingCoeff * ∏ i : Fin D, (X - C (α i)) := by
      have h1 := hsplit_G₃C.eq_prod_roots
      have hprod_eq : (G₃C.roots.map (fun a => X - C a)).prod = ∏ i : Fin D, (X - C (α i)) := by
        have hfin : (G₃C.roots.map (fun a => X - C a)).prod = ∏ a ∈ G₃C.roots.toFinset, (X - C a) := by
          rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hroots_nodup]
        rw [hfin, ← Finset.prod_coe_sort G₃C.roots.toFinset (fun a => X - C a)]
        symm
        exact Fintype.prod_equiv (e_fin.trans G₃C.roots.toFinset.equivFin.symm) _ _ (fun _ => rfl)
      rw [← hprod_eq]; exact h1
    set uC : Polynomial ℂ := u.map φ
    have huC_deg : uC.natDegree = u.natDegree := Polynomial.natDegree_map_eq_of_injective φ.injective u
    have huC_ne : uC ≠ 0 := fun h0 =>
      hu_ne (Polynomial.map_injective φ φ.injective (by rw [Polynomial.map_zero]; exact h0))
    have hP_ne_i : ∀ i : Fin D, uC - C (α i) * (1 : Polynomial ℂ) ≠ 0 := by
      intro i h0
      have hdeg := congrArg Polynomial.natDegree (sub_eq_zero.mp h0)
      rw [mul_one, Polynomial.natDegree_C, huC_deg] at hdeg
      omega
    have hATG_B := Path10.poly_ATG_theoremB (by omega : 2 ≤ D) α hα_inj huC_ne one_ne_zero
      isCoprime_one_right (by rw [huC_deg]; simp; omega) hP_ne_i
    rw [Polynomial.natDegree_one, huC_deg, max_eq_left (Nat.zero_le _), one_mul] at hATG_B
    have hcomp_eq : G₃C.comp uC = C G₃C.leadingCoeff * ∏ i : Fin D, (uC - C (α i) * 1) := by
      conv_lhs => rw [hG₃C_fac]
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
      congr 1
      refine Finset.prod_congr rfl fun i _ => by simp
    have hrad_comp : polyRadDeg (G₃C.comp uC) = polyRadDeg (∏ i : Fin D, (uC - C (α i) * 1)) := by
      rw [hcomp_eq]
      have hlc_ne : G₃C.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG₃C_ne
      have hprod_ne : ∏ i : Fin D, (uC - C (α i) * 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hP_ne_i i
      have hcop_lc : IsCoprime (C G₃C.leadingCoeff) (∏ i : Fin D, (uC - C (α i) * 1)) :=
        ⟨C G₃C.leadingCoeff⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one, zero_mul, add_zero]⟩
      rw [polyRadDeg_mul_of_isCoprime hcop_lc (Polynomial.C_ne_zero.mpr hlc_ne) hprod_ne]
      have hC0 : polyRadDeg (C G₃C.leadingCoeff) = 0 := by
        have := polyRadDeg_le_natDegree (C G₃C.leadingCoeff)
        rw [Polynomial.natDegree_C] at this; omega
      omega
    -- `G₃C.comp uC ∣ (a n).map φ`
    have hdvd_an : G₃C.comp uC ∣ (a n).map φ := by
      have hGHQ : C (L : ℚ) * (Path4.iterPoly f 3).map (Int.castRingHom ℚ) = G₃Q * H₃Q := by
        have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hGH
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C] at h
        simpa [G₃Q, H₃Q] using h
      have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hG₃Q_dvd : G₃Q ∣ (Path4.iterPoly f 3).map (Int.castRingHom ℚ) := by
        refine ⟨C (L : ℚ)⁻¹ * H₃Q, ?_⟩
        calc
          (Path4.iterPoly f 3).map (Int.castRingHom ℚ)
              = C (L : ℚ)⁻¹ * (C (L : ℚ) * (Path4.iterPoly f 3).map (Int.castRingHom ℚ)) := by
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hL_ne, map_one, one_mul]
          _ = C (L : ℚ)⁻¹ * (G₃Q * H₃Q) := by rw [hGHQ]
          _ = G₃Q * (C (L : ℚ)⁻¹ * H₃Q) := by ring
      have han_eq : a n = ((Path4.iterPoly f 3).map (Int.castRingHom ℚ)).comp u := by
        dsimp only [a, u]
        have h3 : 3 + (n - 3) = n := by omega
        conv_lhs => rw [← h3, iterPoly_add_eq_comp f 3 (n - 3)]
        rw [Polynomial.map_comp, Polynomial.comp_assoc]
      rcases hG₃Q_dvd with ⟨W, hW⟩
      refine ⟨(W.comp u).map φ, ?_⟩
      rw [han_eq, hW, Polynomial.mul_comp, Polynomial.map_mul, Polynomial.map_comp]
    have hanC_ne : (a n).map φ ≠ 0 :=
      fun h0 => ha_ne n (Polynomial.map_injective φ φ.injective (by simpa using h0))
    have hle1 : polyRadDeg (G₃C.comp uC) ≤ polyRadDeg ((a n).map φ) :=
      Path10.polyRadDeg_le_of_dvd hdvd_an hanC_ne
    rw [polyRadDeg_map_eq φ (a n)] at hle1
    have hd2_le : (d ^ 2 - 1) * u.natDegree ≤ (D - 1) * u.natDegree :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  -- Now prove by contradiction that `a n` has a primitive irreducible factor!
  by_contra hnoprim
  push Not at hnoprim
  set M : Polynomial ℚ := ∏ j ∈ Finset.range (n - 3), a j
  have hM_ne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ha_ne j
  have hrad_dvd_M : Path10.radPoly (a n) ∣ M := by
    have h1 := Path10.pow_dvd_of_squarefree_of_irreducible_pow_dvd
      (Path10.radPoly (a n)).natDegree (Path10.radPoly (a n)) M 1 le_rfl
      (Path10.radPoly_ne_zero (ha_ne n)) hM_ne (Path10.squarefree_radPoly (ha_ne n)) ?_
    · simpa using h1
    · intro q hq_irr hq_rad
      rw [pow_one]
      have hq_an : q ∣ a n := (Path10.irreducible_dvd_radPoly_iff (ha_ne n) hq_irr).1.mp hq_rad
      obtain ⟨j, hj_lt, hq_aj⟩ := hnoprim q hq_irr hq_an
      have hj_lt_sub : j < n - 3 := by
        by_contra hge
        have hcop_nj : IsCoprime (a n) (a j) := by
          have heq : (n - j) + j = n := Nat.sub_add_cancel (by omega)
          rw [← heq]
          exact hcop_gap j (n - j) (by omega)
        exact hq_irr.not_isUnit (hcop_nj.isUnit_of_dvd' hq_an hq_aj)
      exact dvd_trans hq_aj (Finset.dvd_prod_of_mem a (Finset.mem_range.mpr hj_lt_sub))
  have hrad_deg_eq : (Path10.radPoly (a n)).natDegree = polyRadDeg (a n) := by
    have hmul := Path10.radPoly_mul_gcd' (ha_ne n)
    have hdeg := Polynomial.natDegree_mul (Path10.radPoly_ne_zero (ha_ne n))
      (Path10.gcd_deriv_ne_zero (ha_ne n))
    rw [hmul] at hdeg
    unfold polyRadDeg; omega
  have hM_deg : M.natDegree = ∑ j ∈ Finset.range (n - 3), d ^ j * P.natDegree := by
    dsimp only [M]
    rw [Polynomial.natDegree_prod _ _ (fun j _ => ha_ne j)]
    exact Finset.sum_congr rfl fun j _ => ha_deg j
  have hgeom : (d - 1) * (∑ j ∈ Finset.range (n - 3), d ^ j) + 1 = d ^ (n - 3) := by
    induction (n - 3) with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      have hd_step : d ^ m * d = (d - 1) * d ^ m + d ^ m := by
        have hds : (d - 1) + 1 = d := by omega
        calc
          d ^ m * d = d ^ m * ((d - 1) + 1) := by rw [hds]
          _ = (d - 1) * d ^ m + d ^ m := by ring
      omega
  have hsum_le : ∑ j ∈ Finset.range (n - 3), d ^ j * P.natDegree ≤ d ^ (n - 3) * P.natDegree := by
    rw [← Finset.sum_mul]
    apply Nat.mul_le_mul_right
    have hle1 : ∑ j ∈ Finset.range (n - 3), d ^ j ≤ (d - 1) * ∑ j ∈ Finset.range (n - 3), d ^ j :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hrad_le_M : polyRadDeg (a n) ≤ M.natDegree := by
    rw [← hrad_deg_eq]; exact Polynomial.natDegree_le_of_dvd hrad_dvd_M hM_ne
  have hrad_le_u : polyRadDeg (a n) ≤ u.natDegree := by
    rw [hu_deg]; exact le_trans (hM_deg ▸ hrad_le_M) hsum_le
  have hd2_ge4 : 4 ≤ d ^ 2 := by nlinarith
  have hd2_ge3 : 3 ≤ d ^ 2 - 1 := by omega
  have h3u : 3 * u.natDegree + 1 ≤ polyRadDeg (a n) := by
    have := Nat.mul_le_mul_right u.natDegree hd2_ge3
    omega
  omega

/-- **Theorem U.7 (100% Unconditional ATG — Effective Polynomial Thue Theorem)**:
Over **ANY** field `K` of characteristic `0` (**ZERO ATG assumptions!**), for any `d ≥ 3`
pairwise distinct roots `α : Fin d → K` and ANY nonzero `M ∈ K[t]`, every coprime solution
`(A, B) ∈ K[t]²` (with `A ≠ 0, B ≠ 0`, `1 ≤ max A.natDegree B.natDegree`) to the Thue equation
`∏ i : Fin d, (A - C (α i) * B) = M` satisfies the sharp effective degree bound:
`(d - 2) · max A.natDegree B.natDegree + 1 ≤ polyRadDeg M ≤ M.natDegree`! -/
theorem polynomial_thue_effective_bound {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {d : ℕ} (hd : 3 ≤ d) (α : Fin d → K) (hα : Function.Injective α)
    {A B M : Polynomial K} (hA : A ≠ 0) (hB : B ≠ 0) (hM : M ≠ 0)
    (hcop : IsCoprime A B) (hnonconst : 1 ≤ max A.natDegree B.natDegree)
    (heq : ∏ i : Fin d, (A - C (α i) * B) = M) :
    (d - 2) * max A.natDegree B.natDegree + 1 ≤ polyRadDeg M ∧
      (d - 2) * max A.natDegree B.natDegree + 1 ≤ M.natDegree := by
  have hP_ne : ∀ i : Fin d, A - C (α i) * B ≠ 0 := fun i h0 =>
    hM (by rw [← heq]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hB_thm := Path10.poly_ATG_theoremB (by omega : 2 ≤ d) α hα hA hB hcop hnonconst hP_ne
  rw [heq] at hB_thm
  have hcop_BM : IsCoprime B M := by
    rw [← heq]
    refine IsCoprime.prod_right fun i _ => ?_
    have : IsCoprime B (A + (-C (α i)) * B) := by
      simpa [add_comm, mul_comm] using hcop.symm.add_mul_left_right (-C (α i))
    simpa [sub_eq_add_neg] using this
  rw [Path10.polyRadDeg_mul_of_isCoprime hcop_BM hB hM] at hB_thm
  have hradB : polyRadDeg B ≤ max A.natDegree B.natDegree :=
    le_trans (Path10.polyRadDeg_le_natDegree B) (le_max_right _ _)
  have hmain : (d - 2) * max A.natDegree B.natDegree + 1 ≤ polyRadDeg M := by
    have hd1 : (d - 1) * max A.natDegree B.natDegree =
        (d - 2) * max A.natDegree B.natDegree + max A.natDegree B.natDegree := by
      have : d - 1 = (d - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    omega
  exact ⟨hmain, le_trans hmain (Path10.polyRadDeg_le_natDegree M)⟩

/-- **Corollary U.8 (100% Unconditional ATG — Constant Polynomial Thue Impossibility, NO Coprimality!)**:
Over **ANY** field `K` of characteristic `0`, for any `d ≥ 3` pairwise distinct `α : Fin d → K`
and any nonzero constant `c ∈ K^\times`, EVERY solution `(A, B) ∈ K[t]²` to
`∏ i : Fin d, (A - C (α i) * B) = C c` MUST be constant (`A.natDegree = 0 ∧ B.natDegree = 0`)! -/
theorem polynomial_thue_constant_no_nonconstant {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {d : ℕ} (hd : 3 ≤ d) (α : Fin d → K) (hα : Function.Injective α)
    {c : K} (hc : c ≠ 0) {A B : Polynomial K}
    (heq : ∏ i : Fin d, (A - C (α i) * B) = C c) :
    A.natDegree = 0 ∧ B.natDegree = 0 := by
  have hCc_ne : (C c : Polynomial K) ≠ 0 := Polynomial.C_ne_zero.mpr hc
  by_cases hA0 : A = 0
  · subst hA0
    have hprod_eq : ∏ i : Fin d, ((0 : Polynomial K) - C (α i) * B) =
        C (∏ i : Fin d, (-α i)) * B ^ d := by
      simp only [zero_sub]
      calc
        ∏ i : Fin d, -(C (α i) * B) = ∏ i : Fin d, (C (-α i) * B) := by
          refine Finset.prod_congr rfl fun i _ => by rw [map_neg]; ring
        _ = (∏ i : Fin d, C (-α i)) * ∏ _i : Fin d, B := Finset.prod_mul_distrib
        _ = C (∏ i : Fin d, (-α i)) * B ^ d := by rw [← map_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq] at heq
    have hB_ne : B ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega), mul_zero] at heq; exact hCc_ne heq.symm
    have hc_ne : C (∏ i : Fin d, (-α i)) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at heq; exact hCc_ne heq.symm
    have hdeg := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_mul hc_ne (pow_ne_zero d hB_ne), Polynomial.natDegree_C,
      Polynomial.natDegree_C, Polynomial.natDegree_pow, zero_add] at hdeg
    exact ⟨Polynomial.natDegree_zero, by nlinarith⟩
  by_cases hB0 : B = 0
  · subst hB0
    have hprod_eq : ∏ i : Fin d, (A - C (α i) * (0 : Polynomial K)) = A ^ d := by
      simp [Finset.prod_const]
    rw [hprod_eq] at heq
    have hdeg := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_C] at hdeg
    exact ⟨by nlinarith, Polynomial.natDegree_zero⟩
  -- Factor out `G = gcd A B`: since `G^d ∣ C c`, `G` is a unit, so `IsCoprime A B`!
  set G := EuclideanDomain.gcd A B
  have hG_dvd_A : G ∣ A := EuclideanDomain.gcd_dvd_left A B
  have hG_dvd_B : G ∣ B := EuclideanDomain.gcd_dvd_right A B
  have hGd_dvd : G ^ d ∣ C c := by
    rw [← heq]
    have : G ^ d = ∏ _i : Fin d, G := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [this]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => dvd_sub hG_dvd_A (dvd_mul_of_dvd_right hG_dvd_B _)
  have hG_unit : IsUnit G := by
    have hC_unit : IsUnit (C c : Polynomial K) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    exact isUnit_of_dvd_unit (dvd_pow_self G (by omega)) (isUnit_of_dvd_unit hGd_dvd hC_unit)
  have hcop : IsCoprime A B := by
    rcases hG_unit.exists_left_inv with ⟨u, hu⟩
    refine ⟨u * EuclideanDomain.gcdA A B, u * EuclideanDomain.gcdB A B, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
    calc
      u * EuclideanDomain.gcdA A B * A + u * EuclideanDomain.gcdB A B * B
          = u * (A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B) := by ring
      _ = u * G := by rw [← hbez]
      _ = 1 := hu
  by_contra hnot
  have hnonconst : 1 ≤ max A.natDegree B.natDegree := by
    by_contra hlt; exact hnot ⟨by omega, by omega⟩
  have ⟨_, hdeg_le⟩ := polynomial_thue_effective_bound hd α hα hA0 hB0 hCc_ne hcop hnonconst heq
  rw [Polynomial.natDegree_C] at hdeg_le
  omega

/-- **Theorem U.9 (100% Unconditional ATG — Effective Polynomial `S`-Unit Theorem)**:
Over **ANY** field `K` of characteristic `0` (**ZERO ATG assumptions!**), for ANY nonzero place
polynomial `S ∈ K[t]` and ANY coprime nonzero `A, B, C ∈ K[t]` solving `A + B = C` whose
prime factors all divide `S` (`radPoly (A * B * C) ∣ S`),
`max (max A.natDegree B.natDegree) C.natDegree + 1 ≤ polyRadDeg S ≤ S.natDegree`
whenever `1 ≤ max (max A.natDegree B.natDegree) C.natDegree`. -/
theorem polynomial_sUnit_effective_bound {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {A B C S : Polynomial K} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hS : S ≠ 0)
    (hadd : A + B = C) (hcop : IsCoprime A B)
    (hnonconst : 1 ≤ max (max A.natDegree B.natDegree) C.natDegree)
    (hsupp : Path10.radPoly (A * B * C) ∣ S) :
    max (max A.natDegree B.natDegree) C.natDegree + 1 ≤ polyRadDeg S ∧
      max (max A.natDegree B.natDegree) C.natDegree + 1 ≤ S.natDegree := by
  have hms := Path10.mason_stothers hA hB hC hadd hcop hnonconst
  have hABC_ne : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have hrad_self : polyRadDeg (Path10.radPoly (A * B * C)) = polyRadDeg (A * B * C) := by
    have hsqf := Path10.squarefree_radPoly hABC_ne
    have hsep := separable_of_squarefree_charZero hsqf
    have hG_unit : IsUnit (EuclideanDomain.gcd (Path10.radPoly (A * B * C))
        (Path10.radPoly (A * B * C)).derivative) := by
      rcases hsep with ⟨u, v, huv⟩
      exact isUnit_of_dvd_one (huv ▸ dvd_add
        (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) u)
        (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) v))
    have hG0 : (EuclideanDomain.gcd (Path10.radPoly (A * B * C))
        (Path10.radPoly (A * B * C)).derivative).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hG_unit
    have hmul := Path10.radPoly_mul_gcd' hABC_ne
    have hdeg := Polynomial.natDegree_mul (Path10.radPoly_ne_zero hABC_ne)
      (Path10.gcd_deriv_ne_zero hABC_ne)
    rw [hmul] at hdeg
    unfold polyRadDeg at *; omega
  have hle_S : polyRadDeg (A * B * C) ≤ polyRadDeg S := by
    rw [← hrad_self]; exact Path10.polyRadDeg_le_of_dvd hsupp hS
  have hmain := le_trans hms hle_S
  exact ⟨hmain, le_trans hmain (Path10.polyRadDeg_le_natDegree S)⟩

/-- **Theorem U.10 (100% Unconditional ATG — Polynomial Non-Wieferich / Radical Growth &
Non-Powerfulness of `A^n - 1`)**:
Over **ANY** field `K` of characteristic `0`, for EVERY nonconstant `A ∈ K[t]` (`1 ≤ A.natDegree`)
and EVERY `n ≥ 2`:
1. `(n - 1) · A.natDegree + 1 ≤ polyRadDeg (A ^ n - 1)` (the ramification defect of `A^n - 1`
   is at most `A.natDegree - 1`, independent of `n`!);
2. `(A ^ n - 1).natDegree < 2 * polyRadDeg (A ^ n - 1)`, so **`A^n - 1` is NEVER powerful**
   (there is NO factorization `A^n - 1 = U^2 * V^3` — nor even `2 * polyRadDeg ≤ natDegree`)! -/
theorem polynomial_pow_sub_one_radical_lower_bound {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {A : Polynomial K} (hA_deg : 1 ≤ A.natDegree) {n : ℕ} (hn : 2 ≤ n) :
    (n - 1) * A.natDegree + 1 ≤ polyRadDeg (A ^ n - 1) ∧
      (A ^ n - 1).natDegree < 2 * polyRadDeg (A ^ n - 1) := by
  have hA_ne : A ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hA_deg; omega
  have hAn_ne : A ^ n ≠ 0 := pow_ne_zero n hA_ne
  have hAn_deg : (A ^ n).natDegree = n * A.natDegree := Polynomial.natDegree_pow A n
  have hsub_deg : (A ^ n - 1).natDegree = n * A.natDegree := by
    have hlt : (1 : Polynomial K).natDegree < (A ^ n).natDegree := by
      rw [Polynomial.natDegree_one, hAn_deg]; nlinarith
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hAn_deg]
  have hsub_ne : A ^ n - 1 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hsub_deg; nlinarith
  have hadd : (1 : Polynomial K) + (A ^ n - 1) = A ^ n := by ring
  have hcop : IsCoprime (1 : Polynomial K) (A ^ n - 1) := isCoprime_one_left
  have hnonconst : 1 ≤ max (max (1 : Polynomial K).natDegree (A ^ n - 1).natDegree) (A ^ n).natDegree := by
    rw [hAn_deg]; exact le_trans (by nlinarith) (le_max_right _ _)
  have hms := Path10.mason_stothers one_ne_zero hsub_ne hAn_ne hadd hcop hnonconst
  have hcop_sub_An : IsCoprime (A ^ n - 1) (A ^ n) := by
    refine ⟨-1, 1, by ring⟩
  have hrad_prod : polyRadDeg (1 * (A ^ n - 1) * A ^ n) = polyRadDeg (A ^ n - 1) + polyRadDeg A := by
    rw [one_mul, Path10.polyRadDeg_mul_of_isCoprime hcop_sub_An hsub_ne hAn_ne,
      Path10.polyRadDeg_pow hA_ne (by omega)]
  rw [hrad_prod] at hms
  have hAn_le_max : n * A.natDegree ≤
      max (max (1 : Polynomial K).natDegree (A ^ n - 1).natDegree) (A ^ n).natDegree := by
    rw [← hAn_deg]; exact le_max_right _ _
  have hradA_le : polyRadDeg A ≤ A.natDegree := Path10.polyRadDeg_le_natDegree A
  have hmain : (n - 1) * A.natDegree + 1 ≤ polyRadDeg (A ^ n - 1) := by
    have : n * A.natDegree = (n - 1) * A.natDegree + A.natDegree := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, add_mul, one_mul]
    omega
  refine ⟨hmain, ?_⟩
  rw [hsub_deg]
  have hn_sub : (n - 1) + 1 = n := by omega
  nlinarith

/-- **Theorem U.11 (100% Unconditional ATG — Polynomial Erdős–Selfridge Theorem)**:
Over **ANY** field `K` of characteristic `0` (**ZERO ATG assumptions!**), for EVERY `k ≥ 2` and
EVERY `m ≥ 2` with `(k, m) ≠ (2, 2)`, the Erdős–Selfridge polynomial equation
`Y ^ m = ∏ i ∈ Finset.range k, (X + C (i : K))` has **ZERO nonconstant polynomial solutions**
(`X.natDegree = 0 ∧ Y.natDegree = 0`)! -/
theorem polynomial_erdos_selfridge_no_nonconstant {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hkm : k ≠ 2 ∨ m ≠ 2)
    {P Q : Polynomial K} (heq : Q ^ m = ∏ i ∈ Finset.range k, (P + C (i : K))) :
    P.natDegree = 0 ∧ Q.natDegree = 0 := by
  have hdeg_rhs : (∏ i ∈ Finset.range k, (P + C (i : K))).natDegree = k * P.natDegree := by
    by_cases hP0 : P.natDegree = 0
    · rw [hP0, mul_zero]
      have hle : (∏ i ∈ Finset.range k, (P + C (i : K))).natDegree ≤ 0 := by
        calc
          (∏ i ∈ Finset.range k, (P + C (i : K))).natDegree
              ≤ ∑ i ∈ Finset.range k, (P + C (i : K)).natDegree := Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _i ∈ Finset.range k, 0 := Finset.sum_le_sum fun i _ =>
                le_trans (Polynomial.natDegree_add_le _ _) (by rw [hP0, Polynomial.natDegree_C]; omega)
          _ = 0 := by simp
      omega
    · have hterm_deg : ∀ i ∈ Finset.range k, (P + C (i : K)).natDegree = P.natDegree := fun i _ => by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)]
      have hterm_ne : ∀ i ∈ Finset.range k, P + C (i : K) ≠ 0 := fun i hi h0 => by
        have := hterm_deg i hi; rw [h0, Polynomial.natDegree_zero] at this; omega
      rw [Polynomial.natDegree_prod _ _ hterm_ne]
      rw [Finset.sum_congr rfl hterm_deg, Finset.sum_const, Finset.card_range, smul_eq_mul]
  suffices hP0 : P.natDegree = 0 by
    have hQdeg := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_pow, hdeg_rhs, hP0, mul_zero] at hQdeg
    exact ⟨hP0, by nlinarith⟩
  by_contra hP_ne0
  have hP_pos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hP_ne0
  have hP_ne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hP_pos; omega
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree heq
    rw [h0, zero_pow (by omega), Polynomial.natDegree_zero, hdeg_rhs] at hdeg
    nlinarith
  have hgenus : k + Nat.gcd k m ≤ m * (k - 1) := by
    have hgk : Nat.gcd k m ≤ k := Nat.gcd_le_left m (by omega)
    have hgm : Nat.gcd k m ≤ m := Nat.gcd_le_right k (by omega)
    rcases hkm with hk3 | hm3
    · have hk3' : 3 ≤ k := by omega
      by_cases hm2 : m = 2
      · subst hm2
        have hgcd2 : Nat.gcd k 2 ≤ 2 := Nat.gcd_le_right k (by norm_num)
        by_cases hk3eq : k = 3
        · subst hk3eq; decide
        · omega
      · have hm3' : 3 ≤ m := by omega
        have hksub : (k - 1) + 1 = k := by omega
        nlinarith
    · have hm3' : 3 ≤ m := by omega
      by_cases hk2 : k = 2
      · subst hk2
        by_cases hm3eq : m = 3
        · subst hm3eq; decide
        · have hgcd2 : Nat.gcd 2 m ≤ 2 := Nat.gcd_le_left m (by norm_num)
          omega
      · have hk3' : 3 ≤ k := by omega
        have hksub : (k - 1) + 1 = k := by omega
        nlinarith
  let α : Fin k → K := fun i => -(i.val : K)
  have hα_inj : Function.Injective α := by
    intro i j hij
    have h1 : (i.val : K) = (j.val : K) := neg_inj.mp hij
    exact Fin.ext (Nat.cast_injective h1)
  have heq_hom : Q ^ m * (1 : Polynomial K) ^ k = (1 : Polynomial K) ^ m * ∏ i : Fin k, (P - C (α i) * 1) := by
    rw [one_pow, one_pow, mul_one, one_mul, heq]
    rw [← Fin.prod_univ_eq_prod_range (fun i => P + C (i : K)) k]
    refine Finset.prod_congr rfl fun i _ => by
      dsimp only [α]; rw [mul_one, map_neg, sub_neg_eq_add]
  have ⟨hP_zero, _⟩ := Path10.polynomial_superelliptic_genus_ge_one_constant
    hk hm hgenus α hα_inj hP_ne one_ne_zero hQ_ne one_ne_zero
    isCoprime_one_right isCoprime_one_right heq_hom
  exact hP_ne0 hP_zero

end NewUnconditionalPolyATG

/-! ============================================================================
    PART III: NEW 100% UNCONDITIONAL INTEGER ERDŐS #677 ADVANCES
    (Cross-Length Binomial-Cofactor Identity + Exact `k = 3` Elliptic &
     `k = 4` Pell-Conic Reductions Completing ALL Small `k ∈ {1..6}`!)
============================================================================ -/

section NewUnconditionalErdos677

/-- **Theorem U.12 (100% Unconditional — Generalized Cross-Length Binomial-Cofactor Identity)**:
For EVERY `n, m` and EVERY pair of block lengths `k ≥ 1, ℓ ≥ 1`, any collision
`blockLcm n k = blockLcm m ℓ` forces the exact binomial-cofactor identity
`k · blockCofactor n k · choose (n + k) k = ℓ · blockCofactor m ℓ · choose (m + ℓ) ℓ`
with `blockCofactor n k ≤ 4 ^ (k - 1)` and `blockCofactor m ℓ ≤ 4 ^ (ℓ - 1)`. -/
theorem erdos677_cross_length_binomial_cofactor_identity {n m k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hlcm : blockLcm n k = blockLcm m l) :
    k * blockCofactor n k * Nat.choose (n + k) k =
        l * blockCofactor m l * Nat.choose (m + l) l ∧
      blockCofactor n k ≤ 4 ^ (k - 1) ∧
      blockCofactor m l ≤ 4 ^ (l - 1) := by
  have h1 := Path12.erdos677_binomial_cofactor_identity (n := n) hk
  have h2 := Path12.erdos677_binomial_cofactor_identity (n := m) hl
  have hc1 : blockCofactor n k ≤ 4 ^ (k - 1) :=
    le_trans (Nat.le_of_dvd (blockLcm_pos 0 (k - 1)) (Path12.blockCofactor_dvd_blockLcm_zero n hk))
      (Path12.blockLcm_zero_le_four_pow (k - 1))
  have hc2 : blockCofactor m l ≤ 4 ^ (l - 1) :=
    le_trans (Nat.le_of_dvd (blockLcm_pos 0 (l - 1)) (Path12.blockCofactor_dvd_blockLcm_zero m hl))
      (Path12.blockLcm_zero_le_four_pow (l - 1))
  exact ⟨by rw [← h1, ← h2, hlcm], hc1, hc2⟩

/-- **Theorem U.13 (100% Unconditional — Exact `k = 3` Elliptic Curve Reduction & Disjoint Floor)**:
For EVERY `n < m` with `blockLcm n 3 = blockLcm m 3`:
1. `blockDefect n 3 = 1` and `blockDefect m 3 = 2`;
2. `2 ∣ n` and `¬ 2 ∣ m`;
3. `(m + 1) * (m + 2) * (m + 3) = 2 * ((n + 1) * (n + 2) * (n + 3))` (single elliptic curve!);
4. If the blocks are disjoint (`n + 3 ≤ m`), then unconditionally **`10 ≤ n` and `13 ≤ m`**! -/
theorem erdos677_k3_exact_elliptic_reduction {n m : ℕ} (hnm : n < m)
    (hlcm : blockLcm n 3 = blockLcm m 3) :
    blockDefect n 3 = 1 ∧ blockDefect m 3 = 2 ∧
      2 ∣ n ∧ ¬ 2 ∣ m ∧
      (m + 1) * (m + 2) * (m + 3) = 2 * ((n + 1) * (n + 2) * (n + 3)) ∧
      (n + 3 ≤ m → 10 ≤ n ∧ 13 ≤ m) := by
  have hprod_lt : blockProd n 3 < blockProd m 3 := blockProd_strictMono (by norm_num) hnm
  have hm1 := blockLcm_mul_blockDefect n 3
  have hm2 := blockLcm_mul_blockDefect m 3
  have hD_lt : blockDefect n 3 < blockDefect m 3 := by
    rw [hlcm] at hm1
    have hpos := blockLcm_pos m 3
    nlinarith
  have hn_mem := Path11.blockDefect_k3_mem n
  have hm_mem := Path11.blockDefect_k3_mem m
  have hDn : blockDefect n 3 = 1 := by omega
  have hDm : blockDefect m 3 = 2 := by omega
  have hbp3 : ∀ t : ℕ, blockProd t 3 = (t + 1) * (t + 2) * (t + 3) := fun t => by
    unfold blockProd
    have : Finset.Icc (t + 1) (t + 3) = {t + 1, t + 2, t + 3} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [this, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_singleton]; ring
  have hellip : (m + 1) * (m + 2) * (m + 3) = 2 * ((n + 1) * (n + 2) * (n + 3)) := by
    rw [← hbp3 m, ← hbp3 n, ← hm2, ← hm1, hlcm, hDn, hDm]; ring
  -- Exact parity of `blockDefect t 3`: `2 ∣ blockDefect t 3 ↔ ¬ 2 ∣ t`!
  have hpar : ∀ t : ℕ, 2 ∣ blockDefect t 3 ↔ ¬ 2 ∣ t := by
    intro t
    have hmul := blockLcm_mul_blockDefect t 3
    rw [hbp3 t] at hmul
    constructor
    · intro h2D h2t
      rcases h2t with ⟨r, rfl⟩
      -- `2r + 1, 2r + 2, 2r + 3`: `2r + 1` and `2r + 3` are odd, so `v₂(blockProd) = v₂(2r + 2) = v₂(blockLcm)`!
      have h2p : Nat.Prime 2 := Nat.prime_two
      have hv_prod : ((2 * r + 1) * (2 * r + 2) * (2 * r + 3)).factorization 2 = (2 * r + 2).factorization 2 := by
        rw [Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity)]
        simp only [Finsupp.add_apply]
        have ho1 : (2 * r + 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
        have ho3 : (2 * r + 3).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
        omega
      have hv_lcm : (2 * r + 2).factorization 2 ≤ (blockLcm (2 * r) 3).factorization 2 := by
        have hdvd : 2 * r + 2 ∣ blockLcm (2 * r) 3 :=
          Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        exact (Nat.factorization_le_iff_dvd (by omega) (blockLcm_pos _ _).ne').mpr hdvd 2
      have hfac := congrArg (fun x => x.factorization 2) hmul
      rw [Nat.factorization_mul (blockLcm_pos _ _).ne' (blockDefect_pos _ _).ne',
        Finsupp.add_apply, hv_prod] at hfac
      have h2_ge1 : 1 ≤ (blockDefect (2 * r) 3).factorization 2 :=
        (h2p.pow_dvd_iff_le_factorization (blockDefect_pos _ _).ne').mp (by simpa using h2D)
      omega
    · intro hodd
      have h2p : Nat.Prime 2 := Nat.prime_two
      -- Both `t + 1` and `t + 3` are even, and their difference is `2`, so one is `≡ 2 mod 4` and has `v₂ = 1`
      -- while the other has `v₂ ≥ 2`; hence `v₂(blockProd) ≥ v₂(blockLcm) + 1`, so `2 ∣ blockDefect t 3`!
      have hev1 : 2 ∣ t + 1 := by omega
      have hev3 : 2 ∣ t + 3 := by omega
      have hodd2 : ¬ 2 ∣ t + 2 := by omega
      have hv_prod : ((t + 1) * (t + 2) * (t + 3)).factorization 2 =
          (t + 1).factorization 2 + (t + 3).factorization 2 := by
        rw [Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity)]
        simp only [Finsupp.add_apply]
        have ho2 : (t + 2).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hodd2
        omega
      have hv1_pos : 1 ≤ (t + 1).factorization 2 :=
        (h2p.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using hev1)
      have hv3_pos : 1 ≤ (t + 3).factorization 2 :=
        (h2p.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using hev3)
      have hlcm_le : (blockLcm t 3).factorization 2 ≤ max ((t + 1).factorization 2) ((t + 3).factorization 2) := by
        set e := (blockLcm t 3).factorization 2
        by_cases he : e = 0
        · omega
        · obtain ⟨x, hx_mem, h2e_x⟩ := (prime_pow_dvd_blockLcm_iff h2p (by omega)).mp
            ((h2p.pow_dvd_iff_le_factorization (blockLcm_pos t 3).ne').mpr le_rfl)
          have hxb := Finset.mem_Icc.mp hx_mem
          have hx_le : e ≤ x.factorization 2 :=
            (h2p.pow_dvd_iff_le_factorization (by omega)).mp h2e_x
          have hx_cases : x = t + 1 ∨ x = t + 2 ∨ x = t + 3 := by omega
          rcases hx_cases with rfl | rfl | rfl
          · exact le_trans hx_le (le_max_left _ _)
          · exfalso
            have : (t + 2).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hodd2
            omega
          · exact le_trans hx_le (le_max_right _ _)
      have hfac := congrArg (fun x => x.factorization 2) hmul
      rw [Nat.factorization_mul (blockLcm_pos _ _).ne' (blockDefect_pos _ _).ne',
        Finsupp.add_apply, hv_prod] at hfac
      have hD_ge1 : 1 ≤ (blockDefect t 3).factorization 2 := by
        rcases le_total ((t + 1).factorization 2) ((t + 3).factorization 2) with hle | hle
        · rw [max_eq_right hle] at hlcm_le; omega
        · rw [max_eq_left hle] at hlcm_le; omega
      simpa using (h2p.pow_dvd_iff_le_factorization (blockDefect_pos t 3).ne').mpr hD_ge1
  have h2n : 2 ∣ n := by
    by_contra hodd
    have h2D := (hpar n).mpr hodd
    rw [hDn] at h2D; omega
  have h2m : ¬ 2 ∣ m := (hpar m).mp (by rw [hDm])
  refine ⟨hDn, hDm, h2n, h2m, hellip, ?_⟩
  intro hdisj
  have hge : (n + 4) * (n + 5) * (n + 6) ≤ (m + 1) * (m + 2) * (m + 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hbound : (n + 4) * (n + 5) * (n + 6) ≤ 2 * ((n + 1) * (n + 2) * (n + 3)) := by omega
  have hn_ge10 : 10 ≤ n := by
    by_contra hlt
    have : n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨hn_ge10, by omega⟩

/-- **Theorem U.14 (100% Unconditional — Exact `k = 4` Pell-Conic System & Disjoint Floor)**:
For EVERY `n < m` with `blockLcm n 4 = blockLcm m 4`:
1. `blockDefect n 4 = 2` and `blockDefect m 4 = 6`;
2. Setting `u := n^2 + 5 * n + 5` and `v := m^2 + 5 * m + 5`, BOTH `u` and `v` are odd,
   `4 * u + 5 = (2 * n + 5) ^ 2`, `4 * v + 5 = (2 * m + 5) ^ 2`, AND `(u, v)` satisfies the
   exact Pell-conic equation `(v : ℤ) ^ 2 - 3 * (u : ℤ) ^ 2 = -2`;
3. If the blocks are disjoint (`n + 4 ≤ m`), then unconditionally **`11 ≤ n` and `15 ≤ m`**! -/
theorem erdos677_k4_exact_pell_conic_reduction {n m : ℕ} (hnm : n < m)
    (hlcm : blockLcm n 4 = blockLcm m 4) :
    blockDefect n 4 = 2 ∧ blockDefect m 4 = 6 ∧
      let u : ℕ := n ^ 2 + 5 * n + 5
      let v : ℕ := m ^ 2 + 5 * m + 5
      ¬ 2 ∣ u ∧ ¬ 2 ∣ v ∧
      4 * u + 5 = (2 * n + 5) ^ 2 ∧
      4 * v + 5 = (2 * m + 5) ^ 2 ∧
      (v : ℤ) ^ 2 - 3 * (u : ℤ) ^ 2 = -2 ∧
      (n + 4 ≤ m → 11 ≤ n ∧ 15 ≤ m) := by
  have hprod_lt : blockProd n 4 < blockProd m 4 := blockProd_strictMono (by norm_num) hnm
  have hm1 := blockLcm_mul_blockDefect n 4
  have hm2 := blockLcm_mul_blockDefect m 4
  have hD_lt : blockDefect n 4 < blockDefect m 4 := by
    rw [hlcm] at hm1
    have hpos := blockLcm_pos m 4
    nlinarith
  have hn_mem := Path11.blockDefect_k4_mem n
  have hm_mem := Path11.blockDefect_k4_mem m
  have hDn : blockDefect n 4 = 2 := by omega
  have hDm : blockDefect m 4 = 6 := by omega
  have hbp4 : ∀ t : ℕ, blockProd t 4 = (t + 1) * (t + 2) * (t + 3) * (t + 4) := fun t => by
    unfold blockProd
    have : Finset.Icc (t + 1) (t + 4) = {t + 1, t + 2, t + 3, t + 4} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [this, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp), Finset.prod_singleton]; ring
  have hprod_eq : (m + 1) * (m + 2) * (m + 3) * (m + 4) =
      3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) := by
    rw [← hbp4 m, ← hbp4 n, ← hm2, ← hm1, hlcm, hDn, hDm]; ring
  refine ⟨hDn, hDm, ?_⟩
  dsimp only
  set u : ℕ := n ^ 2 + 5 * n + 5
  set v : ℕ := m ^ 2 + 5 * m + 5
  have hodd : ∀ t : ℕ, ¬ 2 ∣ (t ^ 2 + 5 * t + 5) := by
    intro t
    have : t ^ 2 + 5 * t + 5 = t * (t + 1) + 4 * t + 5 := by ring
    rw [this]
    have hev : 2 ∣ t * (t + 1) := by
      rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (t + 1), by rw [hr]; ring⟩
      · exact ⟨t * (r + 1), by rw [hr]; ring⟩
    omega
  have hpell : (v : ℤ) ^ 2 - 3 * (u : ℤ) ^ 2 = -2 := by
    have hZ : (((m + 1) * (m + 2) * (m + 3) * (m + 4) : ℕ) : ℤ) =
        3 * (((n + 1) * (n + 2) * (n + 3) * (n + 4) : ℕ) : ℤ) := by exact_mod_cast hprod_eq
    have hu_id : (u : ℤ) ^ 2 - 1 = (((n + 1) * (n + 2) * (n + 3) * (n + 4) : ℕ) : ℤ) := by
      dsimp only [u]; push_cast; ring
    have hv_id : (v : ℤ) ^ 2 - 1 = (((m + 1) * (m + 2) * (m + 3) * (m + 4) : ℕ) : ℤ) := by
      dsimp only [v]; push_cast; ring
    linarith
  refine ⟨hodd n, hodd m, by dsimp only [u]; ring, by dsimp only [v]; ring, hpell, ?_⟩
  intro hdisj
  have hge : (n + 5) * (n + 6) * (n + 7) * (n + 8) ≤ (m + 1) * (m + 2) * (m + 3) * (m + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
  have hbound : (n + 5) * (n + 6) * (n + 7) * (n + 8) ≤
      3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) := by omega
  have hn_ge11 : 11 ≤ n := by
    by_contra hlt
    interval_cases n <;> omega
  exact ⟨hn_ge11, by omega⟩

end NewUnconditionalErdos677

/-! ============================================================================
    PART IV: UNIFIED RE-EXPORT REGISTRY OF ALL 143 EXISTING 100%-UNCONDITIONAL
    THEOREMS ACROSS PATHS 1–13 (ZERO ATG HYPOTHESES ANYWHERE!)
============================================================================ -/

/-! ### IV.A — All 21 Unconditional ATG Geometry & Polynomial ATG Theorems (`Path10`) -/
export ATGBreakthroughs.Path10 (
  integral_abs_dotDir_eq_four_mul_ptNorm
  meanWidth_pair
  meanWidth_minkowski_add
  meanWidth_mono
  meanWidth_translate
  meanWidth_smul
  meanWidth_insert_mem_convexHull
  meanWidth_triple_eq_half_perimeter
  diam_le_meanWidth
  meanWidth_le_pi_div_two_mul_diam
  abc_meanWidth_height_comparison
  placewise_choice_log_bound
  log_eq_log_radical_add_ramification
  mason_stothers
  poly_ATG_theoremB
  generalized_davenport_hall
  davenport_polynomial_hall
  polynomial_fermat_catalan
  polynomial_flt
  polynomial_pillai_no_nonconstant
  polynomial_superelliptic_genus_ge_one_constant
)

/-! ### IV.B — All 51 Unconditional Erdős #677 Theorems (`Path11` + `Path12`) -/
export ATGBreakthroughs.Path11 (
  blockDefect_dvd_factorial
  prime_pow_dvd_blockDefect_of_le
  erdos677_k1_unconditional
  erdos677_k2_unconditional
  blockDefect_k3_mem
  blockDefect_k4_mem
  blockDefect_k5_mem
  blockDefect_k6_mem
  erdos677_ratio_equation
  erdos677_factorial_shift_exclusion
  erdos677_gap_two_adic_obstruction
  erdos677_adjacent_blocks_unconditional
  erdos677_prime_in_window_exclusion
  erdos677_zero_start_exclusion
  erdos677_fixed_gap_lcm_dvd
  erdos677_fixed_gap_effective_bound
  erdos677_fixed_gap_finite
  erdos677_rough_prime_unique_slot
  erdos677_rough_transport_bijection
  erdos677_adelic_defect_identity
  k5Genus2Poly_squarefree_all
  k6EllipticPoly_squarefree_all
  erdos677_k5_genus2_reduction
  erdos677_k6_elliptic_reduction
  polynomial_erdos677_complete
  falling_critical_points_and_outermost_pair
  erdos677_curve_nonrational_all_k
  erdos677_curve_nonrational_Q
  critical_value_poly_factorization
)

export ATGBreakthroughs.Path12 (
  blockDefect_factorization_eq_factorial_pair
  blockCofactor_dvd_blockLcm_zero
  blockLcm_zero_le_four_pow
  choose_dvd_blockLcm_zero
  blockLcm_zero_lower_bound
  erdos677_binomial_cofactor_identity
  erdos677_binomial_cofactor_collision
  erdos677_uniform_constant_factor_exclusion
  erdos677_gap_blockLcm_dvd
  erdos677_gap_poly_lower_bound
  erdos677_upper_block_prime_free
  erdos677_cross_length_two_adic_gap
  erdos677_cross_length_adjacent_impossible
  erdos677_bertrand_cross_length_lower_bound
  risingBlockPoly_critical_values_strict_unimodal
  risingBlockPoly_even_pair_ratio_gt
  cross_length_critical_overlap_dichotomy
  cross_length_l2_squarefree_kernel_Q
  cross_length_erdos677_curve_nonrational_all
  erdos677_k4_l2_defect_avoidance
  erdos677_all_lengths_all_defects_nonrational
  cross_length_critical_value_factorization
)

/-! ### IV.C — All 48 Standalone Unconditional Number-Theoretic, Algebraic & Dynamical Theorems (`Path1`–`Path7`) -/
export ATGBreakthroughs.Path1 (
  pairPoly_squarefree_Q
  eval_ne_zero_of_irreducible_deg_ge_two
  pairPoly_eval_ne_zero
  polyCoeffHeight_pairPoly_le
  pigeonhole_close_pair
  range2_medium_primes_bound
  exists_max_bad_shift
  pigeonhole_close_pair_min_gap
  exists_bezout_deriv
  rho_prime_pow_le_good
  rho_prime_pow_le_all
  rho_mul_of_coprime
  rho_sq_le_rpow
  divisor_count_le_rpow
  sqfreeDensity_summable_and_tail
  sqfreeEulerPartial_approx_sqfreeDensity
  sqfreeDensity_pos_of_no_fixed_sq_divisor
)

export ATGBreakthroughs.Path2 (
  galois_nonresonance_real_cubic
  distinct_monomial_rates_real_cubic
  galois_nonresonance_complex_cubic
  dominant_monomial_effective_zero_bound
  complex_dominant_layer_effective_zero_bound
  spowerful_radical_log_bound
  binet_formula_of_ternary_lrs
  exists_unique_binet_coeffs
  galois_permutes_and_nonzero_binet_coeffs
  mulHeight_alpha_eq
  orbit_logHeight_lower_bound
  exists_orbit_sUnit_support
  ternary_lrs_growth_bound
  homogeneous_poly_effective_zero_bound_real_cubic
)

export ATGBreakthroughs.Path3 (
  ratPoint_proj_primitive
  naive_reduction_at_O_iff
)

export ATGBreakthroughs.Path4 (
  disjoint_backward_fibers_of_not_periodic
  backward_orbit_size_lower_bound
  backward_orbit_depth4_ge_sq
  non_primitive_dichotomy
  effective_northcott_height_floor
  exists_ratHeight_evalQ_bound
  canonicalHeight_properties
  canonicalHeight_uniform_floor
  exists_sqfree_kernel_iter3
)

export ATGBreakthroughs.Path5 (
  superelliptic_gap_ge_one
  superelliptic_gap_ge_third
  superelliptic_prime_powers
  superelliptic_exponent_bound
)

export ATGBreakthroughs.Path6 (
  isNonWieferich_of_mem_sqfreePrimeFactors
)

export ATGBreakthroughs.Path7 (
  hurwitz_41_42_gap
)

/-! ### IV.D — All 23 Unconditional Core ATG Engine & Deep Erdős #677 Theorems (`Path13` Parts I–II) -/
export ATGBreakthroughs.Path13 (
  hadamard_det_frobenius_bound
  atg_two_error_minor_divisibility
  atg_two_error_minor_rank_bound
  atg_robust_cut_rank_exact
  atg_simultaneous_matrix_adelic_comparison
  atg_matrix_adelic_comparison_frobenius
  atg_local_loss_monotone_and_concave
  erh_vandermonde_prime_pow_dvd
  erh_vandermonde_all_primes_log_bound
  spectralTwoLayerGain_properties
  erdos677_blockDefect_factorization_exact
  erdos677_blockDefect_exact_sandwich_and_periodicity
  erdos677_master_quotient_divisibility
  erdos677_k6_four_curves_classification
  erdos677_difference_block_divisibility
  erdos677_uniform_gap_lower_bound
  erdos677_no_prime_power_gt_upper
  erdos677_bertrand_length_bound
  erdos677_k3_weierstrass_embedding
  erdos677_k4_three_elliptic_quotients
  poly_critical_value_obstruction
  poly_erdos677_no_nonconstant
  poly_erdos677_cross_length_4_2_family
)

end ATGBreakthroughs.Unconditional
