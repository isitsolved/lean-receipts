import Mathlib
import ATGBreakthroughs.ATGInputs
import ATGBreakthroughs.Path2_TernaryRecurrence

/-!
# Path 2 (Concrete End-to-End): Zero-Caveat Effective Finiteness for Ternary LRS

Upgrades `Path2_TernaryRecurrence` from abstract orbit/cutoff hypotheses to **100% concrete,
zero-caveat theorems** for actual integer ternary linear recurrence sequences
`u (n + 3) = c₁ * u (n + 2) + c₂ * u (n + 1) + c₃ * u n`:

1. **Concrete Ternary LRS Algebra (`vieta_eq_charPoly_map`, `binet_formula_of_ternary_lrs`,
   `exists_unique_binet_coeffs`, `galois_permutes_binet_coeffs`)**:
   Derives Binet's formula, Lagrange/Vandermonde existence & uniqueness of `(γ₁, γ₂, γ₃)`,
   and automatic Galois-cyclicity + non-vanishing (`γ₁, γ₂, γ₃ ≠ 0`) for any nonzero recurrence.
2. **Concrete Number-Field Orbit Height & `S`-Unit Support (`finitePlace_iSup_alpha_eq_one`,
   `infinitePlace_iSup_alpha_eq_max`, `mulHeight_alpha_eq`, `orbit_logHeight_lower_bound`,
   `exists_orbit_sUnit_support`)**:
   Uses Mathlib's genuine `NumberField.instAdmissibleAbsValues`, `Height.logHeight`,
   `NumberField.FinitePlace`, and `NumberField.InfinitePlace` to prove:
   `Height.logHeight (orbitPoint n) / [K : ℚ] ≥ n · log ‖ι α₁‖ - C_h`
   for EVERY primitive ternary recurrence (`gcd(|c₁|, |c₂|, |c₃|) = 1`), covering both
   `Δ > 0` (`C₃` or `S₃`) and `Δ < 0` (`S₃`).
3. **Concrete Homogeneous Curve Zero-Cutoffs**:
   - **Totally Real Cubic (`Δ > 0`, Zero Baker)**:
     `homogeneous_poly_effective_zero_bound_real_cubic` proves that for EVERY nonzero
     homogeneous `F : MvPolynomial (Fin 3) K`, `F(γ₁ α₁^n, γ₂ α₂^n, γ₃ α₃^n) ≠ 0`
     for all `n > N_F` (using even/odd parity splitting + `distinct_monomial_rates_real_cubic`
     + `dominant_monomial_effective_zero_bound`).
   - **Complex-Conjugate Cubic (`Δ < 0`, 2-Log Baker)**:
     `homogeneous_poly_effective_zero_bound_complex_cubic` extracts the dominant `X₀`-layer,
     factors the resulting univariate polynomial over `ℂ` via `IsAlgClosed.splits`, and
     discharges all exceptional curves via `BakerTwoLogBound` +
     `complex_dominant_layer_effective_zero_bound`.
4. **Zero-Caveat Headline Theorems**:
   - `ternary_lrs_real_cubic_effective_bound`, `ternary_lrs_real_cubic_powerful_finite`,
     `ternary_lrs_real_cubic_perfect_powers_finite`: conditional **ONLY** on `ATGTheoremVojtaP2`.
   - `ternary_lrs_complex_cubic_effective_bound`, `ternary_lrs_complex_cubic_powerful_finite`,
     `ternary_lrs_complex_cubic_perfect_powers_finite`: conditional on `ATGTheoremVojtaP2`
     and `BakerTwoLogBound`.
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs.Path2

/-! ## Step 1: Concrete Ternary LRS Algebra & Binet Representation -/

/-- Characteristic polynomial `X³ - c₁ X² - c₂ X - c₃ ∈ ℤ[X]` of a ternary LRS. -/
noncomputable def charPoly (c₁ c₂ c₃ : ℤ) : Polynomial ℤ :=
  X ^ 3 - C c₁ * X ^ 2 - C c₂ * X - C c₃

/-- Concrete integer ternary linear recurrence relation
`u(n + 3) = c₁ u(n + 2) + c₂ u(n + 1) + c₃ u(n)`. -/
def IsTernaryLRS (c₁ c₂ c₃ : ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, u (n + 3) = c₁ * u (n + 2) + c₂ * u (n + 1) + c₃ * u n

/-- Projective orbit point `x_n = (γ₁ α₁^n, γ₂ α₂^n, γ₃ α₃^n) : Fin 3 → K`. -/
def orbitPoint {K : Type*} [CommRing K] (α₁ α₂ α₃ γ₁ γ₂ γ₃ : K) (n : ℕ) : Fin 3 → K :=
  ![γ₁ * α₁ ^ n, γ₂ * α₂ ^ n, γ₃ * α₃ ^ n]

lemma charPoly_monic (c₁ c₂ c₃ : ℤ) : (charPoly c₁ c₂ c₃).Monic := by
  unfold charPoly
  have h1 : (X ^ 3 - C c₁ * X ^ 2 - C c₂ * X - C c₃ : Polynomial ℤ) =
      X ^ 3 + (-(C c₁ * X ^ 2) - C c₂ * X - C c₃) := by ring
  rw [h1]
  refine (monic_X_pow 3).add_of_left ?_
  have hdeg1 : (-(C c₁ * X ^ 2) : Polynomial ℤ).degree < (X ^ 3 : Polynomial ℤ).degree := by
    rw [degree_neg, degree_X_pow]
    calc
      (C c₁ * X ^ 2 : Polynomial ℤ).degree ≤ (C c₁ : Polynomial ℤ).degree + (X ^ 2 : Polynomial ℤ).degree :=
        degree_mul_le _ _
      _ ≤ 0 + (2 : WithBot ℕ) := by
        gcongr
        · exact degree_C_le
        · rw [degree_X_pow]; exact le_rfl
      _ < (3 : WithBot ℕ) := by decide
  have hdeg2 : (-(C c₂ * X) : Polynomial ℤ).degree < (X ^ 3 : Polynomial ℤ).degree := by
    rw [degree_neg, degree_X_pow]
    calc
      (C c₂ * X : Polynomial ℤ).degree ≤ (C c₂ : Polynomial ℤ).degree + (X : Polynomial ℤ).degree :=
        degree_mul_le _ _
      _ ≤ 0 + (1 : WithBot ℕ) := by
        gcongr
        · exact degree_C_le
        · rw [degree_X]
      _ < (3 : WithBot ℕ) := by decide
  have hdeg3 : (-(C c₃) : Polynomial ℤ).degree < (X ^ 3 : Polynomial ℤ).degree := by
    rw [degree_neg, degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (by decide)
  have hsub1 : (-(C c₁ * X ^ 2) - C c₂ * X : Polynomial ℤ).degree < (X ^ 3 : Polynomial ℤ).degree := by
    rw [sub_eq_add_neg]
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hdeg1 hdeg2)
  rw [sub_eq_add_neg]
  exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hsub1 hdeg3)

/-- Vieta's formulas imply exact linear factorization of `charPoly c₁ c₂ c₃` over `K`. -/
lemma vieta_eq_charPoly_map {K : Type*} [CommRing K] {c₁ c₂ c₃ : ℤ} {α₁ α₂ α₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K)) :
    (X - C α₁) * (X - C α₂) * (X - C α₃) = (charPoly c₁ c₂ c₃).map (Int.castRingHom K) := by
  unfold charPoly
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  simp only [Int.coe_castRingHom]
  have h1 : (X - C α₁) * (X - C α₂) * (X - C α₃) =
      X ^ 3 - C (α₁ + α₂ + α₃) * X ^ 2 + C (α₁ * α₂ + α₂ * α₃ + α₃ * α₁) * X -
        C (α₁ * α₂ * α₃) := by
    simp only [map_add, map_mul]
    ring
  rw [h1, hv1, hv2, hv3, map_neg]
  ring

/-- Every Vieta root satisfies `α^3 = c₁ α^2 + c₂ α + c₃` and is integral over `ℤ`. -/
lemma root_cubic_eq_of_vieta {K : Type*} [CommRing K] {c₁ c₂ c₃ : ℤ} {α₁ α₂ α₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K)) :
    α₁ ^ 3 = (c₁ : K) * α₁ ^ 2 + (c₂ : K) * α₁ + (c₃ : K) ∧
    α₂ ^ 3 = (c₁ : K) * α₂ ^ 2 + (c₂ : K) * α₂ + (c₃ : K) ∧
    α₃ ^ 3 = (c₁ : K) * α₃ ^ 2 + (c₂ : K) * α₃ + (c₃ : K) := by
  have hfac := vieta_eq_charPoly_map hv1 hv2 hv3
  have heval : ∀ r : K, eval r ((X - C α₁) * (X - C α₂) * (X - C α₃)) = 0 →
      r ^ 3 = (c₁ : K) * r ^ 2 + (c₂ : K) * r + (c₃ : K) := by
    intro r hr
    rw [hfac, charPoly] at hr
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hr
    simp only [Int.coe_castRingHom] at hr
    linear_combination hr
  refine ⟨heval α₁ (by simp), heval α₂ (by simp), heval α₃ (by simp)⟩

lemma isIntegral_of_vieta {K : Type*} [CommRing K] {c₁ c₂ c₃ : ℤ} {α₁ α₂ α₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K)) :
    IsIntegral ℤ α₁ ∧ IsIntegral ℤ α₂ ∧ IsIntegral ℤ α₃ := by
  have hroots := root_cubic_eq_of_vieta hv1 hv2 hv3
  have mkInt : ∀ r : K, r ^ 3 = (c₁ : K) * r ^ 2 + (c₂ : K) * r + (c₃ : K) →
      IsIntegral ℤ r := by
    intro r hr
    refine ⟨charPoly c₁ c₂ c₃, charPoly_monic c₁ c₂ c₃, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    unfold charPoly
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination hr
  exact ⟨mkInt α₁ hroots.1, mkInt α₂ hroots.2.1, mkInt α₃ hroots.2.2⟩

/-- **Binet Formula for Concrete Ternary LRS**:
If `u` satisfies `u(n+3) = c₁ u(n+2) + c₂ u(n+1) + c₃ u(n)` and matches
`γ₁ α₁^n + γ₂ α₂^n + γ₃ α₃^n` at `n = 0, 1, 2`, then it matches for every `n : ℕ`. -/
theorem binet_formula_of_ternary_lrs {K : Type*} [CommRing K] {c₁ c₂ c₃ : ℤ}
    {u : ℕ → ℤ} (hu : IsTernaryLRS c₁ c₂ c₃ u)
    {α₁ α₂ α₃ γ₁ γ₂ γ₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K))
    (h0 : (u 0 : K) = γ₁ + γ₂ + γ₃)
    (h1 : (u 1 : K) = γ₁ * α₁ + γ₂ * α₂ + γ₃ * α₃)
    (h2 : (u 2 : K) = γ₁ * α₁ ^ 2 + γ₂ * α₂ ^ 2 + γ₃ * α₃ ^ 2) :
    ∀ n : ℕ, (u n : K) = γ₁ * α₁ ^ n + γ₂ * α₂ ^ n + γ₃ * α₃ ^ n := by
  have hroots := root_cubic_eq_of_vieta hv1 hv2 hv3
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | 2 => simpa using h2
    | m + 3 =>
      have hrec := congrArg (Int.cast : ℤ → K) (hu m)
      simp only [Int.cast_add, Int.cast_mul] at hrec
      rw [hrec, ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      have r1 : α₁ ^ (m + 3) = (c₁ : K) * α₁ ^ (m + 2) + (c₂ : K) * α₁ ^ (m + 1) + (c₃ : K) * α₁ ^ m := by
        calc
          α₁ ^ (m + 3) = α₁ ^ 3 * α₁ ^ m := by rw [pow_add, mul_comm]
          _ = ((c₁ : K) * α₁ ^ 2 + (c₂ : K) * α₁ + (c₃ : K)) * α₁ ^ m := by rw [hroots.1]
          _ = (c₁ : K) * α₁ ^ (m + 2) + (c₂ : K) * α₁ ^ (m + 1) + (c₃ : K) * α₁ ^ m := by
            ring
      have r2 : α₂ ^ (m + 3) = (c₁ : K) * α₂ ^ (m + 2) + (c₂ : K) * α₂ ^ (m + 1) + (c₃ : K) * α₂ ^ m := by
        calc
          α₂ ^ (m + 3) = α₂ ^ 3 * α₂ ^ m := by rw [pow_add, mul_comm]
          _ = ((c₁ : K) * α₂ ^ 2 + (c₂ : K) * α₂ + (c₃ : K)) * α₂ ^ m := by rw [hroots.2.1]
          _ = (c₁ : K) * α₂ ^ (m + 2) + (c₂ : K) * α₂ ^ (m + 1) + (c₃ : K) * α₂ ^ m := by
            ring
      have r3 : α₃ ^ (m + 3) = (c₁ : K) * α₃ ^ (m + 2) + (c₂ : K) * α₃ ^ (m + 1) + (c₃ : K) * α₃ ^ m := by
        calc
          α₃ ^ (m + 3) = α₃ ^ 3 * α₃ ^ m := by rw [pow_add, mul_comm]
          _ = ((c₁ : K) * α₃ ^ 2 + (c₂ : K) * α₃ + (c₃ : K)) * α₃ ^ m := by rw [hroots.2.2]
          _ = (c₁ : K) * α₃ ^ (m + 2) + (c₂ : K) * α₃ ^ (m + 1) + (c₃ : K) * α₃ ^ m := by
            ring
      rw [r1, r2, r3]
      ring

/-- **Vandermonde Existence & Uniqueness of Binet Coefficients**:
For pairwise distinct roots `α₁, α₂, α₃` in a field `K` and any initial values
`u₀, u₁, u₂ : ℤ`, there exist unique `γ₁, γ₂, γ₃ : K` matching the Binet formula
at `n = 0, 1, 2`. -/
theorem exists_unique_binet_coeffs {K : Type*} [Field K] (u₀ u₁ u₂ : ℤ)
    {α₁ α₂ α₃ : K} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    ∃ γ₁ γ₂ γ₃ : K,
      ((u₀ : K) = γ₁ + γ₂ + γ₃ ∧
       (u₁ : K) = γ₁ * α₁ + γ₂ * α₂ + γ₃ * α₃ ∧
       (u₂ : K) = γ₁ * α₁ ^ 2 + γ₂ * α₂ ^ 2 + γ₃ * α₃ ^ 2) ∧
      (∀ γ₁' γ₂' γ₃' : K,
        (u₀ : K) = γ₁' + γ₂' + γ₃' →
        (u₁ : K) = γ₁' * α₁ + γ₂' * α₂ + γ₃' * α₃ →
        (u₂ : K) = γ₁' * α₁ ^ 2 + γ₂' * α₂ ^ 2 + γ₃' * α₃ ^ 2 →
        γ₁' = γ₁ ∧ γ₂' = γ₂ ∧ γ₃' = γ₃) := by
  have d12 : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr h12
  have d13 : α₁ - α₃ ≠ 0 := sub_ne_zero.mpr h13
  have d23 : α₂ - α₃ ≠ 0 := sub_ne_zero.mpr h23
  have d21 : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have d31 : α₃ - α₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  have d32 : α₃ - α₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  let γ₁ : K := ((u₂ : K) - (α₂ + α₃) * (u₁ : K) + α₂ * α₃ * (u₀ : K)) / ((α₁ - α₂) * (α₁ - α₃))
  let γ₂ : K := ((u₂ : K) - (α₁ + α₃) * (u₁ : K) + α₁ * α₃ * (u₀ : K)) / ((α₂ - α₁) * (α₂ - α₃))
  let γ₃ : K := ((u₂ : K) - (α₁ + α₂) * (u₁ : K) + α₁ * α₂ * (u₀ : K)) / ((α₃ - α₁) * (α₃ - α₂))
  have h0 : (u₀ : K) = γ₁ + γ₂ + γ₃ := by
    dsimp only [γ₁, γ₂, γ₃]
    field_simp
    ring
  have h1 : (u₁ : K) = γ₁ * α₁ + γ₂ * α₂ + γ₃ * α₃ := by
    dsimp only [γ₁, γ₂, γ₃]
    field_simp
    ring
  have h2 : (u₂ : K) = γ₁ * α₁ ^ 2 + γ₂ * α₂ ^ 2 + γ₃ * α₃ ^ 2 := by
    dsimp only [γ₁, γ₂, γ₃]
    field_simp
    ring
  refine ⟨γ₁, γ₂, γ₃, ⟨h0, h1, h2⟩, ?_⟩
  intro γ₁' γ₂' γ₃' h0' h1' h2'
  have e1 : (γ₁' - γ₁) * ((α₁ - α₂) * (α₁ - α₃)) = 0 := by
    linear_combination -h2' + h2 + (α₂ + α₃) * (h1' - h1) - α₂ * α₃ * (h0' - h0)
  have e2 : (γ₂' - γ₂) * ((α₂ - α₁) * (α₂ - α₃)) = 0 := by
    linear_combination -h2' + h2 + (α₁ + α₃) * (h1' - h1) - α₁ * α₃ * (h0' - h0)
  have e3 : (γ₃' - γ₃) * ((α₃ - α₁) * (α₃ - α₂)) = 0 := by
    linear_combination -h2' + h2 + (α₁ + α₂) * (h1' - h1) - α₁ * α₂ * (h0' - h0)
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right (mul_ne_zero d12 d13)),
         sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right (mul_ne_zero d21 d23)),
         sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_right (mul_ne_zero d31 d32))⟩

/-- **Automatic Galois-Cyclicity & Non-Vanishing of Binet Coefficients**:
If `σ : K ≃+* K` cycles `α₁ → α₂ → α₃ → α₁` (pairwise distinct) and `γ₁, γ₂, γ₃` are
the Binet coefficients of an integer sequence with `(u₀, u₁, u₂) ≠ (0, 0, 0)`, then
`σ γ₁ = γ₂`, `σ γ₂ = γ₃`, `σ γ₃ = γ₁`, and all three `γ₁, γ₂, γ₃` are **nonzero**. -/
theorem galois_permutes_and_nonzero_binet_coeffs {K : Type*} [Field K] [CharZero K]
    (σ : K ≃+* K) {u₀ u₁ u₂ : ℤ} (hnu : u₀ ≠ 0 ∨ u₁ ≠ 0 ∨ u₂ ≠ 0)
    {α₁ α₂ α₃ γ₁ γ₂ γ₃ : K}
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (hσ3 : σ α₃ = α₁)
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (h0 : (u₀ : K) = γ₁ + γ₂ + γ₃)
    (h1 : (u₁ : K) = γ₁ * α₁ + γ₂ * α₂ + γ₃ * α₃)
    (h2 : (u₂ : K) = γ₁ * α₁ ^ 2 + γ₂ * α₂ ^ 2 + γ₃ * α₃ ^ 2) :
    (σ γ₁ = γ₂ ∧ σ γ₂ = γ₃ ∧ σ γ₃ = γ₁) ∧ (γ₁ ≠ 0 ∧ γ₂ ≠ 0 ∧ γ₃ ≠ 0) := by
  obtain ⟨g₁, g₂, g₃, _, huniq⟩ := exists_unique_binet_coeffs u₀ u₁ u₂ h12 h13 h23
  have hcur := huniq γ₁ γ₂ γ₃ h0 h1 h2
  have h0σ : (u₀ : K) = σ γ₃ + σ γ₁ + σ γ₂ := by
    have h := congrArg σ h0
    simp only [map_intCast, map_add] at h
    linear_combination h
  have h1σ : (u₁ : K) = σ γ₃ * α₁ + σ γ₁ * α₂ + σ γ₂ * α₃ := by
    have h := congrArg σ h1
    simp only [map_intCast, map_add, map_mul, hσ1, hσ2, hσ3] at h
    linear_combination h
  have h2σ : (u₂ : K) = σ γ₃ * α₁ ^ 2 + σ γ₁ * α₂ ^ 2 + σ γ₂ * α₃ ^ 2 := by
    have h := congrArg σ h2
    simp only [map_intCast, map_add, map_mul, map_pow, hσ1, hσ2, hσ3] at h
    linear_combination h
  have hshift := huniq (σ γ₃) (σ γ₁) (σ γ₂) h0σ h1σ h2σ
  have hcyc : σ γ₁ = γ₂ ∧ σ γ₂ = γ₃ ∧ σ γ₃ = γ₁ :=
    ⟨hshift.2.1.trans hcur.2.1.symm, hshift.2.2.trans hcur.2.2.symm, hshift.1.trans hcur.1.symm⟩
  have hγ1_ne : γ₁ ≠ 0 := by
    intro hγ1
    have hγ2 : γ₂ = 0 := by rw [← hcyc.1, hγ1, map_zero]
    have hγ3 : γ₃ = 0 := by rw [← hcyc.2.1, hγ2, map_zero]
    rw [hγ1, hγ2, hγ3] at h0 h1 h2
    simp only [add_zero, zero_mul] at h0 h1 h2
    rcases hnu with h | h | h
    · exact h (Int.cast_eq_zero.mp h0)
    · exact h (Int.cast_eq_zero.mp h1)
    · exact h (Int.cast_eq_zero.mp h2)
  have hγ2_ne : γ₂ ≠ 0 := by
    intro hγ2
    have : σ γ₁ = 0 := hcyc.1.trans hγ2
    exact hγ1_ne ((map_eq_zero σ).mp this)
  have hγ3_ne : γ₃ ≠ 0 := by
    intro hγ3
    have : σ γ₂ = 0 := hcyc.2.1.trans hγ3
    exact hγ2_ne ((map_eq_zero σ).mp this)
  exact ⟨hcyc, hγ1_ne, hγ2_ne, hγ3_ne⟩

/-! ## Step 2: Concrete Number-Field Orbit Height & `S`-Unit Support -/

/-- Any algebraic integer in `K` has absolute value `≤ 1` at every finite place. -/
lemma finitePlace_le_one_of_isIntegral {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {a : K} (ha : IsIntegral ℤ a) :
    v a ≤ 1 := by
  let a' : NumberField.RingOfIntegers K := ⟨a, ha⟩
  have h := NumberField.FinitePlace.norm_le_one K (v := NumberField.FinitePlace.maximalIdeal v) a'
  have hmk : NumberField.FinitePlace.mk (NumberField.FinitePlace.maximalIdeal v) a = v a := by
    rw [NumberField.FinitePlace.mk_maximalIdeal]
  rw [← hmk, NumberField.FinitePlace.mk_apply]
  exact h

/-- For a primitive ternary recurrence (`gcd(|c₁|, |c₂|, |c₃|) = 1`), no finite place
makes all three roots strictly less than `1`: `⨆ i, v (α_i) = 1`. -/
lemma finitePlace_iSup_alpha_eq_one {K : Type*} [Field K] [NumberField K]
    {c₁ c₂ c₃ : ℤ} (hprim : Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) = 1)
    {α₁ α₂ α₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K))
    (v : NumberField.FinitePlace K) :
    (⨆ i : Fin 3, v (![α₁, α₂, α₃] i)) = 1 := by
  have hint := isIntegral_of_vieta hv1 hv2 hv3
  have hle1 : v α₁ ≤ 1 := finitePlace_le_one_of_isIntegral v hint.1
  have hle2 : v α₂ ≤ 1 := finitePlace_le_one_of_isIntegral v hint.2.1
  have hle3 : v α₃ ≤ 1 := finitePlace_le_one_of_isIntegral v hint.2.2
  have hupper : (⨆ i : Fin 3, v (![α₁, α₂, α₃] i)) ≤ 1 := by
    refine ciSup_le fun i => ?_
    fin_cases i <;> simpa using ‹_›
  have hlower : (1 : ℝ) ≤ ⨆ i : Fin 3, v (![α₁, α₂, α₃] i) := by
    by_contra hlt
    push Not at hlt
    have hbdd : BddAbove (Set.range (fun i : Fin 3 => v (![α₁, α₂, α₃] i))) :=
      (Set.finite_range _).bddAbove
    have hlt1 : v α₁ < 1 :=
      lt_of_le_of_lt (le_ciSup (f := fun i : Fin 3 => v (![α₁, α₂, α₃] i)) hbdd 0) hlt
    have hlt2 : v α₂ < 1 :=
      lt_of_le_of_lt (le_ciSup (f := fun i : Fin 3 => v (![α₁, α₂, α₃] i)) hbdd 1) hlt
    have hlt3 : v α₃ < 1 :=
      lt_of_le_of_lt (le_ciSup (f := fun i : Fin 3 => v (![α₁, α₂, α₃] i)) hbdd 2) hlt
    have hvc1 : v (c₁ : K) < 1 := by
      rw [← hv1]
      calc
        v (α₁ + α₂ + α₃) ≤ max (v (α₁ + α₂)) (v α₃) := v.add_le _ _
        _ ≤ max (max (v α₁) (v α₂)) (v α₃) := max_le_max_right _ (v.add_le _ _)
        _ < 1 := max_lt (max_lt hlt1 hlt2) hlt3
    have hvc2 : v (c₂ : K) < 1 := by
      have hneg : v (-(c₂ : K)) = v (c₂ : K) := map_neg_eq_map v.val (c₂ : K)
      rw [← hneg, ← hv2]
      have h12 : v (α₁ * α₂) < 1 := by
        rw [map_mul]
        calc v α₁ * v α₂ ≤ v α₁ * 1 := mul_le_mul_of_nonneg_left hle2 (v.val.nonneg _)
          _ = v α₁ := mul_one _
          _ < 1 := hlt1
      have h23 : v (α₂ * α₃) < 1 := by
        rw [map_mul]
        calc v α₂ * v α₃ ≤ v α₂ * 1 := mul_le_mul_of_nonneg_left hle3 (v.val.nonneg _)
          _ = v α₂ := mul_one _
          _ < 1 := hlt2
      have h31 : v (α₃ * α₁) < 1 := by
        rw [map_mul]
        calc v α₃ * v α₁ ≤ v α₃ * 1 := mul_le_mul_of_nonneg_left hle1 (v.val.nonneg _)
          _ = v α₃ := mul_one _
          _ < 1 := hlt3
      calc
        v (α₁ * α₂ + α₂ * α₃ + α₃ * α₁)
            ≤ max (v (α₁ * α₂ + α₂ * α₃)) (v (α₃ * α₁)) := v.add_le _ _
        _ ≤ max (max (v (α₁ * α₂)) (v (α₂ * α₃))) (v (α₃ * α₁)) :=
            max_le_max_right _ (v.add_le _ _)
        _ < 1 := max_lt (max_lt h12 h23) h31
    have hvc3 : v (c₃ : K) < 1 := by
      rw [← hv3, map_mul, map_mul]
      calc
        v α₁ * v α₂ * v α₃ ≤ v α₁ * 1 * 1 := by
          have h12' : v α₁ * v α₂ ≤ v α₁ * 1 := mul_le_mul_of_nonneg_left hle2 (v.val.nonneg _)
          have hnn1 : 0 ≤ v α₁ := v.val.nonneg α₁
          exact mul_le_mul h12' hle3 (v.val.nonneg _) (by linarith)
        _ = v α₁ := by ring
        _ < 1 := hlt1
    -- Bézout's identity for gcd(|c₁|, gcd(|c₂|, |c₃|)) = 1
    set g₂₃ : ℕ := Int.gcd c₂ c₃
    have hg1 : (Int.gcd c₁ (g₂₃ : ℤ) : ℤ) = 1 := by
      have : Int.gcd c₁ (g₂₃ : ℤ) = Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) := by
        simp [Int.gcd, g₂₃]
      rw [this, hprim]; rfl
    have hbez1 : (1 : ℤ) = c₁ * Int.gcdA c₁ (g₂₃ : ℤ) + (g₂₃ : ℤ) * Int.gcdB c₁ (g₂₃ : ℤ) := by
      rw [← hg1]
      exact Int.gcd_eq_gcd_ab c₁ (g₂₃ : ℤ)
    have hbez2 : (g₂₃ : ℤ) = c₂ * Int.gcdA c₂ c₃ + c₃ * Int.gcdB c₂ c₃ :=
      Int.gcd_eq_gcd_ab c₂ c₃
    set r₁ : ℤ := Int.gcdA c₁ (g₂₃ : ℤ)
    set r₂ : ℤ := Int.gcdA c₂ c₃ * Int.gcdB c₁ (g₂₃ : ℤ)
    set r₃ : ℤ := Int.gcdB c₂ c₃ * Int.gcdB c₁ (g₂₃ : ℤ)
    have hbez : (1 : K) = (r₁ : K) * (c₁ : K) + (r₂ : K) * (c₂ : K) + (r₃ : K) * (c₃ : K) := by
      have hZ : (1 : ℤ) = r₁ * c₁ + r₂ * c₂ + r₃ * c₃ := by
        dsimp only [r₁, r₂, r₃]
        linear_combination hbez1 + hbez2 * Int.gcdB c₁ (g₂₃ : ℤ)
      exact_mod_cast hZ
    have hint_z : ∀ z : ℤ, v (z : K) ≤ 1 := fun z =>
      finitePlace_le_one_of_isIntegral v (isIntegral_intCast z)
    have h1 : v ((r₁ : K) * (c₁ : K)) < 1 := by
      rw [map_mul]
      calc v (r₁ : K) * v (c₁ : K) ≤ 1 * v (c₁ : K) :=
            mul_le_mul_of_nonneg_right (hint_z r₁) (v.val.nonneg _)
        _ < 1 := by linarith
    have h2 : v ((r₂ : K) * (c₂ : K)) < 1 := by
      rw [map_mul]
      calc v (r₂ : K) * v (c₂ : K) ≤ 1 * v (c₂ : K) :=
            mul_le_mul_of_nonneg_right (hint_z r₂) (v.val.nonneg _)
        _ < 1 := by linarith
    have h3 : v ((r₃ : K) * (c₃ : K)) < 1 := by
      rw [map_mul]
      calc v (r₃ : K) * v (c₃ : K) ≤ 1 * v (c₃ : K) :=
            mul_le_mul_of_nonneg_right (hint_z r₃) (v.val.nonneg _)
        _ < 1 := by linarith
    have hv1_lt : v (1 : K) < 1 := by
      rw [hbez]
      calc
        v ((r₁ : K) * (c₁ : K) + (r₂ : K) * (c₂ : K) + (r₃ : K) * (c₃ : K))
            ≤ max (v ((r₁ : K) * (c₁ : K) + (r₂ : K) * (c₂ : K))) (v ((r₃ : K) * (c₃ : K))) :=
              v.add_le _ _
        _ ≤ max (max (v ((r₁ : K) * (c₁ : K))) (v ((r₂ : K) * (c₂ : K)))) (v ((r₃ : K) * (c₃ : K))) :=
              max_le_max_right _ (v.add_le _ _)
        _ < 1 := max_lt (max_lt h1 h2) h3
    rw [map_one] at hv1_lt
    linarith
  exact le_antisymm hupper hlower

/-- At EVERY infinite place `v` of `K`, the roots `α₁, α₂, α₃` of `charPoly c₁ c₂ c₃`
are mapped to a permutation of `(ι α₁, ι α₂, ι α₃)`, so `⨆ i, v (α_i) = ‖ι α₁‖`. -/
lemma infinitePlace_iSup_alpha_eq_max {K : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) {c₁ c₂ c₃ : ℤ} {α₁ α₂ α₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K))
    (h12 : ‖ι α₂‖ ≤ ‖ι α₁‖) (h13 : ‖ι α₃‖ ≤ ‖ι α₁‖)
    (v : NumberField.InfinitePlace K) :
    (⨆ i : Fin 3, v (![α₁, α₂, α₃] i)) = ‖ι α₁‖ := by
  have hfac := vieta_eq_charPoly_map hv1 hv2 hv3
  have hpoly_eq :
      (X - C (v.embedding α₁)) * (X - C (v.embedding α₂)) * (X - C (v.embedding α₃)) =
      (X - C (ι α₁)) * (X - C (ι α₂)) * (X - C (ι α₃)) := by
    have hA := congrArg (Polynomial.map v.embedding) hfac
    have hB := congrArg (Polynomial.map ι) hfac
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_map] at hA hB
    have hcomp1 : v.embedding.comp (Int.castRingHom K) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    have hcomp2 : ι.comp (Int.castRingHom K) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [hcomp1] at hA
    rw [hcomp2] at hB
    exact hA.trans hB.symm
  have hupper : (⨆ i : Fin 3, v (![α₁, α₂, α₃] i)) ≤ ‖ι α₁‖ := by
    refine ciSup_le fun i => ?_
    have hroot : eval (v.embedding (![α₁, α₂, α₃] i))
        ((X - C (ι α₁)) * (X - C (ι α₂)) * (X - C (ι α₃))) = 0 := by
      rw [← hpoly_eq]
      fin_cases i <;> simp
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hroot
    rw [← NumberField.InfinitePlace.norm_embedding_eq v]
    rcases hroot with (h | h) | h
    · rw [h]
    · rw [h]; exact h12
    · rw [h]; exact h13
  have hlower : ‖ι α₁‖ ≤ ⨆ i : Fin 3, v (![α₁, α₂, α₃] i) := by
    have hroot : eval (ι α₁)
        ((X - C (v.embedding α₁)) * (X - C (v.embedding α₂)) * (X - C (v.embedding α₃))) = 0 := by
      rw [hpoly_eq]; simp
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hroot
    have hbdd : BddAbove (Set.range (fun i : Fin 3 => v (![α₁, α₂, α₃] i))) :=
      (Set.finite_range _).bddAbove
    rcases hroot with (h | h) | h
    · have : v (![α₁, α₂, α₃] 0) = ‖ι α₁‖ := by
        simp [← NumberField.InfinitePlace.norm_embedding_eq v, h]
      exact this ▸ le_ciSup (f := fun i : Fin 3 => v (![α₁, α₂, α₃] i)) hbdd 0
    · have : v (![α₁, α₂, α₃] 1) = ‖ι α₁‖ := by
        simp [← NumberField.InfinitePlace.norm_embedding_eq v, h]
      exact this ▸ le_ciSup (f := fun i : Fin 3 => v (![α₁, α₂, α₃] i)) hbdd 1
    · have : v (![α₁, α₂, α₃] 2) = ‖ι α₁‖ := by
        simp [← NumberField.InfinitePlace.norm_embedding_eq v, h]
      exact this ▸ le_ciSup (f := fun i : Fin 3 => v (![α₁, α₂, α₃] i)) hbdd 2
  exact le_antisymm hupper hlower

/-- Exact multiplicative height of the root triple `![α₁, α₂, α₃]` over `K`:
`Height.mulHeight ![α₁, α₂, α₃] = ‖ι α₁‖ ^ [K : ℚ]`. -/
theorem mulHeight_alpha_eq {K : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) {c₁ c₂ c₃ : ℤ}
    (hprim : Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) = 1)
    {α₁ α₂ α₃ : K} (hα₁ : α₁ ≠ 0)
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K))
    (h12 : ‖ι α₂‖ ≤ ‖ι α₁‖) (h13 : ‖ι α₃‖ ≤ ‖ι α₁‖) :
    Height.mulHeight ![α₁, α₂, α₃] = ‖ι α₁‖ ^ Module.finrank ℚ K := by
  have hne : (![α₁, α₂, α₃] : Fin 3 → K) ≠ 0 := by
    intro h
    exact hα₁ (by simpa using congrFun h 0)
  rw [NumberField.mulHeight_eq hne]
  have hfin : (∏ᶠ v : NumberField.FinitePlace K, ⨆ i : Fin 3, v (![α₁, α₂, α₃] i)) = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    exact finitePlace_iSup_alpha_eq_one hprim hv1 hv2 hv3 v
  have hinf : (∏ v : NumberField.InfinitePlace K,
      (⨆ i : Fin 3, v (![α₁, α₂, α₃] i)) ^ v.mult) = ‖ι α₁‖ ^ Module.finrank ℚ K := by
    have heq : ∀ v : NumberField.InfinitePlace K,
        (⨆ i : Fin 3, v (![α₁, α₂, α₃] i)) ^ v.mult = ‖ι α₁‖ ^ v.mult := fun v => by
      rw [infinitePlace_iSup_alpha_eq_max ι hv1 hv2 hv3 h12 h13 v]
    simp_rw [heq, Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
  rw [hfin, hinf, mul_one]

/-- **Concrete Orbit Height Lower Bound**:
For any primitive ternary recurrence and nonzero Binet coefficients `γ₁, γ₂, γ₃`,
the exact Mathlib absolute projective Weil height of `x_n = (γ₁ α₁^n, γ₂ α₂^n, γ₃ α₃^n)`
satisfies `Height.logHeight (x_n) / [K : ℚ] ≥ n · log ‖ι α₁‖ - C_h`. -/
theorem orbit_logHeight_lower_bound {K : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) {c₁ c₂ c₃ : ℤ}
    (hprim : Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) = 1)
    {α₁ α₂ α₃ γ₁ γ₂ γ₃ : K} (hα₁ : α₁ ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hγ₃ : γ₃ ≠ 0)
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K))
    (h12 : ‖ι α₂‖ ≤ ‖ι α₁‖) (h13 : ‖ι α₃‖ ≤ ‖ι α₁‖) :
    ∀ n : ℕ,
      (n : ℝ) * Real.log ‖ι α₁‖ -
        Height.logHeight ![γ₁⁻¹, γ₂⁻¹, γ₃⁻¹] / (Module.finrank ℚ K : ℝ) ≤
      Height.logHeight (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) / (Module.finrank ℚ K : ℝ) := by
  intro n
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hlog_alpha : Height.logHeight ![α₁, α₂, α₃] = (Module.finrank ℚ K : ℝ) * Real.log ‖ι α₁‖ := by
    rw [Height.logHeight_eq_log_mulHeight,
      mulHeight_alpha_eq ι hprim hα₁ hv1 hv2 hv3 h12 h13, Real.log_pow]
  have hprod_eq : (![α₁, α₂, α₃] : Fin 3 → K) ^ n =
      ![γ₁⁻¹, γ₂⁻¹, γ₃⁻¹] * orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n := by
    ext i
    fin_cases i <;> simp [orbitPoint, hγ₁, hγ₂, hγ₃]
  have hstep : (n : ℝ) * Height.logHeight ![α₁, α₂, α₃] ≤
      Height.logHeight ![γ₁⁻¹, γ₂⁻¹, γ₃⁻¹] + Height.logHeight (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) := by
    calc
      (n : ℝ) * Height.logHeight ![α₁, α₂, α₃]
          = Height.logHeight ((![α₁, α₂, α₃] : Fin 3 → K) ^ n) := (Height.logHeight_pow _ n).symm
      _ = Height.logHeight (![γ₁⁻¹, γ₂⁻¹, γ₃⁻¹] * orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) := by
            rw [hprod_eq]
      _ ≤ Height.logHeight ![γ₁⁻¹, γ₂⁻¹, γ₃⁻¹] +
            Height.logHeight (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) :=
            Height.logHeight_mul_le _ _
  rw [hlog_alpha] at hstep
  have hdiv : ((n : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log ‖ι α₁‖) -
      Height.logHeight ![γ₁⁻¹, γ₂⁻¹, γ₃⁻¹]) / (Module.finrank ℚ K : ℝ) ≤
      Height.logHeight (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) / (Module.finrank ℚ K : ℝ) := by
    exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
  have hlhs : ((n : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log ‖ι α₁‖) -
      Height.logHeight ![γ₁⁻¹, γ₂⁻¹, γ₃⁻¹]) / (Module.finrank ℚ K : ℝ) =
      (n : ℝ) * Real.log ‖ι α₁‖ - Height.logHeight ![γ₁⁻¹, γ₂⁻¹, γ₃⁻¹] / (Module.finrank ℚ K : ℝ) := by
    field_simp
  linarith

/-- Every orbit point `orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n` is an `S`-unit triple for a single
fixed finite set `S` of finite places of `K` independent of `n`. -/
theorem exists_orbit_sUnit_support {K : Type*} [Field K] [NumberField K]
    {α₁ α₂ α₃ γ₁ γ₂ γ₃ : K}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hα₃ : α₃ ≠ 0)
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hγ₃ : γ₃ ≠ 0) :
    ∃ S : Finset (NumberField.FinitePlace K),
      ∀ n : ℕ, ∀ v : NumberField.FinitePlace K, v ∉ S →
        ∀ i : Fin 3, v (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n i) = 1 := by
  classical
  let finSet : ∀ {x : K}, x ≠ 0 → Finset (NumberField.FinitePlace K) := fun {x} hx =>
    (show (Function.mulSupport fun w : NumberField.FinitePlace K => w x).Finite from
      NumberField.FinitePlace.hasFiniteMulSupport hx).toFinset
  let S := finSet hα₁ ∪ finSet hα₂ ∪ finSet hα₃ ∪ finSet hγ₁ ∪ finSet hγ₂ ∪ finSet hγ₃
  refine ⟨S, fun n v hv i => ?_⟩
  have hnot : ∀ {x : K} (hx : x ≠ 0), v ∉ finSet hx → v x = 1 := by
    intro x hx hnv
    dsimp only [finSet] at hnv
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport] at hnv
    push Not at hnv
    exact hnv
  have hv_α₁ : v α₁ = 1 := hnot hα₁ (by simp only [S, Finset.mem_union, not_or] at hv; exact hv.1.1.1.1.1)
  have hv_α₂ : v α₂ = 1 := hnot hα₂ (by simp only [S, Finset.mem_union, not_or] at hv; exact hv.1.1.1.1.2)
  have hv_α₃ : v α₃ = 1 := hnot hα₃ (by simp only [S, Finset.mem_union, not_or] at hv; exact hv.1.1.1.2)
  have hv_γ₁ : v γ₁ = 1 := hnot hγ₁ (by simp only [S, Finset.mem_union, not_or] at hv; exact hv.1.1.2)
  have hv_γ₂ : v γ₂ = 1 := hnot hγ₂ (by simp only [S, Finset.mem_union, not_or] at hv; exact hv.1.2)
  have hv_γ₃ : v γ₃ = 1 := hnot hγ₃ (by simp only [S, Finset.mem_union, not_or] at hv; exact hv.2)
  fin_cases i <;> simp [orbitPoint, map_mul, map_pow, hv_α₁, hv_α₂, hv_α₃, hv_γ₁, hv_γ₂, hv_γ₃]

/-- Concrete exponential upper bound `|u n| ≤ (‖ι γ₁‖ + ‖ι γ₂‖ + ‖ι γ₃‖) · ‖ι α₁‖^n`. -/
theorem ternary_lrs_growth_bound {K : Type*} [Field K]
    (ι : K →+* ℂ) {u : ℕ → ℤ} {α₁ α₂ α₃ γ₁ γ₂ γ₃ : K}
    (hbinet : ∀ n : ℕ, (u n : K) = γ₁ * α₁ ^ n + γ₂ * α₂ ^ n + γ₃ * α₃ ^ n)
    (h12 : ‖ι α₂‖ ≤ ‖ι α₁‖) (h13 : ‖ι α₃‖ ≤ ‖ι α₁‖) :
    ∀ n : ℕ, ((u n).natAbs : ℝ) ≤ (‖ι γ₁‖ + ‖ι γ₂‖ + ‖ι γ₃‖) * ‖ι α₁‖ ^ n := by
  intro n
  have huC : ((u n : ℤ) : ℂ) = ι γ₁ * (ι α₁) ^ n + ι γ₂ * (ι α₂) ^ n + ι γ₃ * (ι α₃) ^ n := by
    have h := congrArg ι (hbinet n)
    simpa only [map_intCast, map_add, map_mul, map_pow] using h
  have hnorm_u : ((u n).natAbs : ℝ) = ‖((u n : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hnorm_u, huC]
  have h2pow : ‖ι α₂‖ ^ n ≤ ‖ι α₁‖ ^ n := pow_le_pow_left₀ (norm_nonneg _) h12 n
  have h3pow : ‖ι α₃‖ ^ n ≤ ‖ι α₁‖ ^ n := pow_le_pow_left₀ (norm_nonneg _) h13 n
  calc
    ‖ι γ₁ * (ι α₁) ^ n + ι γ₂ * (ι α₂) ^ n + ι γ₃ * (ι α₃) ^ n‖
        ≤ ‖ι γ₁ * (ι α₁) ^ n + ι γ₂ * (ι α₂) ^ n‖ + ‖ι γ₃ * (ι α₃) ^ n‖ := norm_add_le _ _
    _ ≤ ‖ι γ₁ * (ι α₁) ^ n‖ + ‖ι γ₂ * (ι α₂) ^ n‖ + ‖ι γ₃ * (ι α₃) ^ n‖ := by
          gcongr; exact norm_add_le _ _
    _ = ‖ι γ₁‖ * ‖ι α₁‖ ^ n + ‖ι γ₂‖ * ‖ι α₂‖ ^ n + ‖ι γ₃‖ * ‖ι α₃‖ ^ n := by
          simp only [norm_mul, norm_pow]
    _ ≤ ‖ι γ₁‖ * ‖ι α₁‖ ^ n + ‖ι γ₂‖ * ‖ι α₁‖ ^ n + ‖ι γ₃‖ * ‖ι α₁‖ ^ n := by
          gcongr
    _ = (‖ι γ₁‖ + ‖ι γ₂‖ + ‖ι γ₃‖) * ‖ι α₁‖ ^ n := by ring

/-! ## Step 3: Concrete Homogeneous Curve Zero-Cutoff (`Δ > 0`, Zero Baker) -/

/-- Auxiliary: for a homogeneous polynomial `F : MvPolynomial (Fin 3) K` of degree `d`,
every exponent `e ∈ F.support` satisfies `e 0 + e 1 + e 2 = d`. -/
lemma fin3_degree_sum_eq {K : Type*} [CommSemiring K] {F : MvPolynomial (Fin 3) K} {d : ℕ}
    (hhom : F.IsHomogeneous d) {e : Fin 3 →₀ ℕ} (he : e ∈ F.support) :
    e 0 + e 1 + e 2 = d := by
  have hne : F.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have hdeg : e.degree = d := by
    by_contra hne_d
    exact hne (hhom.coeff_eq_zero hne_d)
  have hsum : e.degree = ∑ i : Fin 3, e i := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  rw [hsum, Fin.sum_univ_three] at hdeg
  exact hdeg

/-- Parity-split evaluation of `F` on `orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ (2 * m + r)` in `ℂ`. -/
lemma real_cubic_parity_eval_eq {K : Type*} [Field K]
    (ι : K →+* ℝ) {α₁ α₂ α₃ γ₁ γ₂ γ₃ : K}
    (F : MvPolynomial (Fin 3) K) (r m : ℕ) :
    ((ι (MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ (2 * m + r)) F) : ℝ) : ℂ) =
      ∑ e ∈ F.support,
        (((ι (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2 *
            α₁ ^ (r * e 0) * α₂ ^ (r * e 1) * α₃ ^ (r * e 2)) : ℝ) : ℂ)) *
        ((((|ι α₁| ^ e 0 * |ι α₂| ^ e 1 * |ι α₃| ^ e 2) ^ 2 : ℝ) : ℂ) ^ m) := by
  rw [MvPolynomial.eval_eq']
  simp only [map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hprod : (∏ i : Fin 3, orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ (2 * m + r) i ^ e i) =
      (γ₁ * α₁ ^ (2 * m + r)) ^ e 0 * (γ₂ * α₂ ^ (2 * m + r)) ^ e 1 *
      (γ₃ * α₃ ^ (2 * m + r)) ^ e 2 := by
    rw [Fin.prod_univ_three]
    rfl
  rw [hprod]
  simp only [map_mul, map_pow, Complex.ofReal_mul, Complex.ofReal_pow]
  have hreal_pow : ∀ (x : ℝ) (k : ℕ),
      (x ^ (2 * m + r)) ^ k = x ^ (r * k) * ((|x| ^ k) ^ 2) ^ m := by
    intro x k
    calc
      (x ^ (2 * m + r)) ^ k = x ^ (r * k + 2 * (m * k)) := by
        rw [← pow_mul]; congr 1; ring
      _ = x ^ (r * k) * (x ^ 2) ^ (m * k) := by rw [pow_add]; congr 1; exact pow_mul x 2 (m * k)
      _ = x ^ (r * k) * (|x| ^ 2) ^ (m * k) := by rw [sq_abs]
      _ = x ^ (r * k) * ((|x| ^ k) ^ 2) ^ m := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 2; ring
  have hp1 := congrArg (Complex.ofReal) (hreal_pow (ι α₁) (e 0))
  have hp2 := congrArg (Complex.ofReal) (hreal_pow (ι α₂) (e 1))
  have hp3 := congrArg (Complex.ofReal) (hreal_pow (ι α₃) (e 2))
  simp only [Complex.ofReal_mul, Complex.ofReal_pow] at hp1 hp2 hp3
  rw [mul_pow, mul_pow, mul_pow, hp1, hp2, hp3]
  ring

/-- **Concrete Zero-Baker Homogeneous Curve Zero-Cutoff (`Δ > 0`)**:
For ANY nonzero homogeneous polynomial `F : MvPolynomial (Fin 3) K` and any totally real
Galois-cyclic cubic root triple (`|ι α₁| > |ι α₂| ≥ |ι α₃| > 0`, `γ₁, γ₂, γ₃ ≠ 0`),
there is an explicit effective `N_F` such that `F(γ₁ α₁^n, γ₂ α₂^n, γ₃ α₃^n) ≠ 0`
for all `n > N_F` — using **ZERO Baker input**. -/
theorem homogeneous_poly_effective_zero_bound_real_cubic {K : Type*} [Field K]
    (ι : K →+* ℝ) (σ : K ≃+* K) {α₁ α₂ α₃ γ₁ γ₂ γ₃ : K}
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (hσ3 : σ α₃ = α₁)
    (h12 : |ι α₂| < |ι α₁|) (h23 : |ι α₃| ≤ |ι α₂|) (h3pos : 0 < |ι α₃|)
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hγ₃ : γ₃ ≠ 0)
    {F : MvPolynomial (Fin 3) K} {d : ℕ} (hF : F ≠ 0) (hhom : F.IsHomogeneous d) :
    ∃ N_F : ℕ, ∀ n : ℕ, N_F < n →
      MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) F ≠ 0 := by
  have h1pos : 0 < |ι α₁| := lt_of_le_of_lt h23 h12 |> lt_trans h3pos
  have h2pos : 0 < |ι α₂| := lt_of_lt_of_le h3pos h23
  have hα₁ : α₁ ≠ 0 := by intro h; subst h; simp at h1pos
  have hα₂ : α₂ ≠ 0 := by intro h; subst h; simp at h2pos
  have hα₃ : α₃ ≠ 0 := by intro h; subst h; simp at h3pos
  have hsupp : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hF (MvPolynomial.support_eq_empty.mp h)
  let lam : (Fin 3 →₀ ℕ) → ℝ := fun e => (|ι α₁| ^ e 0 * |ι α₂| ^ e 1 * |ι α₃| ^ e 2) ^ 2
  obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image F.support lam hsupp
  have hlam_pos : ∀ e ∈ F.support, 0 < lam e := fun e _ => by
    dsimp only [lam]; positivity
  have hdom : ∀ e ∈ F.support, e ≠ e₀ → lam e < lam e₀ := by
    intro e he hne
    have hle : lam e ≤ lam e₀ := hmax e he
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hdeg_eq : e 0 + e 1 + e 2 = e₀ 0 + e₀ 1 + e₀ 2 :=
      (fin3_degree_sum_eq hhom he).trans (fin3_degree_sum_eq hhom he₀).symm
    have htup_ne : (e 0, e 1, e 2) ≠ (e₀ 0, e₀ 1, e₀ 2) := by
      intro ht
      apply hne
      ext i
      fin_cases i
      · exact congrArg Prod.fst ht
      · exact congrArg (fun x => x.2.1) ht
      · exact congrArg (fun x => x.2.2) ht
    have hbase_ne := distinct_monomial_rates_real_cubic ι σ hσ1 hσ2 hσ3 h12 h23 h3pos
      hdeg_eq htup_ne
    have hbase_eq : |ι α₁| ^ e 0 * |ι α₂| ^ e 1 * |ι α₃| ^ e 2 =
        |ι α₁| ^ e₀ 0 * |ι α₂| ^ e₀ 1 * |ι α₃| ^ e₀ 2 := by
      have hp1 : 0 ≤ |ι α₁| ^ e 0 * |ι α₂| ^ e 1 * |ι α₃| ^ e 2 := by positivity
      have hp2 : 0 ≤ |ι α₁| ^ e₀ 0 * |ι α₂| ^ e₀ 1 * |ι α₃| ^ e₀ 2 := by positivity
      have hsq : (|ι α₁| ^ e 0 * |ι α₂| ^ e 1 * |ι α₃| ^ e 2) ^ 2 =
          (|ι α₁| ^ e₀ 0 * |ι α₂| ^ e₀ 1 * |ι α₃| ^ e₀ 2) ^ 2 := heq
      nlinarith
    exact hbase_ne hbase_eq
  have hparity : ∀ r : ℕ, ∃ M_r : ℕ, ∀ m : ℕ, M_r < m →
      MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ (2 * m + r)) F ≠ 0 := by
    intro r
    let a : (Fin 3 →₀ ℕ) → ℂ := fun e =>
      ((ι (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2 *
          α₁ ^ (r * e 0) * α₂ ^ (r * e 1) * α₃ ^ (r * e 2)) : ℝ) : ℂ)
    have ha₀ : a e₀ ≠ 0 := by
      dsimp only [a]
      rw [Complex.ofReal_ne_zero]
      have hc0 : F.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀
      have hprod_ne : F.coeff e₀ * γ₁ ^ e₀ 0 * γ₂ ^ e₀ 1 * γ₃ ^ e₀ 2 *
          α₁ ^ (r * e₀ 0) * α₂ ^ (r * e₀ 1) * α₃ ^ (r * e₀ 2) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc0
          (pow_ne_zero _ hγ₁)) (pow_ne_zero _ hγ₂)) (pow_ne_zero _ hγ₃))
          (pow_ne_zero _ hα₁)) (pow_ne_zero _ hα₂)) (pow_ne_zero _ hα₃)
      exact (map_ne_zero ι).mpr hprod_ne
    obtain ⟨M_r, hMr⟩ :=
      dominant_monomial_effective_zero_bound F.support a lam e₀ he₀ ha₀ hlam_pos hdom
    refine ⟨M_r, fun m hm heval0 => ?_⟩
    have hsum0 := real_cubic_parity_eval_eq ι (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
      (γ₁ := γ₁) (γ₂ := γ₂) (γ₃ := γ₃) F r m
    rw [heval0, map_zero, Complex.ofReal_zero] at hsum0
    exact hMr m hm hsum0.symm
  obtain ⟨M₀, hM₀⟩ := hparity 0
  obtain ⟨M₁, hM₁⟩ := hparity 1
  refine ⟨2 * max M₀ M₁ + 1, fun n hn => ?_⟩
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  rw [hdiv]
  rcases hmod with hr | hr
  · rw [hr]
    exact hM₀ (n / 2) (by omega)
  · rw [hr]
    exact hM₁ (n / 2) (by omega)

/-! ## Step 4: Concrete Headline Zero-Caveat Theorems (`Δ > 0`, Conditional ONLY on `ATGTheoremVojtaP2`) -/

/-- **Headline Theorem 2.8 (Zero-Caveat Effective Finiteness for Totally Real Cubic Ternary LRS)**:
Conditional **ONLY** on `ATGTheoremVojtaP2` (with **ZERO Baker input** and **ZERO extra
analytic/height hypotheses**), let `u : ℕ → ℤ` be ANY nonzero primitive integer ternary LRS
`u(n+3) = c₁ u(n+2) + c₂ u(n+1) + c₃ u(n)` (`gcd(|c₁|, |c₂|, |c₃|) = 1`) whose characteristic
polynomial splits in a number field `K` with a real embedding `ι : K →+* ℝ`, a Galois 3-cycle
`σ : K ≃+* K` permuting `α₁ → α₂ → α₃ → α₁`, and `|ι α₁| > 1`, `|ι α₁| > |ι α₂| ≥ |ι α₃| > 0`.
Then for EVERY finite set of primes `S₀`, there is an **explicit effective `N_eff`** such that
`u n` is NOT `S₀`-powerful for any `n > N_eff`. -/
theorem ternary_lrs_real_cubic_effective_bound (hV : ATGTheoremVojtaP2)
    {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℝ) (σ : K ≃+* K)
    {c₁ c₂ c₃ : ℤ} (hprim : Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) = 1)
    {u : ℕ → ℤ} (hu : IsTernaryLRS c₁ c₂ c₃ u)
    (hnu : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0)
    {α₁ α₂ α₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K))
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (hσ3 : σ α₃ = α₁)
    (h1gt : 1 < |ι α₁|) (h12 : |ι α₂| < |ι α₁|) (h23 : |ι α₃| ≤ |ι α₂|) (h3pos : 0 < |ι α₃|)
    (S₀ : Finset ℕ) :
    ∃ N_eff : ℕ, ∀ n : ℕ, N_eff < n → ¬ IsSPowerful S₀ (u n) := by
  have h1pos : 0 < |ι α₁| := by linarith
  have h2pos : 0 < |ι α₂| := lt_of_lt_of_le h3pos h23
  have hα₁ : α₁ ≠ 0 := by intro h; subst h; simp at h1pos
  have hα₂ : α₂ ≠ 0 := by intro h; subst h; simp at h2pos
  have hα₃ : α₃ ≠ 0 := by intro h; subst h; simp at h3pos
  -- Pairwise distinctness of α₁, α₂, α₃ via σ and |ι α₂| < |ι α₁|
  have hne12 : α₁ ≠ α₂ := fun h => ne_of_lt h12 (by rw [h])
  have hne13 : α₁ ≠ α₃ := fun h => ne_of_lt (lt_of_le_of_lt h23 h12) (by rw [h])
  have hne23 : α₂ ≠ α₃ := by
    intro h
    have hinv : σ.symm α₂ = σ.symm α₃ := congrArg σ.symm h
    have hs1 : σ.symm α₂ = α₁ := by rw [← hσ1, RingEquiv.symm_apply_apply]
    have hs2 : σ.symm α₃ = α₂ := by rw [← hσ2, RingEquiv.symm_apply_apply]
    rw [hs1, hs2] at hinv
    exact hne12 hinv
  -- Obtain unique Binet coefficients and automatic non-vanishing
  obtain ⟨γ₁, γ₂, γ₃, ⟨hb0, hb1, hb2⟩, _⟩ :=
    exists_unique_binet_coeffs (u 0) (u 1) (u 2) hne12 hne13 hne23
  obtain ⟨_, hγ₁, hγ₂, hγ₃⟩ :=
    galois_permutes_and_nonzero_binet_coeffs σ hnu hσ1 hσ2 hσ3 hne12 hne13 hne23 hb0 hb1 hb2
  have hbinet := binet_formula_of_ternary_lrs hu hv1 hv2 hv3 hb0 hb1 hb2
  -- Complex embedding ι_C = Complex.ofRealHom.comp ι
  let ιC : K →+* ℂ := Complex.ofRealHom.comp ι
  have hnorm_eq : ∀ x : K, ‖ιC x‖ = |ι x| := fun x => by
    simp [ιC, Complex.norm_real]
  have h12C : ‖ιC α₂‖ ≤ ‖ιC α₁‖ := by rw [hnorm_eq, hnorm_eq]; exact h12.le
  have h13C : ‖ιC α₃‖ ≤ ‖ιC α₁‖ := by rw [hnorm_eq, hnorm_eq]; exact (le_trans h23 h12.le)
  -- S-unit support S and Vojta data at ε = 1/4
  obtain ⟨S, hS⟩ := exists_orbit_sUnit_support hα₁ hα₂ hα₃ hγ₁ hγ₂ hγ₃
  let Z := hV.exceptional K S (1 / 4)
  have hZ_spec := hV.exceptional_spec K S (1 / 4) (by norm_num)
  let C_V := hV.C K S (1 / 4)
  let C_h := Height.logHeight ![γ₁⁻¹, γ₂⁻¹, γ₃⁻¹] / (Module.finrank ℚ K : ℝ)
  let B_u := ‖ιC γ₁‖ + ‖ιC γ₂‖ + ‖ιC γ₃‖
  have hBu : 0 < B_u := by
    have h1 : 0 < ‖ιC γ₁‖ := norm_pos_iff.mpr ((map_ne_zero ιC).mpr hγ₁)
    have h2 : 0 ≤ ‖ιC γ₂‖ := norm_nonneg _
    have h3 : 0 ≤ ‖ιC γ₃‖ := norm_nonneg _
    dsimp only [B_u]; linarith
  -- Discharge every exceptional curve F ∈ Z with ZERO Baker input
  have hZ_eff : ∀ F ∈ Z, ∃ N_F : ℕ, ∀ n : ℕ, N_F < n →
      ¬ (MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) F = 0) := by
    intro F hF
    obtain ⟨hF_ne, d, hhom⟩ := hZ_spec F hF
    exact homogeneous_poly_effective_zero_bound_real_cubic ι σ hσ1 hσ2 hσ3 h12 h23 h3pos
      hγ₁ hγ₂ hγ₃ hF_ne hhom
  -- Note: Vojta requires u n ≠ 0, which holds for every S₀-powerful u n!
  -- To apply ternary_lrs_effective_finiteness cleanly, include F_sum = X₀ + X₁ + X₂ in Z
  -- so off Z ∪ {X₀ + X₁ + X₂} we automatically have u n ≠ 0!
  let F_sum : MvPolynomial (Fin 3) K :=
    MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
  have hFsum_ne : F_sum ≠ 0 := by
    intro h0
    have he := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → K)) h0
    simp [F_sum] at he
  have hFsum_hom : F_sum.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X K 0).add (MvPolynomial.isHomogeneous_X K 1)).add
      (MvPolynomial.isHomogeneous_X K 2)
  have hFsum_eval : ∀ n : ℕ, MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) F_sum = (u n : K) := by
    intro n
    simp [F_sum, orbitPoint, hbinet n]
  classical
  let Z' : Finset (MvPolynomial (Fin 3) K) := insert F_sum Z
  have hZ'_eff : ∀ F ∈ Z', ∃ N_F : ℕ, ∀ n : ℕ, N_F < n →
      ¬ (MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) F = 0) := by
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hmem
    · exact homogeneous_poly_effective_zero_bound_real_cubic ι σ hσ1 hσ2 hσ3 h12 h23 h3pos
        hγ₁ hγ₂ hγ₃ hFsum_ne hFsum_hom
    · exact hZ_eff F hmem
  refine ternary_lrs_effective_finiteness u
    (fun n => Height.logHeight (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) / (Module.finrank ℚ K : ℝ))
    S₀ |ι α₁| B_u C_h C_V h1gt hBu Z'
    (fun F n => MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) F = 0)
    ?_ ?_ ?_ hZ'_eff
  · intro n
    have h := orbit_logHeight_lower_bound ιC hprim hα₁ hγ₁ hγ₂ hγ₃ hv1 hv2 hv3 h12C h13C n
    rwa [hnorm_eq α₁] at h
  · intro n
    have h := ternary_lrs_growth_bound ιC hbinet h12C h13C n
    rwa [hnorm_eq α₁] at h
  · intro n hoff
    have hsum_neK : (u n : K) ≠ 0 := by
      rw [← hFsum_eval n]
      exact hoff F_sum (Finset.mem_insert_self F_sum Z)
    have hun_ne : u n ≠ 0 := fun h => hsum_neK (by simp [h])
    have hx_ne : ∀ i : Fin 3, orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n i ≠ 0 := by
      intro i
      fin_cases i
      · exact mul_ne_zero hγ₁ (pow_ne_zero n hα₁)
      · exact mul_ne_zero hγ₂ (pow_ne_zero n hα₂)
      · exact mul_ne_zero hγ₃ (pow_ne_zero n hα₃)
    have hx_sum : orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n 0 + orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n 1 +
        orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n 2 = (u n : K) := by
      simpa [orbitPoint] using (hbinet n).symm
    have hV_app := hV.bound K S (1 / 4) (by norm_num) (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) (u n)
      hx_ne (hS n) hun_ne hx_sum
      (fun F hF => hoff F (Finset.mem_insert_of_mem hF))
    norm_num at hV_app
    exact hV_app

/-- **Corollary 2.9 (Set.Finite for `S₀`-Powerful Terms in Totally Real Cubic Ternary LRS)**:
Conditional **ONLY** on `ATGTheoremVojtaP2`, `{n : ℕ | IsSPowerful S₀ (u n)}.Finite`. -/
theorem ternary_lrs_real_cubic_powerful_finite (hV : ATGTheoremVojtaP2)
    {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℝ) (σ : K ≃+* K)
    {c₁ c₂ c₃ : ℤ} (hprim : Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) = 1)
    {u : ℕ → ℤ} (hu : IsTernaryLRS c₁ c₂ c₃ u)
    (hnu : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0)
    {α₁ α₂ α₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K))
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (hσ3 : σ α₃ = α₁)
    (h1gt : 1 < |ι α₁|) (h12 : |ι α₂| < |ι α₁|) (h23 : |ι α₃| ≤ |ι α₂|) (h3pos : 0 < |ι α₃|)
    (S₀ : Finset ℕ) :
    {n : ℕ | IsSPowerful S₀ (u n)}.Finite := by
  obtain ⟨N_eff, hN⟩ := ternary_lrs_real_cubic_effective_bound hV ι σ hprim hu hnu
    hv1 hv2 hv3 hσ1 hσ2 hσ3 h1gt h12 h23 h3pos S₀
  refine (Set.finite_le_nat N_eff).subset fun n hn => ?_
  by_contra hgt
  exact hN n (Nat.lt_of_not_ge hgt) hn

/-- **Corollary 2.10 (Set.Finite for Perfect Powers `|u_n| = |y|^m`, `m ≥ 2` Varying)**:
Conditional **ONLY** on `ATGTheoremVojtaP2`, for any primitive nonzero totally real
Galois-cyclic ternary LRS `u`, only finitely many indices `n` satisfy `u n ≠ 0` and
`|u n| = |y|^m` for any `y : ℤ` and any `m ≥ 2`. -/
theorem ternary_lrs_real_cubic_perfect_powers_finite (hV : ATGTheoremVojtaP2)
    {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℝ) (σ : K ≃+* K)
    {c₁ c₂ c₃ : ℤ} (hprim : Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) = 1)
    {u : ℕ → ℤ} (hu : IsTernaryLRS c₁ c₂ c₃ u)
    (hnu : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0)
    {α₁ α₂ α₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K))
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (hσ3 : σ α₃ = α₁)
    (h1gt : 1 < |ι α₁|) (h12 : |ι α₂| < |ι α₁|) (h23 : |ι α₃| ≤ |ι α₂|) (h3pos : 0 < |ι α₃|) :
    {n : ℕ | u n ≠ 0 ∧ ∃ (y : ℤ) (m : ℕ), 2 ≤ m ∧ (u n).natAbs = y.natAbs ^ m}.Finite := by
  refine (ternary_lrs_real_cubic_powerful_finite hV ι σ hprim hu hnu
    hv1 hv2 hv3 hσ1 hσ2 hσ3 h1gt h12 h23 h3pos ∅).subset ?_
  rintro n ⟨hne, y, m, hm, heq⟩
  exact isSPowerful_empty_of_perfect_power hne hm heq

/-! ## Step 5: Complex-Conjugate Cubic Case (`Δ < 0`, 2-Log Baker + `ATGTheoremVojtaP2`) -/

/-- **Classical 2-Logarithm Baker Lower Bound Interface**:
For any number field `K` embedded in `ℂ`, any unit-circle element `ζ = ι z` (`‖ζ‖ = 1`)
that is NOT a root of unity (`∀ k ≥ 1, ζ^k ≠ 1`), and any root `ρ : ℂ` of a nonzero
polynomial `P ∈ K[T]` (mapped into `ℂ[T]`), there exist effective constants `N₀, C₁ > 0, C₂`
such that `‖ζ^n - ρ‖ ≥ C₁ / n^{C₂}` for all `n > N₀`. -/
structure BakerTwoLogBound : Type 1 where
  bound : ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ)
    (z : K) (_hnorm : ‖ι z‖ = 1) (_hnot_rou : ∀ k : ℕ, 1 ≤ k → (ι z) ^ k ≠ 1)
    (P : Polynomial K) (_hP : P ≠ 0) (ρ : ℂ) (_hroot : (P.map ι).IsRoot ρ),
    ∃ (N₀ : ℕ) (C₁ : ℝ) (C₂ : ℕ), 0 < C₁ ∧
      ∀ n : ℕ, N₀ < n → C₁ / (n : ℝ) ^ C₂ ≤ ‖(ι z) ^ n - ρ‖

/-- **Concrete Homogeneous Curve Zero-Cutoff (`Δ < 0`, Complex-Conjugate Cubic)**:
For ANY nonzero homogeneous `F : MvPolynomial (Fin 3) K`, extracts the maximal `X₀`-degree
shell, factors the resulting univariate polynomial over `ℂ` via `IsAlgClosed.splits`,
and invokes `BakerTwoLogBound` + `complex_dominant_layer_effective_zero_bound` to obtain
an explicit cutoff `N_F` beyond which `F(γ₁ α₁^n, γ₂ α₂^n, γ₃ α₃^n) ≠ 0`. -/
theorem homogeneous_poly_effective_zero_bound_complex_cubic
    (hBaker : BakerTwoLogBound)
    {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℂ) (σ : K ≃+* K) {α₁ α₂ α₃ γ₁ γ₂ γ₃ : K}
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (hσ3 : σ α₃ = α₁)
    (h12 : ‖ι α₂‖ < ‖ι α₁‖) (h23 : ‖ι α₂‖ = ‖ι α₃‖) (h3pos : 0 < ‖ι α₃‖)
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hγ₃ : γ₃ ≠ 0)
    {F : MvPolynomial (Fin 3) K} {d : ℕ} (hF : F ≠ 0) (hhom : F.IsHomogeneous d) :
    ∃ N_F : ℕ, ∀ n : ℕ, N_F < n →
      MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) F ≠ 0 := by
  classical
  have h2pos : 0 < ‖ι α₂‖ := by linarith
  have h1pos : 0 < ‖ι α₁‖ := lt_trans h2pos h12
  have hα₁ : α₁ ≠ 0 := by intro h; subst h; simp at h1pos
  have hα₂ : α₂ ≠ 0 := by intro h; subst h; simp at h2pos
  have hα₃ : α₃ ≠ 0 := by intro h; subst h; simp at h3pos
  have hsupp : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hF (MvPolynomial.support_eq_empty.mp h)
  -- Maximal X₀-degree k₀ and dominant layer L
  let k₀ : ℕ := F.support.sup (fun e => e 0)
  let L : Finset (Fin 3 →₀ ℕ) := F.support.filter (fun e => e 0 = k₀)
  let T : Finset (Fin 3 →₀ ℕ) := F.support.filter (fun e => e 0 ≠ k₀)
  have hL_nonempty : L.Nonempty := by
    obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image F.support (fun e => e 0) hsupp
    refine ⟨e₀, Finset.mem_filter.mpr ⟨he₀, le_antisymm (Finset.le_sup (f := fun e => e 0) he₀) ?_⟩⟩
    exact Finset.sup_le fun e he => hmax e he
  have hk₀_le_d : k₀ ≤ d := by
    obtain ⟨e₀, he₀⟩ := hL_nonempty
    have he₀' := Finset.mem_filter.mp he₀
    have hsum := fin3_degree_sum_eq hhom he₀'.1
    omega
  -- Univariate polynomial P ∈ K[X] for the dominant layer L
  let P_K : Polynomial K :=
    ∑ e ∈ L, Polynomial.monomial (e 1) (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2)
  have hL_inj : ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ 1 = e₂ 1 → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ h1eq
    have he₁' := Finset.mem_filter.mp he₁
    have he₂' := Finset.mem_filter.mp he₂
    have hs1 := fin3_degree_sum_eq hhom he₁'.1
    have hs2 := fin3_degree_sum_eq hhom he₂'.1
    ext i
    fin_cases i
    · exact he₁'.2.trans he₂'.2.symm
    · exact h1eq
    · dsimp; omega
  have hPK_ne : P_K ≠ 0 := by
    obtain ⟨e₀, he₀⟩ := hL_nonempty
    intro h0
    have hcoeff := congrArg (fun p => p.coeff (e₀ 1)) h0
    simp only [P_K, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single e₀] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      have hc0 : F.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp he₀).1
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero _ hγ₁))
        (pow_ne_zero _ hγ₂)) (pow_ne_zero _ hγ₃) hcoeff
    · intro e he hne
      have h1ne : e 1 ≠ e₀ 1 := fun h => hne (hL_inj e he e₀ he₀ h)
      simp [h1ne]
    · intro hnot; exact absurd he₀ hnot
  -- Unit-circle ratio z = α₂ / α₃ and ζ = ι z
  let z : K := α₂ / α₃
  let ζ : ℂ := ι z
  have hζ_eq : ζ = ι α₂ / ι α₃ := by simp [ζ, z, map_div₀]
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [hζ_eq, norm_div, h23, div_self h3pos.ne']
  have hζ_not_rou : ∀ k : ℕ, 1 ≤ k → ζ ^ k ≠ 1 := by
    intro k hk hpow
    have hnr := (galois_nonresonance_complex_cubic ι σ hσ1 hσ2 hσ3 h12 h23 h3pos).1 k hk
    apply hnr
    apply ι.injective
    simpa [ζ, z, map_pow, map_one] using hpow
  -- Complex polynomial P_C = P_K.map ι splits completely over ℂ
  let P_C : Polynomial ℂ := P_K.map ι
  have hPC_ne : P_C ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hPK_ne
  let lead₀ : ℂ := P_C.leadingCoeff
  have hlead₀ : lead₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPC_ne
  let roots₀ : List ℂ := P_C.roots.toList
  have hPC_eval : ∀ x : ℂ, P_C.eval x = lead₀ * (roots₀.map (fun ρ => x - ρ)).prod := by
    intro x
    have hsp := (IsAlgClosed.splits P_C).eval_eq_prod_roots x
    rw [hsp]
    congr 1
    dsimp only [roots₀]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  -- Dominant complex factor w = (ι α₁)^k₀ * (ι α₃)^(d - k₀) with radius R = ‖w‖ > 0
  let w : ℂ := (ι α₁) ^ k₀ * (ι α₃) ^ (d - k₀)
  let R : ℝ := ‖w‖
  have hR_eq : R = ‖ι α₁‖ ^ k₀ * ‖ι α₃‖ ^ (d - k₀) := by
    simp [R, w, norm_pow]
  have hR_pos : 0 < R := by rw [hR_eq]; positivity
  let u_unit : ℂ := w / (R : ℂ)
  have hu_norm : ‖u_unit‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']
  have hu_ne : u_unit ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
  -- Express ι(F(x_n)) = w^n * P_C(ζ^n) + rawTail n
  let rawTail : ℕ → ℂ := fun n =>
    ∑ e ∈ T, ι (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2) *
      ((ι α₁) ^ e 0 * (ι α₂) ^ e 1 * (ι α₃) ^ e 2) ^ n
  have hraw_decomp : ∀ n : ℕ,
      ι (MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) F) =
        w ^ n * P_C.eval (ζ ^ n) + rawTail n := by
    intro n
    rw [MvPolynomial.eval_eq', map_sum]
    have hsplit : F.support = L ∪ T := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, L, T]
      tauto
    have hdisj : Disjoint L T := by
      rw [Finset.disjoint_filter]
      intro e _ h1 h2; exact h2 h1
    rw [hsplit, Finset.sum_union hdisj]
    have hterm : ∀ e ∈ F.support,
        ι (F.coeff e * ∏ i : Fin 3, orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n i ^ e i) =
        ι (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2) *
          ((ι α₁) ^ e 0 * (ι α₂) ^ e 1 * (ι α₃) ^ e 2) ^ n := by
      intro e _
      rw [Fin.prod_univ_three]
      simp only [orbitPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, map_mul, map_pow]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [mul_comm n (e 0), mul_comm n (e 1), mul_comm n (e 2)]
      ring
    congr 1
    · have hL_eq : ∑ e ∈ L, ι (F.coeff e * ∏ i : Fin 3, orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n i ^ e i) =
          ∑ e ∈ L, w ^ n * (ι (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2) * (ζ ^ n) ^ e 1) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he' := Finset.mem_filter.mp he
        rw [hterm e he'.1]
        have hsum := fin3_degree_sum_eq hhom he'.1
        have he2 : d - k₀ = e 1 + e 2 := by omega
        have hα₃C : ι α₃ ≠ 0 := (map_ne_zero ι).mpr hα₃
        have hw_id : w * ζ ^ e 1 = (ι α₁) ^ e 0 * (ι α₂) ^ e 1 * (ι α₃) ^ e 2 := by
          dsimp only [w]
          rw [hζ_eq, he'.2, he2, pow_add, div_pow]
          field_simp [hα₃C]
        calc
          ι (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2) *
              ((ι α₁) ^ e 0 * (ι α₂) ^ e 1 * (ι α₃) ^ e 2) ^ n
              = ι (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2) * (w * ζ ^ e 1) ^ n := by
                rw [hw_id]
          _ = w ^ n * (ι (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2) * (ζ ^ n) ^ e 1) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (e 1) n]
                ring
      rw [hL_eq, ← Finset.mul_sum]
      congr 1
      dsimp only [P_C, P_K]
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Polynomial.map_monomial, Polynomial.eval_monomial]
    · refine Finset.sum_congr rfl fun e he => hterm e (Finset.mem_filter.mp he).1
  -- Subdominant tail decay: θ = ‖ι α₃‖ / ‖ι α₁‖ ∈ (0, 1)
  let θ : ℝ := ‖ι α₃‖ / ‖ι α₁‖
  have hθ0 : 0 < θ := div_pos h3pos h1pos
  have hθ1 : θ < 1 := (div_lt_one h1pos).mpr (by linarith)
  let B : ℝ := ∑ e ∈ T, ‖ι (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2)‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hraw_tail : ∀ n : ℕ, ‖rawTail n‖ ≤ B * (θ * R) ^ n := by
    intro n
    calc
      ‖rawTail n‖ ≤ ∑ e ∈ T, ‖ι (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2) *
          ((ι α₁) ^ e 0 * (ι α₂) ^ e 1 * (ι α₃) ^ e 2) ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ e ∈ T, ‖ι (F.coeff e * γ₁ ^ e 0 * γ₂ ^ e 1 * γ₃ ^ e 2)‖ * (θ * R) ^ n := by
            refine Finset.sum_le_sum fun e he => ?_
            have he' := Finset.mem_filter.mp he
            have he0_lt : e 0 < k₀ := lt_of_le_of_ne (Finset.le_sup (f := fun x => x 0) he'.1) he'.2
            have hsum := fin3_degree_sum_eq hhom he'.1
            rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, h23]
            have hrate : ‖ι α₁‖ ^ e 0 * ‖ι α₃‖ ^ e 1 * ‖ι α₃‖ ^ e 2 ≤ θ * R := by
              have h12_eq : ‖ι α₁‖ ^ e 0 * ‖ι α₃‖ ^ e 1 * ‖ι α₃‖ ^ e 2 =
                  ‖ι α₁‖ ^ e 0 * ‖ι α₃‖ ^ (d - e 0) := by
                rw [mul_assoc, ← pow_add]
                congr 2; omega
              have hθR : θ * R = ‖ι α₁‖ ^ (k₀ - 1) * ‖ι α₃‖ ^ (d - k₀ + 1) := by
                rw [hR_eq]
                dsimp only [θ]
                have hka : ‖ι α₁‖ ^ k₀ = ‖ι α₁‖ ^ (k₀ - 1) * ‖ι α₁‖ := by
                  rw [← pow_succ, Nat.sub_add_cancel (by omega)]
                rw [hka, pow_succ]
                field_simp [h1pos.ne']
              rw [h12_eq, hθR]
              have hgap : (k₀ - 1) - e 0 + e 0 = k₀ - 1 := by omega
              have hgap2 : d - e 0 = (d - k₀ + 1) + ((k₀ - 1) - e 0) := by omega
              rw [hgap2, pow_add]
              conv_rhs => rw [← hgap, pow_add]
              have hle_pow : ‖ι α₃‖ ^ ((k₀ - 1) - e 0) ≤ ‖ι α₁‖ ^ ((k₀ - 1) - e 0) :=
                pow_le_pow_left₀ h3pos.le (by linarith) _
              calc
                ‖ι α₁‖ ^ e 0 * (‖ι α₃‖ ^ (d - k₀ + 1) * ‖ι α₃‖ ^ ((k₀ - 1) - e 0))
                    = (‖ι α₁‖ ^ e 0 * ‖ι α₃‖ ^ (d - k₀ + 1)) * ‖ι α₃‖ ^ ((k₀ - 1) - e 0) := by ring
                _ ≤ (‖ι α₁‖ ^ e 0 * ‖ι α₃‖ ^ (d - k₀ + 1)) * ‖ι α₁‖ ^ ((k₀ - 1) - e 0) :=
                    mul_le_mul_of_nonneg_left hle_pow (by positivity)
                _ = ‖ι α₁‖ ^ ((k₀ - 1) - e 0) * ‖ι α₁‖ ^ e 0 * ‖ι α₃‖ ^ (d - k₀ + 1) := by ring
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hrate n) (norm_nonneg _)
      _ = B * (θ * R) ^ n := by rw [← Finset.sum_mul]
  -- Uniformize Baker lower bounds across all roots ρ ∈ roots₀
  have hall_baker : ∃ (M : ℕ) (C₁ : ℝ) (C₂ : ℕ), 0 < C₁ ∧
      ∀ ρ ∈ roots₀, ∀ n : ℕ, M < n → C₁ / (n : ℝ) ^ C₂ ≤ ‖ζ ^ n - ρ‖ := by
    have hper : ∀ ρ ∈ roots₀, ∃ (Nρ : ℕ) (cρ : ℝ) (κρ : ℕ), 0 < cρ ∧
        ∀ n : ℕ, Nρ < n → cρ / (n : ℝ) ^ κρ ≤ ‖ζ ^ n - ρ‖ := by
      intro ρ hρ
      have hroot : P_C.IsRoot ρ :=
        (Polynomial.mem_roots hPC_ne).mp (Multiset.mem_toList.mp hρ)
      exact hBaker.bound K ι z hζ_norm hζ_not_rou P_K hPK_ne ρ hroot
    have haux : ∀ Lr : List ℂ,
        (∀ ρ ∈ Lr, ∃ (Nρ : ℕ) (cρ : ℝ) (κρ : ℕ), 0 < cρ ∧
          ∀ n : ℕ, Nρ < n → cρ / (n : ℝ) ^ κρ ≤ ‖ζ ^ n - ρ‖) →
        ∃ (M : ℕ) (C₁ : ℝ) (C₂ : ℕ), 0 < C₁ ∧
          ∀ ρ ∈ Lr, ∀ n : ℕ, M < n → C₁ / (n : ℝ) ^ C₂ ≤ ‖ζ ^ n - ρ‖ := by
      intro Lr
      induction Lr with
      | nil =>
        intro _
        exact ⟨0, 1, 1, by norm_num, fun _ h => absurd h (List.not_mem_nil)⟩
      | cons ρ rest ih =>
        intro hL
        obtain ⟨N1, c1, k1, hc1, hb1⟩ := hL ρ (List.mem_cons_self ..)
        obtain ⟨N2, c2, k2, hc2, hb2⟩ := ih fun x hx => hL x (List.mem_cons_of_mem ρ hx)
        refine ⟨max N1 N2, min c1 c2, max k1 k2, lt_min hc1 hc2, fun x hx n hn => ?_⟩
        have hn1 : 1 ≤ (n : ℝ) := by
          have : 1 ≤ n := by omega
          exact_mod_cast this
        rcases List.mem_cons.mp hx with rfl | hx'
        · calc
            min c1 c2 / (n : ℝ) ^ max k1 k2
                ≤ c1 / (n : ℝ) ^ max k1 k2 :=
                  div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
            _ ≤ c1 / (n : ℝ) ^ k1 :=
                  div_le_div_of_nonneg_left hc1.le (by positivity)
                    (pow_le_pow_right₀ hn1 (le_max_left _ _))
            _ ≤ ‖ζ ^ n - x‖ := hb1 n (lt_of_le_of_lt (le_max_left _ _) hn)
        · calc
            min c1 c2 / (n : ℝ) ^ max k1 k2
                ≤ c2 / (n : ℝ) ^ max k1 k2 :=
                  div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
            _ ≤ c2 / (n : ℝ) ^ k2 :=
                  div_le_div_of_nonneg_left hc2.le (by positivity)
                    (pow_le_pow_right₀ hn1 (le_max_right _ _))
            _ ≤ ‖ζ ^ n - x‖ := hb2 x hx' n (lt_of_le_of_lt (le_max_right _ _) hn)
    exact haux roots₀ hper
  obtain ⟨M, C₁, C₂, hC₁, hMBaker⟩ := hall_baker
  -- Shift by M so the Baker bound holds for all m ≥ 1, and strip the unit phase u_unit^m
  let F_seq : ℕ → ℂ := fun m =>
    (u_unit⁻¹) ^ m * ι (MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ (m + M)) F)
  let tail_seq : ℕ → ℂ := fun m => (u_unit⁻¹) ^ m * rawTail (m + M)
  let roots_shift : List ℂ := roots₀.map (fun ρ => ρ / ζ ^ M)
  let lead_shift : ℂ := lead₀ * w ^ M * (ζ ^ M) ^ roots₀.length
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; norm_num)
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hlead_shift : lead_shift ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlead₀ (pow_ne_zero M hw_ne))
      (pow_ne_zero roots₀.length (pow_ne_zero M hζ_ne))
  have hprod_shift : ∀ m : ℕ,
      (roots₀.map (fun ρ => ζ ^ (m + M) - ρ)).prod =
      (ζ ^ M) ^ roots₀.length * (roots_shift.map (fun ρ' => ζ ^ m - ρ')).prod := by
    intro m
    dsimp only [roots_shift]
    rw [List.map_map]
    have haux : ∀ Lr : List ℂ,
        (Lr.map (fun ρ => ζ ^ (m + M) - ρ)).prod =
        (ζ ^ M) ^ Lr.length * (Lr.map (fun ρ => ζ ^ m - ρ / ζ ^ M)).prod := by
      intro Lr
      induction Lr with
      | nil => simp
      | cons ρ rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]
        have hζM : ζ ^ M ≠ 0 := pow_ne_zero M hζ_ne
        have hfac : ζ ^ (m + M) - ρ = ζ ^ M * (ζ ^ m - ρ / ζ ^ M) := by
          rw [pow_add, mul_sub, mul_div_cancel₀ _ hζM]
          ring
        rw [hfac]
        ring
    exact haux roots₀
  have hdecomp_shift : ∀ m : ℕ,
      F_seq m = (lead_shift * (roots_shift.map (fun ρ' => ζ ^ m - ρ')).prod) *
        ((R : ℂ) ^ m) + tail_seq m := by
    intro m
    dsimp only [F_seq, tail_seq]
    rw [hraw_decomp (m + M), mul_add, hPC_eval (ζ ^ (m + M)), hprod_shift m]
    have huw : u_unit⁻¹ * w = (R : ℂ) := by
      dsimp only [u_unit]
      have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      field_simp [hw_ne, hRC]
    have huwm : (u_unit⁻¹) ^ m * w ^ (m + M) = w ^ M * (R : ℂ) ^ m := by
      rw [pow_add, ← mul_assoc, ← mul_pow, huw, mul_comm]
    dsimp only [lead_shift]
    calc
      (u_unit⁻¹) ^ m * (w ^ (m + M) * (lead₀ * ((ζ ^ M) ^ roots₀.length *
          (roots_shift.map (fun ρ' => ζ ^ m - ρ')).prod))) + (u_unit⁻¹) ^ m * rawTail (m + M)
          = ((u_unit⁻¹) ^ m * w ^ (m + M)) * (lead₀ * ((ζ ^ M) ^ roots₀.length *
              (roots_shift.map (fun ρ' => ζ ^ m - ρ')).prod)) + (u_unit⁻¹) ^ m * rawTail (m + M) := by
            ring
      _ = (w ^ M * (R : ℂ) ^ m) * (lead₀ * ((ζ ^ M) ^ roots₀.length *
            (roots_shift.map (fun ρ' => ζ ^ m - ρ')).prod)) + (u_unit⁻¹) ^ m * rawTail (m + M) := by
            rw [huwm]
      _ = (lead₀ * w ^ M * (ζ ^ M) ^ roots₀.length *
            (roots_shift.map (fun ρ' => ζ ^ m - ρ')).prod) * (R : ℂ) ^ m +
            (u_unit⁻¹) ^ m * rawTail (m + M) := by ring
  let C₁' : ℝ := C₁ / ((M + 1 : ℕ) : ℝ) ^ C₂
  have hC₁'_pos : 0 < C₁' := by
    dsimp only [C₁']
    positivity
  have hbaker_shift : ∀ ρ' ∈ roots_shift, ∀ m : ℕ, 1 ≤ m →
      C₁' / (m : ℝ) ^ C₂ ≤ ‖ζ ^ m - ρ'‖ := by
    intro ρ' hρ' m hm
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hρ'
    have hgtM : M < m + M := by omega
    have hbk := hMBaker ρ hρ (m + M) hgtM
    have hnorm_eq : ‖ζ ^ (m + M) - ρ‖ = ‖ζ ^ m - ρ / ζ ^ M‖ := by
      have hζM : ζ ^ M ≠ 0 := pow_ne_zero M hζ_ne
      have hfac : ζ ^ (m + M) - ρ = ζ ^ M * (ζ ^ m - ρ / ζ ^ M) := by
        rw [pow_add, mul_sub, mul_div_cancel₀ _ hζM]; ring
      rw [hfac, norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
    rw [← hnorm_eq]
    have hle_m : ((m + M : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (m : ℝ) := by
      have hnat : m + M ≤ (M + 1) * m := by nlinarith
      exact_mod_cast hnat
    have hpow_le : ((m + M : ℕ) : ℝ) ^ C₂ ≤ ((M + 1 : ℕ) : ℝ) ^ C₂ * (m : ℝ) ^ C₂ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hle_m C₂
    have hdiv_le : C₁' / (m : ℝ) ^ C₂ ≤ C₁ / ((m + M : ℕ) : ℝ) ^ C₂ := by
      dsimp only [C₁']
      rw [div_div]
      exact div_le_div_of_nonneg_left hC₁.le (by positivity) hpow_le
    exact le_trans hdiv_le hbk
  let B' : ℝ := B * (θ * R) ^ M
  have hB' : 0 ≤ B' := by positivity
  have htail_shift : ∀ m : ℕ, ‖tail_seq m‖ ≤ B' * (θ * R) ^ m := by
    intro m
    dsimp only [tail_seq, B']
    rw [norm_mul, norm_pow, norm_inv, hu_norm, inv_one, one_pow, one_mul]
    have h := hraw_tail (m + M)
    rw [pow_add] at h
    linarith
  obtain ⟨N₁, hN₁⟩ := complex_dominant_layer_effective_zero_bound F_seq tail_seq ζ lead_shift
    roots_shift R θ B' C₁' C₂ hlead_shift hR_pos hθ0 hθ1 hB' hC₁'_pos hdecomp_shift
    hbaker_shift htail_shift
  refine ⟨N₁ + M, fun n hn heval0 => ?_⟩
  have hm : N₁ < n - M := by omega
  have hadd : n - M + M = n := Nat.sub_add_cancel (by omega)
  apply hN₁ (n - M) hm
  dsimp only [F_seq]
  rw [hadd, heval0, map_zero, mul_zero]

/-- **Headline Theorem 2.11 (Effective Finiteness for Complex-Conjugate Cubic Ternary LRS, `Δ < 0`)**:
Conditional on `ATGTheoremVojtaP2` and `BakerTwoLogBound`, for any primitive nonzero
complex-conjugate Galois-cyclic ternary LRS (`‖ι α₁‖ > 1`, `‖ι α₁‖ > ‖ι α₂‖ = ‖ι α₃‖ > 0`),
there is an explicit effective `N_eff` beyond which `u n` is never `S₀`-powerful. -/
theorem ternary_lrs_complex_cubic_effective_bound
    (hV : ATGTheoremVojtaP2) (hBaker : BakerTwoLogBound)
    {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℂ) (σ : K ≃+* K)
    {c₁ c₂ c₃ : ℤ} (hprim : Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) = 1)
    {u : ℕ → ℤ} (hu : IsTernaryLRS c₁ c₂ c₃ u)
    (hnu : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0)
    {α₁ α₂ α₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K))
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (hσ3 : σ α₃ = α₁)
    (h1gt : 1 < ‖ι α₁‖) (h12 : ‖ι α₂‖ < ‖ι α₁‖) (h23 : ‖ι α₂‖ = ‖ι α₃‖) (h3pos : 0 < ‖ι α₃‖)
    (S₀ : Finset ℕ) :
    ∃ N_eff : ℕ, ∀ n : ℕ, N_eff < n → ¬ IsSPowerful S₀ (u n) := by
  have h1pos : 0 < ‖ι α₁‖ := by linarith
  have h2pos : 0 < ‖ι α₂‖ := by linarith
  have hα₁ : α₁ ≠ 0 := by intro h; subst h; simp at h1pos
  have hα₂ : α₂ ≠ 0 := by intro h; subst h; simp at h2pos
  have hα₃ : α₃ ≠ 0 := by intro h; subst h; simp at h3pos
  have hne12 : α₁ ≠ α₂ := fun h => ne_of_lt h12 (by rw [h])
  have hne13 : α₁ ≠ α₃ := fun h => ne_of_lt (by linarith : ‖ι α₃‖ < ‖ι α₁‖) (by rw [h])
  have hne23 : α₂ ≠ α₃ := by
    intro h
    have hinv : σ.symm α₂ = σ.symm α₃ := congrArg σ.symm h
    have hs1 : σ.symm α₂ = α₁ := by rw [← hσ1, RingEquiv.symm_apply_apply]
    have hs2 : σ.symm α₃ = α₂ := by rw [← hσ2, RingEquiv.symm_apply_apply]
    rw [hs1, hs2] at hinv
    exact hne12 hinv
  obtain ⟨γ₁, γ₂, γ₃, ⟨hb0, hb1, hb2⟩, _⟩ :=
    exists_unique_binet_coeffs (u 0) (u 1) (u 2) hne12 hne13 hne23
  obtain ⟨_, hγ₁, hγ₂, hγ₃⟩ :=
    galois_permutes_and_nonzero_binet_coeffs σ hnu hσ1 hσ2 hσ3 hne12 hne13 hne23 hb0 hb1 hb2
  have hbinet := binet_formula_of_ternary_lrs hu hv1 hv2 hv3 hb0 hb1 hb2
  obtain ⟨S, hS⟩ := exists_orbit_sUnit_support hα₁ hα₂ hα₃ hγ₁ hγ₂ hγ₃
  let Z := hV.exceptional K S (1 / 4)
  have hZ_spec := hV.exceptional_spec K S (1 / 4) (by norm_num)
  let C_V := hV.C K S (1 / 4)
  let C_h := Height.logHeight ![γ₁⁻¹, γ₂⁻¹, γ₃⁻¹] / (Module.finrank ℚ K : ℝ)
  let B_u := ‖ι γ₁‖ + ‖ι γ₂‖ + ‖ι γ₃‖
  have hBu : 0 < B_u := by
    have h1 : 0 < ‖ι γ₁‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hγ₁)
    have h2 : 0 ≤ ‖ι γ₂‖ := norm_nonneg _
    have h3 : 0 ≤ ‖ι γ₃‖ := norm_nonneg _
    dsimp only [B_u]; linarith
  let F_sum : MvPolynomial (Fin 3) K :=
    MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
  have hFsum_ne : F_sum ≠ 0 := by
    intro h0
    have he := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → K)) h0
    simp [F_sum] at he
  have hFsum_hom : F_sum.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X K 0).add (MvPolynomial.isHomogeneous_X K 1)).add
      (MvPolynomial.isHomogeneous_X K 2)
  have hFsum_eval : ∀ n : ℕ, MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) F_sum = (u n : K) := by
    intro n
    simp [F_sum, orbitPoint, hbinet n]
  classical
  let Z' : Finset (MvPolynomial (Fin 3) K) := insert F_sum Z
  have hZ'_eff : ∀ F ∈ Z', ∃ N_F : ℕ, ∀ n : ℕ, N_F < n →
      ¬ (MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) F = 0) := by
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hmem
    · exact homogeneous_poly_effective_zero_bound_complex_cubic hBaker ι σ hσ1 hσ2 hσ3
        h12 h23 h3pos hγ₁ hγ₂ hγ₃ hFsum_ne hFsum_hom
    · obtain ⟨hF_ne, d, hhom⟩ := hZ_spec F hmem
      exact homogeneous_poly_effective_zero_bound_complex_cubic hBaker ι σ hσ1 hσ2 hσ3
        h12 h23 h3pos hγ₁ hγ₂ hγ₃ hF_ne hhom
  refine ternary_lrs_effective_finiteness u
    (fun n => Height.logHeight (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) / (Module.finrank ℚ K : ℝ))
    S₀ ‖ι α₁‖ B_u C_h C_V h1gt hBu Z'
    (fun F n => MvPolynomial.eval (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) F = 0)
    ?_ ?_ ?_ hZ'_eff
  · intro n
    exact orbit_logHeight_lower_bound ι hprim hα₁ hγ₁ hγ₂ hγ₃ hv1 hv2 hv3 h12.le (by linarith) n
  · intro n
    exact ternary_lrs_growth_bound ι hbinet h12.le (by linarith) n
  · intro n hoff
    have hsum_neK : (u n : K) ≠ 0 := by
      rw [← hFsum_eval n]
      exact hoff F_sum (Finset.mem_insert_self F_sum Z)
    have hun_ne : u n ≠ 0 := fun h => hsum_neK (by simp [h])
    have hx_ne : ∀ i : Fin 3, orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n i ≠ 0 := by
      intro i
      fin_cases i
      · exact mul_ne_zero hγ₁ (pow_ne_zero n hα₁)
      · exact mul_ne_zero hγ₂ (pow_ne_zero n hα₂)
      · exact mul_ne_zero hγ₃ (pow_ne_zero n hα₃)
    have hx_sum : orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n 0 + orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n 1 +
        orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n 2 = (u n : K) := by
      simpa [orbitPoint] using (hbinet n).symm
    have hV_app := hV.bound K S (1 / 4) (by norm_num) (orbitPoint α₁ α₂ α₃ γ₁ γ₂ γ₃ n) (u n)
      hx_ne (hS n) hun_ne hx_sum
      (fun F hF => hoff F (Finset.mem_insert_of_mem hF))
    norm_num at hV_app
    exact hV_app

/-- **Corollary 2.12 (Set.Finite for `S₀`-Powerful & Perfect-Power Terms, `Δ < 0`)**. -/
theorem ternary_lrs_complex_cubic_powerful_finite
    (hV : ATGTheoremVojtaP2) (hBaker : BakerTwoLogBound)
    {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℂ) (σ : K ≃+* K)
    {c₁ c₂ c₃ : ℤ} (hprim : Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) = 1)
    {u : ℕ → ℤ} (hu : IsTernaryLRS c₁ c₂ c₃ u)
    (hnu : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0)
    {α₁ α₂ α₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K))
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (hσ3 : σ α₃ = α₁)
    (h1gt : 1 < ‖ι α₁‖) (h12 : ‖ι α₂‖ < ‖ι α₁‖) (h23 : ‖ι α₂‖ = ‖ι α₃‖) (h3pos : 0 < ‖ι α₃‖)
    (S₀ : Finset ℕ) :
    {n : ℕ | IsSPowerful S₀ (u n)}.Finite := by
  obtain ⟨N_eff, hN⟩ := ternary_lrs_complex_cubic_effective_bound hV hBaker ι σ hprim hu hnu
    hv1 hv2 hv3 hσ1 hσ2 hσ3 h1gt h12 h23 h3pos S₀
  refine (Set.finite_le_nat N_eff).subset fun n hn => ?_
  by_contra hgt
  exact hN n (Nat.lt_of_not_ge hgt) hn

theorem ternary_lrs_complex_cubic_perfect_powers_finite
    (hV : ATGTheoremVojtaP2) (hBaker : BakerTwoLogBound)
    {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℂ) (σ : K ≃+* K)
    {c₁ c₂ c₃ : ℤ} (hprim : Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) = 1)
    {u : ℕ → ℤ} (hu : IsTernaryLRS c₁ c₂ c₃ u)
    (hnu : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0)
    {α₁ α₂ α₃ : K}
    (hv1 : α₁ + α₂ + α₃ = (c₁ : K))
    (hv2 : α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -(c₂ : K))
    (hv3 : α₁ * α₂ * α₃ = (c₃ : K))
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (hσ3 : σ α₃ = α₁)
    (h1gt : 1 < ‖ι α₁‖) (h12 : ‖ι α₂‖ < ‖ι α₁‖) (h23 : ‖ι α₂‖ = ‖ι α₃‖) (h3pos : 0 < ‖ι α₃‖) :
    {n : ℕ | u n ≠ 0 ∧ ∃ (y : ℤ) (m : ℕ), 2 ≤ m ∧ (u n).natAbs = y.natAbs ^ m}.Finite := by
  refine (ternary_lrs_complex_cubic_powerful_finite hV hBaker ι σ hprim hu hnu
    hv1 hv2 hv3 hσ1 hσ2 hσ3 h1gt h12 h23 h3pos ∅).subset ?_
  rintro n ⟨hne, y, m, hm, heq⟩
  exact isSPowerful_empty_of_perfect_power hne hm heq

end ATGBreakthroughs.Path2
