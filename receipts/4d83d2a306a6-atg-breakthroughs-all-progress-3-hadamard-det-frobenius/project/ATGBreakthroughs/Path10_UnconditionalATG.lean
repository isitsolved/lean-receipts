import ATGBreakthroughs.ATGInputs

/-!
# Path 10: 100% Unconditional Arithmetic Tensor Geometry (Zero ATG Hypotheses!)

Every single theorem in this module is **100% UNCONDITIONAL** — proved directly in Pure
Lean 4 / Mathlib with **zero** ATG hypotheses (`ATGTheoremA`, `ATGTheoremB`, `ATGTheoremC`,
`ATGERH`, `ATGTheoremVojtaP2` are NEVER assumed anywhere in this file).

## Part I — Unconditional Core ATG Geometry & Adelic Placed-Tensor Comparison
Formalizes the standalone geometric and adelic machinery of the December 2026 ATG preprints:
- **Planar Mean-Width Functional** `W(S) = (1/4) ∫_0^{2π} w_S(θ) dθ` on finite planar sets `S ⊂ ℝ²`:
  - `integral_abs_dotDir_eq_four_mul_ptNorm`: exact Crofton integral `∫_0^{2π} |⟨v, u_θ⟩| dθ = 4 ‖v‖₂`.
  - `meanWidth_pair`: exact segment width `W({u, v}) = ‖u - v‖₂`.
  - `meanWidth_minkowski_add`: exact Minkowski / tensor additivity `W(S₁ + S₂) = W(S₁) + W(S₂)`.
  - `meanWidth_translate`, `meanWidth_smul`, `meanWidth_mono`, `meanWidth_insert_mem_convexHull`.
  - `meanWidth_triple_eq_half_perimeter`: exact **ATG Cauchy–Crofton Triangle Perimeter Identity**
    `W({A, B, C}) = (1/2) (‖A - B‖₂ + ‖B - C‖₂ + ‖C - A‖₂)` for ALL `A, B, C ∈ ℝ²`.
  - `diam_le_meanWidth` & `meanWidth_le_pi_div_two_mul_diam`: isoperimetric width–diameter bounds.
  - `abc_meanWidth_height_comparison`: exact **3-site placed-tensor height comparison**
    `((1 + 1/√2)/2) c ≤ W({(0,0), (a,0), (0,b)}) ≤ c` and `|log W - log c| ≤ log 2`.
- **ATG Proposition 9.3 (Placewise-Choice Decomposition)** (`placewise_choice_log_bound`):
  exact adelic log-height bound via optimal placewise choice functions `σ : V → J`.
- **Adelic Truncated-Radical Decomposition** (`log_eq_log_radical_add_ramification`):
  exact identity `log n = log(rad n) + ∑_{p ∣ n} (v_p(n) - 1) log p`.

## Part II — Unconditional Function-Field / Polynomial ATG (`K[X]`, `CharZero K`)
Establishes the **complete unconditional function-field counterparts** of ATG Theorems A and B
and derives five celebrated unconditional Diophantine theorems over `K[X]` / `K(t)`:
- `mason_stothers` (**Unconditional Polynomial ATG Theorem A**):
  `max(deg A, deg B, deg C) + 1 ≤ polyRadDeg (A * B * C)` for coprime `A + B = C`.
- `poly_ATG_theoremB` (**Unconditional Polynomial ATG Theorem B**):
  `(d - 1) · max(deg A, deg B) + 1 ≤ polyRadDeg (B · ∏ᵢ (A - αᵢ B))` for `d ≥ 2` distinct roots.
- `generalized_davenport_hall` & `davenport_polynomial_hall` (**Unconditional Davenport 1965**):
  `6 · deg(P³ - Q²) ≥ max(3 deg P, 2 deg Q) + 6` and `2 · deg(P³ - Q²) ≥ deg P + 2` (NO coprimality!).
- `polynomial_fermat_catalan` & `polynomial_flt` (**Unconditional Polynomial Fermat–Catalan & FLT**):
  `A^p + B^q = C^r` (`1/p + 1/q + 1/r ≤ 1`) and `A^n + B^n = C^n` (`n ≥ 3`) have zero nonconstant
  coprime solutions.
- `polynomial_pillai_no_nonconstant` (**Unconditional Polynomial Pillai–Catalan**):
  `A^x - B^y = C c` (`c ≠ 0`, `(x, y) ≠ (2, 2)`) has zero nonconstant solutions.
- `polynomial_superelliptic_genus_ge_one_constant` (**Unconditional Superelliptic Non-Rationality**):
  for **EVERY** genus `g ≥ 1` superelliptic curve `Y^m = ∏_{i=1}^d (X - αᵢ)` (`m(d - 1) ≥ d + gcd(d, m)`,
  covering all elliptic/hyperelliptic `Y² = f(X)` of degree `d ≥ 3` and all `Y^m = X² + c` for `m ≥ 3`),
  there are **ZERO** nonconstant solutions `(A/B, U/V) ∈ K(t)²`!
-/

open scoped BigOperators
open Polynomial MeasureTheory

namespace ATGBreakthroughs.Path10

/-! ============================================================================
    PART I: UNCONDITIONAL CORE ATG GEOMETRY & ADELIC PLACED-TENSOR COMPARISON
    ============================================================================ -/

/-- Standard Euclidean `ℓ²` norm on `ℝ²`. -/
noncomputable def ptNorm (v : ℝ × ℝ) : ℝ :=
  Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- Directional projection `⟨v, (cos θ, sin θ)⟩` of `v ∈ ℝ²`. -/
noncomputable def dotDir (v : ℝ × ℝ) (θ : ℝ) : ℝ :=
  v.1 * Real.cos θ + v.2 * Real.sin θ

/-- Directional support function `h_S(θ) = max_{v ∈ S} ⟨v, u_θ⟩`. -/
noncomputable def supportFn (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (θ : ℝ) : ℝ :=
  S.sup' hS (fun v => dotDir v θ)

/-- Directional width `w_S(θ) = h_S(θ) + h_S(θ + π) = max_{u, v ∈ S} ⟨u - v, u_θ⟩`. -/
noncomputable def dirWidth (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (θ : ℝ) : ℝ :=
  supportFn S hS θ + supportFn S hS (θ + Real.pi)

/-- **ATG Planar Mean-Width** `W(S) = (1/4) ∫_0^{2π} w_S(θ) dθ`
(normalized so `W(S) = (1/2) · perimeter(conv S)`). -/
noncomputable def meanWidth (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) : ℝ :=
  (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), dirWidth S hS θ

lemma ptNorm_nonneg (v : ℝ × ℝ) : 0 ≤ ptNorm v := Real.sqrt_nonneg _

lemma ptNorm_zero : ptNorm (0, 0) = 0 := by simp [ptNorm]

lemma ptNorm_neg (v : ℝ × ℝ) : ptNorm (-v) = ptNorm v := by
  simp [ptNorm]

lemma ptNorm_sub_comm (u v : ℝ × ℝ) : ptNorm (u - v) = ptNorm (v - u) := by
  have h : u - v = -(v - u) := by ring
  rw [h, ptNorm_neg]

lemma ptNorm_smul (c : ℝ) (v : ℝ × ℝ) : ptNorm (c • v) = |c| * ptNorm v := by
  simp only [ptNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma dotDir_add (u v : ℝ × ℝ) (θ : ℝ) : dotDir (u + v) θ = dotDir u θ + dotDir v θ := by
  simp only [dotDir, Prod.fst_add, Prod.snd_add]; ring

lemma dotDir_sub (u v : ℝ × ℝ) (θ : ℝ) : dotDir (u - v) θ = dotDir u θ - dotDir v θ := by
  simp only [dotDir, Prod.fst_sub, Prod.snd_sub]; ring

lemma dotDir_neg (v : ℝ × ℝ) (θ : ℝ) : dotDir (-v) θ = -dotDir v θ := by
  simp only [dotDir, Prod.fst_neg, Prod.snd_neg]; ring

lemma dotDir_smul (c : ℝ) (v : ℝ × ℝ) (θ : ℝ) : dotDir (c • v) θ = c * dotDir v θ := by
  simp only [dotDir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma dotDir_add_pi (v : ℝ × ℝ) (θ : ℝ) : dotDir v (θ + Real.pi) = -dotDir v θ := by
  simp only [dotDir, Real.cos_add_pi, Real.sin_add_pi]; ring

lemma abs_dotDir_le_ptNorm (v : ℝ × ℝ) (θ : ℝ) : |dotDir v θ| ≤ ptNorm v := by
  have hsq : (dotDir v θ) ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := by
    have hcs : (v.1 * Real.cos θ + v.2 * Real.sin θ) ^ 2 +
        (v.1 * Real.sin θ - v.2 * Real.cos θ) ^ 2 =
        (v.1 ^ 2 + v.2 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    rw [Real.cos_sq_add_sin_sq, mul_one] at hcs
    have hnn : 0 ≤ (v.1 * Real.sin θ - v.2 * Real.cos θ) ^ 2 := sq_nonneg _
    dsimp only [dotDir]
    linarith
  calc
    |dotDir v θ| = Real.sqrt ((dotDir v θ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := Real.sqrt_le_sqrt hsq

lemma continuous_dotDir (v : ℝ × ℝ) : Continuous (dotDir v) := by
  unfold dotDir
  fun_prop

lemma continuous_supportFn (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) :
    Continuous (supportFn S hS) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    have : supportFn {a} (Finset.singleton_nonempty a) = dotDir a := by
      ext θ; simp [supportFn]
    rw [this]
    exact continuous_dotDir a
  | cons a s ha hs ih =>
    have : supportFn (Finset.cons a s ha) (Finset.cons_nonempty ha) =
        fun θ => max (dotDir a θ) (supportFn s hs θ) := by
      ext θ
      rw [supportFn, Finset.sup'_cons hs]
      rfl
    rw [this]
    exact (continuous_dotDir a).max ih

lemma continuous_dirWidth (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) :
    Continuous (dirWidth S hS) :=
  (continuous_supportFn S hS).add
    ((continuous_supportFn S hS).comp (continuous_id.add continuous_const))

lemma intervalIntegrable_dirWidth (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) :
    IntervalIntegrable (dirWidth S hS) volume 0 (2 * Real.pi) :=
  (continuous_dirWidth S hS).intervalIntegrable 0 (2 * Real.pi)

/-- Fundamental Crofton integral: `∫_0^{2π} |cos θ| dθ = 4`. -/
lemma integral_abs_cos_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| = 4 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => |Real.cos θ|) volume a b := fun a b =>
    (Real.continuous_cos.abs).intervalIntegrable a b
  have hsplit1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) +
      (∫ θ in (Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
      (hint (Real.pi / 2) (2 * Real.pi))).symm
  have hsplit2 : ∫ θ in (Real.pi / 2)..(2 * Real.pi), |Real.cos θ| =
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ|) +
      (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint (Real.pi / 2) (3 * Real.pi / 2))
      (hint (3 * Real.pi / 2) (2 * Real.pi))).symm
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    have heq : Set.EqOn (fun θ => |Real.cos θ|) Real.cos (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)
    rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_pi_div_two, Real.sin_zero,
      sub_zero]
  have h2 : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ| = 2 := by
    have heq : Set.EqOn (fun θ => |Real.cos θ|) (fun θ => -Real.cos θ)
        (Set.uIcc (Real.pi / 2) (3 * Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hnp : Real.cos θ ≤ 0 := by
        have hsub : Real.cos θ = -Real.cos (θ - Real.pi) := by
          conv_lhs => rw [show θ = (θ - Real.pi) + Real.pi by ring]
          rw [Real.cos_add_pi]
        rw [hsub]
        have hmem : θ - Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        linarith [Real.cos_nonneg_of_mem_Icc hmem]
      exact abs_of_nonpos hnp
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, integral_cos]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin3, Real.sin_pi_div_two]
    norm_num
  have h3 : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| = 1 := by
    have heq : Set.EqOn (fun θ => |Real.cos θ|) Real.cos
        (Set.uIcc (3 * Real.pi / 2) (2 * Real.pi)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hnn : 0 ≤ Real.cos θ := by
        have hsub : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by
          conv_lhs => rw [show θ = (θ - 2 * Real.pi) + 2 * Real.pi by ring]
          rw [Real.cos_add_two_pi]
        rw [hsub]
        have hmem : θ - 2 * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
        exact Real.cos_nonneg_of_mem_Icc hmem
      exact abs_of_nonneg hnn
    rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_two_pi]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin3]
    norm_num
  rw [hsplit1, hsplit2, h1, h2, h3]
  norm_num

lemma integral_abs_cos_sub (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ - α)| = 4 := by
  rw [intervalIntegral.integral_comp_sub_right (fun u => |Real.cos u|) α]
  have hper : Function.Periodic (fun u => |Real.cos u|) (2 * Real.pi) := fun u => by
    simp [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (0 - α) 0
  have h1 : (0 - α) + 2 * Real.pi = 2 * Real.pi - α := by ring
  have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  rw [h1, h2] at hshift
  rw [hshift, integral_abs_cos_zero_two_pi]

/-- **Theorem 10.1 (Unconditional Crofton Projection Integral)**:
For every vector `v ∈ ℝ²`, `∫_0^{2π} |⟨v, (cos θ, sin θ)⟩| dθ = 4 · ‖v‖₂`. -/
theorem integral_abs_dotDir_eq_four_mul_ptNorm (v : ℝ × ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |dotDir v θ| = 4 * ptNorm v := by
  by_cases hv : ptNorm v = 0
  · have hsq : v.1 ^ 2 + v.2 ^ 2 = 0 := by
      have h0 : Real.sqrt (v.1 ^ 2 + v.2 ^ 2) = 0 := hv
      exact (Real.sqrt_eq_zero (by positivity)).mp h0
    have hv1 : v.1 = 0 := by nlinarith
    have hv2 : v.2 = 0 := by nlinarith
    have hdot : ∀ θ, |dotDir v θ| = 0 := fun θ => by simp [dotDir, hv1, hv2]
    simp [hdot, hv]
  · set r : ℝ := ptNorm v
    have hr_pos : 0 < r := lt_of_le_of_ne (ptNorm_nonneg v) (Ne.symm hv)
    have hr_sq : r ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hx_le : |v.1 / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      calc
        |v.1| = Real.sqrt (v.1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg v.2])
    have hx_mem : -1 ≤ v.1 / r ∧ v.1 / r ≤ 1 := abs_le.mp hx_le
    let α : ℝ := if 0 ≤ v.2 then Real.arccos (v.1 / r) else -Real.arccos (v.1 / r)
    have hcos : Real.cos α = v.1 / r := by
      dsimp only [α]
      split_ifs
      · exact Real.cos_arccos hx_mem.1 hx_mem.2
      · rw [Real.cos_neg, Real.cos_arccos hx_mem.1 hx_mem.2]
    have hsin_arccos : Real.sin (Real.arccos (v.1 / r)) = |v.2| / r := by
      rw [Real.sin_arccos]
      have h1 : 1 - (v.1 / r) ^ 2 = (|v.2| / r) ^ 2 := by
        rw [div_pow, div_pow, sq_abs]
        field_simp [hr_pos.ne']
        linarith [hr_sq]
      rw [h1, Real.sqrt_sq (by positivity)]
    have hsin : Real.sin α = v.2 / r := by
      dsimp only [α]
      split_ifs with hy
      · rw [hsin_arccos, abs_of_nonneg hy]
      · rw [Real.sin_neg, hsin_arccos, abs_of_neg (lt_of_not_ge hy)]
        ring
    have hdot_eq : ∀ θ, |dotDir v θ| = r * |Real.cos (θ - α)| := by
      intro θ
      have h1 : dotDir v θ = r * Real.cos (θ - α) := by
        rw [Real.cos_sub, hcos, hsin]
        dsimp only [dotDir]
        field_simp [hr_pos.ne']
      rw [h1, abs_mul, abs_of_pos hr_pos]
    simp_rw [hdot_eq, intervalIntegral.integral_const_mul, integral_abs_cos_sub]
    ring

/-- **Theorem 10.2 (Exact Segment Mean-Width)**:
For any two points `u, v ∈ ℝ²`, `W({u, v}) = ‖u - v‖₂`. -/
theorem meanWidth_pair (u v : ℝ × ℝ) :
    meanWidth ({u, v} : Finset (ℝ × ℝ)) (by simp) = ptNorm (u - v) := by
  have hdir : ∀ θ, dirWidth ({u, v} : Finset (ℝ × ℝ)) (by simp) θ = |dotDir (u - v) θ| := by
    intro θ
    rw [dirWidth, supportFn, supportFn,
      Finset.sup'_insert (Finset.singleton_nonempty v),
      Finset.sup'_insert (Finset.singleton_nonempty v),
      Finset.sup'_singleton, Finset.sup'_singleton]
    simp only [dotDir_add_pi, dotDir_sub]
    rcases le_total (dotDir u θ) (dotDir v θ) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      ring
  unfold meanWidth
  simp_rw [hdir, integral_abs_dotDir_eq_four_mul_ptNorm]
  ring

/-- Minkowski sum of two finite subsets of `ℝ²`. -/
noncomputable def minkowskiSum (S₁ S₂ : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  S₁.biUnion fun u => S₂.image fun v => u + v

lemma minkowskiSum_nonempty {S₁ S₂ : Finset (ℝ × ℝ)} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    (minkowskiSum S₁ S₂).Nonempty := by
  rcases h₁ with ⟨u, hu⟩
  rcases h₂ with ⟨v, hv⟩
  exact ⟨u + v, Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩⟩

lemma supportFn_minkowskiSum {S₁ S₂ : Finset (ℝ × ℝ)} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (θ : ℝ) :
    supportFn (minkowskiSum S₁ S₂) (minkowskiSum_nonempty h₁ h₂) θ =
      supportFn S₁ h₁ θ + supportFn S₂ h₂ θ := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun w hw => ?_
    rcases Finset.mem_biUnion.mp hw with ⟨u, hu, hw'⟩
    rcases Finset.mem_image.mp hw' with ⟨v, hv, rfl⟩
    rw [dotDir_add]
    exact add_le_add (Finset.le_sup' (fun x => dotDir x θ) hu)
      (Finset.le_sup' (fun y => dotDir y θ) hv)
  · obtain ⟨u, hu, hmax₁⟩ := Finset.exists_mem_eq_sup' h₁ (fun x => dotDir x θ)
    obtain ⟨v, hv, hmax₂⟩ := Finset.exists_mem_eq_sup' h₂ (fun y => dotDir y θ)
    have hmem : u + v ∈ minkowskiSum S₁ S₂ :=
      Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
    calc
      supportFn S₁ h₁ θ + supportFn S₂ h₂ θ = dotDir u θ + dotDir v θ := by
        rw [supportFn, supportFn, hmax₁, hmax₂]
      _ = dotDir (u + v) θ := (dotDir_add u v θ).symm
      _ ≤ supportFn (minkowskiSum S₁ S₂) (minkowskiSum_nonempty h₁ h₂) θ :=
        Finset.le_sup' (fun w => dotDir w θ) hmem

/-- **Theorem 10.3 (Unconditional ATG Minkowski / Tensor Additivity of Mean-Width)**:
For any nonempty finite `S₁, S₂ ⊂ ℝ²`, `W(S₁ + S₂) = W(S₁) + W(S₂)`. -/
theorem meanWidth_minkowski_add {S₁ S₂ : Finset (ℝ × ℝ)} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    meanWidth (minkowskiSum S₁ S₂) (minkowskiSum_nonempty h₁ h₂) =
      meanWidth S₁ h₁ + meanWidth S₂ h₂ := by
  have hdir : ∀ θ, dirWidth (minkowskiSum S₁ S₂) (minkowskiSum_nonempty h₁ h₂) θ =
      dirWidth S₁ h₁ θ + dirWidth S₂ h₂ θ := fun θ => by
    unfold dirWidth
    rw [supportFn_minkowskiSum h₁ h₂ θ, supportFn_minkowskiSum h₁ h₂ (θ + Real.pi)]
    ring
  unfold meanWidth
  simp_rw [hdir]
  rw [intervalIntegral.integral_add (intervalIntegrable_dirWidth S₁ h₁)
    (intervalIntegrable_dirWidth S₂ h₂)]
  ring

/-- **Theorem 10.4 (Monotonicity of Mean-Width)**: `S₁ ⊆ S₂ → W(S₁) ≤ W(S₂)`. -/
theorem meanWidth_mono {S₁ S₂ : Finset (ℝ × ℝ)} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hsub : S₁ ⊆ S₂) :
    meanWidth S₁ h₁ ≤ meanWidth S₂ h₂ := by
  have hle : ∀ θ, dirWidth S₁ h₁ θ ≤ dirWidth S₂ h₂ θ := fun θ =>
    add_le_add (Finset.sup'_mono (fun v => dotDir v θ) hsub h₁)
      (Finset.sup'_mono (fun v => dotDir v (θ + Real.pi)) hsub h₁)
  unfold meanWidth
  have hint := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (intervalIntegrable_dirWidth S₁ h₁) (intervalIntegrable_dirWidth S₂ h₂) (fun θ _ => hle θ)
  linarith

/-- **Theorem 10.5 (Translation Invariance of Mean-Width)**: `W(S + {t}) = W(S)`. -/
theorem meanWidth_translate {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) (t : ℝ × ℝ) :
    meanWidth (S.image (· + t)) (hS.image _) = meanWidth S hS := by
  have hdir : ∀ θ, dirWidth (S.image (· + t)) (hS.image _) θ = dirWidth S hS θ := by
    intro θ
    have hsup : ∀ φ, supportFn (S.image (· + t)) (hS.image _) φ = supportFn S hS φ + dotDir t φ := by
      intro φ
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun w hw => ?_
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        rw [dotDir_add]
        exact add_le_add (Finset.le_sup' (fun x => dotDir x φ) hv) le_rfl
      · obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun x => dotDir x φ)
        calc
          supportFn S hS φ + dotDir t φ = dotDir v φ + dotDir t φ := by rw [supportFn, hmax]
          _ = dotDir (v + t) φ := (dotDir_add v t φ).symm
          _ ≤ supportFn (S.image (· + t)) (hS.image _) φ :=
            Finset.le_sup' (fun w => dotDir w φ) (Finset.mem_image_of_mem (· + t) hv)
    simp only [dirWidth, hsup, dotDir_add_pi]
    ring
  unfold meanWidth
  simp_rw [hdir]

/-- **Theorem 10.6 (Homogeneity of Mean-Width)**: `W(λ • S) = |λ| · W(S)`. -/
theorem meanWidth_smul {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) (c : ℝ) :
    meanWidth (S.image (c • ·)) (hS.image _) = |c| * meanWidth S hS := by
  have hdir : ∀ θ, dirWidth (S.image (c • ·)) (hS.image _) θ = |c| * dirWidth S hS θ := by
    intro θ
    have hsup_pos : ∀ (k : ℝ), 0 ≤ k → ∀ φ,
        supportFn (S.image (k • ·)) (hS.image _) φ = k * supportFn S hS φ := by
      intro k hk φ
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun w hw => ?_
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        rw [dotDir_smul]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x => dotDir x φ) hv) hk
      · obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun x => dotDir x φ)
        calc
          k * supportFn S hS φ = k * dotDir v φ := by rw [supportFn, hmax]
          _ = dotDir (k • v) φ := (dotDir_smul k v φ).symm
          _ ≤ supportFn (S.image (k • ·)) (hS.image _) φ :=
            Finset.le_sup' (fun w => dotDir w φ) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc, dirWidth, hsup_pos c hc θ, hsup_pos c hc (θ + Real.pi), dirWidth]
      ring
    · rw [abs_of_nonpos hc]
      have hneg : ∀ φ, supportFn (S.image (c • ·)) (hS.image _) φ =
          (-c) * supportFn S hS (φ + Real.pi) := by
        intro φ
        have hnc : 0 ≤ -c := by linarith
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun w hw => ?_
          rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
          rw [dotDir_smul, show c * dotDir v φ = (-c) * dotDir v (φ + Real.pi) by
            rw [dotDir_add_pi]; ring]
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x => dotDir x (φ + Real.pi)) hv) hnc
        · obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun x => dotDir x (φ + Real.pi))
          calc
            (-c) * supportFn S hS (φ + Real.pi) = (-c) * dotDir v (φ + Real.pi) := by
              rw [supportFn, hmax]
            _ = dotDir (c • v) φ := by rw [dotDir_smul, dotDir_add_pi]; ring
            _ ≤ supportFn (S.image (c • ·)) (hS.image _) φ :=
              Finset.le_sup' (fun w => dotDir w φ) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      have hpi2 : ∀ v, dotDir v (θ + Real.pi + Real.pi) = dotDir v θ := fun v => by
        rw [dotDir_add_pi, dotDir_add_pi, neg_neg]
      have hsup2 : supportFn S hS (θ + Real.pi + Real.pi) = supportFn S hS θ := by
        unfold supportFn
        congr 1; ext v; exact hpi2 v
      rw [dirWidth, hneg θ, hneg (θ + Real.pi), hsup2, dirWidth]
      ring
  unfold meanWidth
  simp_rw [hdir, intervalIntegral.integral_const_mul]
  ring

/-- **Theorem 10.7 (Convex-Hull Invariance of Mean-Width)**:
Adding any point `p ∈ convexHull ℝ S` leaves the ATG mean-width strictly unchanged:
`W(S ∪ {p}) = W(S)`. -/
theorem meanWidth_insert_mem_convexHull {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ (S : Set (ℝ × ℝ))) :
    meanWidth (insert p S) (Finset.insert_nonempty p S) = meanWidth S hS := by
  have hsup : ∀ θ, supportFn (insert p S) (Finset.insert_nonempty p S) θ = supportFn S hS θ := by
    intro θ
    let H : Set (ℝ × ℝ) := {v | dotDir v θ ≤ supportFn S hS θ}
    have hH_conv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      change dotDir (a • x + b • y) θ ≤ supportFn S hS θ
      rw [dotDir_add, dotDir_smul, dotDir_smul]
      calc
        a * dotDir x θ + b * dotDir y θ
            ≤ a * supportFn S hS θ + b * supportFn S hS θ :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * supportFn S hS θ := by ring
        _ = supportFn S hS θ := by rw [hab, one_mul]
    have hS_sub : (S : Set (ℝ × ℝ)) ⊆ H := fun v hv =>
      Finset.le_sup' (fun x => dotDir x θ) (Finset.mem_coe.mp hv)
    have hp_le : dotDir p θ ≤ supportFn S hS θ := convexHull_min hS_sub hH_conv hp
    rw [supportFn, Finset.sup'_insert hS]
    exact max_eq_right hp_le
  have hdir : ∀ θ, dirWidth (insert p S) (Finset.insert_nonempty p S) θ = dirWidth S hS θ :=
    fun θ => by simp only [dirWidth, hsup]
  unfold meanWidth
  simp_rw [hdir]

/-- Pointwise zero-sum max identity: if `x + y + z = 0`, then
`max (max |x| |y|) |z| = (|x| + |y| + |z|) / 2`. -/
lemma max_abs_eq_half_sum_of_add_eq_zero {x y z : ℝ} (h : x + y + z = 0) :
    max (max |x| |y|) |z| = (|x| + |y| + |z|) / 2 := by
  rcases le_total 0 x with hx | hx <;>
  rcases le_total 0 y with hy | hy <;>
  rcases le_total 0 z with hz | hz
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    simp [hx0, hy0, hz0]
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos hz]
    have hzx : x ≤ -z := by linarith
    have hzy : y ≤ -z := by linarith
    rw [max_eq_right (max_le hzx hzy)]; linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg hz]
    have hyx : x ≤ -y := by linarith
    have hyz : z ≤ -y := by linarith
    rw [max_eq_right hyx, max_eq_left hyz]; linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hz]
    have hxy : -y ≤ x := by linarith
    have hxz : -z ≤ x := by linarith
    rw [max_eq_left hxy, max_eq_left hxz]; linarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonneg hz]
    have hxy : y ≤ -x := by linarith
    have hxz : z ≤ -x := by linarith
    rw [max_eq_left hxy, max_eq_left hxz]; linarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hz]
    have hyx : -x ≤ y := by linarith
    have hyz : -z ≤ y := by linarith
    rw [max_eq_right hyx, max_eq_left hyz]; linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hz]
    have hzx : -x ≤ z := by linarith
    have hzy : -y ≤ z := by linarith
    rw [max_eq_right (max_le hzx hzy)]; linarith
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    simp [hx0, hy0, hz0]

/-- **Theorem 10.8 (Unconditional ATG Cauchy–Crofton Triangle Perimeter Identity)**:
For **ALL** three points `A, B, C ∈ ℝ²` (including degenerate collinear triples!),
`W({A, B, C}) = (1/2) · (‖A - B‖₂ + ‖B - C‖₂ + ‖C - A‖₂) = (1/2) · perimeter(△ABC)`. -/
theorem meanWidth_triple_eq_half_perimeter (A B C : ℝ × ℝ) :
    meanWidth ({A, B, C} : Finset (ℝ × ℝ)) (by simp) =
      (1 / 2 : ℝ) * (ptNorm (A - B) + ptNorm (B - C) + ptNorm (C - A)) := by
  have hdir : ∀ θ, dirWidth ({A, B, C} : Finset (ℝ × ℝ)) (by simp) θ =
      (|dotDir (A - B) θ| + |dotDir (B - C) θ| + |dotDir (C - A) θ|) / 2 := by
    intro θ
    set a : ℝ := dotDir A θ
    set b : ℝ := dotDir B θ
    set c : ℝ := dotDir C θ
    have h1 : dirWidth ({A, B, C} : Finset (ℝ × ℝ)) (by simp) θ =
        max (max |a - b| |b - c|) |c - a| := by
      have hBC : ({B, C} : Finset (ℝ × ℝ)).Nonempty := by simp
      have hC : ({C} : Finset (ℝ × ℝ)).Nonempty := by simp
      rw [dirWidth, supportFn, supportFn,
        Finset.sup'_insert hBC, Finset.sup'_insert hC, Finset.sup'_singleton,
        Finset.sup'_insert hBC, Finset.sup'_insert hC, Finset.sup'_singleton]
      simp only [dotDir_add_pi]
      change max a (max b c) + max (-a) (max (-b) (-c)) = max (max |a - b| |b - c|) |c - a|
      rcases le_total a b with hab | hab <;>
      rcases le_total b c with hbc | hbc <;>
      rcases le_total a c with hac | hac
      · rw [max_eq_right hbc, max_eq_right hac,
          max_eq_left (show -c ≤ -b by linarith), max_eq_left (show -b ≤ -a by linarith),
          abs_of_nonpos (by linarith : a - b ≤ 0), abs_of_nonpos (by linarith : b - c ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ c - a)]
        rw [max_eq_right (max_le (by linarith) (by linarith))]; ring
      · have hab' : a = b := by linarith
        have hbc' : b = c := by linarith
        simp [hab', hbc']
      · rw [max_eq_left hbc, max_eq_right hab,
          max_eq_right (show -b ≤ -c by linarith), max_eq_left (show -c ≤ -a by linarith),
          abs_of_nonpos (by linarith : a - b ≤ 0), abs_of_nonneg (by linarith : 0 ≤ b - c),
          abs_of_nonneg (by linarith : 0 ≤ c - a)]
        rw [max_eq_left (by linarith : b - c ≤ -(a - b)),
          max_eq_left (by linarith : c - a ≤ -(a - b))]; ring
      · rw [max_eq_left hbc, max_eq_right hab,
          max_eq_right (show -b ≤ -c by linarith), max_eq_right (show -a ≤ -c by linarith),
          abs_of_nonpos (by linarith : a - b ≤ 0), abs_of_nonneg (by linarith : 0 ≤ b - c),
          abs_of_nonpos (by linarith : c - a ≤ 0)]
        rw [max_eq_right (by linarith : -(a - b) ≤ b - c),
          max_eq_left (by linarith : -(c - a) ≤ b - c)]; ring
      · rw [max_eq_right hbc, max_eq_right hac,
          max_eq_left (show -c ≤ -b by linarith), max_eq_right (show -a ≤ -b by linarith),
          abs_of_nonneg (by linarith : 0 ≤ a - b), abs_of_nonpos (by linarith : b - c ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ c - a)]
        rw [max_eq_right (by linarith : a - b ≤ -(b - c)),
          max_eq_left (by linarith : c - a ≤ -(b - c))]; ring
      · rw [max_eq_right hbc, max_eq_left hac,
          max_eq_left (show -c ≤ -b by linarith), max_eq_right (show -a ≤ -b by linarith),
          abs_of_nonneg (by linarith : 0 ≤ a - b), abs_of_nonpos (by linarith : b - c ≤ 0),
          abs_of_nonpos (by linarith : c - a ≤ 0)]
        rw [max_eq_left (by linarith : -(b - c) ≤ a - b),
          max_eq_left (by linarith : -(c - a) ≤ a - b)]; ring
      · have hab' : a = b := by linarith
        have hbc' : b = c := by linarith
        simp [hab', hbc']
      · rw [max_eq_left hbc, max_eq_left hab,
          max_eq_right (show -b ≤ -c by linarith), max_eq_right (show -a ≤ -c by linarith),
          abs_of_nonneg (by linarith : 0 ≤ a - b), abs_of_nonneg (by linarith : 0 ≤ b - c),
          abs_of_nonpos (by linarith : c - a ≤ 0)]
        rw [max_eq_right (max_le (by linarith) (by linarith))]; ring
    have hzero : (a - b) + (b - c) + (c - a) = 0 := by ring
    rw [h1, max_abs_eq_half_sum_of_add_eq_zero hzero]
    simp only [dotDir_sub, a, b, c]
  have hint : ∀ v : ℝ × ℝ, IntervalIntegrable (fun θ => |dotDir v θ|) volume 0 (2 * Real.pi) :=
    fun v => (continuous_dotDir v).abs.intervalIntegrable 0 (2 * Real.pi)
  unfold meanWidth
  simp_rw [hdir, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add ((hint (A - B)).add (hint (B - C))) (hint (C - A)),
    intervalIntegral.integral_add (hint (A - B)) (hint (B - C)),
    integral_abs_dotDir_eq_four_mul_ptNorm,
    integral_abs_dotDir_eq_four_mul_ptNorm,
    integral_abs_dotDir_eq_four_mul_ptNorm]
  ring

/-- **Theorem 10.9 (Unconditional Isoperimetric Diameter–Width Bounds)**:
For every nonempty finite `S ⊂ ℝ²`:
(1) `‖u - v‖₂ ≤ W(S)` for all `u, v ∈ S`, and
(2) `W(S) ≤ (π/2) · max_{u, v ∈ S} ‖u - v‖₂`. -/
theorem diam_le_meanWidth {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {u v : ℝ × ℝ} (hu : u ∈ S) (hv : v ∈ S) :
    ptNorm (u - v) ≤ meanWidth S hS := by
  have hsub : ({u, v} : Finset (ℝ × ℝ)) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  rw [← meanWidth_pair u v]
  exact meanWidth_mono (by simp) hS hsub

theorem meanWidth_le_pi_div_two_mul_diam {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) :
    meanWidth S hS ≤ (Real.pi / 2) *
      ((S ×ˢ S).sup' (hS.product hS) (fun p => ptNorm (p.1 - p.2))) := by
  set D : ℝ := (S ×ˢ S).sup' (hS.product hS) (fun p => ptNorm (p.1 - p.2))
  have hle : ∀ θ, dirWidth S hS θ ≤ D := by
    intro θ
    obtain ⟨u, hu, hmax₁⟩ := Finset.exists_mem_eq_sup' hS (fun x => dotDir x θ)
    obtain ⟨v, hv, hmax₂⟩ := Finset.exists_mem_eq_sup' hS (fun y => dotDir y (θ + Real.pi))
    have hmem : (u, v) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hu, hv⟩
    calc
      dirWidth S hS θ = dotDir u θ + dotDir v (θ + Real.pi) := by
        rw [dirWidth, supportFn, supportFn, hmax₁, hmax₂]
      _ = dotDir (u - v) θ := by rw [dotDir_add_pi, dotDir_sub]; ring
      _ ≤ |dotDir (u - v) θ| := le_abs_self _
      _ ≤ ptNorm (u - v) := abs_dotDir_le_ptNorm (u - v) θ
      _ ≤ D := Finset.le_sup' (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ptNorm (p.1 - p.2)) hmem
  unfold meanWidth
  have hint := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (intervalIntegrable_dirWidth S hS) intervalIntegrable_const (fun θ _ => hle θ)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith

/-- **Theorem 10.10 (Unconditional 3-Site Adelic Placed-Tensor Height Comparison)**:
For any positive real triple `a + b = c` (`a, b > 0`), the ATG planar mean-width of the
3-site simplex `T(a, b) = {(0, 0), (a, 0), (0, b)}` satisfies:
1. `((1 + 1/√2)/2) · c ≤ W(T(a, b)) ≤ c`, and
2. `|log W(T(a, b)) - log c| ≤ log 2`. -/
theorem abc_meanWidth_height_comparison {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) :
    ((1 + 1 / Real.sqrt 2) / 2) * c ≤
        meanWidth ({(0, 0), (a, 0), (0, b)} : Finset (ℝ × ℝ)) (by simp) ∧
      meanWidth ({(0, 0), (a, 0), (0, b)} : Finset (ℝ × ℝ)) (by simp) ≤ c ∧
      |Real.log (meanWidth ({(0, 0), (a, 0), (0, b)} : Finset (ℝ × ℝ)) (by simp)) - Real.log c| ≤
        Real.log 2 := by
  have hc : 0 < c := by linarith
  have hW : meanWidth ({(0, 0), (a, 0), (0, b)} : Finset (ℝ × ℝ)) (by simp) =
      (1 / 2 : ℝ) * (c + Real.sqrt (a ^ 2 + b ^ 2)) := by
    rw [meanWidth_triple_eq_half_perimeter]
    have h1 : ptNorm ((0, 0) - (a, 0)) = a := by
      simp [ptNorm, Real.sqrt_sq ha.le]
    have h2 : ptNorm ((a, 0) - (0, b)) = Real.sqrt (a ^ 2 + b ^ 2) := by
      simp [ptNorm]
    have h3 : ptNorm ((0, b) - (0, 0)) = b := by
      simp [ptNorm, Real.sqrt_sq hb.le]
    rw [h1, h2, h3, ← hadd]
    ring
  have hsqrt_le : Real.sqrt (a ^ 2 + b ^ 2) ≤ c := by
    rw [← Real.sqrt_sq hc.le]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hsqrt_ge : c / Real.sqrt 2 ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ hs2, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)]
    rw [← Real.sqrt_sq hc.le]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (a - b)]
  have hlow : ((1 + 1 / Real.sqrt 2) / 2) * c ≤
      meanWidth ({(0, 0), (a, 0), (0, b)} : Finset (ℝ × ℝ)) (by simp) := by
    rw [hW]
    have h1 : (1 / 2 : ℝ) * (c + c / Real.sqrt 2) = ((1 + 1 / Real.sqrt 2) / 2) * c := by ring
    linarith
  have hhigh : meanWidth ({(0, 0), (a, 0), (0, b)} : Finset (ℝ × ℝ)) (by simp) ≤ c := by
    rw [hW]
    linarith
  have hW_pos : 0 < meanWidth ({(0, 0), (a, 0), (0, b)} : Finset (ℝ × ℝ)) (by simp) := by
    have : 0 < (1 + 1 / Real.sqrt 2) / 2 := by positivity
    nlinarith
  have hlog : |Real.log (meanWidth ({(0, 0), (a, 0), (0, b)} : Finset (ℝ × ℝ)) (by simp)) -
      Real.log c| ≤ Real.log 2 := by
    have hle0 : Real.log (meanWidth ({(0, 0), (a, 0), (0, b)} : Finset (ℝ × ℝ)) (by simp)) ≤
        Real.log c := Real.log_le_log hW_pos hhigh
    rw [abs_of_nonpos (by linarith)]
    have hhalf_le : c / 2 ≤ meanWidth ({(0, 0), (a, 0), (0, b)} : Finset (ℝ × ℝ)) (by simp) := by
      have : (1 / 2 : ℝ) ≤ (1 + 1 / Real.sqrt 2) / 2 := by
        have : 0 < 1 / Real.sqrt 2 := by positivity
        linarith
      nlinarith
    have hlog_half : Real.log (c / 2) ≤
        Real.log (meanWidth ({(0, 0), (a, 0), (0, b)} : Finset (ℝ × ℝ)) (by simp)) :=
      Real.log_le_log (by positivity) hhalf_le
    rw [Real.log_div hc.ne' (by norm_num)] at hlog_half
    linarith
  exact ⟨hlow, hhigh, hlog⟩

/-- **Theorem 10.11 (Unconditional ATG Proposition 9.3 — Placewise-Choice Decomposition)**:
For any finite set of places `V`, nonempty finite tensor rank index set `J`, archimedean
indicator `isArch : ι → Bool`, positive local norms `T_v > 0` and `N_v(j) > 0` satisfying
the archimedean triangle inequality `T_v ≤ ∑_{j ∈ J} N_v(j)` at archimedean places and the
ultrametric inequality `T_v ≤ max_{j ∈ J} N_v(j)` at non-archimedean places, there exists
a placewise choice function `σ : ι → κ` (`∀ v ∈ V, σ v ∈ J`) such that
`∑_{v ∈ V} log T_v ≤ ∑_{v ∈ V} log N_v(σ v) + #{v ∈ V | isArch v} · log |J|`. -/
theorem placewise_choice_log_bound {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (V : Finset ι) (J : Finset κ) (hJ : J.Nonempty) (isArch : ι → Bool)
    (T : ι → ℝ) (N : ι → κ → ℝ)
    (hT_pos : ∀ v ∈ V, 0 < T v)
    (hN_pos : ∀ v ∈ V, ∀ j ∈ J, 0 < N v j)
    (hlocal : ∀ v ∈ V, T v ≤ if isArch v then ∑ j ∈ J, N v j else J.sup' hJ (N v)) :
    ∃ σ : ι → κ, (∀ v ∈ V, σ v ∈ J) ∧
      ∑ v ∈ V, Real.log (T v) ≤
        (∑ v ∈ V, Real.log (N v (σ v))) +
          ((V.filter (fun v => isArch v = true)).card : ℝ) * Real.log (J.card : ℝ) := by
  classical
  have hex : ∀ v : ι, ∃ j ∈ J, ∀ k ∈ J, N v k ≤ N v j := fun v => by
    obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' hJ (N v)
    exact ⟨j, hj, fun k hk => hmax ▸ Finset.le_sup' (N v) hk⟩
  choose σ hσ_mem hσ_max using hex
  refine ⟨σ, fun v _ => hσ_mem v, ?_⟩
  have hpoint : ∀ v ∈ V, Real.log (T v) ≤
      Real.log (N v (σ v)) +
        (if isArch v = true then Real.log (J.card : ℝ) else 0) := by
    intro v hv
    have hloc := hlocal v hv
    have hNv_pos : 0 < N v (σ v) := hN_pos v hv (σ v) (hσ_mem v)
    have hJ_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    cases harch : isArch v
    · simp only [harch, Bool.false_eq_true, ↓reduceIte, add_zero] at hloc ⊢
      have hsup_le : J.sup' hJ (N v) ≤ N v (σ v) := Finset.sup'_le hJ _ fun k hk => hσ_max v k hk
      exact Real.log_le_log (hT_pos v hv) (hloc.trans hsup_le)
    · simp only [harch, ↓reduceIte] at hloc ⊢
      have hsum_le : ∑ j ∈ J, N v j ≤ (J.card : ℝ) * N v (σ v) := by
        calc
          ∑ j ∈ J, N v j ≤ ∑ _j ∈ J, N v (σ v) := Finset.sum_le_sum fun k hk => hσ_max v k hk
          _ = (J.card : ℝ) * N v (σ v) := by simp
      calc
        Real.log (T v) ≤ Real.log ((J.card : ℝ) * N v (σ v)) :=
          Real.log_le_log (hT_pos v hv) (hloc.trans hsum_le)
        _ = Real.log (J.card : ℝ) + Real.log (N v (σ v)) :=
          Real.log_mul hJ_pos.ne' hNv_pos.ne'
        _ = Real.log (N v (σ v)) + Real.log (J.card : ℝ) := add_comm _ _
  calc
    ∑ v ∈ V, Real.log (T v)
        ≤ ∑ v ∈ V, (Real.log (N v (σ v)) +
            (if isArch v = true then Real.log (J.card : ℝ) else 0)) :=
          Finset.sum_le_sum hpoint
    _ = (∑ v ∈ V, Real.log (N v (σ v))) +
        ∑ v ∈ V, (if isArch v = true then Real.log (J.card : ℝ) else 0) := Finset.sum_add_distrib
    _ = (∑ v ∈ V, Real.log (N v (σ v))) +
        ((V.filter (fun v => isArch v = true)).card : ℝ) * Real.log (J.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- **Theorem 10.12 (Unconditional Adelic Truncated-Radical Decomposition)**:
For every positive natural number `n > 0`,
`log n = log(radical n) + ∑_{p ∈ n.primeFactors} (n.factorization p - 1) · log p`. -/
theorem log_eq_log_radical_add_ramification {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ) = Real.log (radical n : ℝ) +
      ∑ p ∈ n.primeFactors, ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hn.ne').symm
  have hsplit : n = radical n * ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
    unfold radical
    rw [← Finset.prod_mul_distrib]
    conv_lhs => rw [hfac]
    refine Finset.prod_congr rfl fun p hp => ?_
    have he : 1 ≤ n.factorization p := by
      have hp' := Nat.mem_primeFactors.mp hp
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    calc
      p ^ (n.factorization p) = p ^ (1 + (n.factorization p - 1)) := by congr 1; omega
      _ = id p * p ^ (n.factorization p - 1) := by rw [pow_add, pow_one]; rfl
  have hram_pos : (0 : ℝ) < (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) : ℕ) := by
    exact_mod_cast Finset.prod_pos fun p hp =>
      Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
  have hrad_pos : (0 : ℝ) < (radical n : ℝ) := by exact_mod_cast radical_pos n
  have hcast : (n : ℝ) = (radical n : ℝ) *
      ((∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) : ℕ) : ℝ) := by
    exact_mod_cast hsplit
  rw [hcast, Real.log_mul hrad_pos.ne' hram_pos.ne']
  congr 1
  push_cast
  rw [Real.log_prod fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) _

/-! ============================================================================
    PART II: UNCONDITIONAL POLYNOMIAL ATG (THEOREMS A & B + 5 BREAKTHROUGHS)
    ============================================================================ -/

section PolynomialATG

variable {K : Type*} [Field K] [DecidableEq K]

/-- Squarefree kernel `radPoly P := P / gcd(P, P')` in `K[X]`. -/
noncomputable def radPoly (P : Polynomial K) : Polynomial K :=
  P / EuclideanDomain.gcd P P.derivative

/-- Exact radical degree `deg(rad P) = deg P - deg gcd(P, P')` in `K[X]`. -/
noncomputable def polyRadDeg (P : Polynomial K) : ℕ :=
  P.natDegree - (EuclideanDomain.gcd P P.derivative).natDegree

lemma gcd_deriv_ne_zero {P : Polynomial K} (hP : P ≠ 0) :
    EuclideanDomain.gcd P P.derivative ≠ 0 := by
  intro h0
  have hdvd : EuclideanDomain.gcd P P.derivative ∣ P := EuclideanDomain.gcd_dvd_left P P.derivative
  rw [h0, zero_dvd_iff] at hdvd
  exact hP hdvd

lemma radPoly_mul_gcd' {P : Polynomial K} (hP : P ≠ 0) :
    radPoly P * EuclideanDomain.gcd P P.derivative = P := by
  unfold radPoly
  rw [mul_comm]
  exact EuclideanDomain.mul_div_cancel' (gcd_deriv_ne_zero hP)
    (EuclideanDomain.gcd_dvd_left P P.derivative)

lemma radPoly_ne_zero {P : Polynomial K} (hP : P ≠ 0) : radPoly P ≠ 0 := by
  intro h0
  have := radPoly_mul_gcd' hP
  rw [h0, zero_mul] at this
  exact hP this.symm

lemma radPoly_natDegree_eq {P : Polynomial K} (hP : P ≠ 0) :
    (radPoly P).natDegree = polyRadDeg P := by
  have hmul := radPoly_mul_gcd' hP
  have hdeg : (radPoly P).natDegree + (EuclideanDomain.gcd P P.derivative).natDegree = P.natDegree := by
    rw [← Polynomial.natDegree_mul (radPoly_ne_zero hP) (gcd_deriv_ne_zero hP), hmul]
  unfold polyRadDeg
  omega

lemma polyRadDeg_le_natDegree (P : Polynomial K) : polyRadDeg P ≤ P.natDegree :=
  Nat.sub_le _ _

lemma natDegree_eq_of_associated {P Q : Polynomial K} (h : Associated P Q) :
    P.natDegree = Q.natDegree := by
  rcases h with ⟨u, rfl⟩
  by_cases hP : P = 0
  · simp [hP]
  · have hu_ne : (u : Polynomial K) ≠ 0 := u.ne_zero
    have hu_deg : (u : Polynomial K).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw [Polynomial.natDegree_mul hP hu_ne, hu_deg, add_zero]

lemma natDegree_gcd_deriv_le (P : Polynomial K) (hP : P ≠ 0) :
    (EuclideanDomain.gcd P P.derivative).natDegree ≤ P.natDegree :=
  Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left P P.derivative) hP

omit [DecidableEq K] in
lemma isCoprime_of_dvd_left_poly {A B C : Polynomial K} (h : IsCoprime A B) (hC : C ∣ A) :
    IsCoprime C B := by
  rcases h with ⟨u, v, huv⟩
  rcases hC with ⟨w, rfl⟩
  exact ⟨u * w, v, by rw [← huv]; ring⟩

omit [DecidableEq K] in
lemma isCoprime_of_dvd_of_isCoprime {A B C D : Polynomial K}
    (h : IsCoprime A B) (hC : C ∣ A) (hD : D ∣ B) : IsCoprime C D :=
  (isCoprime_of_dvd_left_poly (isCoprime_of_dvd_left_poly h hC).symm hD).symm

lemma gcd_deriv_mul_associated_of_isCoprime {P Q : Polynomial K}
    (hcop : IsCoprime P Q) (hP : P ≠ 0) (_hQ : Q ≠ 0) :
    Associated (EuclideanDomain.gcd (P * Q) (P * Q).derivative)
      (EuclideanDomain.gcd P P.derivative * EuclideanDomain.gcd Q Q.derivative) := by
  set GP := EuclideanDomain.gcd P P.derivative
  set GQ := EuclideanDomain.gcd Q Q.derivative
  set GPQ := EuclideanDomain.gcd (P * Q) (P * Q).derivative
  have h1 : GP * GQ ∣ GPQ := by
    have hcopG : IsCoprime GP GQ :=
      isCoprime_of_dvd_of_isCoprime hcop (EuclideanDomain.gcd_dvd_left _ _)
        (EuclideanDomain.gcd_dvd_left _ _)
    have hGP : GP ∣ GPQ := EuclideanDomain.dvd_gcd
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) Q)
      (by
        rw [Polynomial.derivative_mul]
        exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) Q)
          (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) Q.derivative))
    have hGQ : GQ ∣ GPQ := EuclideanDomain.dvd_gcd
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) P)
      (by
        rw [Polynomial.derivative_mul]
        exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) P.derivative)
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) P))
    exact hcopG.mul_dvd hGP hGQ
  have h2 : GPQ ∣ GP * GQ := by
    set D₁ := EuclideanDomain.gcd GPQ P
    set D₂ := EuclideanDomain.gcd GPQ Q
    have hD₁_ne : D₁ ≠ 0 := by
      intro h0
      have : D₁ ∣ P := EuclideanDomain.gcd_dvd_right _ _
      rw [h0, zero_dvd_iff] at this
      exact hP this
    have hD₁_dvd_GPQ : D₁ ∣ GPQ := EuclideanDomain.gcd_dvd_left _ _
    have hD₁_dvd_P : D₁ ∣ P := EuclideanDomain.gcd_dvd_right _ _
    have hD₁_dvd_GP : D₁ ∣ GP := by
      refine EuclideanDomain.dvd_gcd hD₁_dvd_P ?_
      have hderiv : D₁ ∣ P.derivative * Q + P * Q.derivative := by
        rw [← Polynomial.derivative_mul]
        exact dvd_trans hD₁_dvd_GPQ (EuclideanDomain.gcd_dvd_right _ _)
      have hPQ' : D₁ ∣ P * Q.derivative := dvd_mul_of_dvd_left hD₁_dvd_P _
      have hP'Q : D₁ ∣ P.derivative * Q := (dvd_add_left hPQ').mp hderiv
      have hcopDQ : IsCoprime D₁ Q := isCoprime_of_dvd_left_poly hcop hD₁_dvd_P
      exact hcopDQ.dvd_of_dvd_mul_right hP'Q
    have hD₂_dvd_GPQ : D₂ ∣ GPQ := EuclideanDomain.gcd_dvd_left _ _
    have hD₂_dvd_Q : D₂ ∣ Q := EuclideanDomain.gcd_dvd_right _ _
    have hD₂_dvd_GQ : D₂ ∣ GQ := by
      refine EuclideanDomain.dvd_gcd hD₂_dvd_Q ?_
      have hderiv : D₂ ∣ P.derivative * Q + P * Q.derivative := by
        rw [← Polynomial.derivative_mul]
        exact dvd_trans hD₂_dvd_GPQ (EuclideanDomain.gcd_dvd_right _ _)
      have hP'Q : D₂ ∣ P.derivative * Q := dvd_mul_of_dvd_right hD₂_dvd_Q _
      have hPQ' : D₂ ∣ P * Q.derivative := (dvd_add_right hP'Q).mp hderiv
      have hcopDP : IsCoprime D₂ P := isCoprime_of_dvd_left_poly hcop.symm hD₂_dvd_Q
      exact hcopDP.dvd_of_dvd_mul_left hPQ'
    -- Show GPQ ∣ D₁ * D₂ using Bézout for IsCoprime P Q
    rcases hcop with ⟨u, v, huv⟩
    have hGPQ_dvd_mul : GPQ ∣ D₁ * D₂ := by
      have hGPQ_PQ : GPQ ∣ P * Q := EuclideanDomain.gcd_dvd_left _ _
      set E := GPQ / D₁
      have hE : D₁ * E = GPQ := EuclideanDomain.mul_div_cancel' hD₁_ne hD₁_dvd_GPQ
      have hE_dvd_Q : E ∣ Q := by
        -- Show IsCoprime E (P / D₁)
        have hP_eq : D₁ * (P / D₁) = P := EuclideanDomain.mul_div_cancel' hD₁_ne hD₁_dvd_P
        have hcop_EP : IsCoprime E (P / D₁) := by
          have hbez := EuclideanDomain.gcd_eq_gcd_ab GPQ P
          refine ⟨EuclideanDomain.gcdA GPQ P, EuclideanDomain.gcdB GPQ P, ?_⟩
          have hmul : D₁ * (EuclideanDomain.gcdA GPQ P * E + EuclideanDomain.gcdB GPQ P * (P / D₁)) =
              D₁ * 1 := by
            calc
              D₁ * (EuclideanDomain.gcdA GPQ P * E + EuclideanDomain.gcdB GPQ P * (P / D₁))
                  = (D₁ * E) * EuclideanDomain.gcdA GPQ P + (D₁ * (P / D₁)) * EuclideanDomain.gcdB GPQ P := by ring
              _ = GPQ * EuclideanDomain.gcdA GPQ P + P * EuclideanDomain.gcdB GPQ P := by rw [hE, hP_eq]
              _ = D₁ := hbez.symm
              _ = D₁ * 1 := (mul_one D₁).symm
          have := mul_left_cancel₀ hD₁_ne hmul
          simpa [mul_comm] using this
        have hE_dvd_prod : E ∣ (P / D₁) * Q := by
          rcases hGPQ_PQ with ⟨w, hw⟩
          refine ⟨w, ?_⟩
          have : D₁ * ((P / D₁) * Q) = D₁ * (E * w) := by
            calc
              D₁ * ((P / D₁) * Q) = (D₁ * (P / D₁)) * Q := by ring
              _ = P * Q := by rw [hP_eq]
              _ = GPQ * w := hw
              _ = (D₁ * E) * w := by rw [hE]
              _ = D₁ * (E * w) := by ring
          exact mul_left_cancel₀ hD₁_ne this
        exact hcop_EP.dvd_of_dvd_mul_left hE_dvd_prod
      have hE_dvd_D₂ : E ∣ D₂ := EuclideanDomain.dvd_gcd ⟨D₁, by rw [mul_comm]; exact hE.symm⟩ hE_dvd_Q
      rw [← hE]
      exact mul_dvd_mul_left D₁ hE_dvd_D₂
    exact dvd_trans hGPQ_dvd_mul (mul_dvd_mul hD₁_dvd_GP hD₂_dvd_GQ)
  exact associated_of_dvd_dvd h2 h1

/-- Exact additivity of `polyRadDeg` on coprime nonzero polynomials. -/
lemma polyRadDeg_mul_of_isCoprime {P Q : Polynomial K}
    (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    polyRadDeg (P * Q) = polyRadDeg P + polyRadDeg Q := by
  have hassoc := gcd_deriv_mul_associated_of_isCoprime hcop hP hQ
  have hdegG : (EuclideanDomain.gcd (P * Q) (P * Q).derivative).natDegree =
      (EuclideanDomain.gcd P P.derivative).natDegree +
        (EuclideanDomain.gcd Q Q.derivative).natDegree := by
    rw [natDegree_eq_of_associated hassoc,
      Polynomial.natDegree_mul (gcd_deriv_ne_zero hP) (gcd_deriv_ne_zero hQ)]
  have hGP_le := natDegree_gcd_deriv_le P hP
  have hGQ_le := natDegree_gcd_deriv_le Q hQ
  unfold polyRadDeg
  rw [Polynomial.natDegree_mul hP hQ, hdegG]
  omega

variable [CharZero K]

/-- Exact invariance `polyRadDeg (P ^ m) = polyRadDeg P` for `P ≠ 0, m ≥ 1`. -/
lemma polyRadDeg_pow {P : Polynomial K} (hP : P ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    polyRadDeg (P ^ m) = polyRadDeg P := by
  have hPm_ne : P ^ m ≠ 0 := pow_ne_zero m hP
  have hderiv : (P ^ m).derivative = C (m : K) * P ^ (m - 1) * P.derivative := by
    rw [Polynomial.derivative_pow]
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hunit : IsUnit (C (m : K) : Polynomial K) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm_ne)
  have hassoc : Associated (EuclideanDomain.gcd (P ^ m) (P ^ m).derivative)
      (P ^ (m - 1) * EuclideanDomain.gcd P P.derivative) := by
    apply associated_of_dvd_dvd
    · set D := EuclideanDomain.gcd (P ^ m) (P ^ m).derivative
      have hPm1_ne : P ^ (m - 1) ≠ 0 := pow_ne_zero _ hP
      have hPm_eq : P ^ m = P ^ (m - 1) * P := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      have hPm1_dvd_D : P ^ (m - 1) ∣ D := EuclideanDomain.dvd_gcd
        ⟨P, hPm_eq⟩
        (by rw [hderiv]; exact ⟨C (m : K) * P.derivative, by ring⟩)
      set E := D / P ^ (m - 1)
      have hDE : P ^ (m - 1) * E = D := EuclideanDomain.mul_div_cancel' hPm1_ne hPm1_dvd_D
      have hE_P : E ∣ P := by
        rcases EuclideanDomain.gcd_dvd_left (P ^ m) (P ^ m).derivative with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        have hDE' : P ^ (m - 1) * E = EuclideanDomain.gcd (P ^ m) (P ^ m).derivative := hDE
        have : P ^ (m - 1) * P = P ^ (m - 1) * (E * w) := by
          rw [← hPm_eq, hw, ← hDE']; ring
        exact mul_left_cancel₀ hPm1_ne this
      have hE_P' : E ∣ P.derivative := by
        rcases EuclideanDomain.gcd_dvd_right (P ^ m) (P ^ m).derivative with ⟨w, hw⟩
        have h1 : E ∣ C (m : K) * P.derivative := by
          refine ⟨w, ?_⟩
          have : P ^ (m - 1) * (C (m : K) * P.derivative) = P ^ (m - 1) * (E * w) := by
            calc
              P ^ (m - 1) * (C (m : K) * P.derivative) = (P ^ m).derivative := by
                rw [hderiv]; ring
              _ = D * w := hw
              _ = (P ^ (m - 1) * E) * w := by rw [hDE]
              _ = P ^ (m - 1) * (E * w) := by ring
          exact mul_left_cancel₀ hPm1_ne this
        rcases hunit with ⟨u, hu⟩
        rw [← hu] at h1
        exact (Units.dvd_mul_left).mp h1
      rw [← hDE]
      exact mul_dvd_mul_left _ (EuclideanDomain.dvd_gcd hE_P hE_P')
    · refine EuclideanDomain.dvd_gcd ?_ ?_
      · have hPm_eq : P ^ m = P ^ (m - 1) * P := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        rw [hPm_eq]
        exact mul_dvd_mul_left _ (EuclideanDomain.gcd_dvd_left _ _)
      · rw [hderiv]
        have : P ^ (m - 1) * EuclideanDomain.gcd P P.derivative ∣ P ^ (m - 1) * P.derivative :=
          mul_dvd_mul_left _ (EuclideanDomain.gcd_dvd_right _ _)
        exact dvd_trans this ⟨C (m : K), by ring⟩
  have hdegG : (EuclideanDomain.gcd (P ^ m) (P ^ m).derivative).natDegree =
      (m - 1) * P.natDegree + (EuclideanDomain.gcd P P.derivative).natDegree := by
    rw [natDegree_eq_of_associated hassoc,
      Polynomial.natDegree_mul (pow_ne_zero _ hP) (gcd_deriv_ne_zero hP),
      Polynomial.natDegree_pow]
  have hGP_le := natDegree_gcd_deriv_le P hP
  unfold polyRadDeg
  rw [Polynomial.natDegree_pow, hdegG]
  have hmul_sub : m * P.natDegree = (m - 1) * P.natDegree + P.natDegree := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, add_mul, one_mul]
  omega

omit [DecidableEq K] [CharZero K] in
/-- Exact multiplicity of an irreducible `q` in a nonzero `P ∈ K[X]`. -/
lemma exists_exact_pow_dvd {P q : Polynomial K} (hP : P ≠ 0) (hq : Irreducible q) :
    ∃ e : ℕ, q ^ e ∣ P ∧ ¬ q ^ (e + 1) ∣ P := by
  classical
  have hq_deg : 1 ≤ q.natDegree := by
    by_contra hlt
    have h0 : q.natDegree = 0 := by omega
    have hq_ne : q ≠ 0 := hq.ne_zero
    have hunit : IsUnit q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc
        apply hq_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
    exact hq.not_isUnit hunit
  have hbd : ∀ k : ℕ, q ^ k ∣ P → k ≤ P.natDegree := by
    intro k hk
    have hdeg := Polynomial.natDegree_le_of_dvd hk hP
    rw [Polynomial.natDegree_pow] at hdeg
    nlinarith
  let s : Finset ℕ := (Finset.range (P.natDegree + 1)).filter (fun k => q ^ k ∣ P)
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩
  let e : ℕ := s.max' hs_ne
  have he_mem : e ∈ s := Finset.max'_mem s hs_ne
  have he_dvd : q ^ e ∣ P := (Finset.mem_filter.mp he_mem).2
  refine ⟨e, he_dvd, ?_⟩
  intro hsucc
  have hle : e + 1 ≤ P.natDegree := hbd (e + 1) hsucc
  have hmem : e + 1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
  have := Finset.le_max' s (e + 1) hmem
  omega

/-- Exact irreducible divisibility & squarefreeness of `radPoly P`. -/
lemma irreducible_dvd_radPoly_iff {P q : Polynomial K} (hP : P ≠ 0) (hq : Irreducible q) :
    (q ∣ radPoly P ↔ q ∣ P) ∧ ¬ q ^ 2 ∣ radPoly P := by
  obtain ⟨e, he_dvd, he_not⟩ := exists_exact_pow_dvd hP hq
  rcases he_dvd with ⟨S, hS⟩
  have hS_ne : S ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hS; exact hP hS
  have hq_not_S : ¬ q ∣ S := by
    intro hqS
    apply he_not
    rcases hqS with ⟨T, rfl⟩
    exact ⟨T, by rw [hS, pow_succ]; ring⟩
  have hq_deg : 1 ≤ q.natDegree := by
    by_contra hlt
    have h0 : q.natDegree = 0 := by omega
    have hunit : IsUnit q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc; apply hq.ne_zero
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
    exact hq.not_isUnit hunit
  have hq'_ne : q.derivative ≠ 0 := by
    intro h0
    have hcast : ((q.natDegree - 1 : ℕ) : K) + 1 = (q.natDegree : K) := by
      exact_mod_cast Nat.sub_add_cancel hq_deg
    have hcoeff : q.derivative.coeff (q.natDegree - 1) = (q.natDegree : K) * q.leadingCoeff := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hq_deg, Polynomial.leadingCoeff, hcast]
      ring
    rw [h0, Polynomial.coeff_zero] at hcoeff
    have hdeg_ne : (q.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero
    exact mul_ne_zero hdeg_ne hlc_ne hcoeff.symm
  have hq_not_q' : ¬ q ∣ q.derivative := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hq'_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : q.natDegree ≠ 0)
    omega
  set G := EuclideanDomain.gcd P P.derivative
  have hmul := radPoly_mul_gcd' hP
  have hqp : Prime q := hq.prime
  by_cases he0 : e = 0
  · subst he0
    rw [pow_zero, one_mul] at hS
    have hnotP : ¬ q ∣ P := by rwa [hS]
    have hnotR : ¬ q ∣ radPoly P := fun h => hnotP (dvd_trans h ⟨G, hmul.symm⟩)
    refine ⟨⟨fun h => absurd h hnotR, fun h => absurd h hnotP⟩, ?_⟩
    intro h2
    exact hnotR (dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) h2)
  · have he_pos : 1 ≤ e := by omega
    have hqe_eq : q ^ e = q ^ (e - 1) * q := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    have hqP : q ∣ P := by
      rw [hS, hqe_eq]
      exact ⟨q ^ (e - 1) * S, by ring⟩
    -- q^(e-1) ∣ G and ¬ q^e ∣ G
    have hqe1_G : q ^ (e - 1) ∣ G := by
      refine EuclideanDomain.dvd_gcd ?_ ?_
      · rw [hS, hqe_eq]
        exact ⟨q * S, by ring⟩
      · rw [hS, Polynomial.derivative_mul, Polynomial.derivative_pow]
        have h1 : q ^ (e - 1) ∣ C (e : K) * q ^ (e - 1) * q.derivative * S :=
          ⟨C (e : K) * q.derivative * S, by ring⟩
        have h2 : q ^ (e - 1) ∣ q ^ e * S.derivative := by
          rw [hqe_eq]
          exact ⟨q * S.derivative, by ring⟩
        simpa [mul_assoc, mul_left_comm, mul_comm] using dvd_add h1 h2
    have hqe_not_G : ¬ q ^ e ∣ G := by
      intro hqeG
      have hqeP' : q ^ e ∣ P.derivative := dvd_trans hqeG (EuclideanDomain.gcd_dvd_right _ _)
      rw [hS, Polynomial.derivative_mul, Polynomial.derivative_pow] at hqeP'
      have hterm2 : q ^ e ∣ q ^ e * S.derivative := dvd_mul_right _ _
      have hterm1 : q ^ e ∣ (C (e : K) * q ^ (e - 1) * q.derivative) * S := by
        have := (dvd_add_left hterm2).mp hqeP'
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      have hq_div : q ∣ C (e : K) * q.derivative * S := by
        rcases hterm1 with ⟨W, hW⟩
        refine ⟨W, ?_⟩
        have hqe1_ne : q ^ (e - 1) ≠ 0 := pow_ne_zero _ hq.ne_zero
        have : q ^ (e - 1) * (C (e : K) * q.derivative * S) = q ^ (e - 1) * (q * W) := by
          calc
            q ^ (e - 1) * (C (e : K) * q.derivative * S)
                = C (e : K) * q ^ (e - 1) * q.derivative * S := by ring
            _ = q ^ e * W := hW
            _ = q ^ (e - 1) * (q * W) := by rw [hqe_eq]; ring
        exact mul_left_cancel₀ hqe1_ne this
      have heK : IsUnit (C (e : K) : Polynomial K) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr he0))
      have hq_q'S : q ∣ q.derivative * S := by
        rcases heK with ⟨u, hu⟩
        rw [mul_assoc, ← hu] at hq_div
        exact Units.dvd_mul_left.mp hq_div
      rcases hqp.dvd_or_dvd hq_q'S with h1 | h2
      · exact hq_not_q' h1
      · exact hq_not_S h2
    have hq_R : q ∣ radPoly P := by
      -- Since q^e ∣ radPoly P * G and ¬ q^e ∣ G, q must divide radPoly P
      by_contra hnotR
      have hcop_qR : IsCoprime q (radPoly P) :=
        (hq.coprime_iff_not_dvd).mpr hnotR
      have hcop_qeR : IsCoprime (q ^ e) (radPoly P) := hcop_qR.pow_left
      have hqe_mul : q ^ e ∣ radPoly P * G := by rw [hmul, hS]; exact dvd_mul_right _ _
      exact hqe_not_G (hcop_qeR.dvd_of_dvd_mul_left hqe_mul)
    have hq2_not_R : ¬ q ^ 2 ∣ radPoly P := by
      intro hq2
      apply he_not
      have : q ^ 2 * q ^ (e - 1) ∣ radPoly P * G := mul_dvd_mul hq2 hqe1_G
      rw [hmul, ← pow_add, show 2 + (e - 1) = e + 1 by omega] at this
      exact this
    exact ⟨⟨fun _ => hqP, fun _ => hq_R⟩, hq2_not_R⟩

lemma squarefree_radPoly {P : Polynomial K} (hP : P ≠ 0) : Squarefree (radPoly P) := by
  intro x hx
  by_contra hnotu
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff] at hx; exact radPoly_ne_zero hP hx
  -- Every nonunit nonzero polynomial in K[X] has an irreducible factor
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hx_ne
  have hq2 : q ^ 2 ∣ radPoly P := by
    rw [pow_two]
    exact dvd_trans (mul_dvd_mul hq_dvd hq_dvd) hx
  exact (irreducible_dvd_radPoly_iff hP hq_irr).2 hq2

omit [DecidableEq K] [CharZero K] in
/-- Elementary UFD divisibility from squarefreeness: if `A` is squarefree and every irreducible
factor `q ∣ A` satisfies `q^k ∣ B`, then `A^k ∣ B`. -/
lemma pow_dvd_of_squarefree_of_irreducible_pow_dvd :
    ∀ (n : ℕ) (A B : Polynomial K) (k : ℕ), A.natDegree ≤ n → A ≠ 0 → B ≠ 0 →
      Squarefree A → (∀ q : Polynomial K, Irreducible q → q ∣ A → q ^ k ∣ B) → A ^ k ∣ B := by
  intro n
  induction n with
  | zero =>
    intro A B k hdeg hA _ _ _
    have h0 : A.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hunit : IsUnit A := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc; apply hA; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
    exact (hunit.pow k).dvd
  | succ n ih =>
    intro A B k hdeg hA hB hsq hq_pow
    by_cases hu : IsUnit A
    · exact (hu.pow k).dvd
    · obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hA
      rcases hq_dvd with ⟨A', hA'⟩
      have hA'_ne : A' ≠ 0 := by intro h0; rw [h0, mul_zero] at hA'; exact hA hA'
      have hq_deg : 1 ≤ q.natDegree := by
        by_contra hlt
        have h0 : q.natDegree = 0 := by omega
        have hunit : IsUnit q := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
            intro hc; apply hq_irr.ne_zero
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
        exact hq_irr.not_isUnit hunit
      have hA'_deg : A'.natDegree ≤ n := by
        have := Polynomial.natDegree_mul hq_irr.ne_zero hA'_ne
        rw [← hA'] at this
        omega
      have hsq' : Squarefree A' := by
        rw [hA'] at hsq
        exact hsq.of_mul_right
      have hq_not_A' : ¬ q ∣ A' := by
        intro hdvd
        have hq2 : q * q ∣ A := by rw [hA']; exact mul_dvd_mul_left q hdvd
        exact hq_irr.not_isUnit (hsq q hq2)
      have hqk_B : q ^ k ∣ B := hq_pow q hq_irr (hA' ▸ dvd_mul_right q A')
      rcases hqk_B with ⟨B', hB'⟩
      have hB'_ne : B' ≠ 0 := by intro h0; rw [h0, mul_zero] at hB'; exact hB hB'
      have hA'_pow : A' ^ k ∣ B' := by
        refine ih A' B' k hA'_deg hA'_ne hB'_ne hsq' fun r hr_irr hr_dvd => ?_
        have hrk_B : r ^ k ∣ q ^ k * B' := by
          rw [← hB']
          exact hq_pow r hr_irr (hA' ▸ dvd_mul_of_dvd_right hr_dvd q)
        have hnot_dvd : ¬ r ∣ q := by
          intro hrq
          have hassoc : Associated r q := hr_irr.associated_of_dvd hq_irr hrq
          exact hq_not_A' (dvd_trans hassoc.dvd' hr_dvd)
        have hcop : IsCoprime (r ^ k) (q ^ k) :=
          ((hr_irr.coprime_iff_not_dvd.mpr hnot_dvd).pow_left).pow_right
        exact hcop.dvd_of_dvd_mul_left hrk_B
      rw [hA', mul_pow, hB']
      exact mul_dvd_mul_left (q ^ k) hA'_pow

lemma polyRadDeg_le_of_dvd {P Q : Polynomial K} (hdvd : P ∣ Q) (hQ : Q ≠ 0) :
    polyRadDeg P ≤ polyRadDeg Q := by
  by_cases hP : P = 0
  · subst hP; rw [zero_dvd_iff] at hdvd; exact absurd hdvd hQ
  · have hrad_dvd : radPoly P ∣ radPoly Q := by
      have h1 := pow_dvd_of_squarefree_of_irreducible_pow_dvd (radPoly P).natDegree
        (radPoly P) (radPoly Q) 1 le_rfl (radPoly_ne_zero hP) (radPoly_ne_zero hQ)
        (squarefree_radPoly hP) fun q hq hqR => by
          rw [pow_one]
          have hqP : q ∣ P := (irreducible_dvd_radPoly_iff hP hq).1.mp hqR
          exact (irreducible_dvd_radPoly_iff hQ hq).1.mpr (dvd_trans hqP hdvd)
      simpa using h1
    rw [← radPoly_natDegree_eq hP, ← radPoly_natDegree_eq hQ]
    exact Polynomial.natDegree_le_of_dvd hrad_dvd (radPoly_ne_zero hQ)

omit [CharZero K] in
/-- Wronskian degree bound `deg(A B' - A' B) ≤ deg A + deg B - 1` when `A, B ≠ 0`. -/
lemma natDegree_wronskian_le {A B : Polynomial K} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B.derivative - A.derivative * B).natDegree ≤ A.natDegree + B.natDegree - 1 := by
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · by_cases hB' : B.derivative = 0
    · simp [hB']
    · rw [Polynomial.natDegree_mul hA hB']
      have hlt := Polynomial.natDegree_derivative_le B
      have hBdeg : 1 ≤ B.natDegree := by
        by_contra h0
        have hB0 : B.natDegree = 0 := by omega
        apply hB'
        rw [Polynomial.eq_C_of_natDegree_eq_zero hB0, Polynomial.derivative_C]
      omega
  · by_cases hA' : A.derivative = 0
    · simp [hA']
    · rw [Polynomial.natDegree_mul hA' hB]
      have hlt := Polynomial.natDegree_derivative_le A
      have hAdeg : 1 ≤ A.natDegree := by
        by_contra h0
        have hA0 : A.natDegree = 0 := by omega
        apply hA'
        rw [Polynomial.eq_C_of_natDegree_eq_zero hA0, Polynomial.derivative_C]
      omega

omit [DecidableEq K] in
/-- Wronskian nonvanishing: if `A, B ∈ K[X]` (`CharZero K`) are coprime and not both constant,
then `W(A, B) = A B' - A' B ≠ 0`. -/
lemma wronskian_ne_zero {A B : Polynomial K} (hcop : IsCoprime A B)
    (hnonconst : 1 ≤ max A.natDegree B.natDegree) :
    A * B.derivative - A.derivative * B ≠ 0 := by
  intro hW
  have heq : A * B.derivative = A.derivative * B := sub_eq_zero.mp hW
  have hA_dvd_A' : A ∣ A.derivative :=
    hcop.dvd_of_dvd_mul_right ⟨B.derivative, heq.symm⟩
  have hB_dvd_B' : B ∣ B.derivative :=
    hcop.symm.dvd_of_dvd_mul_left ⟨A.derivative, by rw [heq, mul_comm]⟩
  have hA0 : A.natDegree = 0 := by
    by_contra hAne
    have hA_pos : 1 ≤ A.natDegree := by omega
    have hA'_ne : A.derivative ≠ 0 := by
      intro h0
      have hcast : ((A.natDegree - 1 : ℕ) : K) + 1 = (A.natDegree : K) := by
        exact_mod_cast Nat.sub_add_cancel hA_pos
      have hcoeff : A.derivative.coeff (A.natDegree - 1) = (A.natDegree : K) * A.leadingCoeff := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hA_pos, Polynomial.leadingCoeff, hcast]
        ring
      rw [h0, Polynomial.coeff_zero] at hcoeff
      have hA_nz : A ≠ 0 := by intro h; rw [h] at hA_pos; simp at hA_pos
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (Polynomial.leadingCoeff_ne_zero.mpr hA_nz) hcoeff.symm
    have hle := Polynomial.natDegree_le_of_dvd hA_dvd_A' hA'_ne
    have hlt := Polynomial.natDegree_derivative_lt hAne
    omega
  have hB0 : B.natDegree = 0 := by
    by_contra hBne
    have hB_pos : 1 ≤ B.natDegree := by omega
    have hB'_ne : B.derivative ≠ 0 := by
      intro h0
      have hcast : ((B.natDegree - 1 : ℕ) : K) + 1 = (B.natDegree : K) := by
        exact_mod_cast Nat.sub_add_cancel hB_pos
      have hcoeff : B.derivative.coeff (B.natDegree - 1) = (B.natDegree : K) * B.leadingCoeff := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hB_pos, Polynomial.leadingCoeff, hcast]
        ring
      rw [h0, Polynomial.coeff_zero] at hcoeff
      have hB_nz : B ≠ 0 := by intro h; rw [h] at hB_pos; simp at hB_pos
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (Polynomial.leadingCoeff_ne_zero.mpr hB_nz) hcoeff.symm
    have hle := Polynomial.natDegree_le_of_dvd hB_dvd_B' hB'_ne
    have hlt := Polynomial.natDegree_derivative_lt hBne
    omega
  rw [hA0, hB0] at hnonconst
  simp at hnonconst

/-- **Theorem 10.13 (Unconditional Polynomial ATG Theorem A — Mason–Stothers Theorem)**:
Over **ANY** field `K` of characteristic `0` (**ZERO ATG assumptions!**), for any coprime
nonzero polynomials `A, B, C ∈ K[X]` with `A + B = C` not all constant
(`1 ≤ max (max A.natDegree B.natDegree) C.natDegree`),
`max (max A.natDegree B.natDegree) C.natDegree + 1 ≤ polyRadDeg (A * B * C)`. -/
theorem mason_stothers {A B C : Polynomial K} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hadd : A + B = C) (hcop : IsCoprime A B)
    (hnonconst : 1 ≤ max (max A.natDegree B.natDegree) C.natDegree) :
    max (max A.natDegree B.natDegree) C.natDegree + 1 ≤ polyRadDeg (A * B * C) := by
  have hcopAC : IsCoprime A C := by
    rw [← hadd]; simpa [add_comm] using hcop.add_mul_right_right 1
  have hcopBC : IsCoprime B C := by
    rw [← hadd]; simpa using hcop.symm.add_mul_right_right 1
  have hnonconst_AB : 1 ≤ max A.natDegree B.natDegree := by
    by_contra hlt
    have hA0 : A.natDegree = 0 := by omega
    have hB0 : B.natDegree = 0 := by omega
    have hC0 : C.natDegree = 0 := by
      have := Polynomial.natDegree_add_le A B
      rw [hadd, hA0, hB0] at this; omega
    rw [hA0, hB0, hC0] at hnonconst; simp at hnonconst
  have hrad_sum : polyRadDeg (A * B * C) = polyRadDeg A + polyRadDeg B + polyRadDeg C := by
    have hcop_ABC : IsCoprime (A * B) C := hcopAC.mul_left hcopBC
    rw [polyRadDeg_mul_of_isCoprime hcop_ABC (mul_ne_zero hA hB) hC,
      polyRadDeg_mul_of_isCoprime hcop hA hB]
  -- Core Wronskian divisibility: gcd(A, A') * gcd(B, B') * gcd(C, C') ∣ W(A, B)
  set GA := EuclideanDomain.gcd A A.derivative
  set GB := EuclideanDomain.gcd B B.derivative
  set GC := EuclideanDomain.gcd C C.derivative
  set W := A * B.derivative - A.derivative * B
  have hW_ne : W ≠ 0 := wronskian_ne_zero hcop hnonconst_AB
  have hW_AC : W = A * C.derivative - A.derivative * C := by
    have hC' : C.derivative = A.derivative + B.derivative := by rw [← hadd, Polynomial.derivative_add]
    dsimp only [W]; rw [hC', ← hadd]; ring
  have hW_BC : W = -(B * C.derivative - B.derivative * C) := by
    have hC' : C.derivative = A.derivative + B.derivative := by rw [← hadd, Polynomial.derivative_add]
    dsimp only [W]; rw [hC', ← hadd]; ring
  have hGA_W : GA ∣ W :=
    dvd_sub (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)
  have hGB_W : GB ∣ W :=
    dvd_sub (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
  have hGC_W : GC ∣ W := by
    rw [hW_AC]
    exact dvd_sub (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
  have hcop_GAGB : IsCoprime GA GB :=
    isCoprime_of_dvd_of_isCoprime hcop (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_left _ _)
  have hcop_GAGC : IsCoprime GA GC :=
    isCoprime_of_dvd_of_isCoprime hcopAC (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_left _ _)
  have hcop_GBGC : IsCoprime GB GC :=
    isCoprime_of_dvd_of_isCoprime hcopBC (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_left _ _)
  have hprod_W : GA * GB * GC ∣ W :=
    (hcop_GAGC.mul_left hcop_GBGC).mul_dvd (hcop_GAGB.mul_dvd hGA_W hGB_W) hGC_W
  have hG_deg : GA.natDegree + GB.natDegree + GC.natDegree ≤ W.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hprod_W hW_ne
    rw [Polynomial.natDegree_mul (mul_ne_zero (gcd_deriv_ne_zero hA) (gcd_deriv_ne_zero hB))
        (gcd_deriv_ne_zero hC),
      Polynomial.natDegree_mul (gcd_deriv_ne_zero hA) (gcd_deriv_ne_zero hB)] at hle
    exact hle
  have hGA_le : GA.natDegree ≤ A.natDegree := natDegree_gcd_deriv_le A hA
  have hGB_le : GB.natDegree ≤ B.natDegree := natDegree_gcd_deriv_le B hB
  have hGC_le : GC.natDegree ≤ C.natDegree := natDegree_gcd_deriv_le C hC
  have hradA_def : polyRadDeg A = A.natDegree - GA.natDegree := rfl
  have hradB_def : polyRadDeg B = B.natDegree - GB.natDegree := rfl
  have hradC_def : polyRadDeg C = C.natDegree - GC.natDegree := rfl
  have hW_le_AB : W.natDegree ≤ A.natDegree + B.natDegree - 1 := natDegree_wronskian_le hA hB
  have hW_le_AC : W.natDegree ≤ A.natDegree + C.natDegree - 1 := by
    rw [hW_AC]; exact natDegree_wronskian_le hA hC
  have hW_le_BC : W.natDegree ≤ B.natDegree + C.natDegree - 1 := by
    rw [hW_BC, Polynomial.natDegree_neg]; exact natDegree_wronskian_le hB hC
  have hC_bd : C.natDegree + 1 ≤ polyRadDeg (A * B * C) := by
    have hAB_pos : 1 ≤ A.natDegree + B.natDegree := by omega
    omega
  have hB_bd : B.natDegree + 1 ≤ polyRadDeg (A * B * C) := by
    have hAC_pos : 1 ≤ A.natDegree + C.natDegree := by
      by_contra hlt
      have hA0 : A.natDegree = 0 := by omega
      have hC0 : C.natDegree = 0 := by omega
      have hB0 : B.natDegree = 0 := by
        have : B = C - A := by rw [← hadd]; ring
        rw [this]; exact Nat.eq_zero_of_le_zero ((Polynomial.natDegree_sub_le C A).trans (by omega))
      omega
    omega
  have hA_bd : A.natDegree + 1 ≤ polyRadDeg (A * B * C) := by
    have hBC_pos : 1 ≤ B.natDegree + C.natDegree := by
      by_contra hlt
      have hB0 : B.natDegree = 0 := by omega
      have hC0 : C.natDegree = 0 := by omega
      have hA0 : A.natDegree = 0 := by
        have : A = C - B := by rw [← hadd]; ring
        rw [this]; exact Nat.eq_zero_of_le_zero ((Polynomial.natDegree_sub_le C B).trans (by omega))
      omega
    omega
  omega

/-- **Theorem 10.14 (Unconditional Polynomial ATG Theorem B — Truncated Radical of Squarefree Binary Forms)**:
Over **ANY** field `K` of characteristic `0` (**ZERO ATG assumptions!**), for any `d ≥ 2`
pairwise distinct roots `α : Fin d → K` (`Function.Injective α`) and any coprime nonzero
`A, B ∈ K[X]` not both constant (`1 ≤ max A.natDegree B.natDegree`) with all linear factors
`A - C(α i) * B ≠ 0`,
`(d - 1) · max A.natDegree B.natDegree + 1 ≤ polyRadDeg (B · ∏ i : Fin d, (A - C (α i) * B))`. -/
theorem poly_ATG_theoremB {d : ℕ} (hd : 2 ≤ d) (α : Fin d → K) (hα : Function.Injective α)
    {A B : Polynomial K} (_hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B)
    (hnonconst : 1 ≤ max A.natDegree B.natDegree)
    (hP_ne : ∀ i : Fin d, A - C (α i) * B ≠ 0) :
    (d - 1) * max A.natDegree B.natDegree + 1 ≤
      polyRadDeg (B * ∏ i : Fin d, (A - C (α i) * B)) := by
  let P : Fin d → Polynomial K := fun i => A - C (α i) * B
  -- Pairwise coprimality of B and all P i
  have hcop_BP : ∀ i : Fin d, IsCoprime B (P i) := fun i => by
    have : IsCoprime B (A + (-C (α i)) * B) := by
      simpa [add_comm, mul_comm] using hcop.symm.add_mul_left_right (-C (α i))
    simpa [P, sub_eq_add_neg] using this
  have hcop_PP : ∀ i j : Fin d, i ≠ j → IsCoprime (P i) (P j) := by
    intro i j hij
    have hdiff_ne : α j - α i ≠ 0 := sub_ne_zero.mpr fun h => hij (hα h.symm)
    let c : Polynomial K := C (α j - α i)⁻¹
    have hB_comb : c * P i + (-c) * P j = B := by
      have h1 : c * P i + (-c) * P j = C ((α j - α i)⁻¹ * (α j - α i)) * B := by
        simp only [P, c, map_mul, map_sub]; ring
      rw [h1, inv_mul_cancel₀ hdiff_ne, map_one, one_mul]
    have hA_comb : (1 + C (α i) * c) * P i + (-C (α i) * c) * P j = A := by
      have h1 : P i + C (α i) * B = A := by simp only [P]; ring
      rw [← hB_comb] at h1
      calc
        (1 + C (α i) * c) * P i + (-C (α i) * c) * P j
            = P i + C (α i) * (c * P i + (-c) * P j) := by ring
        _ = A := h1
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨u * (1 + C (α i) * c) + v * c, u * (-C (α i) * c) + v * (-c), ?_⟩
    calc
      (u * (1 + C (α i) * c) + v * c) * P i + (u * (-C (α i) * c) + v * (-c)) * P j
          = u * ((1 + C (α i) * c) * P i + (-C (α i) * c) * P j) +
            v * (c * P i + (-c) * P j) := by ring
      _ = u * A + v * B := by rw [hA_comb, hB_comb]
      _ = 1 := huv
  -- Additivity of polyRadDeg across B * ∏ P i
  have hrad_prod : ∀ s : Finset (Fin d),
      polyRadDeg (∏ i ∈ s, P i) = ∑ i ∈ s, polyRadDeg (P i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [polyRadDeg]
    | @insert j t hjt ih =>
      rw [Finset.prod_insert hjt, Finset.sum_insert hjt]
      have hcop_jt : IsCoprime (P j) (∏ i ∈ t, P i) :=
        IsCoprime.prod_right fun i hi => hcop_PP j i (fun h => hjt (h ▸ hi))
      have ht_ne : ∏ i ∈ t, P i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hP_ne i
      rw [polyRadDeg_mul_of_isCoprime hcop_jt (hP_ne j) ht_ne, ih]
  have hprod_ne : ∏ i : Fin d, P i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hP_ne i
  have hrad_total : polyRadDeg (B * ∏ i : Fin d, P i) =
      polyRadDeg B + ∑ i : Fin d, polyRadDeg (P i) := by
    have hcop_Bprod : IsCoprime B (∏ i : Fin d, P i) :=
      IsCoprime.prod_right fun i _ => hcop_BP i
    rw [polyRadDeg_mul_of_isCoprime hcop_Bprod hB hprod_ne, hrad_prod]
  -- Wronskian divisibility: gcd(B, B') * ∏ gcd(P i, (P i)') ∣ W(A, B)
  set W : Polynomial K := A * B.derivative - A.derivative * B
  have hW_ne : W ≠ 0 := wronskian_ne_zero hcop hnonconst
  have hW_Pi : ∀ i : Fin d, W = P i * B.derivative - (P i).derivative * B := fun i => by
    have hP' : (P i).derivative = A.derivative - C (α i) * B.derivative := by
      simp [P, Polynomial.derivative_sub]
    dsimp only [W, P]; rw [hP']; ring
  let G : Fin d → Polynomial K := fun i => EuclideanDomain.gcd (P i) (P i).derivative
  set GB := EuclideanDomain.gcd B B.derivative
  have hGB_W : GB ∣ W :=
    dvd_sub (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
  have hG_W : ∀ i : Fin d, G i ∣ W := fun i => by
    rw [hW_Pi i]
    exact dvd_sub (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)
  have hGprod_W : ∀ s : Finset (Fin d), (∏ i ∈ s, G i) ∣ W := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j t hjt ih =>
      rw [Finset.prod_insert hjt]
      have hcop_jt : IsCoprime (G j) (∏ i ∈ t, G i) :=
        IsCoprime.prod_right fun i hi =>
          isCoprime_of_dvd_of_isCoprime (hcop_PP j i (fun h => hjt (h ▸ hi)))
            (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
      exact hcop_jt.mul_dvd (hG_W j) ih
  have hcop_GB_Gprod : IsCoprime GB (∏ i : Fin d, G i) :=
    IsCoprime.prod_right fun i _ =>
      isCoprime_of_dvd_of_isCoprime (hcop_BP i) (EuclideanDomain.gcd_dvd_left _ _)
        (EuclideanDomain.gcd_dvd_left _ _)
  have hall_dvd_W : GB * ∏ i : Fin d, G i ∣ W :=
    hcop_GB_Gprod.mul_dvd hGB_W (hGprod_W Finset.univ)
  have hGprod_ne : ∏ i : Fin d, G i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => gcd_deriv_ne_zero (hP_ne i)
  have hG_deg_sum : GB.natDegree + ∑ i : Fin d, (G i).natDegree ≤ W.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hall_dvd_W hW_ne
    rw [Polynomial.natDegree_mul (gcd_deriv_ne_zero hB) hGprod_ne,
      Polynomial.natDegree_prod _ _ (fun i _ => gcd_deriv_ne_zero (hP_ne i))] at hle
    exact hle
  -- Degree lower bound: at most ONE i₀ can have (P i₀).natDegree < max A.natDegree B.natDegree
  set M : ℕ := max A.natDegree B.natDegree
  have hP_deg_eq_of_ne : ∀ i j : Fin d, i ≠ j →
      (P i).natDegree = M ∨ (P j).natDegree = M := by
    intro i j hij
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hi_ne, hj_ne⟩
    have hi_le : (P i).natDegree ≤ M :=
      le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (le_max_left _ _) (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_max_right _ _)))
    have hj_le : (P j).natDegree ≤ M :=
      le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (le_max_left _ _) (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_max_right _ _)))
    have hi_lt : (P i).natDegree < M := lt_of_le_of_ne hi_le hi_ne
    have hj_lt : (P j).natDegree < M := lt_of_le_of_ne hj_le hj_ne
    have hdiff_ne : α j - α i ≠ 0 := sub_ne_zero.mpr fun h => hij (hα h.symm)
    -- B = (α j - α i)⁻¹ * (P i - P j) has natDegree < M
    have hB_lt : B.natDegree < M := by
      have hB_eq : B = C (α j - α i)⁻¹ * (P i - P j) := by
        have : C (α j - α i)⁻¹ * (P i - P j) = C ((α j - α i)⁻¹ * (α j - α i)) * B := by
          simp only [P, map_mul, map_sub]; ring
        rw [this, inv_mul_cancel₀ hdiff_ne, map_one, one_mul]
      rw [hB_eq]
      exact lt_of_le_of_lt (le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_sub_le _ _))
        (max_lt hi_lt hj_lt)
    -- A = P i + C (α i) * B also has natDegree < M
    have hA_lt : A.natDegree < M := by
      have hA_eq : A = P i + C (α i) * B := by simp only [P]; ring
      rw [hA_eq]
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        (max_lt hi_lt (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hB_lt))
    have : M < M := max_lt hA_lt hB_lt
    exact lt_irrefl M this
  -- Choose i₀ minimizing (P i).natDegree; then every i ≠ i₀ has (P i).natDegree = M
  have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i => (P i).natDegree) hne_fin
  have hother_eq : ∀ i : Fin d, i ≠ i₀ → (P i).natDegree = M := by
    intro i hi
    rcases hP_deg_eq_of_ne i i₀ hi with h1 | h2
    · exact h1
    · have hle : (P i).natDegree ≤ M :=
        le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (le_max_left _ _) (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_max_right _ _)))
      have hge : M ≤ (P i).natDegree := h2 ▸ hi₀_min i (Finset.mem_univ i)
      omega
  -- Key Wronskian degree bound via P i₀ and B!
  have hW_le_i₀ : W.natDegree ≤ (P i₀).natDegree + B.natDegree - 1 := by
    rw [hW_Pi i₀]
    exact natDegree_wronskian_le (hP_ne i₀) hB
  have hPi₀B_pos : 1 ≤ (P i₀).natDegree + B.natDegree := by
    by_contra h0
    have hP0 : (P i₀).natDegree = 0 := by omega
    have hB0 : B.natDegree = 0 := by omega
    have hA0 : A.natDegree = 0 := by
      have hA_eq : A = P i₀ + C (α i₀) * B := by simp only [P]; ring
      rw [hA_eq]
      have := Polynomial.natDegree_add_le (P i₀) (C (α i₀) * B)
      have := Polynomial.natDegree_C_mul_le (α i₀) B
      omega
    have : M = 0 := by simp [M, hA0, hB0]
    omega
  -- Sum of degrees minus Wronskian bound
  have hsum_P_erase : ∑ i ∈ Finset.univ.erase i₀, (P i).natDegree = (d - 1) * M := by
    have h1 : ∑ i ∈ Finset.univ.erase i₀, (P i).natDegree = ∑ _i ∈ Finset.univ.erase i₀, M :=
      Finset.sum_congr rfl fun i hi => hother_eq i (Finset.ne_of_mem_erase hi)
    rw [h1, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_fin]
  have hsum_P : ∑ i : Fin d, (P i).natDegree = (P i₀).natDegree + (d - 1) * M := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => (P i).natDegree) (Finset.mem_univ i₀),
      hsum_P_erase]
  have hrad_expand : polyRadDeg (B * ∏ i : Fin d, P i) + (GB.natDegree + ∑ i : Fin d, (G i).natDegree) =
      B.natDegree + ∑ i : Fin d, (P i).natDegree := by
    rw [hrad_total]
    have hB_add : polyRadDeg B + GB.natDegree = B.natDegree := by
      have hGB_le : GB.natDegree ≤ B.natDegree := natDegree_gcd_deriv_le B hB
      have hB_def : polyRadDeg B = B.natDegree - GB.natDegree := rfl
      omega
    have hP_add : ∑ i : Fin d, polyRadDeg (P i) + ∑ i : Fin d, (G i).natDegree =
        ∑ i : Fin d, (P i).natDegree := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hGi_le : (G i).natDegree ≤ (P i).natDegree := natDegree_gcd_deriv_le (P i) (hP_ne i)
      have hPi_def : polyRadDeg (P i) = (P i).natDegree - (G i).natDegree := rfl
      omega
    omega
  change (d - 1) * M + 1 ≤ polyRadDeg (B * ∏ i : Fin d, P i)
  omega

/-- **Theorem 10.15 (Unconditional Generalized Davenport's Theorem — Polynomial Hall's Conjecture)**:
Over **ANY** field `K` of characteristic `0` (**ZERO ATG assumptions, NO coprimality!**),
for any exponents `p, q ≥ 2` with `1/p + 1/q < 1` and ANY polynomials `P, Q ∈ K[X]` with
`P^p ≠ Q^q` and `1 ≤ max P.natDegree Q.natDegree`:
`((1 : ℝ) - 1/p - 1/q) * max(p * deg P, q * deg Q) + 1 ≤ deg(P^p - Q^q)`. -/
theorem generalized_davenport_hall {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (_hPQ : (1 : ℝ) / p + 1 / q < 1) {P Q : Polynomial K}
    (hne : P ^ p ≠ Q ^ q) (hnonconst : 1 ≤ max P.natDegree Q.natDegree) :
    (1 - 1 / (p : ℝ) - 1 / (q : ℝ)) * (max (p * P.natDegree) (q * Q.natDegree) : ℝ) + 1 ≤
      ((P ^ p - Q ^ q).natDegree : ℝ) := by
  have hdiff_ne : P ^ p - Q ^ q ≠ 0 := sub_ne_zero.mpr hne
  by_cases hP0 : P = 0
  · subst hP0
    rw [zero_pow (by omega), zero_sub, Polynomial.natDegree_neg, Polynomial.natDegree_pow]
    have hQ_pos : 1 ≤ Q.natDegree := by simpa using hnonconst
    have hmaxR : (max (p * (0 : Polynomial K).natDegree) (q * Q.natDegree) : ℝ) =
        ((q * Q.natDegree : ℕ) : ℝ) := by
      simp only [Polynomial.natDegree_zero, Nat.cast_zero, mul_zero, Nat.cast_mul]
      exact max_eq_right (by positivity)
    rw [hmaxR]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hterm : (1 : ℝ) ≤ (1 / (p : ℝ) + 1 / (q : ℝ)) * ((q * Q.natDegree : ℕ) : ℝ) := by
      have hQ1 : (1 : ℝ) ≤ (Q.natDegree : ℝ) := by exact_mod_cast hQ_pos
      have hmul_nn : (0 : ℝ) ≤ (q : ℝ) * (Q.natDegree : ℝ) := by positivity
      calc
        (1 : ℝ) = (1 / (q : ℝ)) * (q : ℝ) * 1 := by field_simp [hq_pos.ne']
        _ ≤ (1 / (q : ℝ)) * (q : ℝ) * (Q.natDegree : ℝ) := by gcongr
        _ = (1 / (q : ℝ)) * ((q : ℝ) * (Q.natDegree : ℝ)) := by ring
        _ ≤ (1 / (p : ℝ) + 1 / (q : ℝ)) * ((q : ℝ) * (Q.natDegree : ℝ)) := by
          have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          nlinarith
        _ = (1 / (p : ℝ) + 1 / (q : ℝ)) * ((q * Q.natDegree : ℕ) : ℝ) := by push_cast; ring
    linarith
  by_cases hQ0 : Q = 0
  · subst hQ0
    rw [zero_pow (by omega), sub_zero, Polynomial.natDegree_pow]
    have hP_pos : 1 ≤ P.natDegree := by simpa using hnonconst
    have hmaxR : (max (p * P.natDegree) (q * (0 : Polynomial K).natDegree) : ℝ) =
        ((p * P.natDegree : ℕ) : ℝ) := by
      simp only [Polynomial.natDegree_zero, Nat.cast_zero, mul_zero, Nat.cast_mul]
      exact max_eq_left (by positivity)
    rw [hmaxR]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hterm : (1 : ℝ) ≤ (1 / (p : ℝ) + 1 / (q : ℝ)) * ((p * P.natDegree : ℕ) : ℝ) := by
      have hP1 : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP_pos
      have hmul_nn : (0 : ℝ) ≤ (p : ℝ) * (P.natDegree : ℝ) := by positivity
      calc
        (1 : ℝ) = (1 / (p : ℝ)) * (p : ℝ) * 1 := by field_simp [hp_pos.ne']
        _ ≤ (1 / (p : ℝ)) * (p : ℝ) * (P.natDegree : ℝ) := by gcongr
        _ = (1 / (p : ℝ)) * ((p : ℝ) * (P.natDegree : ℝ)) := by ring
        _ ≤ (1 / (p : ℝ) + 1 / (q : ℝ)) * ((p : ℝ) * (P.natDegree : ℝ)) := by
          have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
          nlinarith
        _ = (1 / (p : ℝ) + 1 / (q : ℝ)) * ((p * P.natDegree : ℕ) : ℝ) := by push_cast; ring
    linarith
  -- Main case: P ≠ 0 and Q ≠ 0. Factor out G = gcd(P^p, Q^q).
  set G := EuclideanDomain.gcd (P ^ p) (Q ^ q)
  have hG_ne : G ≠ 0 := by
    intro h0
    have : G ∣ P ^ p := EuclideanDomain.gcd_dvd_left _ _
    rw [h0, zero_dvd_iff] at this
    exact pow_ne_zero p hP0 this
  set A := P ^ p / G
  set B := -(Q ^ q / G)
  set C := (P ^ p - Q ^ q) / G
  have hGA : G * A = P ^ p := EuclideanDomain.mul_div_cancel' hG_ne (EuclideanDomain.gcd_dvd_left _ _)
  have hGB : G * (-B) = Q ^ q := by
    have : -B = Q ^ q / G := neg_neg _
    rw [this]
    exact EuclideanDomain.mul_div_cancel' hG_ne (EuclideanDomain.gcd_dvd_right _ _)
  have hG_dvd_diff : G ∣ P ^ p - Q ^ q :=
    dvd_sub (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have hGC : G * C = P ^ p - Q ^ q := EuclideanDomain.mul_div_cancel' hG_ne hG_dvd_diff
  have hA_ne : A ≠ 0 := by intro h0; rw [h0, mul_zero] at hGA; exact pow_ne_zero p hP0 hGA.symm
  have hB_ne : B ≠ 0 := by
    intro h0; rw [h0, neg_zero, mul_zero] at hGB; exact pow_ne_zero q hQ0 hGB.symm
  have hC_ne : C ≠ 0 := by intro h0; rw [h0, mul_zero] at hGC; exact hdiff_ne hGC.symm
  have hadd : A + B = C := by
    apply mul_left_cancel₀ hG_ne
    calc
      G * (A + B) = G * A - G * (-B) := by ring
      _ = P ^ p - Q ^ q := by rw [hGA, hGB]
      _ = G * C := hGC.symm
  have hcop : IsCoprime A B := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (P ^ p) (Q ^ q)
    refine ⟨EuclideanDomain.gcdA (P ^ p) (Q ^ q), -EuclideanDomain.gcdB (P ^ p) (Q ^ q), ?_⟩
    apply mul_left_cancel₀ hG_ne
    calc
      G * (EuclideanDomain.gcdA (P ^ p) (Q ^ q) * A + (-EuclideanDomain.gcdB (P ^ p) (Q ^ q)) * B)
          = (G * A) * EuclideanDomain.gcdA (P ^ p) (Q ^ q) +
            (G * (-B)) * EuclideanDomain.gcdB (P ^ p) (Q ^ q) := by ring
      _ = P ^ p * EuclideanDomain.gcdA (P ^ p) (Q ^ q) +
          Q ^ q * EuclideanDomain.gcdB (P ^ p) (Q ^ q) := by rw [hGA, hGB]
      _ = G := hbez.symm
      _ = G * 1 := (mul_one G).symm
  -- Degree identities
  have hdegA : G.natDegree + A.natDegree = p * P.natDegree := by
    rw [← Polynomial.natDegree_mul hG_ne hA_ne, hGA, Polynomial.natDegree_pow]
  have hdegB : G.natDegree + B.natDegree = q * Q.natDegree := by
    have : G.natDegree + (-B).natDegree = q * Q.natDegree := by
      rw [← Polynomial.natDegree_mul hG_ne (neg_ne_zero.mpr hB_ne), hGB, Polynomial.natDegree_pow]
    rwa [Polynomial.natDegree_neg] at this
  have hdegC : G.natDegree + C.natDegree = (P ^ p - Q ^ q).natDegree := by
    rw [← Polynomial.natDegree_mul hG_ne hC_ne, hGC]
  set M : ℕ := max (p * P.natDegree) (q * Q.natDegree)
  have hM_cast : (max (p * P.natDegree) (q * Q.natDegree) : ℝ) = (M : ℝ) := by
    dsimp only [M]; push_cast; rfl
  have hM_pos : 1 ≤ M := by
    rcases le_max_iff.mp hnonconst with h1 | h2
    · exact le_trans (by nlinarith) (le_max_left (p * P.natDegree) (q * Q.natDegree))
    · exact le_trans (by nlinarith) (le_max_right (p * P.natDegree) (q * Q.natDegree))
  rw [hM_cast]
  by_cases hconst : max (max A.natDegree B.natDegree) C.natDegree = 0
  · -- A, B, C are all constant ⇒ G.natDegree = p * deg P = q * deg Q = deg(P^p - Q^q) = M
    have hA0 : A.natDegree = 0 := by omega
    have hB0 : B.natDegree = 0 := by omega
    have hC0 : C.natDegree = 0 := by omega
    have hdiff_eq_M : (P ^ p - Q ^ q).natDegree = M := by
      dsimp only [M]; omega
    rw [hdiff_eq_M]
    have hM_eq : M = p * P.natDegree := by dsimp only [M]; omega
    have hP_pos : 1 ≤ P.natDegree := Nat.pos_of_mul_pos_left (by omega : 0 < p * P.natDegree)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hterm : (1 : ℝ) ≤ (1 / (p : ℝ) + 1 / (q : ℝ)) * (M : ℝ) := by
      rw [hM_eq]
      have hP1 : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP_pos
      have hmul_nn : (0 : ℝ) ≤ (p : ℝ) * (P.natDegree : ℝ) := by positivity
      calc
        (1 : ℝ) = (1 / (p : ℝ)) * (p : ℝ) * 1 := by field_simp [hp_pos.ne']
        _ ≤ (1 / (p : ℝ)) * (p : ℝ) * (P.natDegree : ℝ) := by gcongr
        _ = (1 / (p : ℝ)) * ((p : ℝ) * (P.natDegree : ℝ)) := by ring
        _ ≤ (1 / (p : ℝ) + 1 / (q : ℝ)) * ((p : ℝ) * (P.natDegree : ℝ)) := by
          have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
          nlinarith
        _ = (1 / (p : ℝ) + 1 / (q : ℝ)) * ((p * P.natDegree : ℕ) : ℝ) := by push_cast; ring
    linarith
  · -- Nontrivial case: apply Unconditional Mason–Stothers!
    have hms := mason_stothers hA_ne hB_ne hC_ne hadd hcop (by omega)
    have hcopAC : IsCoprime A C := by
      rw [← hadd]; simpa [add_comm] using hcop.add_mul_right_right 1
    have hcopBC : IsCoprime B C := by
      rw [← hadd]; simpa using hcop.symm.add_mul_right_right 1
    have hrad_sum : polyRadDeg (A * B * C) = polyRadDeg A + polyRadDeg B + polyRadDeg C := by
      rw [polyRadDeg_mul_of_isCoprime (hcopAC.mul_left hcopBC) (mul_ne_zero hA_ne hB_ne) hC_ne,
        polyRadDeg_mul_of_isCoprime hcop hA_ne hB_ne]
    have hradA : polyRadDeg A ≤ P.natDegree := by
      have hdvd : A ∣ P ^ p := ⟨G, by rw [mul_comm]; exact hGA.symm⟩
      calc
        polyRadDeg A ≤ polyRadDeg (P ^ p) := polyRadDeg_le_of_dvd hdvd (pow_ne_zero p hP0)
        _ = polyRadDeg P := polyRadDeg_pow hP0 (by omega)
        _ ≤ P.natDegree := polyRadDeg_le_natDegree P
    have hradB : polyRadDeg B ≤ Q.natDegree := by
      have hdvd : B ∣ Q ^ q := ⟨-G, by rw [← hGB]; ring⟩
      calc
        polyRadDeg B ≤ polyRadDeg (Q ^ q) := polyRadDeg_le_of_dvd hdvd (pow_ne_zero q hQ0)
        _ = polyRadDeg Q := polyRadDeg_pow hQ0 (by omega)
        _ ≤ Q.natDegree := polyRadDeg_le_natDegree Q
    have hradC : polyRadDeg C ≤ C.natDegree := polyRadDeg_le_natDegree C
    -- Combine: M + 1 ≤ P.natDegree + Q.natDegree + (P^p - Q^q).natDegree
    have hM_ineq : M + 1 ≤ P.natDegree + Q.natDegree + (P ^ p - Q ^ q).natDegree := by
      have hmaxAB : M = G.natDegree + max A.natDegree B.natDegree := by
        dsimp only [M]; omega
      have h1 : max A.natDegree B.natDegree + 1 ≤ P.natDegree + Q.natDegree + C.natDegree := by
        omega
      omega
    have hM_ineqR : (M : ℝ) + 1 ≤
        (P.natDegree : ℝ) + (Q.natDegree : ℝ) + ((P ^ p - Q ^ q).natDegree : ℝ) := by
      exact_mod_cast hM_ineq
    have hP_le : (P.natDegree : ℝ) ≤ (M : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ))]
      have : p * P.natDegree ≤ M := le_max_left _ _
      have : (P.natDegree : ℝ) * (p : ℝ) ≤ (M : ℝ) := by
        rw [mul_comm]; exact_mod_cast this
      exact this
    have hQ_le : (Q.natDegree : ℝ) ≤ (M : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ))]
      have : q * Q.natDegree ≤ M := le_max_right _ _
      have : (Q.natDegree : ℝ) * (q : ℝ) ≤ (M : ℝ) := by
        rw [mul_comm]; exact_mod_cast this
      exact this
    have hdiv_eq : (M : ℝ) / (p : ℝ) + (M : ℝ) / (q : ℝ) =
        (1 / (p : ℝ) + 1 / (q : ℝ)) * (M : ℝ) := by ring
    linarith

/-- **Corollary 10.16 (Unconditional Davenport's Theorem 1965 — Sharp Polynomial Hall)**:
Over **ANY** field `K` of characteristic `0` (**ZERO ATG assumptions, NO coprimality!**),
for ALL `P, Q ∈ K[X]` with `P³ ≠ Q²` and `1 ≤ max P.natDegree Q.natDegree`:
`6 · deg(P³ - Q²) ≥ max(3 · deg P, 2 · deg Q) + 6` and `2 · deg(P³ - Q²) ≥ deg P + 2`. -/
theorem davenport_polynomial_hall {P Q : Polynomial K}
    (hne : P ^ 3 ≠ Q ^ 2) (hnonconst : 1 ≤ max P.natDegree Q.natDegree) :
    max (3 * P.natDegree) (2 * Q.natDegree) + 6 ≤ 6 * (P ^ 3 - Q ^ 2).natDegree ∧
      P.natDegree + 2 ≤ 2 * (P ^ 3 - Q ^ 2).natDegree := by
  have h1 := generalized_davenport_hall (p := 3) (q := 2) (by omega) (by omega)
    (by norm_num) hne hnonconst
  have hcoeff : (1 : ℝ) - 1 / ((3 : ℕ) : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 6 := by norm_num
  rw [hcoeff] at h1
  have h6R : (max (3 * P.natDegree) (2 * Q.natDegree) : ℝ) + 6 ≤
      6 * ((P ^ 3 - Q ^ 2).natDegree : ℝ) := by linarith
  have h6 : max (3 * P.natDegree) (2 * Q.natDegree) + 6 ≤ 6 * (P ^ 3 - Q ^ 2).natDegree := by
    exact_mod_cast h6R
  exact ⟨h6, by omega⟩

/-- **Theorem 10.17 (Unconditional Polynomial Fermat–Catalan Theorem)**:
Over **ANY** field `K` of characteristic `0` (**ZERO ATG assumptions!**), for any exponents
`p, q, r ≥ 2` with `1/p + 1/q + 1/r ≤ 1` (including the elliptic boundary `1/p + 1/q + 1/r = 1`,
such as `p = q = r = 3`!), any coprime nonzero `A, B, C ∈ K[X]` solving `A^p + B^q = C^r`
MUST all be constant (`A.natDegree = 0 ∧ B.natDegree = 0 ∧ C.natDegree = 0`). -/
theorem polynomial_fermat_catalan {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpqr : (1 : ℝ) / p + 1 / q + 1 / r ≤ 1)
    {A B C : Polynomial K} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hcop : IsCoprime A B) (heq : A ^ p + B ^ q = C ^ r) :
    A.natDegree = 0 ∧ B.natDegree = 0 ∧ C.natDegree = 0 := by
  by_contra hnot
  have hA_ne : A ^ p ≠ 0 := pow_ne_zero p hA
  have hB_ne : B ^ q ≠ 0 := pow_ne_zero q hB
  have hC_ne : C ^ r ≠ 0 := pow_ne_zero r hC
  have hcop_pow : IsCoprime (A ^ p) (B ^ q) := hcop.pow_left.pow_right
  have hM_pos : 1 ≤ max (max (A ^ p).natDegree (B ^ q).natDegree) (C ^ r).natDegree := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow]
    by_contra hlt
    have : A.natDegree = 0 ∧ B.natDegree = 0 ∧ C.natDegree = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · by_contra h
        have hpos : 1 ≤ A.natDegree := Nat.pos_of_ne_zero h
        have : p * A.natDegree ≥ 2 := by nlinarith
        omega
      · by_contra h
        have hpos : 1 ≤ B.natDegree := Nat.pos_of_ne_zero h
        have : q * B.natDegree ≥ 2 := by nlinarith
        omega
      · by_contra h
        have hpos : 1 ≤ C.natDegree := Nat.pos_of_ne_zero h
        have : r * C.natDegree ≥ 2 := by nlinarith
        omega
    exact hnot this
  have hms := mason_stothers hA_ne hB_ne hC_ne heq hcop_pow hM_pos
  have hcopAC : IsCoprime (A ^ p) (C ^ r) := by
    rw [← heq]; simpa [add_comm] using hcop_pow.add_mul_right_right 1
  have hcopBC : IsCoprime (B ^ q) (C ^ r) := by
    rw [← heq]; simpa using hcop_pow.symm.add_mul_right_right 1
  have hrad_sum : polyRadDeg (A ^ p * B ^ q * C ^ r) ≤
      A.natDegree + B.natDegree + C.natDegree := by
    rw [polyRadDeg_mul_of_isCoprime (hcopAC.mul_left hcopBC) (mul_ne_zero hA_ne hB_ne) hC_ne,
      polyRadDeg_mul_of_isCoprime hcop_pow hA_ne hB_ne,
      polyRadDeg_pow hA (by omega), polyRadDeg_pow hB (by omega), polyRadDeg_pow hC (by omega)]
    exact Nat.add_le_add (Nat.add_le_add (polyRadDeg_le_natDegree A) (polyRadDeg_le_natDegree B))
      (polyRadDeg_le_natDegree C)
  set M : ℕ := max (max (A ^ p).natDegree (B ^ q).natDegree) (C ^ r).natDegree
  have hM_lt : (M : ℝ) + 1 ≤ (A.natDegree : ℝ) + (B.natDegree : ℝ) + (C.natDegree : ℝ) := by
    exact_mod_cast le_trans hms hrad_sum
  have hA_le : (A.natDegree : ℝ) ≤ (M : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ))]
    have : p * A.natDegree ≤ M := by
      rw [← Polynomial.natDegree_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    rw [mul_comm]; exact_mod_cast this
  have hB_le : (B.natDegree : ℝ) ≤ (M : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ))]
    have : q * B.natDegree ≤ M := by
      rw [← Polynomial.natDegree_pow]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    rw [mul_comm]; exact_mod_cast this
  have hC_le : (C.natDegree : ℝ) ≤ (M : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (r : ℝ))]
    have : r * C.natDegree ≤ M := by
      rw [← Polynomial.natDegree_pow]; exact le_max_right _ _
    rw [mul_comm]; exact_mod_cast this
  have hsum_le : (M : ℝ) / (p : ℝ) + (M : ℝ) / (q : ℝ) + (M : ℝ) / (r : ℝ) ≤ (M : ℝ) := by
    have : (M : ℝ) / (p : ℝ) + (M : ℝ) / (q : ℝ) + (M : ℝ) / (r : ℝ) =
        ((1 : ℝ) / p + 1 / q + 1 / r) * (M : ℝ) := by ring
    rw [this]
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  linarith

/-- **Corollary 10.18 (Unconditional Polynomial Fermat's Last Theorem for EVERY `n ≥ 3`)**:
Over **ANY** field `K` of characteristic `0`, for EVERY `n ≥ 3`, coprime nonzero
`A, B, C ∈ K[X]` solving `A^n + B^n = C^n` MUST all be constant. -/
theorem polynomial_flt {n : ℕ} (hn : 3 ≤ n)
    {A B C : Polynomial K} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hcop : IsCoprime A B) (heq : A ^ n + B ^ n = C ^ n) :
    A.natDegree = 0 ∧ B.natDegree = 0 ∧ C.natDegree = 0 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum : (1 : ℝ) / n + 1 / n + 1 / n ≤ 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    rw [show (1 : ℝ) / n + 1 / n + 1 / n = 3 / (n : ℝ) by ring, div_le_one hn_pos]
    exact hn3
  exact polynomial_fermat_catalan (by omega) (by omega) (by omega) hsum hA hB hC hcop heq

/-- **Corollary 10.19 (Unconditional Polynomial Pillai–Catalan Theorem)**:
Over **ANY** field `K` of characteristic `0`, for any nonzero constant `c ∈ K^\times` and
any exponents `x, y ≥ 2` with `(x, y) ≠ (2, 2)`, the equation `A^x - B^y = C c` has **ZERO**
nonconstant polynomial solutions `A, B ∈ K[X]`. -/
theorem polynomial_pillai_no_nonconstant {c : K} (hc : c ≠ 0)
    {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hxy : x ≠ 2 ∨ y ≠ 2)
    {A B : Polynomial K} (heq : A ^ x - B ^ y = C c) :
    A.natDegree = 0 ∧ B.natDegree = 0 := by
  by_contra hnot
  have hnonconst : 1 ≤ max A.natDegree B.natDegree := by
    by_contra hlt
    exact hnot ⟨by omega, by omega⟩
  have hne : A ^ x ≠ B ^ y := by
    intro h
    rw [h, sub_self] at heq
    exact hc (Polynomial.C_eq_zero.mp heq.symm)
  have hXY : (1 : ℝ) / x + 1 / y < 1 := by
    rcases hxy with hx3 | hy3
    · have hx' : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 3 ≤ x)
      have hy' : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
      have h1 : (1 : ℝ) / x ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hx'
      have h2 : (1 : ℝ) / y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hy'
      linarith
    · have hx' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have hy' : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 3 ≤ y)
      have h1 : (1 : ℝ) / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx'
      have h2 : (1 : ℝ) / y ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hy'
      linarith
  have hbd := generalized_davenport_hall hx hy hXY hne hnonconst
  rw [heq, Polynomial.natDegree_C] at hbd
  have hcoeff_pos : (0 : ℝ) < 1 - 1 / (x : ℝ) - 1 / (y : ℝ) := by linarith
  have hM_nn : (0 : ℝ) ≤ (max (x * A.natDegree) (y * B.natDegree) : ℝ) := by positivity
  nlinarith

/-- **Theorem 10.20 (Unconditional Superelliptic Non-Rationality for ALL Genus `g ≥ 1`)**:
Over **ANY** field `K` of characteristic `0` (**ZERO ATG assumptions!**), for any `d ≥ 2`
pairwise distinct roots `α : Fin d → K` and any `m ≥ 2` satisfying the exact Riemann–Hurwitz
genus `g ≥ 1` inequality `d + Nat.gcd d m ≤ m * (d - 1)` (covering ALL elliptic and
hyperelliptic curves `Y² = ∏_{i=1}^d (X - αᵢ)` for `d ≥ 3`, AND all Fermat-type curves
`Y^m = X² + c` for `m ≥ 3`!), any coprime `(A, B)` and `(U, V)` solving the homogenized
superelliptic equation `U^m · B^d = V^m · ∏_{i : Fin d} (A - C (α i) * B)` MUST be
constant (`A.natDegree = 0 ∧ B.natDegree = 0`). -/
theorem polynomial_superelliptic_genus_ge_one_constant
    {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hgenus : d + Nat.gcd d m ≤ m * (d - 1))
    (α : Fin d → K) (hα : Function.Injective α)
    {A B U V : Polynomial K} (hA : A ≠ 0) (hB : B ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hcopAB : IsCoprime A B) (hcopUV : IsCoprime U V)
    (heq : U ^ m * B ^ d = V ^ m * ∏ i : Fin d, (A - C (α i) * B)) :
    A.natDegree = 0 ∧ B.natDegree = 0 := by
  by_contra hnot
  have hnonconst : 1 ≤ max A.natDegree B.natDegree := by
    by_contra hlt
    exact hnot ⟨by omega, by omega⟩
  let P : Fin d → Polynomial K := fun i => A - C (α i) * B
  have heqP : U ^ m * B ^ d = V ^ m * ∏ i : Fin d, P i := heq
  have hprod_ne : ∏ i : Fin d, P i ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heqP
    exact mul_ne_zero (pow_ne_zero m hU) (pow_ne_zero d hB) heqP
  have hP_ne : ∀ i : Fin d, P i ≠ 0 := fun i h0 =>
    hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  -- Apply Unconditional Polynomial ATG Theorem B!
  have hB_thm : (d - 1) * max A.natDegree B.natDegree + 1 ≤
      polyRadDeg (B * ∏ i : Fin d, P i) :=
    poly_ATG_theoremB hd α hα hA hB hcopAB hnonconst hP_ne
  -- Pairwise coprimality of B and ∏ P i
  have hcop_Bprod : IsCoprime B (∏ i : Fin d, P i) := by
    refine IsCoprime.prod_right fun i _ => ?_
    have : IsCoprime B (A + (-C (α i)) * B) := by
      simpa [add_comm, mul_comm] using hcopAB.symm.add_mul_left_right (-C (α i))
    simpa [P, sub_eq_add_neg] using this
  have hcop_Bd_prod : IsCoprime (B ^ d) (∏ i : Fin d, P i) := hcop_Bprod.pow_left
  have hcop_UmVm : IsCoprime (U ^ m) (V ^ m) := hcopUV.pow_left.pow_right
  -- From U^m * B^d = V^m * ∏ P i, deduce Associated (B^d) (V^m) and Associated (∏ P i) (U^m)
  have hBd_dvd_Vm : B ^ d ∣ V ^ m :=
    hcop_Bd_prod.dvd_of_dvd_mul_right ⟨U ^ m, by rw [← heqP, mul_comm]⟩
  have hVm_dvd_Bd : V ^ m ∣ B ^ d :=
    hcop_UmVm.symm.dvd_of_dvd_mul_left ⟨∏ i : Fin d, P i, heqP⟩
  have hprod_dvd_Um : (∏ i : Fin d, P i) ∣ U ^ m :=
    hcop_Bd_prod.symm.dvd_of_dvd_mul_right ⟨V ^ m, by rw [heqP, mul_comm]⟩
  have hUm_dvd_prod : U ^ m ∣ ∏ i : Fin d, P i :=
    hcop_UmVm.dvd_of_dvd_mul_left ⟨B ^ d, heqP.symm⟩
  have hassoc_PU : Associated (∏ i : Fin d, P i) (U ^ m) :=
    associated_of_dvd_dvd hprod_dvd_Um hUm_dvd_prod
  -- Bound 1: m * polyRadDeg (∏ P i) ≤ d * max(deg A, deg B)
  set M : ℕ := max A.natDegree B.natDegree
  have hprod_deg_le : (∏ i : Fin d, P i).natDegree ≤ d * M := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => hP_ne i)]
    calc
      ∑ i : Fin d, (P i).natDegree ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ =>
        le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (le_max_left _ _) (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_max_right _ _)))
      _ = d * M := by simp
  have hrad_prod_bd : m * polyRadDeg (∏ i : Fin d, P i) ≤ d * M := by
    have h1 : polyRadDeg (∏ i : Fin d, P i) ≤ U.natDegree := by
      calc
        polyRadDeg (∏ i : Fin d, P i) ≤ polyRadDeg (U ^ m) :=
          polyRadDeg_le_of_dvd hprod_dvd_Um (pow_ne_zero m hU)
        _ = polyRadDeg U := polyRadDeg_pow hU (by omega)
        _ ≤ U.natDegree := polyRadDeg_le_natDegree U
    have h2 : m * U.natDegree = (∏ i : Fin d, P i).natDegree := by
      rw [← Polynomial.natDegree_pow, ← natDegree_eq_of_associated hassoc_PU]
    calc
      m * polyRadDeg (∏ i : Fin d, P i) ≤ m * U.natDegree := Nat.mul_le_mul_left m h1
      _ = (∏ i : Fin d, P i).natDegree := h2
      _ ≤ d * M := hprod_deg_le
  -- Bound 2: m * polyRadDeg B ≤ gcd(d, m) * M
  set g : ℕ := Nat.gcd d m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m (by omega)
  set d₁ : ℕ := d / g
  set m₁ : ℕ := m / g
  have hd_g : g * d₁ = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)
  have hm_g : g * m₁ = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)
  have hcop_dm : Nat.Coprime d₁ m₁ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0
    have h0' : m₁ = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [h0', mul_zero] at hm_g
    omega
  have hradB_pow_dvd : (radPoly B) ^ m₁ ∣ B := by
    refine pow_dvd_of_squarefree_of_irreducible_pow_dvd (radPoly B).natDegree
      (radPoly B) B m₁ le_rfl (radPoly_ne_zero hB) hB (squarefree_radPoly hB) fun q hq hqR => ?_
    have hqB : q ∣ B := (irreducible_dvd_radPoly_iff hB hq).1.mp hqR
    obtain ⟨e, he_dvd, he_not⟩ := exists_exact_pow_dvd hB hq
    obtain ⟨f, hf_dvd, hf_not⟩ := exists_exact_pow_dvd hV hq
    have he_pos : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, zero_add, pow_one] at he_not
      exact he_not hqB
    -- Prove d * e = m * f using exact powers in B^d and V^m
    have hpow_exact : ∀ (X : Polynomial K) (k t : ℕ), X ≠ 0 →
        q ^ k ∣ X → ¬ q ^ (k + 1) ∣ X → q ^ (t * k) ∣ X ^ t ∧ ¬ q ^ (t * k + 1) ∣ X ^ t := by
      intro X k t _ hk hknot
      rcases hk with ⟨Y, hY⟩
      have hq_not_Y : ¬ q ∣ Y := fun ⟨Z, hZ⟩ => hknot ⟨Z, by rw [hY, hZ, pow_succ]; ring⟩
      have hXt : X ^ t = q ^ (t * k) * Y ^ t := by
        rw [hY, mul_pow, ← pow_mul, mul_comm k t]
      refine ⟨⟨Y ^ t, hXt⟩, ?_⟩
      intro hsucc
      rcases hsucc with ⟨W, hW⟩
      have hq_Yt : q ∣ Y ^ t := by
        refine ⟨W, ?_⟩
        have hqt_ne : q ^ (t * k) ≠ 0 := pow_ne_zero _ hq.ne_zero
        have : q ^ (t * k) * Y ^ t = q ^ (t * k) * (q * W) := by
          calc
            q ^ (t * k) * Y ^ t = X ^ t := hXt.symm
            _ = q ^ (t * k + 1) * W := hW
            _ = q ^ (t * k) * (q * W) := by rw [pow_succ]; ring
        exact mul_left_cancel₀ hqt_ne this
      exact hq_not_Y (hq.prime.dvd_of_dvd_pow hq_Yt)
    have hBd_ex := hpow_exact B e d hB he_dvd he_not
    have hVm_ex := hpow_exact V f m hV hf_dvd hf_not
    have hde_le : d * e ≤ m * f := by
      by_contra hlt
      have hge : m * f + 1 ≤ d * e := by omega
      have h1 : q ^ (m * f + 1) ∣ B ^ d :=
        dvd_trans (pow_dvd_pow q hge) hBd_ex.1
      exact hVm_ex.2 (dvd_trans h1 hBd_dvd_Vm)
    have hmf_le : m * f ≤ d * e := by
      by_contra hlt
      have hge : d * e + 1 ≤ m * f := by omega
      have h1 : q ^ (d * e + 1) ∣ V ^ m :=
        dvd_trans (pow_dvd_pow q hge) hVm_ex.1
      exact hBd_ex.2 (dvd_trans h1 hVm_dvd_Bd)
    have hde_eq : d * e = m * f := le_antisymm hde_le hmf_le
    have hd1e_eq : d₁ * e = m₁ * f := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc
        g * (d₁ * e) = (g * d₁) * e := by ring
        _ = d * e := by rw [hd_g]
        _ = m * f := hde_eq
        _ = (g * m₁) * f := by rw [hm_g]
        _ = g * (m₁ * f) := by ring
    have hm1_dvd_e : m₁ ∣ e := hcop_dm.symm.dvd_of_dvd_mul_left ⟨f, hd1e_eq⟩
    have hm1_le_e : m₁ ≤ e := Nat.le_of_dvd (by omega) hm1_dvd_e
    exact dvd_trans (pow_dvd_pow q hm1_le_e) he_dvd
  have hrad_B_bd : m * polyRadDeg B ≤ g * M := by
    have hdeg_le : m₁ * polyRadDeg B ≤ B.natDegree := by
      have := Polynomial.natDegree_le_of_dvd hradB_pow_dvd hB
      rwa [Polynomial.natDegree_pow, radPoly_natDegree_eq hB] at this
    calc
      m * polyRadDeg B = g * (m₁ * polyRadDeg B) := by rw [← mul_assoc, hm_g]
      _ ≤ g * B.natDegree := Nat.mul_le_mul_left g hdeg_le
      _ ≤ g * M := Nat.mul_le_mul_left g (le_max_right _ _)
  -- Combine with Unconditional Polynomial ATG Theorem B to derive contradiction!
  have hrad_total : polyRadDeg (B * ∏ i : Fin d, P i) =
      polyRadDeg B + polyRadDeg (∏ i : Fin d, P i) :=
    polyRadDeg_mul_of_isCoprime hcop_Bprod hB hprod_ne
  rw [hrad_total] at hB_thm
  have hmul_B := Nat.mul_le_mul_left m hB_thm
  rw [mul_add, mul_add] at hmul_B
  have hrhs : m * polyRadDeg B + m * polyRadDeg (∏ i : Fin d, P i) ≤ (g + d) * M := by
    have := Nat.add_le_add hrad_B_bd hrad_prod_bd
    linarith
  have hlhs : (d + g) * M ≤ m * ((d - 1) * M) := by
    calc
      (d + g) * M ≤ (m * (d - 1)) * M := Nat.mul_le_mul_right M hgenus
      _ = m * ((d - 1) * M) := by ring
  nlinarith

end PolynomialATG

end ATGBreakthroughs.Path10
