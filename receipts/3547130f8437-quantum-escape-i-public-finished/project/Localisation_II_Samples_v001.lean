import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Localisation_II_Trim_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

/-! Fourier orthogonality on a band containing the entire spectrum. -/
theorem phase_pair (a b x : ℝ) :
    phase a x * conj (phase b x) = phase (-b + a) x := by
  rw [phase, phase, phase, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

def tri (S : Finset ℕ) (r : ℕ → ℝ) (v : ℕ → ℂ) (x : ℝ) :=
  ∑ i ∈ S, v i * phase (r i) x

theorem expansion {μ : Measure ℝ} [IsFiniteMeasure μ]
    (S : Finset ℕ) (r : ℕ → ℝ) (v : ℕ → ℂ) :
    ((∫ x, ‖tri S r v x‖^2 ∂μ : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (v i * conj (v j)) * ∫ x, phase (-r j + r i) x ∂μ := by
  let F (i j : ℕ) (x : ℝ) := (v i * conj (v j)) * phase (-r j + r i) x
  have hi (i j : ℕ) : Integrable (F i j) μ := by
    apply Integrable.const_mul
    exact (integrable_const (1:ℝ)).mono' (phase_cont _).aestronglyMeasurable
      (Eventually.of_forall fun x => (phase_norm _ x).le)
  have he (x : ℝ) : ((‖tri S r v x‖^2 : ℝ) : ℂ) = ∑ i ∈ S, ∑ j ∈ S, F i j x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, tri, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    unfold F
    rw [← phase_pair]
    ring
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum S (fun j _ => hi i j)]
  simp only [F, integral_const_mul]

theorem sum_square (h : IsSelfAdjoint A) (z : H)
    (S : Finset ℕ) (r : ℕ → ℝ) (v : ℕ → ℂ) :
    ‖∑ i ∈ S, v i • U A (r i) z‖^2 = ∫ x, ‖tri S r v x‖^2 ∂endpointMeasure h z := by
  apply Complex.ofReal_injective
  rw [expansion, Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i ∈ S, v i • U A (r i) z)).symm.trans ?_
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right, inner_smul_left, U_move h, ← U_add, corr h, mul_assoc]

def width (n : ℕ) : ℝ := n * (2 * Real.pi)

theorem oscillate (k : ℤ) (n : ℕ) (hk : k ≠ 0) :
    (∫ x in Ioc (-width n) (width n), phase k x) = 0 := by
  let c := -(k:ℂ) * Complex.I
  have h0 : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hk)) Complex.I_ne_zero
  have he : phase k = fun x : ℝ => Complex.exp (c * x) := by
    funext x
    unfold phase c
    congr 1
    push_cast
    ring
  have hw : 0 ≤ width n := by unfold width; positivity
  have h1 : Complex.exp (c * (width n:ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (-k * (n : ℤ)) using 2
    unfold c width
    push_cast
    ring
  rw [he, ← intervalIntegral.integral_of_le (neg_le_self hw), integral_exp_mul_complex h0,
    Complex.ofReal_neg, mul_neg, Complex.exp_neg, h1]
  simp

theorem band_norm (S : Finset ℕ) (r : ℕ → ℝ) (v : ℕ → ℂ) (n : ℕ)
    (hr : ∀ i j, i ≠ j → ∃ k : ℤ, k ≠ 0 ∧ -r j + r i = k) :
    (∫ x in Ioc (-width n) (width n), ‖tri S r v x‖^2) =
      (width n - -width n) * ∑ i ∈ S, ‖v i‖^2 := by
  have hw : 0 ≤ width n := by unfold width; positivity
  apply Complex.ofReal_injective
  rw [expansion, Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp only [neg_add_cancel, phase, neg_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero]
    rw [← intervalIntegral.integral_of_le (neg_le_self hw), intervalIntegral.integral_const,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.real_smul, mul_one, mul_comm,
      Complex.ofReal_mul]
  · intro j _ hj
    obtain ⟨k,hk,he⟩ := hr i j hj.symm
    rw [he, oscillate k n hk, mul_zero]

theorem sample_bound (h : IsSelfAdjoint A) (z : H) (N : ℕ)
    (hb : endpointMeasure h z ≤ (N:ℝ≥0∞) • volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (r : ℕ → ℝ) (v : ℕ → ℂ),
    (∀ i j, i ≠ j → ∃ k : ℤ, k ≠ 0 ∧ -r j + r i = k) →
    ‖∑ i ∈ S, v i • U A (r i) z‖^2 ≤ C * ∑ i ∈ S, ‖v i‖^2 := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp (spectrum.isCompact ℝ A).isBounded
  obtain ⟨n, hn⟩ := exists_nat_gt (R / (2 * Real.pi))
  have hr : R < width n := (div_lt_iff₀ (by positivity)).mp hn
  let I := Ioc (-width n) (width n)
  have ha : ∀ᵐ x ∂endpointMeasure h z, x ∈ I := by
    filter_upwards [endpoint_ae h z] with x hx
    have he := Metric.mem_ball.mp (hR hx)
    rw [Real.dist_eq, sub_zero] at he
    exact Ioo_subset_Ioc_self (abs_lt.mp (he.trans hr))
  have hl := Measure.restrict_mono (Subset.refl I) hb
  rw [Measure.restrict_eq_self_of_ae_mem ha, Measure.restrict_smul] at hl
  have hw : 0 ≤ width n := by unfold width; positivity
  refine ⟨N * (width n - -width n), mul_nonneg (by positivity) (by linarith), ?_⟩
  intro S r v hd
  have hc : Continuous (tri S r v) :=
    continuous_finsetSum S (fun i _ => continuous_const.mul (phase_cont _))
  rw [sum_square h z]
  refine (integral_mono_measure hl (Eventually.of_forall fun x => sq_nonneg _)
    ((hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.smul_measure (by simp))).trans ?_
  rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul, mul_assoc]
  exact le_of_eq (congrArg (fun y => (N:ℝ)*y) (band_norm S r v n hd))

theorem bessel (h : IsSelfAdjoint A) (z : H) (N : ℕ)
    (hb : endpointMeasure h z ≤ (N:ℝ≥0∞) • volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : H) (S : Finset ℕ) (r : ℕ → ℝ),
    (∀ i j, i ≠ j → ∃ k : ℤ, k ≠ 0 ∧ -r j + r i = k) →
    ∑ i ∈ S, ‖⟪y, U A (r i) z⟫_ℂ‖^2 ≤ C * ‖y‖^2 := by
  obtain ⟨C,hc,hh⟩ := sample_bound h z N hb
  refine ⟨C,hc,?_⟩
  intro y S r hr
  let v i := ⟪U A (r i) z,y⟫_ℂ
  let w := ∑ i ∈ S, v i • U A (r i) z
  let b := ∑ i ∈ S, ‖v i‖^2
  have he : ⟪w,y⟫_ℂ = (b:ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi := norm_inner_le_norm w y (𝕜 := ℂ)
  rw [he, Complex.norm_real, Real.norm_of_nonneg h0] at hi
  have ht : b^2 ≤ C*b*‖y‖^2 := by
    apply (pow_le_pow_left₀ h0 hi 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hh S r v hr) (sq_nonneg _)
  simp_rw [fun i => norm_inner_symm (𝕜 := ℂ) y (U A (r i) z)]
  change b ≤ _
  rcases h0.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  · apply le_of_mul_le_mul_right _ hpos
    nlinarith
end LocalisationII.Scatter
