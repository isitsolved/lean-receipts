import Localisation_II_Identification_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! The endpoint transform is contractive on the rescaled measure.
Test it against its own product with the boundary vector. -/

def weight (g : Lp ℂ 2 μ) (E : ℝ) := ENNReal.ofReal (‖g E‖^2)
def weighted (g : Lp ℂ 2 μ) := μ.withDensity (weight g)

omit [IsFiniteMeasure μ] in
theorem weight_meas (g : Lp ℂ 2 μ) : Measurable (weight g) :=
  ((Lp.stronglyMeasurable g).measurable.norm.pow_const 2).ennreal_ofReal

instance weighted_finite (g : Lp ℂ 2 μ) : IsFiniteMeasure (weighted g) := by
  apply isFiniteMeasure_withDensity
  have hi := square_int (Lp.memLp g)
  unfold weight
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

omit [IsFiniteMeasure μ] in
theorem weighted_ac (g : Lp ℂ 2 μ) : weighted g ≪ μ := withDensity_absolutelyContinuous _ _

variable {J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space} {g : Lp ℂ 2 μ} {v : ℝ → ℂ}

theorem pairing (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (h : Represents W J g) (f : Lp ℂ 2 μ) (hR : 0 ≤ R) (hv : UnitSegment R v) :
    (∫ x in Icc 0 R, J f x * conj (v x)) =
      ∫ E, coeff g f E * conj (endpoint (kernel W) R v E) ∂μ := by
  have hi := hv.1.integrable (by norm_num)
  have hc : IntegrableOn (fun x => conj (v x)) (Icc 0 R) := by
    apply hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
      hi.aestronglyMeasurable)
    filter_upwards with x
    simp
  have he := (mix_int hW hB hb g f hc).2
  refine Eq.trans (integral_congr_ae ?_) (he.trans (integral_congr_ae ?_))
  · filter_upwards [h f R hR] with x hx
    rw [hx]
  · filter_upwards with E
    rw [endpoint, ← integral_conj,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [term,map_mul,mul_assoc]

omit [IsFiniteMeasure μ] in
theorem pair_bound (J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space) (f : Lp ℂ 2 μ) (hv : UnitSegment R v) :
    ‖∫ x in Icc 0 R, J f x * conj (v x)‖ ≤ ‖f‖ := by
  have hc := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (J f) (ENNReal.ofReal 2) (volume.restrict (Icc 0 R)) by
      simpa using local_mem (J f) R)
    (show MemLp v (ENNReal.ofReal 2) (volume.restrict (Icc 0 R)) by simpa using hv.1)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hc
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,RCLike.norm_conj]
  have ht := Real.sqrt_le_sqrt (local_sq (J f) R)
  have hk := Real.sqrt_le_sqrt hv.2
  rw [Real.sqrt_sq (norm_nonneg _),J.norm_map] at ht
  rw [Real.sqrt_one] at hk
  exact hc.trans ((mul_le_mul ht hk (Real.sqrt_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))

theorem weighted_bessel (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (h : Represents W J g) : Bessel (kernel W) (weighted g) := by
  intro R hR v hv
  let p := endpoint (kernel W) R v
  have hp : Continuous p := endpoint_continuous hW (kernel_dirichlet hW) hv hR
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hp.continuousOn
  have ha : ∀ᵐ E ∂μ, ‖p E‖ ≤ C := hb.mono fun E he => hC E (abs_le.mp he)
  have hm := mult_mem hp.measurable ha g
  let f := hm.toLp _
  have hf : ∀ᵐ E ∂μ, f E = p E * g E := hm.coeFn_toLp
  have hsq : (∫ E, ‖p E‖^2 ∂weighted g) = ‖f‖^2 := by
    rw [weighted,integral_withDensity_eq_integral_toReal_smul (weight_meas g)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),norm_square]
    apply integral_congr_ae
    filter_upwards [hf] with E he
    rw [weight,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,he,norm_mul,mul_pow,mul_comm]
  have hid : (∫ E, coeff g f E * conj (p E) ∂μ) = (↑(‖f‖^2):ℂ) := by
    rw [norm_square,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf] with E he
    rw [coeff, mul_assoc, ← map_mul, mul_comm (g E), ← he, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have ht := pair_bound J f hv
  rw [pairing hW hB hb h f hR hv,hid,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)] at ht
  apply unit_of_square (MemLp.of_bound hp.aestronglyMeasurable C ((weighted_ac g).ae_le ha))
  rw [hsq]
  nlinarith

end LocalisationII.Orbit
