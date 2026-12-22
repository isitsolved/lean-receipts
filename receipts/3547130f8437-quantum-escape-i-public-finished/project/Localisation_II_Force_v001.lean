import Localisation_II_Mixture_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ}
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! Uniqueness for a family of inhomogeneous equations coupled by a
bounded operator on the spectral variables. The exceptional sets need not
be uniform in the vector. -/

theorem decay_step {A d x : ℝ} (hA : 0 < A) (hd : 0 ≤ d) (hx : 0 ≤ x)
    {f : ℝ → ℂ} (hf : ∀ᵐ y ∂volume.restrict (Icc 0 x),
      ‖f y‖ ≤ A * (d * Real.exp (rate A * y))) :
    ‖∫ y in Icc 0 x, ((x:ℂ)-y)*f y‖ ≤ d / 2 * Real.exp (rate A * x) := by
  let c := Real.exp x * A * d
  have hc : 0 ≤ c := by unfold c; positivity
  have hi : IntegrableOn (fun y => c * Real.exp ((2*A)*y)) (Icc 0 x) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have he : (∫ y in Icc 0 x, Real.exp ((2*A)*y)) =
      (2*A)⁻¹ * (Real.exp ((2*A)*x) - 1) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_comp_mul_left Real.exp (by positivity : 2*A ≠ 0),
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc,hf] with y hy hh
    rw [norm_mul, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hy.2)]
    have hxy : x-y ≤ Real.exp (x-y) := by linarith [Real.add_one_le_exp (x-y)]
    calc
      _ ≤ Real.exp (x-y) * (A * (d * Real.exp (rate A * y))) :=
        mul_le_mul hxy hh (norm_nonneg _) (by positivity)
      _ = c * Real.exp (2*A*y) := by
        unfold c rate
        rw [show (1+2*A)*y = y+2*A*y by ring, Real.exp_add,
          show Real.exp x = Real.exp (x-y) * Real.exp y by rw [← Real.exp_add]; ring_nf]
        ring
  · rw [integral_const_mul, he]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_self _ zero_le_one) (by positivity : 0 ≤ (2*A)⁻¹)) hc).trans
    unfold c rate
    rw [add_mul, one_mul, Real.exp_add]
    exact le_of_eq (by field_simp)


theorem coupled_unique (hW : Potential W M) (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (D : Lp ℂ 2 μ → ℝ → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ f, ∀ᵐ x ∂volume.restrict (Icc 0 R), ‖D f x‖ ≤ C * ‖f‖)
    (he : ∀ f, ∀ᵐ x ∂volume.restrict (Icc 0 R),
      D f x = ∫ y in Icc 0 x, forcing W (D f) (D (A f)) x y) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂volume.restrict (Icc 0 R), D f x = 0 := by
  let L := M + ‖A‖ + 1
  have hm := hW.nonneg
  have hl : 0 < L := by unfold L; positivity
  let d := fun n : ℕ => C * ((1:ℝ)/2)^n
  have hd (n : ℕ) : 0 ≤ d n := by unfold d; positivity
  have h (n : ℕ) (g : Lp ℂ 2 μ) : ∀ᵐ x ∂volume.restrict (Icc 0 R),
      ‖D g x‖ ≤ d n * ‖g‖ * Real.exp (rate L * x) := by
    induction n generalizing g with
    | zero =>
      filter_upwards [hb g,ae_restrict_mem measurableSet_Icc] with x h1 h2
      have hx := h2.1
      simp only [d,pow_zero,mul_one]
      exact h1.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (by unfold rate; positivity)))
    | succ n ih =>
      filter_upwards [he g,ae_restrict_mem measurableSet_Icc] with x h1 h2
      rw [h1,show d (n+1) * ‖g‖ = d n * ‖g‖ / 2 by unfold d; rw [pow_succ]; ring]
      apply decay_step hl (mul_nonneg (hd n) (norm_nonneg _)) h2.1
        (f := fun y => (W y:ℂ)*D g y - D (A g) y)
      have hle := Measure.restrict_mono_set volume (show Icc (0:ℝ) x ⊆ Icc 0 R from Icc_subset_Icc_right h2.2)
      filter_upwards [ae_mono hle (ih g),ae_mono hle (ih (A g)),
        ae_restrict_mem measurableSet_Icc] with y hy ha hy'
      refine (norm_sub_le ..).trans ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ M * (d n * ‖g‖ * Real.exp (rate L*y)) +
            d n * (‖A‖*‖g‖) * Real.exp (rate L*y) :=
          add_le_add (mul_le_mul (hW.bounded y hy'.1) hy (norm_nonneg _) hm)
            (ha.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (A.le_opNorm g) (hd n)) (Real.exp_pos _).le))
        _ ≤ L * (d n * ‖g‖ * Real.exp (rate L*y)) := by
          unfold L
          nlinarith [mul_nonneg (mul_nonneg (hd n) (norm_nonneg g))
            (Real.exp_pos (rate (M + ‖A‖ + 1) * y)).le]
  filter_upwards [ae_all_iff.mpr (fun n => h n f)] with x hx
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa [d] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)).const_mul C
  have hu := le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((ht.mul_const ‖f‖).mul_const (Real.exp (rate L * x))) hx
  simpa using hu

end LocalisationII.Orbit
