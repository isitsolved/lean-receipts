import Localisation_II_Band_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-! Strong generator on a bounded energy interval. -/

variable {B : ℝ}
def energy (hb : ∀ᵐ E ∂μ, |E| ≤ B) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mult Complex.continuous_ofReal.measurable (C := B) (by
    filter_upwards [hb] with E hE
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hE)

omit [IsFiniteMeasure μ] in
theorem energy_ae (hb : ∀ᵐ E ∂μ, |E| ≤ B) (z : Lp ℂ 2 μ) :
    ∀ᵐ E ∂μ, energy hb z E = (E:ℂ)*z E := mult_ae _ _ z

omit [IsFiniteMeasure μ] in
theorem energy_pow (hb : ∀ᵐ E ∂μ, |E| ≤ B) (z : Lp ℂ 2 μ) (c : ℂ) (n : ℕ) :
    ∀ᵐ E ∂μ, ((c • energy hb)^n) z E = (c * (E:ℂ))^n * z E := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Eventually.of_forall fun E => by rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    let w := ((c • energy hb)^n) z
    rw [pow_succ']
    change ∀ᵐ E ∂μ, (c • energy hb w) E = _
    filter_upwards [Lp.coeFn_smul c (energy hb w),energy_ae hb w,ih] with E ha hb' hc
    change w E = _ at hc
    rw [ha, Pi.smul_apply,smul_eq_mul,hb',hc,pow_succ']
    ring

omit [IsFiniteMeasure μ] in
theorem energy_exp (hb : ∀ᵐ E ∂μ, |E| ≤ B) (z : Lp ℂ 2 μ) (c : ℂ) :
    ∀ᵐ E ∂μ, NormedSpace.exp (c • energy hb) z E = Complex.exp (c * (E:ℂ)) * z E := by
  let A := c • energy hb
  let d := fun n : ℕ => (n.factorial : ℂ)⁻¹
  let F := fun n : ℕ => ∑ k ∈ Finset.range n, d k • ((A^k) z)
  let u := fun (n : ℕ) (E : ℝ) =>
    (∑ k ∈ Finset.range n, d k * (c * (E:ℂ))^k) * z E
  have ha := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).tendsto_sum_nat
  have ht : Tendsto F atTop (𝓝 (NormedSpace.exp A z)) := by
    have happ : Continuous (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => T z) := continuous_id.clm_apply continuous_const
    have hc := (happ.tendsto _).comp ha
    apply hc.congr'
    apply Eventually.of_forall
    intro n
    change (∑ k ∈ Finset.range n, d k • A^k) z = ∑ k ∈ Finset.range n, d k • ((A^k) z)
    generalize Finset.range n = S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
    | @insert a S h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]; rfl
  apply Lattice.ae_limit (u := u) ht
  · intro n
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) (fun k => d k • ((A^k) z)),
      ae_all_iff.mpr (fun k => Lp.coeFn_smul (d k) ((A^k) z)),
      ae_all_iff.mpr (fun k => energy_pow hb z c k)] with E h1 h2 h3
    unfold F u
    rw [h1, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [h2 k, Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact congrArg (fun w => d k * w) (h3 k)
  · apply Eventually.of_forall
    intro E
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * (E:ℂ))).tendsto_sum_nat.mul_const _

omit [IsFiniteMeasure μ] in
theorem rotate_eq (hb : ∀ᵐ E ∂μ, |E| ≤ B) (t : ℝ) (z : Lp ℂ 2 μ) :
    rotate μ t z = Scatter.U (energy hb) t z := by
  rw [Scatter.U_eq]
  apply Lp.ext
  filter_upwards [rotate_ae t z,energy_exp hb z (-Complex.I * (t:ℂ))] with E he hx
  rw [he,hx,phase,show -Complex.I * (t:ℂ) * (E:ℂ) = ↑(-t*E) * Complex.I by push_cast; ring]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [IsFiniteMeasure μ] [CompleteSpace H] in
theorem generator {V : ℝ → H →L[ℂ] H} (J : Lp ℂ 2 μ →ₗᵢ[ℂ] H)
    (hj : ∀ t f, V t (J f) = J (rotate μ t f)) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (f : Lp ℂ 2 μ) :
    HasDerivAt (fun t => V t (J f)) ((-Complex.I) • J (energy hb f)) 0 := by
  simp_rw [hj,rotate_eq hb]
  have h := (J.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (Scatter.U_vec (energy hb) f 0)
  rw [Scatter.U_zero] at h
  change HasDerivAt _ (J ((-Complex.I) • energy hb f)) 0 at h
  rw [map_smul] at h
  exact h

end LocalisationII.Orbit
