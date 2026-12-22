import Localisation_II_Generator_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ}
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! The physical half-line and integrated Dirichlet equation. -/

abbrev dx : Measure ℝ := volume.restrict (Ici 0)
abbrev Space := Lp ℂ 2 dx

theorem local_le (R : ℝ) : volume.restrict (Icc 0 R) ≤ dx :=
  Measure.restrict_mono_set _ Icc_subset_Ici_self

theorem local_mem (z : Space) (R : ℝ) : MemLp z 2 (volume.restrict (Icc 0 R)) :=
  (Lp.memLp z).mono_measure (local_le R)

theorem local_sq (z : Space) (R : ℝ) :
    (∫ x in Icc 0 R, ‖z x‖^2) ≤ ‖z‖^2 := by
  rw [norm_square]
  exact integral_mono_measure (local_le R)
    (Eventually.of_forall fun x => sq_nonneg _) (square_int (Lp.memLp z))

theorem local_L1 (z : Space) (hR : 0 ≤ R) :
    (∫ x in Icc 0 R, ‖z x‖) ≤ (R+1)*‖z‖ := by
  by_cases hz : ‖z‖ = 0
  · rw [hz, mul_zero]
    have ha := norm_eq_zero.mp hz
    apply le_of_eq
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mono (local_le R) (Lp.coeFn_zero ℂ 2 dx)] with x hx
    rw [ha,hx,Pi.zero_apply,norm_zero]
    rfl
  let c : ℂ := (↑‖z‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖z‖⁻¹ := by simp [c]
  have h : UnitSegment R (fun x => c * z x) := by
    refine ⟨(local_mem z R).const_mul c,?_⟩
    simp only [norm_mul,mul_pow,integral_const_mul,hc, inv_pow]
    exact (mul_le_mul_of_nonneg_left (local_sq z R) (by positivity)).trans_eq
      (inv_mul_cancel₀ (pow_ne_zero 2 hz))
  have h' := segment_L1 h hR
  simp only [norm_mul,hc,integral_const_mul] at h'
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp h'

def prim (q : Space) (x : ℝ) : ℂ :=
  ∫ y in Icc 0 x, ((x:ℂ)-y)*q y

theorem prim_int (q : Space) (x : ℝ) :
    IntegrableOn (fun y : ℝ => ((x:ℂ)-y)*q y) (Icc 0 x) :=
  IntegrableOn.continuousOn_mul (by fun_prop)
    ((local_mem q x).integrable (by norm_num)) isCompact_Icc

theorem prim_add (p q : Space) (x : ℝ) : prim (p+q) x = prim p x + prim q x := by
  unfold prim
  rw [← integral_add (prim_int p x) (prim_int q x)]
  apply integral_congr_ae
  filter_upwards [ae_mono (local_le x) (Lp.coeFn_add p q)] with y h
  rw [h,Pi.add_apply,mul_add]

theorem prim_scale (c : ℂ) (q : Space) (x : ℝ) : prim (c • q) x = c * prim q x := by
  unfold prim
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_mono (local_le x) (Lp.coeFn_smul c q)] with y h
  rw [h,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem prim_bound (q : Space) {x : ℝ} (hx : x ∈ Icc 0 R) :
    ‖prim q x‖ ≤ R * ((R+1)*‖q‖) := by
  have hR := hx.1.trans hx.2
  have hi := ((local_mem q x).integrable (by norm_num)).norm.const_mul R
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact mul_le_mul_of_nonneg_right (by linarith [hy.1,hx.2]) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((local_L1 q hx.1).trans
      (mul_le_mul_of_nonneg_right (by linarith [hx.2]) (norm_nonneg _))) hR

def Fits (z q : Space) (a : ℂ) : Prop :=
  ∀ᵐ x ∂dx, z x = (x:ℂ)*a + prim q x

def potential (hW : Potential W M) : Space →L[ℂ] Space :=
  mult (Complex.continuous_ofReal.measurable.comp hW.meas) (C := M) (by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    simpa only [Function.comp_apply, Complex.norm_real,Real.norm_eq_abs] using hW.bounded x hx)

theorem potential_ae (hW : Potential W M) (z : Space) :
    ∀ᵐ x ∂dx, potential hW z x = (W x : ℂ)*z x := mult_ae _ _ _

/-- A local condition on the strong generator. No spectral coordinates occur here. -/
def DirichletFlow (hW : Potential W M) (V : ℝ → Space →L[ℂ] Space) : Prop :=
  ∀ z y : Space, HasDerivAt (fun t => V t z) ((-Complex.I) • y) 0 →
    ∃ a : ℂ, Fits z (potential hW z - y) a

end LocalisationII.Orbit
