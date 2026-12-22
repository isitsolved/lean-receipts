import Localisation_II_Primitive_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ}
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! The boundary derivative is a bounded functional on any bounded energy band. -/

variable {z w p q : Space} {a b : ℂ}

theorem Fits.add (h : Fits z p a) (h' : Fits w q b) :
    Fits (z+w) (p+q) (a+b) := by
  unfold Fits at *
  filter_upwards [h,h',Lp.coeFn_add z w] with x h1 h2 h3
  rw [h3,Pi.add_apply,h1,h2,prim_add]
  ring

theorem Fits.scale (h : Fits z p a) (c : ℂ) : Fits (c • z) (c • p) (c*a) := by
  unfold Fits at *
  filter_upwards [h,Lp.coeFn_smul c z] with x h1 h2
  rw [h2,Pi.smul_apply,smul_eq_mul,h1,prim_scale]
  ring

theorem Fits.bound (h : Fits z q a) : ‖a‖ ≤ 4 * (‖z‖ + ‖q‖) := by
  have hi := ((local_mem z 1).integrable (by norm_num)).norm
  have hj : IntegrableOn (fun _ => 2 * ‖q‖) (Icc (0:ℝ) 1) := integrable_const _
  have hh : (∫ x in (0:ℝ)..1, x) * ‖a‖ ≤ ∫ x in Icc (0:ℝ) 1, ‖z x‖ + 2 * ‖q‖ := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_mul_const]
    apply integral_mono_ae (Continuous.integrableOn_Icc (by fun_prop)) (hi.add hj)
    filter_upwards [ae_mono (local_le 1) h,ae_restrict_mem measurableSet_Icc] with x hx h1
    have hq := prim_bound q h1
    have he := norm_sub_le (z x) (prim q x)
    rw [show z x - prim q x = (x:ℂ) * a from sub_eq_iff_eq_add.mpr hx, norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h1.1] at he
    change x * ‖a‖ ≤ ‖z x‖ + 2 * ‖q‖
    linarith
  rw [integral_id, integral_add hi hj, setIntegral_const, Real.volume_real_Icc,
    smul_eq_mul] at hh
  norm_num at hh
  linarith [local_L1 z (R := 1) zero_le_one]

theorem Fits.unique (h : Fits z q a) (h' : Fits z q b) : a = b := by
  have he := (h.add (h'.scale (-1))).bound
  simp only [neg_smul,one_smul,add_neg_cancel,norm_zero,add_zero,mul_zero,neg_one_mul,
    ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem boundary (J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space) (Q : Lp ℂ 2 μ →L[ℂ] Space)
    (h : ∀ f, ∃ a, Fits (J f) (Q f) a) :
    ∃ g : Lp ℂ 2 μ, ∀ f, Fits (J f) (Q f) ⟪g,f⟫_ℂ := by
  choose a ha using h
  let L : Lp ℂ 2 μ →ₗ[ℂ] ℂ :=
    { toFun := a
      map_add' := fun f k => (ha (f+k)).unique (by rw [map_add,map_add]; exact (ha f).add (ha k))
      map_smul' := fun c f => (ha (c • f)).unique (by rw [map_smul,map_smul]; exact (ha f).scale c) }
  have hb (f) : ‖L f‖ ≤ (4 * (1 + ‖Q‖)) * ‖f‖ := by
    apply (ha f).bound.trans
    rw [J.norm_map]
    linarith [Q.le_opNorm f]
  obtain ⟨g,hg⟩ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).surjective
    (L.mkContinuous _ hb)
  refine ⟨g,fun f => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply,hg]
  exact ha f

end LocalisationII.Orbit
