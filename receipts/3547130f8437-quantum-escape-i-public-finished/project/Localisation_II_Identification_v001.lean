import Localisation_II_Force_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! The spectral packet for physical vectors on a compact energy interval.
The factor g depends only on the embedding and band, never on the
spectral input, time, position or test. -/

def Represents (W : ℝ → ℝ) (J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space) (g : Lp ℂ 2 μ) : Prop :=
  ∀ f R, 0 ≤ R → ∀ᵐ x ∂volume.restrict (Icc 0 R), J f x = synth W g f x

theorem identify (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space) {V : ℝ → Space →L[ℂ] Space} (hv : DirichletFlow hW V)
    (hj : ∀ t f, V t (J f) = J (rotate μ t f)) :
    ∃ g, Represents W J g := by
  let A := energy hb
  let Q := (potential hW).comp J.toContinuousLinearMap -
    J.toContinuousLinearMap.comp A
  have hQ (f) : ∃ a, Fits (J f) (Q f) a := hv _ _ (generator J hj hb f)
  obtain ⟨g,hg⟩ := boundary J Q hQ
  let D := fun f x => J f x - synth W g f x
  refine ⟨g,?_⟩
  intro f R hR
  let C := R * ‖g‖ + R * ((R+1)*‖Q‖) + ‖g‖ * (2 * Real.exp (rate (M+B)*R))
  have hc : 0 ≤ C := by unfold C; positivity
  have bound (u) : ∀ᵐ x ∂volume.restrict (Icc 0 R), ‖D u x‖ ≤ C * ‖u‖ := by
    filter_upwards [ae_mono (local_le R) (hg u),ae_restrict_mem measurableSet_Icc] with x h1 hx
    unfold D
    rw [h1]
    apply (norm_sub_le ..).trans
    apply le_trans (add_le_add (norm_add_le ..) (synth_bound hW hB hb g u hx))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    have hp := (prim_bound (Q u) hx).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Q.le_opNorm u) (by positivity : 0 ≤ R+1)) hR)
    apply le_trans (add_le_add (add_le_add (mul_le_mul hx.2 (norm_inner_le_norm g u)
      (norm_nonneg _) hR) hp) le_rfl)
    unfold C
    exact le_of_eq (by ring)
  have eq (u) : ∀ᵐ x ∂volume.restrict (Icc 0 R),
      D u x = ∫ y in Icc 0 x, forcing W (D u) (D (A u)) x y := by
    filter_upwards [ae_mono (local_le R) (hg u),ae_restrict_mem measurableSet_Icc] with x h1 hx
    obtain ⟨hi,he⟩ := synth_eq hW hB hb g u x hx.1
    change J u x - synth W g u x = _
    rw [h1,he,add_sub_add_left_eq_sub,prim,← integral_sub (prim_int _ _) hi]
    apply integral_congr_ae
    filter_upwards [ae_mono (local_le x) (potential_ae hW (J u)),
      ae_mono (local_le x) (Lp.coeFn_sub (potential hW (J u)) (J (A u)))] with y hy hy'
    change ((x:ℂ)-y) * (potential hW (J u) - J (A u)) y -
      forcing W (synth W g u) (synth W g (A u)) x y = _
    rw [hy',Pi.sub_apply,hy]
    unfold forcing D
    ring
  filter_upwards [coupled_unique hW A D hc bound eq f] with x hx
  exact sub_eq_zero.mp hx

end LocalisationII.Orbit
