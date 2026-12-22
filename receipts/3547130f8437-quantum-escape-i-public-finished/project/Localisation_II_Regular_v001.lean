import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Localisation_II_OrbitEscape_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ}
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! Derive the integrated equation from local absolute continuity of
the function and its first derivative, and the Dirichlet boundary value. -/

theorem fundamental {u w : ℝ → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hu : AbsolutelyContinuousOnInterval u 0 x)
    (hw : IntegrableOn w (Icc 0 x))
    (hd : ∀ᵐ y ∂volume.restrict (Icc 0 x), HasDerivAt u (w y) y) :
    (∫ y in Icc 0 x, w y) = u x - u 0 := by
  have h (L : ℂ →L[ℝ] ℝ) : L (∫ y in Icc 0 x, w y) = L (u x - u 0) := by
    have hac := L.lipschitzWith.comp_absolutelyContinuousOnInterval hu
    rw [← L.integral_comp_comm hw.integrable,map_sub,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
    apply Eq.trans _ hac.integral_deriv_eq_sub
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd] with t ht th
    have hm : t ∈ Icc (0:ℝ) x := by
      rw [uIoc_of_le hx] at th
      exact Ioc_subset_Icc_self th
    exact (L.hasFDerivAt.comp_hasDerivAt t (ht hm)).deriv.symm
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

theorem integrate_twice {u v : ℝ → ℂ} {q : Space}
    (h0 : u 0 = 0)
    (hu : ∀ x : ℝ, 0 ≤ x → AbsolutelyContinuousOnInterval u 0 x)
    (hv : ∀ x : ℝ, 0 ≤ x → AbsolutelyContinuousOnInterval v 0 x)
    (hd : ∀ᵐ y ∂dx, HasDerivAt u (v y) y)
    (he : ∀ᵐ y ∂dx, HasDerivAt v (q y) y) {x : ℝ} (hx : 0 ≤ x) :
    u x = (x:ℂ)*v 0 + prim q x := by
  let r := fun t => x - t
  have hl : LipschitzWith 1 r := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,Real.dist_eq,show r s - r t = t - s by unfold r; ring,abs_sub_comm]
    simp
  have hc := (hu x hx).add (hl.lipschitzOnWith.absolutelyContinuousOnInterval.smul (hv x hx))
  have hh : ∀ᵐ y ∂volume.restrict (Icc 0 x),
      HasDerivAt (u + r • v) (((x:ℂ) - y) * q y) y := by
    filter_upwards [ae_mono (local_le x) hd,ae_mono (local_le x) he] with y hy hy'
    have hr : HasDerivAt r (-1) y := (hasDerivAt_id' y).const_sub x
    have hm := hy.add (hr.smul hy')
    simpa only [r,neg_smul,one_smul,Complex.real_smul,Complex.ofReal_sub,
      add_comm _ (-v y),add_neg_cancel_left] using hm
  have eq := fundamental hx hc (prim_int q x) hh
  change prim q x = u x + (x-x) • v x - (u 0 + (x-0) • v 0) at eq
  simp only [sub_self,zero_smul,add_zero,h0,zero_add,sub_zero,
    Complex.real_smul] at eq
  exact (sub_eq_iff_eq_add'.mp eq.symm)

end LocalisationII.Orbit
