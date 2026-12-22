import Localisation_II_TailInput_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {f u v : ℝ → ℂ} {R : ℝ} {a b : ℂ}

def traceInput (f : ℝ → ℂ) := ∫ t in Ioi (0:ℝ), f t * expC (-1) t

theorem tail_identity (hf : MemLp f 2 dx) (hr : 0 ≤ R) :
    ode 1 (traceInput f) (-f) R = ∫ t in Ioi R, f t * ((Real.exp (R-t)):ℂ) := by
  let g := fun t => f t * expC (-1) t
  have h : IntegrableOn g (Ioi 0) := by
    have hh := (tail_control hf (le_refl 0)).1
    simpa only [zero_sub,g,expC,neg_one_mul] using hh
  have he : traceInput f = (∫ t in Ioc 0 R, g t) + ∫ t in Ioi R, g t := by
    have hi := h.mono_set (show Ioc 0 R ⊆ Ioi 0 from Ioc_subset_Ioi_self)
    have hj := h.mono_set (Ioi_subset_Ioi hr)
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi hj,Ioc_union_Ioi_eq_Ioi hr]
    rfl
  unfold ode
  rw [he,intervalIntegral.integral_of_le hr]
  simp only [Pi.neg_apply,neg_mul,integral_neg]
  change expC 1 R * ((∫ t in Ioc 0 R, g t) + (∫ t in Ioi R, g t) + -(∫ t in Ioc 0 R, g t)) = _
  rw [add_comm (∫ t in Ioc 0 R, g t),add_neg_cancel_right,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold g expC
  rw [one_mul,neg_one_mul,mul_left_comm,← Complex.ofReal_mul,← Real.exp_add,sub_eq_add_neg]

theorem first_backward (hf : MemLp f 2 dx) :
    ∃ w, LocAC w ∧ MemLp w 2 dx ∧ w 0 = traceInput f ∧
      ∀ᵐ x ∂dx, HasDerivAt w (w x - f x) x := by
  let w := ode 1 (traceInput f) (-f)
  obtain ⟨hu,hd⟩ := ode_regular hf.neg 1 (traceInput f)
  have hh : ∀ᵐ x ∂dx, HasDerivAt w (w x - f x) x := by
    filter_upwards [hd] with x hx
    simpa only [w,Complex.ofReal_one,one_mul,Pi.neg_apply,sub_eq_add_neg] using hx
  refine ⟨w,hu,backward_mem hf hu ((∫ x, ‖f x‖^2 ∂dx)+1) ?_ hh,ode_zero _ _ _,hh⟩
  intro r hr
  unfold w
  rw [tail_identity hf hr]
  exact (tail_control hf hr).2

theorem first_forward (hf : MemLp f 2 dx) (a : ℂ) :
    ∃ u, LocAC u ∧ MemLp u 2 dx ∧ u 0 = a ∧
      ∀ᵐ x ∂dx, HasDerivAt u (f x - u x) x := by
  obtain ⟨hu,hd⟩ := ode_regular hf (-1) a
  have hh : ∀ᵐ x ∂dx, HasDerivAt (ode (-1) a f) (f x - ode (-1) a f x) x := by
    filter_upwards [hd] with x hx
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,sub_eq_add_neg,add_comm] using hx
  exact ⟨_,hu,forward_mem hf hu hh,ode_zero _ _ _,hh⟩

end LocalisationII.Separation
