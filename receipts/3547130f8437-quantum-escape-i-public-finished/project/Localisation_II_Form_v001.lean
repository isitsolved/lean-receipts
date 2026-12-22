import Localisation_II_ClosedSpan_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M R : ℝ} {z p y w q : Space} {a b c : ℂ}

/-- L² weak derivative in the one-dimensional locally absolutely continuous
description. The equality at zero concerns the representative. -/
def First (z p : Space) (a : ℂ) : Prop :=
  ∃ u : ℝ → ℂ, u =ᵐ[dx] z ∧ u 0 = a ∧
    (∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval u 0 R) ∧
    (∀ᵐ x ∂dx, HasDerivAt u (p x) x)

def FormData (z : Line) (p q : Space) : Prop :=
  ∃ a, First (pos z) p a ∧ First (neg z) q a

def WeakSide (h : Potential W M) (z y p : Space) (a b : ℂ) : Prop :=
  First z p a ∧ ∀ w q c, First w q c →
    ⟪w,y⟫_ℂ = ⟪w,potential h z⟫_ℂ + ⟪q,p⟫_ℂ + b * conj c

theorem weak_side (h : Potential W M) (hz : Profile W z y a b) :
    ∃ p, WeakSide h z y p a b := by
  obtain ⟨u,v,hu,ha,hb,hv,hu',hv',hd,he⟩ := hz
  let p := hv.toLp v
  have hp : v =ᵐ[dx] p := hv.coeFn_toLp.symm
  refine ⟨p,⟨u,hu,ha,hu',?_⟩,?_⟩
  · filter_upwards [hp,hd] with x hx h1
    rw [← hx]
    exact h1
  rintro w q c ⟨f,hf,hc,hf',hg⟩
  have ht := profile_curv h hu y
  have hi := by_parts hv ((Lp.memLp w).ae_eq hf.symm) ((Lp.memLp _).ae_eq ht.symm)
    (Lp.memLp q) hv' hf' he hg
  rw [as_inner ht hf,inner_sub_right,as_inner hp (Filter.EventuallyEq.rfl (f := ⇑q)),hb,hc] at hi
  linear_combination -hi

def sideEnergy (h : Potential W M) (z p : Space) : ℝ :=
  ‖p‖^2 + (⟪z,potential h z⟫_ℂ).re + M * ‖z‖^2

theorem side_floor (h : Potential W M) (z p : Space) : ‖p‖^2 ≤ sideEnergy h z p := by
  have hp := (Complex.abs_re_le_norm ⟪z,potential h z⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (potential_bound h z) (norm_nonneg z)))
  unfold sideEnergy
  nlinarith [(abs_le.mp hp).1]

theorem real_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    (⟪x,x⟫_ℂ).re = ‖x‖^2 := by
  have he : ⟪x,x⟫_ℂ = (↑‖x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K x
  rw [he,← Complex.ofReal_pow,Complex.ofReal_re]

theorem weak_energy (h : Potential W M) (hz : WeakSide h z y p a b) :
    (⟪z,y⟫_ℂ).re + M * ‖z‖^2 = sideEnergy h z p + (b * conj a).re := by
  rw [hz.2 _ _ _ hz.1,Complex.add_re,Complex.add_re,real_sq,sideEnergy]
  ring

end LocalisationII.Separation
