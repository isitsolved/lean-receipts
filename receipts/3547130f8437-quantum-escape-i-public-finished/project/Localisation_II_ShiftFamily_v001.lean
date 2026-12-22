import Localisation_II_OperatorCheck_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {M c d : ℝ} {R S : H →L[ℂ] H}

def FloorBound (A : H →ₗ.[ℂ] H) (M : ℝ) : Prop :=
  ∀ u : A.domain, -M * ‖(u:H)‖^2 ≤ (⟪(u:H),A u⟫_ℂ).re

omit [CompleteSpace H] in
theorem inverse_swap (h : InverseAt A c R) (k : InverseAt A d S) : Commute R S := by
  have eqn {a b : ℝ} {X Y : H →L[ℂ] H} (h1 : InverseAt A a X)
      (h2 : InverseAt A b Y) (z : H) : ((b:ℂ)-a) • Y (X z) = X z - Y z := by
    obtain ⟨u,hu,hy⟩ := h1.1 z
    have he := h2.2 u
    rw [hy,hu,map_add,map_sub,map_smul,map_smul] at he
    rw [sub_smul,eq_sub_iff_add_eq]
    exact Eq.trans (by abel) he
  ext z
  change R (S z) = S (R z)
  by_cases hcd : c = d
  · subst d
    obtain ⟨u,hu,he⟩ := h.1 z
    have hh := k.2 u
    rw [he,hu,sub_add_cancel] at hh
    obtain ⟨v,hv,hv'⟩ := h.1 (R z)
    have ht := k.2 v
    rw [hv',hv,sub_add_cancel] at ht
    rw [hh,ht]
  apply (smul_right_injective H (sub_ne_zero.mpr (Complex.ofReal_injective.ne hcd)))
  dsimp only
  rw [eqn k h,← neg_sub (d:ℂ) (c:ℂ),neg_smul,eqn h k,neg_sub]

theorem inverse_symmetry (ha : IsSelfAdjoint A) (hr : InverseAt A c R) (x y : H) :
    ⟪R x,y⟫_ℂ = ⟪x,R y⟫_ℂ := by
  obtain ⟨u,hu,he⟩ := hr.1 x
  obtain ⟨v,hv,hf⟩ := hr.1 y
  have hh := symmetric ha u v
  rw [he,hf,hu,hv,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal] at hh
  linear_combination -hh

omit [CompleteSpace H] in
theorem inverse_decay (hf : FloorBound A M) (hr : InverseAt A c R) (x : H) :
    (c-M) * ‖R x‖ ≤ ‖x‖ := by
  obtain ⟨u,hu,he⟩ := hr.1 x
  have hh := hf u
  rw [hu,he,inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,real_sq] at hh
  have hx := (Complex.re_le_norm ⟪R x,x⟫_ℂ).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg (R x)).eq_or_lt with h|h
  · rw [← h,mul_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ h
  linarith

end LocalisationII.Separation
