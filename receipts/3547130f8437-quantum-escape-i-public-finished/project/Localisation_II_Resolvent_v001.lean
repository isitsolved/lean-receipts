import Localisation_II_ClosedRange_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {s : ℂ}

/-! Our sign convention is R = (A + s)⁻¹. -/

def InverseAt (A : H →ₗ.[ℂ] H) (s : ℂ) (R : H →L[ℂ] H) : Prop :=
  (∀ x, ∃ u : A.domain, (u:H) = R x ∧ A u = x - s • R x) ∧
  (∀ u : A.domain, R (A u + s • (u:H)) = (u:H))

theorem inverse_exists (ha : IsSelfAdjoint A) (hl : Lower A s) (hr : Lower A (conj s)) :
    ∃ R, InverseAt A s R := by
  let e := LinearEquiv.ofBijective (shift A s) (shift_bijective ha hl hr)
  let T := A.domain.subtype.comp e.symm.toLinearMap
  have ht (x : H) : ‖T x‖ ≤ 1 * ‖x‖ := by
    have hh : ‖(e.symm x : H)‖ ≤ ‖e (e.symm x)‖ := hl _
    rw [one_mul]
    rw [e.apply_symm_apply] at hh
    exact hh
  refine ⟨T.mkContinuous 1 ht,?_,?_⟩
  · intro x
    refine ⟨e.symm x,rfl,?_⟩
    exact eq_sub_of_add_eq (show shift A s (e.symm x) = x from e.apply_symm_apply x)
  · intro u
    exact congrArg (fun a : A.domain => (a:H)) (e.symm_apply_apply u)

theorem lower_nonreal (ha : IsSelfAdjoint A) (hs : |s.im| = 1) : Lower A s := by
  intro u
  have he := symmetric ha u u
  have hc := inner_conj_symm (𝕜 := ℂ) (A u) (u:H)
  have hz : (⟪(u:H),A u⟫_ℂ).im = 0 := by
    rw [he] at hc
    have h := congrArg Complex.im hc
    rw [Complex.conj_im] at h
    linarith
  have hv := (Complex.abs_im_le_norm ⟪(u:H),shift A s u⟫_ℂ).trans
    (norm_inner_le_norm (u:H) (shift A s u))
  rw [shift_eq,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K] at hv
  change |(⟪(u:H),A u⟫_ℂ + s * ((‖(u:H)‖:ℂ)^2)).im| ≤ _ at hv
  rw [← Complex.ofReal_pow,Complex.add_im,hz,zero_add,Complex.mul_im,
    Complex.ofReal_im,mul_zero,zero_add,Complex.ofReal_re,abs_mul,hs,one_mul,
    abs_of_nonneg (sq_nonneg ‖(u:H)‖)] at hv
  rw [shift_eq]
  nlinarith [norm_nonneg (A u + s • (u:H))]

theorem inverse_I (ha : IsSelfAdjoint A) : ∃ R, InverseAt A (-Complex.I) R := by
  apply inverse_exists ha <;> apply lower_nonreal ha <;> simp

end LocalisationII.Separation
