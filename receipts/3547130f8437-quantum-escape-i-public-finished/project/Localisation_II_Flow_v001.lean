import Localisation_II_DynamicsChecks_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

/-! The actual group on an arbitrary complex Hilbert space. -/

def U (A : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  NormedSpace.exp (t • ((-Complex.I) • A))

theorem U_eq (A : H →L[ℂ] H) (t : ℝ) :
    U A t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) := by
  rw [U, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]
  rfl

theorem U_zero (A : H →L[ℂ] H) (z : H) : U A 0 z = z := by
  simp [U, NormedSpace.exp_zero]

theorem U_add (A : H →L[ℂ] H) (s t : ℝ) (z : H) :
    U A (s+t) z = U A s (U A t z) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  unfold U
  rw [add_smul, NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)]
  rfl

theorem U_unitary (h : IsSelfAdjoint A) (t : ℝ) : U A t ∈ unitary (H →L[ℂ] H) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  rw [U_eq]
  have hc : -Complex.I * (t:ℂ) ∈ skewAdjoint ℂ := by
    change conj (-Complex.I * (t:ℂ)) = -(-Complex.I * (t:ℂ))
    simp
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (h.smul_mem_skewAdjoint hc)

theorem U_norm (h : IsSelfAdjoint A) (t : ℝ) (z : H) : ‖U A t z‖ = ‖z‖ :=
  Unitary.norm_map ⟨U A t, U_unitary h t⟩ z

theorem U_inner (h : IsSelfAdjoint A) (t : ℝ) (z w : H) :
    ⟪U A t z, U A t w⟫_ℂ = ⟪z,w⟫_ℂ :=
  (show H →ₗᵢ[ℂ] H from ⟨(U A t).toLinearMap, U_norm h t⟩).inner_map_map z w

theorem U_move (h : IsSelfAdjoint A) (t : ℝ) (z w : H) :
    ⟪U A t z, w⟫_ℂ = ⟪z,U A (-t) w⟫_ℂ := by
  simpa only [← U_add, add_neg_cancel, U_zero] using U_inner h t z (U A (-t) w)

theorem U_deriv (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (U A) (((-Complex.I) • A) * U A t) t :=
  hasDerivAt_exp_smul_const' _ _

@[fun_prop] theorem U_cont (A : H →L[ℂ] H) : Continuous (U A) :=
  continuous_iff_continuousAt.mpr fun t => (U_deriv A t).continuousAt

omit [CompleteSpace H] in
theorem apply_deriv {f : ℝ → H →L[ℂ] H} {f' : H →L[ℂ] H} {g : ℝ → H} {g' : H} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s (g s)) (f' (g t) + f t g') t :=
  ((ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg

theorem U_vec (A : H →L[ℂ] H) (z : H) (t : ℝ) :
    HasDerivAt (fun s => U A s z) ((-Complex.I) • A (U A t z)) t := by
  have d := apply_deriv (U_deriv A t) (hasDerivAt_const t z)
  rw [map_zero, add_zero] at d
  exact d

theorem U_back (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s => U A (-s)) (U A (-t) * (Complex.I • A)) t := by
  have d := (hasDerivAt_exp_smul_const ((-Complex.I) • A) (-t)).scomp t (hasDerivAt_id' t).neg
  simpa only [Function.comp_def, U, neg_smul, one_smul, mul_neg, neg_neg] using d
end LocalisationII.Scatter
