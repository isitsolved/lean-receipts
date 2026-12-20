import E19.PPTBound
import E19.Adversary

/-!
# The exact absolute PPT condition on two qutrits

Reducing the test vector to Schmidt coordinates changes Bob's matrix
by complex conjugation. The two original eigenvectors transform by a
common unitary, preserving all hypotheses of the diagonal test.
-/
noncomputable section
namespace E19.Test
open Matrix Frames Factors RankOne
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

private theorem change_basis (X : Joint Three Three) (A B : Mat Three) :
    pt ((A ⊗ₖ B)ᴴ * X * (A ⊗ₖ B)) =
    (A ⊗ₖ Bᴴᵀ)ᴴ * pt X * (A ⊗ₖ Bᴴᵀ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [pt,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Matrix.transpose_apply,kroneckerMap_apply,star_mul,star_star,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring

theorem covariance (X : Joint Three Three) (U V : Mat Three) :
    pt ((U ⊗ₖ Vᴴ) * X * (U ⊗ₖ Vᴴ)ᴴ) =
      (U ⊗ₖ Vᵀ) * pt X * (U ⊗ₖ Vᵀ)ᴴ := by
  have h : Vᴴᵀᴴ = Vᵀ := by
    ext i j
    simp only [conjTranspose_apply, transpose_apply, star_star]
  have e : Vᵀᴴ = Vᴴᵀ := rfl
  simpa only [conjTranspose_kronecker, conjTranspose_conjTranspose, h, e] using
    change_basis X Uᴴ V

theorem transport_test (M : Mat Sites) {W : Mat Sites} (h : W ∈ unitaryGroup Sites ℂ)
    (z : Sites → ℂ) :
    star (W *ᵥ z) ⬝ᵥ ((W*M*Wᴴ) *ᵥ (W *ᵥ z)) = star z ⬝ᵥ (M *ᵥ z) := by
  rw [mulVec_mulVec, Matrix.mul_assoc (W*M), left h, Matrix.mul_one,
    ← mulVec_mulVec, dot_unitary h]

theorem ppt_identity {x y : Sites → ℂ} (h : OrthoPair x y) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hr : s^2+t^2 ≤ 4) : (pt (1 + spikes x y s t)).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · have hh : (1 + spikes x y s t)ᴴ = 1 + spikes x y s t := by
      simp [spikes]
    exact congrArg pt hh
  intro z
  obtain ⟨U,V,d,hu,hv,hd,he⟩ := svd (shape z)
  have hket : (U ⊗ₖ Vᵀ) *ᵥ z = ket d := by
    simpa only [flat_action, flat_shape, ket] using congrArg flat he
  have hW : U ⊗ₖ Vᴴ ∈ unitaryGroup Sites ℂ := by
    simpa only [transpose_transpose] using
      local_unitary hu (Matrix.transpose_mem_unitaryGroup_iff.mpr (adj hv))
  rw [← transport_test _ (local_unitary hu hv) z, hket, ← covariance,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, right hW, spikes_action]
  exact diagonal_nonneg (h.map hW) hs ht hr hd

end E19.Test

namespace E19
open Matrix
open scoped ComplexOrder
variable {x y : Sites → ℂ} {s t : ℝ}

/-- The exact absolute PPT criterion for this spectrum, including both endpoints. -/
theorem appt_iff (h : OrthoPair x y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    APPT (state x y s t) ↔ s^2+t^2 ≤ 4 := by
  refine ⟨Test.appt_radius h hs ht, fun hr U => ?_⟩
  rw [state_action _ _ _ _ U.property, state, Test.pt_smul]
  exact (Test.ppt_identity (h.map U.property) hs ht hr).smul (by positivity)

end E19
