import E19.Factors

/-!
# Local unitary covariance

We flatten the two coefficient indices in Alice, Bob order. Right
multiplication of a coefficient matrix by V acts by Vᵀ on Bob.
-/
noncomputable section
namespace E19.Factors
open Matrix Frames Pencil
open scoped ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem flat_action (U V A : Mat n) :
    flat (U*A*V) = (U ⊗ₖ Vᵀ) *ᵥ flat A := by
  funext ⟨i,j⟩
  simp only [flat, Matrix.mul_apply, Finset.sum_mul, mulVec, dotProduct,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq n] in
theorem joint_action (U V A B : Mat n) :
    joint (U*A*V) (U*B*V) = (U ⊗ₖ Vᵀ) * joint A B * (U ⊗ₖ Vᵀ)ᴴ := by
  rw [joint_outer, joint_outer, Matrix.mul_add, Matrix.add_mul, map_outer,
    map_outer, flat_action, flat_action]

theorem local_unitary {U V : Mat n} (hu : U ∈ unitaryGroup n ℂ)
    (hv : V ∈ unitaryGroup n ℂ) : U ⊗ₖ Vᵀ ∈ unitaryGroup (n × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, left hu,
    left (Matrix.transpose_mem_unitaryGroup_iff.mpr hv), one_kronecker_one]

theorem undo {X : Joint n n} {U V : Mat n} {c : ℝ}
    (hu : U ∈ unitaryGroup n ℂ) (hv : V ∈ unitaryGroup n ℂ)
    (hs : Separable (c • (1 : Joint n n) + (U ⊗ₖ Vᵀ) * X * (U ⊗ₖ Vᵀ)ᴴ)) :
    Separable (c • (1 : Joint n n) + X) := by
  have h := hs.map Uᴴ (Vᵀ)ᴴ
  let W := U ⊗ₖ Vᵀ
  have hw : Wᴴ * W = 1 := left (local_unitary hu hv)
  rw [← conjTranspose_kronecker, conjTranspose_conjTranspose] at h
  change Separable (Wᴴ * (c • 1 + W * X * Wᴴ) * W) at h
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    hw, ← Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Wᴴ, hw, Matrix.one_mul,
    Matrix.mul_assoc, hw, Matrix.mul_one] at h
  exact h

omit [DecidableEq n] in
theorem row_zero {A : Mat n} {i : n} (h : A i = 0) (V : Mat n) : (A*V) i = 0 := by
  funext j
  simp [Matrix.mul_apply, h]

theorem null_frame (A : Mat n) (x : n → ℂ) (i : n) (hx : x ≠ 0) (hz : x ᵥ* A = 0) :
    ∃ U : Mat n, U ∈ unitaryGroup n ℂ ∧ (U*A) i = 0 := by
  obtain ⟨U,a,hU,_,h⟩ := row_frame x i
  have ha : (a : ℂ) ≠ 0 := by
    intro e
    apply hx
    funext j
    simp [h j, e]
  refine ⟨U, hU, ?_⟩
  funext j
  have hj := congrFun hz j
  simp only [vecMul, dotProduct, h, mul_assoc, ← Finset.mul_sum, Pi.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_left ha

theorem align_row (A : Mat n) (i : n) :
    ∃ (V : Mat n) (a : ℝ), V ∈ unitaryGroup n ℂ ∧ 0 ≤ a ∧
      (A*V) i = a • basisVec i := by
  obtain ⟨W,a,hW,ha,h⟩ := row_frame (A i) i
  refine ⟨Wᴴ, a, adj hW, ha, ?_⟩
  funext j
  have he := congrArg (fun M : Mat n => M i j) (right hW)
  simp only [Matrix.mul_apply] at he
  simp only [Matrix.mul_apply, h, mul_assoc, ← Finset.mul_sum, he]
  by_cases e : i = j
  · subst j
    simp [basisVec, Complex.real_smul]
  · simp [e, Ne.symm e, basisVec]

end E19.Factors
