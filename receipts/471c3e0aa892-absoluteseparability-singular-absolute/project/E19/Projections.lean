import E19.Universal

/-!
# The theorem for arbitrary rank-one orthogonal projectors

No spectral decomposition or eigenvector witnesses are inputs to
`projector_density`. They are obtained here from Hermitian idempotence,
rank one, and the zero product.
-/
noncomputable section
namespace E19
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {n : Type} [Fintype n]

theorem outer_apply_vec (x y z : n → ℂ) : outer x y *ᵥ z = (star y ⬝ᵥ z) • x := by
  funext i
  simp only [mulVec, dotProduct, outer_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    Complex.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem orthogonal_of_mul_zero {x y : n → ℂ} (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) (h : outer x x * outer y y = 0) : star x ⬝ᵥ y = 0 := by
  have he := congrArg (fun A : Mat n => A *ᵥ y) h
  simp only [← mulVec_mulVec, outer_apply_vec, hy, one_smul, zero_mulVec,
    smul_eq_zero] at he
  exact he.resolve_right (by intro e; rw [e] at hx; simp at hx)

variable [DecidableEq n]

/-- Standard finite-dimensional rank-one orthogonal projection. -/
structure OneProjection (P : Mat n) : Prop where
  hermitian : P.IsHermitian
  idempotent : P*P = P
  rank : P.rank = 1

theorem basis_dot (i j : n) : star (basisVec i) ⬝ᵥ basisVec j = if i = j then 1 else 0 := by
  simp [basisVec, dotProduct, Pi.single_apply, eq_comm]

theorem OneProjection.vector {P : Mat n} (h : OneProjection P) :
    ∃ x : n → ℂ, star x ⬝ᵥ x = 1 ∧ P = outer x x := by
  classical
  have H := h.hermitian
  have hr := h.rank
  rw [H.rank_eq_card_non_zero_eigs] at hr
  obtain ⟨⟨i,hi⟩,hu⟩ := Fintype.card_eq_one_iff.mp hr
  obtain ⟨V,hV,he⟩ := diagonalize H
  let D := diagonal fun i => (H.eigenvalues i : ℂ)
  have he' : Vᴴ*P*V = D := he
  have hd : D*D = D := by
    rw [← he']
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, right hV, Matrix.one_mul,
      ← Matrix.mul_assoc P P, h.idempotent]
  have hone : (H.eigenvalues i : ℂ) = 1 := by
    have e := congrArg (fun M : Mat n => M i i) hd
    simp only [D, diagonal_mul_diagonal, diagonal_apply_eq] at e
    exact mul_left_cancel₀ (show (H.eigenvalues i : ℂ) ≠ 0 by exact_mod_cast hi)
      (e.trans (mul_one _).symm)
  have heq : D = atom i i := by
    ext a b
    by_cases ha : a = i
    · subst a
      by_cases hb : i = b
      · subst b
        simpa [D, atom] using hone
      · simp [D, atom, hb]
    · have hz : H.eigenvalues a = 0 := by
        by_contra hn
        exact ha (congrArg Subtype.val (hu ⟨a,hn⟩))
      by_cases hb : a = b
      · subst b
        simp [D, atom, Ne.symm ha, hz]
      · simp [D, atom, Ne.symm ha, hb]
  refine ⟨V *ᵥ basisVec i, by rw [dot_unitary hV, basis_dot, if_pos rfl], ?_⟩
  rw [← map_atom, ← heq, ← he', ← Matrix.mul_assoc, ← Matrix.mul_assoc, right hV,
    Matrix.one_mul, Matrix.mul_assoc, right hV, Matrix.mul_one]

theorem projection_pair {P Q : Mat n} (hp : OneProjection P) (hq : OneProjection Q)
    (h : P * Q = 0) :
    ∃ x y : n → ℂ, OrthoPair x y ∧ P = outer x x ∧ Q = outer y y := by
  obtain ⟨x,hx,rfl⟩ := hp.vector
  obtain ⟨y,hy,rfl⟩ := hq.vector
  exact ⟨x,y,⟨hx,hy,orthogonal_of_mul_zero hx hy h⟩,rfl,rfl⟩

theorem projector_density {P Q : Joint Three Three} (hp : OneProjection P)
    (hq : OneProjection Q) (h : P * Q = 0) {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s)
    (hcert : threshold s t ≤ 2) :
    let ρ := (9+s+t)⁻¹ • ((1 : Joint Three Three) + s • P + t • Q)
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ ASep ρ ∧ APPT ρ := by
  obtain ⟨x,y,hxy,rfl,rfl⟩ := projection_pair hp hq h
  simpa only [state, spikes, add_assoc] using certified_density hxy ht hst hcert

end E19
