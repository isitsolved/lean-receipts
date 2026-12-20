import Mathlib.Analysis.Matrix.Spectrum

/-! The matrix spectral theorem, stated in the coordinate convention
of the orbital contractions. The frame contains conjugated columns. -/
namespace B26
open Finset Matrix
open scoped ComplexConjugate
noncomputable section

theorem diagonalize {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : ι → ι → ℂ) (h : ∀ i j, conj (A j i) = A i j) :
    ∃ e : ι → ι → ℂ,
      (∀ i, ∑ j, ‖e i j‖^2 = 1) ∧
      (∀ j k, ∑ i, e i j * conj (e i k) = if j = k then 1 else 0) ∧
      ∀ i j, i ≠ j → ∑ a, ∑ b, e i a * (conj (e j b) * A a b) = 0 := by
  let H : Matrix ι ι ℂ := Matrix.of A
  have hh : H.IsHermitian := by
    apply Matrix.ext
    exact h
  let V := hh.eigenvectorUnitary
  let E : Matrix ι ι ℂ := V
  have vl : Eᴴ * E = 1 := V.property.1
  have vr : E * Eᴴ = 1 := V.property.2
  refine ⟨fun i j => conj (E j i),?_,?_,?_⟩
  · intro i
    have eq := congrArg (fun B : Matrix ι ι ℂ => B i i) vl
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
      Complex.conj_mul',Matrix.one_apply_eq] at eq
    simp only [Complex.norm_conj]
    exact_mod_cast eq
  · intro j k
    have eq := congrArg (fun B : Matrix ι ι ℂ => B k j) vr
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply] at eq
    simp only [starRingEnd_self_apply]
    simpa only [mul_comm,eq_comm] using eq
  · intro i j hij
    have diag : Eᴴ * (H * E) = Matrix.diagonal (fun k => (hh.eigenvalues k : ℂ)) := by
      have e := hh.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply,Matrix.mul_assoc] at e
      exact e
    have eq := congrArg (fun B : Matrix ι ι ℂ => B i j) diag
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
      Matrix.diagonal_apply_ne _ hij,mul_sum] at eq
    simp only [starRingEnd_self_apply]
    refine Eq.trans (sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))) eq
    change conj (E a i) * (E b j * A a b) = conj (E a i) * (A a b * E b j)
    rw [mul_comm (E b j)]

end
end B26
