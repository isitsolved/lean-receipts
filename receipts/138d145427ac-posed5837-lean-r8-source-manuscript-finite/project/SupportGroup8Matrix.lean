import LabelSupport
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Integer linear algebra for §7. A family of integral rows with trivial
common kernel has a nonsingular square submatrix. The adjugate then gives
a single annihilator in an arbitrary additive abelian group. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

theorem nonsingular_rows (R : (J → ℤ) → Prop)
    (h : ∀ d : J → ℤ, (∀ v, R v → columns d v = 0) → d = 0) :
    ∃ A : Matrix J J ℤ, A.det ≠ 0 ∧ ∀ i, R (A i) := by
  have fill (s : Finset J) : ∃ A : Matrix J J ℤ, A.det ≠ 0 ∧ ∀ i ∈ s, R (A i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨A,hA,hR⟩ := ih
      let d := fun j => A.adjugate j i
      have det (v : J → ℤ) : (A.updateRow i v).det = columns d v := by
        rw [Matrix.det_eq_sum_mul_adjugate_row _ i,columns_apply]
        simp only [Matrix.updateRow_self, d, Matrix.adjugate_apply,
          Matrix.updateRow_idem, zsmul_eq_mul, Int.cast_id]
      obtain ⟨v,hv,hn⟩ : ∃ v, R v ∧ columns d v ≠ 0 := by
        by_contra! hh
        have hd := h d hh
        apply hA
        rw [Matrix.det_eq_sum_mul_adjugate_row _ i]
        change (∑ j, A i j * d j) = 0
        simp [hd]
      refine ⟨A.updateRow i v,by rwa [det],?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rwa [Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne (show j ≠ i by rintro rfl; contradiction)]
        exact hR j hj
  obtain ⟨A,hA,hR⟩ := fill univ
  exact ⟨A,hA,fun i => hR i (mem_univ _)⟩

theorem det_kills {H : Type} [AddCommGroup H] (A : Matrix J J ℤ) (f : J → H)
    (h : ∀ i, columns f (A i) = 0) (j : J) : A.det • f j = 0 := by
  have he : A.det • (Pi.single j 1 : J → ℤ) = ∑ i, A.adjugate j i • A i := by
    ext k
    simpa [Matrix.mul_apply,Matrix.one_apply,Pi.single_apply,Finset.sum_apply,eq_comm]
      using (congrArg (fun M : Matrix J J ℤ => M j k) (Matrix.adjugate_mul A)).symm
  rw [← columns_one f j,← map_smul,he,map_sum]
  simp only [map_smul,h,smul_zero,sum_const_zero]

theorem det_entry_bound (A : Matrix J J ℤ) (b : ℕ) (h : ∀ i j, |A i j| ≤ b) :
    A.det.natAbs ≤ (Fintype.card J).factorial * b^(Fintype.card J) := by
  rw [← Int.ofNat_le,Int.natCast_natAbs,Matrix.det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm J, ∏ _i : J, (b:ℤ) := by
      apply sum_le_sum
      intro σ _
      have hu : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
      rw [abs_mul,Int.cast_id,hu,one_mul,abs_prod]
      exact prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => h _ _)
    _ = _ := by simp [Fintype.card_perm]

#print axioms nonsingular_rows
#print axioms det_kills
#print axioms det_entry_bound
end Trinomial.LabelSupport
