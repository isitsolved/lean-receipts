import CubeEdges

/-! A coefficient constraint for every monic factorization with a unit constant. -/
noncomputable section
open Polynomial Finset
namespace Trinomial
open Cubic

set_option maxHeartbeats 1200000

/-- The first changed coefficient after reversing one factor.
The energy S omits the constant coefficient of the product. -/
theorem first_energy {A B F : ℤ[X]} {n : ℕ} {q S : ℤ}
    (ha : A.Monic) (hb : B.Monic) (hf : F = A*B)
    (hd : F.natDegree = n) (hc : F.coeff 0 = -q)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (hs : ∑ i ∈ range (n+1), F.coeff i ^ 2 = S + q^2)
    (hne : diff A ≠ 0) :
    ∃ j, 0 < j ∧ j ≤ n ∧ (∀ i < j, (diff A).coeff i = 0) ∧
      (diff A).coeff j ≠ 0 ∧ (F.coeff j - q * (diff A).coeff j)^2 ≤ S := by
  have hd' : A.natDegree + B.natDegree = n := by
    rw [← natDegree_mul ha.ne_zero hb.ne_zero,← hf,hd]
  have cp : A.coeff 0 * B.coeff 0 = -q := by rw [← coeff_mul_zero,← hf,hc]
  have sg : A.coeff 0 * A.coeff 0 = 1 := by rcases hu with e|e <;> simp [e]
  have ss : C (A.coeff 0)*C (A.coeff 0) = (1 : ℤ[X]) := by rw [← C_mul,sg,C_1]
  have hr : A.reverse.natDegree ≤ A.natDegree := by
    change (A.reflect A.natDegree).natDegree ≤ _
    simpa using (natDegree_reflect_le (N := A.natDegree) (p := A))
  have cc : Cubic.flip A B * (Cubic.flip A B).reflect n = F * F.reflect n := by
    rw [hf,← hd',Cubic.flip,reflect_C_mul,reflect_mul A.reverse B hr le_rfl,
      reflect_mul A B le_rfl le_rfl]
    unfold reverse
    rw [refl_twice]
    linear_combination A * B * reflect A.natDegree A * reflect B.natDegree B * ss
  have h0 : (Cubic.flip A B).coeff 0 = -q := by
    rw [Cubic.flip,coeff_C_mul,coeff_mul_zero,coeff_reverse,revAt_le (Nat.zero_le _),
      Nat.sub_zero,ha.coeff_natDegree,one_mul,cp]
  have pos : ∑ i ∈ (range (n+1)).erase 0, (Cubic.flip A B).coeff i ^ 2 = S := by
    have e := sum_erase_add (range (n+1)) (fun i => (Cubic.flip A B).coeff i ^ 2)
      (mem_range.mpr (by omega : 0 < n+1))
    rw [h0,neg_sq,← refl_sq,cc,refl_sq,hs] at e
    exact add_right_cancel e
  have hex : ∃ i, (diff A).coeff i ≠ 0 := by
    by_contra! hh
    apply hne
    ext i
    simp [hh]
  let j := Nat.find hex
  have hj : (diff A).coeff j ≠ 0 := Nat.find_spec hex
  have hl (i : ℕ) (hi : i < j) : (diff A).coeff i = 0 := not_not.mp (Nat.find_min hex hi)
  have hja : j ≤ A.natDegree := by
    by_contra! hg
    apply hj
    rw [diff,coeff_sub,coeff_C_mul,coeff_eq_zero_of_natDegree_lt hg,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hg),mul_zero,sub_zero]
  have hjp : 0 < j := by
    by_contra! hz
    apply hj
    rw [show j=0 by omega,diff,coeff_sub,coeff_C_mul,coeff_reverse,
      revAt_le (Nat.zero_le _),Nat.sub_zero,ha.coeff_natDegree,sg,sub_self]
  refine ⟨j,hjp,by omega,hl,hj,?_⟩
  have hsub : Cubic.flip A B - F = C (A.coeff 0) * (diff A * B) := by
    rw [hf,Cubic.flip,diff]
    linear_combination A*B*ss
  have he : (Cubic.flip A B).coeff j = F.coeff j - q * (diff A).coeff j := by
    have e := congrArg (fun P : ℤ[X] => P.coeff j) hsub
    simp only [coeff_sub,coeff_C_mul,leading_conv B hl] at e
    linear_combination e + (diff A).coeff j * cp
  have hjm : j ∈ (range (n+1)).erase 0 := mem_erase.mpr ⟨hjp.ne',mem_range.mpr (by omega)⟩
  have e := single_le_sum (f:= fun i => (Cubic.flip A B).coeff i ^ 2)
    (fun i _ => sq_nonneg _) hjm
  rwa [pos,he] at e

#print axioms first_energy
end Trinomial
