import Energy

noncomputable section
open Polynomial Finset
namespace Trinomial

lemma factor_symmetric {d : ℕ} (hd : 0 < d) {A B : ℤ[X]}
    (ha : A.Monic) (hb : B.Monic) (hb' : 1 ≤ B.natDegree)
    (hf : bin d = A*B) (hunit : A.coeff 0 = 1 ∨ A.coeff 0 = -1) :
    A = C (A.coeff 0) * A.reverse := by
  let a := A.coeff 0
  let Q := A.reverse * B
  let T := A - C a * A.reverse
  have ha1 : a = 1 ∨ a = -1 := hunit
  have hdega : A.natDegree ≤ 2*d := by
    have hD := (bin_monic hd).2
    rw [hf,natDegree_mul ha.ne_zero hb.ne_zero] at hD
    omega
  have hc : a * B.coeff 0 = -3 := by
    unfold a
    rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,← eval_mul,← hf]
    simp [bin]
  obtain ⟨hsq,hs,hc0⟩ := flip_data hd ha hb hf
  have hsmall (j : ℕ) (hj : 0 < j) (hjd : j ≤ d) :
      -1 ≤ a * Q.coeff j ∧ a * Q.coeff j ≤ 2 :=
    small_coeff (n := 2*d+1) ha1 hsq hs (hc0.symm ▸ hc : a * (A.reverse*B).coeff 0 = -3)
      hj (by omega)
  have hlo (j : ℕ) (hjd : j ≤ d) : T.coeff j = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j = 0
      · subst j
        unfold T
        rw [coeff_sub,coeff_C_mul,coeff_reverse,revAt_le (Nat.zero_le _),
          Nat.sub_zero,ha.coeff_natDegree,mul_one]
        exact sub_self _
      have hjp : 0 < j := by omega
      have he : (T * B).coeff j = T.coeff j * B.coeff 0 := by
        rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => T.coeff i * B.coeff k) j]
        rw [sum_eq_single j]
        · simp
        · intro i hi hne
          rw [mem_range] at hi
          rw [ih i (by omega) (by omega),zero_mul]
        · simp
      have ht : T * B = bin d - C a * Q := by
        unfold T Q
        rw [hf,sub_mul,mul_assoc]
      rw [ht,coeff_sub,coeff_C_mul] at he
      have hbd := hsmall j hjp hjd
      have hf' : (bin d).coeff j = 0 ∨ (bin d).coeff j = 1 := by
        rw [bin_coeff]
        split_ifs <;> omega
      have hb3 : B.coeff 0 = -3 ∨ B.coeff 0 = 3 := by
        rcases ha1 with h|h <;> rw [h] at hc <;> simp at hc <;> omega
      rcases hb3 with h|h <;> rw [h] at he <;> omega
  ext j
  by_cases hj : j ≤ d
  · exact sub_eq_zero.mp ((coeff_sub A (C a * A.reverse) j).symm.trans (hlo j hj))
  by_cases hj' : j ≤ A.natDegree
  · have hl := hlo (A.natDegree-j) (by omega)
    unfold T at hl
    rw [coeff_sub,coeff_C_mul,coeff_reverse,revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hj'] at hl
    rw [coeff_C_mul,coeff_reverse,revAt_le hj']
    change A.coeff j = a * _
    rcases ha1 with h|h <;> rw [h] at hl ⊢ <;> simp at hl ⊢ <;> omega
  · have hr : A.reverse.natDegree ≤ A.natDegree := by
      change (A.reflect A.natDegree).natDegree ≤ _
      simpa using (natDegree_reflect_le (N := A.natDegree) (p := A))
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (p := A) (by omega),
      coeff_eq_zero_of_natDegree_lt (p := A.reverse) (by omega),mul_zero]

#print axioms factor_symmetric
end Trinomial
