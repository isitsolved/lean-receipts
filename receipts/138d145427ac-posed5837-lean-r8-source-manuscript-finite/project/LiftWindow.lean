import CubeEdges
import RaiseLift

open Polynomial Finset
namespace Trinomial.Lifting

/-- The first possibly unequal coefficient behaves like a first derivative. -/
lemma first_power_coeff {i : ℕ} {A R : ℤ[X]} (e : ℕ)
    (h0 : A.coeff 0 = R.coeff 0) (hl : ∀ k < i, (A-R).coeff k = 0) :
    (A^e - R^e).coeff i = (A-R).coeff i * ((e:ℤ) * R.coeff 0 ^ (e-1)) := by
  rw [← geom_sum₂_mul A R e, mul_comm _ (A-R), Trinomial.Cubic.leading_conv _ hl]
  congr 1
  rw [coeff_zero_eq_eval_zero,eval_finsetSum]
  calc
    _ = ∑ _j ∈ range e, R.coeff 0 ^ (e-1) := by
      refine sum_congr rfl ?_
      intro j hj
      rw [mem_range] at hj
      rw [eval_mul,eval_pow,eval_pow,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
        h0,← pow_add,show j + (e-1-j) = e-1 by omega]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

private lemma peel_scalar {p e a : ℕ} [Fact p.Prime] {z r : ℤ}
    (he : p^a ∣ e) (he' : ¬p^(a+1) ∣ e) (hn : ¬(p:ℤ) ∣ r)
    (hd : (p:ℤ)^(a+1) ∣ z * ((e:ℤ)*r^(e-1))) : (p:ℤ) ∣ z := by
  have hp := (Fact.out : p.Prime)
  rw [← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_pow] at hd
  rw [Int.natCast_dvd] at hn ⊢
  obtain ⟨m,hm⟩ := he
  have hm' : ¬p ∣ m := by
    intro h
    apply he'
    rw [hm,pow_succ]
    exact mul_dvd_mul_left _ h
  have hf : p ∣ z.natAbs * (m * r.natAbs^(e-1)) := by
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a)
    rw [pow_succ] at hd
    rwa [mul_left_comm,← mul_assoc (p^a) m,← hm]
  rcases hp.dvd_mul.mp hf with h|h
  · exact h
  · exact False.elim (hn (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_left hm')))

/-- The truncated p-adic converse to the exponent lift for unit constant terms. -/
theorem lift_window {p e a d : ℕ} [Fact p.Prime] {W R : ℤ[X]}
    (he : p^a ∣ e) (he' : ¬ p^(a+1) ∣ e) (hc : W.coeff 0 = R.coeff 0)
    (hn : ¬(p:ℤ) ∣ R.coeff 0)
    (hl : ∀ i ≤ d, (p:ℤ)^(a+1) ∣ (W^e-R^e).coeff i) :
    ∀ i ≤ d, (p:ℤ) ∣ (W-R).coeff i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h0 : i = 0
    · rw [h0,coeff_sub,hc,sub_self]
      exact dvd_zero _
    let D := ∑ j ∈ range i, monomial j ((W-R).coeff j)
    have hd (j : ℕ) : D.coeff j = if j < i then (W-R).coeff j else 0 := by
      unfold D
      rw [finsetSum_coeff]
      simp only [coeff_monomial,sum_ite_eq',mem_range]
    let A := W-D
    have hwa : C (p:ℤ) ∣ W-A := by
      unfold A
      rw [sub_sub_cancel,C_dvd_iff_dvd_coeff]
      intro j
      rw [hd]
      split
      · exact ih j (by omega) (by omega)
      · exact dvd_zero _
    have hlow (k : ℕ) (hk : k < i) : (A-R).coeff k = 0 := by
      unfold A
      rw [coeff_sub, coeff_sub, hd, if_pos hk, coeff_sub, sub_sub_cancel, sub_self]
    have hconst : A.coeff 0 = R.coeff 0 := by
      rw [← sub_eq_zero, ← coeff_sub]
      exact hlow 0 (by omega)
    have heq : (A-R).coeff i = (W-R).coeff i := by
      unfold A
      rw [coeff_sub,coeff_sub,hd,if_neg (lt_irrefl i),sub_zero,coeff_sub]
    have hdiff := dvd_sub (hl i hi)
      ((C_dvd_iff_dvd_coeff _ _).mp (raise_lift he hwa) i)
    rw [← coeff_sub,sub_sub_sub_cancel_left,first_power_coeff e hconst hlow,heq] at hdiff
    exact peel_scalar he he' hn hdiff

#print axioms lift_window
end Trinomial.Lifting
