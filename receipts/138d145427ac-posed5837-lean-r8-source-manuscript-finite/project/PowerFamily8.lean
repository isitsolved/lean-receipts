import FinitenessTrinomials8

/-!
Consequences for X (X^d + 1)^m + p^k. Finiteness is joint in d as well:
the map (d,m,k) ↦ (dm,dk) has finite fibres here since m is positive.
-/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication

lemma power_reduction (p d m k : ℕ) (hp : 0 < p) (hd : 0 < d) :
    Irreducible (X*(X^d+1)^m+C ((p:ℚ)^k) : ℚ[X]) ↔
    Irreducible (X^(d*m+1)-X^(d*m)-C ((((-1:ℤ)^d:ℤ):ℚ)*(p:ℚ)^(d*k)) : ℚ[X]) := by
  have he : (-(p:ℚ)^k)^d = (((-1:ℤ)^d:ℤ):ℚ)*(p:ℚ)^(d*k) := by
    rw [← neg_one_mul ((p:ℚ)^k),mul_pow,← pow_mul,Nat.mul_comm k d]
    simp
  simpa only [he,map_neg,sub_neg_eq_add] using
    (Trinomial.reduction d hd.ne' m (-(p:ℚ)^k) (neg_ne_zero.mpr
      (pow_ne_zero _ (by exact_mod_cast hp.ne'))))

theorem power_family_finite :
    {x : ℕ × ℕ × ℕ × ℕ | let (p,d,m,k) := x
      Nat.Prime p ∧ 0 < d ∧ 0 < m ∧ 0 < k ∧ ¬ exceptional p ((-1)^d) (d*m) (d*k) ∧
      ¬ Irreducible (X*(X^d+1)^m+C ((p:ℚ)^k) : ℚ[X])}.Finite := by
  obtain ⟨B,hB⟩ := exists_degreeBound remaining_finite
  let restore : ℕ × (ℕ × ℤ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ :=
    fun ⟨d,p,_,N,j⟩ => (p,d,N/d,j/d)
  apply (((Set.finite_Iic B).prod remaining_finite).image restore).subset
  rintro ⟨p,d,m,k⟩ ⟨hp,hd,hm,hk,hne,hred⟩
  have ht : (p,(-1)^d,d*m,d*k) ∈ remaining :=
    ⟨hp,neg_one_pow_eq_or ℤ d,Nat.mul_pos hd hm,Nat.mul_pos hd hk,hne,
      mt (power_reduction p d m k hp.pos hd).mpr hred⟩
  have hdB : d ≤ B := (Nat.le_mul_of_pos_right d hm).trans (hB _ _ _ _ ht)
  exact ⟨(d,p,(-1)^d,d*m,d*k),⟨hdB,ht⟩,by simp [restore,Nat.mul_div_cancel_left _ hd]⟩

theorem power_family_classified :
    ∃ n₀ : ℕ, ∀ p d m k : ℕ, n₀ < d*m → p.Prime → 0 < d → 0 < k →
      (¬ Irreducible (X*(X^d+1)^m+C ((p:ℚ)^k) : ℚ[X]) ↔
        exceptional p ((-1)^d) (d*m) (d*k)) := by
  obtain ⟨B,h⟩ := eventually_classified
  refine ⟨B,?_⟩
  intro p d m k hn hp hd hk
  rw [power_reduction p d m k hp.pos hd]
  exact h p _ _ _ hn hp (neg_one_pow_eq_or ℤ d) (Nat.mul_pos hd hk)

theorem even_family_finite :
    {x : ℕ × ℕ × ℕ × ℕ | let (p,d,m,k) := x
      Nat.Prime p ∧ 3 ≤ p ∧ 0 < d ∧ 0 < m ∧ 0 < k ∧
      ¬ Irreducible (X*(X^(2*d)+1)^m+C ((p:ℚ)^k) : ℚ[X])}.Finite := by
  apply (power_family_finite.image (fun x => (x.1,x.2.1/2,x.2.2))).subset
  rintro ⟨p,d,m,k⟩ ⟨hp,hp3,hd,hm,hk,hred⟩
  refine ⟨(p,2*d,m,k),⟨hp,by omega,hm,hk,?_,hred⟩,by simp⟩
  rw [(even_two_mul d).neg_one_pow,mul_assoc,mul_assoc]
  exact no_exception hp3 (d*m) (d*k)

#print axioms power_reduction
#print axioms power_family_finite
#print axioms power_family_classified
#print axioms even_family_finite
end Trinomial.FiniteApplication
