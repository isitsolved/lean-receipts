import Twice

/-!
A prime power constant term and a linear coefficient prime to p force
one factor in every integral factorization to have unit constant term.
-/
open Polynomial
noncomputable section
namespace Trinomial

private lemma constant_dvd {p h : ℕ} (hp : Nat.Prime p) {a : ℤ}
    (ha : a.natAbs ∣ p^h) (hu : ¬ (a = 1 ∨ a = -1)) : (p:ℤ) ∣ a := by
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp ha
  apply Int.natCast_dvd.mpr
  rw [hk]
  cases k with
  | zero => rw [pow_zero] at hk; omega
  | succ k => rw [pow_succ]; exact dvd_mul_left _ _

lemma unit_constant_of_product {p h : ℕ} (hp : Nat.Prime p) {A B : ℤ[X]}
    (hc : ((A*B).eval 0).natAbs = p^h) (hl : ¬ (p:ℤ) ∣ (A*B).derivative.eval 0) :
    (A.coeff 0 = 1 ∨ A.coeff 0 = -1) ∨ (B.coeff 0 = 1 ∨ B.coeff 0 = -1) := by
  rw [eval_mul,Int.natAbs_mul] at hc
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
  by_cases ha : A.eval 0 = 1 ∨ A.eval 0 = -1
  · exact Or.inl ha
  right
  by_contra hb
  have hpA := constant_dvd (h:=h) hp ⟨_,hc.symm⟩ ha
  have hpB := constant_dvd (h:=h) hp ⟨_,hc.symm.trans (mul_comm _ _)⟩ hb
  apply hl
  rw [derivative_mul,eval_add,eval_mul,eval_mul]
  exact dvd_add (dvd_mul_of_dvd_right hpB _) (dvd_mul_of_dvd_left hpA _)

/-- For positive h the two alternatives are mutually exclusive. -/
lemma unique_unit_constant {p h : ℕ} (hp : Nat.Prime p) (hh : 0 < h) {A B : ℤ[X]}
    (hc : ((A*B).eval 0).natAbs = p^h) (hl : ¬ (p:ℤ) ∣ (A*B).derivative.eval 0) :
    ((A.coeff 0 = 1 ∨ A.coeff 0 = -1) ∧ ¬ (B.coeff 0 = 1 ∨ B.coeff 0 = -1)) ∨
    ((B.coeff 0 = 1 ∨ B.coeff 0 = -1) ∧ ¬ (A.coeff 0 = 1 ∨ A.coeff 0 = -1)) := by
  have hx (ha : A.coeff 0 = 1 ∨ A.coeff 0 = -1) (hb : B.coeff 0 = 1 ∨ B.coeff 0 = -1) :
      False := by
    have hbig : 1 < p^h := hp.one_lt.trans_le (Nat.le_self_pow hh.ne' p)
    rw [eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero] at hc
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb] at hc <;> omega
  rcases unit_constant_of_product hp hc hl with ha|hb
  · exact Or.inl ⟨ha,hx ha⟩
  · exact Or.inr ⟨hb,fun ha => hx ha hb⟩

/-- The factor with constant term ±1 is put first. This holds for e = 0
as well, when the reducibility hypothesis is impossible. -/
theorem unit_factor_of_reducible (d e p h : ℕ) (hd : 0 < d) (hp : Nat.Prime p)
    (hh : 0 < h) (hn : ¬ Irreducible (X * (X^d+1)^e - C ((p:ℚ)^h) : ℚ[X])) :
    ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ 1 ≤ A.natDegree ∧ 1 ≤ B.natDegree ∧
      X * (X^d+1)^e - C ((p:ℤ)^h) = A*B ∧ (A.coeff 0 = 1 ∨ A.coeff 0 = -1) := by
  let F : ℤ[X] := X * (X^d+1)^e - C ((p:ℤ)^h)
  have hm : (X^d+1 : ℤ[X]).Monic := by
    simpa using (monic_X_pow_add_C (1:ℤ) (n:=d) hd.ne')
  have hdeg : 1 ≤ (X * (X^d+1)^e : ℤ[X]).natDegree := by
    rw [natDegree_mul X_ne_zero (hm.pow e).ne_zero,natDegree_X]
    omega
  have hF : F.Monic := by
    apply ((monic_X (R:=ℤ)).mul (hm.pow e)).sub_of_left
    apply lt_of_not_ge
    intro hge
    have := natDegree_le_natDegree hge
    rw [natDegree_C] at this
    omega
  have hFd : 1 ≤ F.natDegree := by unfold F; rwa [natDegree_sub_C]
  have hf : ¬ Irreducible (F.map (Int.castRingHom ℚ)) := by simpa [F] using hn
  obtain ⟨A,B,hA,hB,hAd,hBd,hAB⟩ :=
    exists_monic_int_factors_of_not_irreducible hF hFd hf
  have hc : ((A*B).eval 0).natAbs = p^h := by
    rw [← hAB]
    simp [F,Int.natAbs_pow]
  have hl : ¬ (p:ℤ) ∣ (A*B).derivative.eval 0 := by
    rw [← hAB]
    unfold F
    rw [derivative_sub,derivative_C,sub_zero,derivative_mul,derivative_X,one_mul]
    simp only [eval_add,eval_pow,eval_one,eval_X,zero_pow hd.ne',zero_add,one_pow,
      eval_mul,zero_mul,add_zero]
    exact fun he => hp.not_dvd_one (Int.ofNat_dvd.mp he)
  rcases unique_unit_constant hp hh hc hl with ⟨hu,_⟩|⟨hu,_⟩
  · exact ⟨A,B,hA,hB,hAd,hBd,hAB,hu⟩
  · exact ⟨B,A,hB,hA,hBd,hAd,hAB.trans (mul_comm A B),hu⟩

#print axioms unit_constant_of_product
#print axioms unique_unit_constant
#print axioms unit_factor_of_reducible
end Trinomial
