import LocalBlock8Coprime

/-! Descent of the residue factors to the full block size. The derivative
is taken *after* contracting by e, so this argument allows p to divide e. -/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {p e h a i x y : ℕ} [hp : Fact p.Prime]
  {U V H : (ZMod p)[X]} {A B : ℤ[X]}

lemma expanded_derivative_zero (he : 0 < e)
    (hc : IsCoprime (expand (ZMod p) e U) (expand (ZMod p) e V))
    (hprod : derivative (U*V) = 0) : derivative U = 0 := by
  rw [derivative_mul] at hprod
  have hd : expand (ZMod p) e U ∣ expand (ZMod p) e (derivative U) := by
    apply hc.dvd_of_dvd_mul_right
    rw [← map_mul, eq_neg_of_add_eq_zero_left hprod, map_neg, map_mul]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  by_contra hn
  have hne : expand (ZMod p) e (derivative U) ≠ 0 := by
    intro hz
    exact hn (expand_injective he (by rwa [map_zero]))
  have hle := natDegree_le_of_dvd hd hne
  rw [natDegree_expand, natDegree_expand] at hle
  have hu : U.natDegree ≠ 0 := by
    intro hu
    have hconst := eq_C_of_natDegree_eq_zero hu
    exact hn (by rw [hconst, derivative_C])
  exact (Nat.mul_lt_mul_of_pos_right (natDegree_derivative_lt hu) he).not_ge hle

lemma expanded_factors (he : 0 < e)
    (hc : IsCoprime (expand (ZMod p) e U) (expand (ZMod p) e V))
    (hprod : U*V = expand (ZMod p) (p^a) H) :
    ∃ P Q : (ZMod p)[X],
      expand (ZMod p) e U = expand (ZMod p) (e*p^a) P ∧
      expand (ZMod p) e V = expand (ZMod p) (e*p^a) Q := by
  induction a generalizing e U V with
  | zero => exact ⟨U,V,by simp⟩
  | succ a ih =>
    rw [pow_succ', expand_mul] at hprod
    have hzero : derivative (U*V) = 0 := by
      rw [hprod, derivative_expand, CharP.cast_eq_zero ((ZMod p)[X]) p, zero_mul, mul_zero]
    have hu := expand_contract p (expanded_derivative_zero he hc hzero) hp.out.ne_zero
    have hv := expand_contract p
      (expanded_derivative_zero he hc.symm (by rw [mul_comm]; exact hzero)) hp.out.ne_zero
    have hprod' : contract p U * contract p V = expand (ZMod p) (p^a) H := by
      apply expand_injective hp.out.pos
      rw [map_mul, hu, hv, hprod]
    have hc' : IsCoprime (expand (ZMod p) (e*p) (contract p U))
        (expand (ZMod p) (e*p) (contract p V)) := by
      rwa [expand_mul, expand_mul, hu, hv]
    obtain ⟨P,Q,hP,hQ⟩ := ih (Nat.mul_pos he hp.out.pos) hc' hprod'
    rw [expand_mul e p,hu] at hP
    rw [expand_mul e p,hv] at hQ
    rw [pow_succ', ← Nat.mul_assoc]
    exact ⟨P,Q,hP,hQ⟩

lemma larger_support {d L : ℕ} {s : ℤ} (he : 0 < e) (hcop : e.Coprime h)
    (hd : d = L*p^a)
    (hc : IsCoprime (form p e h (e*x) A) (form p e h (e*y) B))
    (hf : form p e h (e*x) A * form p e h (e*y) B = -X^(e*d) - C (s:ZMod p)) :
    ∃ P Q : (ZMod p)[X],
      form p e h (e*x) A = expand (ZMod p) (e*p^a) P ∧
      form p e h (e*y) B = expand (ZMod p) (e*p^a) Q := by
  let U := contract e (form p e h (e*x) A)
  let V := contract e (form p e h (e*y) B)
  have hu : expand (ZMod p) e U = form p e h (e*x) A := expand_contract_form he hcop
  have hv : expand (ZMod p) e V = form p e h (e*y) B := expand_contract_form he hcop
  have hprod : U*V = expand (ZMod p) (p^a) (-X^L - C (s:ZMod p)) := by
    apply expand_injective he
    rw [map_mul, hu, hv, hf, map_sub, map_neg, map_pow, expand_X, expand_C,
      map_sub, map_neg, map_pow, map_pow, expand_X, expand_C, ← pow_mul, ← pow_mul,
      hd, mul_comm L]
  rw [← hu, ← hv] at hc ⊢
  exact expanded_factors he hc hprod


lemma supported_of_expanded {E : ℕ} (he : 0 < E) (hf : U = expand (ZMod p) E V) :
    ∀ i, U.coeff i ≠ 0 → E ∣ i := by
  intro i hn
  rw [hf, coeff_expand he] at hn
  by_contra hd
  exact hn (if_neg hd)

/-- Recover block-count divisibility and support from coprime initial forms. -/
lemma supported_counts {d u v L : ℕ} {s : ℤ}
    (he : 0 < e) (hcop : e.Coprime h) (hd : d=L*p^a) (huv : d=u+v)
    (hA : A.Monic) (hdeg : A.natDegree=e*u)
    (hc : IsCoprime (form p e h (e*(h*u)) A) (form p e h (e*(h*v)) B))
    (hf : form p e h (e*(h*u)) A * form p e h (e*(h*v)) B = -X^(e*d) - C (s:ZMod p)) :
    p^a ∣ u ∧ p^a ∣ v ∧
    (∀ i, (form p e h (e*(h*u)) A).coeff i ≠ 0 → e*p^a ∣ i) ∧
    (∀ i, (form p e h (e*(h*v)) B).coeff i ≠ 0 → e*p^a ∣ i) := by
  obtain ⟨P,Q,hP,hQ⟩ := larger_support he hcop hd hc hf
  have he' := Nat.mul_pos he (pow_pos hp.out.pos a)
  have hsa := supported_of_expanded he' hP
  have hsb := supported_of_expanded he' hQ
  have htop : (form p e h (e*(h*u)) A).coeff (e*u) ≠ 0 := by
    have hc' := hA.coeff_natDegree
    rw [hdeg] at hc'
    rw [coeff_form,hc']
    exact part_ne_iff.mpr ⟨one_ne_zero, by rw [wt, padicValInt.one]; ring⟩
  have hru : p^a ∣ u := Nat.dvd_of_mul_dvd_mul_left he (hsa _ htop)
  have hrd : p^a ∣ u+v := by rw [← huv, hd]; exact dvd_mul_left _ _
  exact ⟨hru, (Nat.dvd_add_right hru).mp hrd, hsa, hsb⟩

#print axioms supported_counts
end Trinomial.LocalBlock8
