import OriginalFilter8

/-! Effective irreducibility consequences for odd primes. No finiteness
cutoff is needed. A counterexample requires a common factor exceeding one
and a reduced first exponent at least four. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication
variable {p m k : ℕ}

theorem irreducible_prime_m (hp : p.Prime) (hp3 : 3 ≤ p) (hm : m.Prime) (hk : 0 < k) :
    Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra h
  have hr : (p,m,k) ∈ counterexamples := ⟨hp,hp3,hm.pos,hk,h⟩
  have hkm := (small_constants hr).1
  have hg : m.gcd k = 1 := hm.coprime_iff_not_dvd.mpr
    (fun hd => hkm.not_ge (Nat.le_of_dvd hk hd))
  exact h (irreducible_gcd_prime_power hp hp3 hm.pos hk (a:=0) (by simpa using hg))

/-- The exponent of p can be any p-power, including p^0 = 1. -/
theorem irreducible_k_power (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m) (a : ℕ) :
    Irreducible (X*(X^2+1)^m+C ((p:ℚ)^(p^a)) : ℚ[X]) := by
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right m (p^a))
  exact irreducible_gcd_prime_power hp hp3 hm (pow_pos hp.pos a) hj

theorem eight_le_m (hr : (p,m,k) ∈ counterexamples) : 8 ≤ m := by
  have hd := (original_filter hr).1
  have hg := Nat.gcd_pos_of_pos_left k (show 0 < m from hr.2.2.1)
  have h2 := hd.trans_le (Nat.le_of_dvd hg (Nat.ordCompl_dvd (m.gcd k) p))
  have h4 := (Nat.le_div_iff_mul_le hg).mp (small_constants hr).2.2
  omega

theorem irreducible_m_le_seven (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m) (hu : m ≤ 7)
    (hk : 0 < k) : Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra h
  exact (show ¬ 8 ≤ m by omega) (eight_le_m (p:=p) (k:=k) ⟨hp,hp3,hm,hk,h⟩)

#print axioms irreducible_prime_m
#print axioms irreducible_k_power
#print axioms eight_le_m
#print axioms irreducible_m_le_seven
end Trinomial.FiniteApplication
