import PrimePowerRadius

noncomputable section
open Polynomial
namespace Trinomial

theorem radius_trinomial (d e p h : ℕ) (hd : 0 < d) (hp : Nat.Prime p)
    (hh : 0 < h) (he : 3 ≤ e) (hc : Nat.Coprime e h)
    (hq : energyRadius e + 1 < p^h) :
    Irreducible (X^(d*e+1)-X^(d*e)-C ((p:ℚ)^(d*h)) : ℚ[X]) := by
  have t := (reduction d hd.ne' e ((p:ℚ)^h)
    (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mp (irreducible_radius hd hp hh he hc hq)
  rwa [← pow_mul,mul_comm h d] at t

theorem radius_even (a g e p h : ℕ) (ha : 0 < a) (hg : 0 < g) (hp : Nat.Prime p)
    (hh : 0 < h) (he : 3 ≤ e) (hc : Nat.Coprime e h)
    (hq : energyRadius e + 1 < p^h) :
    Irreducible (X * (X^(2*a)+1)^(g*e) + C ((p:ℚ)^(g*h)) : ℚ[X]) := by
  rw [FiniteApplication.even_reduction p a (g*e) (g*h) hp.pos ha]
  simpa only [mul_assoc] using radius_trinomial (2*a*g) e p h (by positivity) hp hh he hc hq

/-- Any odd prime, arbitrary positive exponents, and any even inner exponent. -/
theorem posed5837_even (a p m k : ℕ) (ha : 0 < a) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hm : 0 < m) (hk : 0 < k)
    (test : m / Nat.gcd m k ≤ 3 ∨ energyRadius (m / Nat.gcd m k) + 1 < p^(k / Nat.gcd m k)) :
    Irreducible (X * (X^(2*a)+1)^m + C ((p:ℚ)^k) : ℚ[X]) := by
  by_cases he : m / Nat.gcd m k ≤ 3
  · exact FiniteApplication.irreducible_even_small hp hp3 ha hm hk (Or.inl he)
  have hg := Nat.gcd_pos_of_pos_left k hm
  have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
  have hh : 0 < k / Nat.gcd m k :=
    Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right m k)) hg
  have h := radius_even a _ _ p _ ha hg hp hh (by omega : 3 ≤ m / Nat.gcd m k)
    (Nat.coprime_div_gcd_div_gcd hg) (test.resolve_left he)
  rwa [h1,h2] at h

theorem posed5837_radius (p m k : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hm : 0 < m) (hk : 0 < k)
    (test : m / Nat.gcd m k ≤ 3 ∨ energyRadius (m / Nat.gcd m k) + 1 < p^(k / Nat.gcd m k)) :
    Irreducible (X * (X^2+1)^m + C ((p:ℚ)^k) : ℚ[X]) := by
  simpa only [mul_one] using posed5837_even 1 p m k (by decide) hp hp3 hm hk test

theorem radius_restrictions {p m k : ℕ} (h : (p,m,k) ∈ FiniteApplication.counterexamples) :
    4 ≤ m / Nat.gcd m k ∧ p^(k / Nat.gcd m k) ≤ energyRadius (m / Nat.gcd m k) + 1 := by
  obtain ⟨hp,hp3,hm,hk,hn⟩ := h
  have htest := mt (posed5837_radius p m k hp hp3 hm hk) hn
  omega

theorem fifth_five (g : ℕ) (hg : 0 < g) :
    Irreducible (X * (X^2+1)^(g*5) + C ((5:ℚ)^(g*2)) : ℚ[X]) := by
  have hr : energyRadius 5 < 16 := by rw [energyRadius,Nat.sqrt_lt]; decide
  simpa using radius_even 1 g 5 5 2 (by decide) hg (by decide) (by decide) (by decide)
    (by decide) (by omega)

theorem seventh_three (g : ℕ) (hg : 0 < g) :
    Irreducible (X * (X^2+1)^(g*7) + C ((3:ℚ)^(g*4)) : ℚ[X]) := by
  have hr : energyRadius 7 < 59 := by rw [energyRadius,Nat.sqrt_lt]; decide
  simpa using radius_even 1 g 7 3 4 (by decide) hg (by decide) (by decide) (by decide)
    (by decide) (by omega)

#print axioms radius_trinomial
#print axioms posed5837_even
#print axioms posed5837_radius
#print axioms radius_restrictions
#print axioms fifth_five
#print axioms seventh_three
end Trinomial
