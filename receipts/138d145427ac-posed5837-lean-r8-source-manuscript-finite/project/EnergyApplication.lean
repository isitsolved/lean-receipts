import EnergyCriterion
import FiniteApplication

/-! Two uniform criteria and their implications for the original family. -/
noncomputable section
open Polynomial
namespace Trinomial

def passes (e p h : ℕ) : Prop :=
  energyLimit e < p^h ∨ (h = 1 ∧ energyRadius e + 1 < p)

theorem energy_trinomial (d e p h : ℕ) (hd : 0 < d) (hp : Nat.Prime p)
    (hh : 0 < h) (he : 3 ≤ e) (hc : Nat.Coprime e h) (hpass : passes e p h) :
    Irreducible (X^(d*e+1)-X^(d*e)-C ((p:ℚ)^(d*h)) : ℚ[X]) := by
  have hpow : Irreducible (X * (X^d+1)^e - C ((p:ℚ)^h) : ℚ[X]) := by
    rcases hpass with hq|⟨rfl,hq⟩
    · exact irreducible_energy hd hp hh he hc hq
    · rw [pow_one]
      exact irreducible_prime_energy hd hp he hq
  have e' := (reduction d hd.ne' e ((p:ℚ)^h)
    (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mp hpow
  rwa [← pow_mul,mul_comm h d] at e'

theorem energy_even (d g e p h : ℕ) (hd : 0 < d) (hg : 0 < g) (hp : Nat.Prime p)
    (hh : 0 < h) (he : 3 ≤ e) (hc : Nat.Coprime e h) (hpass : passes e p h) :
    Irreducible (X * (X^(2*d)+1)^(g*e) + C ((p:ℚ)^(g*h)) : ℚ[X]) := by
  rw [FiniteApplication.even_reduction p d (g*e) (g*h) hp.pos hd]
  simpa only [mul_assoc] using energy_trinomial (2*d*g) e p h (by positivity) hp hh he hc hpass

/-- A bound on the reduced prime power for every putative counterexample. -/
theorem energy_posed (p m k : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hm : 0 < m) (hk : 0 < k)
    (test : m / Nat.gcd m k ≤ 3 ∨ passes (m / Nat.gcd m k) p (k / Nat.gcd m k)) :
    Irreducible (X * (X^2 + 1)^m + C ((p:ℚ)^k) : ℚ[X]) := by
  by_cases he : m / Nat.gcd m k ≤ 3
  · exact irreducible_reduced_le_three p m k hp hp3 hm hk he
  have hg := Nat.gcd_pos_of_pos_left k hm
  have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
  have hh : 0 < k / Nat.gcd m k :=
    Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right m k)) hg
  have h := energy_even 1 _ _ p _ (by decide) hg hp hh (by omega : 3 ≤ m / Nat.gcd m k)
    (Nat.coprime_div_gcd_div_gcd hg) (test.resolve_left he)
  rwa [mul_one,h1,h2] at h

theorem energy_restrictions {p m k : ℕ} (h : (p,m,k) ∈ FiniteApplication.counterexamples) :
    4 ≤ m / Nat.gcd m k ∧
    p^(k / Nat.gcd m k) ≤ energyLimit (m / Nat.gcd m k) ∧
    (k / Nat.gcd m k = 1 → p ≤ energyRadius (m / Nat.gcd m k) + 1) := by
  obtain ⟨hp,hp3,hm,hk,hn⟩ := h
  have htest := mt (energy_posed p m k hp hp3 hm hk) hn
  unfold passes at htest
  omega

/-- Two concrete applications where the bound 2^e is insufficient. -/
theorem fourth (p g : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) (hg : 0 < g) :
    Irreducible (X * (X^2+1)^(g*4) + C ((p:ℚ)^g) : ℚ[X]) := by
  have hr : energyRadius 4 < 9 := by rw [energyRadius,Nat.sqrt_lt]; decide
  have hq : passes 4 p 1 := Or.inr ⟨rfl,by omega⟩
  simpa using energy_even 1 g 4 p 1 (by decide) hg hp (by decide) (by decide) (by decide) hq

theorem seventh_two (g : ℕ) (hg : 0 < g) :
    Irreducible (X * (X^2+1)^(g*7) + C ((11:ℚ)^(g*2)) : ℚ[X]) := by
  have hr : energyRadius 7 < 59 := by rw [energyRadius,Nat.sqrt_lt]; decide
  have hb : energyLimit 7 = 35 + energyRadius 7 := by rw [energyLimit]; rfl
  have hq : passes 7 11 2 := Or.inl (by omega)
  simpa using energy_even 1 g 7 11 2 (by decide) hg (by decide) (by decide) (by decide) (by decide) hq

#print axioms energy_trinomial
#print axioms energy_even
#print axioms energy_posed
#print axioms energy_restrictions
#print axioms fourth
#print axioms seventh_two
end Trinomial
