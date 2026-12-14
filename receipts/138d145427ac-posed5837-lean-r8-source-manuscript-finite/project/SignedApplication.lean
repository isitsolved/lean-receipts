import FirstSigned
import SignedEnergy
import SignedScalar

noncomputable section
open Polynomial
namespace Trinomial

/-- The signed coefficient estimate at -1 for even d. -/
theorem irreducible_signed {d e p h : ℕ} (hd : 0 < d) (heven : Even d)
    (hp : Nat.Prime p) (hh : 0 < h) (he : 3 ≤ e) (hc : Nat.Coprime e h)
    (hbudget : Nat.choose (2*e) e < p^h*(p^h-1) + 2^e) :
    Irreducible (X * (X^d+1)^e - C ((p:ℚ)^h) : ℚ[X]) := by
  by_contra hn
  obtain ⟨A,B,ha,hb,hf,hu,hne⟩ := asymmetric_factor hd hp hh he hc hn
  obtain ⟨j,c,f,hj,hj',hcy,hfy,hgy⟩ :=
    first_signed hd heven hp hh he hc hbudget ha hb hf hu hne
  obtain ⟨s,hs,hE⟩ := signed_energy hd heven ha hb hf hu j hj hj'
  rw [hgy] at hE
  have ht : (-1:ℤ)^(j+1) = 1 ∨ (-1:ℤ)^(j+1) = -1 := by
    rcases Nat.even_or_odd (j+1) with ho|ho
    · exact Or.inl ho.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  exact hbudget.not_ge (signed_scalar (pow_pos hp.pos h) he hs ht hfy hcy hE)

/-- All even inner exponents, with the reduced powers supplied explicitly. -/
theorem signed_even (a g e p h : ℕ) (ha : 0 < a) (hg : 0 < g) (hp : Nat.Prime p)
    (hh : 0 < h) (he : 3 ≤ e) (hc : Nat.Coprime e h)
    (hbudget : Nat.choose (2*e) e < p^h*(p^h-1) + 2^e) :
    Irreducible (X * (X^(2*a)+1)^(g*e) + C ((p:ℚ)^(g*h)) : ℚ[X]) := by
  have hd : 0 < 2*a*g := by positivity
  have hev : Even (2*a*g) := (even_two_mul a).mul_right g
  have aux := irreducible_signed hd hev hp hh he hc hbudget
  have t := (reduction _ hd.ne' e ((p:ℚ)^h)
    (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mp aux
  rw [← pow_mul,mul_comm h (2*a*g)] at t
  rw [FiniteApplication.even_reduction p a (g*e) (g*h) hp.pos ha]
  simpa only [mul_assoc] using t

theorem posed5837_signed (a p m k : ℕ) (ha : 0 < a) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hm : 0 < m) (hk : 0 < k)
    (test : let e := m / Nat.gcd m k
            let q := p^(k / Nat.gcd m k)
            e ≤ 3 ∨ Nat.choose (2*e) e < q*(q-1)+2^e) :
    Irreducible (X * (X^(2*a)+1)^m + C ((p:ℚ)^k) : ℚ[X]) := by
  by_cases he : m / Nat.gcd m k ≤ 3
  · exact FiniteApplication.irreducible_even_small hp hp3 ha hm hk (Or.inl he)
  have hg := Nat.gcd_pos_of_pos_left k hm
  have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
  have hh : 0 < k / Nat.gcd m k :=
    Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right m k)) hg
  have h := signed_even a _ _ p _ ha hg hp hh (by omega : 3 ≤ m / Nat.gcd m k)
    (Nat.coprime_div_gcd_div_gcd hg) (test.resolve_left he)
  rwa [h1,h2] at h

theorem sixth_31 (g : ℕ) (hg : 0 < g) :
    Irreducible (X * (X^2+1)^(g*6) + C ((31:ℚ)^g) : ℚ[X]) := by
  simpa using signed_even 1 g 6 31 1 (by decide) hg (by decide) (by decide) (by decide)
    (by decide) (by simpa using budget31)

theorem seventh_59 (g : ℕ) (hg : 0 < g) :
    Irreducible (X * (X^2+1)^(g*7) + C ((59:ℚ)^g) : ℚ[X]) := by
  simpa using signed_even 1 g 7 59 1 (by decide) hg (by decide) (by decide) (by decide)
    (by decide) (by simpa using budget59)

#print axioms irreducible_signed
#print axioms signed_even
#print axioms posed5837_signed
#print axioms sixth_31
#print axioms seventh_59
end Trinomial
