import CubeSmall
import LargeConstants

noncomputable section
open Polynomial
namespace Trinomial

/-- A trinomial with parameters divisible by a common d, even if d is odd
or divisible by the residue characteristic. -/
theorem cube_trinomial (d q : ℕ) (hd : 0 < d) (hq : q = 3 ∨ q = 5 ∨ q = 7) :
    Irreducible (X^(3*d+1) - X^(3*d) - C ((q:ℚ)^d) : ℚ[X]) := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [mul_comm 3 d]
  exact (reduction d (by omega) 3 q hq0).mp (Cubic.irreducible_small d q hd hq)

/-- No restriction on d or h, including d=1. -/
theorem cube_all_positive (d p h : ℕ) (hd : 0 < d) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hh : 0 < h) :
    Irreducible (X^(3*d+1) - X^(3*d) - C ((p:ℚ)^(d*h)) : ℚ[X]) := by
  by_cases hq : 8 < p^h
  · have e := Large.irreducible_trinomial d 3 p h ((p:ℤ)^h) hd hp (by simp) hq
    rw [mul_comm d 3,Int.cast_pow,Int.cast_natCast,← pow_mul,mul_comm h d] at e
    exact e
  have h1 : h = 1 := by
    by_contra hne
    have h9 : 3^2 ≤ p^h := (Nat.pow_le_pow_left hp3 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  rw [h1,pow_one] at hq
  have he : p = 3 ∨ p = 5 ∨ p = 7 := by
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    have h6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
    have h8 : p ≠ 8 := by rintro rfl; exact (by decide : ¬ Nat.Prime 8) hp
    omega
  rw [h1,mul_one]
  exact cube_trinomial d p hd he

theorem positive_reduced_three (p N k : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hN : 0 < N) (hk : 0 < k) (he : N / Nat.gcd N k = 3) :
    Irreducible (X^(N+1) - X^N - C ((p:ℚ)^k) : ℚ[X]) := by
  let d := Nat.gcd N k
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k hN
  have hNd : 3*d=N := by
    rw [← he]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left N k)
  obtain ⟨h,hkh⟩ := (show d ∣ k from Nat.gcd_dvd_right N k)
  have hh : 0 < h := by
    by_contra! h0
    rw [show h=0 by omega,mul_zero] at hkh
    omega
  have ht := cube_all_positive d p h hd hp hp3 hh
  rwa [hNd, ← hkh] at ht

/-- The full reduced-exponent-three family for every odd prime. -/
theorem three_all (p g h : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hg : 0 < g) (hh : 0 < h) :
    Irreducible (X * (X^2+1)^(3*g) + C ((p:ℚ)^(g*h)) : ℚ[X]) := by
  have ht := cube_all_positive (2*g) p h (by omega) hp hp3 hh
  have hh' : (-(p:ℚ)^(g*h))^2 = (p:ℚ)^(2*g*h) := by
    rw [neg_sq, ← pow_mul, mul_comm (g*h) 2, mul_assoc]
  have : Irreducible (X * (X^2+1)^(3*g) - C (-(p:ℚ)^(g*h)) : ℚ[X]) := by
    apply (reduction 2 (by decide) (3*g) (-(p:ℚ)^(g*h)) (by exact neg_ne_zero.mpr (by positivity))).mpr
    rw [hh',show 2*(3*g) = 3*(2*g) by omega]
    exact ht
  simpa using this

theorem irreducible_reduced_three (p m k : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hm : 0 < m) (hk : 0 < k) (he : m / Nat.gcd m k = 3) :
    Irreducible (X * (X^2+1)^m + C ((p:ℚ)^k) : ℚ[X]) := by
  let g := Nat.gcd m k
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k hm
  have hmg : 3*g=m := by
    rw [← he]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left m k)
  obtain ⟨h,hkh⟩ := (show g ∣ k from Nat.gcd_dvd_right m k)
  have hh : 0 < h := by
    by_contra! h0
    rw [show h=0 by omega,mul_zero] at hkh
    omega
  have hmain := three_all p g h hp hp3 hg hh
  rwa [hmg, ← hkh] at hmain

/-- No upper bound on the common divisor, and no restriction modulo four. -/
theorem irreducible_reduced_le_three (p m k : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hm : 0 < m) (hk : 0 < k) (he : m / Nat.gcd m k ≤ 3) :
    Irreducible (X * (X^2+1)^m + C ((p:ℚ)^k) : ℚ[X]) := by
  by_cases h3 : m / Nat.gcd m k = 3
  · exact irreducible_reduced_three p m k hp hp3 hm hk h3
  by_cases h2 : m / Nat.gcd m k = 2
  · exact irreducible_reduced_two p m k hp hp3 hm hk h2
  have hmg : m ≤ Nat.gcd m k := by
    have hh : m / Nat.gcd m k ≤ 1 := by omega
    have hg := Nat.mul_le_mul_right (Nat.gcd m k) hh
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left m k),one_mul] at hg
  have hmk := hmg.trans (Nat.le_of_dvd hk (Nat.gcd_dvd_right m k))
  apply irreducible_of_two_pow_lt _ _ _ hp hk
  exact (Nat.pow_lt_pow_left (by omega : 2 < p) hm.ne').trans_le
    (Nat.pow_le_pow_right hp.pos hmk)

#print axioms positive_reduced_three
#print axioms cube_trinomial
#print axioms irreducible_reduced_three
#print axioms irreducible_reduced_le_three
end Trinomial
