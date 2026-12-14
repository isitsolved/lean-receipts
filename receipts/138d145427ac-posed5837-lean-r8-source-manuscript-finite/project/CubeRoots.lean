import AllTwo
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section
open Polynomial Finset
namespace Trinomial.Cubic

/-- A common root of the polynomial and its reversal is a root of unity.
Cubing preserves its order, so cubing it gives another root. -/
theorem cube_conjugate (d : ℕ) (q : ℕ) (z : ℂ) (hz : z^(3*d+2) = 1)
    (h : z * (z^d+1)^3 = q) :
    z^3 * ((z^3)^d+1)^3 = q := by
  have hd : orderOf z ∣ 3*d+2 := orderOf_dvd_of_pow_eq_one hz
  have hp : 0 < orderOf z := Nat.pos_of_dvd_of_pos hd (by omega)
  have hc : Nat.Coprime 3 (orderOf z) := by
    apply Nat.Coprime.of_dvd_right hd
    rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
    omega
  have pr := IsPrimitiveRoot.orderOf z
  have hm : minpoly ℚ z = minpoly ℚ (z^3) := by
    rw [← cyclotomic_eq_minpoly_rat pr hp, ← cyclotomic_eq_minpoly_rat (pr.pow_of_coprime 3 hc) hp]
  let F : ℚ[X] := X * (X^d+1)^3 - C (q : ℚ)
  have he : aeval z F = 0 := by simpa [F, sub_eq_zero] using h
  have hdv := minpoly.dvd ℚ z he
  rw [hm] at hdv
  obtain ⟨Q,hQ⟩ := hdv
  have h' : aeval (z^3) F = 0 := by rw [hQ,map_mul,minpoly.aeval,zero_mul]
  simpa [F, sub_eq_zero] using h'

theorem cubic_val_absurd (q : ℕ) (h8 : q < 8) (w : ℂ)
    (hw : w^3 = 1) (hq : (w+3)^3 = (q : ℂ)^2) : False := by
  have hor : (w-1)*(w^2+w+1) = 0 := by linear_combination hw
  rcases mul_eq_zero.mp hor with hh|hh
  · rw [sub_eq_zero.mp hh] at hq
    have he : (64 : ℂ) = (q : ℂ)^2 := by norm_num at hq; exact hq
    have : (64 : ℕ) = q^2 := by exact_mod_cast he
    nlinarith
  · have hl : (q : ℂ)^2 = 19 + 18*w := by
      linear_combination hw - hq + 9*hh
    have hi : ((q : ℂ)^2 - 19)^2 + 18*((q : ℂ)^2-19) + 324 = 0 := by
      rw [hl]
      linear_combination 324*hh
    have hi' : ((q : ℤ)^2 - 19)^2 + 18*((q : ℤ)^2-19) + 324 = 0 := by
      exact_mod_cast hi
    nlinarith [sq_nonneg ((q : ℤ)^2-10)]

theorem no_cube_inverse (d q : ℕ) (hq : 0 < q) (hs : q < 8)
    (z : ℂ) (hn : z ≠ 0) (h : z * (z^d+1)^3 = q)
    (hi : z⁻¹ * ((z⁻¹)^d+1)^3 = q) : False := by
  have hnq : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [inv_pow] at hi
  have hi' : (z^d+1)^3 = q*z*(z^d)^3 := by
    field_simp at hi
    linear_combination hi
  have hr : z^(3*d+2) = 1 := by
    apply mul_left_cancel₀ hnq
    rw [pow_add,mul_comm 3 d,pow_mul]
    linear_combination h - z*hi'
  have h3 := cube_conjugate d q z hr h
  rw [← pow_mul, mul_comm 3 d, pow_mul] at h3
  let w := (z^d)^2-z^d+1
  have hc : z^2*w^3 = 1 := by
    apply mul_right_cancel₀ hnq
    calc z^2*w^3*(q : ℂ) = z^3*((z^d)^3+1)^3 := by
            rw [← h]; unfold w; ring
         _ = 1 * (q : ℂ) := by rw [h3,one_mul]
  have hr' : z^2*(z^d)^3 = 1 := by
    rw [pow_add, mul_comm 3 d, pow_mul] at hr
    rwa [mul_comm]
  apply cubic_val_absurd q hs (w/z^d)
  · rw [div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero d hn)),one_mul]
    exact mul_left_cancel₀ (pow_ne_zero 2 hn) (hc.trans hr'.symm)
  · calc (w/z^d+3)^3 = ((z^d+1)^2/z^d)^3 := by
            congr 1
            unfold w
            field_simp
            ring
         _ = (q:ℂ)^2 := by
            rw [div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero d hn)),← h]
            linear_combination -((z^d+1)^6)*hr'

#print axioms no_cube_inverse
end Trinomial.Cubic
