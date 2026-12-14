import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Function

namespace Trinomial.Affine

/-!
The multiplier argument of Uniform-Trinomials-R2, Section 6.
On a prime-power quotient the displacements of any two points are
comparable by divisibility. The period of one fixes both points.
-/

theorem divides_gcd {n : ℕ} (x : ZMod n) :
    x ∣ ((Nat.gcd x.val n : ℕ) : ZMod n) :=
  ⟨x⁻¹, (ZMod.mul_inv_eq_gcd x).symm⟩

theorem gcd_divides {n : ℕ} [NeZero n] (x : ZMod n) :
    ((Nat.gcd x.val n : ℕ) : ZMod n) ∣ x := by
  have h : ((Nat.gcd x.val n : ℕ) : ZMod n) ∣ (x.val : ZMod n) :=
    Nat.cast_dvd_cast (Nat.gcd_dvd_left x.val n)
  simpa using h

theorem comparable {r a : ℕ} (hr : r.Prime) (x y : ZMod (r^a)) :
    x ∣ y ∨ y ∣ x := by
  have : NeZero (r^a) := ⟨pow_ne_zero _ hr.ne_zero⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hr).mp (Nat.gcd_dvd_right x.val (r^a))
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hr).mp (Nat.gcd_dvd_right y.val (r^a))
  rcases le_total i j with h | h
  · exact Or.inl ((divides_gcd x).trans (dvd_trans
      (Nat.cast_dvd_cast (by rw [hi, hj]; exact pow_dvd_pow r h)) (gcd_divides y)))
  · exact Or.inr ((divides_gcd y).trans (dvd_trans
      (Nat.cast_dvd_cast (by rw [hi, hj]; exact pow_dvd_pow r h)) (gcd_divides x)))

section
variable {R : Type*} [CommRing R]

def act (p c x : R) := p*x-c

theorem iter_diff (p c x y : R) (k : ℕ) :
    (act p c)^[k] x - (act p c)^[k] y = p^k * (x-y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ]
    unfold act at *
    linear_combination p * ih

theorem displacement_mul (p c x y b : R)
    (h : act p c y - y = (act p c x - x) * b) (k : ℕ) :
    (act p c)^[k] y - y = ((act p c)^[k] x - x) * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    unfold act at *
    linear_combination p * ih + h

theorem period_transfer (p c x y : R) {k : ℕ}
    (hdiv : act p c x - x ∣ act p c y - y)
    (hx : (act p c)^[k] x = x) (hu : IsUnit (x-y)) :
    orderOf p ∣ k := by
  obtain ⟨b,hb⟩ := hdiv
  have hy := displacement_mul p c x y b hb k
  rw [hx, sub_self, zero_mul] at hy
  have hd := iter_diff p c x y k
  rw [hx, sub_eq_zero.mp hy] at hd
  exact orderOf_dvd_of_pow_eq_one (hu.mul_right_cancel (by rw [one_mul, ← hd]))

end

theorem prime_power_order {r a u w : ℕ} (hr : r.Prime)
    (p c x y : ZMod (r^a)) (hu : IsUnit (x-y))
    (hx : (act p c)^[u] x = x) (hy : (act p c)^[w] y = y) :
    orderOf p ∣ u ∨ orderOf p ∣ w := by
  rcases comparable hr (act p c x - x) (act p c y - y) with h|h
  · exact Or.inl (period_transfer p c x y h hx hu)
  · have h' : IsUnit (y-x) := by simpa using hu.neg
    exact Or.inr (period_transfer p c y x h hy h')

theorem order_bound {r a u w B : ℕ} (hr : r.Prime)
    (p c x y : ZMod (r^a)) (hu : IsUnit (x-y))
    (hx : (act p c)^[u] x = x) (hy : (act p c)^[w] y = y)
    (h1 : 0 < u) (h2 : 0 < w) (huB : u ≤ B) (hwB : w ≤ B) :
    orderOf p ≤ B := by
  rcases prime_power_order hr p c x y hu hx hy with h|h
  · exact le_trans (Nat.le_of_dvd h1 h) huB
  · exact le_trans (Nat.le_of_dvd h2 h) hwB

#print axioms divides_gcd
#print axioms gcd_divides
#print axioms comparable
#print axioms iter_diff
#print axioms displacement_mul
#print axioms period_transfer
#print axioms prime_power_order
#print axioms order_bound
end Trinomial.Affine
