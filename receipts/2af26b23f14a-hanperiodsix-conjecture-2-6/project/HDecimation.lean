import HPair
import HParity

/-! Binary decimation of the moment functional, with index zero corresponding to g₋₁. -/
namespace Han
namespace Cert
open Polynomial
noncomputable section

def E (g : ℕ → ℤ) (i : ℕ) (f : ℤ[X]) : ℤ := mom (prev g) (X ^ i * f)

theorem E_add (g : ℕ → ℤ) (i : ℕ) (p r : ℤ[X]) :
    E g i (p + r) = E g i p + E g i r := by simp [E, mul_add]
theorem E_sub (g : ℕ → ℤ) (i : ℕ) (p r : ℤ[X]) :
    E g i (p - r) = E g i p - E g i r := by simp [E, mul_sub]
theorem E_One (g : ℕ → ℤ) (p : ℤ[X]) : E g 1 p = mom g p := by
  induction p using Polynomial.induction_on' with
  | add p r h k => rw [E_add, map_add, h, k]
  | monomial n c =>
    rw [E, pow_one, show (X:ℤ[X])*monomial n c = monomial (n+1) c by
      simp only [← C_mul_X_pow_eq_monomial, pow_succ]; ring]
    simp [prev]
theorem E_Two (g : ℕ → ℤ) (p : ℤ[X]) : E g 2 p = fm g p := by
  induction p using Polynomial.induction_on' with
  | add p r h k => rw [E_add, map_add, h, k]
  | monomial n c =>
    rw [E, show (X:ℤ[X])^2*monomial n c = monomial (n+2) c by
      simp only [← C_mul_X_pow_eq_monomial, pow_add]; ring]
    simp [prev, fm]
theorem E_shift (g : ℕ → ℤ) (i k : ℕ) (p : ℤ[X]) :
    E g i (X ^ k * p) = E g (i+k) p := by simp [E, pow_add, mul_assoc]
theorem E_X (g : ℕ → ℤ) (i : ℕ) (p : ℤ[X]) :
    E g i (X * p) = E g (i+1) p := by simpa using E_shift g i 1 p
theorem E_mono (g : ℕ → ℤ) (i k : ℕ) (c : ℤ) :
    E g i (monomial k c) = prev g (i+k) * c := by
  rw [E, show (X:ℤ[X])^i * monomial k c = monomial (i+k) c by
    simp only [← C_mul_X_pow_eq_monomial, pow_add]; ring, mom_monomial]

theorem dil_add (p r : ℤ[X]) : dbl (p+r) = dbl p + dbl r := by
  simp [dbl, add_comp]
theorem dil_mul (p r : ℤ[X]) : dbl (p*r) = dbl p * dbl r := by
  simp [dbl, mul_comp]
theorem dil_mono (n : ℕ) (c : ℤ) : dbl (monomial n c) = monomial (2*n) c := by
  simp only [dbl, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, pow_mul]

theorem even_prev {g : ℕ → ℤ} (hg : Model g) (j : ℕ) :
    prev g (2*j) = -2 * prev g j := by
  cases j with
  | zero => simp [prev]
  | succ k =>
    simp only [prev, if_neg (show 2*(k+1) ≠ 0 by omega), if_neg (Nat.succ_ne_zero k),
      Nat.add_sub_cancel, show 2*(k+1)-1 = 2*k+1 by omega, hg.odd]

theorem E0 {g : ℕ → ℤ} (hg : Model g) (i : ℕ) (p : ℤ[X]) :
    E g (2*i) (dbl p) = -2 * E g i p := by
  induction p using Polynomial.induction_on' with
  | add p r h k => rw [dil_add, E_add, E_add, h, k, mul_add]
  | monomial n c =>
    rw [dil_mono, E_mono, E_mono, ← mul_add, even_prev hg, mul_assoc]

theorem E1 {g : ℕ → ℤ} (hg : Model g) (i : ℕ) (p : ℤ[X]) :
    E g (2*i+1) (dbl p) = E g (i+1) p - E g i p := by
  induction p using Polynomial.induction_on' with
  | add p r h k => rw [dil_add, E_add, E_add, E_add, h, k]; ring
  | monomial n c =>
    rw [dil_mono, E_mono, E_mono, E_mono, show 2*i+1+2*n = 2*(i+n)+1 by omega,
      show i+1+n = i+n+1 by omega]
    have aux (k : ℕ) : prev g (k+1) = g k := by simp [prev]
    rw [aux, aux, hg.even, sub_mul]

theorem fm_dil {g : ℕ → ℤ} (hg : Model g) (p : ℤ[X]) :
    fm g (dbl p) = -2 * E g 1 p := by
  rw [← E_Two]; exact E0 hg 1 p

theorem fm_X_dil {g : ℕ → ℤ} (hg : Model g) (p : ℤ[X]) :
    fm g (X * dbl p) = E g 2 p - E g 1 p := by
  rw [← E_Two, E_X]; exact E1 hg 1 p

end
end Cert
end Han
