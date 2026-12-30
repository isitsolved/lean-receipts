import HBase

namespace Han
open Polynomial

theorem Model.parity {g : ℕ → ℤ} (hg : Model g) (k : ℕ) :
    2 ∣ g k - ((k : ℤ) + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · rw [hz, hg.zero]
      norm_num
    by_cases he : k % 2 = 0
    · have h₁ := ih (k / 2) (by omega)
      have h₂ := ih (k / 2 - 1) (by omega)
      have h₃ := hg.even (k / 2)
      rw [show 2*(k/2) = k by omega, prev, if_neg (by omega)] at h₃
      omega
    · have h₃ := hg.odd (k / 2)
      rw [show 2*(k/2)+1 = k by omega] at h₃
      omega

theorem Model.step {g : ℕ → ℤ} (hg : Model g) (k : ℕ) : 2 ∣ g (k+2) - g k := by
  have := hg.parity k
  have := hg.parity (k+2)
  omega

theorem fm_van_even (g : ℕ → ℤ) (hg : Model g) (p : ℤ[X]) : 2 ∣ fm g (van p) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [show van (a+b) = van a + van b by simp [van, mul_add], map_add]
    exact dvd_add ha hb
  | monomial n c =>
    have h : van (monomial n c) = monomial (n+2) c - monomial n c := by
      simp only [van, ← C_mul_X_pow_eq_monomial, pow_add]
      ring
    rw [h, map_sub]
    simp only [fm, mom_monomial]
    rw [← sub_mul, show n+2+1 = n+1+2 by omega]
    exact dvd_mul_of_dvd_left (hg.step (n+1)) c

theorem fm_van_mul_even (g : ℕ → ℤ) (hg : Model g) (p r : ℤ[X]) :
    2 ∣ fm g (van p * r) := by
  rw [show van p * r = van (p*r) by simp [van, mul_assoc]]
  exact fm_van_even g hg _

end Han
