import TanCut
import TanRec

noncomputable section
open Real
namespace TanTail

lemma D_zero (n : ℕ) (hn : 0<n) : D n 0 = a n := by
  simpa only [zero_mul, add_zero] using D_step n hn (le_refl 0) zero_lt_one

lemma ratio_identity (A C T V U z : ℝ) (ha : 0 < A) (hc : 0 < C) (ht : 0 < T)
    (hstep : T = A+z*V)
    (hz : z ≠ 0)
    (h : 1 = T * (1/A + ((2*A-C)/A - 2)/A*z + z^2*U)) :
    1 - (V/C)/(T/A) = A^2/C * z * U := by
  have he : 1 = T * (1/A - C/A^2*z + z^2*U) := by
    exact h.trans (by field_simp; ring)
  have hh : A^2 = T * (A - C*z + A^2*z^2*U) := by
    calc
      _ = A^2 * (T * (1/A - C/A^2*z + z^2*U)) := by rw [← he, mul_one]
      _ = _ := by field_simp
  have hk : C*T - V*A = A^2*z*U*T := by
    apply mul_left_cancel₀ hz
    linarith only [hh, congrArg (fun t => A*t) hstep]
  field_simp
  linarith

theorem ratio_series (n : ℕ) (hn : 0<n) :
    ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ ∀ z : ℝ, 0 ≤ z → z < 1 →
      HasSum (fun k => b k*z^(k+1)) (1 - (D (n+1) z / a (n+1)) / (D n z / a n)) := by
  obtain ⟨v,hv,h⟩ := rec_sign (a n) (B n) (rho n) (c n)
    (a_pos n) (rho_pos n hn) (rho_lt n hn) (B_bound n hn) (c_nonneg n hn) (cut_bound n hn)
  refine ⟨fun k => a n^2/a (n+1)*v k, fun k => ?_, ?_⟩
  · have := hv k
    have := a_pos n
    have := a_pos (n+1)
    positivity
  intro z hz hz'
  have hd := diff_series (fun k => a (n+k)) (D_series n hn hz hz')
  obtain ⟨U, hu, he⟩ := h z (by rwa [abs_of_nonneg hz]) _ hd
  have hnz : (1-z)^2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have ha : 1 = D n z * (1/a n + (B n/a n - 2)/a n*z + z^2*U) := by
    apply mul_left_cancel₀ hnz
    rw [mul_one, ← mul_assoc]
    convert he using 2
    simp only [B, Nat.add_zero]
    ring
  have ht : 1 - (D (n+1) z / a (n+1)) / (D n z / a n) = a n^2/a (n+1)*z*U := by
    by_cases h0 : z = 0
    · subst z
      rw [D_zero n hn, D_zero _ (by omega), div_self (a_pos n).ne', div_self (a_pos (n+1)).ne']
      ring
    exact ratio_identity _ _ _ _ _ _ (a_pos n) (a_pos _) (D_pos n hn hz hz')
      (D_step n hn hz hz') h0 ha
  rw [ht]
  apply (hu.mul_left _).congr_fun
  intro k
  rw [pow_succ]
  ring

end TanTail

