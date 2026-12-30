import RJacDet

/-! Binary digit sums and the sign of every determinant of order at least two. -/
namespace BinaryHan

/-- The number of ones in the ordinary base-two expansion, with popcount 0 = 0. -/
def popcount (n : ℕ) : ℕ :=
  if n = 0 then 0 else popcount (n/2) + n%2
termination_by n
decreasing_by omega

@[simp] lemma popcount_zero : popcount 0 = 0 := by rw [popcount, if_pos rfl]

lemma popcount_even (m : ℕ) : popcount (2*m) = popcount m := by
  by_cases hm : m=0
  · simp [hm]
  rw [popcount, if_neg (by omega), show 2*m/2=m by omega, show 2*m%2=0 by omega, Nat.add_zero]

lemma popcount_odd (m : ℕ) : popcount (2*m+1) = popcount m+1 := by
  rw [popcount, if_neg (by omega), show (2*m+1)/2=m by omega, show (2*m+1)%2=1 by omega]

variable {c : ℝ} {f w b : ℕ → ℝ} {r : ℕ → ℕ → ℝ}

namespace Jacobi

lemma diag_even (hf : Moments c f) (law : Laws c w b) (hr : Rows c f w b r)
    (m : ℕ) (hm : 2 ≤ m) : r (2*m) (2*m) = w m * r m m := by
  have h := (double_row hf law hr m hm (m-1)).2
  rw [show 2*(m-1)+1=2*m-1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
  unfold T at h
  rw [lower_zero hf law hr (2*m) (2*m-1) (by omega) (by omega),
    lower_zero hf law hr m (m-1) hm (by omega), zero_add, mul_zero, add_zero] at h
  rw [diag_step hf law hr (2*m) (by omega), V_even law m hm, mul_assoc, h]

lemma diag_odd (hf : Moments c f) (law : Laws c w b) (hr : Rows c f w b r)
    (m : ℕ) (hm : 1 ≤ m) :
    r (2*m+1) (2*m+1) = -((b m)^2+(c-1))*r (2*m) (2*m) := by
  rw [diag_step hf law hr (2*m+1) (by omega), V_odd law m hm, Nat.add_sub_cancel]

lemma diag_sign (hc : 1 < c) (hf : Moments c f) (law : Laws c w b) (hr : Rows c f w b r)
    (n : ℕ) (hn : 2 ≤ n) : 0 < (-1 : ℝ)^(popcount n) * r n n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n=2
    · subst n
      have h : popcount 2 = 1 := by
        exact (popcount_even 1).trans ((popcount_odd 0).trans (by rw [popcount_zero]))
      rw [h, (row_two_initial hf hr).2.2]
      linarith
    obtain ⟨m, h⟩ : ∃ m, n=2*m ∨ n=2*m+1 := ⟨n/2, by omega⟩
    rcases h with h | h
    · subst n
      rw [popcount_even, diag_even hf law hr m (by omega), mul_left_comm]
      exact mul_pos (law.pos m (by omega)) (ih m (by omega) (by omega))
    · subst n
      have h := ih (2*m) (by omega) (by omega)
      rw [popcount_even] at h
      have hp : 0 < (b m)^2+(c-1) := add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr hc)
      rw [popcount_odd, pow_succ, diag_odd hf law hr m (by omega)]
      convert mul_pos hp h using 1
      ring

end Jacobi

open Jacobi

/-- Every even determinant has alternating sign as a function of the half-size. -/
theorem jacobi_even_sign (hc : 1 < c) (hf : Moments c f) (law : Laws c w b)
    (m : ℕ) (hm : 1 ≤ m) :
    0 < (-1 : ℝ)^m * (Matrix.of fun i j : Fin (2*m) => f (i.val+j.val)).det := by
  have hr := row_spec c f w b
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show 2*1=2 by decide, det_two hf]
    norm_num
  | succ m hm ih =>
    have h := diag_sign hc hf law hr (2*m) (by omega)
    have hs := sq_pos_of_ne_zero (right_ne_zero_of_mul (ne_of_gt h))
    have hp : 0 < (b m)^2+(c-1) := add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr hc)
    rw [show 2*(m+1)=2*m+1+1 by omega, det_step hf law hr (2*m+1) (by omega),
      det_step hf law hr (2*m) (by omega), diag_odd hf law hr m hm, pow_succ]
    convert mul_pos (mul_pos hp hs) ih using 1
    ring

/-- At odd orders the sign also involves the binary digit sum of the half-size. -/
theorem jacobi_odd_sign (hc : 1 < c) (hf : Moments c f) (law : Laws c w b)
    (m : ℕ) (hm : 1 ≤ m) :
    0 < (-1 : ℝ)^(m+popcount m) *
      (Matrix.of fun i j : Fin (2*m+1) => f (i.val+j.val)).det := by
  have hr := row_spec c f w b
  have h := diag_sign hc hf law hr (2*m) (by omega)
  rw [popcount_even] at h
  rw [det_step hf law hr (2*m) (by omega), pow_add]
  convert mul_pos h (jacobi_even_sign hc hf law m hm) using 1
  ring

/-- Nonvanishing follows from the two sign laws. -/
theorem jacobi_nonzero (hc : 1 < c) (hf : Moments c f) (law : Laws c w b)
    (n : ℕ) (hn : 2 ≤ n) :
    (Matrix.of fun i j : Fin n => f (i.val+j.val)).det ≠ 0 := by
  obtain ⟨m, hm, h⟩ : ∃ m, 1 ≤ m ∧ (n=2*m ∨ n=2*m+1) := ⟨n/2, by omega, by omega⟩
  rcases h with h | h
  · subst n
    exact right_ne_zero_of_mul (ne_of_gt (jacobi_even_sign hc hf law m hm))
  · subst n
    exact right_ne_zero_of_mul (ne_of_gt (jacobi_odd_sign hc hf law m hm))

end BinaryHan
