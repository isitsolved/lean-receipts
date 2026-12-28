import AdjEstimate

/-! Transfer of the no-adjacencies estimate through the four corner
events and the remaining nonsimple permutations. -/
noncomputable section
open Filter
namespace AdjEstimate
set_option maxHeartbeats 2600000

theorem toSimple (f c s : ℕ → ℝ)
    (hQ : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      |f n / (n.factorial:ℝ) - Real.exp (-2)| ≤ M/(n:ℝ)^2)
    (hc : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |c n - (f n - 4*f (n-1))| ≤ C*((n-2).factorial:ℝ))
    (hs : ∀ᶠ n : ℕ in atTop, 0 ≤ c n - s n ∧
      (n:ℝ)^2*(c n - s n) ≤ 5376*(n.factorial:ℝ)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |s n / (n.factorial:ℝ) - Real.exp (-2)*(1 - 4/(n:ℝ))| ≤ C/(n:ℝ)^2 := by
  obtain ⟨M,hM⟩ := hQ
  obtain ⟨C,hC⟩ := hc
  refine ⟨5376+2*|C|+17*|M|, ?_⟩
  filter_upwards [hM,(tendsto_sub_atTop_nat 1).eventually hM,hC,hs,
    eventually_ge_atTop 2] with n h₀ h₁ h₂ h₃ hn
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have ht : 0 < (n:ℝ)-1 := by linarith
  have hf (k : ℕ) : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have fn := hf n
  have fn' := hf (n-1)
  have fn'' := hf (n-2)
  have fac (k : ℕ) (hk : 1 ≤ k) : (k.factorial:ℝ) = k * ((k-1).factorial:ℝ) := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.factorial_succ, Nat.cast_mul, Nat.succ_sub_one]
  have f2 : (n.factorial:ℝ) = (n:ℝ)*(n-1)*((n-2).factorial:ℝ) := by
    rw [fac n (by omega), fac (n-1) (by omega), show n-1-1=n-2 by omega,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have e₃ : |(c n-s n)/(n.factorial:ℝ)| ≤ 5376/(n:ℝ)^2 := by
    rw [abs_div, abs_of_pos fn, abs_of_nonneg h₃.1, div_le_div_iff₀ fn (by positivity)]
    linarith [h₃.2]
  have e₂ : |(c n-(f n-4*f (n-1)))/(n.factorial:ℝ)| ≤ 2*|C|/(n:ℝ)^2 := by
    rw [abs_div, abs_of_pos fn]
    have hle := mul_le_mul_of_nonneg_right (le_abs_self C) fn''.le
    refine (div_le_div_of_nonneg_right (h₂.trans hle) fn.le).trans ?_
    rw [div_le_div_iff₀ fn (by positivity), f2]
    have hh : (n:ℝ)^2 ≤ 2*n*(n-1) := by nlinarith
    linear_combination (|C| *((n-2).factorial:ℝ))*hh
  change |f (n-1) / ((n-1).factorial:ℝ) - Real.exp (-2)| ≤ M/((n-1:ℕ):ℝ)^2 at h₁
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h₁
  have e₁ : |4/(n:ℝ) * (f (n-1)/((n-1).factorial:ℝ) - Real.exp (-2))| ≤
      16*|M|/(n:ℝ)^2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4/(n:ℝ))]
    have hu := h₁.trans (div_le_div_of_nonneg_right (le_abs_self M) (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    have hh : (n:ℝ) ≤ 4*((n:ℝ)-1)^2 := by nlinarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh (abs_nonneg M)]
  have e₀ := h₀.trans (div_le_div_of_nonneg_right (le_abs_self M) (sq_nonneg _))
  have he : s n / (n.factorial:ℝ) - Real.exp (-2)*(1-4/(n:ℝ)) =
      f n/(n.factorial:ℝ) - Real.exp (-2) -
      4/(n:ℝ) * (f (n-1)/((n-1).factorial:ℝ) - Real.exp (-2)) +
      (c n-(f n-4*f (n-1)))/(n.factorial:ℝ) - (c n-s n)/(n.factorial:ℝ) := by
    rw [fac n (by omega)]
    field_simp
    ring
  rw [he, abs_le]
  rw [abs_le] at e₀ e₁ e₂ e₃
  simp only [div_eq_mul_inv] at e₀ e₁ e₂ e₃ ⊢
  constructor <;> linarith only [e₀.1,e₀.2,e₁.1,e₁.2,e₂.1,e₂.2,e₃.1,e₃.2]

end AdjEstimate
#print axioms AdjEstimate.toSimple

