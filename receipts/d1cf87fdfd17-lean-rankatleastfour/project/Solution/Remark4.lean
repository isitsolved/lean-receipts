import Mathlib
import Solution.Family
import Solution.Remarks

/-!
# Remark 4: no genus-one combination

`D(k)` and `D'(k)` are never both squares for `k ∈ ℚ`. On the conic `u² = D(k)` this is the curve
`w² = 7(m² - 14)(2m² - 21)`, which has no `ℚ₇`-points: its right-hand side always has odd
`7`-adic valuation (`1 + 4v(m)` if `|m|₇ ≥ 1`, and `3` if `|m|₇ < 1`).
-/

namespace Solution

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

local notation "Q7" => ℚ_[7]

lemma norm_seven : ‖(7 : Q7)‖ = (7 : ℝ)⁻¹ := by
  have := Padic.norm_p (p := 7)
  exact_mod_cast this

lemma norm_two : ‖(2 : Q7)‖ = 1 := by
  have h := Padic.norm_int_le_one (p := 7) 2
  have h2 : ¬ ‖((2 : ℤ) : Q7)‖ < 1 := by
    rw [Padic.norm_intCast_lt_one_iff]; norm_num
  have : ‖((2 : ℤ) : Q7)‖ = 1 := le_antisymm h (not_lt.1 h2)
  exact_mod_cast this

lemma norm_three : ‖(3 : Q7)‖ = 1 := by
  have h := Padic.norm_int_le_one (p := 7) 3
  have h2 : ¬ ‖((3 : ℤ) : Q7)‖ < 1 := by
    rw [Padic.norm_intCast_lt_one_iff]; norm_num
  have : ‖((3 : ℤ) : Q7)‖ = 1 := le_antisymm h (not_lt.1 h2)
  exact_mod_cast this

lemma norm_14 : ‖(14 : Q7)‖ = (7 : ℝ)⁻¹ := by
  rw [show (14 : Q7) = 2 * 7 by norm_num, norm_mul, norm_two, norm_seven, one_mul]

lemma norm_21 : ‖(21 : Q7)‖ = (7 : ℝ)⁻¹ := by
  rw [show (21 : Q7) = 3 * 7 by norm_num, norm_mul, norm_three, norm_seven, one_mul]

lemma norm_eq_zpow {x : Q7} (hx : x ≠ 0) : ‖x‖ = (7 : ℝ) ^ (-x.valuation) := by
  have := Padic.norm_eq_zpow_neg_valuation (p := 7) hx
  exact_mod_cast this

/-- A square in `ℚ₇` never has norm `7^(2n+1)`. -/
lemma norm_sq_ne_odd (w : Q7) (n : ℤ) : ‖w‖ ^ 2 ≠ (7 : ℝ) ^ (2 * n + 1) := by
  by_cases hw : w = 0
  · rw [hw, norm_zero, zero_pow two_ne_zero]; exact (zpow_pos (by norm_num) _).ne
  rw [norm_eq_zpow hw, ← zpow_natCast, ← zpow_mul]
  intro h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) ≠ 1) h
  push_cast at this
  omega

/-- **Remark 4**: `w² = 7(m² - 14)(2m² - 21)` has no `ℚ₇`-points. -/
theorem no_Q7_points (m w : Q7) : w ^ 2 ≠ 7 * (m ^ 2 - 14) * (2 * m ^ 2 - 21) := by
  intro h
  have hn := congrArg norm h
  rw [norm_pow, norm_mul, norm_mul, norm_seven] at hn
  by_cases hm : 1 ≤ ‖m‖
  · have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
    have hm2 : ‖m ^ 2‖ = ‖m‖ ^ 2 := norm_pow _ _
    have h1 : ‖m ^ 2 - 14‖ = ‖m‖ ^ 2 := by
      rw [sub_eq_add_neg, Padic.add_eq_max_of_ne, norm_neg, norm_14, hm2]
      · apply max_eq_left
        have : (7 : ℝ)⁻¹ ≤ 1 := by norm_num
        nlinarith
      · rw [norm_neg, norm_14, hm2]
        have : (7 : ℝ)⁻¹ < 1 := by norm_num
        nlinarith
    have h2 : ‖2 * m ^ 2 - 21‖ = ‖m‖ ^ 2 := by
      rw [sub_eq_add_neg, Padic.add_eq_max_of_ne, norm_neg, norm_21, norm_mul, norm_two,
        one_mul, hm2]
      · apply max_eq_left
        have : (7 : ℝ)⁻¹ ≤ 1 := by norm_num
        nlinarith
      · rw [norm_neg, norm_21, norm_mul, norm_two, one_mul, hm2]
        have : (7 : ℝ)⁻¹ < 1 := by norm_num
        nlinarith
    rw [h1, h2, norm_eq_zpow hm0] at hn
    apply norm_sq_ne_odd w (-2 * m.valuation - 1)
    rw [hn, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one, ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  · have hlt : ‖m‖ < 1 := lt_of_not_ge hm
    have hle : ‖m‖ ≤ (7 : ℝ)⁻¹ := by
      by_cases hm0 : m = 0
      · rw [hm0, norm_zero]; positivity
      rw [norm_eq_zpow hm0] at hlt ⊢
      rw [← zpow_neg_one]
      have hv : -m.valuation < 0 := by
        by_contra hv
        have : (1 : ℝ) ≤ (7 : ℝ) ^ (-m.valuation) := one_le_zpow₀ (by norm_num) (not_lt.1 hv)
        linarith
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hm2 : ‖m ^ 2‖ < (7 : ℝ)⁻¹ := by
      rw [norm_pow]
      have h0 : 0 ≤ ‖m‖ := norm_nonneg _
      have : (7 : ℝ)⁻¹ * (7 : ℝ)⁻¹ < (7 : ℝ)⁻¹ := by norm_num
      nlinarith
    have h1 : ‖m ^ 2 - 14‖ = (7 : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, Padic.add_eq_max_of_ne, norm_neg, norm_14]
      · exact max_eq_right hm2.le
      · rw [norm_neg, norm_14]; exact hm2.ne
    have h2 : ‖2 * m ^ 2 - 21‖ = (7 : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, Padic.add_eq_max_of_ne, norm_neg, norm_21, norm_mul, norm_two,
        one_mul]
      · exact max_eq_right hm2.le
      · rw [norm_neg, norm_21, norm_mul, norm_two, one_mul]; exact hm2.ne
    rw [h1, h2] at hn
    apply norm_sq_ne_odd w (-2)
    rw [hn]; norm_num

/-- The point `m = ∞` of the same curve: `w² = 14` has no solution in `ℚ₇`. -/
theorem no_Q7_point_infinity (w : Q7) : w ^ 2 ≠ 14 := by
  intro h
  have hn := congrArg norm h
  rw [norm_pow, norm_14] at hn
  apply norm_sq_ne_odd w (-1)
  rw [hn]; norm_num

/-- The same over `ℚ`: `w² = 7(m² - 14)(2m² - 21)` has no rational points. -/
theorem no_rat_points (m w : ℚ) : w ^ 2 ≠ 7 * (m ^ 2 - 14) * (2 * m ^ 2 - 21) := by
  intro h
  apply no_Q7_points (m : Q7) (w : Q7)
  exact_mod_cast congrArg (fun x : ℚ => (x : Q7)) h

/-- **Remark 4**: no `k ∈ ℚ` makes `D(k)` and `D'(k)` both squares. -/
theorem no_common_square (k : ℚ) : ¬ (IsSquare (D k) ∧ IsSquare (Dp k)) := by
  rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
  by_cases hk : k + 1 = 0
  · -- `k = -1`: `D'(-1) = 2744 = 7³ · 8` is not a square (in `ℚ₇`)
    have hk' : k = -1 := by linarith
    rw [hk'] at hw
    simp only [Dp] at hw
    have h7 : ((w : Q7)) ^ 2 = 2744 := by
      have := congrArg (fun x : ℚ => (x : Q7)) hw
      push_cast at this; rw [pow_two]; linear_combination -this
    have hn := congrArg norm h7
    rw [norm_pow, show (2744 : Q7) = 2 ^ 3 * 7 ^ 3 by norm_num, norm_mul, norm_pow, norm_pow,
      norm_two, norm_seven] at hn
    apply norm_sq_ne_odd (w : Q7) (-2)
    rw [hn]; norm_num
  · -- `k ≠ -1`: `m = u/(k+1)` gives `k = k(m)`
    obtain ⟨m, hm⟩ : ∃ m : ℚ, m = u / (k + 1) := ⟨_, rfl⟩
    have hu' : u = m * (k + 1) := by rw [hm]; field_simp
    have hD : m ^ 2 * (k + 1) = -7 * (17 * k + 3) := by
      apply mul_left_cancel₀ hk
      simp only [D] at hu
      linear_combination (-(m * (k + 1) + u)) * hu' - hu
    have hpos : m ^ 2 + 119 ≠ 0 := by positivity
    have hkm : k = kOf m := by
      simp only [kOf]; field_simp; linear_combination hD
    rw [hkm, Dp_kOf m hpos] at hw
    have hw' : 1372 * (m ^ 2 - 14) * (2 * m ^ 2 - 21) = w * w * (m ^ 2 + 119) ^ 2 := by
      field_simp at hw; linear_combination hw
    apply no_rat_points m (w * (m ^ 2 + 119) / 14)
    field_simp
    linear_combination -hw'

/-! ### The integer search of Remark 2 -/

/-- Remark 2: no positive integer `k < 3·10⁶` makes `D'(k) = 7(19k + 5)(37k + 9)` a square
(a finite computation, by `native_decide`). -/
theorem no_integer_k_Dp_square :
    ∀ k < 3000000, 0 < k → ¬ IsSquare (7 * (19 * k + 5) * (37 * k + 9)) := by
  native_decide

/-- The same statement for `D'(k)` as a rational number. -/
theorem no_integer_k_Dp_square_rat (k : ℕ) (hk : k < 3000000) (hk0 : 0 < k) :
    ¬ IsSquare (Dp (k : ℚ)) := by
  have h := no_integer_k_Dp_square k hk hk0
  rw [← Rat.isSquare_natCast_iff] at h
  simp only [Dp]
  push_cast at h
  exact h

end Solution
