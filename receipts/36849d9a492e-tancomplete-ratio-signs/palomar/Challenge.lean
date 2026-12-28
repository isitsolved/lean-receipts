module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 36849d9a492e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TanTail.T
--   TanTail.Expansion
--   TanTail.
--   TanTail.a

theorem TanTail.ratio_signs :
    ∀ (n : ℕ),
      0 < n →
        (StrictConcaveOn ℝ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) fun x => TanTail.T (n + 1) x / TanTail.T n x) ∧
          (∀ (m : ℕ),
              0 < m →
                ∀ (x : ℝ), 0 < x → x < Real.pi / 2 → iteratedDeriv m (fun x => TanTail.T (n + 1) x / TanTail.T n x) x < 0) ∧
            ∀ (m : ℕ) (x : ℝ),
              0 < x → x < Real.pi / 2 → 0 < iteratedDeriv m (fun x => TanTail.T n x / TanTail.T (n + 1) x) x := by
  sorry

theorem TanTail.first_guess :
    ∀ (n : ℕ),
      0 < n → StrictConcaveOn ℝ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) fun x => TanTail.T (n + 1) x / TanTail.T n x := by
  sorry

theorem TanTail.second_guess_plus :
    ∀ (n : ℕ),
      0 < n →
        ∀ (m : ℕ) (x : ℝ), 0 < x → x < Real.pi / 2 → 0 < iteratedDeriv m (fun t => TanTail.T n t / TanTail.T (n + 1) t) x := by
  sorry

theorem TanTail.second_guess_minus :
    ∀ (n : ℕ),
      0 < n →
        ∀ (m : ℕ) (x : ℝ),
          -(Real.pi / 2) < x → x < 0 → 0 < (-1) ^ m * iteratedDeriv m (fun t => TanTail.T n t / TanTail.T (n + 1) t) x := by
  sorry

theorem TanTail.first_expansion :
    ∀ (n : ℕ),
      0 < n →
        ∃ u,
          (∀ (k : ℕ), 0 < u k) ∧
            TanTail.Expansion u (fun k => 2 * k + 2) (Real.pi / 2)
              ((fun x => 1) - fun x => TanTail.T (n + 1) x / TanTail.T n x) := by
  sorry

theorem TanTail.rec_sign :
    ∀ (A B ρ : ℝ) (c : ℕ → ℝ),
      0 < A →
        0 < ρ →
          ρ < 1 →
            (2 - ρ) * B < A →
              (∀ (k : ℕ), 0 ≤ c k) →
                (∃ T, HasSum (fun k => c k * (1 / ρ) ^ (k + 2)) T ∧ A - B * (1 / ρ) + T ≤ 0) →
                  ∃ b,
                    (∀ (k : ℕ), 0 < b k) ∧
                      ∀ (z : ℝ),
                        |z| < 1 →
                          ∀ (T : ℝ),
                            HasSum (fun k => c k * z ^ (k + 2)) T →
                              ∃ U,
                                HasSum (fun k => b k * z ^ k) U ∧
                                  (1 - z) ^ 2 = (A - B * z + T) * (1 / A + (B / A - 2) / A * z + z ^ 2 * U) := by
  sorry

theorem TanTail.coefficient_formula :
    ∀ (k : ℕ), 0 < k → TanTail.κ k = 8 / Real.pi ^ 2 * TanTail.a k * (2 / Real.pi) ^ (2 * k) := by
  sorry

theorem TanTail.coefficient_odd :
    ∀ (k : ℕ), iteratedDeriv (2 * k + 1) (fun x => Real.tan x ^ 2) 0 = 0 := by
  sorry

end