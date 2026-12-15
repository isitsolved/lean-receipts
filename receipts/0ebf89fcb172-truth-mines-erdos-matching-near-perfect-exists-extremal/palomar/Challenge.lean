module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0ebf89fcb172; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ErdosMatchingNearPerfect.IsUniform
--   ErdosMatchingNearPerfect.IsMatchingFree
--   ErdosMatchingNearPerfect.erdosMatchingNum

theorem ErdosMatchingNearPerfect.exists_extremal_hypergraph :
    ∀ (k n s : ℕ),
      ∃ F,
        ErdosMatchingNearPerfect.IsUniform k F ∧
          ErdosMatchingNearPerfect.IsMatchingFree (s + 1) F ∧ F.card = ErdosMatchingNearPerfect.erdosMatchingNum k n s := by
  sorry

theorem ErdosMatchingNearPerfect.card_le_erdosMatchingNum :
    ∀ {k n s : ℕ} {F : Finset (Finset (Fin n))},
      ErdosMatchingNearPerfect.IsUniform k F →
        ErdosMatchingNearPerfect.IsMatchingFree (s + 1) F → F.card ≤ ErdosMatchingNearPerfect.erdosMatchingNum k n s := by
  sorry

theorem ErdosMatchingNearPerfect.erdosMatchingNum_one :
    ∀ (n s : ℕ), ErdosMatchingNearPerfect.erdosMatchingNum 1 n s = min n s := by
  sorry

theorem ErdosMatchingNearPerfect.erdosMatchingNum_subcritical :
    ∀ (k s n : ℕ),
      n < k * (s + 1) → ErdosMatchingNearPerfect.erdosMatchingNum k n s = n.choose k := by
  sorry

theorem ErdosMatchingNearPerfect.erdos_matching_clique_attained :
    ∀ (k s n : ℕ),
      1 ≤ k →
        k * (s + 1) ≤ n →
          ∃ F,
            ErdosMatchingNearPerfect.IsUniform k F ∧
              ErdosMatchingNearPerfect.IsMatchingFree (s + 1) F ∧ F.card = (k * (s + 1) - 1).choose k := by
  sorry

theorem ErdosMatchingNearPerfect.erdos_matching_star_attained :
    ∀ (k s n : ℕ),
      s ≤ n →
        ∃ F,
          ErdosMatchingNearPerfect.IsUniform k F ∧
            ErdosMatchingNearPerfect.IsMatchingFree (s + 1) F ∧ F.card = n.choose k - (n - s).choose k := by
  sorry

theorem ErdosMatchingNearPerfect.erdos_matching_near_perfect :
    ∀ (k s n : ℕ),
      5 ≤ k →
        k ≤ s →
          k * (s + 1) ≤ n →
            ↑k * (Real.exp (↑(n - (k * (s + 1) - 1)) / ↑(s - k + 1)) - 1) * Real.exp (↑(k ^ 2) / ↑(s - k + 1)) ≤ 1 →
              ErdosMatchingNearPerfect.erdosMatchingNum k n s = (k * (s + 1) - 1).choose k := by
  sorry

theorem ErdosMatchingNearPerfect.erdos_matching_near_perfect_upper_bound :
    ∀ (k s n : ℕ),
      5 ≤ k →
        k ≤ s →
          k * (s + 1) ≤ n →
            ↑k * (Real.exp (↑(n - (k * (s + 1) - 1)) / ↑(s - k + 1)) - 1) * Real.exp (↑(k ^ 2) / ↑(s - k + 1)) ≤ 1 →
              ∀ (F : Finset (Finset (Fin n))),
                ErdosMatchingNearPerfect.IsUniform k F →
                  ErdosMatchingNearPerfect.IsMatchingFree (s + 1) F → F.card ≤ (k * (s + 1) - 1).choose k := by
  sorry

theorem ErdosMatchingNearPerfect.erdos_matching_quadratic_window :
    ∀ (k s n : ℕ),
      5 ≤ k →
        2 * k ^ 2 + k - 1 ≤ s →
          k * (s + 1) ≤ n →
            n - (k * (s + 1) - 1) ≤ (s - k + 1) / (2 * k) →
              ErdosMatchingNearPerfect.erdosMatchingNum k n s = (k * (s + 1) - 1).choose k := by
  sorry

theorem ErdosMatchingNearPerfect.erdos_matching_five_uniform :
    ∀ (s n : ℕ),
      138 ≤ s →
        5 * (s + 1) ≤ n →
          n ≤ 5 * (s + 1) + (s + 1) / 6 → ErdosMatchingNearPerfect.erdosMatchingNum 5 n s = (5 * s + 4).choose 5 := by
  sorry

theorem ErdosMatchingNearPerfect.erdos_matching_five_uniform_upper_bound :
    ∀ (s n : ℕ),
      138 ≤ s →
        5 * (s + 1) ≤ n →
          n ≤ 5 * (s + 1) + (s + 1) / 6 →
            ∀ (F : Finset (Finset (Fin n))),
              ErdosMatchingNearPerfect.IsUniform 5 F →
                ErdosMatchingNearPerfect.IsMatchingFree (s + 1) F → F.card ≤ (5 * s + 4).choose 5 := by
  sorry

end