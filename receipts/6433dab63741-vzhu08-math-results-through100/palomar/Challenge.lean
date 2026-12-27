module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6433dab63741; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Unitary.through100 :
    ∀ (n : ℕ),
      0 < n ∧ n ≤ 10 ^ 100 ∧ {d ∈ n.divisors | d.Coprime (n / d)}.sum id = 2 * n ↔
        n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 ∨ n = 146361946186458562560000 := by
  sorry

theorem Unitary.sixth_gt :
    ∀ (n : ℕ),
      0 < n →
        {d ∈ n.divisors | d.Coprime (n / d)}.sum id = 2 * n →
          n ≠ 6 → n ≠ 60 → n ≠ 90 → n ≠ 87360 → n ≠ 146361946186458562560000 → 10 ^ 100 < n := by
  sorry

theorem Unitary.proper_through100 :
    ∀ (n : ℕ),
      0 < n ∧ n ≤ 10 ^ 100 ∧ {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}.sum id = n ↔
        n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 ∨ n = 146361946186458562560000 := by
  sorry

end