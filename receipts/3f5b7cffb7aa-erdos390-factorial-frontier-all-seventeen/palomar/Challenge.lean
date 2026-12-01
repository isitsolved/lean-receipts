module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3f5b7cffb7aa; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FactorialThresholds.Fits
--   FactorialThresholds.Representable

theorem FactorialThresholds.all_seventeen :
    FactorialThresholds.Fits 239 478 ∧
      FactorialThresholds.Fits 242 485 ∧
        FactorialThresholds.Fits 447 896 ∧
          FactorialThresholds.Fits 447 897 ∧
            FactorialThresholds.Fits 566 1136 ∧
              FactorialThresholds.Fits 566 1137 ∧
                FactorialThresholds.Fits 566 1138 ∧
                  FactorialThresholds.Fits 566 1139 ∧
                    FactorialThresholds.Fits 623 1254 ∧
                      FactorialThresholds.Fits 623 1255 ∧
                        FactorialThresholds.Fits 724 1458 ∧
                          FactorialThresholds.Fits 724 1459 ∧
                            FactorialThresholds.Fits 724 1460 ∧
                              FactorialThresholds.Fits 725 1463 ∧
                                FactorialThresholds.Fits 844 1702 ∧
                                  FactorialThresholds.Fits 844 1703 ∧ FactorialThresholds.Fits 1022 2060 := by
  sorry

theorem FactorialThresholds.complement :
    ∀ (A : Finset ℕ),
      (∀ a ∈ A, 0 < a) → ∀ (target : ℕ), (∃ S ⊆ A, ∏ a ∈ S, a = target) ↔ ∃ O ⊆ A, target * ∏ a ∈ O, a = ∏ a ∈ A, a := by
  sorry

theorem FactorialThresholds.pivot_excludes :
    ∀ {A : Finset ℕ} {t p : ℕ},
      Nat.Prime p →
        (∀ C ⊆ {a ∈ A | p ∣ a ∧ a ∣ t}, ∀ (r : ℕ), (∏ a ∈ C, a) * r = t → ¬p ∣ r → ¬FactorialThresholds.Representable A r) →
          ¬FactorialThresholds.Representable A t := by
  sorry

theorem FactorialThresholds.exact_447 :
    IsLeast {m | FactorialThresholds.Fits 447 m} 896 := by
  sorry

end