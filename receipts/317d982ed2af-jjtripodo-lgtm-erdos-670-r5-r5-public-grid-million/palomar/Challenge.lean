module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 317d982ed2af; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Erdos670.R5Clipped.r5_public_grid_million :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ∃ A,
        A.card = n ∧
          Metric.diam ↑A ≤ 85369 / 100000 * ↑n ^ 2 ∧
            (∀ v ∈ A, ∀ (i : Fin 5), ∃ z, 1000000 * v.ofLp i = ↑z) ∧
              (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 < dist a b) ∧
                ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A, a ≠ b → c ≠ e → s(a, b) ≠ s(c, e) → 1 < |dist a b - dist c e| := by
  sorry

theorem Erdos670.R5Clipped.r5_public_grid_27 :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ∃ A,
        A.card = n ∧
          Metric.diam ↑A ≤ 996 / 1000 * ↑n ^ 2 ∧
            (∀ v ∈ A, ∀ (i : Fin 5), ∃ z, 27 * v.ofLp i = ↑z) ∧
              (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 < dist a b) ∧
                ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A, a ≠ b → c ≠ e → s(a, b) ≠ s(c, e) → 1 < |dist a b - dist c e| := by
  sorry

end