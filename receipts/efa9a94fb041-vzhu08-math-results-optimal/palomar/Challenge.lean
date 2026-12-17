module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt efa9a94fb041; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Wiener.profile
--   Wiener.sharp
--   Wiener.path
--   Wiener.Vec
--   Wiener.stationary

theorem Wiener.optimal :
    ∀ (n : ℕ) (A : ℝ),
      0 ≤ A →
        A ≤ ↑n + 1 →
          ∃ t d,
            Wiener.profile A t d ∧
              Wiener.sharp n A (Wiener.path d) ∧
                ∀ (u v : Wiener.Vec n), Wiener.profile A u v → Wiener.path v ≤ Wiener.path d := by
  sorry

theorem Wiener.recurrence :
    ∀ (n : ℕ),
      0 < n →
        ∀ (A : ℝ),
          0 < A →
            A < ↑n + 1 →
              ∃ t d l,
                Wiener.stationary A t d l ∧
                  Wiener.sharp n A (Wiener.path d) ∧
                    ∀ (u v : Wiener.Vec n) (m : ℝ), Wiener.stationary A u v m → u = t ∧ v = d ∧ m = l := by
  sorry

end