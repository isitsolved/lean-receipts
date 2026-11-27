module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 788aa4b8434f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Solution.separation :
    Statement.Separation := by
  sorry

theorem Solution.separationClosure :
    Statement.SeparationClosure := by
  sorry

theorem Solution.mainTheorem :
    Statement.MainTheorem := by
  sorry

theorem Solution.mainTheoremApprox :
    Statement.MainTheoremApprox := by
  sorry

theorem Solution.permanent_over_real :
    ∃ c,
      0 < c ∧ ∃ m₀, ∀ m ≥ m₀, ∀ (s : ℕ), Statement.Computes (Statement.perm ℝ m) s → Statement.Beyond c m s := by
  sorry

end