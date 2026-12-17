module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 41cf9d1885a5; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Plane.CNF
--   Plane.planeMap
--   Plane.trueQ

theorem Plane.reduction :
    ∀ {m k c : ℕ} (f : Plane.CNF m k c), Function.Surjective (Plane.planeMap f) ↔ Plane.trueQ f := by
  sorry

theorem Plane.gap :
    ∀ {m k c : ℕ} (f : Plane.CNF m k c),
      ¬Plane.trueQ f → ∃ Y, 1 < Y ∧ Y < 2 ∧ ∀ (t : ℝ), 0 < t → t < (1 / 2) ^ m / 4 → (Y, t) ∉ Set.range (Plane.planeMap f) := by
  sorry

end