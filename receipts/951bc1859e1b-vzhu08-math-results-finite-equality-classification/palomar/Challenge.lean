module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 951bc1859e1b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   StrongFKG.Level
--   StrongFKG.MonotoneLevel
--   StrongFKG.labelMass
--   StrongFKG.Level.branch
--   StrongFKG.totalGap
--   StrongFKG.influential
--   StrongFKG.topOr
--   StrongFKG.Level.bottom
--   StrongFKG.Level.top

theorem StrongFKG.finite_equality_classification :
    ∀ (k : ℕ) (ps : List ℝ) (F : List Bool → StrongFKG.Level k),
      (∀ p ∈ ps, 0 < p ∧ p < 1) →
        StrongFKG.MonotoneLevel F →
          have s := fun i => StrongFKG.labelMass ps F (StrongFKG.Level.branch i);
          (∀ (i j : Fin k),
              i ≠ j →
                0 < s i →
                  0 < s j →
                    (StrongFKG.totalGap ps F = 0 ↔
                      (∀ (a : Fin k), a ≠ i → a ≠ j → s a = 0) ∧
                        ∀ (t : ℕ),
                          ¬(StrongFKG.influential ps.length (StrongFKG.topOr F i) t ∧
                              StrongFKG.influential ps.length (StrongFKG.topOr F j) t))) ∧
            ((∀ (i j : Fin k), i ≠ j → s i = 0 ∨ s j = 0) →
              (StrongFKG.totalGap ps F = 0 ↔
                StrongFKG.labelMass ps F StrongFKG.Level.bottom * StrongFKG.labelMass ps F StrongFKG.Level.top = 0)) := by
  sorry

end