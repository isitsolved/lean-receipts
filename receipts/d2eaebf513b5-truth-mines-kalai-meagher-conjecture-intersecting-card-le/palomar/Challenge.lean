module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d2eaebf513b5; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   KalaiMeagher.Intersecting

theorem KalaiMeagher.intersecting_card_le :
    ∀ {n : ℕ},
      4 ≤ n →
        ∀ {F : Finset (EarIntersectingTriangulations.Triangulation n)},
          KalaiMeagher.Intersecting F → F.card ≤ catalan (n - 3) := by
  sorry

theorem KalaiMeagher.intersecting_card_eq_iff :
    ∀ {n : ℕ},
      4 ≤ n →
        ∀ {F : Finset (EarIntersectingTriangulations.Triangulation n)},
          KalaiMeagher.Intersecting F →
            (F.card = catalan (n - 3) ↔
              ∃ e, EarIntersectingTriangulations.IsEar e ∧ EarIntersectingTriangulations.IsEarStar e F) := by
  sorry

end