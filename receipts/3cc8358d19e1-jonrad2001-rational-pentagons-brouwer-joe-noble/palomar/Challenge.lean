module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3cc8358d19e1; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   RationalPentagons.InT
--   RationalPentagons.graph
--   RationalPentagons.SymmetricFive
--   RationalPentagons.OddInert
--   RationalPentagons.SevenClass
--   RationalPentagons.realPoint

theorem RationalPentagons.brouwer_joe_noble :
    ∀ (t : ℕ),
      RationalPentagons.InT t → UnitDistanceSpace.oddGirth (RationalPentagons.graph t) = 5 := by
  sorry

theorem RationalPentagons.symmetric_twice_odd :
    ∀ {m : ℕ}, Odd m → RationalPentagons.SymmetricFive (2 * m) := by
  sorry

theorem RationalPentagons.rational_odd_girth :
    ∀ {t : ℚ},
      0 < t →
        UnitDistanceSpace.oddGirth (InducedCycles.distanceGraph ℚ 3 t) =
          if Even (padicValRat 2 t) then ⊤ else if RationalPentagons.OddInert t then 5 else 3 := by
  sorry

theorem RationalPentagons.rational_induced_lengths :
    ∀ {t : ℚ},
      0 < t →
        ∀ (n : ℕ),
          InducedCycles.HasInducedCycle (InducedCycles.distanceGraph ℚ 3 t) n ↔
            if RationalPentagons.SevenClass t then False
            else if Even (padicValRat 2 t) then 4 ≤ n ∧ Even n else if RationalPentagons.OddInert t then 4 ≤ n else 3 ≤ n := by
  sorry

theorem RationalPentagons.metric_pentagon :
    ∀ {t a s : ℕ},
      t % 4 = 2 →
        a ^ 2 * s = t →
          Squarefree s →
            (∃ p, Nat.Prime p ∧ Odd p ∧ p % 3 = 2 ∧ p ∣ s) →
              (¬∃ A B C,
                    dist (RationalPentagons.realPoint A) (RationalPentagons.realPoint B) = √↑t ∧
                      dist (RationalPentagons.realPoint B) (RationalPentagons.realPoint C) = √↑t ∧
                        dist (RationalPentagons.realPoint C) (RationalPentagons.realPoint A) = √↑t) ∧
                ∃ P,
                  Function.Injective P ∧
                    (∀ (i : Fin 5),
                        dist (RationalPentagons.realPoint (P i)) (RationalPentagons.realPoint (P (i + 1))) = √↑t) ∧
                      dist (RationalPentagons.realPoint (P 2)) (RationalPentagons.realPoint (P 0)) =
                          dist (RationalPentagons.realPoint (P 2)) (RationalPentagons.realPoint (P 4)) ∧
                        have M := (1 / 2) • (P 1 + P 3);
                        dist (RationalPentagons.realPoint M) (RationalPentagons.realPoint (P 0)) =
                          dist (RationalPentagons.realPoint M) (RationalPentagons.realPoint (P 4)) := by
  sorry

theorem RationalPentagons.metric_spectrum :
    ∀ {t : ℚ},
      0 < t →
        ∀ (n : ℕ),
          (3 ≤ n ∧
              ∃ P,
                Function.Injective P ∧
                  ∀ (i j : Fin n),
                    dist (RationalPentagons.realPoint (P i)) (RationalPentagons.realPoint (P j)) = √↑t ↔
                      (↑i + 1) % n = ↑j ∨ (↑j + 1) % n = ↑i) ↔
            if RationalPentagons.SevenClass t then False
            else if Even (padicValRat 2 t) then 4 ≤ n ∧ Even n else if RationalPentagons.OddInert t then 4 ≤ n else 3 ≤ n := by
  sorry

end