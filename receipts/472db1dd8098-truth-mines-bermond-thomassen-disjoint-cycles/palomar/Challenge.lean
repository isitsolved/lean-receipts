module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 472db1dd8098; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BermondThomassenDisjointCycles.ValidOutDegreeThreshold
--   BermondThomassenDisjointCycles.Digraph
--   BermondThomassenDisjointCycles.bermondThomassenNumber

theorem BermondThomassenDisjointCycles.validOutDegreeThreshold_iff_univ :
    ∀ (k d : ℕ),
      BermondThomassenDisjointCycles.ValidOutDegreeThreshold k d ↔
        ∀ (V : Type) [inst : Fintype V] [Nonempty V] (D : BermondThomassenDisjointCycles.Digraph V),
          (∀ (v : V), d ≤ D.outDegree v) → D.HasDisjointCycles k := by
  sorry

theorem BermondThomassenDisjointCycles.bermondThomassenNumber_one :
    BermondThomassenDisjointCycles.bermondThomassenNumber 1 = 1 := by
  sorry

theorem BermondThomassenDisjointCycles.validOutDegreeThreshold_two_three :
    BermondThomassenDisjointCycles.ValidOutDegreeThreshold
      2 3 := by
  sorry

theorem BermondThomassenDisjointCycles.bermondThomassenNumber_two :
    BermondThomassenDisjointCycles.bermondThomassenNumber 2 = 3 := by
  sorry

theorem BermondThomassenDisjointCycles.validOutDegreeThreshold_three_five :
    BermondThomassenDisjointCycles.ValidOutDegreeThreshold
      3 5 := by
  sorry

theorem BermondThomassenDisjointCycles.bermondThomassenNumber_three :
    BermondThomassenDisjointCycles.bermondThomassenNumber 3 =
      5 := by
  sorry

theorem BermondThomassenDisjointCycles.validOutDegreeThreshold_four_sixteen :
    BermondThomassenDisjointCycles.ValidOutDegreeThreshold
      4 16 := by
  sorry

theorem BermondThomassenDisjointCycles.bermondThomassenNumber_four_le_sixteen :
    BermondThomassenDisjointCycles.bermondThomassenNumber
        4 ≤
      16 := by
  sorry

theorem BermondThomassenDisjointCycles.validOutDegreeThreshold_five_twentytwo :
    BermondThomassenDisjointCycles.ValidOutDegreeThreshold
      5 22 := by
  sorry

theorem BermondThomassenDisjointCycles.bermondThomassenNumber_five_le_twentytwo :
    BermondThomassenDisjointCycles.bermondThomassenNumber
        5 ≤
      22 := by
  sorry

theorem BermondThomassenDisjointCycles.validOutDegreeThreshold_thirteen_mul :
    ∀ (k : ℕ),
      1 ≤ k → BermondThomassenDisjointCycles.ValidOutDegreeThreshold k (13 * k) := by
  sorry

theorem BermondThomassenDisjointCycles.bermondThomassenNumber_le_thirteen_mul :
    ∀ (k : ℕ),
      1 ≤ k → BermondThomassenDisjointCycles.bermondThomassenNumber k ≤ 13 * k := by
  sorry

theorem BermondThomassenDisjointCycles.validOutDegreeThreshold_bermondThomassenNumber_all :
    ∀ (k : ℕ),
      1 ≤ k →
        BermondThomassenDisjointCycles.ValidOutDegreeThreshold k (BermondThomassenDisjointCycles.bermondThomassenNumber k) := by
  sorry

theorem BermondThomassenDisjointCycles.bermondThomassenNumber_bounds :
    ∀ (k : ℕ),
      1 ≤ k →
        2 * k - 1 ≤ BermondThomassenDisjointCycles.bermondThomassenNumber k ∧
          BermondThomassenDisjointCycles.bermondThomassenNumber k ≤ 13 * k := by
  sorry

end