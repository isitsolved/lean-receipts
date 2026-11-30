module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 664f92a27d87; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CdIndex.IsCdIndex
--   CdIndex.Conjecture1For
--   CdIndex.Conjecture1
--   CdIndex.StrictlyBetterBalanced
--   CdIndex.beta
--   CdIndex.Conjecture3
--   CdIndex.SpecialCase
--   CdIndex.Conjecture2
--   CdIndex.decrements
--   CdIndex.merges

theorem CdIndex.existsUnique_isCdIndex :
    ∀ (n : ℕ), 1 ≤ n → ∃! Φ, CdIndex.IsCdIndex n Φ := by
  sorry

theorem CdIndex.conjecture1_2_3_5_false :
    ¬CdIndex.Conjecture1For 2 3 5 := by
  sorry

theorem CdIndex.conjecture1_false :
    ¬CdIndex.Conjecture1 := by
  sorry

theorem CdIndex.strictlyBetterBalanced_5_5_4_6 :
    CdIndex.StrictlyBetterBalanced 5 5 4 6 := by
  sorry

theorem CdIndex.beta_0_5_0_7_5_lt :
    CdIndex.beta [0, 5, 0, 7, 5] < CdIndex.beta [0, 4, 0, 7, 6] := by
  sorry

theorem CdIndex.conjecture3_false :
    ¬CdIndex.Conjecture3 := by
  sorry

theorem CdIndex.specialCase_false :
    ¬CdIndex.SpecialCase := by
  sorry

theorem CdIndex.beta_14_2_8_0_3_lt :
    CdIndex.beta [14, 2, 8, 0, 3] < CdIndex.beta [14, 3, 8, 0, 2] := by
  sorry

theorem CdIndex.conjecture2_false :
    ¬CdIndex.Conjecture2 := by
  sorry

theorem CdIndex.beta_rec :
    ∀ (M : List ℕ),
      M ≠ [] →
        M ≠ [0] →
          CdIndex.beta M =
            (List.map CdIndex.beta (CdIndex.decrements M)).sum + (List.map CdIndex.beta (CdIndex.merges M)).sum := by
  sorry

theorem CdIndex.beta_2_j_2_2_2_lt :
    ∀ (j : ℕ), 3 ≤ j → CdIndex.beta [2, j, 2, 2, 2] < CdIndex.beta [2, 2, j, 2, 2] := by
  sorry

theorem CdIndex.beta_2_2_2_j_2_lt :
    ∀ (j : ℕ), 3 ≤ j → CdIndex.beta [2, 2, 2, j, 2] < CdIndex.beta [2, 2, j, 2, 2] := by
  sorry

theorem CdIndex.beta_j_2_8_0_3_lt :
    ∀ (j : ℕ), 14 ≤ j → CdIndex.beta [j, 2, 8, 0, 3] < CdIndex.beta [j, 3, 8, 0, 2] := by
  sorry

theorem CdIndex.beta_0_5_0_j_5_lt :
    ∀ (j : ℕ), 7 ≤ j → CdIndex.beta [0, 5, 0, j, 5] < CdIndex.beta [0, 4, 0, j, 6] := by
  sorry

theorem CdIndex.conjecture1_2_j_5_false :
    ∀ (j : ℕ), 3 ≤ j → ¬CdIndex.Conjecture1For 2 j 5 := by
  sorry

end