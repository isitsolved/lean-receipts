module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 684399bd1bf5; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SidonDistinctDistanceConstant.IsPositiveSidonSet
--   SidonDistinctDistanceConstant.IsPositiveSidonFinset
--   SidonDistinctDistanceConstant.finsetReciprocalSum
--   SidonDistinctDistanceConstant.sidonReciprocalSum
--   SidonDistinctDistanceConstant.distinctDistanceConstant
--   SidonDistinctDistanceConstant.doublingCompletion

theorem SidonDistinctDistanceConstant.isPositiveSidonSet_iff_diff_inj :
    ∀ (S : Set ℕ),
      SidonDistinctDistanceConstant.IsPositiveSidonSet S ↔
        (∀ s ∈ S, 1 ≤ s) ∧ ∀ ⦃a b c d : ℕ⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S → a < b → c < d → b - a = d - c → a = c ∧ b = d := by
  sorry

theorem SidonDistinctDistanceConstant.finsetReciprocalSum_le_certified_bound :
    ∀ (F : Finset ℕ),
      SidonDistinctDistanceConstant.IsPositiveSidonFinset F →
        SidonDistinctDistanceConstant.finsetReciprocalSum F ≤ 2189998999999 / 1000000000000 := by
  sorry

theorem SidonDistinctDistanceConstant.summable_and_sidonReciprocalSum_le :
    ∀ {S : Set ℕ},
      SidonDistinctDistanceConstant.IsPositiveSidonSet S →
        (Summable fun s => 1 / ↑↑s) ∧ SidonDistinctDistanceConstant.sidonReciprocalSum S ≤ 2189998999999 / 1000000000000 := by
  sorry

theorem SidonDistinctDistanceConstant.distinctDistanceConstant_eq_sSup_finset :
    SidonDistinctDistanceConstant.distinctDistanceConstant =
      sSup
        {x |
          ∃ F,
            SidonDistinctDistanceConstant.IsPositiveSidonFinset F ∧ x = SidonDistinctDistanceConstant.finsetReciprocalSum F} := by
  sorry

theorem SidonDistinctDistanceConstant.distinctDistanceConstant_le_certified_bound :
    SidonDistinctDistanceConstant.distinctDistanceConstant ≤
      2189998999999 / 1000000000000 := by
  sorry

theorem SidonDistinctDistanceConstant.distinctDistanceConstant_lt_two_hundred_nineteen_div_hundred :
    SidonDistinctDistanceConstant.distinctDistanceConstant <
      219 / 100 := by
  sorry

theorem SidonDistinctDistanceConstant.isPositiveSidonSet_doublingCompletion :
    ∀ {K : Finset ℕ},
      SidonDistinctDistanceConstant.IsPositiveSidonFinset K →
        ∀ (hne : K.Nonempty),
          SidonDistinctDistanceConstant.IsPositiveSidonSet
              (SidonDistinctDistanceConstant.doublingCompletion K (K.max' hne)) ∧
            (SidonDistinctDistanceConstant.doublingCompletion K (K.max' hne)).Infinite := by
  sorry

theorem SidonDistinctDistanceConstant.exists_infinite_positiveSidonSet_gt_lower_bound :
    ∃ S,
      SidonDistinctDistanceConstant.IsPositiveSidonSet S ∧
        S.Infinite ∧ 43201 / 20000 < SidonDistinctDistanceConstant.sidonReciprocalSum S := by
  sorry

theorem SidonDistinctDistanceConstant.distinctDistanceConstant_gt_lower_bound :
    43201 / 20000 <
      SidonDistinctDistanceConstant.distinctDistanceConstant := by
  sorry

end