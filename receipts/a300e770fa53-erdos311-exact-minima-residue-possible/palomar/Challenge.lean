module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a300e770fa53; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ReciprocalMinimum.total
--   ReciprocalMinimum.options
--   ReciprocalMinimum.expand
--   ReciprocalMinimum.sieve
--   ReciprocalMinimum.computed
--   ReciprocalMinimum.gap
--   ReciprocalMinimum.common
--   ReciprocalMinimum.denominators
--   ReciprocalMinimum.witness.contains
--   ReciprocalMinimum.witness.toFinset

theorem ReciprocalMinimum.residue_possible :
    ∀ (p : ℕ) (pick : ℕ → Bool) (ds : List ℕ),
      ReciprocalMinimum.total pick ds % p ∈ ReciprocalMinimum.options p ds := by
  sorry

theorem ReciprocalMinimum.expand_complete :
    ∀ {t bound offset stride p : ℕ},
      t ≤ bound →
        0 < stride →
          0 < p →
            ∀ (old allowed : List ℕ),
              t % stride ∈ old →
                (t + offset) % p ∈ allowed → t % (stride * p) ∈ ReciprocalMinimum.expand bound offset stride p old allowed := by
  sorry

theorem ReciprocalMinimum.sieve_complete :
    ∀ {t bound offset : ℕ},
      t ≤ bound →
        ∀ (ds ps : List ℕ) (stride : ℕ) (old : List ℕ),
          0 < stride →
            t % stride ∈ old →
              (∀ p ∈ ps, 0 < p ∧ (t + offset) % p ∈ ReciprocalMinimum.options p ds) →
                t < stride * ps.prod → t ∈ ReciprocalMinimum.sieve bound offset ds ps stride old := by
  sorry

theorem ReciprocalMinimum.finite_sieve :
    ReciprocalMinimum.computed = [ReciprocalMinimum.gap, 2 * ReciprocalMinimum.gap] ∨
      ReciprocalMinimum.computed = [2 * ReciprocalMinimum.gap, ReciprocalMinimum.gap] := by
  sorry

theorem ReciprocalMinimum.near_one :
    ∀ (pick : ℕ → Bool),
      ReciprocalMinimum.common - ReciprocalMinimum.gap ≤ ReciprocalMinimum.total pick ReciprocalMinimum.denominators →
        ReciprocalMinimum.total pick ReciprocalMinimum.denominators ≤ ReciprocalMinimum.common + ReciprocalMinimum.gap →
          ReciprocalMinimum.total pick ReciprocalMinimum.denominators = ReciprocalMinimum.common ∨
            ReciprocalMinimum.total pick ReciprocalMinimum.denominators = ReciprocalMinimum.common + ReciprocalMinimum.gap := by
  sorry

theorem ReciprocalMinimum.attains :
    ReciprocalMinimum.total ReciprocalMinimum.witness.contains ReciprocalMinimum.denominators =
      ReciprocalMinimum.common + ReciprocalMinimum.gap := by
  sorry

theorem ReciprocalMinimum.reduced_fraction :
    ReciprocalMinimum.gap * 65852004707580 = ReciprocalMinimum.common := by
  sorry

theorem ReciprocalMinimum.scaled_sum :
    ∀ A ⊆ Finset.Icc 1 61,
      ↑(ReciprocalMinimum.total (fun d => decide (d ∈ A)) ReciprocalMinimum.denominators) =
        ↑ReciprocalMinimum.common * ∑ d ∈ A, 1 / ↑d := by
  sorry

theorem ReciprocalMinimum.gap_le_error :
    ∀ A ⊆ Finset.Icc 1 61,
      |1 - ∑ d ∈ A, 1 / ↑d| ≠ 0 → ↑ReciprocalMinimum.gap / ↑ReciprocalMinimum.common ≤ |1 - ∑ d ∈ A, 1 / ↑d| := by
  sorry

theorem ReciprocalMinimum.witness_error :
    |1 - ∑ d ∈ ReciprocalMinimum.witness.toFinset, 1 / ↑d| =
      ↑ReciprocalMinimum.gap / ↑ReciprocalMinimum.common := by
  sorry

theorem ReciprocalMinimum.delta_61 :
    sInf {x | x ≠ 0 ∧ ∃ A ⊆ Finset.Icc 1 61, x = |1 - ∑ d ∈ A, 1 / ↑d|} = 1 / 65852004707580 := by
  sorry

end