module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 735291ccd74e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CornerRemoval.Rect
--   CornerRemoval.editDensity
--   CornerRemoval.copyDensity
--   CornerRemoval.Cell
--   CornerRemoval.Hits
--   CornerRemoval.IsPacking
--   CornerRemoval.Pair
--   CornerRemoval.Orbit.Pattern
--   CornerRemoval.Orbit.weight
--   CornerRemoval.Orbit.patternDistance
--   CornerRemoval.Orbit.patternCopies
--   CornerRemoval.Orbit.rowPattern
--   CornerRemoval.Orbit.diagonalRep
--   CornerRemoval.Orbit.antiDiagonalRep
--   CornerRemoval.Orbit.PolynomialRemoval
--   CornerRemoval.HasPairCovers
--   CornerRemoval.distance
--   CornerRemoval.RowSpanAtMost
--   CornerRemoval.copies

theorem CornerRemoval.polynomial_removal :
    ∀ {n : ℕ},
      2 ≤ n → ∀ (M : CornerRemoval.Rect n n), (CornerRemoval.editDensity M / 9) ^ 10 ≤ CornerRemoval.copyDensity M := by
  sorry

theorem CornerRemoval.transversal_estimates :
    ∀ {n : ℕ},
      0 < n →
        ∀ (M : CornerRemoval.Rect n n) (T : Finset (CornerRemoval.Cell n n)),
          CornerRemoval.Hits M T →
            have t := ↑T.card / ↑n ^ 2;
            CornerRemoval.editDensity M ≤ t + 3 * t ^ (1 / 3) ∧ t + 3 * t ^ (1 / 3) ≤ 4 * t ^ (1 / 3) := by
  sorry

theorem CornerRemoval.packing_density :
    ∀ {n : ℕ},
      0 < n →
        ∀ (M : CornerRemoval.Rect n n),
          ∃ P,
            CornerRemoval.IsPacking M P ∧
              (∀ (Q : Finset (CornerRemoval.Pair n × CornerRemoval.Pair n)),
                  CornerRemoval.IsPacking M Q → Q.card ≤ P.card) ∧
                CornerRemoval.editDensity M ^ 3 / 256 ≤ ↑P.card / ↑n ^ 2 := by
  sorry

theorem CornerRemoval.Orbit.corner_orbit_bound :
    ∀ {n : ℕ},
      2 ≤ n →
        ∀ (Q : CornerRemoval.Orbit.Pattern),
          CornerRemoval.Orbit.weight Q = 1 ∨ CornerRemoval.Orbit.weight Q = 3 →
            ∀ (M : CornerRemoval.Rect n n),
              (↑(CornerRemoval.Orbit.patternDistance Q M) / ↑n ^ 2 / 9) ^ 10 ≤
                ↑(CornerRemoval.Orbit.patternCopies Q M).card / ↑n ^ 4 := by
  sorry

theorem CornerRemoval.Orbit.row_pattern_removal :
    ∀ {n : ℕ},
      2 ≤ n →
        ∀ (M : CornerRemoval.Rect n n) (a b : Bool),
          (↑(CornerRemoval.Orbit.patternDistance (CornerRemoval.Orbit.rowPattern a b) M) / ↑n ^ 2 / 4) ^ 8 ≤
            ↑(CornerRemoval.Orbit.patternCopies (CornerRemoval.Orbit.rowPattern a b) M).card / ↑n ^ 4 := by
  sorry

theorem CornerRemoval.Orbit.removal_except_diagonals :
    ∀ (Q : CornerRemoval.Orbit.Pattern),
      Q ≠ CornerRemoval.Orbit.diagonalRep →
        Q ≠ CornerRemoval.Orbit.antiDiagonalRep → CornerRemoval.Orbit.PolynomialRemoval Q := by
  sorry

theorem CornerRemoval.Orbit.diagonal_orbit_bound :
    ∀ {n : ℕ},
      2 ≤ n →
        ∀ (Q : CornerRemoval.Orbit.Pattern),
          Q = CornerRemoval.Orbit.diagonalRep ∨ Q = CornerRemoval.Orbit.antiDiagonalRep →
            ∀ (M : CornerRemoval.Rect n n),
              (↑(CornerRemoval.Orbit.patternDistance Q M) / ↑n ^ 2 / 14) ^ 16 ≤
                ↑(CornerRemoval.Orbit.patternCopies Q M).card / ↑n ^ 4 := by
  sorry

theorem CornerRemoval.Orbit.polynomial_removal_all_patterns :
    ∀ (Q : CornerRemoval.Orbit.Pattern),
      CornerRemoval.Orbit.PolynomialRemoval Q := by
  sorry

theorem CornerRemoval.Identity.ordered_identity_bound :
    ∀ {n : ℕ},
      2 ≤ n →
        ∀ (M : CornerRemoval.Rect n n),
          (↑(CornerRemoval.Orbit.patternDistance CornerRemoval.Orbit.diagonalRep M) / ↑n ^ 2 / 14) ^ 16 ≤
            ↑(CornerRemoval.Orbit.patternCopies CornerRemoval.Orbit.diagonalRep M).card / ↑n ^ 4 := by
  sorry

theorem CornerRemoval.interleaved_staircase_gluing :
    ∀ {n m k : ℕ} (A : CornerRemoval.Rect n n)
      (group : OrderedCorner.ClassMap n m),
      CornerRemoval.HasPairCovers A k →
        (∀ (c : Fin n), group c = none → ∀ (i : Fin n), ¬A i c) →
          (∀ (a b : Fin n), a ≤ b → group a = group b → ∀ (i : Fin n), A i a → A i b) →
            ↑(CornerRemoval.distance A) ≤ 3 * ↑m * ↑n * √(↑k * ↑n) := by
  sorry

theorem CornerRemoval.span_one_copy_count :
    ∀ {r n : ℕ} (M : CornerRemoval.Rect r n),
      CornerRemoval.RowSpanAtMost M 1 → (CornerRemoval.copies M).card ≤ n.choose 2 := by
  sorry

theorem CornerRemoval.span_one_removal :
    ∀ {n : ℕ} (M : CornerRemoval.Rect n n),
      2 ≤ n →
        CornerRemoval.RowSpanAtMost M 1 → ↑(CornerRemoval.distance M) ≤ 9 * ↑n ^ 2 * (↑(n.choose 2) / ↑n ^ 4) ^ (1 / 10) := by
  sorry

theorem CornerRemoval.bounded_span_copy_count :
    ∀ {r n : ℕ} (M : CornerRemoval.Rect r n) (h : ℕ),
      CornerRemoval.RowSpanAtMost M h → (CornerRemoval.copies M).card ≤ (h + 1) ^ 2 / 4 * n.choose 2 := by
  sorry

theorem CornerRemoval.bounded_span_removal_pow :
    ∀ {n : ℕ} (M : CornerRemoval.Rect n n),
      2 ≤ n →
        ∀ (h : ℕ),
          CornerRemoval.RowSpanAtMost M h →
            (CornerRemoval.editDensity M / 9) ^ 10 ≤ ↑((h + 1) ^ 2 / 4 * n.choose 2) / ↑n ^ 4 := by
  sorry

theorem CornerRemoval.removal_from_copy_transversal :
    ∀ {n : ℕ} (M : CornerRemoval.Rect n n),
      0 < n →
        CornerRemoval.editDensity M ≤
          ↑(CornerRemoval.copies M).card / ↑n ^ 2 + 3 * (↑(CornerRemoval.copies M).card / ↑n ^ 2) ^ (1 / 3) := by
  sorry

theorem CornerRemoval.removal_le_columns_mul_copies :
    ∀ {r n : ℕ} (M : CornerRemoval.Rect r n),
      CornerRemoval.distance M ≤ n * (CornerRemoval.copies M).card := by
  sorry

end