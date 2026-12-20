module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 1f8fa0c20b87; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FibSums.diffs
--   FibSums.sums
--   FibSums.ratio
--   FibSums.nonFib
--   FibSums.fibPart
--   FibSums.Lacunary.Growth
--   FibSums.Charge.Values
--   FibSums.Charge.diff
--   FibSums.Charge.plus
--   FibSums.Charge.cost
--   FibSums.exampleSet

theorem FibSums.Gap.sharp_density :
    IsLeast
      {x |
        ∃ A,
          (∀ (n : ℕ), (FibSums.diffs (A n)).card < (FibSums.sums (A n)).card) ∧
            Filter.Tendsto (fun n => (A n).card) Filter.atTop Filter.atTop ∧
              Filter.liminf (fun n => FibSums.ratio (A n)) Filter.atTop = x}
      (1 / 2) := by
  sorry

theorem FibSums.Gap.lower_limit :
    ∀ (A : ℕ → Finset ℤ),
      (∀ (n : ℕ), (FibSums.diffs (A n)).card < (FibSums.sums (A n)).card) →
        Filter.Tendsto (fun n => (A n).card) Filter.atTop Filter.atTop →
          1 / 2 ≤ Filter.liminf (fun n => FibSums.ratio (A n)) Filter.atTop := by
  sorry

theorem FibSums.Gap.maximum_count :
    ∃ C,
      ∀ (r : ℕ),
        25 ≤ r →
          ∃ M,
            IsGreatest
                {m |
                  ∃ A, FibSums.nonFib A = r ∧ (FibSums.fibPart A).card = m ∧ (FibSums.diffs A).card < (FibSums.sums A).card}
                M ∧
              r - 18 ≤ M ∧ M ≤ r + C * (r.sqrt + 1) := by
  sorry

theorem FibSums.Gap.finite_upper :
    ∃ C,
      ∀ (A : Finset ℤ),
        (FibSums.diffs A).card < (FibSums.sums A).card →
          (FibSums.fibPart A).card ≤ FibSums.nonFib A + C * ((FibSums.nonFib A).sqrt + 1) := by
  sorry

theorem FibSums.Gap.mstd :
    ∀ {q : ℝ},
      1 < q →
        ∃ C,
          ∀ (u : ℕ → ℝ),
            FibSums.Lacunary.Growth u q →
              ∀ (I : Finset ℕ) (B : FibSums.Charge.Values),
                Disjoint (Finset.image u I) B →
                  have A := Finset.image u I ∪ B;
                  (FibSums.Charge.diff A A).card < (FibSums.Charge.plus A A).card →
                    I.card ≤ Finset.card B + C * ((Finset.card B).sqrt + 1) := by
  sorry

theorem FibSums.Gap.lacunary_gap :
    ∀ {q : ℝ},
      1 < q →
        ∃ C,
          ∀ (u : ℕ → ℝ),
            FibSums.Lacunary.Growth u q →
              ∀ (I : Finset ℕ) (B : FibSums.Charge.Values),
                Disjoint (Finset.image u I) B →
                  have A := Finset.image u I ∪ B;
                  I.card ^ 2 + 2 * I.card * Finset.card B + 2 * (FibSums.Charge.plus A A).card ≤
                    3 * Finset.card B ^ 2 + 2 * (FibSums.Charge.diff A A).card +
                      C * (I.card + FibSums.Charge.cost (Finset.card B)) := by
  sorry

theorem FibSums.exact_counts :
    ∀ (n : ℕ),
      4 ≤ n →
        (FibSums.exampleSet n).card = 2 * n + 24 ∧
          (FibSums.fibPart (FibSums.exampleSet n)).card = n + 3 ∧
            FibSums.nonFib (FibSums.exampleSet n) = n + 21 ∧
              (FibSums.sums (FibSums.exampleSet n)).card = (FibSums.diffs (FibSums.exampleSet n)).card + 1 := by
  sorry

theorem FibSums.all_r :
    ∀ (r : ℕ),
      25 ≤ r →
        ∃ A, FibSums.nonFib A = r ∧ (FibSums.fibPart A).card = r - 18 ∧ (FibSums.sums A).card = (FibSums.diffs A).card + 1 := by
  sorry

theorem FibSums.half_limit :
    ∃ A,
      (∀ (n : ℕ), (FibSums.sums (A n)).card > (FibSums.diffs (A n)).card) ∧
        Filter.Tendsto (fun n => (A n).card) Filter.atTop Filter.atTop ∧
          Filter.Tendsto (fun n => FibSums.ratio (A n)) Filter.atTop (nhds (1 / 2)) := by
  sorry

theorem FibSums.symmetric_extension :
    ∀ (E : Finset ℤ),
      E.Nonempty →
        (∀ x ∈ E, 6 - x ∈ E) →
          0 ∉ FibSums.sums E →
            E ⊆ FibSums.diffs E → (FibSums.sums (insert 0 E)).card = (FibSums.diffs (insert 0 E)).card + 1 := by
  sorry

theorem FibSums.excess_one :
    ∀ (n : ℕ),
      4 ≤ n → (FibSums.sums (FibSums.exampleSet n)).card = (FibSums.diffs (FibSums.exampleSet n)).card + 1 := by
  sorry

theorem FibSums.size_bounds :
    ∀ (n : ℕ),
      (FibSums.exampleSet n).card ≤ 2 * n + 24 ∧ ∃ S ⊆ FibSums.exampleSet n, S.card = n ∧ ∀ x ∈ S, ∃ i, x = ↑(Nat.fib i) := by
  sorry

theorem FibSums.star_deficit :
    ∀ (d h N : ℕ),
      h ≤ d → (d - h) * (h - 2) ≤ N → d * (d - 2 * h) ≤ 2 * N → (d - h) ^ 2 ≤ 8 * N + 256 := by
  sorry

theorem FibSums.difference_gap :
    ∀ (m r u p t w e s d : ℤ),
      m ^ 2 + 2 * m * r - r ^ 2 - w - e ≤ d →
        2 * s ≤ (m + r) * (m + r + 1) - 2 * p - 2 * t →
          w ≤ 2 * u + e → u ≤ t → 2 * u ≤ 2 * p + r → (m - r) * (m + 3 * r) ≤ 2 * (d - s) + m + 2 * r + 4 * e := by
  sorry

end