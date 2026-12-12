module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 195c67ad9a71; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem BorsukEightDimensionalCover.borsuk_partition :
    ∀ (A : Set (EuclideanSpace ℝ (Fin 8))),
      Bornology.IsBounded A →
        0 < Metric.diam A →
          ∃ P,
            ⋃ i, P i = A ∧
              (Pairwise fun i j => Disjoint (P i) (P j)) ∧
                ∀ (i : Fin 86), Metric.diam (P i) ^ 2 ≤ 599677 / 600000 * Metric.diam A ^ 2 := by
  sorry

theorem BorsukEightDimensionalCover.borsuk_partition_diam_lt :
    ∀ (A : Set (EuclideanSpace ℝ (Fin 8))),
      Bornology.IsBounded A →
        0 < Metric.diam A →
          ∃ P, ⋃ i, P i = A ∧ (Pairwise fun i j => Disjoint (P i) (P j)) ∧ ∀ (i : Fin 86), Metric.diam (P i) < Metric.diam A := by
  sorry

end