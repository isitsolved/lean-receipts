module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3c35687bad7e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ProductFour.triple
--   ProductFour.quadruple

theorem ProductFour.prescribed_labels :
    ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
      {E : ℕ → Set Ω},
      ProbabilityTheory.iIndepSet E μ →
        ∀ (S : Finset ℕ) (p : ENNReal), (∀ i ∈ S, μ (E i) = p) → μ (⋂ i ∈ S, E i) = p ^ S.card := by
  sorry

theorem ProductFour.total_mass :
    ∀ (N : ℕ) (p : ℝ), ∑ A ∈ (Finset.Icc 1 N).powerset, p ^ A.card * (1 - p) ^ (N - A.card) = 1 := by
  sorry

theorem ProductFour.triple_distinct :
    ∀ (a b c : ℕ),
      1 < a → a < b → b < c → (ProductFour.triple a b c).card = if c = a * b then 6 else 7 := by
  sorry

theorem ProductFour.triple_repeat :
    ∀ (a b : ℕ),
      1 < a → 1 < b → a ≠ b → (ProductFour.triple a a b).card = if b = a * a then 4 else 5 := by
  sorry

theorem ProductFour.three_distinct_in_four :
    ∀ (a b c d : ℕ),
      1 < a → a < b → b < c → 1 < d → 7 ≤ (ProductFour.quadruple a b c d).card := by
  sorry

theorem ProductFour.squarefull_core :
    ∀ {ι : Type u_1} [inst : Fintype ι] [DecidableEq ι] (x : ι → ℕ),
      (∀ (i : ι), ∃ s t, Disjoint s t ∧ i ∈ s ∧ s.prod x = t.prod x) →
        ∀ {q : ℕ}, Nat.Prime q → q ∣ ∏ i, x i → q ^ 2 ∣ ∏ i, x i := by
  sorry

theorem ProductFour.three_cut_region :
    ∀ (x y z : ℝ),
      x + y + z = 1 →
        (1 / 7 ≤ x ∧ 1 / 7 ≤ y ∧ 1 / 7 ≤ z ∧ 3 / 7 ≤ x + y ∧ 3 / 7 ≤ x + z ∧ 3 / 7 ≤ y + z ↔
          x ∈ Set.Icc (1 / 7) (4 / 7) ∧ y ∈ Set.Icc (1 / 7) (4 / 7) ∧ z ∈ Set.Icc (1 / 7) (4 / 7)) := by
  sorry

theorem ProductFour.four_angular_slice :
    ∀ (x y : ℝ), x + y = 9 / 13 → (3 / 13 ≤ x ∧ x ≤ y ↔ x ∈ Set.Icc (3 / 13) (9 / 26)) := by
  sorry

theorem ProductFour.rational_constants :
    (2 / 3 - 1 / 3) / 2 = 1 / 6 ∧
      ((4 / 7) ^ 2 - 3 * (1 / 7) ^ 2) / (2 * 6) = 13 / 588 ∧ 9 / 26 - 3 / 13 = 3 / 26 := by
  sorry

end