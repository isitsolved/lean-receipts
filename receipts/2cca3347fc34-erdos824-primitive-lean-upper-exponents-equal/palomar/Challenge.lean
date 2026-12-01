module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2cca3347fc34; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos824Primitive.PowerBound
--   Erdos824Primitive.maxCoordinate
--   Erdos824Primitive.PairFamily

theorem Erdos824Primitive.upper_exponents_equal :
    ∀ (A : ℕ → Prop),
      (∀ ⦃u n : ℕ⦄, u ∣ n → A n → A u) →
        {r | 0 ≤ r ∧ ∀ (s : ℝ), r < s → Erdos824Primitive.PowerBound (fun p => Erdos824Primitive.maxCoordinate ↑p) s} =
          {r | 0 ≤ r ∧ ∀ (s : ℝ), r < s → Erdos824Primitive.PowerBound (fun p => Erdos824Primitive.maxCoordinate ↑p) s} := by
  sorry

theorem Erdos824Primitive.frequently_many_primitive :
    ∀ (A : ℕ → Prop),
      (∀ ⦃u n : ℕ⦄, u ∣ n → A n → A u) →
        ∀ {r s : ℝ},
          0 ≤ r →
            r < s →
              ¬Erdos824Primitive.PowerBound (fun p => Erdos824Primitive.maxCoordinate ↑p) s →
                ∀ (N : ℕ), ∃ X, N ≤ X ∧ ∃ T, (∀ p ∈ T, Erdos824Primitive.maxCoordinate ↑p ≤ X) ∧ ↑X ^ r < ↑T.card := by
  sorry

theorem Erdos824Primitive.finite_count_bound :
    ∀ (A : ℕ → Prop),
      (∀ ⦃u n : ℕ⦄, u ∣ n → A n → A u) →
        ∀ {s t : ℝ},
          0 < s →
            s < t →
              1 < t →
                ∃ C,
                  0 < C ∧
                    ∀ (X : ℕ),
                      0 < X →
                        ∀ (T : Finset (Erdos824Primitive.PairFamily A)),
                          (∀ p ∈ T, Erdos824Primitive.maxCoordinate ↑p ≤ X) →
                            ∃ S,
                              (∀ p ∈ S, Erdos824Primitive.maxCoordinate ↑p ≤ X) ∧
                                ↑T.card ≤ ↑X ^ (2 * s) * Real.exp (C * ↑S.card ^ (t - s)) := by
  sorry

theorem Erdos824Primitive.eventually_superpolylog_primitive :
    ∀ (A : ℕ → Prop),
      (∀ ⦃u n : ℕ⦄, u ∣ n → A n → A u) →
        (∀ (ε : ℝ),
            0 < ε →
              ∀ᶠ (X : ℕ) in Filter.atTop, ∃ T, (∀ p ∈ T, Erdos824Primitive.maxCoordinate ↑p ≤ X) ∧ ↑X ^ (2 - ε) < ↑T.card) →
          ∀ (K : ℝ),
            0 ≤ K →
              ∀ᶠ (X : ℕ) in Filter.atTop, ∃ S, (∀ p ∈ S, Erdos824Primitive.maxCoordinate ↑p ≤ X) ∧ Real.log ↑X ^ K < ↑S.card := by
  sorry

end