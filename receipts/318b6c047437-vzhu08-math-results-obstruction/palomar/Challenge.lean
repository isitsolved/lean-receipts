module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 318b6c047437; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Tafula.triples
--   Tafula.f
--   Tafula.Fits

theorem Tafula.obstruction :
    ∀ (A : Set ℕ) {a m : ℕ},
      a ∈ A →
        ∀ {B : ℝ}, 0 ≤ B → (∀ (n : ℕ), a ≤ n → n ≤ a + m → ↑(Tafula.triples A n) ≤ B) → ↑(Tafula.triples A m) ≤ (↑m + 1) * B := by
  sorry

theorem Tafula.regularity :
    ∀ {x : ℝ},
      2 ≤ x → Tafula.f x / 4 ≤ ∫ (t : ℝ) in 1..x, Tafula.f t / t ∧ ∫ (t : ℝ) in 1..x, Tafula.f t / t ≤ 8 * Tafula.f x := by
  sorry

theorem Tafula.no_triples :
    ∀ (A : Set ℕ), ¬Tafula.Fits A Tafula.f := by
  sorry

theorem Tafula.counterexample :
    ∃ g,
      MonotoneOn g (Set.Ici 1) ∧
        (∀ (x : ℝ),
            1 ≤ x →
              0 < g x ∧
                g x ≤ x ∧
                  x * Real.log x ≤ 8 * g x ^ 3 ∧
                    IntervalIntegrable g MeasureTheory.volume 1 x ∧
                      IntervalIntegrable (fun t => g t / t) MeasureTheory.volume 1 x) ∧
          (∀ (x : ℝ), 2 ≤ x → g x / 4 ≤ ∫ (t : ℝ) in 1..x, g t / t ∧ ∫ (t : ℝ) in 1..x, g t / t ≤ 8 * g x) ∧
            ∀ (A : Set ℕ), ¬Tafula.Fits A g := by
  sorry

end