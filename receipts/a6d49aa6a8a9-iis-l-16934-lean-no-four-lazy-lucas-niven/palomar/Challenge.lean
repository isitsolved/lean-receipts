module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a6d49aa6a8a9; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   LazyLucas.IsNiven
--   LazyLucas.weight
--   LazyLucas.canonicalWord
--   LazyLucas.noDoubleZero
--   LazyLucas.mask
--   LazyLucas.digits

theorem LazyLucas.no_four_lazy_lucas_niven :
    ∀ (n : ℕ),
      1 ≤ n → ¬(LazyLucas.IsNiven n ∧ LazyLucas.IsNiven (n + 1) ∧ LazyLucas.IsNiven (n + 2) ∧ LazyLucas.IsNiven (n + 3)) := by
  sorry

theorem LazyLucas.source_word :
    ∀ (n : ℕ),
      LazyLucas.weight (LazyLucas.canonicalWord n) = n ∧
        LazyLucas.noDoubleZero (LazyLucas.canonicalWord n) ∧
          (∀ (w : List Bool), LazyLucas.weight w = n → LazyLucas.mask (LazyLucas.canonicalWord n) ≤ LazyLucas.mask w) ∧
            List.count true (LazyLucas.canonicalWord n) = LazyLucas.digits n := by
  sorry

theorem LazyLucas.maximum_count :
    ∀ {n : ℕ} {w : List Bool}, LazyLucas.weight w = n → List.count true w ≤ LazyLucas.digits n := by
  sorry

end