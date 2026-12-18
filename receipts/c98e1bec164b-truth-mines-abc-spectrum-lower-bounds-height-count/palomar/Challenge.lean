module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c98e1bec164b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem AbcSpectrum.height_count :
    ∀ (r : ℝ),
      0 < r →
        0.85172 * Real.exp (-0.89510) * r ^ 2 < 16 →
          ∀ᶠ (H : ℝ) in Filter.atTop,
            ∀ (L U : ℝ),
              0 ≤ L →
                0 ≤ U →
                  L + U ≤ r * √H / Real.log H →
                    Real.exp U <
                      ↑{t |
                            0 < t.1 ∧
                              0 < t.2.1 ∧
                                t.1 + t.2.1 = t.2.2 ∧
                                  t.1.Coprime t.2.1 ∧
                                    H / 2 < Real.log ↑t.2.2 ∧
                                      Real.log ↑t.2.2 ≤ H ∧
                                        Real.log ↑(UniqueFactorizationMonoid.radical (t.1 * t.2.1 * t.2.2)) + L <
                                          Real.log ↑t.2.2}.ncard := by
  sorry

theorem AbcSpectrum.abc_hits_count_67807 :
    ∀ᶠ (Y : ℝ) in Filter.atTop,
      Real.exp (6.7807 * √(Real.log Y) / Real.log (Real.log Y)) <
        ↑{t |
              0 < t.1 ∧
                0 < t.2.1 ∧
                  t.1 + t.2.1 = t.2.2 ∧
                    t.1.Coprime t.2.1 ∧
                      √Y < ↑t.2.2 ∧ ↑t.2.2 ≤ Y ∧ UniqueFactorizationMonoid.radical (t.1 * t.2.1 * t.2.2) < t.2.2}.ncard := by
  sorry

theorem AbcSpectrum.infinitely_many_exceptional_67807 :
    {c |
        3 ≤ c ∧
          ∃ a b,
            0 < a ∧
              0 < b ∧
                a + b = c ∧
                  a.Coprime b ∧
                    ↑(UniqueFactorizationMonoid.radical (a * b * c)) *
                        Real.exp (6.7807 * √(Real.log ↑c) / Real.log (Real.log ↑c)) <
                      ↑c}.Infinite := by
  sorry

end