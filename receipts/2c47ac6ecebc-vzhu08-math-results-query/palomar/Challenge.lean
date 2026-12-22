module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2c47ac6ecebc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem PairLaw.query :
    ∀ (r Q L A G : ℝ),
      0 ≤ r →
        (∀ (t : ℝ), 0 ≤ Q - 2 * t * L + t ^ 2) →
          Q ≤ 4 * r ^ 2 → -r ≤ A - G → A - G ≤ r → -3 * r ≤ L + A - G ∧ L + A - G ≤ 3 * r := by
  sorry

theorem PairLaw.packing :
    ∀ (s d e u v b : ℝ),
      0 < s → 31 * s < d → 2 * d ≤ e → u ≤ 3 * s → v ≤ 3 * s → e - b ≤ 4 * (u + v) → 38 * s < b := by
  sorry

end