module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 56993cf756bc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   DMatch.Spectrum.Possible
--   DMatch.Spectrum.Tight
--   DMatch.Spectrum.Real

theorem DMatch.Spectrum.fullSpectrum :
    ∀ {d p : Nat},
      1 ≤ d →
        1 ≤ p →
          ∀ (q : Nat) (z : Int),
            (DMatch.Spectrum.Possible d p q z ↔ ↑(DMatch.gapValue d p q) ≤ z) ∧
              (DMatch.Spectrum.Tight d p q z ↔ ↑(DMatch.gapValue d p q) ≤ z) := by
  sorry

theorem DMatch.Spectrum.orderCriterion :
    ∀ {d p : Nat},
      1 ≤ d →
        1 ≤ p →
          ∀ (q n : Nat),
            (∃ m r G, DMatch.Spectrum.Real G d p q m r ∧ 2 ≤ r) ↔ n % 2 = q % 2 ∧ 2 * (DMatch.gapValue d p q + 2) + q ≤ n := by
  sorry

end