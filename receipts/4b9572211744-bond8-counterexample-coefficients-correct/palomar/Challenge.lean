module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4b9572211744; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Bond8.difference
--   Bond8.realPoly
--   Bond8.Graph
--   Bond8.valid
--   Bond8.contained
--   Bond8.componentDifference

theorem Bond8.coefficients_correct :
    Bond8.difference = [8, 82, 271, 396, 271, 82, 8] := by
  sorry

theorem Bond8.witness_does_not_split :
    ¬Polynomial.Splits (RingHom.id ℝ) (Bond8.realPoly Bond8.difference) := by
  sorry

theorem Bond8.not_all_spanning_pairs_split :
    ¬∀ (a b h k : Bond8.Graph),
        Bond8.valid 3 a →
          Bond8.valid 5 b →
            Bond8.valid 3 h →
              Bond8.valid 5 k →
                Bond8.contained h a →
                  Bond8.contained k b →
                    Polynomial.Splits (RingHom.id ℝ) (Bond8.realPoly (Bond8.componentDifference a b h k)) := by
  sorry

end