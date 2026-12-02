module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3aac32764765; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ParityPalettes.legal
--   ParityPalettes.crossRows
--   ParityPalettes.sameAt
--   ParityPalettes.hasShared
--   ParityPalettes.validWord
--   ParityPalettes.respects

theorem ParityPalettes.forcedPair35 :
    ∀ (left right : ℕ) (a b : Fin 4),
      ParityPalettes.legal 18 left = true →
        ParityPalettes.legal 17 right = true →
          left < 4 ^ 18 →
            right < 4 ^ 17 →
              ∃ r ∈ ParityPalettes.crossRows 35,
                ParityPalettes.sameAt 35 left false r = true ∧ ParityPalettes.sameAt 35 right true r = true ∨
                  ParityPalettes.hasShared 35 left false a true r = true ∧
                      ParityPalettes.hasShared 35 right true b false r = true ∨
                    ParityPalettes.hasShared 35 left false a false r = true ∧
                      ParityPalettes.hasShared 35 right true b true r = true := by
  sorry

theorem ParityPalettes.forcedPair37 :
    ∀ (left right : ℕ),
      ParityPalettes.legal 19 left = true →
        ParityPalettes.legal 18 right = true →
          left < 4 ^ 19 →
            right < 4 ^ 18 →
              ∃ row ∈ ParityPalettes.crossRows 37,
                ParityPalettes.sameAt 37 left false row = true ∧ ParityPalettes.sameAt 37 right true row = true := by
  sorry

theorem ParityPalettes.witness34 :
    ∃ w,
      ParityPalettes.validWord w 34 = true ∧ ParityPalettes.respects w 34 [0, 1, 2, 3] [0, 4, 5, 6] = true := by
  sorry

theorem ParityPalettes.witness36 :
    ∃ w,
      ParityPalettes.validWord w 36 = true ∧ ParityPalettes.respects w 36 [0, 1, 2, 3] [4, 5, 6, 7] = true := by
  sorry

end