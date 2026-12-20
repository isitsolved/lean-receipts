module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 045de3dafcdc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem CodeSupport.uniform_twenty_five :
    ∀ {Q : A49.Op 7},
      OqpA49.IsQuantumCode 7 25 Q → ∀ (i j : Fin 7), OqpA49.blochNormSq Q 25 i = OqpA49.blochNormSq Q 25 j := by
  sorry

theorem CodeSupport.pair_space_25 :
    ∀ {P : A49.Op 7},
      OqpA49.IsQuantumCode 7 25 P →
        ∀ {i j : Fin 7},
          i ≠ j →
            ∃ S,
              16 ≤ Module.finrank ℂ ↥S ∧
                ∀ x ∈ S,
                  ∀ (p : Fin 4),
                    Matrix.mulVec (A49.missing i P (A49.response P 25 i)) (Matrix.mulVec (A49.gate j p) x) = 0 ∧
                      Matrix.mulVec (A49.missing j P (A49.response P 25 j)) (Matrix.mulVec (A49.gate i p) x) = 0 := by
  sorry

theorem CodeSupport.occupied_bounds73 :
    ∀ {P : A49.Op 7},
      OqpA49.IsQuantumCode 7 25 P →
        73 ≤ (A49.occupied P).card ∧
          ∀ (i : Fin 7), 18 ≤ (A49.occupied P ∩ Finset.image (A49.toggle i) (A49.occupied P)).card := by
  sorry

end