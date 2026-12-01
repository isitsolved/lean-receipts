module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a9720972a45d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Balaji2014SkewCircuits.xor2SkewCircuit.eval
--   OpenMath.Balaji2014SkewCircuits.mod3SkewCircuit
--   OpenMath.Balaji2014SkewCircuits.mod3Fn

theorem OpenMath.Balaji2014SkewCircuits.xor2_in_sk4_sanity :
    ∀ (x : Fin 2 → Bool),
      OpenMath.Balaji2014SkewCircuits.xor2SkewCircuit.eval ⟨0, ⋯⟩ x = (x 0 ^^ x 1) := by
  sorry

theorem OpenMath.Balaji2014SkewCircuits.mod3_small_n_sanity :
    (OpenMath.Balaji2014SkewCircuits.mod3SkewCircuit 1
              ⋯).layers.length =
        2 ∧
      (OpenMath.Balaji2014SkewCircuits.mod3SkewCircuit 2 ⋯).layers.length = 6 ∧
        (OpenMath.Balaji2014SkewCircuits.mod3SkewCircuit 3 ⋯).layers.length = 10 ∧
          (OpenMath.Balaji2014SkewCircuits.mod3SkewCircuit 4 ⋯).layers.length = 14 ∧
            (∀ (x : Fin 1 → Bool),
                (OpenMath.Balaji2014SkewCircuits.mod3SkewCircuit 1 ⋯).eval ⟨0, ⋯⟩ x =
                  OpenMath.Balaji2014SkewCircuits.mod3Fn x) ∧
              (∀ (x : Fin 2 → Bool),
                  (OpenMath.Balaji2014SkewCircuits.mod3SkewCircuit 2 ⋯).eval ⟨0, ⋯⟩ x =
                    OpenMath.Balaji2014SkewCircuits.mod3Fn x) ∧
                (∀ (x : Fin 3 → Bool),
                    (OpenMath.Balaji2014SkewCircuits.mod3SkewCircuit 3 ⋯).eval ⟨0, ⋯⟩ x =
                      OpenMath.Balaji2014SkewCircuits.mod3Fn x) ∧
                  ∀ (x : Fin 4 → Bool),
                    (OpenMath.Balaji2014SkewCircuits.mod3SkewCircuit 4 ⋯).eval ⟨0, ⋯⟩ x =
                      OpenMath.Balaji2014SkewCircuits.mod3Fn x := by
  sorry

end