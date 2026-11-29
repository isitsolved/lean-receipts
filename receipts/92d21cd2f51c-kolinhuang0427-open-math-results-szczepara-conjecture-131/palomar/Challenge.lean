module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 92d21cd2f51c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.SzczeparaConj131.SzczeparaConjecture131
--   OpenMath.SzczeparaConj131.Clo
--   OpenMath.SzczeparaConj131.binOp
--   OpenMath.SzczeparaConj131.IsMinimalClone
--   OpenMath.SzczeparaConj131.IsMaximalRelClone
--   OpenMath.SzczeparaConj131.InvBin
--   OpenMath.SzczeparaConj131.fixityCount

theorem OpenMath.SzczeparaConj131.szczepara_conjecture_131_false :
    ¬OpenMath.SzczeparaConj131.SzczeparaConjecture131 := by
  sorry

theorem OpenMath.SzczeparaConj131.theorem2_all_sizes_ge_7 :
    ∀ (N : ℕ),
      7 ≤ N →
        ∃ f f',
          (∀ (x : Fin N), f x x = x) ∧
            (∀ (x : Fin N), f' x x = x) ∧
              Function.Surjective (Function.uncurry f) ∧
                Function.Surjective (Function.uncurry f') ∧
                  (∀ (x y : Fin N), f' x y = f x (f (f y x) y)) ∧
                    (∀ (x y : Fin N), f x y = f' x (f' y x)) ∧
                      OpenMath.SzczeparaConj131.Clo {OpenMath.SzczeparaConj131.binOp f'} =
                          OpenMath.SzczeparaConj131.Clo {OpenMath.SzczeparaConj131.binOp f} ∧
                        OpenMath.SzczeparaConj131.IsMinimalClone
                            (OpenMath.SzczeparaConj131.Clo {OpenMath.SzczeparaConj131.binOp f}) ∧
                          OpenMath.SzczeparaConj131.IsMaximalRelClone (OpenMath.SzczeparaConj131.InvBin f) ∧
                            OpenMath.SzczeparaConj131.InvBin f' = OpenMath.SzczeparaConj131.InvBin f ∧
                              OpenMath.SzczeparaConj131.fixityCount f' + (N - 5) ^ 2 / 4 =
                                  OpenMath.SzczeparaConj131.fixityCount f ∧
                                OpenMath.SzczeparaConj131.fixityCount f ≠ OpenMath.SzczeparaConj131.fixityCount f' := by
  sorry

end