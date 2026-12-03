module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 40275a84c078; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Goller2012MonotoneHybridQpmp.varU
--   OpenMath.Goller2012MonotoneHybridQpmp.varV
--   OpenMath.Goller2012MonotoneHybridQpmp.eval
--   OpenMath.Goller2012MonotoneHybridQpmp.Phi
--   OpenMath.Goller2012MonotoneHybridQpmp.varS
--   OpenMath.Goller2012MonotoneHybridQpmp.varR
--   OpenMath.Goller2012MonotoneHybridQpmp.dirSuc

theorem OpenMath.Goller2012MonotoneHybridQpmp.sanity_sharp_threshold_all_k :
    ∀ (k : ℕ),
      have gSat :=
        Function.update (Function.update (fun x => 0) (OpenMath.Goller2012MonotoneHybridQpmp.varU 0) 3)
          (OpenMath.Goller2012MonotoneHybridQpmp.varV 0) (3 + 2 ^ k);
      have gUnsat :=
        Function.update (Function.update (fun x => 0) (OpenMath.Goller2012MonotoneHybridQpmp.varU 0) 3)
          (OpenMath.Goller2012MonotoneHybridQpmp.varV 0) (3 + 2 ^ k - 1);
      OpenMath.Goller2012MonotoneHybridQpmp.eval gSat 0 (OpenMath.Goller2012MonotoneHybridQpmp.Phi k) ∧
        ¬OpenMath.Goller2012MonotoneHybridQpmp.eval gUnsat 0 (OpenMath.Goller2012MonotoneHybridQpmp.Phi k) := by
  sorry

theorem OpenMath.Goller2012MonotoneHybridQpmp.sanity_dirSuc_failure_when_non_adjacent :
    ∀ (g : ℕ → ℕ) (w₀ : ℕ),
      g OpenMath.Goller2012MonotoneHybridQpmp.varS = g OpenMath.Goller2012MonotoneHybridQpmp.varR + 2 →
        ¬OpenMath.Goller2012MonotoneHybridQpmp.eval g w₀ OpenMath.Goller2012MonotoneHybridQpmp.dirSuc := by
  sorry

end