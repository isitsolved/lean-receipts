module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8061c710b188; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SixPoint.EdgeWeights
--   SixPoint.moment
--   SixPoint.unpack
--   SixPoint.readings
--   SixPoint.witnessEdges

theorem SixPoint.edge_bound :
    ∀ {R : Type} [inst : Lean.Grind.CommRing R] [inst_1 : LE R] [inst_2 : LT R] [Std.LawfulOrderLT R]
      [inst_4 : Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] (w : SixPoint.EdgeWeights R),
      124 * SixPoint.moment 4 (SixPoint.unpack (SixPoint.readings w)) ≤
        71 * SixPoint.moment 2 (SixPoint.unpack (SixPoint.readings w)) ^ 2 := by
  sorry

theorem SixPoint.witness_reading :
    ∀ {R : Type} [inst : Lean.Grind.CommRing R] (m : R),
      m ^ 2 = 44 →
        SixPoint.moment 2 (SixPoint.unpack (SixPoint.readings (SixPoint.witnessEdges m))) = 36 * 124 ∧
          SixPoint.moment 4 (SixPoint.unpack (SixPoint.readings (SixPoint.witnessEdges m))) = 1296 * 8804 := by
  sorry

end