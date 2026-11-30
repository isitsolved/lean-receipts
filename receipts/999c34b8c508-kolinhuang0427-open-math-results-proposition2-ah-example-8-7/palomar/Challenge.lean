module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 999c34b8c508; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Khot2013ApproxResistSupport.idMomentMatrix
--   OpenMath.Khot2013ApproxResistSupport.momentPolytope
--   OpenMath.Khot2013ApproxResistSupport.predAH87
--   OpenMath.Khot2013ApproxResistSupport.zetaAH87
--   OpenMath.Khot2013ApproxResistSupport.IsVanishingPart
--   OpenMath.Khot2013ApproxResistSupport.IsVanishingSym
--   OpenMath.Khot2013ApproxResistSupport.fourierCoeff
--   OpenMath.Khot2013ApproxResistSupport.predGLSTPlus
--   OpenMath.Khot2013ApproxResistSupport.zetaGLSTAH
--   OpenMath.Khot2013ApproxResistSupport.zetaGLSTStar

theorem OpenMath.Khot2013ApproxResistSupport.proposition2_ah_example_8_7 :
    OpenMath.Khot2013ApproxResistSupport.idMomentMatrix
          4 ∉
        OpenMath.Khot2013ApproxResistSupport.momentPolytope OpenMath.Khot2013ApproxResistSupport.predAH87 ∧
      OpenMath.Khot2013ApproxResistSupport.zetaAH87 ∈
          OpenMath.Khot2013ApproxResistSupport.momentPolytope OpenMath.Khot2013ApproxResistSupport.predAH87 ∧
        OpenMath.Khot2013ApproxResistSupport.IsVanishingPart OpenMath.Khot2013ApproxResistSupport.predAH87
            (MeasureTheory.Measure.dirac OpenMath.Khot2013ApproxResistSupport.zetaAH87) ∧
          OpenMath.Khot2013ApproxResistSupport.IsVanishingSym OpenMath.Khot2013ApproxResistSupport.predAH87
            (MeasureTheory.Measure.dirac OpenMath.Khot2013ApproxResistSupport.zetaAH87) := by
  sorry

theorem OpenMath.Khot2013ApproxResistSupport.proposition3_glst_plus :
    (∀ (S : Finset (Fin 4)),
        OpenMath.Khot2013ApproxResistSupport.fourierCoeff OpenMath.Khot2013ApproxResistSupport.predGLSTPlus S ≠ 0) ∧
      OpenMath.Khot2013ApproxResistSupport.idMomentMatrix 4 ∉
          OpenMath.Khot2013ApproxResistSupport.momentPolytope OpenMath.Khot2013ApproxResistSupport.predGLSTPlus ∧
        OpenMath.Khot2013ApproxResistSupport.zetaGLSTAH ∈
            OpenMath.Khot2013ApproxResistSupport.momentPolytope OpenMath.Khot2013ApproxResistSupport.predGLSTPlus ∧
          ¬OpenMath.Khot2013ApproxResistSupport.IsVanishingSym OpenMath.Khot2013ApproxResistSupport.predGLSTPlus
                (MeasureTheory.Measure.dirac OpenMath.Khot2013ApproxResistSupport.zetaGLSTAH) ∧
            OpenMath.Khot2013ApproxResistSupport.zetaGLSTStar ∈
                OpenMath.Khot2013ApproxResistSupport.momentPolytope OpenMath.Khot2013ApproxResistSupport.predGLSTPlus ∧
              OpenMath.Khot2013ApproxResistSupport.IsVanishingSym OpenMath.Khot2013ApproxResistSupport.predGLSTPlus
                (MeasureTheory.Measure.dirac OpenMath.Khot2013ApproxResistSupport.zetaGLSTStar) := by
  sorry

end