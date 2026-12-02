module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d7dcf868b598; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.RigidityTensorsDisjointnessVolR1.schattenNorm
--   OpenMath.RigidityTensorsDisjointnessVolR1.M_d
--   OpenMath.RigidityTensorsDisjointnessVolR1.realHalfVolume
--   OpenMath.RigidityTensorsDisjointnessVolR1.IsBooleanMatrix
--   OpenMath.RigidityTensorsDisjointnessVolR1.realWireSize
--   OpenMath.MagnificationMetaNonadaptiveMkpR2.IsTQuerySelector
--   OpenMath.MagnificationMetaNonadaptiveMkpR2.involutionNumber
--   OpenMath.MagnificationMetaNonadaptiveMkpR2.independenceNumber
--   OpenMath.MagnificationMetaNonadaptiveMkpR2.ConjectureStatement

theorem OpenMath.RigidityTensorsDisjointnessVolR1.theorem2_tendsto_halfVolume :
    ∀ {p : ℝ},
      1 ≤ p →
        p < 4 / 3 →
          Filter.Tendsto
            (fun d =>
              OpenMath.RigidityTensorsDisjointnessVolR1.schattenNorm (OpenMath.RigidityTensorsDisjointnessVolR1.M_d d) p /
                OpenMath.RigidityTensorsDisjointnessVolR1.realHalfVolume (OpenMath.RigidityTensorsDisjointnessVolR1.M_d d))
            Filter.atTop Filter.atTop := by
  sorry

theorem OpenMath.RigidityTensorsDisjointnessVolR1.theorem2_refutes_all_p_and_const :
    ∀ {p : ℝ},
      1 ≤ p →
        p < 4 / 3 →
          ∀ (c : ℝ),
            ∃ N,
              ∃ (_ : 1 ≤ N),
                ∃ M,
                  OpenMath.RigidityTensorsDisjointnessVolR1.IsBooleanMatrix M ∧
                    c * ↑(OpenMath.RigidityTensorsDisjointnessVolR1.realWireSize M) <
                        OpenMath.RigidityTensorsDisjointnessVolR1.schattenNorm M p ∧
                      c * OpenMath.RigidityTensorsDisjointnessVolR1.realHalfVolume M <
                        OpenMath.RigidityTensorsDisjointnessVolR1.schattenNorm M p := by
  sorry

theorem OpenMath.MagnificationMetaNonadaptiveMkpR2.refutation_magnification_meta_nonadaptive_mkp_r2 :
    ∃ N T,
      ∃ (_ : 2 ≤ N) (_ : 1 ≤ T) (_ : T ≤ N - 1),
        ∃ φ,
          OpenMath.MagnificationMetaNonadaptiveMkpR2.IsTQuerySelector T φ ∧
            OpenMath.MagnificationMetaNonadaptiveMkpR2.involutionNumber N ^ 2 * (T + 1) ^ N <
              2 ^ N * OpenMath.MagnificationMetaNonadaptiveMkpR2.independenceNumber φ ^ 2 := by
  sorry

theorem OpenMath.MagnificationMetaNonadaptiveMkpR2.not_conjecture_magnification_meta_nonadaptive_mkp_r2 :
    ¬OpenMath.MagnificationMetaNonadaptiveMkpR2.ConjectureStatement := by
  sorry

end