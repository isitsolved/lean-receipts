module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt dccaf7c17615; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   MoserWormProblem.symKite
--   MoserWormProblem.DirectCovers
--   MoserWormProblem.convexDirectCoverConstant
--   MoserWormProblem.directCoverConstant
--   MoserWormProblem.convexCongruentCoverConstant
--   MoserWormProblem.kellerQuad
--   MoserWormProblem.Worms

theorem MoserWormProblem.symKite_convex :
    Convex ℝ MoserWormProblem.symKite := by
  sorry

theorem MoserWormProblem.symKite_mem_directCovers :
    MoserWormProblem.symKite ∈ MoserWormProblem.DirectCovers := by
  sorry

theorem MoserWormProblem.volume_symKite :
    MeasureTheory.volume MoserWormProblem.symKite =
      ENNReal.ofReal (6586486847528767067 / 25548294529600000000) := by
  sorry

theorem MoserWormProblem.convexDirectCoverConstant_le_symKite :
    MoserWormProblem.convexDirectCoverConstant ≤
      ENNReal.ofReal (6586486847528767067 / 25548294529600000000) := by
  sorry

theorem MoserWormProblem.directCoverConstant_le_convexDirectCoverConstant :
    MoserWormProblem.directCoverConstant ≤
      MoserWormProblem.convexDirectCoverConstant := by
  sorry

theorem MoserWormProblem.convexCongruentCoverConstant_le_convexDirectCoverConstant :
    MoserWormProblem.convexCongruentCoverConstant ≤
      MoserWormProblem.convexDirectCoverConstant := by
  sorry

theorem MoserWormProblem.directCoverConstant_le_symKite :
    MoserWormProblem.directCoverConstant ≤
      ENNReal.ofReal (6586486847528767067 / 25548294529600000000) := by
  sorry

theorem MoserWormProblem.convexDirectCoverConstant_lt_deng_bound :
    MoserWormProblem.convexDirectCoverConstant <
      ENNReal.ofReal (11511821678274125 / 44639604443512928) := by
  sorry

theorem MoserWormProblem.convexDirectCoverConstant_lt_pi_div_twelve :
    MoserWormProblem.convexDirectCoverConstant <
      ENNReal.ofReal (Real.pi / 12) := by
  sorry

theorem MoserWormProblem.directCoverConstant_lt_general_record :
    MoserWormProblem.directCoverConstant <
      ENNReal.ofReal (26007 / 100000) := by
  sorry

theorem MoserWormProblem.kellerQuad_not_mem_directCovers :
    MoserWormProblem.kellerQuad ∉ MoserWormProblem.DirectCovers := by
  sorry

theorem MoserWormProblem.reflection_transfer_fails_for_kellerQuad :
    Convex ℝ MoserWormProblem.kellerQuad ∧
      MeasurableSet MoserWormProblem.kellerQuad ∧
        MoserWormProblem.kellerQuad ∉ MoserWormProblem.DirectCovers ∧
          ∃ w ∈ MoserWormProblem.Worms,
            (∃ e v, w ⊆ (fun x => e x + v) '' MoserWormProblem.kellerQuad) ∧
              ¬∃ e v, LinearEquiv.det e.toLinearEquiv = 1 ∧ w ⊆ (fun x => e x + v) '' MoserWormProblem.kellerQuad := by
  sorry

end