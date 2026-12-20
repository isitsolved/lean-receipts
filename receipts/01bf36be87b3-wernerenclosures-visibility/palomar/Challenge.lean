module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 01bf36be87b3; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem WernerEnclosures.visibility :
    sSup
        {v | v ∈ Set.Icc 0 1 ∧ Theory.WernerLocality.ProjectorLocal (Theory.NoisyBell.state v)} =
      1 / Theory.GrothendieckThree.K := by
  sorry

theorem WernerEnclosures.certified :
    Theory.WernerLocality.projectiveVisibility = 1 / Theory.GrothendieckThree.K ∧
      ∀ (n : ℕ),
        ↑(Theory.BellEnumeration.lo n) ≤ Theory.WernerLocality.projectiveVisibility ∧
          Theory.WernerLocality.projectiveVisibility ≤ ↑(Theory.BellEnumeration.hi n) ∧
            Theory.BellEnumeration.hi n - Theory.BellEnumeration.lo n ≤ (1 / 2) ^ n := by
  sorry

theorem WernerEnclosures.exact_series :
    Theory.WernerLocality.projectiveVisibility = Theory.MomentVisibility.thresholdValue := by
  sorry

theorem WernerEnclosures.truncation :
    ∀ (j : ℕ),
      0 ≤
          Theory.WernerLocality.projectiveVisibility -
            Theory.VisibilitySeries.partialValue Theory.MomentVisibility.terms j ∧
        Theory.WernerLocality.projectiveVisibility - Theory.VisibilitySeries.partialValue Theory.MomentVisibility.terms j ≤
          10 * (1 / 4) ^ j := by
  sorry

theorem WernerEnclosures.endpoint :
    Theory.WernerLocality.ProjectorLocal
      (Theory.NoisyBell.state Theory.MomentVisibility.thresholdValue) := by
  sorry

theorem WernerEnclosures.povm_upper :
    Theory.WernerLocality.povmVisibility ≤ Theory.MomentVisibility.thresholdValue := by
  sorry

end