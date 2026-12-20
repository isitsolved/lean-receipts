module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 848c77182cea; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem EntropyObstruction.obstruction :
    ∃ S,
      S ∅ = 0 ∧ Theory.RegisterEntropy.Submodular S ∧ (Monotone fun s => S s - S sᶜ) ∧ ¬UnsolvedTargets.zhangYeung S := by
  sorry

theorem EntropyObstruction.sharp :
    Theory.ZhangYeung.outerPoint ∅ = 0 ∧
      Theory.ZhangYeung.outerPoint Finset.univ = 2 ∧
        Theory.ZhangYeung.ingleton Theory.ZhangYeung.outerPoint = -2 ∧
          Theory.ZhangYeung.slack Theory.ZhangYeung.outerPoint = -2 := by
  sorry

end