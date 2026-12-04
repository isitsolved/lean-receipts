module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c775edc90405; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Sloan2005BicliqueMinVolume.recursiveStarChain
--   OpenMath.Sloan2005BicliqueMinVolume.Vmin
--   OpenMath.Sloan2005BicliqueMinVolume.IsAlmostRegular

theorem OpenMath.Sloan2005BicliqueMinVolume.sanity_recursiveStarChain_vol :
    ∀ (r : ℕ),
      1 ≤ r → (OpenMath.Sloan2005BicliqueMinVolume.recursiveStarChain r).vol = 1 := by
  sorry

theorem OpenMath.Sloan2005BicliqueMinVolume.sanity_r3_two_universal_leaves :
    (OpenMath.Sloan2005BicliqueMinVolume.recursiveStarChain
            3).vol =
        OpenMath.Sloan2005BicliqueMinVolume.Vmin 3 ∧
      ∃ T₁ T₂,
        OpenMath.Sloan2005BicliqueMinVolume.IsAlmostRegular T₁ ∧
          OpenMath.Sloan2005BicliqueMinVolume.IsAlmostRegular T₂ ∧
            (∃ σ₁,
                ∀ (v : ↥(Finset.univ.erase 2)),
                  ((OpenMath.Sloan2005BicliqueMinVolume.recursiveStarChain 3).parts (σ₁ v)).SameUnordered
                    { A := {↑v}, B := insert 2 (T₁.outNeighbors ↑v) }) ∧
              ∃ σ₂,
                ∀ (v : ↥(Finset.univ.erase 1)),
                  ((OpenMath.Sloan2005BicliqueMinVolume.recursiveStarChain 3).parts (σ₂ v)).SameUnordered
                    { A := {↑v}, B := insert 1 (T₂.outNeighbors ↑v) } := by
  sorry

end