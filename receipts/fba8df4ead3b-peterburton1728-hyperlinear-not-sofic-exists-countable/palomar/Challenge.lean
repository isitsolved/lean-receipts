module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fba8df4ead3b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HyperlinearNotSofic.ModelTests.IsPestovHyperlinear
--   HyperlinearNotSofic.ModelTests.IsPestovSofic

theorem HyperlinearNotSofic.ModelTests.exists_countable_pestovHyperlinear_not_pestovSofic :
    ∃ G x,
      Countable G ∧ HyperlinearNotSofic.ModelTests.IsPestovHyperlinear G ∧ ¬HyperlinearNotSofic.ModelTests.IsPestovSofic G := by
  sorry

theorem HyperlinearNotSofic.ModelTests.isSoficGroup_iff_isPestovSofic :
    ∀ {G : Type} [inst : Group G],
      HyperlinearNotSofic.IsSoficGroup G ↔ HyperlinearNotSofic.ModelTests.IsPestovSofic G := by
  sorry

theorem HyperlinearNotSofic.ModelTests.isPestovHyperlinear_of_isHyperlinearGroup :
    ∀ {G : Type} [inst : Group G],
      HyperlinearNotSofic.IsHyperlinearGroup G → HyperlinearNotSofic.ModelTests.IsPestovHyperlinear G := by
  sorry

end