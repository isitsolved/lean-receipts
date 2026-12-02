module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ed35e9200e8c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SplitSandpile.profileSet
--   SplitSandpile.Order.cti
--   SplitSandpile.level
--   SplitSandpile.Order.itc
--   SplitSandpile.joint

theorem SplitSandpile.equidistribution_profile :
    ∀ (n d ell : ℕ) (w : List ℕ),
      {g ∈ SplitSandpile.profileSet SplitSandpile.Order.cti n d w | SplitSandpile.level g = ell}.card =
        {g ∈ SplitSandpile.profileSet SplitSandpile.Order.itc n d w | SplitSandpile.level g = ell}.card := by
  sorry

theorem SplitSandpile.cti_itc_equidistribution :
    ∀ (n d ell r : ℕ),
      SplitSandpile.joint SplitSandpile.Order.cti n d ell r = SplitSandpile.joint SplitSandpile.Order.itc n d ell r := by
  sorry

end