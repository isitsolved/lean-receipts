module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 356375994569; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SplitSandpile.RecConfig
--   SplitSandpile.sandHeight
--   SplitSandpile.delay
--   SplitSandpile.Order.itc
--   SplitSandpile.Order.cti
--   SplitSandpile.level
--   SplitSandpile.uncolored

theorem SplitSandpile.height_wtopple_bijection :
    ∀ (n d : ℕ),
      ∃ e,
        ∀ (x : SplitSandpile.RecConfig n d),
          SplitSandpile.sandHeight ↑(e x) = SplitSandpile.sandHeight ↑x ∧
            SplitSandpile.delay SplitSandpile.Order.itc ↑(e x) + (n + d) =
              SplitSandpile.delay SplitSandpile.Order.cti ↑x + (n + d) := by
  sorry

theorem SplitSandpile.wave_preserving_bijection :
    ∀ (n d : ℕ),
      ∃ e,
        ∀ (x : SplitSandpile.RecConfig n d),
          SplitSandpile.level ↑(e x) = SplitSandpile.level ↑x ∧
            SplitSandpile.uncolored SplitSandpile.Order.itc ↑(e x) = SplitSandpile.uncolored SplitSandpile.Order.cti ↑x ∧
              SplitSandpile.delay SplitSandpile.Order.itc ↑(e x) = SplitSandpile.delay SplitSandpile.Order.cti ↑x := by
  sorry

end