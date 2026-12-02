module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt eeccabcf42f8; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos824.hSquarefree
--   Erdos824.LiZhuang.hCoprimeSquarefree

theorem Erdos824.erdos_824.variants.squarefree :
    ∀ (ε : ℝ),
      0 < ε → ∀ᶠ (x : ℕ) in Filter.atTop, ↑x ^ (2 - ε) < ↑(Erdos824.hSquarefree x) := by
  sorry

theorem Erdos824.erdos_824_coprime_squarefree :
    ∀ (ε : ℝ),
      0 < ε → ∀ᶠ (x : ℕ) in Filter.atTop, ↑x ^ (2 - ε) < ↑(Erdos824.LiZhuang.hCoprimeSquarefree x) := by
  sorry

end