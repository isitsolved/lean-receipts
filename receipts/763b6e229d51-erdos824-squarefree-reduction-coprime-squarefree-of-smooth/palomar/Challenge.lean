module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 763b6e229d51; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos824.LiZhuang.SmoothSuccessorHypWeak
--   Erdos824.LiZhuang.hCoprimeSquarefree
--   Erdos824.hSquarefree

theorem Erdos824.coprime_squarefree_of_smooth_successors :
    Erdos824.LiZhuang.SmoothSuccessorHypWeak →
      ∀ (ε : ℝ), 0 < ε → ∀ᶠ (x : ℕ) in Filter.atTop, ↑x ^ (2 - ε) < ↑(Erdos824.LiZhuang.hCoprimeSquarefree x) := by
  sorry

theorem Erdos824.squarefree_of_smooth_successors :
    Erdos824.LiZhuang.SmoothSuccessorHypWeak →
      ∀ (ε : ℝ), 0 < ε → ∀ᶠ (x : ℕ) in Filter.atTop, ↑x ^ (2 - ε) < ↑(Erdos824.hSquarefree x) := by
  sorry

end