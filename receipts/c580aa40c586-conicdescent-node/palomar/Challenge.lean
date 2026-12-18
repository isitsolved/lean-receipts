module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c580aa40c586; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CuspNorm.g
--   CuspNorm.A
--   CuspNorm.a
--   CuspNorm.B
--   CuspNorm.R
--   CuspNorm.T

theorem CuspNorm.node :
    ∀ {K : Type} [inst : Lean.Grind.CommRing K] (t : K),
      CuspNorm.g t = 0 →
        CuspNorm.A t = -3 * CuspNorm.a t ^ 2 ∧ CuspNorm.B t = 2 * CuspNorm.a t ^ 3 ∧ CuspNorm.a t = -7 * (t ^ 2 - t + 1) ^ 2 := by
  sorry

theorem CuspNorm.avoidNode :
    ∀ {K : Type} [inst : Lean.Grind.CommRing K] (t : K),
      CuspNorm.g t = 0 → (CuspNorm.R t - CuspNorm.a t * (t + 1) ^ 2) * (30812 + 189782 * t - 26591 * t ^ 2) = 12 := by
  sorry

theorem CuspNorm.trace :
    ∀ {K : Type} [inst : Lean.Grind.CommRing K] (t : K),
      CuspNorm.g t = 0 → (CuspNorm.R t - CuspNorm.a t * (t + 1) ^ 2) * (CuspNorm.T t - 2) = 12 * CuspNorm.a t * (t + 1) ^ 2 := by
  sorry

theorem CuspNorm.edge :
    ∀ {K : Type} [inst : Lean.Grind.CommRing K] (r a w : K),
      (r - a) * (w - 2) = 12 * a → (r - a) * (2 * w + 5) = 3 * (3 * r + 5 * a) := by
  sorry

theorem CuspNorm.orders :
    ∀ (k m n i : Int), k > 0 → k ≤ 1 ∨ m ≤ 1 → 3 * m > 7 * k → n = 3 * i - 28 * k → k = 1 ∧ n % 3 = 2 := by
  sorry

theorem CuspNorm.infinity :
    ∀ (k m n i : Int),
      k > 0 → k ≤ 1 ∨ m ≤ 1 → 3 * m > k → n = 3 * i - 4 * k → (m < k → i = m + k) → k = 1 ∧ n % 3 = 2 ∨ k = 2 ∧ n = 1 := by
  sorry

end