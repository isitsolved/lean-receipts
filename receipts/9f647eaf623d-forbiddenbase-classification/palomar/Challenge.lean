module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9f647eaf623d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ForbiddenBase.Avoids
--   ForbiddenBase.Obstruction

theorem ForbiddenBase.classification :
    ∀ (h n : ℕ), 0 < h → (¬ForbiddenBase.Avoids h n ↔ ForbiddenBase.Obstruction h n) := by
  sorry

theorem ForbiddenBase.universal :
    ∀ (h : ℕ),
      0 < h → ((∀ (n : ℕ), ForbiddenBase.Avoids h n) ↔ (∀ (k : ℕ), h ≠ 2 ^ k) ∧ (∀ (k : ℕ), h ≠ 3 * 2 ^ k) ∧ h ≠ 5) := by
  sorry

theorem ForbiddenBase.sharpBound :
    (∀ (h n : ℕ), 0 < h → ¬ForbiddenBase.Avoids h n → n ≤ 55 * h ^ 2) ∧
      ¬ForbiddenBase.Avoids 1 55 := by
  sorry

theorem ForbiddenBase.sharpBoundTwo :
    (∀ (h n : ℕ), 2 ≤ h → ¬ForbiddenBase.Avoids h n → n ≤ 46 * h ^ 2) ∧
      ¬ForbiddenBase.Avoids 2 184 := by
  sorry

theorem FourSquareTransform.Quad.removeCommonPrime :
    ∀ (p : ℕ),
      Nat.Prime p →
        5 ≤ p →
          (∃ a b c d, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p) →
            ∀ (v : FourSquareTransform.Quad), ¬↑p ∣ v.a → ∃ x, x.N = ↑p ^ 2 * v.N ∧ x.clearAt ↑p := by
  sorry

theorem ForbiddenBase.primitiveTriple :
    ∀ (n : ℕ),
      0 < n → ∀ (x y z : ℤ), x ^ 2 + y ^ 2 + z ^ 2 = ↑n → ∃ a b c, a % 3 ≠ 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = ↑n := by
  sorry

end