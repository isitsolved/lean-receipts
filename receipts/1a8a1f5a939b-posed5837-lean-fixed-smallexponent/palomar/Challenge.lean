module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 1a8a1f5a939b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Posed5837.passed

theorem Posed5837.smallExponent :
    ∀ (e : ℕ), 0 < e → e < 128 → e % 2 = 0 → Posed5837.passed e = true := by
  sorry

theorem Posed5837.trinomial_iff :
    ∀ (m : ℕ) (a : ℚ),
      a ≠ 0 →
        (Irreducible (Polynomial.X * (Polynomial.X ^ 2 + 1) ^ m + Polynomial.C a) ↔
          Irreducible (Polynomial.X ^ (2 * m + 1) - Polynomial.X ^ (2 * m) - Polynomial.C (a ^ 2))) := by
  sorry

end