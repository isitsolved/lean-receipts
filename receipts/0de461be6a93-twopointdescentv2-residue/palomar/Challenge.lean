module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0de461be6a93; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Marked15.fits
--   Marked15.candidates
--   Marked15.h0
--   Marked15.h1
--   TwoPoint.eligible
--   TwoPoint.allPairs
--   TwoPoint.first
--   TwoPoint.second

theorem Overgroup.residue :
    ∀ (q : Nat), 8 ≤ q → q * (q * q - 1) ≤ 2 * 7 * 504 → 504 ∣ q * (q * q - 1) → q = 8 := by
  sorry

theorem Overgroup.atMostTwo :
    ∀ {A P : Type} (R : A → P → Prop) (side : A → P → Bool),
      (∀ (a : A) (v w : P), R a v → R a w → v = w) →
        (∀ (a b : A), a ≠ b → ∃ v, R a v ∧ R b v ∧ side a v ≠ side b v) → ∀ (a b c : A), a ≠ b → a ≠ c → b = c := by
  sorry

theorem TwoPoint.signature :
    ∀ (b c e d u v k : Nat),
      d = 2 * k + 1 →
        (0 < c → d = 7 * v) →
          b = 1 ∧ e = 0 ∧ d % 3 ≠ 0 ∨ e = 1 ∧ (d = 9 * u + 3 ∨ d = 9 * u + 6) →
            189 < 84 * b + 108 * c + 112 * e →
              d * (84 * b + 108 * c + 112 * e - 189) ≤ 147 →
                b = 1 ∧ c = 1 ∧ e = 0 ∨ b = 1 ∧ c = 0 ∧ e = 1 ∧ (d = 3 ∨ d = 15 ∨ d = 21) := by
  sorry

theorem Marked15.survivors :
    List.filter Marked15.fits Marked15.candidates = [Marked15.h0, Marked15.h1] := by
  sorry

theorem Polar.normParity :
    ∀ (m d s y b a c e δ : Int),
      m % 2 = 1 →
        y = 1 + 252 * (2 * b - 2) + 126 * a + 168 * c + 224 * e →
          δ % 28 = 0 → δ = 1 + m * m + 28 * m - 7 * d - 8 * s - y → d % 2 = 1 := by
  sorry

theorem TwoPoint.filter :
    List.filter TwoPoint.eligible TwoPoint.allPairs = [TwoPoint.first, TwoPoint.second] := by
  sorry

end