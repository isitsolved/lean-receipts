module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0f8be1979e5f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   AffineColours.equalPairs
--   AffineColours.shade
--   AffineColours.rotate
--   AffineColours.valid

theorem AffineColours.pairCriterion :
    ∀ {α : Type u_1} [inst : DecidableEq α] (a b c d : α),
      3 ≤ {a, b, c, d}.card ↔ AffineColours.equalPairs a b c d ≤ 1 := by
  sorry

theorem AffineColours.tenRange :
    ∀ (i : Fin 78), AffineColours.shade ↑i < 10 := by
  sorry

theorem AffineColours.tenEquivariant :
    ∀ (i : Fin 78),
      AffineColours.shade (23 * (↑i + 1) % 79 - 1) = AffineColours.rotate (AffineColours.shade ↑i) := by
  sorry

theorem AffineColours.rotateOrderThree :
    ∀ (i : Fin 10),
      AffineColours.rotate (AffineColours.rotate (AffineColours.rotate ↑i)) = ↑i := by
  sorry

theorem AffineColours.tenCheck :
    ∀ (a : Fin 78) (d : Fin 26),
      0 < ↑d →
        ↑a + 3 * ↑d < 78 →
          AffineColours.equalPairs (AffineColours.shade ↑a) (AffineColours.shade (↑a + ↑d))
              (AffineColours.shade (↑a + 2 * ↑d)) (AffineColours.shade (↑a + 3 * ↑d)) ≤
            1 := by
  sorry

theorem AffineColours.tenValid :
    AffineColours.valid AffineColours.shade := by
  sorry

theorem AffineColours.affineCubeParameters :
    ∀ (a b : Fin 78),
      ↑a ^ 3 % 78 = 1 ∧ (↑a ^ 2 + ↑a + 1) * ↑b % 78 = 0 ↔
        ↑a = 1 ∧ (↑b = 0 ∨ ↑b = 26 ∨ ↑b = 52) ∨ (↑a = 55 ∨ ↑a = 61) ∧ ↑b % 2 = 0 := by
  sorry

theorem AffineColours.affineThirteenthMultiplier :
    ∀ (a : Fin 78), ↑a ^ 13 % 78 = 1 ↔ ↑a = 1 := by
  sorry

theorem AffineColours.thirteenthShift :
    ∀ (b : Fin 78), 13 * ↑b % 78 = 0 ↔ ↑b % 6 = 0 := by
  sorry

theorem AffineColours.paletteOrderThirteen :
    ∀ {k : ℕ}, k < 13 → ∀ (σ : Equiv.Perm (Fin k)), σ ^ 13 = 1 → σ = 1 := by
  sorry

theorem AffineColours.noThirteenPrime :
    ∀ {w : ℕ → ℕ},
      AffineColours.valid w → (∀ (i : Fin 78), w (18 * (↑i + 1) % 79 - 1) = w ↑i) → False := by
  sorry

theorem AffineColours.noThirteenShift :
    ∀ {w : ℕ → ℕ},
      AffineColours.valid w → (∀ (i : Fin 78), w ((↑i + 6) % 78) = w ↑i) → False := by
  sorry

theorem AffineColours.fourthOrderParameters :
    ∀ (a b : Fin 78),
      (↑a ^ 2 % 78 ≠ 1 ∨ (↑a + 1) * ↑b % 78 ≠ 0) ∧ ↑a ^ 4 % 78 = 1 ∧ (↑a + 1) * (↑a ^ 2 + 1) * ↑b % 78 = 0 ↔
        ↑a = 5 ∨ ↑a = 47 ∨ (↑a = 31 ∨ ↑a = 73) ∧ ↑b % 3 = 0 := by
  sorry

theorem AffineColours.exponentTwoCommutes :
    ∀ {G : Type u_1} [inst : Group G],
      (∀ (x : G), x * x = 1) → ∀ (a b : G), a * b = b * a := by
  sorry

end