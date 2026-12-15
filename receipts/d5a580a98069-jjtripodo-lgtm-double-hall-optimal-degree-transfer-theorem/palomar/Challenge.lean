module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d5a580a98069; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   DoubleHall.PrimeIntervalHyp
--   DoubleHall.HasRegularBoth
--   DoubleHall.DoubleHallLeft
--   DoubleHall.degL
--   DoubleHall.degR

theorem DoubleHall.transfer_theorem :
    ∀ {θ : ℝ},
      1 / 2 ≤ θ →
        θ < 1 →
          DoubleHall.PrimeIntervalHyp θ →
            ∃ n₀, ∀ (n : ℕ), n₀ ≤ n → ∃ D, DoubleHall.HasRegularBoth n D ∧ ↑D ≤ √(2 * ↑n) + 33 * ↑n ^ (θ / 2) := by
  sorry

theorem DoubleHall.pair_count_lower_bound :
    ∀ {X : Type u_1} {Y : Type u_2} [inst : Fintype X] [inst_1 : Fintype Y]
      [DecidableEq X] [DecidableEq Y] {R : X → Y → Prop} [inst_4 : (x : X) → (y : Y) → Decidable (R x y)],
      DoubleHall.DoubleHallLeft R →
        ∀ (Δ : ℕ),
          (∀ (x : X), DoubleHall.degL R x ≤ Δ) →
            (∀ (y : Y), DoubleHall.degR R y ≤ Δ) → ∀ (x₀ : X), 2 * (Fintype.card X - 1) ≤ Δ * (Δ - 1) := by
  sorry

theorem DoubleHall.semibiplane_order_theorem :
    ∀ (F : Type u_1) [inst : Field F] [inst_1 : Fintype F] [DecidableEq F],
      2 ≠ 0 →
        1153 ≤ Fintype.card F →
          DoubleHall.HasRegularBoth ((Fintype.card F ^ 2 - 1) / 2)
            (Fintype.card F + (2 * ((Fintype.card F - 1) / 2).sqrt + 4)) := by
  sorry

theorem DoubleHall.hasRegularBoth_lower :
    ∀ {n D : ℕ}, 1 ≤ n → DoubleHall.HasRegularBoth n D → 2 * (n - 1) ≤ D * (D - 1) := by
  sorry

end