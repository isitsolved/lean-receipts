module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5e3db43d005e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem SupPeriods.period_full :
    ∀ {n : ℕ} (D : Set (Fin n → ℝ)) (T : ↑D → ↑D),
      (∀ (x y : ↑D), dist (T x) (T y) ≤ dist x y) → ∀ (x : ↑D), Function.minimalPeriod T x ≤ 2 ^ n := by
  sorry

theorem SupPeriods.sharp_full :
    ∀ (n : ℕ),
      ∃ T, (∀ (x y : Fin n → ℝ), dist (T x) (T y) ≤ dist x y) ∧ ∃ x, Function.minimalPeriod T x = 2 ^ n := by
  sorry

theorem SupPeriods.signs_full :
    ∀ {n : ℕ} {G : Type} [inst : AddCommGroup G] [Fintype G] (z : G → Fin n → ℝ),
      Function.Injective z →
        (∀ (g h t : G), dist (z (g + t)) (z (h + t)) = dist (z g) (z h)) →
          ∃ s,
            ∀ (g h : G),
              g ≠ h →
                ∃ i,
                  z g i - z h i = dist (z g) (z h) ∧ s g i = true ∧ s h i = false ∨
                    z h i - z g i = dist (z g) (z h) ∧ s h i = true ∧ s g i = false := by
  sorry

end