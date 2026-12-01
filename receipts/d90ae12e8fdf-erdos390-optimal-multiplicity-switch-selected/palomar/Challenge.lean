module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d90ae12e8fdf; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FactorialSwitches.marked

theorem FactorialSwitches.switch_selected :
    ∀ (A H K : Finset ℕ) (B target : ℕ) (u v : ℕ → ℕ),
      (∀ p ∈ H, Nat.Prime p) →
        (∀ p ∈ H, B < p) →
          (∀ p ∈ H, 0 < u p ∧ u p ≤ B) →
            (∀ p ∈ H, 0 < v p ∧ v p ≤ B) →
              (∀ a ∈ K, ∀ p ∈ H, ¬p ∣ a) →
                ∏ p ∈ H, u p = ∏ p ∈ H, v p →
                  K ∪ FactorialSwitches.marked H v ⊆ A →
                    (∀ a ∈ A, 0 < a) →
                      target * ∏ x ∈ K ∪ FactorialSwitches.marked H u, x = ∏ x ∈ A, x →
                        ∏ x ∈ A \ (K ∪ FactorialSwitches.marked H v), x = target := by
  sorry

theorem FactorialSwitches.recover_label :
    ∀ (H K : Finset ℕ) (B : ℕ) (u v : ℕ → ℕ),
      (∀ p ∈ H, Nat.Prime p) →
        (∀ p ∈ H, B < p) →
          (∀ p ∈ H, 0 < v p ∧ v p ≤ B) →
            (∀ a ∈ K, ∀ p ∈ H, ¬p ∣ a) →
              K ∪ FactorialSwitches.marked H u = K ∪ FactorialSwitches.marked H v → ∀ p ∈ H, u p = v p := by
  sorry

theorem FactorialSwitches.marked_inj :
    ∀ (H : Finset ℕ) (B : ℕ) (u : ℕ → ℕ),
      (∀ p ∈ H, Nat.Prime p) → (∀ p ∈ H, B < p) → (∀ p ∈ H, 0 < u p ∧ u p ≤ B) → Set.InjOn (fun p => p * u p) ↑H := by
  sorry

theorem FactorialSwitches.switch_product :
    ∀ (H K : Finset ℕ) (B : ℕ) (u v : ℕ → ℕ),
      (∀ p ∈ H, Nat.Prime p) →
        (∀ p ∈ H, B < p) →
          (∀ p ∈ H, 0 < u p ∧ u p ≤ B) →
            (∀ p ∈ H, 0 < v p ∧ v p ≤ B) →
              (∀ a ∈ K, ∀ p ∈ H, ¬p ∣ a) →
                ∏ p ∈ H, u p = ∏ p ∈ H, v p →
                  ∏ x ∈ K ∪ FactorialSwitches.marked H u, x = ∏ x ∈ K ∪ FactorialSwitches.marked H v, x := by
  sorry

end