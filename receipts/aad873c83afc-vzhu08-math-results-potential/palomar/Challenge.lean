module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt aad873c83afc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem StoppedChain.potential :
    ∀ (d : ℕ) (Q : Fin d → Fin d → ℝ) (γ u a : ℝ) (b H : ℝ → ℝ),
      0 < γ →
        0 ≤ a →
          0 ≤ u →
            (∀ (i j : Fin d), 0 ≤ Q i j) →
              (∀ (i : Fin d), ∑ j, Q i j ≤ 1) →
                (∀ (x : Fin d → ℝ),
                    (∀ (i : Fin d), 0 ≤ x i) → (∃ i, 0 < x i) → ∃ i, 0 < x i ∧ ∑ j, Q i j * x j ≤ (1 - γ) * x i) →
                  MonotoneOn b (Set.Icc 0 u) →
                    MonotoneOn H (Set.Icc 0 u) →
                      (∀ t ∈ Set.Icc 0 u, 0 ≤ H t ∧ H t ≤ t ∧ b t = γ * (t - H t)) →
                        a < H^[d] u →
                          ∃ v, ∀ (i : Fin d), v i ∈ Set.Icc 0 u ∧ v i - b (v i) = a * (1 - ∑ j, Q i j) + ∑ j, Q i j * v j := by
  sorry

theorem WindowEnergy.interval :
    ∀ (n : ℕ) (x : ℕ → ℝ),
      x 0 = 0 → x n = 0 → 8 * ∑ i ∈ Finset.range n, x i ^ 2 ≤ ↑n ^ 2 * ∑ i ∈ Finset.range n, (x (i + 1) - x i) ^ 2 := by
  sorry

end