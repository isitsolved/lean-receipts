module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d78bc03e8198; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem CircuitDescent.uniform_bound :
    ∀ (F : ℕ → ℝ),
      (∀ (n : ℕ), 0 < F n) →
        ∀ (N : ℕ) (C : ℝ),
          0 ≤ C →
            (∀ n > N, ∃ t < n, 1 < t ∧ t ^ 5 ≤ n ^ 4 ∧ F t * Real.exp (-(C / Real.log ↑n)) ≤ F n) →
              ∃ c > 0, ∀ (n : ℕ), c ≤ F n := by
  sorry

theorem CircuitBessel.ratio_antitone :
    ∀ (f f₁ f₂ g g₁ g₂ : ℝ → ℝ),
      (∀ (x : ℝ), HasDerivAt f (f₁ x) x) →
        (∀ (x : ℝ), HasDerivAt f₁ (f₂ x) x) →
          (∀ (x : ℝ), HasDerivAt g (g₁ x) x) →
            (∀ (x : ℝ), HasDerivAt g₁ (g₂ x) x) →
              (∀ x ≥ 0, 0 < g x) →
                (∀ x > 0, f₁ x + x * f₂ x ≤ x * f x) →
                  (∀ x > 0, g₁ x + x * g₂ x = x * g x) → AntitoneOn (fun x => f x / g x) (Set.Ici 0) := by
  sorry

theorem CircuitDisk.contract :
    ∀ (a b c d : ℂ),
      (∀ (u v : ℂ), ‖u‖ < 1 → ‖v‖ < 1 → a + b * u + c * v + d * u * v ≠ 0) → ∀ (z : ℂ), ‖z‖ < 1 → a + d * z ≠ 0 := by
  sorry

end