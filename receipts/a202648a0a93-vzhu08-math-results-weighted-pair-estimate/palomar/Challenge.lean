module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a202648a0a93; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Monochromatic.weighted_pair_estimate :
    ∀ {ι : Type u_1} (P : Finset ι) (u v w : ι → ℝ) (D H : ℝ),
      (∀ i ∈ P, 0 ≤ u i) →
        (∀ i ∈ P, 0 ≤ v i) →
          (∀ i ∈ P, 0 ≤ w i) →
            0 ≤ D →
              0 ≤ H →
                ∑ i ∈ P, u i * v i ≤ D ^ 2 / 2 →
                  ∑ i ∈ P, w i ^ 2 ≤ H → (2 * ∑ i ∈ P, w i * min (u i) (v i)) ^ 2 ≤ 2 * D ^ 2 * H := by
  sorry

theorem Monochromatic.quantitative_absorption :
    ∀ (B V x y C : ℝ),
      0 ≤ B →
        0 ≤ V → 0 ≤ x → 0 ≤ y → 0 < C → B ≤ C * (x + √(V * y)) → V ≤ C * (x + B + √(V * y)) → B + V ≤ (C + 1) ^ 4 * (x + y) := by
  sorry

end