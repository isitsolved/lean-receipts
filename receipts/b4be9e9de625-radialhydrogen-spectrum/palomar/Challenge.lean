module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b4be9e9de625; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem RadialHydrogen.spectrum :
    ∀ {m q ε E : ℝ},
      0 < m →
        q ≠ 0 →
          0 < ε →
            E < 0 →
              ((∃ l u, Theory.HydrogenRadial.State m (Theory.HydrogenSpace.coupling q ε) E l u) ↔
                ∃ n, 0 < n ∧ E = -(m * q ^ 4) / (2 * (4 * Real.pi * ε) ^ 2 * ↑n ^ 2)) := by
  sorry

end