module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8601d5efbfa5; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem E579Check.erdos_579_false :
    ¬∀ (δ : ℝ),
        0 < δ →
          ∃ c,
            0 < c ∧
              ∀ᶠ (n : ℕ) in Filter.atTop,
                ∀ (G : SimpleGraph (Fin n)),
                  Erdos579.octahedron.Free G → δ * ↑n ^ 2 ≤ ↑G.edgeFinset.card → c * ↑n ≤ ↑G.indepNum := by
  sorry

end