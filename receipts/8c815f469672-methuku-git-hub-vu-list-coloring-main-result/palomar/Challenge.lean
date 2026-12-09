module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8c815f469672; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Vu.main_result :
    ∀ (ζ : ℝ),
      0 < ζ →
        ∀ (ε : ℝ),
          0 < ε →
            ∃ D₀,
              ∀ (D : ℕ),
                D₀ ≤ D →
                  ∀ (V C : Type) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj],
                    (∀ (v : V), G.degree v ≤ D) →
                      (∀ (x y : V), x ≠ y → ↑(Fintype.card ↑(G.commonNeighbors x y)) ≤ ζ * ↑D) →
                        ∀ (L : V → Finset C),
                          (∀ (v : V), ⌊(ζ + ε) * ↑D⌋₊ ≤ (L v).card) →
                            ∃ f, (∀ (v : V), f v ∈ L v) ∧ ∀ ⦃x y : V⦄, G.Adj x y → f x ≠ f y := by
  sorry

theorem Vu.main_result_real :
    ∀ (ζ : ℝ),
      0 < ζ →
        ∀ (ε : ℝ),
          0 < ε →
            ∃ D₀,
              ∀ (D : ℝ),
                ↑D₀ ≤ D →
                  ∀ (V C : Type) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj],
                    (∀ (v : V), ↑(G.degree v) ≤ D) →
                      (∀ (x y : V), x ≠ y → ↑(Fintype.card ↑(G.commonNeighbors x y)) ≤ ζ * D) →
                        ∀ (L : V → Finset C),
                          (∀ (v : V), ⌊(ζ + ε) * D⌋₊ ≤ (L v).card) →
                            ∃ f, (∀ (v : V), f v ∈ L v) ∧ ∀ ⦃x y : V⦄, G.Adj x y → f x ≠ f y := by
  sorry

end