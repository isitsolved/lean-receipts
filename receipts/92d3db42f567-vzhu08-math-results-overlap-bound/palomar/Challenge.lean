module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 92d3db42f567; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   AnchorTree.h
--   AnchorTree.v
--   AnchorTree.r

theorem AnchorTree.overlap_bound :
    ∀ {I : Type u_1} [inst : Fintype I] (x α β δ η : ℝ) (w : I → I → ℝ) (b : I → ℝ)
      (S T : Finset I) (a e₁ e₂ : ℝ),
      0 ≤ x →
        1 / 2 < α →
          α < 1 →
            β = 2 * α - 1 →
              β * (1 + x) ≤ 1 - δ →
                0 ≤ δ →
                  0 < η →
                    η ≤ 1 →
                      (∀ (i j : I), 0 ≤ w i j) →
                        (∀ (i : I), ∑ j, w i j ≤ 1) →
                          (∀ (U : Finset I), U.Nonempty → AnchorTree.h w U ≤ AnchorTree.v U - 1) →
                            (∀ (i : I), 0 ≤ b i) →
                              (∀ (i : I), b i ≤ 1 - η) →
                                0 ≤ a →
                                  0 ≤ e₁ →
                                    0 ≤ e₂ →
                                      1 ≤ e₁ + e₂ →
                                        e₁ ≤ AnchorTree.h w S + a →
                                          e₁ ≤ AnchorTree.h w S + ∑ i ∈ S, AnchorTree.r x w b i →
                                            e₂ ≤ AnchorTree.h w T + a →
                                              e₂ ≤ AnchorTree.h w T + ∑ i ∈ T, AnchorTree.r x w b i →
                                                AnchorTree.v S + AnchorTree.v T + a - α * (e₁ + e₂) ≥
                                                  1 + min (1 - α) (δ + β * η) := by
  sorry

end