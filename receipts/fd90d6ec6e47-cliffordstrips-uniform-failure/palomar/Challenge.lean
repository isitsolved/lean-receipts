module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fd90d6ec6e47; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem CliffordStrips.uniform_failure :
    ∀ (d : ℕ) {c : ℝ},
      0 < c →
        ∀ᶠ (m : ℕ) in Filter.atTop,
          ∀ ε < 1,
            ∀ {Ω : Type} [inst : Fintype Ω] (μ : Ω → ℝ) (ls : Ω → List (A43.Circuit.Layer (A43.Comb.L m))) {Ω' : Type}
              [inst_1 : Fintype Ω'] (ν : Ω → Ω' → ℝ) (ls' : Ω → Ω' → List (A43.Circuit.Layer (A43.Comb.L m))),
              (∀ (ω : Ω), 0 ≤ μ ω) →
                ∑ ω, μ ω = 1 →
                  (∀ (ω : Ω), A43.Strip.Valid d (ls ω)) →
                    (∀ (ω : Ω) (ω' : Ω'), 0 ≤ ν ω ω') →
                      (∀ (ω : Ω), ∑ ω', ν ω ω' = 1) →
                        (∀ (ω : Ω) (ω' : Ω'),
                            A43.Strip.Valid d (ls' ω ω') ∧
                              A43.Strip.Resample (ls ω) (ls' ω ω') (A43.Strip.A m ∪ A43.Strip.B m)) →
                          ∃ j,
                            1 ≤ j ∧
                              j < A43.Strip.tests d c ∧
                                ∑ ω,
                                    μ ω *
                                      A43.Strip.freshMass c ε (ls ω) (ν ω) (ls' ω)
                                        (A43.Clifford.test (A43.Strip.Ecut m (A43.Strip.tests d c) j)) ≤
                                  1 - 1 / (↑(A43.Strip.tests d c) - 1) := by
  sorry

theorem CliffordStrips.refutation_every_depth :
    ∀ (d : ℕ), ¬A43.Strip.fixedAt d ∧ ¬A43.Strip.freshAt d := by
  sorry

theorem CliffordStrips.refutation :
    ¬A43.Strip.fixedClaim ∧ ¬A43.Strip.freshClaim := by
  sorry

end