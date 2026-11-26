module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 627f1b1fe51d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Balanced2n.Vec
--   Balanced2n.IsBalanced
--   Balanced2n.W
--   Balanced2n.wt
--   Balanced2n.distH
--   Balanced2n.IsBent
--   Balanced2n.IsQuadratic

theorem Balanced2n.balanced_nonlinearity_bound :
    ∀ {n : ℕ},
      4 ≤ n → ∀ (f : Balanced2n.Vec (2 * n) → ZMod 2), Balanced2n.IsBalanced f → ∃ ω, 2 ^ n + 8 ≤ |Balanced2n.W f ω| := by
  sorry

theorem Balanced2n.balanced_affine_distance_bound :
    ∀ {n : ℕ},
      4 ≤ n →
        ∀ (f : Balanced2n.Vec (2 * n) → ZMod 2),
          2 * Balanced2n.wt f = 2 ^ (2 * n) →
            ∃ ω c, (Balanced2n.distH f fun x => ω ⬝ᵥ x + c) ≤ 2 ^ (2 * n - 1) - 2 ^ (n - 1) - 4 := by
  sorry

theorem Balanced2n.exists_balanced_even :
    ∀ {n : ℕ}, 1 ≤ n → ∃ f, 2 * Balanced2n.wt f = 2 ^ (2 * n) := by
  sorry

theorem Balanced2n.near_bent_rigidity :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ (f : Balanced2n.Vec (2 * m) → ZMod 2),
          (∀ (ω : Balanced2n.Vec (2 * m)), |Balanced2n.W f ω| ≤ 2 ^ m + 2) →
            ∃ g, Balanced2n.IsBent g ∧ Balanced2n.distH f g ≤ 1 := by
  sorry

theorem Balanced2n.forbidden_bent_window :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {f₁ f₂ : Balanced2n.Vec (2 * m) → ZMod 2},
          Balanced2n.IsBent f₁ →
            2 ≤ Balanced2n.distH f₁ f₂ →
              Balanced2n.distH f₁ f₂ ≤ 2 ^ m - 2 → ¬∀ (ω : Balanced2n.Vec (2 * m)), |Balanced2n.W f₂ ω| ≤ 2 ^ m + 2 := by
  sorry

theorem Balanced2n.quadratic_classify_odd :
    ∀ {n : ℕ},
      2 ≤ n →
        ∀ (Q : Balanced2n.Vec (2 * n - 1) → ZMod 2),
          Balanced2n.IsQuadratic Q →
            Q 0 = 0 →
              ∃ r ≤ n - 1,
                ∑ ω, |Balanced2n.W Q ω| = 2 ^ (2 * n - 1 + r) ∧
                  (Balanced2n.W Q 0 = 0 ∨ |Balanced2n.W Q 0| = 2 ^ (2 * n - 1 - r)) ∧
                    (r = n - 1 →
                      ∃ e p lam,
                        p 0 = 0 ∧
                          Balanced2n.IsBent p ∧
                            ∀ (a : Balanced2n.Vec (2 * (n - 1))) (j : ZMod 2), Q (e (a, j)) = p a + lam * j) := by
  sorry

end