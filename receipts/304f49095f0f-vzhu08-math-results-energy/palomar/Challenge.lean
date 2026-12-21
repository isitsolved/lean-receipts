module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 304f49095f0f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem RareProjection.energy :
    ∀ {J : Type u_1} {A : Type u_2} {I : Type u_3} {Ω : Type u_4} [inst : Fintype J]
      [inst_1 : Fintype A] [inst_2 : Fintype I] [inst_3 : Fintype Ω] [inst_4 : DecidableEq I] (m : ℕ) (D : J → Finset A)
      (g : A → I) (p : Ω → ℝ) (w : A → Ω → ℝ) (q : I → Ω → ℝ) (x : J → A → ℝ) (z : J → ℝ),
      (∀ (o : Ω), 0 ≤ p o) →
        (∀ (a : A) (o : Ω), 0 ≤ w a o) →
          (∀ (i : I) (o : Ω), ∑ a with g a = i, w a o ≤ q i o) →
            (∀ (j : J), (D j).card ≤ m) →
              (∀ (j : J), z j ≤ (∑ a ∈ D j, x j a) ^ 2) →
                (∀ (a : A), ∑ j, x j a ^ 2 ≤ ∑ o, p o * w a o ^ 2) → ∑ j, z j ≤ ↑m * ∑ o, p o * ∑ i, q i o ^ 2 := by
  sorry

end