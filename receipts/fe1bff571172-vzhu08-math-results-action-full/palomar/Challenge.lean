module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fe1bff571172; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem SupPeriods.action_full :
    ∀ {n : ℕ} {X : Type} (x : X → Fin n → ℝ),
      Function.Injective x →
        ∀ {G : Type} [inst : AddCommGroup G] (T : G → X → X),
          (∀ (u : X), T 0 u = u) →
            (∀ (g h : G) (u : X), T (g + h) u = T g (T h u)) →
              (∀ (u v : X), ∃ g, T g u = v) →
                (∀ (g : G) (u v : X), dist (x (T g u)) (x (T g v)) = dist (x u) (x v)) →
                  ∀ [inst : Fintype X],
                    Fintype.card X ≤ 2 ^ n ∧
                      ∃ s,
                        (∀ (u v : X),
                            u ≠ v →
                              ∃ i,
                                x u i - x v i = dist (x u) (x v) ∧ s u i = true ∧ s v i = false ∨
                                  x v i - x u i = dist (x u) (x v) ∧ s v i = true ∧ s u i = false) ∧
                          ∀ (ε : ℝ),
                            0 < ε →
                              have y := fun u i => x u i + ε * if s u i = true then 1 else -1;
                              Function.Injective y ∧
                                (∀ (u v : X), u ≠ v → dist (y u) (y v) = dist (x u) (x v) + 2 * ε) ∧
                                  (∀ (g : G) (u v : X), dist (y (T g u)) (y (T g v)) = dist (y u) (y v)) ∧
                                    ∀ (a b c : X),
                                      a ≠ b → b ≠ c → a ≠ c → dist (y a) (y c) < dist (y a) (y b) + dist (y b) (y c) := by
  sorry

end