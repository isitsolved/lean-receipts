module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt dc26cf4341fe; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos550.ramsey
--   Erdos550.Kmult

theorem Erdos550.erdos_550 :
    ∀ (k : ℕ) (hk : 2 ≤ k) (m : Fin k → ℕ),
      Monotone m →
        1 ≤ m ⟨0, ⋯⟩ →
          ∃ n0,
            ∀ (n : ℕ),
              n0 ≤ n →
                ∀ {V : Type} [inst : Fintype V] (T : SimpleGraph V),
                  T.IsTree →
                    Fintype.card V = n →
                      Erdos550.ramsey T (Erdos550.Kmult k m) ≤
                        (k - 1) * (Erdos550.ramsey T (Erdos550.Kmult 2 fun j => m (Fin.castLE hk j)) - 1) + m ⟨0, ⋯⟩ := by
  sorry

theorem Erdos550.erdos_550_large :
    ∀ (k : ℕ) (hk : 3 ≤ k) (m : Fin k → ℕ),
      Monotone m →
        1 ≤ m ⟨0, ⋯⟩ →
          ∃ n0,
            ∀ (n : ℕ),
              n0 ≤ n →
                ∀ {V : Type} [inst : Fintype V] (T : SimpleGraph V),
                  T.IsTree →
                    Fintype.card V = n →
                      Erdos550.ramsey T (Erdos550.Kmult k m) ≤
                        (k - 1) * (Erdos550.ramsey T (Erdos550.Kmult 2 fun j => m (Fin.castLE ⋯ j)) - 1) + m ⟨0, ⋯⟩ := by
  sorry

end