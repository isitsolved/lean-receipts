module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e829de4b92e0; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Hobbs.Statement

theorem Hobbs.claw_free_power_cycle :
    ∀ {V : Type u_1} [Finite V] [Nonempty V] (G : SimpleGraph V),
      (∀ (v : V), 3 ≤ Nat.card ↑(G.neighborSet v)) →
        (∀ {v a b c : V}, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) →
          ∃ k, 2 ≤ k ∧ ∃ v W, W.IsCycle ∧ W.length = 2 ^ k := by
  sorry

theorem Hobbs.hobbs :
    Hobbs.Statement := by
  sorry

end