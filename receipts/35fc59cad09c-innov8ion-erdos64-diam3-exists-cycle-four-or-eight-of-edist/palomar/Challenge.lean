module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 35fc59cad09c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Erdos64Diam3.exists_cycle_four_or_eight_of_edist_le_three :
    ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
      [inst_1 : DecidableRel G.Adj],
      G.minDegree ≥ 4 → (∀ (u v : V), G.edist u v ≤ 3) → ∃ v c, c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  sorry

theorem Erdos64Diam3.exists_cycle_four_or_eight_of_ediam_le_three :
    ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
      [inst_1 : DecidableRel G.Adj], G.minDegree ≥ 4 → G.ediam ≤ 3 → ∃ v c, c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  sorry

theorem Erdos64Diam3.exists_cycle_four_or_eight_of_connected_diam_le_three :
    ∀ {V : Type u_1} [inst : Fintype V]
      (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj],
      G.minDegree ≥ 4 → G.Connected → G.diam ≤ 3 → ∃ v c, c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  sorry

theorem Erdos64Diam3.erdos_64_of_minDegree_ge_four_ediam_le_three :
    ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
      [inst_1 : DecidableRel G.Adj], G.minDegree ≥ 4 → G.ediam ≤ 3 → ∃ k v c, k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  sorry

theorem Erdos64Diam3.erdos_64_of_minDegree_ge_four_connected_diam_le_three :
    ∀ {V : Type u_1} [inst : Fintype V]
      (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj],
      G.minDegree ≥ 4 → G.Connected → G.diam ≤ 3 → ∃ k v c, k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  sorry

end