module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 324db25f740f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TerminalCycles.valence
--   TerminalCycles.hasPowerCycle
--   TerminalCycles.smaller_graphs_have_cycle
--   TerminalCycles.sumTests
--   TerminalCycles.lengths
--   TerminalCycles.identify
--   TerminalCycles.Interior
--   TerminalCycles.completeEdge
--   TerminalCycles.specimen

theorem TerminalCycles.cut_side_paths :
    ∀ {V W : Type u_1} [Finite V] [Finite W] (H : SimpleGraph V) (G : SimpleGraph W)
      (f : H ↪g G) (s t : V) (c : W),
      s ≠ t →
        ¬H.Adj s t →
          (∀ (v : V), f v ≠ c) →
            G.Adj c (f s) →
              G.Adj c (f t) →
                Nat.card V < Nat.card W →
                  2 ≤ TerminalCycles.valence H s →
                    2 ≤ TerminalCycles.valence H t →
                      (∀ (v : V), v ≠ s → v ≠ t → 3 ≤ TerminalCycles.valence H v) →
                        ¬TerminalCycles.hasPowerCycle G →
                          TerminalCycles.smaller_graphs_have_cycle G →
                            (∃ i ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ i) ∧
                              (∃ j ≥ 2, ∃ p, p.IsPath ∧ p.length + 1 = 2 ^ j) ∧
                                ∀ (p : H.Walk s t), p.IsPath → ∀ k ≥ 2, p.length + 2 ≠ 2 ^ k := by
  sorry

theorem TerminalCycles.odd_cycle_of_sum_tests :
    ∀ {V : Type u_1} {G : SimpleGraph V} {s t : V},
      TerminalCycles.sumTests (TerminalCycles.lengths G s t) → ∃ u c, c.IsCycle ∧ c.length % 2 = 1 := by
  sorry

theorem TerminalCycles.no_constant_residue :
    ∀ (S : Set ℕ), TerminalCycles.sumTests S → ∀ (r : Fin 3), ¬∀ a ∈ S, a % 3 = ↑r := by
  sorry

theorem TerminalCycles.balanced_order_of_dyadic_distance :
    ∀ {V W : Type u_1} [Finite V] [Finite W] (H : SimpleGraph V)
      (s t : V) {i : ℕ},
      H.dist s t = 2 ^ i →
        Nat.card W = 2 * Nat.card V + 1 →
          (∃ j ≥ 2, ∃ p, p.IsPath ∧ p.length + 1 = 2 ^ j) → 2 * H.dist s t ≤ Nat.card V ∧ 4 * H.dist s t + 1 ≤ Nat.card W := by
  sorry

theorem TerminalCycles.identification_forces_dyadic_path :
    ∀ {V : Type u_1} (G : SimpleGraph V) (s t : V),
      s ≠ t →
        ¬TerminalCycles.hasPowerCycle G →
          TerminalCycles.hasPowerCycle (TerminalCycles.identify G s t) → ∃ k ≥ 2, ∃ q, q.IsPath ∧ q.length = 2 ^ k := by
  sorry

theorem TerminalCycles.critical_edge_forces_path :
    ∀ {V : Type u_1} (G : SimpleGraph V) (a b : V),
      TerminalCycles.hasPowerCycle G →
        ¬TerminalCycles.hasPowerCycle (G.deleteEdges {s(a, b)}) → ∃ k ≥ 2, ∃ p, p.IsPath ∧ p.length + 1 = 2 ^ k := by
  sorry

theorem TerminalCycles.forbidden_plus_two :
    ∀ {V W : Type u_1} {H : SimpleGraph V} {G : SimpleGraph W} (f : H ↪g G) {c : W}
      {s t : V},
      s ≠ t →
        (∀ (v : V), f v ≠ c) →
          G.Adj c (f s) →
            G.Adj c (f t) → ¬TerminalCycles.hasPowerCycle G → ∀ (p : H.Walk s t), p.IsPath → ∀ k ≥ 2, p.length + 2 ≠ 2 ^ k := by
  sorry

theorem TerminalCycles.identified_minimum :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) (s t : V),
      ¬G.Adj s t →
        (∀ (v : V), G.Adj v s → G.Adj v t → False) →
          2 ≤ TerminalCycles.valence G s →
            2 ≤ TerminalCycles.valence G t →
              (∀ (v : V), v ≠ s → v ≠ t → 3 ≤ TerminalCycles.valence G v) →
                ∀ (x : Option (TerminalCycles.Interior s t)), 3 ≤ TerminalCycles.valence (TerminalCycles.identify G s t) x := by
  sorry

theorem TerminalCycles.completed_minimum :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) (s t : V),
      s ≠ t →
        ¬G.Adj s t →
          2 ≤ TerminalCycles.valence G s →
            2 ≤ TerminalCycles.valence G t →
              (∀ (v : V), v ≠ s → v ≠ t → 3 ≤ TerminalCycles.valence G v) →
                ∀ (x : V), 3 ≤ TerminalCycles.valence (TerminalCycles.completeEdge G s t) x := by
  sorry

theorem TerminalCycles.specimen_passes :
    TerminalCycles.sumTests TerminalCycles.specimen := by
  sorry

theorem TerminalCycles.specimen_avoids_powers :
    ∀ k ≥ 2, 2 ^ k ∉ TerminalCycles.specimen := by
  sorry

end