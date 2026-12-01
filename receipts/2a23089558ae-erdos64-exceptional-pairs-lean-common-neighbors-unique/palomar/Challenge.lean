module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2a23089558ae; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TerminalCycles.hasPowerCycle
--   TerminalCycles.outerNeighbors
--   TerminalCycles.valence
--   TerminalCycles.Interior
--   TerminalCycles.identify
--   TerminalCycles.smaller_graphs_have_cycle
--   TerminalCycles.exceptionalPairs
--   TerminalCycles.exceptionalNonedges
--   TerminalCycles.remainder

theorem TerminalCycles.common_neighbors_unique :
    ∀ {V : Type u_1} (G : SimpleGraph V) {s t : V},
      s ≠ t → ¬TerminalCycles.hasPowerCycle G → ∀ {a b : V}, G.Adj s a → G.Adj t a → G.Adj s b → G.Adj t b → a = b := by
  sorry

theorem TerminalCycles.identified_minimum_shared :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) (s t : V),
      3 ≤ (TerminalCycles.outerNeighbors G s t).ncard →
        (∀ (v : V), v ≠ s → v ≠ t → 3 ≤ TerminalCycles.valence G v) →
          (∀ (v : V), G.Adj v s → G.Adj v t → 4 ≤ TerminalCycles.valence G v) →
            ∀ (x : Option (TerminalCycles.Interior s t)), 3 ≤ TerminalCycles.valence (TerminalCycles.identify G s t) x := by
  sorry

theorem TerminalCycles.dyadic_path_unless_cubic_common :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) {s t : V},
      s ≠ t →
        (∀ (v : V), 3 ≤ TerminalCycles.valence G v) →
          ¬TerminalCycles.hasPowerCycle G →
            TerminalCycles.smaller_graphs_have_cycle G →
              (∀ (v : V), G.Adj v s → G.Adj v t → 4 ≤ TerminalCycles.valence G v) →
                ∃ k ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ k := by
  sorry

theorem TerminalCycles.dyadic_path_of_dist_three :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) (s t : V),
      3 ≤ G.dist s t →
        (∀ (v : V), 3 ≤ TerminalCycles.valence G v) →
          ¬TerminalCycles.hasPowerCycle G →
            TerminalCycles.smaller_graphs_have_cycle G → ∃ k ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ k := by
  sorry

theorem TerminalCycles.exceptional_pair_bound :
    ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V),
      (∀ (v : V), 3 ≤ TerminalCycles.valence G v) →
        ¬TerminalCycles.hasPowerCycle G →
          TerminalCycles.smaller_graphs_have_cycle G →
            (TerminalCycles.exceptionalPairs G).card ≤ 3 * {v | TerminalCycles.valence G v = 3}.card := by
  sorry

theorem TerminalCycles.dyadic_path_avoiding_common :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) {s t z : V},
      s ≠ t →
        ¬G.Adj s t →
          G.Adj z s →
            G.Adj z t →
              (∀ (v : V), 3 ≤ TerminalCycles.valence G v) →
                ¬TerminalCycles.hasPowerCycle G →
                  TerminalCycles.smaller_graphs_have_cycle G →
                    (∀ (w : V), G.Adj z w → w ≠ s → w ≠ t → 4 ≤ TerminalCycles.valence G w) →
                      ∃ k ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ k ∧ z ∉ p.support := by
  sorry

theorem TerminalCycles.exceptional_nonedge_cubic_edge :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) {s t : V},
      s ≠ t →
        ¬G.Adj s t →
          (∀ (v : V), 3 ≤ TerminalCycles.valence G v) →
            ¬TerminalCycles.hasPowerCycle G →
              TerminalCycles.smaller_graphs_have_cycle G →
                (¬∃ k ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ k) →
                  ∃ z w,
                    G.Adj z s ∧
                      G.Adj z t ∧
                        TerminalCycles.valence G z = 3 ∧ G.Adj z w ∧ w ≠ s ∧ w ≠ t ∧ TerminalCycles.valence G w = 3 := by
  sorry

theorem TerminalCycles.exceptional_nonedge_bound :
    ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
      [inst_1 : DecidableRel G.Adj],
      (∀ (v : V), 3 ≤ TerminalCycles.valence G v) →
        ¬TerminalCycles.hasPowerCycle G →
          TerminalCycles.smaller_graphs_have_cycle G →
            have C := {v | TerminalCycles.valence G v = 3};
            (TerminalCycles.exceptionalNonedges G).card ≤
              ∑ v ∈ C, {w ∈ G.neighborFinset v | TerminalCycles.valence G w = 3}.card := by
  sorry

theorem TerminalCycles.separated_pair_dyadic_path :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) (c : V)
      (a b : { v // v ≠ c }),
      ¬(SimpleGraph.induce {v | v ≠ c} G).Reachable a b →
        4 ≤ TerminalCycles.valence G c →
          (∀ (v : V), 3 ≤ TerminalCycles.valence G v) →
            ¬TerminalCycles.hasPowerCycle G →
              TerminalCycles.smaller_graphs_have_cycle G →
                ∃ k ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ k ∧ ∃ l r, l.IsPath ∧ r.IsPath ∧ l.append r = p := by
  sorry

theorem TerminalCycles.adjacent_terminal_remainder :
    ∀ {V W : Type u_1} [Finite V] [Finite W] (H : SimpleGraph V)
      (G : SimpleGraph W) (f : H ↪g G) {s t : V},
      H.Adj s t →
        ∀ (x y : TerminalCycles.Interior s t) (c : W),
          (∀ (v : TerminalCycles.Interior s t), H.Adj s ↑v ↔ v = x) →
            (∀ (v : TerminalCycles.Interior s t), H.Adj t ↑v ↔ v = y) →
              (∀ (v : V), f v ≠ c) →
                G.Adj c (f s) →
                  G.Adj c (f t) →
                    Nat.card V < Nat.card W →
                      (∀ (v : TerminalCycles.Interior s t), 3 ≤ TerminalCycles.valence H ↑v) →
                        ¬TerminalCycles.hasPowerCycle G →
                          TerminalCycles.smaller_graphs_have_cycle G →
                            have R := TerminalCycles.remainder H s t;
                            (∃ j ≥ 2, ∃ p, p.IsPath ∧ p.length + 1 = 2 ^ j) ∧
                              ((∀ (v : TerminalCycles.Interior s t),
                                  R.Adj v x → R.Adj v y → 4 ≤ TerminalCycles.valence R v) →
                                ∃ i ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ i) := by
  sorry

theorem TerminalCycles.adjacent_terminal_lift :
    ∀ {V W : Type u_1} (H : SimpleGraph V) (G : SimpleGraph W) (f : H ↪g G)
      {s t : V},
      H.Adj s t →
        ∀ (x y : TerminalCycles.Interior s t),
          H.Adj s ↑x →
            H.Adj t ↑y →
              ∀ (c : W),
                (∀ (v : V), f v ≠ c) →
                  G.Adj c (f s) →
                    G.Adj c (f t) →
                      ¬TerminalCycles.hasPowerCycle G →
                        ∀ (p : (TerminalCycles.remainder H s t).Walk x y),
                          p.IsPath →
                            (∃ q, q.IsPath ∧ q.length = p.length + 2) ∧
                              (∀ k ≥ 2, p.length + 3 ≠ 2 ^ k) ∧ ∀ k ≥ 2, p.length + 4 ≠ 2 ^ k := by
  sorry

theorem TerminalCycles.adjacent_terminal_lengths :
    ∀ {V W : Type u_1} [Finite V] [Finite W] (H : SimpleGraph V)
      (G : SimpleGraph W) (f : H ↪g G) {s t : V},
      H.Adj s t →
        ∀ (x y : TerminalCycles.Interior s t) (c : W),
          (∀ (v : TerminalCycles.Interior s t), H.Adj s ↑v ↔ v = x) →
            (∀ (v : TerminalCycles.Interior s t), H.Adj t ↑v ↔ v = y) →
              (∀ (v : V), f v ≠ c) →
                G.Adj c (f s) →
                  G.Adj c (f t) →
                    Nat.card V < Nat.card W →
                      (∀ (v : TerminalCycles.Interior s t), 3 ≤ TerminalCycles.valence H ↑v) →
                        ¬TerminalCycles.hasPowerCycle G →
                          TerminalCycles.smaller_graphs_have_cycle G →
                            (∃ j ≥ 2, ∃ q, q.IsPath ∧ q.length = 2 ^ j + 1) ∧
                              ((∀ (v : TerminalCycles.Interior s t),
                                  (TerminalCycles.remainder H s t).Adj v x →
                                    (TerminalCycles.remainder H s t).Adj v y →
                                      4 ≤ TerminalCycles.valence (TerminalCycles.remainder H s t) v) →
                                ∃ i ≥ 2, ∃ q, q.IsPath ∧ q.length = 2 ^ i + 2) := by
  sorry

end