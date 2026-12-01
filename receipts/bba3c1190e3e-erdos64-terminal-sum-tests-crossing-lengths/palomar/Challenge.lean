module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt bba3c1190e3e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TerminalCycles.RootedBlock.bridge
--   TerminalCycles.RootedBlock.leftCopy
--   TerminalCycles.RootedBlock.rightCopy
--   TerminalCycles.RootedBlock.internalLengths

theorem TerminalCycles.RootedBlock.crossing_lengths :
    ∀ {V : Type u_1} (B : SimpleGraph V) (s t : V)
      (p :
        (TerminalCycles.RootedBlock.bridge B s).Walk (TerminalCycles.RootedBlock.leftCopy t)
          (TerminalCycles.RootedBlock.rightCopy t)),
      p.IsPath → ∃ a ∈ TerminalCycles.lengths B s t, ∃ b ∈ TerminalCycles.lengths B s t, p.length = a + b + 1 := by
  sorry

theorem TerminalCycles.RootedBlock.adjacent_dyadic :
    ∀ {V W : Type u_1} [Finite V] [Finite W] (B : SimpleGraph V)
      (G : SimpleGraph W) {s t : V},
      B.Adj s t →
        2 ≤ TerminalCycles.valence B s →
          2 ≤ TerminalCycles.valence B t →
            (∀ (v : V), B.Adj v s → B.Adj v t → False) →
              (∀ (v : V), v ≠ s → v ≠ t → 3 ≤ TerminalCycles.valence B v) →
                2 * Nat.card V ≤ Nat.card W + 1 →
                  ¬TerminalCycles.hasPowerCycle B →
                    TerminalCycles.smaller_graphs_have_cycle G → ∃ k ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ k := by
  sorry

theorem TerminalCycles.RootedBlock.positive_offsets :
    ∀ {V W : Type u_1} [Finite V] [Finite W] (B : SimpleGraph V)
      (G : SimpleGraph W) {s t : V},
      s ≠ t →
        2 ≤ TerminalCycles.valence B s →
          2 ≤ TerminalCycles.valence B t →
            (∀ (v : V), v ≠ s → v ≠ t → 3 ≤ TerminalCycles.valence B v) →
              2 * Nat.card V < Nat.card W →
                ¬TerminalCycles.hasPowerCycle B →
                  TerminalCycles.smaller_graphs_have_cycle G →
                    ∀ d ∈ {1, 2},
                      ∃ a ∈ TerminalCycles.lengths B s t, ∃ b ∈ TerminalCycles.lengths B s t, ∃ k ≥ 2, a + b + d = 2 ^ k := by
  sorry

theorem TerminalCycles.RootedBlock.full_cut_test :
    ∀ {V W : Type u_1} [Finite V] [Finite W] (H : SimpleGraph V)
      (G : SimpleGraph W) (f : H ↪g G) {s t : V} {c : W},
      s ≠ t →
        (∀ (v : V), f v ≠ c) →
          G.Adj c (f s) →
            G.Adj c (f t) →
              2 ≤ TerminalCycles.valence H s →
                2 ≤ TerminalCycles.valence H t →
                  (∀ (v : V), v ≠ s → v ≠ t → 3 ≤ TerminalCycles.valence H v) →
                    Nat.card W = 2 * Nat.card V + 1 →
                      ¬TerminalCycles.hasPowerCycle G →
                        TerminalCycles.smaller_graphs_have_cycle G →
                          TerminalCycles.sumTests (TerminalCycles.lengths H s t) ∧
                            (∃ i ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ i) ∧
                              (∀ n ∈ TerminalCycles.lengths H s t, ∀ k ≥ 2, n + 2 ≠ 2 ^ k) ∧
                                ∃ v w, w.IsCycle ∧ w.length % 2 = 1 := by
  sorry

theorem TerminalCycles.RootedBlock.trimmed_two_and_five :
    ∀ {V W : Type u_1} [Finite V] [Finite W] (H : SimpleGraph V)
      (G : SimpleGraph W) {s t x y : V},
      H.Adj s t →
        (∀ (v : V), H.Adj s v → v = t ∨ v = x) →
          (∀ (v : V), H.Adj t v → v = s ∨ v = y) →
            2 ≤ TerminalCycles.valence H s →
              2 ≤ TerminalCycles.valence H t →
                (∀ (v : V), H.Adj v s → H.Adj v t → False) →
                  (∀ (v : V), v ≠ s → v ≠ t → 3 ≤ TerminalCycles.valence H v) →
                    2 * Nat.card V < Nat.card W →
                      ¬TerminalCycles.hasPowerCycle H →
                        TerminalCycles.smaller_graphs_have_cycle G →
                          (∀ n ∈ TerminalCycles.lengths H s t, ∀ k ≥ 2, n + 2 ≠ 2 ^ k) →
                            (∃ l ∈ TerminalCycles.RootedBlock.internalLengths H s t x y, ∃ i ≥ 2, l + 2 = 2 ^ i) ∧
                              ∃ a ∈ TerminalCycles.RootedBlock.internalLengths H s t x y,
                                ∃ b ∈ TerminalCycles.RootedBlock.internalLengths H s t x y, ∃ k ≥ 2, a + b + 5 = 2 ^ k := by
  sorry

end