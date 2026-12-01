module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt baf3c16b53a7; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem TerminalCycles.RootedBlock.one_defect :
    ∀ {V W : Type u_1} [Finite V] [Finite W] (B : SimpleGraph V)
      (G : SimpleGraph W) (z : V),
      2 ≤ TerminalCycles.valence B z →
        (∀ (v : V), v ≠ z → 3 ≤ TerminalCycles.valence B v) →
          2 * Nat.card V < Nat.card W → TerminalCycles.smaller_graphs_have_cycle G → TerminalCycles.hasPowerCycle B := by
  sorry

theorem TerminalCycles.RootedBlock.global_dyadic :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) {s t : V},
      s ≠ t →
        ¬G.Adj s t →
          (∀ (v : V), 3 ≤ TerminalCycles.valence G v) →
            (∀ (v : V), G.Adj v s → G.Adj v t → 4 ≤ TerminalCycles.valence G v) →
              ¬TerminalCycles.hasPowerCycle G →
                TerminalCycles.smaller_graphs_have_cycle G → ∃ k ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ k := by
  sorry

theorem TerminalCycles.RootedBlock.two_terminal_lengths :
    ∀ {V W : Type u_1} [Finite V] [Finite W] (B : SimpleGraph V)
      (G : SimpleGraph W) {s t : V},
      s ≠ t →
        ¬B.Adj s t →
          2 ≤ TerminalCycles.valence B s →
            2 ≤ TerminalCycles.valence B t →
              (∀ (v : V), v ≠ s → v ≠ t → 3 ≤ TerminalCycles.valence B v) →
                Nat.card V < Nat.card W →
                  2 * Nat.card V ≤ Nat.card W + 1 →
                    ¬TerminalCycles.hasPowerCycle B →
                      TerminalCycles.smaller_graphs_have_cycle G →
                        (∃ i ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ i) ∧ ∃ j ≥ 2, ∃ p, p.IsPath ∧ p.length + 1 = 2 ^ j := by
  sorry

theorem TerminalCycles.RootedBlock.odd_cycle_of_lengths :
    ∀ {V : Type u_1} {B : SimpleGraph V} {x y : V},
      (∃ i ≥ 2, ∃ p, p.IsPath ∧ p.length = 2 ^ i) →
        (∃ j ≥ 2, ∃ p, p.IsPath ∧ p.length + 1 = 2 ^ j) → ∃ v w, w.IsCycle ∧ w.length % 2 = 1 := by
  sorry

theorem TerminalCycles.RootedBlock.triangle_closures :
    ∀ {V W : Type u_1} {R : SimpleGraph V} {G : SimpleGraph W} (f : R ↪g G)
      {x y : V} {s t c : W},
      G.Adj s t →
        G.Adj c s →
          G.Adj c t →
            G.Adj s (f x) →
              G.Adj (f y) t →
                (∀ (v : V), f v ≠ s) →
                  (∀ (v : V), f v ≠ t) →
                    (∀ (v : V), f v ≠ c) →
                      ¬TerminalCycles.hasPowerCycle G →
                        ∀ (p : R.Walk x y),
                          p.IsPath →
                            (∃ q, q.IsPath ∧ q.length = p.length + 2) ∧ ∀ k ≥ 2, p.length + 3 ≠ 2 ^ k ∧ p.length + 4 ≠ 2 ^ k := by
  sorry

theorem TerminalCycles.RootedBlock.three_disjoint_odd :
    ∀ {U V W : Type u_1} [Finite U] [Finite V] [Finite W]
      (R : SimpleGraph V) (G : SimpleGraph W) (H : SimpleGraph U) (f : R ↪g G) (g : H ↪g G) {s t c : W},
      G.Adj s t →
        G.Adj c s →
          G.Adj c t →
            (∀ (a : V), f a ≠ c ∧ f a ≠ s ∧ f a ≠ t) →
              (∀ (a : U), g a ≠ c ∧ g a ≠ s ∧ g a ≠ t) →
                (∀ (a : V) (b : U), f a ≠ g b) →
                  ∀ {x y : V},
                    x ≠ y →
                      ¬R.Adj x y →
                        2 ≤ TerminalCycles.valence R x →
                          2 ≤ TerminalCycles.valence R y →
                            (∀ (v : V), v ≠ x → v ≠ y → 3 ≤ TerminalCycles.valence R v) →
                              Nat.card V < Nat.card W →
                                2 * Nat.card V ≤ Nat.card W + 1 →
                                  ¬TerminalCycles.hasPowerCycle G →
                                    TerminalCycles.smaller_graphs_have_cycle G →
                                      ∀ {a b : U},
                                        a ≠ b →
                                          ¬H.Adj a b →
                                            2 ≤ TerminalCycles.valence H a →
                                              2 ≤ TerminalCycles.valence H b →
                                                (∀ (v : U), v ≠ a → v ≠ b → 3 ≤ TerminalCycles.valence H v) →
                                                  Nat.card U < Nat.card W →
                                                    2 * Nat.card U ≤ Nat.card W + 1 →
                                                      ∃ C D E, C.Disjoint D ∧ C.Disjoint E ∧ D.Disjoint E := by
  sorry

end