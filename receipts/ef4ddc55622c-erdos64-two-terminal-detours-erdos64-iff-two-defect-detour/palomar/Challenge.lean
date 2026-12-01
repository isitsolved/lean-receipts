module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ef4ddc55622c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TerminalCycles.erdos64Statement
--   TerminalCycles.two_defect_detour
--   TerminalCycles.PathBlock
--   TerminalCycles.valence
--   TerminalCycles.hasPowerCycle
--   TerminalCycles.TerminalSide
--   TerminalCycles.smaller_graphs_have_cycle
--   TerminalCycles.lengths
--   TerminalCycles.sumTests
--   TerminalCycles.wedge
--   TerminalCycles.ExceptRoot

theorem TerminalCycles.erdos64_iff_two_defect_detour :
    TerminalCycles.erdos64Statement ↔ TerminalCycles.two_defect_detour := by
  sorry

theorem TerminalCycles.PathBlock.narrow_window_counterexample :
    ∀ {m M n : ℕ} (X : TerminalCycles.PathBlock (m + 1) (M + 1) n),
      1 ≤ m →
        m ≤ M →
          M ≤ 2 * m →
            ∃ r,
              2 ≤ r ∧
                r ≤ 2 * M + 3 ∧
                  ∃ T,
                    ∃ (_ : Finite T),
                      ∃ G,
                        Nat.card T = r * n ∧
                          Nonempty T ∧ (∀ (v : T), 3 ≤ TerminalCycles.valence G v) ∧ ¬TerminalCycles.hasPowerCycle G := by
  sorry

theorem TerminalCycles.PathBlock.narrow_window_refutes_erdos64 :
    ∀ {m M n : ℕ}
      (X : TerminalCycles.PathBlock (m + 1) (M + 1) n), 1 ≤ m → m ≤ M → M ≤ 2 * m → ¬TerminalCycles.erdos64Statement := by
  sorry

theorem TerminalCycles.PathBlock.dyadic_gap_multiplier :
    ∀ (lo hi : ℕ),
      0 < lo → lo ≤ hi → hi < 2 * lo → ∃ q j, hi ≤ q ∧ q ≤ 2 * hi ∧ 2 ^ j < (q + 1) * lo ∧ (q + 1) * hi < 2 ^ (j + 1) := by
  sorry

theorem TerminalCycles.PathBlock.close_without_power :
    ∀ {lo hi n : ℕ} (X : TerminalCycles.PathBlock lo hi n),
      2 < lo →
        (∀ k ≥ 2, ¬(lo ≤ 2 ^ k ∧ 2 ^ k ≤ hi)) →
          ∃ T,
            ∃ (_ : Finite T),
              ∃ G,
                Nat.card T = n ∧ Nonempty T ∧ (∀ (v : T), 3 ≤ TerminalCycles.valence G v) ∧ ¬TerminalCycles.hasPowerCycle G := by
  sorry

theorem TerminalCycles.mixed_sum_tests :
    ∀ {V W Z : Type u_1} [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W)
      (G : SimpleGraph Z) {a x : V} {b y : W},
      TerminalCycles.TerminalSide A a x →
        TerminalCycles.TerminalSide B b y →
          2 ≤ TerminalCycles.valence A a →
            2 ≤ TerminalCycles.valence B b →
              Nat.card V + Nat.card W < Nat.card Z →
                TerminalCycles.smaller_graphs_have_cycle G →
                  ∀ d ≤ 2,
                    ∃ i ∈ TerminalCycles.lengths A a x, ∃ j ∈ TerminalCycles.lengths B b y, ∃ k ≥ 2, i + j + d = 2 ^ k := by
  sorry

theorem TerminalCycles.cut_side_sum_tests :
    ∀ {V Z : Type u_1} [Finite V] (A : SimpleGraph V) (G : SimpleGraph Z) (f : A ↪g G)
      {a x : V},
      x ≠ a →
        2 ≤ TerminalCycles.valence A a →
          2 ≤ TerminalCycles.valence A x →
            (∀ (v : V), v ≠ a → v ≠ x → 3 ≤ TerminalCycles.valence A v) →
              Nat.card Z = 2 * Nat.card V + 1 →
                ¬TerminalCycles.hasPowerCycle G →
                  TerminalCycles.smaller_graphs_have_cycle G → TerminalCycles.sumTests (TerminalCycles.lengths A a x) := by
  sorry

theorem TerminalCycles.cut_side_conclusions :
    ∀ {V Z : Type u_1} [Finite V] (A : SimpleGraph V) (G : SimpleGraph Z)
      (f : A ↪g G) {a x : V},
      x ≠ a →
        2 ≤ TerminalCycles.valence A a →
          2 ≤ TerminalCycles.valence A x →
            (∀ (v : V), v ≠ a → v ≠ x → 3 ≤ TerminalCycles.valence A v) →
              Nat.card Z = 2 * Nat.card V + 1 →
                ¬TerminalCycles.hasPowerCycle G →
                  TerminalCycles.smaller_graphs_have_cycle G →
                    TerminalCycles.sumTests (TerminalCycles.lengths A a x) ∧
                      (∃ v p, p.IsCycle ∧ p.length % 2 = 1) ∧ ∀ (r : Fin 3), ¬∀ i ∈ TerminalCycles.lengths A a x, i % 3 = ↑r := by
  sorry

theorem TerminalCycles.cut_disjoint_odd_cycles :
    ∀ {V W Z : Type u_1} [Finite V] [Finite W] (A : SimpleGraph V)
      (B : SimpleGraph W) (G : SimpleGraph Z) (f : A ↪g G) (g : B ↪g G),
      (∀ (v : V) (w : W), f v ≠ g w) →
        ∀ {a x : V} {b y : W},
          TerminalCycles.TerminalSide A a x →
            TerminalCycles.TerminalSide B b y →
              2 ≤ TerminalCycles.valence A a →
                2 ≤ TerminalCycles.valence B b →
                  Nat.card Z = 2 * Nat.card V + 1 →
                    Nat.card Z = 2 * Nat.card W + 1 →
                      TerminalCycles.smaller_graphs_have_cycle G →
                        ∃ v w p q,
                          p.IsCycle ∧ q.IsCycle ∧ p.length % 2 = 1 ∧ q.length % 2 = 1 ∧ ∀ z ∈ p.support, z ∉ q.support := by
  sorry

theorem TerminalCycles.zero_join_sum :
    ∀ {V W Z : Type u_1} [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W)
      (G : SimpleGraph Z) {a x : V} {b y : W},
      TerminalCycles.TerminalSide A a x →
        TerminalCycles.TerminalSide B b y →
          4 ≤ TerminalCycles.valence A a + TerminalCycles.valence B b →
            Nat.card V + Nat.card W ≤ Nat.card Z →
              TerminalCycles.smaller_graphs_have_cycle G → ∃ k ≥ 2, ∃ l r, l.IsPath ∧ r.IsPath ∧ l.length + r.length = 2 ^ k := by
  sorry

theorem TerminalCycles.one_join_sum :
    ∀ {V W Z : Type u_1} [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W)
      (G : SimpleGraph Z) {a x : V} {b y : W},
      TerminalCycles.TerminalSide A a x →
        TerminalCycles.TerminalSide B b y →
          3 ≤ TerminalCycles.valence A a + TerminalCycles.valence B b →
            Nat.card V + Nat.card W ≤ Nat.card Z →
              TerminalCycles.smaller_graphs_have_cycle G →
                ∃ k ≥ 2, ∃ l r, l.IsPath ∧ r.IsPath ∧ l.length + r.length + 1 = 2 ^ k := by
  sorry

theorem TerminalCycles.two_join_sum :
    ∀ {V W Z : Type u_1} [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W)
      (G : SimpleGraph Z) {a x : V} {b y : W},
      TerminalCycles.TerminalSide A a x →
        TerminalCycles.TerminalSide B b y →
          2 ≤ TerminalCycles.valence A a →
            2 ≤ TerminalCycles.valence B b →
              Nat.card V + Nat.card W < Nat.card Z →
                TerminalCycles.smaller_graphs_have_cycle G →
                  ∃ k ≥ 2, ∃ l r, l.IsPath ∧ r.IsPath ∧ l.length + r.length + 2 = 2 ^ k := by
  sorry

theorem TerminalCycles.wedge_cycle_from_side :
    ∀ {V W : Type u_1} (A : SimpleGraph V) (B : SimpleGraph W) (a : V) (b : W),
      TerminalCycles.hasPowerCycle (TerminalCycles.wedge A B a b) →
        TerminalCycles.hasPowerCycle A ∨ TerminalCycles.hasPowerCycle B := by
  sorry

theorem TerminalCycles.wedge_terminal_split :
    ∀ {V W : Type u_1} (A : SimpleGraph V) (B : SimpleGraph W) (a : V) (b : W)
      (x : V) (y : TerminalCycles.ExceptRoot b) (p : (TerminalCycles.wedge A B a b).Walk (Sum.inl x) (Sum.inr y)),
      p.IsPath → ∃ l r, l.IsPath ∧ r.IsPath ∧ l.length + r.length = p.length := by
  sorry

theorem TerminalCycles.wedge_left_path :
    ∀ {V W : Type u_1} (A : SimpleGraph V) (B : SimpleGraph W) (a : V) (b : W) {x y : V}
      (p : (TerminalCycles.wedge A B a b).Walk (Sum.inl x) (Sum.inl y)), p.IsPath → ∃ q, q.IsPath ∧ q.length = p.length := by
  sorry

end