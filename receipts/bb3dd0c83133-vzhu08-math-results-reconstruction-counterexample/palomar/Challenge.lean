module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt bb3dd0c83133; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Crossings.C
--   Crossings.rooted
--   Crossings.Realizes
--   Crossings.value
--   Crossings.reliability
--   Crossings.TwinGap
--   Crossings.Matched
--   NodeReliability.Inflection
--   NodeReliability.reliability
--   NodeReliability.tree
--   NodeReliability.ExactlyThree
--   NodeReliability.V

theorem Crossings.reconstruction_counterexample :
    ∃ V W x x_1 G H,
      G.IsTree ∧
        H.IsTree ∧
          Fintype.card V = 30 ∧
            Fintype.card W = 30 ∧
              IsEmpty (G ≃g H) ∧
                (∀ (x_2 : ℝ), Crossings.C G x_2 = Crossings.C H x_2) ∧
                  ∃ e, ∀ (v : V) (x_2 : ℝ), Crossings.rooted G v x_2 = Crossings.rooted H (e v) x_2 := by
  sorry

theorem Crossings.realize :
    ∀ (P : Polynomial ℤ), Crossings.Realizes fun x => x ^ 3 * Crossings.value P x := by
  sorry

theorem Crossings.realize_reliability :
    ∀ (P : Polynomial ℤ),
      ∃ V W x x_1 G H,
        G.Connected ∧
          H.Connected ∧
            P.natDegree + 4 ≤ Fintype.card V ∧
              Fintype.card V = Fintype.card W ∧
                Nat.card ↑G.edgeSet = Nat.card ↑H.edgeSet ∧
                  ∀ p < 1,
                    Crossings.reliability G p - Crossings.reliability H p =
                      p ^ 3 * (1 - p) ^ (Fintype.card V - (P.natDegree + 3)) * Crossings.value P p := by
  sorry

theorem Crossings.prescribe :
    ∀ {k : ℕ} (r : Fin k → ℚ),
      ∃ V W x x_1 G H,
        G.Connected ∧
          H.Connected ∧
            Fintype.card V = Fintype.card W ∧
              Nat.card ↑G.edgeSet = Nat.card ↑H.edgeSet ∧
                ∀ (p : ℝ),
                  0 < p →
                    p < 1 →
                      (Crossings.reliability G p = Crossings.reliability H p ↔ ∃ i, p = ↑(r i)) ∧
                        ∃ a, 0 < a ∧ Crossings.reliability G p - Crossings.reliability H p = a * ∏ i, (p - ↑(r i)) := by
  sorry

theorem Crossings.exactly :
    ∀ (k : ℕ),
      ∃ V W x x_1 G H,
        G.Connected ∧
          H.Connected ∧
            Fintype.card V = Fintype.card W ∧
              Nat.card ↑G.edgeSet = Nat.card ↑H.edgeSet ∧
                Nonempty (Fin k ≃ { p // 0 < p ∧ p < 1 ∧ Crossings.reliability G p = Crossings.reliability H p }) := by
  sorry

theorem Crossings.subtree_realization :
    ∀ (P : Polynomial ℤ), Crossings.TwinGap fun x => x ^ 3 * Crossings.value P x := by
  sorry

theorem Crossings.tree_reliability :
    ∀ (P : Polynomial ℤ),
      ∃ t u,
        Crossings.Matched t u ∧
          P.natDegree + 4 ≤ t.size ∧
            ∀ p < 1,
              Crossings.reliability t.G p - Crossings.reliability u.G p =
                p ^ 3 * (1 - p) ^ (t.size - (P.natDegree + 3)) * Crossings.value P p := by
  sorry

theorem Crossings.tree_prescribe :
    ∀ {k : ℕ} (r : Fin k → ℚ),
      ∃ t u,
        Crossings.Matched t u ∧
          ∀ (p : ℝ),
            0 < p →
              p < 1 →
                (Crossings.reliability t.G p = Crossings.reliability u.G p ↔ ∃ i, p = ↑(r i)) ∧
                  ∃ a, 0 < a ∧ Crossings.reliability t.G p - Crossings.reliability u.G p = a * ∏ i, (p - ↑(r i)) := by
  sorry

theorem Crossings.tree_exactly :
    ∀ (k : ℕ),
      ∃ t u,
        Crossings.Matched t u ∧
          Nonempty (Fin k ≃ { p // 0 < p ∧ p < 1 ∧ Crossings.reliability t.G p = Crossings.reliability u.G p }) := by
  sorry

theorem NodeReliability.tree_one :
    ∀ (m : ℕ),
      1 ≤ m → m ≤ 29 → ∃! t, NodeReliability.Inflection (NodeReliability.reliability (NodeReliability.tree m)) t := by
  sorry

theorem NodeReliability.tree_three :
    ∀ (m : ℕ),
      30 ≤ m → NodeReliability.ExactlyThree (NodeReliability.reliability (NodeReliability.tree m)) := by
  sorry

theorem NodeReliability.counterexample :
    Fintype.card (NodeReliability.V 30) = 33 ∧
      (NodeReliability.tree 30).IsTree ∧
        NodeReliability.ExactlyThree (NodeReliability.reliability (NodeReliability.tree 30)) := by
  sorry

theorem NodeReliability.brown_mol_false :
    ¬∀ (α : Type) [inst : Fintype α] (G : SimpleGraph α),
        G.IsTree → 4 ≤ Fintype.card α → ∃! t, NodeReliability.Inflection (NodeReliability.reliability G) t := by
  sorry

end