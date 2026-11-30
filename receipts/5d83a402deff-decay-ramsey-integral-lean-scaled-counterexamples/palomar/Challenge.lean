module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5d83a402deff; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   DecayClassification.RegularModels
--   DecayClassification.TailTest
--   DecayClassification.DecayRamsey
--   DecayClassification.edges
--   DecayClassification.Bounded
--   DecayClassification.MonoClique
--   DecayClassification.regular
--   DecayProducts.BoundedCliques
--   DecayProducts.lexSame
--   DecayProducts.lexApart

theorem DecayClassification.scaled_counterexamples :
    DecayClassification.RegularModels →
      ∀ (a : ℕ → ℝ),
        Antitone a →
          (∀ (i : ℕ), 0 < a i) →
            ¬DecayClassification.TailTest a → ∃ γ, 1 ≤ γ ∧ ¬DecayClassification.DecayRamsey fun i => γ * a i := by
  sorry

theorem DecayClassification.integral_transfer :
    ∀ (a b : ℕ → ℝ),
      Antitone a →
        (∀ (i : ℕ), 0 ≤ a i) →
          (∀ (j : ℕ), 0 < b j) →
            (∀ (j : ℕ), 2 * b (j + 1) ≤ b j) →
              (∀ (j : ℕ), ∃ l ≥ j, 40 * b j < ∑ i ∈ Finset.Icc j l, a (2 * i + 1)) →
                ∀ (N : ℕ),
                  ∃ J ≥ N,
                    ∀ (n : ℕ) (c : Fin n × Fin n → ℕ),
                      (∀ e ∈ DecayClassification.edges n, c e ≤ J) →
                        DecayClassification.Bounded b c →
                          1 ≤ 2 * b J * ↑(DecayClassification.edges n).card →
                            ∃ c',
                              DecayClassification.Bounded a c' ∧
                                ∀ (k : ℕ), DecayClassification.MonoClique k c' → DecayClassification.MonoClique k c := by
  sorry

theorem DecayClassification.good_blocks :
    ∀ (d b : ℕ → ℝ),
      Antitone d →
        (∀ (i : ℕ), 0 ≤ d i) →
          (∀ (j : ℕ), 0 < b j) →
            (∀ (s : ℕ), ∃ l ≥ s, ∑ i ∈ Finset.Icc s l, d i > ∑ i ∈ Finset.Icc s l, 20 * b i) →
              ∀ (N : ℕ),
                ∃ J ≥ N,
                  4 * b J ≤ d J ∧
                    ∀ j ≤ J, d j < 4 * b j → ∃ B ⊆ Finset.Icc j J, 16 * b j ≤ ∑ i ∈ B, d i ∧ ∀ i ∈ B, d i ≤ 4 * b j := by
  sorry

theorem DecayClassification.nonforcing_of_models :
    ∀ (a b : ℕ → ℝ),
      Antitone a →
        (∀ (i : ℕ), 0 ≤ a i) →
          (∀ (j : ℕ), 0 < b j) →
            (∀ (j : ℕ), 2 * b (j + 1) ≤ b j) →
              (∀ (j : ℕ), ∃ l ≥ j, 40 * b j < ∑ i ∈ Finset.Icc j l, a (2 * i + 1)) →
                ∀ (k : ℕ),
                  2 ≤ k →
                    (∀ (L : ℕ),
                        ∃ N,
                          ∀ J ≥ N,
                            ∃ n ≥ L,
                              ∃ c,
                                (∀ e ∈ DecayClassification.edges n, c e ≤ J) ∧
                                  DecayClassification.Bounded b c ∧
                                    1 ≤ 2 * b J * ↑(DecayClassification.edges n).card ∧
                                      ¬DecayClassification.MonoClique k c) →
                      ¬DecayClassification.DecayRamsey a := by
  sorry

theorem DecayClassification.scaled_supply :
    ∀ (a b : ℕ → ℝ),
      Antitone a →
        (∀ (i : ℕ), 0 < a i) →
          (∀ (i : ℕ), 0 < b i) →
            ∀ (C N M : ℕ) (K : ℝ),
              0 < K →
                (∀ r ≥ max 2 N, ∃ l, 1 < 2 * ↑r ^ (C * r) * ∑ i ∈ Finset.Ico r l, a i) →
                  (∀ j ≥ M, b j * ↑(2 * j + 2) ^ (C * (2 * j + 2)) ≤ K) →
                    ∃ γ, 1 ≤ γ ∧ ∀ (j : ℕ), ∃ l ≥ j, 40 * b j < ∑ i ∈ Finset.Icc j l, γ * a (2 * i + 1) := by
  sorry

theorem DecayClassification.regular_tail_comparison :
    ∀ (A : ℝ),
      0 ≤ A → ∀ (C j : ℕ), 1 ≤ j → DecayClassification.regular A (4 * C + 1) j * ↑(2 * j + 2) ^ (C * (2 * j + 2)) ≤ A := by
  sorry

theorem DecayClassification.pack_shared :
    ∀ (d b : ℕ → ℝ),
      (∀ (i : ℕ), 0 ≤ d i) →
        (∀ (j : ℕ), 0 ≤ b j) →
          ∀ (block : ℕ → Finset ℕ) (S : Finset ℕ),
            (∀ j ∈ S, 16 * b j ≤ ∑ i ∈ block j, d i) →
              (∀ j ∈ S, ∀ i ∈ block j, d i ≤ 4 * b j) →
                (∀ j ∈ S, ∑ h ∈ S with j < h, b h ≤ b j) →
                  ∃ A,
                    (∀ j ∈ S, A j ⊆ block j ∧ 2 * b j ≤ ∑ i ∈ A j, d i ∧ ∑ i ∈ A j, d i ≤ 6 * b j) ∧
                      ∀ j ∈ S, ∀ h ∈ S, j ≠ h → Disjoint (A j) (A h) := by
  sorry

theorem DecayClassification.palettes :
    ∀ (a b : ℕ → ℝ),
      Antitone a →
        (∀ (i : ℕ), 0 ≤ a i) →
          (∀ (i : ℕ), 0 ≤ b i) →
            ∀ (J : ℕ),
              (∀ j ≤ J, ∑ h ∈ Finset.Ioc j J, b h ≤ b j) →
                (∀ j ≤ J,
                    a (2 * j + 1) < 4 * b j →
                      ∃ B ⊆ Finset.Icc j J, 16 * b j ≤ ∑ i ∈ B, a (2 * i + 1) ∧ ∀ i ∈ B, a (2 * i + 1) ≤ 4 * b j) →
                  ∃ A,
                    (∀ (j h : ℕ), j ≠ h → Disjoint (A j) (A h)) ∧
                      (∀ (j i : ℕ), i ∈ A j → i ≤ 2 * J + 1) ∧ ∀ j ≤ J, 2 * b j ≤ ∑ i ∈ A j, a i := by
  sorry

theorem DecayClassification.integer_refinement :
    ∀ {α : Type u_1} [DecidableEq α] (E : Finset α) (c : α → ℕ) (a b : ℕ → ℝ),
      Antitone a →
        (∀ (i : ℕ), 0 ≤ a i) →
          ∀ (J : ℕ),
            (∀ e ∈ E, c e ≤ J) →
              (∀ j ≤ J, ↑{e ∈ E | c e = j}.card ≤ b j * ↑E.card) →
                2 ≤ a (2 * J + 1) * ↑E.card →
                  ∀ (A : ℕ → Finset ℕ),
                    (∀ (j h : ℕ), j ≠ h → Disjoint (A j) (A h)) →
                      (∀ (j i : ℕ), i ∈ A j → i ≤ 2 * J + 1) →
                        (∀ j ≤ J, 2 * b j ≤ ∑ i ∈ A j, a i) →
                          ∃ c',
                            (∀ (i : ℕ), ↑{e ∈ E | c' e = i}.card ≤ a i * ↑E.card) ∧
                              ∀ x ∈ E, ∀ y ∈ E, c' x = c' y → c x = c y := by
  sorry

theorem DecayEdgeRefinement.recolor :
    ∀ {α : Type u_1} [DecidableEq α] (E : Finset α) (c : α → ℕ) (A : ℕ → Finset ℕ)
      (cap : ℕ → ℕ),
      (∀ (j h : ℕ), j ≠ h → Disjoint (A j) (A h)) →
        (∀ (j : ℕ), {e ∈ E | c e = j}.card ≤ ∑ i ∈ A j, cap i) →
          ∃ c',
            (∀ e ∈ E, c' e ∈ A (c e)) ∧
              (∀ (i : ℕ), {e ∈ E | c' e = i}.card ≤ cap i) ∧ ∀ x ∈ E, ∀ y ∈ E, c' x = c' y → c x = c y := by
  sorry

theorem DecayProducts.lex_same_clique :
    ∀ {U : Type u_1} {V : Type u_2} {L : Type u_3} [inst : DecidableEq U] [DecidableEq V]
      [Fintype V] (c : U → U → L) (d : V → V → L) {p q : ℕ},
      DecayProducts.BoundedCliques c p →
        DecayProducts.BoundedCliques d q → DecayProducts.BoundedCliques (DecayProducts.lexSame c d) (p * q) := by
  sorry

theorem DecayProducts.lex_apart_clique :
    ∀ {U : Type u_1} {V : Type u_2} {L : Type u_3} {H : Type u_4} [inst : DecidableEq U]
      [DecidableEq V] [Fintype V] (c : U → U → L) (d : V → V → H) {p q : ℕ},
      DecayProducts.BoundedCliques c p →
        DecayProducts.BoundedCliques d q → DecayProducts.BoundedCliques (DecayProducts.lexApart c d) (max p q) := by
  sorry

theorem DecayProducts.equal_fibers :
    ∀ (P m : ℕ), 0 < P → P * (P * m.choose 2) ≤ (P * m).choose 2 := by
  sorry

end