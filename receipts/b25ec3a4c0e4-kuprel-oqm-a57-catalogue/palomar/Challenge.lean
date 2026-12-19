module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b25ec3a4c0e4; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   A57.Order.Shape
--   A57.Order.geometry
--   A57.Order.difference
--   A57.Order.scalarList
--   A57.Compute.records
--   A57.Order.OneBlock
--   A57.Order.Diagram
--   A57.Order.Packet.realize
--   A57.Compute.listAll
--   A57.Order.emit
--   A57.Compute.work
--   A57.Compute.factor

theorem A57.catalogue :
    ∀ (V : Type u_1) [inst : Fintype V] [inst_1 : DecidableEq V],
      (∀ (Q : Matrix V V ℝ) (hq : Q.transpose * Q = 1),
          (A57.Order.Shape Q ∧ (A57.Order.geometry hq).Nonzero (A57.Order.difference Q) ↔
              ∃ E ∈ A57.Order.scalarList V, E.code.frame = Q) ∧
            ((∃ E ∈ A57.Order.scalarList V, E.code.frame = Q) ↔
                ∃ Z T, (Z, T) ∈ A57.Compute.records V 245760 ∧ ∃ a, a.Q = Q) ∧
              ((∃ Z T, (Z, T) ∈ A57.Compute.records V 245760 ∧ ∃ a, a.Q = Q) ↔
                ∃ G D,
                  G.Connected ∧
                    (∃! M,
                        (∀ (u v : V),
                            Filter.Tendsto
                              (fun T =>
                                (∫ (t : ℝ) in 0..T,
                                    ‖NormedSpace.exp ((↑t * Complex.I) • SimpleGraph.adjMatrix ℂ G) u v‖ ^ 2) /
                                  T)
                              Filter.atTop (nhds (M u v))) ∧
                          M.rank = 2) ∧
                      D.Split ∧ D.Q = Q)) ∧
        (∀ (Q : Matrix V V ℝ),
            Q.transpose * Q = 1 →
              ((∃ p, A57.Order.OneBlock p.code.frame Q p.value) ↔
                ∃ G D,
                  G.Connected ∧
                    (∃! M,
                        (∀ (u v : V),
                            Filter.Tendsto
                              (fun T =>
                                (∫ (t : ℝ) in 0..T,
                                    ‖NormedSpace.exp ((↑t * Complex.I) • SimpleGraph.adjMatrix ℂ G) u v‖ ^ 2) /
                                  T)
                              Filter.atTop (nhds (M u v))) ∧
                          M.rank = 2) ∧
                      D.Q = Q)) ∧
          (∀ (E : A57.Order.Diagram V) (X : Matrix V V ℝ),
              X ∈ Finset.image E.code.read E.code.selected ↔
                ∃ G D,
                  SimpleGraph.adjMatrix ℝ G = X ∧
                    G.Connected ∧ (SpectralMixing.timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = E.code.frame) ∧
            (∀ (X : Matrix V V ℝ),
                (∃ E ∈ A57.Order.scalarList V, ∃ z ∈ E.code.selected, E.code.read z = X) ↔
                  ∃ G,
                    SimpleGraph.adjMatrix ℝ G = X ∧
                      G.Connected ∧
                        ∃! M,
                          (∀ (u v : V),
                              Filter.Tendsto
                                (fun T =>
                                  (∫ (t : ℝ) in 0..T,
                                      ‖NormedSpace.exp ((↑t * Complex.I) • SimpleGraph.adjMatrix ℂ G) u v‖ ^ 2) /
                                    T)
                                Filter.atTop (nhds (M u v))) ∧
                            M.rank = 2) ∧
              Function.Bijective (A57.Order.Packet.realize V) ∧
                (∀ (X : Matrix V V ℚ),
                    X ∈ A57.Compute.listAll V 245760 ↔
                      ∃ G,
                        X = SimpleGraph.adjMatrix ℚ G ∧
                          G.Connected ∧
                            ∃! M,
                              (∀ (u v : V),
                                  Filter.Tendsto
                                    (fun T =>
                                      (∫ (t : ℝ) in 0..T,
                                          ‖NormedSpace.exp ((↑t * Complex.I) • SimpleGraph.adjMatrix ℂ G) u v‖ ^ 2) /
                                        T)
                                    Filter.atTop (nhds (M u v))) ∧
                                M.rank = 2) ∧
                  ∀ (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj],
                    G.Connected →
                      (∀ (x y x' y' : V),
                          G.dist x y = G.dist x' y' →
                            ∀ (i j : ℕ),
                              {z | G.dist x z = i ∧ G.dist y z = j}.card = {z | G.dist x' z = i ∧ G.dist y' z = j}.card) →
                        (∀ (r : ℕ), 0 < r → r ≤ G.diam → (SimpleGraph.fromRel fun x y => G.dist x y = r).Connected) →
                          ∃! M,
                            (∀ (u v : V),
                                Filter.Tendsto
                                  (fun T =>
                                    (∫ (t : ℝ) in 0..T,
                                        ‖NormedSpace.exp ((↑t * Complex.I) • SimpleGraph.adjMatrix ℂ G) u v‖ ^ := by
  sorry

theorem A57.which_bases :
    ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] {K : ℕ},
      245760 ≤ K →
        ∀ (Q : Matrix V V ℝ) (hq : Q.transpose * Q = 1),
          (A57.Order.Shape Q ∧ (A57.Order.geometry hq).Nonzero (A57.Order.difference Q) ↔
              ∃ E ∈ A57.Order.scalarList V, E.code.frame = Q) ∧
            ((∃ E ∈ A57.Order.scalarList V, E.code.frame = Q) ↔ ∃ Z T, (Z, T) ∈ A57.Compute.records V K ∧ ∃ a, a.Q = Q) ∧
              ((∃ Z T, (Z, T) ∈ A57.Compute.records V K ∧ ∃ a, a.Q = Q) ↔
                ∃ G D,
                  G.Connected ∧
                    (∃! M,
                        (∀ (u v : V),
                            Filter.Tendsto
                              (fun T =>
                                (∫ (t : ℝ) in 0..T,
                                    ‖NormedSpace.exp ((↑t * Complex.I) • SimpleGraph.adjMatrix ℂ G) u v‖ ^ 2) /
                                  T)
                              Filter.atTop (nhds (M u v))) ∧
                          M.rank = 2) ∧
                      D.Split ∧ D.Q = Q) := by
  sorry

theorem A57.listing :
    ∀ (K : ℕ),
      245760 ≤ K →
        (∀ (n : ℕ),
            (Multiset.map SpectralMixing.Layers.Exact.liftMatrix (A57.Compute.listAll (Fin n) K)).toFinset =
              A57.Order.emit (Fin n)) ∧
          (∀ (n : ℕ), (A57.Compute.listAll (Fin n) K).card ≤ A57.Compute.work (Fin n) K) ∧
            (∀ n ≥ 2,
                A57.Compute.work (Fin n) K ^ 245760 ≤ A57.Compute.factor n K ^ 245760 * 2 ^ (122879 * n * n + 123264 * n)) ∧
              (∃ c, ∀ n ≥ 2, A57.Compute.work (Fin n) K ^ 245760 ≤ n ^ (c * n) * 2 ^ (122879 * n * n)) ∧
                ∀ (d : ℕ),
                  ∃ N,
                    ∀ n ≥ N,
                      ∀ (C : Finset (SimpleGraph (Fin n))),
                        (∀ (G : SimpleGraph (Fin n)), G.Connected → ∃ H ∈ C, Nonempty (G ≃g H)) →
                          A57.Compute.work (Fin n) K * n ^ (d * n) < C.card := by
  sorry

end