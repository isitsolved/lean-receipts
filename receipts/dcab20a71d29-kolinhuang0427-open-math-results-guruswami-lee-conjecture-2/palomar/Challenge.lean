module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt dcab20a71d29; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.GuruswamiLeeConj24.Condition11
--   OpenMath.GuruswamiLeeConj24.symCSPProb
--   OpenMath.JuknaIndClique.GVert
--   OpenMath.JuknaIndClique.juknaGraph
--   OpenMath.JuknaIndClique.GVert.pair
--   OpenMath.KptWronskianRoots.realRootCount
--   OpenMath.KptWronskianRoots.wronskianFn
--   OpenMath.KptWronskianRoots.prefixFn
--   OpenMath.KptWronskianRoots.wronskianPoly
--   OpenMath.NordstromRazborovConj1.DNF
--   OpenMath.NordstromRazborovConj1.IsMinUnsatKDNF
--   OpenMath.NordstromRazborovConj1.dnfSetVars

theorem OpenMath.GuruswamiLeeConj24.guruswami_lee_conjecture_2_4 :
    ∀ (k : ℕ),
      2 ≤ k →
        ∀ (S : Finset ℕ) (hS : S.Nonempty),
          S ⊆ Finset.Icc 1 (k - 1) →
            ¬OpenMath.GuruswamiLeeConj24.Condition11 k S hS →
              ∃ αStar ∈ Set.Ioo 0 1,
                (∀ α ∈ Set.Icc 0 1,
                    α ≠ αStar →
                      OpenMath.GuruswamiLeeConj24.symCSPProb k S α < OpenMath.GuruswamiLeeConj24.symCSPProb k S αStar) ∧
                  deriv (OpenMath.GuruswamiLeeConj24.symCSPProb k S) αStar = 0 ∧
                    deriv (deriv (OpenMath.GuruswamiLeeConj24.symCSPProb k S)) αStar < 0 ∧
                      iteratedDeriv 2 (OpenMath.GuruswamiLeeConj24.symCSPProb k S) αStar < 0 ∧
                        StrictMonoOn (OpenMath.GuruswamiLeeConj24.symCSPProb k S) (Set.Icc 0 αStar) ∧
                          StrictAntiOn (OpenMath.GuruswamiLeeConj24.symCSPProb k S) (Set.Icc αStar 1) := by
  sorry

theorem OpenMath.GuruswamiLeeConj24.guruswami_lee_conjecture_2_4_unique_maximizer :
    ∀ (k : ℕ),
      2 ≤ k →
        ∀ (S : Finset ℕ) (hS : S.Nonempty),
          S ⊆ Finset.Icc 1 (k - 1) →
            ¬OpenMath.GuruswamiLeeConj24.Condition11 k S hS →
              ∃! αStar, αStar ∈ Set.Icc 0 1 ∧ IsMaxOn (OpenMath.GuruswamiLeeConj24.symCSPProb k S) (Set.Icc 0 1) αStar := by
  sorry

theorem OpenMath.JuknaIndClique.corollary2_disjoint_clique_pair_collision :
    ∀ {m k : ℕ}
      {A B : Finset (OpenMath.JuknaIndClique.GVert m k)},
      Disjoint A B →
        (OpenMath.JuknaIndClique.juknaGraph m k).IsClique ↑A →
          (OpenMath.JuknaIndClique.juknaGraph m k).IsClique ↑B →
            k.choose 2 < A.card + B.card →
              have IA := Finset.image OpenMath.JuknaIndClique.GVert.pair A;
              have IB := Finset.image OpenMath.JuknaIndClique.GVert.pair B;
              IA.card = A.card ∧
                IB.card = B.card ∧
                  (IA ∩ IB).Nonempty ∧
                    (1 ≤ IA.card ∧ IA.card ≤ k.choose 2 ∧ (Finset.univ \ IB).card < IA.card) ∧
                      ∀ p ∈ IA ∩ IB,
                        (∃! x, x ∈ A ∧ x.pair = p) ∧
                          (∃! y, y ∈ B ∧ y.pair = p) ∧
                            ∀ x ∈ A,
                              ∀ y ∈ B, x.pair = p → y.pair = p → x ≠ y ∧ ¬(OpenMath.JuknaIndClique.juknaGraph m k).Adj x y := by
  sorry

theorem OpenMath.JuknaIndClique.corollary2_exists_cross_nonedge :
    ∀ {m k : ℕ}
      {A B : Finset (OpenMath.JuknaIndClique.GVert m k)},
      Disjoint A B →
        (OpenMath.JuknaIndClique.juknaGraph m k).IsClique ↑A →
          (OpenMath.JuknaIndClique.juknaGraph m k).IsClique ↑B →
            k.choose 2 < A.card + B.card → ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ ¬(OpenMath.JuknaIndClique.juknaGraph m k).Adj x y := by
  sorry

theorem OpenMath.KptWronskianRoots.not_kpt_section6_open_question :
    ¬∀ (k : ℕ),
        1 ≤ k →
          ∀ (f : Fin k → ℝ → ℝ) (c : Fin k → ℝ),
            (∀ (v : Fin k), AnalyticOnNhd ℝ (f v) Set.univ) →
              (∀ (v : Fin k), c v ≠ 0) →
                (OpenMath.KptWronskianRoots.realRootCount Set.univ fun x => ∑ v, c v * f v x) ≤
                  k - 1 +
                    ∑ i,
                      OpenMath.KptWronskianRoots.realRootCount Set.univ
                        (OpenMath.KptWronskianRoots.wronskianFn (OpenMath.KptWronskianRoots.prefixFn f ⋯)) := by
  sorry

theorem OpenMath.KptWronskianRoots.not_kpt_section6_open_question_polynomial :
    ¬∀ (k : ℕ),
        1 ≤ k →
          ∀ (f : Fin k → Polynomial ℝ) (c : Fin k → ℝ),
            (∀ (v : Fin k), c v ≠ 0) →
              (∑ v, Polynomial.C (c v) * f v).roots.toFinset.card ≤
                k - 1 +
                  ∑ i,
                    (OpenMath.KptWronskianRoots.wronskianPoly (OpenMath.KptWronskianRoots.prefixFn f ⋯)).roots.toFinset.card := by
  sorry

theorem OpenMath.NordstromRazborovConj1.corollary_general_bound :
    ∀ {V : Type u_1} [inst : DecidableEq V] {k : ℕ},
      2 ≤ k →
        ∀ {𝒟 : Finset (OpenMath.NordstromRazborovConj1.DNF V)},
          OpenMath.NordstromRazborovConj1.IsMinUnsatKDNF k 𝒟 →
            2 ≤ 𝒟.card →
              (OpenMath.NordstromRazborovConj1.dnfSetVars 𝒟).card ≤
                  3 * k ^ (k - 1) * 𝒟.card * (𝒟.card - 1) ^ (k - 1) - 2 * 𝒟.card - 1 ∧
                (OpenMath.NordstromRazborovConj1.dnfSetVars 𝒟).card < 3 * k ^ (k - 1) * 𝒟.card ^ k := by
  sorry

theorem OpenMath.NordstromRazborovConj1.nordstrom_razborov_conjecture_1 :
    ∀ {V : Type u_1} [inst : DecidableEq V] {k : ℕ},
      1 ≤ k →
        ∀ {𝒟 : Finset (OpenMath.NordstromRazborovConj1.DNF V)},
          OpenMath.NordstromRazborovConj1.IsMinUnsatKDNF k 𝒟 →
            (OpenMath.NordstromRazborovConj1.dnfSetVars 𝒟).card < 3 * k ^ (k - 1) * 𝒟.card ^ k := by
  sorry

end