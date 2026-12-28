module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2526f85f2f59; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Blockwise.probability
--   Gao.F
--   Gao.chord
--   Gao.IsLeastAffineMajorant
--   Gao.lowerMin
--   BesselGeneral.entry
--   Prizmic.EvenRange
--   Prizmic.OddRange
--   Prizmic.IsMinimum
--   Prizmic.corrected
--   Prizmic.Edges
--   Prizmic.Valid
--   Prizmic.dso
--   Prizmic.predicted
--   Prizmic.pattern
--   ASMPath.ThresholdEmbedded
--   ASMPath.minCost
--   ASMPath.Unindexed
--   ASMPath.ReversalFixed
--   ASMPath.Indexed
--   ASMPath.Alternating
--   ASMPath.minimumOrder
--   Stair.MaxPair
--   Stair.HAdj
--   Stair.YAdj
--   Stair.Table
--   Stair.Vertex
--   Stair.Gap
--   Stair.countH
--   Stair.count4
--   Stair.slack
--   QiGeneral.R
--   QiArc.A
--   QiSine.B
--   QiReal.La

theorem Blockwise.two_terms :
    ∃ M,
      ∀ᶠ (n : ℕ) in Filter.atTop, |Blockwise.probability n - Real.exp (-2) * (2 / ↑n ^ 2 + 6 / ↑n ^ 3)| ≤ M / ↑n ^ 4 := by
  sorry

theorem Gao.gao :
    ∃ L Q U,
      1 < L ∧
        L < Real.eulerMascheroniConstant + 1 / 2 ∧
          Real.eulerMascheroniConstant + 1 / 2 < Real.exp 1 ∧
            Real.exp 1 < Q ∧
              Q < 3 ∧
                3 < U ∧
                  U < 4 ∧
                    (∃! s, s ∈ Set.Ioo 0 1 ∧ Gao.F L s = s ∧ deriv (Gao.F L) s = 1) ∧
                      ∀ q > 0,
                        StrictMonoOn (Gao.F q) (Set.Ioo 0 1) ∧
                          ((∀ s ∈ Set.Ioo 0 1, s < Gao.F q s) ↔ q < L) ∧
                            (StrictConvexOn ℝ (Set.Ioo 0 1) (Gao.F q) ↔ q ≤ Q) ∧
                              ((∀ s ∈ Set.Ioo 0 1, Gao.F q s < Gao.chord (Gao.F q) s) ↔ q ≤ U) ∧
                                (∀ (g : ℝ → ℝ), Gao.IsLeastAffineMajorant (Gao.F q) g ↔ g = Gao.chord (Gao.F q) ∧ q ≤ U) ∧
                                  ((¬∃ g, Gao.IsLeastAffineMajorant (Gao.F q) g) ↔ U < q) ∧
                                    (Gao.lowerMin Gao.F q = 0 ↔ q = L) ∧
                                      (deriv (deriv (Gao.F q)) 0 = 0 ↔ q = Q) ∧
                                        (Gao.F q 1 - Gao.F q 0 = deriv (Gao.F q) 0 ↔ q = U) := by
  sorry

theorem BesselGeneral.coefficient_inequality :
    ∀ (ν : ℝ) (hν : -1 / 2 < ν) (N i : ℕ),
      ν ≤ 50 ∨ N ≤ 52 →
        1 ≤ i →
          i < 2 * N →
            have p := ⟨ν + 1, ⋯⟩;
            BesselGeneral.entry p N (i - 1) * BesselGeneral.entry p N (i + 1) ≤ BesselGeneral.entry p N i ^ 2 := by
  sorry

theorem Prizmic.complete_minimum :
    ∀ {n m r s R : ℕ},
      Prizmic.EvenRange n m r s ∧ R = r ∨ Prizmic.OddRange n m r s ∧ R = r + 1 →
        Prizmic.IsMinimum n m (Prizmic.corrected n m R).value ∧
          ∀ (E : Prizmic.Edges),
            Prizmic.Valid n m E → (Prizmic.dso E = (Prizmic.corrected n m R).value ↔ (Prizmic.corrected n m R).wins E) := by
  sorry

theorem Prizmic.prediction_exact :
    ∀ {n m r s R : ℕ},
      Prizmic.EvenRange n m r s ∧ R = r ∨ Prizmic.OddRange n m r s ∧ R = r + 1 →
        (Prizmic.IsMinimum n m (Prizmic.predicted m R) ↔ (Prizmic.pattern n m R).M = 0) := by
  sorry

theorem ASMPath.threshold_minimum :
    ∀ (N : ℕ) (w : ℕ → Bool) (n : ℤ),
      (∃ p, ASMPath.ThresholdEmbedded N n w p) ↔ 2 + ASMPath.minCost N w ≤ n := by
  sorry

theorem ASMPath.count_unindexed :
    ∀ (N : ℕ) (m : ℤ) (w : ℕ → Bool),
      0 < N →
        Fintype.card (ASMPath.Unindexed N m w) =
          if ASMPath.ReversalFixed N w then Fintype.card (ASMPath.Indexed N m w) / 2
          else Fintype.card (ASMPath.Indexed N m w) := by
  sorry

theorem ASMPath.alternating_asymptotic :
    ∀ (W : ℕ → ℕ → Bool),
      (∀ (L : ℕ), ASMPath.Alternating (L - 1) (W L)) →
        (fun L => ↑(ASMPath.minimumOrder (L - 1) (W L)) - √(3 * ↑L)) =O[Filter.atTop] fun x => 1 := by
  sorry

theorem Stair.square_decomposition :
    ∀ {h k : ℕ},
      h + 2 ≤ k → ∃ e, ∀ (x y : Stair.MaxPair (k * k + h)), Stair.HAdj x y ↔ Stair.YAdj (e x) (e y) := by
  sorry

theorem Stair.product_decomposition :
    ∀ {h k : ℕ},
      h + 1 ≤ k → ∃ e, ∀ (x y : Stair.MaxPair (k * (k + 1) + h)), Stair.HAdj x y ↔ Stair.YAdj (e x) (e y) := by
  sorry

theorem Stair.stable_total :
    ∀ {q r a b h d : ℕ},
      Stair.Table q r a b h d →
        Nonempty (Stair.Vertex q r) → Stair.Gap q r → Stair.countH q = ∑ j, Stair.count4 (Stair.slack j) := by
  sorry

theorem QiGeneral.arbitrary_truncation :
    ∀ (n q : ℕ),
      216 * (n + 2) ^ 2 ≤ q →
        ∃ k,
          1 ≤ k ∧
            k ≤ 16 * (n + 2) ^ 2 + 2 ∧
              iteratedDeriv (2 * k) (fun x => Real.log (QiGeneral.R q (n + 1) x)) 0 < 0 ∧
                ∀ᶠ (y : ℝ) in nhds 0, iteratedDeriv (2 * k) (fun x => Real.log (QiGeneral.R q (n + 1) x)) y < 0 := by
  sorry

theorem QiArc.seventh_conjecture :
    ∀ (n : ℕ), StrictConcaveOn ℝ (Set.Ioo 0 1) fun x => Real.log (QiArc.A n x) := by
  sorry

theorem QiSine.eighth_conjecture :
    ∀ (n : ℕ), StrictConcaveOn ℝ (Set.Ioo (-1) 1) fun x => QiSine.B n x / QiSine.B (n + 1) x := by
  sorry

theorem QiArc.ninth_conjecture :
    ∀ (n : ℕ), StrictMonoOn (fun x => QiArc.A n x / QiArc.A (n + 1) x) (Set.Ioi 0) := by
  sorry

theorem QiReal.original_location :
    ∀ {a ξ : ℝ},
      150 ≤ a → 1 < ξ → deriv (deriv (QiReal.La a)) ξ = 0 → |ξ - (1 + 1 / (2 * a))| ≤ 54 / a ^ 2 := by
  sorry

end