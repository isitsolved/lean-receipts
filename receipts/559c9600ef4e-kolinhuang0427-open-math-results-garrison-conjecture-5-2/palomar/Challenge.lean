module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 559c9600ef4e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Garrison240109497Conj52.IsWeaklyConsecutive
--   OpenMath.Garrison240109497Conj52.IsWeaklyConsecutivePerm
--   OpenMath.Garrison240109497Conj52.lcmIcc
--   OpenMath.Li250512035Conj7.Hypergraph3
--   OpenMath.Vasilyev261120344Q73.IsDivergentOrbit
--   OpenMath.Vasilyev261120344Q73.T
--   OpenMath.Vasilyev261120344Q73.IsPeriodicPoint
--   OpenMath.Vasilyev261120344Q73.Orbit
--   OpenMath.Vasilyev261120344Q73.EventuallyCoincide
--   OpenMath.Vasilyev261120344Q73.U
--   OpenMath.Vasilyev261120344Q73.trapMap
--   OpenMath.Ackelsberg260412864Ques163.intervalOne
--   OpenMath.Ackelsberg260412864Ques163.MeetsAllResidues
--   OpenMath.Ackelsberg260412864Ques163.finSumset
--   OpenMath.Ackelsberg260412864Ques164.PosGrid
--   OpenMath.Ackelsberg260412864Ques164.lowerDensity
--   OpenMath.Ackelsberg260412864Ques164.sumset2
--   OpenMath.Ackelsberg260412864Ques164.finiteUnionTranslates
--   OpenMath.Ackelsberg260412864Ques164.Hpos
--   OpenMath.Ciobanu260422375Conj1.evalWord
--   OpenMath.Ciobanu260422375Conj1.IsVPLForall
--   OpenMath.Ciobanu260422375Conj1.IsREGForall
--   OpenMath.Dris220208116Conj51.densityRatio
--   OpenMath.Dris220208116Conj51.DrisSet
--   OpenMath.Ferrero251116335Conj18.upperPropTime
--   OpenMath.Ferrero251116335Conj18.IsStandardFastJoin
--   OpenMath.Wei231017337Conj15.isolationNumber

theorem OpenMath.Garrison240109497Conj52.garrison_conjecture_5_2 :
    ∀ {k : ℕ},
      1 ≤ k → ∀ {σ : ℕ → ℕ}, OpenMath.Garrison240109497Conj52.IsWeaklyConsecutive k σ → σ 1 = 1 ∨ σ k = 1 := by
  sorry

theorem OpenMath.Garrison240109497Conj52.garrison_conjecture_5_2_perm :
    ∀ {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)),
      OpenMath.Garrison240109497Conj52.IsWeaklyConsecutivePerm σ → ↑(σ ⟨0, ⋯⟩) = 0 ∨ ↑(σ ⟨k - 1, ⋯⟩) = 0 := by
  sorry

theorem OpenMath.Garrison240109497Conj52.wcs_gcd_repr :
    ∀ {k : ℕ} {σ : ℕ → ℕ},
      1 ≤ k →
        OpenMath.Garrison240109497Conj52.IsWeaklyConsecutive k σ →
          ∃ a,
            (∀ i ∈ Set.Icc 1 k, σ i = (a + i).gcd (OpenMath.Garrison240109497Conj52.lcmIcc k)) ∧
              ∀ i ∈ Set.Icc 1 k, ∀ m ∈ Set.Icc 1 k, m ∣ σ i ↔ m ∣ a + i := by
  sorry

theorem OpenMath.Li250512035Conj7.not_li_lu_luo_conjecture_7 :
    ¬∀ (n : ℕ) [inst : NeZero n],
        6 ≤ n → ∀ (H : OpenMath.Li250512035Conj7.Hypergraph3 n), H.SatisfiesOre 1 → H.HasHamiltonianBergeCycle := by
  sorry

theorem OpenMath.Li250512035Conj7.not_li_lu_luo_conjecture_7_linear_uniform :
    ¬∀ (n : ℕ) [inst : NeZero n],
        6 ≤ n →
          ∀ (H : OpenMath.Li250512035Conj7.Hypergraph3 n),
            H.IsUniform3 → H.IsLinear → H.ShadowDiamLeTwo → H.SatisfiesOre 1 → H.HasHamiltonianBergeCycle := by
  sorry

theorem OpenMath.Vasilyev261120344Q73.vasilyev_question_7_3 :
    ∃ S cyc x₀,
      (∀ x ∈ S, 1 ≤ x) ∧
        1 ≤ x₀ ∧
          OpenMath.Vasilyev261120344Q73.IsDivergentOrbit (OpenMath.Vasilyev261120344Q73.T S) x₀ ∧
            (∀ (m : ℕ),
                1 ≤ cyc m ∧ OpenMath.Vasilyev261120344Q73.IsPeriodicPoint (OpenMath.Vasilyev261120344Q73.T S) (cyc m)) ∧
              Pairwise fun m₁ m₂ =>
                Disjoint (OpenMath.Vasilyev261120344Q73.Orbit (OpenMath.Vasilyev261120344Q73.T S) (cyc m₁))
                  (OpenMath.Vasilyev261120344Q73.Orbit (OpenMath.Vasilyev261120344Q73.T S) (cyc m₂)) := by
  sorry

theorem OpenMath.Vasilyev261120344Q73.vasilyev_question_7_3_orbit_type_infty_one :
    ∃ S cyc,
      (∀ x ∈ S, 1 ≤ x) ∧
        OpenMath.Vasilyev261120344Q73.IsDivergentOrbit (OpenMath.Vasilyev261120344Q73.T S) 1 ∧
          Filter.Tendsto (fun t => (OpenMath.Vasilyev261120344Q73.T S)^[t] 1) Filter.atTop Filter.atTop ∧
            (∀ (m : ℕ),
                1 ≤ cyc m ∧
                  OpenMath.Vasilyev261120344Q73.IsPeriodicPoint (OpenMath.Vasilyev261120344Q73.T S) (cyc m) ∧
                    OpenMath.Vasilyev261120344Q73.T S (cyc m) ≠ cyc m) ∧
              (Pairwise fun m₁ m₂ =>
                  Disjoint (OpenMath.Vasilyev261120344Q73.Orbit (OpenMath.Vasilyev261120344Q73.T S) (cyc m₁))
                    (OpenMath.Vasilyev261120344Q73.Orbit (OpenMath.Vasilyev261120344Q73.T S) (cyc m₂))) ∧
                (∀ (m : ℕ),
                    Disjoint (OpenMath.Vasilyev261120344Q73.Orbit (OpenMath.Vasilyev261120344Q73.T S) (cyc m))
                      (OpenMath.Vasilyev261120344Q73.Orbit (OpenMath.Vasilyev261120344Q73.T S) 1)) ∧
                  ∀ (x : ℕ),
                    1 ≤ x →
                      (∃ m t,
                          (OpenMath.Vasilyev261120344Q73.T S)^[t] x ∈
                            OpenMath.Vasilyev261120344Q73.Orbit (OpenMath.Vasilyev261120344Q73.T S) (cyc m)) ∨
                        OpenMath.Vasilyev261120344Q73.EventuallyCoincide (OpenMath.Vasilyev261120344Q73.T S) x 1 := by
  sorry

theorem OpenMath.Vasilyev261120344Q73.closed_box_trap :
    ∀ {R : Set ℕ} {B : ℕ},
      5 ≤ B →
        B % 6 = 5 →
          (∀ (x : ℕ), 1 ≤ x → x ∉ R → OpenMath.Vasilyev261120344Q73.U x ∉ R) →
            (∀ (x : ℕ), B + 1 ≤ x → x ≤ OpenMath.Vasilyev261120344Q73.U B - 1 → x ∉ R) →
              ∃ c,
                OpenMath.Vasilyev261120344Q73.IsPeriodicPoint (OpenMath.Vasilyev261120344Q73.trapMap B) c ∧
                  ∀ y ∈ OpenMath.Vasilyev261120344Q73.Orbit (OpenMath.Vasilyev261120344Q73.trapMap B) c,
                    B + 1 ≤ y ∧ y ≤ 3 * B - 1 ∧ y ∉ R ∧ y ≠ 2 * B ∧ OpenMath.Vasilyev261120344Q73.trapMap B y ≠ y := by
  sorry

theorem OpenMath.Ackelsberg260412864Ques163.not_ackelsberg_question_16_3 :
    ¬∀ (ε : ℝ),
        0 < ε →
          ∀ (N₀ : ℕ),
            1 ≤ N₀ →
              ∃ D N₁,
                1 ≤ D ∧
                  1 ≤ N₁ ∧
                    ∀ (α β : ℝ) (N : ℕ) (A B : Finset ℕ),
                      0 < α →
                        0 < β →
                          α + β < 1 →
                            N₁ ≤ N →
                              A ⊆ OpenMath.Ackelsberg260412864Ques163.intervalOne N →
                                B ⊆ OpenMath.Ackelsberg260412864Ques163.intervalOne N →
                                  (∀ (n : ℕ),
                                      N₀ < n →
                                        n ≤ N → ↑(A ∩ OpenMath.Ackelsberg260412864Ques163.intervalOne n).card / ↑n ≥ α) →
                                    (∀ (n : ℕ),
                                        N₀ < n →
                                          n ≤ N → ↑(B ∩ OpenMath.Ackelsberg260412864Ques163.intervalOne n).card / ↑n ≥ β) →
                                      OpenMath.Ackelsberg260412864Ques163.MeetsAllResidues B D →
                                        ↑(OpenMath.Ackelsberg260412864Ques163.finSumset A B ∩
                                                  OpenMath.Ackelsberg260412864Ques163.intervalOne N).card /
                                            ↑N ≥
                                          α + β - ε := by
  sorry

theorem OpenMath.Ackelsberg260412864Ques164.not_ackelsberg_question_16_4 :
    ¬∀ (A B : Set (ℕ × ℕ)),
        A ⊆ OpenMath.Ackelsberg260412864Ques164.PosGrid →
          B ⊆ OpenMath.Ackelsberg260412864Ques164.PosGrid →
            A.Nonempty →
              B.Nonempty →
                OpenMath.Ackelsberg260412864Ques164.lowerDensity (OpenMath.Ackelsberg260412864Ques164.sumset2 A B) ≥
                    OpenMath.Ackelsberg260412864Ques164.lowerDensity A +
                      OpenMath.Ackelsberg260412864Ques164.lowerDensity B ∨
                  ∃ a b c V,
                    1 ≤ a ∧
                      1 ≤ c ∧
                        b < a ∧
                          (symmDiff (OpenMath.Ackelsberg260412864Ques164.sumset2 A B)
                              (OpenMath.Ackelsberg260412864Ques164.finiteUnionTranslates V
                                (OpenMath.Ackelsberg260412864Ques164.Hpos a b c))).Finite := by
  sorry

theorem OpenMath.Bui250804602Conj81.PointConfig.bui_conjecture_8_2_acyclic :
    ∀ {n : ℕ} [inst : NeZero n]
      (cfg : OpenMath.Bui250804602Conj81.PointConfig n) (π : Equiv.Perm (Fin n)), ¬Relation.TransGen cfg.StateEdge π π := by
  sorry

theorem OpenMath.Ciobanu260422375Conj1.ciobanu_turaev_conjecture_1 :
    ∀ {Alph : Type u_1} {G : Type u_2} [inst : Group G]
      (gen : Alph → G),
      Function.Surjective (OpenMath.Ciobanu260422375Conj1.evalWord gen) →
        ∀ (S : Set G), OpenMath.Ciobanu260422375Conj1.IsVPLForall gen S ↔ OpenMath.Ciobanu260422375Conj1.IsREGForall gen S := by
  sorry

theorem OpenMath.Dris220208116Conj51.dris_conjecture_5_1 :
    Filter.Tendsto
      (OpenMath.Dris220208116Conj51.densityRatio OpenMath.Dris220208116Conj51.DrisSet) Filter.atTop (nhds 0) := by
  sorry

theorem OpenMath.Ferrero251116335Conj18.not_ferrero_conjecture_1_8 :
    ¬∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected →
          OpenMath.Ferrero251116335Conj18.upperPropTime G = 1 → OpenMath.Ferrero251116335Conj18.IsStandardFastJoin G := by
  sorry

theorem OpenMath.Wei231017337Conj15.not_wei_conjecture_1_5 :
    ¬∀ (k : ℕ),
        3 ≤ k →
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
            G.Connected →
              ¬Nonempty (G ≃g SimpleGraph.cycleGraph k) →
                ↑(OpenMath.Wei231017337Conj15.isolationNumber G (SimpleGraph.cycleGraph k)) ≤
                  (↑(Nat.card ↑G.edgeSet) + 1) / (↑k + 2) := by
  sorry

theorem OpenMath.Ziller231015628Conj62.ziller_conjecture_6_2 :
    ∀ {x y : ℕ},
      0 < x → 0 < y → ↑x.totient / ↑x ^ 2 = ↑y.totient / ↑y ^ 2 → x = y := by
  sorry

end