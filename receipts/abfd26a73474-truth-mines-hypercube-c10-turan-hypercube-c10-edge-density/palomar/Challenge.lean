module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt abfd26a73474; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HypercubeC10Turan.QVert
--   HypercubeC10Turan.IsC10Free
--   HypercubeC10Turan.edgeDensity
--   HypercubeC10Turan.hypercubeTuranDensity
--   HypercubeC10Turan.IsC6Free

theorem HypercubeC10Turan.hypercube_c10_edge_density_le_exact_const :
    ∀ {n : ℕ},
      4 ≤ n →
        ∀ {G : SimpleGraph (HypercubeC10Turan.QVert n)} [inst : DecidableRel G.Adj],
          HypercubeC10Turan.IsC10Free G → HypercubeC10Turan.edgeDensity G ≤ 566231 / 2097152 + 123879 / (↑n - 3) := by
  sorry

theorem HypercubeC10Turan.hypercube_c10_edge_density_lt_third :
    ∀ {n : ℕ},
      1955987 ≤ n →
        ∀ {G : SimpleGraph (HypercubeC10Turan.QVert n)} [inst : DecidableRel G.Adj],
          HypercubeC10Turan.IsC10Free G → HypercubeC10Turan.edgeDensity G < 1 / 3 := by
  sorry

theorem HypercubeC10Turan.hypercube_c10_edge_density_lt_twenty_seven_hundredths :
    ∀ {n : ℕ},
      6494827315204 ≤ n →
        ∀ {G : SimpleGraph (HypercubeC10Turan.QVert n)} [inst : DecidableRel G.Adj],
          HypercubeC10Turan.IsC10Free G → HypercubeC10Turan.edgeDensity G < 27 / 100 := by
  sorry

theorem HypercubeC10Turan.hypercube_c10_asymptotic_exact_bound :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ N,
          ∀ (n : ℕ),
            N ≤ n →
              ∀ (G : SimpleGraph (HypercubeC10Turan.QVert n)) [inst : DecidableRel G.Adj],
                HypercubeC10Turan.IsC10Free G → HypercubeC10Turan.edgeDensity G < 566231 / 2097152 + ε := by
  sorry

theorem HypercubeC10Turan.hypercubeTuranDensity_c10_le :
    HypercubeC10Turan.hypercubeTuranDensity @HypercubeC10Turan.IsC10Free ≤
      566231 / 2097152 := by
  sorry

theorem HypercubeC10Turan.hypercubeTuranDensity_c10_lt_twenty_seven_hundredths :
    HypercubeC10Turan.hypercubeTuranDensity
        @HypercubeC10Turan.IsC10Free <
      27 / 100 := by
  sorry

theorem HypercubeC10Turan.conder_c6_lower_bound :
    ∀ {n : ℕ},
      1 ≤ n → ∃ G x, HypercubeC10Turan.IsC6Free G ∧ 1 / 3 ≤ HypercubeC10Turan.edgeDensity G := by
  sorry

theorem HypercubeC10Turan.hypercubeTuranDensity_c6_ge :
    1 / 3 ≤
      HypercubeC10Turan.hypercubeTuranDensity @HypercubeC10Turan.IsC6Free := by
  sorry

theorem HypercubeC10Turan.pejic_c10_lt_c6_turan_density :
    HypercubeC10Turan.hypercubeTuranDensity @HypercubeC10Turan.IsC10Free <
      HypercubeC10Turan.hypercubeTuranDensity @HypercubeC10Turan.IsC6Free := by
  sorry

theorem HypercubeC10Turan.pejic_c10_ne_c6_turan_density :
    HypercubeC10Turan.hypercubeTuranDensity @HypercubeC10Turan.IsC10Free ≠
      HypercubeC10Turan.hypercubeTuranDensity @HypercubeC10Turan.IsC6Free := by
  sorry

end