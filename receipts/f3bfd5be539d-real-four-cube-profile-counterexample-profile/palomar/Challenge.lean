module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f3bfd5be539d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   RealCube.Host
--   RealCube.Cube
--   RealCube.supported
--   RealCube.sideGroup
--   RealCube.expansion
--   RealCube.integralStep
--   RealCube.Point
--   RealCube.vertices
--   RealCube.price
--   RealCube.beta
--   RealCube.pairs
--   RealCube.overlap
--   RealCube.adj
--   RealCube.edgeMax

theorem RealCube.counterexample_profile :
    ∀ {S : RealCube.Host} {C : Finset RealCube.Cube},
      RealCube.supported S C →
        Finset.card S ≤ 81 →
          C.card = 18 →
            (∃ h ∈ Finset.image Prod.snd C, 7 ≤ (RealCube.sideGroup C h).card) ∧ ∀ h > 0, (RealCube.sideGroup C h).card ≤ 10 := by
  sorry

theorem RealCube.counterexample_side_cap :
    ∀ {S : RealCube.Host} {C : Finset RealCube.Cube},
      RealCube.supported S C → Finset.card S ≤ 81 → C.card = 18 → ∀ {h : ℝ}, 0 < h → (RealCube.sideGroup C h).card ≤ 10 := by
  sorry

theorem RealCube.sixteen_forbids_two :
    ∀ (S A B : RealCube.Host) {h : ℝ},
      0 < h →
        RealCube.expansion 4 h A ⊆ S →
          RealCube.expansion 4 (2 * h) B ⊆ S → Finset.card A = 16 → Finset.card B = 2 → Finset.card S ≤ 81 → False := by
  sorry

theorem RealCube.two_scales_of_eleven :
    ∀ {S : RealCube.Host} {C : Finset RealCube.Cube},
      RealCube.supported S C →
        Finset.card S ≤ 81 →
          ∀ {h : ℝ}, 0 < h → 11 ≤ (RealCube.sideGroup C h).card → ∀ {c : RealCube.Cube}, c ∈ C → c.2 = h ∨ c.2 = 2 * h := by
  sorry

theorem RealCube.nonintegral_budget :
    ∀ {S A : RealCube.Host} {h k : ℝ},
      0 < h →
        0 < k →
          ¬RealCube.integralStep h k →
            ∀ (a : RealCube.Point 4),
              RealCube.expansion 4 h A ⊆ S →
                RealCube.vertices 4 k a ⊆ S →
                  0 < Finset.card A → Finset.card A ≤ 16 → 15 + RealCube.price 4 (Finset.card A) ≤ Finset.card S := by
  sorry

theorem RealCube.parity_budget :
    ∀ (S A B : RealCube.Host) {h : ℝ},
      0 < h →
        RealCube.expansion 4 h A ⊆ S →
          RealCube.expansion 4 (2 * h) B ⊆ S →
            7 ≤ Finset.card A →
              Finset.card A ≤ 16 →
                0 < Finset.card B →
                  Finset.card B ≤ 16 →
                    RealCube.price 4 (Finset.card B) + 1 + 7 * RealCube.beta (Finset.card A) ≤ Finset.card S := by
  sorry

theorem RealCube.large_cube_restriction :
    ∀ {h k : ℝ},
      0 < h →
        2 * h < k →
          ∀ (A S : RealCube.Host) (a : RealCube.Point 4),
            RealCube.expansion 4 h A ⊆ S →
              RealCube.vertices 4 k a ⊆ S →
                Finset.card S ≤ 81 →
                  (RealCube.expansion 4 h A).card ≤ 69 ∧ 12 ≤ (RealCube.vertices 4 k a \ RealCube.expansion 4 h A).card := by
  sorry

theorem RealCube.dominant_side :
    ∀ {C : Finset RealCube.Cube} {S : Finset (RealCube.Point 4)},
      RealCube.supported S C → C.card = 18 → S.card ≤ 81 → ∃ h ∈ Finset.image Prod.snd C, 7 ≤ (RealCube.sideGroup C h).card := by
  sorry

theorem RealCube.at_most_sixteen_same_side :
    ∀ {C : Finset RealCube.Cube} {S : Finset (RealCube.Point 4)},
      RealCube.supported S C → S.card ≤ 81 → ∀ {h : ℝ}, 0 < h → (RealCube.sideGroup C h).card ≤ 16 := by
  sorry

theorem RealCube.incidence_lower :
    ∀ (S : Finset (RealCube.Point 4)) (C : Finset RealCube.Cube),
      S.card ≤ 81 → C.card = 18 → RealCube.supported S C → 1044 ≤ RealCube.pairs C C RealCube.overlap := by
  sorry

theorem RealCube.small_edge_bound :
    ∀ {h : ℝ},
      0 < h →
        ∀ (A : Finset (RealCube.Point 4)), A.card ≤ 6 → RealCube.pairs A A (RealCube.adj h) ≤ 2 * RealCube.edgeMax A.card := by
  sorry

theorem RealCube.fixed_scale_bound :
    ∀ d ≤ 4,
      ∀ {h : ℝ},
        0 < h → ∀ (A : Finset (RealCube.Point d)), A.card ≤ 18 → RealCube.price d A.card ≤ (RealCube.expansion d h A).card := by
  sorry

end