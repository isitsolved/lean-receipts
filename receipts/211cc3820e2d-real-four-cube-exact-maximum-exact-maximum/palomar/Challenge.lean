module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 211cc3820e2d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   RealCube.Host
--   RealCube.Cube
--   RealCube.supported
--   RealCube.endpoint
--   RealCube.regularHost
--   RealCube.regularFamily.card
--   RealCube.regularFamily
--   RealCube.sideGroup
--   RealCube.integralStep
--   RealCube.expansion
--   RealCube.residue
--   RealCube.cell
--   RealCube.price
--   RealCube.outsideIntegral
--   RealCube.noninteger
--   RealCube.beta
--   RealCube.Point

theorem RealCube.exact_maximum :
    (∀ (S : RealCube.Host) (C : Finset RealCube.Cube),
        Finset.card S ≤ 81 → RealCube.supported S C → C.card ≤ 17) ∧
      ∃ S C, Finset.card S = 81 ∧ C.card = 17 ∧ RealCube.supported S C := by
  sorry

theorem RealCube.at_most_seventeen :
    RealCube.endpoint := by
  sorry

theorem RealCube.regular_lower_bound :
    Finset.card RealCube.regularHost = 81 ∧
      RealCube.regularFamily.card = 17 ∧ RealCube.supported RealCube.regularHost RealCube.regularFamily := by
  sorry

theorem RealCube.integral_cases :
    ∀ {S : RealCube.Host} {C : Finset RealCube.Cube},
      RealCube.supported S C →
        Finset.card S ≤ 81 →
          C.card = 18 →
            ∀ {h : ℝ}, 0 < h → 7 ≤ (RealCube.sideGroup C h).card → (∀ c ∈ C, RealCube.integralStep h c.2) → False := by
  sorry

theorem RealCube.nonintegral_cases :
    ∀ {S : RealCube.Host} {C : Finset RealCube.Cube},
      RealCube.supported S C →
        Finset.card S ≤ 81 →
          C.card = 18 →
            ∀ {h : ℝ},
              0 < h →
                7 ≤ (RealCube.sideGroup C h).card → ∀ {e : RealCube.Cube}, e ∈ C → ¬RealCube.integralStep h e.2 → False := by
  sorry

theorem RealCube.rich_cell :
    ∀ {S A : RealCube.Host} {h : ℝ},
      0 < h →
        RealCube.expansion 4 h A ⊆ S →
          Finset.card S ≤ 81 →
            7 ≤ Finset.card A →
              16 ≤ (Finset.image (RealCube.residue 4 h) S).card → ∃ z, 6 ≤ Finset.card (RealCube.cell A h z) := by
  sorry

theorem RealCube.outside_large_group :
    ∀ (S A B : RealCube.Host) {h k : ℝ},
      0 < h →
        2 * h < k →
          RealCube.expansion 4 h A ⊆ S →
            RealCube.expansion 4 k B ⊆ S →
              Finset.card S ≤ 81 →
                Finset.card B ≤ 16 →
                  0 < Finset.card B → RealCube.price 4 (Finset.card B) ≤ Finset.card (S \ RealCube.expansion 4 h A) + 4 := by
  sorry

theorem RealCube.outside_integral_unique :
    ∀ {S : RealCube.Host} {C : Finset RealCube.Cube},
      RealCube.supported S C →
        Finset.card S ≤ 81 →
          ∀ {h : ℝ} {z : Fin 4 → ℝ},
            48 ≤ Finset.card (RealCube.cell S h z) →
              16 ≤ (Finset.image (RealCube.residue 4 h) S).card → (RealCube.outsideIntegral C h z).card ≤ 1 := by
  sorry

theorem RealCube.noninteger_at_most_four :
    ∀ {S : RealCube.Host} {C : Finset RealCube.Cube},
      RealCube.supported S C →
        Finset.card S ≤ 81 →
          ∀ {h : ℝ} {z : Fin 4 → ℝ}, 48 ≤ Finset.card (RealCube.cell S h z) → (RealCube.noninteger C h).card ≤ 4 := by
  sorry

theorem RealCube.counterexample_profile :
    ∀ {S : RealCube.Host} {C : Finset RealCube.Cube},
      RealCube.supported S C →
        Finset.card S ≤ 81 →
          C.card = 18 →
            (∃ h ∈ Finset.image Prod.snd C, 7 ≤ (RealCube.sideGroup C h).card) ∧ ∀ h > 0, (RealCube.sideGroup C h).card ≤ 10 := by
  sorry

theorem RealCube.sixteen_forbids_two :
    ∀ (S A B : RealCube.Host) {h : ℝ},
      0 < h →
        RealCube.expansion 4 h A ⊆ S →
          RealCube.expansion 4 (2 * h) B ⊆ S → Finset.card A = 16 → Finset.card B = 2 → Finset.card S ≤ 81 → False := by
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

theorem RealCube.fixed_scale_bound :
    ∀ d ≤ 4,
      ∀ {h : ℝ},
        0 < h → ∀ (A : Finset (RealCube.Point d)), A.card ≤ 18 → RealCube.price d A.card ≤ (RealCube.expansion d h A).card := by
  sorry

end