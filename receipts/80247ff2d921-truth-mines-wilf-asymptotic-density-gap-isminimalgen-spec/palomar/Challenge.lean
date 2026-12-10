module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 80247ff2d921; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   WilfDensityGap.IsNumericalSemigroup
--   WilfDensityGap.IsMinimalGen
--   WilfDensityGap.embeddingDim
--   WilfDensityGap.multiplicity
--   WilfDensityGap.conductor
--   WilfDensityGap.wilfGap
--   WilfDensityGap.leftCount
--   WilfDensityGap.conductorCutoff
--   WilfDensityGap.zhaiF

theorem WilfDensityGap.isMinimalGen_spec :
    ∀ (S : AddSubmonoid ℕ),
      WilfDensityGap.IsNumericalSemigroup S →
        {x | WilfDensityGap.IsMinimalGen S x}.Finite ∧
          AddSubmonoid.closure {x | WilfDensityGap.IsMinimalGen S x} = S ∧
            ∀ (G : Set ℕ), AddSubmonoid.closure G = S → {x | WilfDensityGap.IsMinimalGen S x} ⊆ G := by
  sorry

theorem WilfDensityGap.exists_numericalSemigroup_with_embeddingDim_and_multiplicity :
    ∀ {e m : ℕ},
      2 ≤ e →
        e ≤ m →
          ∃ S,
            WilfDensityGap.IsNumericalSemigroup S ∧
              WilfDensityGap.embeddingDim S = e ∧ WilfDensityGap.multiplicity S = m ∧ m ≤ WilfDensityGap.conductor S := by
  sorry

theorem WilfDensityGap.wilfGap_pos :
    ∀ {e : ℕ}, 3 ≤ e → 0 < WilfDensityGap.wilfGap e := by
  sorry

theorem WilfDensityGap.wilf_of_multiplicity_eq_embeddingDim :
    ∀ (S : AddSubmonoid ℕ),
      WilfDensityGap.IsNumericalSemigroup S →
        WilfDensityGap.multiplicity S = WilfDensityGap.embeddingDim S →
          WilfDensityGap.conductor S ≤ WilfDensityGap.embeddingDim S * WilfDensityGap.leftCount S := by
  sorry

theorem WilfDensityGap.two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two :
    ∀ (S : AddSubmonoid ℕ),
      WilfDensityGap.IsNumericalSemigroup S →
        WilfDensityGap.embeddingDim S = 2 → 2 * WilfDensityGap.leftCount S = WilfDensityGap.conductor S := by
  sorry

theorem WilfDensityGap.wilf_of_conductor_ge_quadratic_threshold :
    ∀ (S : AddSubmonoid ℕ),
      WilfDensityGap.IsNumericalSemigroup S →
        3 ≤ WilfDensityGap.embeddingDim S →
          WilfDensityGap.multiplicity S * (WilfDensityGap.embeddingDim S - 2) * (WilfDensityGap.multiplicity S - 1) ≤
              WilfDensityGap.conductor S + WilfDensityGap.multiplicity S - 1 →
            WilfDensityGap.conductor S ≤ WilfDensityGap.embeddingDim S * WilfDensityGap.leftCount S := by
  sorry

theorem WilfDensityGap.strict_wilf_density_gap :
    ∀ (S : AddSubmonoid ℕ),
      WilfDensityGap.IsNumericalSemigroup S →
        3 ≤ WilfDensityGap.embeddingDim S →
          WilfDensityGap.embeddingDim S < WilfDensityGap.multiplicity S →
            WilfDensityGap.conductorCutoff (WilfDensityGap.embeddingDim S) < ↑(WilfDensityGap.conductor S) →
              1 / ↑(WilfDensityGap.embeddingDim S) + WilfDensityGap.wilfGap (WilfDensityGap.embeddingDim S) <
                ↑(WilfDensityGap.leftCount S) / ↑(WilfDensityGap.conductor S) := by
  sorry

theorem WilfDensityGap.strict_wilf_density_gap_real :
    ∀ (S : AddSubmonoid ℕ),
      WilfDensityGap.IsNumericalSemigroup S →
        3 ≤ WilfDensityGap.embeddingDim S →
          WilfDensityGap.embeddingDim S < WilfDensityGap.multiplicity S →
            ↑(WilfDensityGap.conductorCutoff (WilfDensityGap.embeddingDim S)) < ↑(WilfDensityGap.conductor S) →
              1 / ↑(WilfDensityGap.embeddingDim S) + ↑(WilfDensityGap.wilfGap (WilfDensityGap.embeddingDim S)) <
                ↑(WilfDensityGap.leftCount S) / ↑(WilfDensityGap.conductor S) := by
  sorry

theorem WilfDensityGap.finite_wilf_counterexamples_fixed_embedding_dim :
    ∀ (e : ℕ),
      {S |
          WilfDensityGap.IsNumericalSemigroup S ∧
            WilfDensityGap.embeddingDim S = e ∧ e * WilfDensityGap.leftCount S < WilfDensityGap.conductor S}.Finite := by
  sorry

theorem WilfDensityGap.zhaiF_eq_half_of_dim_two :
    ∀ (M : ℕ), WilfDensityGap.zhaiF M 2 = 1 / 2 := by
  sorry

theorem WilfDensityGap.zhai_limit_exists_and_ge :
    ∀ {e : ℕ},
      3 ≤ e →
        ∃ L,
          Filter.Tendsto (fun M => WilfDensityGap.zhaiF M e) Filter.atTop (nhds L) ∧
            1 / ↑e + ↑(WilfDensityGap.wilfGap e) ≤ L := by
  sorry

theorem WilfDensityGap.zhai_limit_ne_inv :
    ∀ {e : ℕ},
      3 ≤ e → ∀ {L : ℝ}, Filter.Tendsto (fun M => WilfDensityGap.zhaiF M e) Filter.atTop (nhds L) → L ≠ 1 / ↑e := by
  sorry

end