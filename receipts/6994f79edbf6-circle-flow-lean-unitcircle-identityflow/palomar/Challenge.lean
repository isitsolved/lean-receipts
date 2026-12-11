module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6994f79edbf6; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Palis.identityMeasureBasin
--   Palis.identityFlowBasin
--   Palis.StatisticalBasin
--   Palis.CoversAlmostEverywhere
--   PalisBasin.diracBasin

theorem Palis.unitCircle_identityFlow_noFiniteFullMeasureBasinCover :
    ∀ (targets : List (MeasureTheory.Measure UnitAddCircle)),
      MeasureTheory.volume {x | ¬∃ target ∈ targets, Palis.identityMeasureBasin target x} ≠ 0 := by
  sorry

theorem Palis.identityFlowBasin_measure_zero :
    ∀ {X : Type u_1} [inst : MetricSpace X] [inst_1 : MeasurableSpace X]
      (volume : MeasureTheory.Measure X) [MeasureTheory.NoAtoms volume],
      volume Set.univ ≠ 0 → ∀ (profile : C(X, ℝ) → ℝ), volume {x | Palis.identityFlowBasin profile x} = 0 := by
  sorry

theorem Palis.infinitelyManyStatisticalBasins_noFiniteFullBasinCover :
    ∀ {X : Type u_1} {Test : Type u_2} {Value : Type u_3}
      {Horizon : Type u_4} (null : (X → Prop) → Prop),
      (∀ {s t : X → Prop}, (∀ (x : X), s x → t x) → null t → null s) →
        ∀ (average : Test → X → Horizon → Value) (converges : (Horizon → Value) → Value → Prop),
          (∀ {f : Horizon → Value} {a b : Value}, converges f a → converges f b → a = b) →
            ∀ (label : ℕ → Test → Value),
              (∀ {m n : ℕ}, label m = label n → m = n) →
                (∀ (n : ℕ), ¬null (Palis.StatisticalBasin average converges (label n))) →
                  ∀ (profiles : List (Test → Value)),
                    ¬Palis.CoversAlmostEverywhere null (Palis.StatisticalBasin average converges) profiles := by
  sorry

theorem PalisBasin.continuous_cesaro :
    ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
      [CompleteSpace E] {u : ℝ → E} {p : E},
      Continuous u →
        Filter.Tendsto u Filter.atTop (nhds p) →
          Filter.Tendsto (fun T => T⁻¹ • ∫ (t : ℝ) in 0..T, u t) Filter.atTop (nhds p) := by
  sorry

theorem PalisBasin.periodic_cesaro :
    ∀ {f : ℝ → ℝ} {P : ℝ},
      Continuous f →
        Function.Periodic f P →
          0 < P → Filter.Tendsto (fun T => (∫ (t : ℝ) in 0..T, f t) / T) Filter.atTop (nhds ((∫ (t : ℝ) in 0..P, f t) / P)) := by
  sorry

theorem PalisBasin.ae_finite_diracBasin_cover :
    ∀ {X : Type u_1} [inst : TopologicalSpace X] [inst_1 : MeasurableSpace X]
      {m : MeasureTheory.Measure X} {flow : ℝ → X → X},
      (∀ (x : X), Continuous fun t => flow t x) →
        ∀ (sinks : Finset X),
          (∀ᵐ (x : X) ∂m, ∃ p ∈ sinks, Filter.Tendsto (fun t => flow t x) Filter.atTop (nhds p)) →
            ∀ᵐ (x : X) ∂m, ∃ p ∈ sinks, x ∈ PalisBasin.diracBasin flow p := by
  sorry

end