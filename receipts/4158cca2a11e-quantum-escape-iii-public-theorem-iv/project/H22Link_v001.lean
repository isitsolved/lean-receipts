module
public import H22Solution_v002
public import H22Joint_v001
@[expose] public section
open MeasureTheory AndersonAC.S78 AndersonAC.AgentS78
noncomputable section
namespace IV.Trace

/-- Apply the comparison to *every* recorded pretrial event of the existing trace.
The event may select histories adaptively. No probability division is needed. -/
theorem history_test {d m : ℕ} (R : Trace d m) {c : ℝ} (ht : R.Trials c)
    (a : BirthLabel (Torus d m)) (D : Set R.Ω) (hD : R.Recorded (slotIndex a) D) :
    R.μ.real (D ∩ R.failed (slotIndex a)) ≤
      R.μ.real D * Real.exp (-(4:ℝ)^(c * (a.scale : ℝ))) := by
  let n := slotIndex a
  obtain ⟨_,hτ,h⟩ := ht
  obtain ⟨hf,hb⟩ := h a
  apply mass_of_history R.μ _ (hτ n).measurableSpace_le _ _
    ((hτ (n+1)).measurableSpace_le _ hf) _ _ hb
  have he : D = ⋃ q : ℕ, D ∩ {ω | R.time n ω = q} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hw
      exact ⟨_,hw,(WithTop.coe_untop _ (hD.1 ω hw)).symm⟩
    · rintro ⟨q,hw,-⟩
      exact hw
  rw [he]
  exact MeasurableSet.iUnion fun q => ((hτ n).measurableSet_inter_eq_iff D q).mpr (hD.2 q)

#print axioms history_test
end IV.Trace
