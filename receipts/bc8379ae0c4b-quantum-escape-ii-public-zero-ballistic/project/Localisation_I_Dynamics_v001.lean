module
public import Localisation_I_Motion_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : ℕ}
def andersonAvg (c : ℝ) (j : Fin d) (ω : Lattice d → ℝ) :=
  currentAvg (andersonCont c ω) (currentOp j)

theorem andersonBound (c : ℝ) (j : Fin d) (ω : Lattice d → ℝ) (t : ℝ) :
    ‖andersonAvg c j ω t‖ ≤ 2 :=
  (avg_bound _ _ _).trans (current_bound j)

theorem andersonPosition (c : ℝ) (j : Fin d) (ω : Lattice d → ℝ) :
    PositionIdentity (coordinate j) (andersonFlow c ω) (andersonAvg c j ω) := by
  refine ⟨fun x hx t => (position_motion c ω j t x hx).1, ?_⟩
  intro x hx t _
  rw [pull,scaled,ContinuousLinearMap.map_smul_of_tower,
    (position_motion c ω j t x hx).2,smul_add]
  rfl

/-- The only remaining model input concerns the Hilbert action and its field representation.
The single-site law may have atoms. Neither bounded support nor a moment bound is used. -/
theorem andersonTraceOnly {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    {W : Fin d → (Lattice d → ℝ) → Op (Lattice d)}
    (a : Fin d → Action E)
    (nd : ∀ x, μ ≠ Measure.dirac x) (hc : c ≠ 0)
    (trace : ∀ j, Realisation (Measure.infinitePi (fun _ : Lattice d => μ))
      (a j) (andersonFlow c) (andersonAvg c j) (W j)) :
    (∀ j, (a j).Q = 0) ∧
    Conclusion (Measure.infinitePi (fun _ : Lattice d => μ)) coordinate
      (andersonFlow c) (andersonAvg c) W :=
  andersonFromTrace (B := fun _ => 2) a nd hc (evolution_meas (hopReal d) c) trace
    (Eventually.of_forall fun ω => ⟨andersonSolves c ω,
      fun j => ⟨andersonPosition c j ω, andersonBound c j ω⟩⟩)

#print axioms andersonBound
#print axioms andersonPosition
#print axioms andersonTraceOnly
end Ballistic
