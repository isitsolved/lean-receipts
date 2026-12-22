module
public import Localisation_I_RandomFlow_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : Spec}
theorem twist_integral (c : ℝ) (ω : World d) (j : Fin d.dim) (t h : ℝ)
    (x : Space (Index d)) :
    (flow c ω).U (-t) (R (pos j) h ((flow c ω).U t x)) =
    R (pos j) h x +
      h • -Complex.I • displacement (cont c ω) (twist j ω h) t x := by
  rw [← disp_scale]
  refine boundedObservable (cont c ω) (group c ω) (domDense _)
    (solves c ω) ?_ _ _ (diag_inv _ _ _) ?_ t x
  · intro u hu v hv
    rw [ham,ham,inner_add_left,inner_add_right,(readWorld ω).2.real.sym,diagSymm _ u hu v hv]
  · intro u hu
    rw [FunLike.coe_smul,Pi.smul_apply,FunLike.coe_smul,Pi.smul_apply,gauge_comm c ω j h u hu,
      neg_smul,← smul_neg,neg_sub]

theorem position_motion (c : ℝ) (ω : World d) (j : Fin d.dim) (t : ℝ)
    (x : Space (Index d)) (hx : x ∈ dom (pos j)) :
    (flow c ω).U t x ∈ dom (pos j) ∧
    (flow c ω).U (-t) (diag (pos j) ((flow c ω).U t x)) =
      diag (pos j) x + displacement (cont c ω) (currentOp j ω) t x := by
  let U := flow c ω
  let X := pos j
  let hf := cont c ω
  have g := group c ω
  have z := linear_factor (f := fun h => -Complex.I • displacement hf (twist j ω h) t x)
    ((continuous_const (y := -Complex.I)).smul (twist_cont hf j ω t x))
  rw [twist_zero] at z
  have hd := ((U.U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((R_deriv hx).add z)
  have hd' : HasDerivAt (fun h => R X h (U.U t x))
      (U.U t (-Complex.I • (diag X x + displacement hf (currentOp j ω) t x))) 0 := by
    have e : (fun h => R X h (U.U t x)) = (fun h => U.U t (R X h x +
        h • -Complex.I • displacement hf (twist j ω h) t x)) := by
      funext h
      rw [← twist_integral c ω j t h x]
      exact (g.cancel t _).symm
    rw [e,smul_add]; exact hd
  have hy := diag_converse hd'
  refine ⟨hy,?_⟩
  have a := (R_deriv hy).unique hd'
  rw [map_smul] at a
  have e := smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) a
  change U.U (-t) (diag X (U.U t x)) = _
  rw [e,g,neg_add_cancel,U.init]

def avg (c : ℝ) (j : Fin d.dim) (ω : World d) :=
  currentAvg (cont c ω) (currentOp j ω)

theorem avgBound (c : ℝ) (j : Fin d.dim) (ω : World d) (t : ℝ) :
    ‖avg c j ω t‖ ≤ speed j :=
  (avg_bound _ _ _).trans (current_bound j ω)

theorem motion (c : ℝ) (j : Fin d.dim) (ω : World d) :
    PositionIdentity (pos j) (flow c ω) (avg c j ω) := by
  refine ⟨fun x hx t => (position_motion c ω j t x hx).1, ?_⟩
  intro x hx t _
  rw [pull,scaled,ContinuousLinearMap.map_smul_of_tower,
    (position_motion c ω j t x hx).2,smul_add]
  rfl

theorem cov_disp (c : ℝ) (j : Fin d.dim) (t : ℝ) :
    Cov (fun ω => displacement (cont c ω) (currentOp j ω) t) := by
  intro a ω x
  change disp _ _ _ _ = tr a (disp _ _ _ _)
  unfold disp
  rw [← (tr a).intervalIntegral_comp_comm (((cont c ω).heis _ _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [heis]
  rw [cov_U c s,(current_reg j).cov a ω,cov_U c (-s)]


#print axioms motion
end Ballistic.Cell
