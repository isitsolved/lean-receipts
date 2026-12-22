module
public import Localisation_I_Bands_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : Spec}

def speed (j : Fin d.dim) := ∑ a ∈ d.steps, |pos j a| * |d.cap|

def currentOp (j : Fin d.dim) (ω : World d) : Op (Index d) :=
  ∑ a ∈ d.steps, (Complex.I * (pos j a : ℂ)) • piece (readWorld ω).2 a

theorem current_bound (j : Fin d.dim) (ω : World d) : ‖currentOp j ω‖ ≤ speed j := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum; intro a _
  rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (piece_bound _ _) (abs_nonneg _)

theorem current_reg (j : Fin d.dim) : Reg (currentOp j) := by
  refine ⟨?_,?_,speed j,current_bound j⟩
  · intro b ω x
    simp only [currentOp,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,
      map_sum,map_smul,read_world,rebase,piece_move]
  · intro x; apply meas_state; intro i
    simp only [currentOp,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,
      smul_eq_mul,piece_at]
    apply Finset.measurable_fun_sum
    intro a _
    exact ((meas_entry i (i+a)).mul_const _).const_mul _

def twist (j : Fin d.dim) (ω : World d) (h : ℝ) : Op (Index d) :=
  (R (pos j) h).comp (∑ a ∈ d.steps, coeff (pos j a) h • piece (readWorld ω).2 a)

theorem twist_zero (j : Fin d.dim) (ω : World d) : twist j ω 0 = currentOp j ω := by
  ext x : 1; simp only [twist,ContinuousLinearMap.comp_apply,R_zero,coeff_zero,currentOp]

theorem twist_cont {G : Flow (Vec d) K} (hg : FlowCont G) (j : Fin d.dim)
    (ω : World d) (t : ℝ) (x : Vec d) :
    Continuous fun h => displacement hg (twist j ω h) t x := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun h s => heis G (twist j ω h) x s)
  have a : Continuous fun p : ℝ × ℝ => G.U p.2 x := (hg x).comp continuous_snd
  apply hg.joint continuous_snd.neg
  simp only [twist,ContinuousLinearMap.comp_apply,FunLike.coe_sum,Finset.sum_apply,
    FunLike.coe_smul,Pi.smul_apply]
  apply R_cont continuous_const continuous_fst
  apply continuous_finsetSum; intro k _
  exact ((coeff_cont (pos j k)).comp continuous_fst).smul
    ((piece (readWorld ω).2 k).continuous.comp a)

theorem gauge_comm (c : ℝ) (ω : World d) (j : Fin d.dim) (h : ℝ)
    (x : Vec d) (hx : x ∈ dom (potential c (readWorld ω).1)) :
    h • twist j ω h x = R (pos j) h (ham (readWorld ω).2.L c (readWorld ω).1 x) -
      ham (readWorld ω).2.L c (readWorld ω).1 (R (pos j) h x) := by
  apply lp.ext; funext i
  simp only [FunLike.coe_smul,Pi.smul_apply,Complex.real_smul,twist,ContinuousLinearMap.comp_apply,
    FunLike.coe_sum,Finset.sum_apply,smul_eq_mul,
    FunLike.coe_sub,Pi.sub_apply,ham,FunLike.coe_add,Pi.add_apply,
    diag_apply (diag_inv _ _ _ _ hx),diag_apply hx,R_at,band_sum,piece_at]
  rw [mul_add _ _ (((potential c (readWorld ω).1 i):ℂ) * x i),
    mul_left_comm (phase _ h) ((potential c (readWorld ω).1 i):ℂ) (x i),
    add_sub_add_right_eq_sub]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [pos_add,phase_plus]
  linear_combination phase (pos j i) h * matrix (readWorld ω).2 i (i+a) * x (i+a) *
    coeff_eq (pos j a) h

#print axioms current_reg
#print axioms gauge_comm
end Ballistic.Cell
