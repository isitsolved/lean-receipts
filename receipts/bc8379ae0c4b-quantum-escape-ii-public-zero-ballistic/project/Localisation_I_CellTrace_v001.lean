module
public import Localisation_I_Covariant_v001
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : Spec}

theorem column_integrable (ν : Measure (World d)) [IsProbabilityMeasure ν] (A : BF d)
    (x : Vec d) : Integrable (fun ω => ‖A.val ω x‖^2) ν := by
  obtain ⟨C,b⟩ := (goodF A).bd
  refine Integrable.of_bound (((goodF A).meas x).norm.pow_const 2).aestronglyMeasurable
    ((C*‖x‖)^2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A.val ω).le_of_opNorm_le (b ω) x) _

theorem column_shift (A : BF d) (w : Base d) (b : Orb d) :
    ‖A.val (w,b) (site 0)‖ = ‖A.val (w,0) (site (0,b))‖ := by
  let a : Index d := (0,b)
  have e : env a (w,0) = (w,b) := by
    change (rebase 0 w, (0:Orb d)+b) = (w,b)
    rw [rebase_zero,zero_add]
  have k : tr a (site a) = site 0 := by simpa using tr_site a 0
  rw [← e,← k,(goodF A).cov,tr_norm]

/-- The lifted trace is exactly the trace per cell with the normalisation 1/m. -/
theorem cell_trace (μ : Law d) (A : BF d) :
    (∫ z, ‖A.val z (site 0)‖^2 ∂(liftLaw μ).P) =
      (Fintype.card (Orb d) : ℝ)⁻¹ * ∑ b : Orb d,
        ∫ w, ‖A.val (w,0) (site (0,b))‖^2 ∂μ.P := by
  have h := column_integrable (μ.P.prod (uniform d)) A (site 0)
  rw [liftLaw,integral_prod_symm _ h,uniform,integral_smul_measure,integral_count]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,column_shift]

/-- Restriction to label zero determines the complete field, pointwise. -/
theorem cell_field (A : BF d) (w : Base d) (b : Orb d) (x : Vec d) :
    A.val (w,b) x = tr (0,b) (A.val (w,0) (tr (0,-b) x)) := by
  have e : env (0,b) (w,0) = (w,b) := by
    change (rebase 0 w, (0:Orb d)+b) = (w,b)
    rw [rebase_zero,zero_add]
  rw [← (goodF A).cov,e,tr_add,Prod.mk_add_mk,add_neg_cancel,zero_add]
  exact congrArg (A.val (w,b)) (tr_zero x).symm

#print axioms cell_trace
end Ballistic.Cell
