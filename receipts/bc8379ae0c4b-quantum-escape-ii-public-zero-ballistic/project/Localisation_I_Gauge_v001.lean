module
public import Localisation_I_Integral_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

/-- The negative divided difference has value i r at zero. -/
def coeff (r : ℝ) := dslope (fun h => -phase r h) 0

theorem coeff_cont (r : ℝ) : Continuous (coeff r) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  by_cases hh : h = 0
  · subst h; exact continuousAt_dslope_same.mpr (phase_d r 0).neg.differentiableAt
  · exact (continuousAt_dslope_of_ne hh).mpr (phase_d r h).neg.continuousAt

theorem coeff_eq (r h : ℝ) : (h:ℂ) * coeff r h = 1 - phase r h := by
  simpa [coeff,Complex.real_smul,sub_eq_add_neg,add_comm] using
    sub_smul_dslope (fun t => -phase r t) 0 h

theorem coeff_zero (r : ℝ) : coeff r 0 = Complex.I * r := by
  rw [coeff,dslope_same]
  change deriv (-phase r) 0 = _
  rw [(phase_d r 0).neg.deriv]
  simp

theorem phase_plus (r u h : ℝ) : phase (r+u) h = phase r h * phase u h := by
  rw [phase,phase,phase,← Complex.exp_add,Complex.ofReal_add,mul_add,mul_add]

theorem diag_inv {ι : Type*} (q X : ι → ℝ) (h : ℝ) (x : Space ι) (hx : x ∈ dom q) :
    R X h x ∈ dom q := by
  refine ⟨R X h (diag q x),fun i => ?_⟩
  rw [R_at,R_at,diag_apply hx]; ring

variable {d : ℕ}
def twist (j : Fin d) (h : ℝ) : Op (Lattice d) :=
  (R (coordinate j) h).comp
    (coeff 1 h • shift (move j) + coeff (-1) h • shift (move j).symm)

def currentOp (j : Fin d) : Op (Lattice d) :=
  Complex.I • shift (move j) + (-Complex.I) • shift (move j).symm

theorem twist_zero (j : Fin d) : twist j 0 = currentOp j := by
  ext x : 1
  simp [twist,coeff_zero,currentOp]

theorem twist_at (j : Fin d) (h : ℝ) (x : Space (Lattice d)) (i : Lattice d) :
    twist j h x i = phase (coordinate j i) h *
      (coeff 1 h * x (i + Pi.single j 1) + coeff (-1) h * x (i - Pi.single j 1)) := by
  rw [twist,ContinuousLinearMap.comp_apply,R_at]; rfl

theorem shift_le {ι : Type*} (e : Equiv.Perm ι) : ‖shift e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖permute e x‖ ≤ 1*‖x‖
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),permuteIP,← norm_eq_sqrt_re_inner,one_mul]

theorem current_bound (j : Fin d) : ‖currentOp j‖ ≤ 2 := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_neg,Complex.norm_I,one_mul,one_mul]
  exact (add_le_add (shift_le _) (shift_le _)).trans_eq (by norm_num)

theorem gauge_comm (c : ℝ) (ω : Lattice d → ℝ) (j : Fin d) (h : ℝ)
    (x : Space (Lattice d)) (hx : x ∈ dom (potential c ω)) :
    h • twist j h x = R (coordinate j) h (ham (hopping d) c ω x) -
      ham (hopping d) c ω (R (coordinate j) h x) := by
  apply lp.ext; funext i
  simp only [FunLike.coe_smul,Pi.smul_apply,Complex.real_smul,twist_at,
    FunLike.coe_sub,Pi.sub_apply,andersonEq (diag_inv _ _ _ _ hx),andersonEq hx,R_at]
  rw [mul_add _ _ (((c * ω i : ℝ):ℂ) * x i),mul_left_comm (phase _ h) (((c * ω i : ℝ):ℂ)) (x i),add_sub_add_right_eq_sub,
    Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · have ep : coordinate j (i + Pi.single j 1) = coordinate j i + 1 := by simp [coordinate]
    have em : coordinate j (i - Pi.single j 1) = coordinate j i + -1 := by
      simp [coordinate,sub_eq_add_neg]
    rw [ep,em,phase_plus,phase_plus]
    linear_combination
      phase (coordinate j i) h * x (i + Pi.single j 1) * coeff_eq 1 h +
      phase (coordinate j i) h * x (i - Pi.single j 1) * coeff_eq (-1) h
  · intro k _ hk
    simp [coordinate,Pi.single_eq_of_ne (Ne.symm hk),mul_add]

#print axioms gauge_comm
end Ballistic
