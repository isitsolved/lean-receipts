module
public import Localisation_I_CellHilbert_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate RealInnerProductSpace lp

variable {d : Spec}
def instJ (j : Fin d.dim) : BF d := ⟨currentOp j,current_reg j⟩

theorem disp_reg (c : ℝ) (j : Fin d.dim) (t : ℝ) :
    Reg (fun ω => displacement (cont c ω) (currentOp j ω) t) := by
  refine ⟨cov_disp c j t,?_,speed j*|t|,fun ω => ?_⟩
  · intro x
    let f (s : ℝ) (ω : World d) := heis (flow c ω) (currentOp j ω) x s
    have hm (s : ℝ) : Measurable (f s) :=
      (regularU d c (-s)).act ((current_reg j).act ((regularU d c s).meas x))
    have joint := (measurable_uncurry_of_continuous_of_measurable
      (fun ω => (cont c ω).heis (currentOp j ω) x) hm).stronglyMeasurable
    change Measurable (fun ω => ∫ s in (0:ℝ)..t, f s ω)
    unfold intervalIntegral
    exact joint.integral_prod_left.measurable.sub joint.integral_prod_left.measurable
  · have e := current_bound j ω
    have hn := (norm_nonneg _).trans e
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hn (abs_nonneg _))
    intro x
    exact (disp_le (flow c ω) (currentOp j ω) t x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (abs_nonneg _)) (norm_nonneg _))

def moveD (c : ℝ) (j : Fin d.dim) (t : ℝ) : BF d :=
  ⟨_,disp_reg c j t⟩

def means (c : ℝ) (j : Fin d.dim) (t : ℝ) : BF d := t⁻¹ • moveD c j t

theorem means_at (c : ℝ) (j : Fin d.dim) (t : ℝ) (ω : World d) :
    (means c j t).val ω = avg c j ω t := rfl

theorem move_start (c : ℝ) (j : Fin d.dim) : moveD c j 0 = 0 := by
  apply Subtype.ext; funext ω; ext x : 1
  change disp _ _ 0 x = 0
  simp [disp]

variable (μ : Ensemble d)
theorem ensTrace_deriv (c : ℝ) (j : Fin d.dim) (t : ℝ) :
    HasDerivAt (fun s => ensEmbed μ (moveD c j s))
      (ensHeisIso μ c t (ensEmbed μ (instJ j))) t := by
  let B := fun h : ℝ => h⁻¹ • (moveD c j (t+h) - moveD c j t) - turn c t (instJ j)
  let x := site (0 : Index d)
  let J := currentOp j
  let f := fun h ω => ‖(B h).val ω x‖^2
  have bound (h : ℝ) (ω : World d) : ‖f h ω‖ ≤ (speed j * ‖x‖ + speed j * ‖x‖)^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have e := mul_le_mul_of_nonneg_right (current_bound j ω) (norm_nonneg x)
    exact pow_le_pow_left₀ (norm_nonneg _) ((disp_diff (cont c ω) (J ω) x t h).trans
      (add_le_add e e)) _
  have lim (ω : World d) : Tendsto (fun h => f h ω) (𝓝[≠] 0) (𝓝 0) := by
    have z := tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivAt_iff_tendsto_slope_zero.mp
      (disp_deriv (cont c ω) (J ω) t x))
    simpa only [zero_pow (by decide : 2 ≠ 0)] using! z.pow 2
  have e := tendsto_integral_filter_of_dominated_convergence (F := f) (f := fun _ => 0)
    (μ := μ.P) (fun _ => (speed j * ‖x‖ + speed j * ‖x‖)^2)
    (Eventually.of_forall fun h => (((goodF (B h)).meas x).norm.pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun h => Eventually.of_forall (bound h)) (integrable_const _)
    (Eventually.of_forall lim)
  rw [integral_zero] at e
  change Tendsto (fun h => ensTauSq μ (B h).val) _ _ at e
  simp only [← ensHt_sq] at e
  rw [hasDerivAt_iff_tendsto_slope_zero,ensHeis_on,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [B,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero,map_sub,map_smul] using! e.sqrt

def ensModelAction (c : ℝ) (j : Fin d.dim) : Action (ensHT μ) where
  T t := (ensHeisIso μ c t).toContinuousLinearMap
  zero := ensHeis_zero μ c
  mul := ensHeis_mul μ c
  ip t x y := (ensHeisIso μ c t).inner_map_map x y
  J := ensEmbed μ (instJ j)
  D t := ensEmbed μ (moveD c j t)
  start := by rw [move_start,map_zero]
  deriv := ensTrace_deriv μ c j


#print axioms ensTrace_deriv
end Ballistic.Cell
