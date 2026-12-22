module
public import Localisation_I_Carrier_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : ℕ}

def instJ (j : Fin d) : BF d :=
  ⟨fun _ => currentOp j,show Reg _ from
    ⟨cov_current j, fun _ => measurable_const,2,fun _ => current_bound j⟩⟩

theorem disp_reg (c : ℝ) (j : Fin d) (t : ℝ) :
    Reg (fun ω => displacement (andersonCont c ω) (currentOp j) t) := by
  refine ⟨cov_disp c j t,?_,‖currentOp j‖*|t|, fun ω =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (disp_le _ _ _)⟩
  intro x
  let B := fun ω => displacement (andersonCont c ω) (currentOp j) t
  have hi (i : Lattice d) : Measurable fun ω => B ω (site i) := by
    let X := coordinate j
    have h : Measurable fun ω => diag X ((andersonFlow c ω).U t (site i)) := by
      apply meas_state; intro k
      have h' : (fun ω => diag X ((andersonFlow c ω).U t (site i)) k) =
          fun ω => (X k : ℂ) * (andersonFlow c ω).U t (site i) k :=
        funext fun ω => diag_apply ((andersonPosition c j ω).inv _ (siteDom _ i) t) k
      rw [h']
      exact (evolution_meas (hopReal d) c t (site i) k).const_mul (X k : ℂ)
    have a := ((regularU d c (-t)).act h).sub (measurable_const (a := diag X (site i)))
    have eq : (fun ω => B ω (site i)) = (fun ω => (andersonFlow c ω).U (-t)
        (diag X ((andersonFlow c ω).U t (site i))) - diag X (site i)) := by
      funext ω
      rw [(position_motion c ω j t _ (siteDom _ i)).2,add_sub_cancel_left]
    rw [eq]; exact a
  have e : (fun ω => B ω x) = fun ω => ∑' i, x i • B ω (site i) := by
    funext ω
    simpa only [Function.comp_def,map_smul] using ((site_sum x).mapL (B ω)).tsum_eq.symm
  change Measurable (fun ω => B ω x)
  rw [e]; exact Measurable.tsum (f := fun i ω => x i • B ω (site i))
    fun i => (hi i).const_smul (x i)

def moveD (c : ℝ) (j : Fin d) (t : ℝ) : BF d :=
  ⟨_,disp_reg c j t⟩

def means (c : ℝ) (j : Fin d) (t : ℝ) : BF d := t⁻¹ • moveD c j t

theorem means_at (c : ℝ) (j : Fin d) (t : ℝ) (ω : Config d) :
    (means c j t).val ω = andersonAvg c j ω t := rfl

theorem move_start (c : ℝ) (j : Fin d) : moveD c j 0 = 0 := by
  apply Subtype.ext; funext ω; ext x : 1
  change disp _ _ 0 x = 0
  simp [disp]

theorem heis_le {ι : Type*} (F : Flow (Space ι) K) (J : Op ι) (x : Space ι) (s : ℝ) :
    ‖heis F J x s‖ ≤ ‖J‖ * ‖x‖ := by
  rw [heis,F.norm]; exact (J.le_opNorm _).trans_eq (by rw [F.norm])

theorem disp_diff {ι : Type*} {F : Flow (Space ι) K} (hf : FlowCont F) (J : Op ι)
    (x : Space ι) (t h : ℝ) :
    ‖h⁻¹ • (disp F J (t+h) x - disp F J t x) - heis F J x t‖ ≤
      ‖J‖ * ‖x‖ + ‖J‖ * ‖x‖ := by
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ (heis_le _ _ _ _)
  by_cases hn : h = 0
  · rw [hn,inv_zero,zero_smul,norm_zero]; positivity
  have k := hf.heis J x
  have e : disp F J (t+h) x - disp F J t x = ∫ s in t..t+h, heis F J x s :=
    sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
      (k.intervalIntegrable _ _) (k.intervalIntegrable _ _)).symm
  rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hn),e]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s _ => heis_le F J x s)).trans_eq
  rw [add_sub_cancel_left]; ring

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem trace_deriv (c : ℝ) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun s => embed μ d (moveD c j s))
      (heisIso μ d c t (embed μ d (instJ j))) t := by
  let B := fun h : ℝ => h⁻¹ • (moveD c j (t+h) - moveD c j t) - turn c t (instJ j)
  let x := site (0 : Lattice d)
  let J := currentOp j
  let f := fun h ω => ‖(B h).val ω x‖^2
  have bound (h : ℝ) (ω : Config d) : ‖f h ω‖ ≤ (‖J‖ * ‖x‖ + ‖J‖ * ‖x‖)^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (disp_diff (andersonCont c ω) J x t h) _
  have lim (ω : Config d) : Tendsto (fun h => f h ω) (𝓝[≠] 0) (𝓝 0) := by
    have z := tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivAt_iff_tendsto_slope_zero.mp
      (disp_deriv (andersonCont c ω) J t x))
    simpa only [zero_pow (by decide : 2 ≠ 0)] using! z.pow 2
  have e := tendsto_integral_filter_of_dominated_convergence (F := f) (f := fun _ => 0)
    (μ := law d μ) (fun _ => (‖J‖ * ‖x‖ + ‖J‖ * ‖x‖)^2)
    (Eventually.of_forall fun h => (((goodF (B h)).meas x).norm.pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun h => Eventually.of_forall (bound h)) (integrable_const _)
    (Eventually.of_forall lim)
  rw [integral_zero] at e
  change Tendsto (fun h => tauSq μ (B h).val) _ _ at e
  simp only [← ht_sq] at e
  rw [hasDerivAt_iff_tendsto_slope_zero,heis_on,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [B,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero,map_sub,map_smul] using! e.sqrt

def modelAction (c : ℝ) (j : Fin d) : Action (HT μ d) where
  T t := (heisIso μ d c t).toContinuousLinearMap
  zero := heis_zero μ c
  mul := heis_mul μ c
  ip t x y := (heisIso μ d c t).inner_map_map x y
  J := embed μ d (instJ j)
  D t := embed μ d (moveD c j t)
  start := by rw [move_start,map_zero]
  deriv := trace_deriv μ c j

#print axioms trace_deriv
#print axioms modelAction
end Ballistic
