module
public import Localisation_I_Unitary_v001
/-! Identify the exact strong generator on the infinite lattice. -/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp
variable {ι : Type*} {L : Op ι} {q : ι → ℝ} {x : Space ι}

theorem diag_converse {y : Space ι} (h : HasDerivAt (fun t => R q t x) y 0) :
    x ∈ dom q := by
  refine ⟨Complex.I • y,fun i => ?_⟩
  have a : HasDerivAt (fun t => R q t x i) (y i) 0 :=
    (lp.evalCLM ℝ (fun _ : ι => ℂ) 2 i).hasFDerivAt.comp_hasDerivAt 0 h
  have e := a.unique ((phase_d (q i) 0).mul_const (x i))
  change Complex.I * y i = _
  rw [e,phase_zero,one_mul]
  linear_combination (-(q i : ℂ)*x i) * Complex.I_sq

theorem residual_deriv (L : Op ι) (q : ι → ℝ) (x : Space ι) :
    HasDerivAt (fun t => evolve L q t x - R q t x) (-Complex.I • L x) 0 := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (wave_d L x q 0)
  simp only [field_at,wave_zero,neg_zero,R_zero,zero_add] at h
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,evolve_start,R_zero,sub_self,sub_zero]
  have z := R_lim (q := q) tendsto_const_nhds
    (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds) h
  rw [R_zero] at z
  apply z.congr
  intro t
  rw [evolve,← map_sub,ContinuousLinearMap.map_smul_of_tower]

theorem generator_zero (L : Op ι) (hx : x ∈ dom q) :
    HasDerivAt (fun t => evolve L q t x) (-Complex.I • (L x + diag q x)) 0 := by
  rw [smul_add]
  simpa only [Pi.add_def,sub_add_cancel] using! (residual_deriv L q x).add (R_deriv hx)

theorem generator_domain (L : Op ι) :
    DifferentiableAt ℝ (fun t => evolve L q t x) 0 ↔ x ∈ dom q := by
  refine ⟨fun h => ?_,fun h => (generator_zero L h).differentiableAt⟩
  have a := h.hasDerivAt.sub (residual_deriv L q x)
  apply diag_converse (y := deriv (fun t => evolve L q t x) 0 - -Complex.I • L x)
  simpa only [Pi.sub_def,sub_sub_cancel] using! a

theorem domain_preserved (hl : RealHop L) (hx : x ∈ dom q) (s : ℝ) :
    evolve L q s x ∈ dom q := by
  apply (generator_domain L).mp
  have hd := (((evolution hl q).U s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (generator_zero L hx)
  have eq : (fun t => evolve L q t (evolve L q s x)) =
      (fun t => evolve L q s (evolve L q t x)) := by
    funext t; rw [evolve_grp hl,evolve_grp hl,add_comm]
  rw [eq]
  exact hd.differentiableAt

theorem strong_solution (hl : RealHop L) (c : ℝ) (ω : ι → ℝ) :
    Solves (evolution hl (potential c ω)) (dom (potential c ω)) (ham L c ω) := by
  refine ⟨fun _ hx => domain_preserved hl hx,?_⟩
  intro u hu t
  let q := potential c ω
  have h := (generator_zero L (domain_preserved hl hu t)).scomp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [one_smul] at h
  have e : (fun s => evolve L q (s-t) (evolve L q t u)) = (fun s => evolve L q s u) := by
    funext s; rw [evolve_grp hl,sub_add_cancel]
  change HasDerivAt (fun r => evolve L q r u) _ t
  rw [← e]; exact h

theorem evolution_cont (hl : RealHop L) (q : ι → ℝ) (x : Space ι) :
    Continuous (fun t => (evolution hl q).U t x) :=
  R_cont (Q := fun _ => q) continuous_const continuous_id (u := wave L x q)
    (continuous_iff_continuousAt.mpr fun t => (wave_d L x q t).continuousAt)

theorem evolution_meas [Countable ι] (hl : RealHop L) (c t : ℝ) (x : Space ι) (i : ι) :
    Measurable (fun ω => (evolution hl (potential c ω)).U t x i) := by
  have hp : Continuous (potential (ι := ι) c) := by unfold potential; fun_prop
  have h := R_cont (T := fun _ => t) hp continuous_const ((wave_param L x t).comp hp)
  exact ((lp.evalCLM ℝ (fun _ : ι => ℂ) 2 i).continuous.comp h).measurable

def andersonFlow {d : ℕ} (c : ℝ) (ω : Lattice d → ℝ) :=
  evolution (hopReal d) (potential c ω)

theorem andersonSolves {d : ℕ} (c : ℝ) (ω : Lattice d → ℝ) :
    Solves (andersonFlow c ω) (dom (potential c ω)) (ham (hopping d) c ω) :=
  strong_solution (hopReal d) c ω
#print axioms generator_domain
#print axioms evolution_meas
#print axioms andersonSolves
end Ballistic
