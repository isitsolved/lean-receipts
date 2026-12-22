module
public import Localisation_I_FiniteCurrent_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : Spec}
def flow (c : ℝ) (ω : World d) :=
  evolution (readWorld ω).2.real (potential c (readWorld ω).1)

theorem solves (c : ℝ) (ω : World d) :
    Solves (flow c ω) (dom (potential c (readWorld ω).1))
      (ham (readWorld ω).2.L c (readWorld ω).1) :=
  strong_solution (readWorld ω).2.real c (readWorld ω).1

theorem cont (c : ℝ) (ω : World d) : FlowCont (flow c ω) :=
  evolution_cont (readWorld ω).2.real _
theorem group (c : ℝ) (ω : World d) : GroupLaw (flow c ω) :=
  evolution_group (readWorld ω).2.real _

theorem cov_R (c t : ℝ) : Cov (fun ω : World d => R (potential c (readWorld ω).1) t) := by
  intro a ω x; apply lp.ext; funext i
  simp only [read_world,rebase,tr_at,R_at,potential]

theorem cov_U (c t : ℝ) : Cov (fun ω : World d => (flow c ω).U t) := by
  intro a ω x
  let q := potential c (readWorld ω).1
  let r := potential c (readWorld (env a ω)).1
  let L := (readWorld ω).2.L
  let M := (readWorld (env a ω)).2.L
  have h : PathEq M r (fun s => tr a (wave L x q s)) := by
    intro s
    have k := ((tr a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (wave_d L x q s)
    change HasDerivAt (fun s => tr a (wave L x q s)) (tr a (fieldOp L q s (wave L x q s))) s at k
    simp only [field_at,map_smul] at k ⊢
    unfold q r L M at *
    rw [cov_R c s,(hop_reg d).cov,cov_R c (-s)]
    exact k
  have he := uniquePath (readWorld (env a ω)).2.real (wave_eq M r (tr a x)) h (by simp) t
  change R r t (wave M (tr a x) r t) = tr a (R q t (wave L x q t))
  rw [he]; exact cov_R c t a ω _

theorem meas_R {u : World d → Vec d} (hu : Measurable u) (c t : ℝ) :
    Measurable fun ω => R (potential c (readWorld ω).1) t (u ω) := by
  apply meas_state; intro i
  simp only [R_at,potential]
  have a : Continuous (fun r : ℝ => phase r t) := by unfold phase; fun_prop
  exact (a.measurable.comp (((measurable_pi_apply i).comp (read_meas d).fst).const_mul c)).mul
    (meas_at hu i)

theorem meas_term (c : ℝ) (x : Vec d) (n : ℕ) (t : ℝ) :
    Measurable (fun ω : World d => term (readWorld ω).2.L x n (potential c (readWorld ω).1) t) := by
  induction n generalizing t with
  | zero => exact measurable_const
  | succ n ih =>
    let f (s : ℝ) (ω : World d) := fieldOp (readWorld ω).2.L (potential c (readWorld ω).1)
      s (term (readWorld ω).2.L x n (potential c (readWorld ω).1) s)
    have hm (s : ℝ) : Measurable (f s) := by
      simp only [f,field_at]
      exact (meas_R ((hop_reg d).act (meas_R (ih s) c s)) c (-s)).const_smul (-Complex.I)
    have joint := (measurable_uncurry_of_continuous_of_measurable
      (fun ω => integrand_c (readWorld ω).2.L x (potential c (readWorld ω).1) n) hm).stronglyMeasurable
    change Measurable (fun ω => ∫ s in (0:ℝ)..t, f s ω)
    unfold intervalIntegral
    exact (joint.integral_prod_left.measurable).sub (joint.integral_prod_left.measurable)

def propagator (c t : ℝ) : Field d := fun ω => (flow c ω).U t

theorem regularU (d : Spec) (c t : ℝ) : Reg (propagator (d := d) c t) := by
  refine ⟨cov_U _ _,fun x => meas_R (Measurable.tsum
    (f := fun n ω => term (readWorld ω).2.L x n (potential c (readWorld ω).1) t)
    (fun n => meas_term c x n t)) c t,1,fun ω => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x; rw [propagator,Flow.norm,one_mul]

#print axioms regularU
end Ballistic.Cell
