module
public import Localisation_I_Shift_v001
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : ℕ}
instance stateMeas (d : ℕ) : MeasurableSpace (State d) := borel _
instance stateBorel (d : ℕ) : BorelSpace (State d) := ⟨rfl⟩
instance stateSep (d : ℕ) : TopologicalSpace.SeparableSpace (State d) := by
  apply TopologicalSpace.isSeparable_univ_iff.mp
  rw [← (siteDense (ι := Lattice d)).closure_eq]
  exact (countable_range _).isSeparable.span.closure

theorem site_sum (x : State d) : HasSum (fun i => x i • site i) x := by
  suffices h : (fun i => x i • site i) = (fun i => lp.single 2 i (x i) : _ → State d) by
    rw [h]; exact lp.hasSum_single (by simp) x
  funext i; apply lp.ext; funext j
  by_cases e : j = i
  · subst j; simp [site]
  · simp [site,lp.single_apply_ne _ _ _ e]

theorem meas_at {u : Config d → State d} (h : Measurable u) (i : Lattice d) :
    Measurable fun ω => u ω i :=
  (lp.evalCLM ℝ (fun _ : Lattice d => ℂ) 2 i).continuous.measurable.comp h

theorem meas_state {u : Config d → State d}
    (h : ∀ i, Measurable fun ω => u ω i) : Measurable u := by
  have e : u = fun ω => ∑' i, u ω i • site i := funext fun ω => (site_sum (u ω)).tsum_eq.symm
  rw [e]
  exact Measurable.tsum (f := fun i ω => u ω i • site i)
    fun i => (h i).smul measurable_const

/-- Everywhere bounded, strongly measurable, exactly covariant representatives. -/
structure Reg (A : Field d) : Prop where
  cov : Cov A
  meas : ∀ x, Measurable fun ω => A ω x
  bd : ∃ C : ℝ, ∀ ω, ‖A ω‖ ≤ C

def prodF (A B : Field d) : Field d := fun ω => (A ω).comp (B ω)
def adjF (A : Field d) : Field d := fun ω => ContinuousLinearMap.adjoint (A ω)
variable {A B : Field d}

theorem Reg.act (h : Reg A) {u : Config d → State d} (hu : Measurable u) :
    Measurable fun ω => A ω (u ω) := by
  have e : (fun ω => A ω (u ω)) = fun ω => ∑' i, u ω i • A ω (site i) := by
    funext ω
    have hh := (site_sum (u ω)).mapL (A ω)
    simpa only [Function.comp_def,map_smul] using hh.tsum_eq.symm
  rw [e]
  exact Measurable.tsum (f := fun i ω => u ω i • A ω (site i))
    fun i => (meas_at hu i).smul (h.meas _)

theorem Reg.prod (h : Reg A) (g : Reg B) : Reg (prodF A B) := by
  obtain ⟨C,b⟩ := h.bd
  obtain ⟨D,e⟩ := g.bd
  refine ⟨?_,fun x => h.act (g.meas x),C*D,fun ω => (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (b ω) (e ω) (norm_nonneg _) ((norm_nonneg _).trans (b ω)))⟩
  intro a ω x
  simp only [prodF,ContinuousLinearMap.comp_apply]; rw [g.cov,h.cov]

theorem Reg.add (h : Reg A) (g : Reg B) : Reg (A+B) := by
  obtain ⟨C,b⟩ := h.bd
  obtain ⟨D,e⟩ := g.bd
  refine ⟨?_,fun x => (h.meas x).add (g.meas x),C+D,fun ω =>
    (norm_add_le _ _).trans (add_le_add (b ω) (e ω))⟩
  intro a ω x
  change A _ _ + B _ _ = tr a (A ω x + B ω x)
  rw [h.cov,g.cov,map_add]

theorem Reg.smul (h : Reg A) (r : ℝ) : Reg (r • A) := by
  obtain ⟨C,b⟩ := h.bd
  refine ⟨?_,fun x => (measurable_const (a := r)).smul (h.meas x),‖r‖*C,fun ω => ?_⟩
  · intro a ω x
    change r • A (env a ω) (tr a x) = tr a (r • A ω x)
    rw [h.cov,ContinuousLinearMap.map_smul_of_tower]
  · rw [Pi.smul_apply,norm_smul]; exact mul_le_mul_of_nonneg_left (b ω) (norm_nonneg _)

theorem Reg.sub (h : Reg A) (g : Reg B) : Reg (A-B) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

theorem Reg.adj (h : Reg A) : Reg (adjF A) := by
  obtain ⟨C,b⟩ := h.bd
  refine ⟨?_,?_,C,fun ω => by simpa [adjF] using b ω⟩
  · intro a ω x; apply ext_inner_right ℂ; intro y
    have e : tr a (tr (-a) y) = y := by simpa using tr_inv (-a) y
    rw [← e,adjF,adjF,ContinuousLinearMap.adjoint_inner_left,h.cov,
      show ∀ u v, ⟪tr a u,tr a v⟫ = ⟪u,v⟫ from permuteIP (Equiv.addRight a),
      show ∀ u v, ⟪tr a u,tr a v⟫ = ⟪u,v⟫ from permuteIP (Equiv.addRight a),
      ContinuousLinearMap.adjoint_inner_left]
  · intro x; apply meas_state; intro i
    simp only [← atSite,adjF,ContinuousLinearMap.adjoint_inner_right]
    exact (show Continuous (fun y : State d => ⟪y,x⟫) by fun_prop).measurable.comp (h.meas (site i))

#print axioms Reg.adj
end Ballistic
