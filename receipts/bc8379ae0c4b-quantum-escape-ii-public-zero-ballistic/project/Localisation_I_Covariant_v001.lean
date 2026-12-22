module
public import Localisation_I_Orbit_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : Spec}
instance stateMeas (d : Spec) : MeasurableSpace (Vec d) := borel _
instance stateBorel (d : Spec) : BorelSpace (Vec d) := ⟨rfl⟩
instance stateSep (d : Spec) : TopologicalSpace.SeparableSpace (Vec d) := by
  apply TopologicalSpace.isSeparable_univ_iff.mp
  rw [← (siteDense (ι := Index d)).closure_eq]
  exact (countable_range _).isSeparable.span.closure

theorem site_sum (x : Vec d) : HasSum (fun i => x i • site i) x := by
  suffices h : (fun i => x i • site i) = (fun i => lp.single 2 i (x i) : _ → Vec d) by
    rw [h]; exact lp.hasSum_single (by simp) x
  funext i; apply lp.ext; funext j
  by_cases e : j = i
  · subst j; simp [site]
  · simp [site,lp.single_apply_ne _ _ _ e]

theorem meas_at {u : World d → Vec d} (h : Measurable u) (i : Index d) :
    Measurable fun ω => u ω i :=
  (lp.evalCLM ℝ (fun _ : Index d => ℂ) 2 i).continuous.measurable.comp h

theorem meas_state {u : World d → Vec d}
    (h : ∀ i, Measurable fun ω => u ω i) : Measurable u := by
  have e : u = fun ω => ∑' i, u ω i • site i := funext fun ω => (site_sum (u ω)).tsum_eq.symm
  rw [e]
  exact Measurable.tsum (f := fun i ω => u ω i • site i)
    fun i => (h i).smul measurable_const

def Cov (A : Field d) : Prop := ∀ a ω x, A (env a ω) (tr a x) = tr a (A ω x)

/-- Everywhere bounded, strongly measurable, exactly covariant representatives. -/
structure Reg (A : Field d) : Prop where
  cov : Cov A
  meas : ∀ x, Measurable fun ω => A ω x
  bd : ∃ C : ℝ, ∀ ω, ‖A ω‖ ≤ C

def prodF (A B : Field d) : Field d := fun ω => (A ω).comp (B ω)
def adjF (A : Field d) : Field d := fun ω => ContinuousLinearMap.adjoint (A ω)
variable {A B : Field d}

theorem Reg.act (h : Reg A) {u : World d → Vec d} (hu : Measurable u) :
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
    exact (show Continuous (fun y : Vec d => ⟪y,x⟫) by fun_prop).measurable.comp (h.meas (site i))

def regular (d : Spec) : Submodule ℝ (Field d) where
  carrier := {A | Reg A}
  zero_mem' := by
    refine ⟨fun a ω x => ?_,fun x => measurable_const (a := (0 : Vec d)),0,fun ω => ?_⟩
    · simp
    · simp
  add_mem' := fun {A B} (h : Reg A) (g : Reg B) => h.add g
  smul_mem' := fun r A (h : Reg A) => h.smul r

abbrev BF (d : Spec) := ↥(regular d)
theorem goodF (A : BF d) : Reg A.val := A.property

def entry (A : Field d) (i : Index d) (ω : World d) : ENNReal :=
  ENNReal.ofReal (‖A ω (site 0) i‖^2)

theorem Reg.entry_meas (h : Reg A) (i : Index d) : Measurable (entry A i) :=
  ((meas_at (h.meas _) i).norm.pow_const 2).ennreal_ofReal

theorem Reg.transpose (h : Reg A) (i : Index d) (ω : World d) :
    entry (adjF A) (-i) (env i ω) = entry A i ω := by
  have hi : tr i (site i) = site 0 := by simpa using tr_site i 0
  have hj : tr i (site 0) = site (-i) := by simpa using tr_site i (-i)
  have p (x y : Vec d) : ⟪tr i x,tr i y⟫ = ⟪x,y⟫ := permuteIP _ _ _
  unfold entry
  rw [← atSite,adjF,ContinuousLinearMap.adjoint_inner_right,← hj,← hi,h.cov,
    p,← inner_conj_symm,Complex.norm_conj,atSite]


#print axioms Reg.transpose
end Ballistic.Cell
