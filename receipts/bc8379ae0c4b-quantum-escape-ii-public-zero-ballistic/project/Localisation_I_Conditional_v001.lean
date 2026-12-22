module
public import Localisation_I_Trace_v001
public import Mathlib.Probability.Kernel.CondDistrib
/-!
# Conditional site variation, including random hopping
The extra parameter β can hold the complete off-diagonal array. Its value
is held fixed under every diagonal refresh. No independence is needed.
-/
@[expose] public section
noncomputable section
namespace Ballistic
open MeasureTheory Measure ProbabilityTheory Filter Set
open scoped Topology ComplexInnerProductSpace
variable {Ω β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

theorem refreshConditional {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} {Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    {rebuild : β × ℝ → Ω} (hr : Measurable rebuild)
    (back : ∀ ω, rebuild (X ω,Y ω) = ω)
    (nd : ∀ᵐ x ∂P.map X, ∀ a, condDistrib Y X P x ≠ dirac a)
    {good : Ω → Prop} (hg : ∀ᵐ ω ∂P, good ω) :
    ∀ᵐ ω ∂P, ∃ a, a ≠ Y ω ∧ good (rebuild (X ω,a)) := by
  have hj : (P.map X ⊗ₘ condDistrib Y X P).map rebuild = P := by
    rw [compProd_map_condDistrib hx.aemeasurable hy.aemeasurable,
      Measure.map_map hr (by fun_prop)]
    simpa only [Function.comp_def,back] using! (Measure.map_id (μ := P))
  have hold : ∀ᵐ z ∂P.map X ⊗ₘ condDistrib Y X P, good (rebuild z) :=
    ae_of_ae_map hr.aemeasurable (by rw [hj]; exact hg)
  have hk := ae_of_ae_map hx.aemeasurable ((ae_ae_of_ae_compProd hold).and nd)
  filter_upwards [hk] with ω h
  by_contra he
  apply h.2 (Y ω)
  have eq : id =ᵐ[condDistrib Y X P (X ω)] fun _ => Y ω := by
    filter_upwards [h.1] with a ha
    exact not_not.mp fun hne => he ⟨a,hne,ha⟩
  simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul] using
    (Measure.map_congr (mβ := inferInstanceAs (MeasurableSpace ℝ)) eq)

variable [DecidableEq ι]
abbrev Samples (ι β : Type*) := (ι → ℝ) × β

def rest (i : ι) (ω : Samples ι β) : Samples ι β :=
  (Function.update ω.1 i 0,ω.2)

def siteRandom (P : Measure (Samples ι β)) [IsProbabilityMeasure P] : Prop :=
  ∀ i : ι, ∀ᵐ x ∂P.map (rest i), ∀ a, condDistrib (fun ω => ω.1 i) (rest i) P x ≠ dirac a

def domainAt (ω : Samples ι β) := dom (potential 1 ω.1)
def operatorAt (B : β → Op ι) (ω : Samples ι β) := ham (B ω.2) 1 ω.1

theorem siteRandom.partners {P : Measure (Samples ι β)} [IsProbabilityMeasure P]
    (h : siteRandom P) (B : β → Op ι) :
    Partners P (Perturbs domainAt (operatorAt B) site) := by
  intro i good hg
  let rebuild := fun z : Samples ι β × ℝ => (Function.update z.1.1 i z.2, z.1.2)
  have mr : Measurable rebuild :=
    (measurable_update'.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      measurable_fst.snd
  have mx : Measurable (rest (β := β) i) :=
    (measurable_update'.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ))))).prodMk
      measurable_snd
  have back : ∀ ω, rebuild (rest i ω,ω.1 i) = ω := by
    intro ω; simp [rebuild,rest,Function.update_idem]
  have he := refreshConditional mx (Y := fun ω => ω.1 i) (by fun_prop) mr back (h i) hg
  filter_upwards [he] with ω hw
  obtain ⟨a,ha,g⟩ := hw
  refine ⟨rebuild (rest i ω,a),g,?_⟩
  have diff : diffSite i ω.1 (rebuild (rest i ω,a)).1 := by
    refine ⟨by simpa [rebuild,rest] using ha,?_⟩
    intro j hj; simp [rebuild,rest,Function.update_of_ne hj]
  exact changeHam (B ω.2) one_ne_zero i _ _ diff

theorem variableHopping [Countable ι] {P : Measure (Samples ι β)} [IsProbabilityMeasure P]
    {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : β → Op ι} {X : J → ι → ℝ} {L : J → ℝ}
    {U : Samples ι β → Flow (Space ι) K} {C : J → Samples ι β → ℝ → Op ι}
    {W : J → Samples ι β → Op ι}
    (nd : siteRandom P)
    (meas : ∀ t x i, Measurable (fun ω => (U ω).U t x i))
    (data : ∀ j, ColumnData E P U (C j) (W j))
    (good : ∀ᵐ ω ∂P, (∀ x y, ⟪B ω.2 x,y⟫ = ⟪x,B ω.2 y⟫) ∧
      Solves (U ω) (domainAt ω) (operatorAt B ω) ∧
      ∀ j, PositionIdentity (X j) (U ω) (C j ω) ∧
        (∀ t x, W j ω ((U ω).U t x) = (U ω).U t (W j ω x)) ∧
        ∀ t, ‖C j ω t - W j ω‖ ≤ L j) :
    Conclusion P X U C W := by
  apply conditionalOfTrace (B := L) (nd.partners B) meas data
  filter_upwards [good] with ω h
  refine ⟨domDense _,h.2.1,?_,h.2.2⟩
  intro x hx y hy
  rw [operatorAt,ham,ham,inner_add_left,inner_add_right,h.1,diagSymm _ x hx y hy]

#print axioms refreshConditional
#print axioms variableHopping
end Ballistic
