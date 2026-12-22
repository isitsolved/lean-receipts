module
public import Localisation_I_Domain_v001
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
/-!
# Almost sure elimination of a candidate common velocity
The essential event can be nonmeasurable as long as it holds almost everywhere.
In particular, partner choice needs no measurable selector.
-/
@[expose] public section
noncomputable section
namespace Ballistic
open MeasureTheory Measure ProbabilityTheory Filter Set
open scoped Topology ComplexConjugate ComplexInnerProductSpace

variable {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Partners (P : Measure Ω) (change : ι → Ω → Ω → Prop) : Prop :=
  ∀ (i : ι) (good : Ω → Prop), (∀ᵐ ω ∂P, good ω) →
    ∀ᵐ ω ∂P, ∃ ω', good ω' ∧ change i ω ω'

/-- The conditional-law version: a refresh preserves the prior and has positive
chance of a genuine one-site change, for almost every starting point. -/
theorem partnersKernel (P : Measure Ω) (change : ι → Ω → Ω → Prop)
    (refresh : ι → Kernel Ω Ω)
    (hp : ∀ i, (refresh i) ∘ₘ P = P)
    (hc : ∀ i, ∀ᵐ ω ∂P, ¬ ∀ᵐ η ∂refresh i ω, ¬ change i ω η) :
    Partners P change := by
  intro i good hg
  have he : ∀ᵐ ω ∂P, ∀ᵐ η ∂refresh i ω, good η :=
    ae_ae_of_ae_comp (by rw [hp]; exact hg)
  filter_upwards [he, hc i] with ω h g
  by_contra hbad
  exact g (h.mono fun η hη hc' => hbad ⟨η,hη,hc'⟩)

def diffSite (i : ι) (ω η : ι → ℝ) : Prop :=
  η i ≠ ω i ∧ ∀ j, j ≠ i → η j = ω j

/-- No density, boundedness or second moment assumed. -/
theorem iidPartners (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (nd : ∀ x, μ ≠ dirac x) :
    Partners (infinitePi (fun _ : ι => μ)) diffSite := by
  classical
  intro i good hg
  let P := infinitePi (fun _ : ι => μ)
  let choose : ι → ℝ × ℝ → ℝ := fun j => if j = i then Prod.snd else Prod.fst
  have hc : ∀ j, Measurable (choose j) := by
    intro j; unfold choose; split <;> fun_prop
  let f : ((ι → ℝ) × (ι → ℝ)) → ι → ℝ := fun z j => choose j (z.1 j,z.2 j)
  have hf : Measurable f := by unfold f; fun_prop
  have law : (P.prod P).map f = P := by
    let pair : ((ι → ℝ) × (ι → ℝ)) → ι → ℝ × ℝ := fun z j => (z.1 j,z.2 j)
    let pick : (ι → ℝ × ℝ) → ι → ℝ := fun z j => choose j (z j)
    have hp : Measurable pick := by unfold pick; fun_prop
    change (P.prod P).map (pick ∘ pair) = P
    rw [← Measure.map_map hp (by unfold pair; fun_prop)]
    unfold pair P pick
    rw [infinitePi_prod_infinitePi, infinitePi_map_pi _ hc]
    congr 1
    funext j
    unfold choose
    split <;> simp
  have hx : ∀ᵐ z ∂P.prod P, good (f z) :=
    ae_of_ae_map hf.aemeasurable (by rw [law]; exact hg)
  filter_upwards [ae_ae_of_ae_prod hx] with ω hω
  by_contra hn
  have eq : (fun η : ι → ℝ => η i) =ᵐ[P] fun _ => ω i := by
    filter_upwards [hω] with η hη
    by_contra h
    apply hn
    refine ⟨f (ω,η),hη,?_,?_⟩
    · simpa [f,choose] using h
    · intro j hj; simp [f,choose,hj]
  apply nd (ω i)
  have hm := Measure.map_congr (mβ := inferInstanceAs (MeasurableSpace ℝ)) eq
  unfold P at hm
  simpa only [infinitePi_map_eval, Measure.map_const, measure_univ, one_smul] using hm

variable {K : E → E}
def Perturbs (D : Ω → Set E) (H : Ω → E → E) (e : ι → E) (i : ι) (ω η : Ω) : Prop :=
  D η = D ω ∧ ∃ b : ℝ, b ≠ 0 ∧
    ∀ x ∈ D ω, H η x = H ω x + ((b : ℂ) * ⟪e i,x⟫) • e i

/-- Inputs on the common event. The readout is the same across all samples. -/
def Ready (F : Flow E K) (A : Velocity F) (D : Set E) (H : E → E)
    (R : ℝ → E → E) (p m : ℕ → ℝ) : Prop :=
  Dense D ∧ Solves F D H ∧ (∀ x ∈ D, ∀ y ∈ D, ⟪H x,y⟫ = ⟪x,H y⟫) ∧
    Seen A R p ∧ Seen A R m

theorem eliminate [Countable ι] {P : Measure Ω} {D : Ω → Set E} {H : Ω → E → E}
    {e : ι → E} (hd : Dense (↑(Submodule.span ℂ (range e)) : Set E))
    (he : ∀ i, K (e i) = e i)
    (partners : Partners P (Perturbs D H e))
    {F : Ω → Flow E K} {A : ∀ ω, Velocity (F ω)}
    {R : ℝ → E → E} {p m : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hm : Tendsto m atTop atBot)
    (good : ∀ᵐ ω ∂P, Ready (F ω) (A ω) (D ω) (H ω) R p m) :
    ∀ᵐ ω ∂P, (A ω).V = 0 := by
  have all := ae_all_iff.mpr (fun i => partners i _ good)
  filter_upwards [all,good] with ω h hω
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨i,rfl⟩
  obtain ⟨η,hη,dom,b,hb,pert⟩ := h i
  unfold Ready at hη
  rw [dom] at hη
  exact (pairOnDomain hω.1 hω.2.1 hη.2.1 hω.2.2.1 pert (he i) hb (A ω) (A η)
    hp hm hω.2.2.2.1 hη.2.2.2.1 hω.2.2.2.2 hη.2.2.2.2).1

theorem iidEliminate [Countable ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (nd : ∀ x, μ ≠ dirac x)
    {D : (ι → ℝ) → Set E} {H : (ι → ℝ) → E → E}
    {e : ι → E} (hd : Dense (↑(Submodule.span ℂ (range e)) : Set E))
    (he : ∀ i, K (e i) = e i)
    (site : ∀ i ω η, diffSite i ω η → Perturbs D H e i ω η)
    {F : (ι → ℝ) → Flow E K} {A : ∀ ω, Velocity (F ω)}
    {R : ℝ → E → E} {p m : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hm : Tendsto m atTop atBot)
    (good : ∀ᵐ ω ∂infinitePi (fun _ : ι => μ), Ready (F ω) (A ω) (D ω) (H ω) R p m) :
    ∀ᵐ ω ∂infinitePi (fun _ : ι => μ), (A ω).V = 0 := by
  refine eliminate hd he ?_ hp hm good
  intro i g h
  filter_upwards [iidPartners μ nd i g h] with ω hω
  obtain ⟨η,hη,hchange⟩ := hω
  exact ⟨η,hη,site _ _ _ hchange⟩

#print axioms partnersKernel
#print axioms iidEliminate
end Ballistic
