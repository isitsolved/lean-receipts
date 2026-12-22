module
public import Localisation_I_Resampling_v001
public import Mathlib.Analysis.InnerProductSpace.l2Space
/-!
# Infinite lattice with arbitrary real diagonal
A vector is in the maximal diagonal domain exactly when multiplication
by the potential is square summable. The extension by zero outside the
domain is never used in the evolution equation.
-/
@[expose] public section
noncomputable section
namespace Ballistic
open MeasureTheory Measure Filter Set
open scoped lp Topology ComplexConjugate ComplexInnerProductSpace
variable {ι : Type*} [DecidableEq ι]
abbrev Space (ι : Type*) := ℓ²(ι, ℂ)

def site (i : ι) : Space ι := lp.single 2 i 1

@[simp] theorem atSite (i : ι) (x : Space ι) : ⟪site i,x⟫ = x i := by
  rw [site, lp.inner_single_left]
  change x i * conj (1 : ℂ) = x i
  simp

def K (x : Space ι) : Space ι :=
  ⟨fun i => conj (x i), (lp.memℓp x).mono' fun _ => (Complex.norm_conj _).le⟩
omit [DecidableEq ι] in
@[simp] theorem K_apply (x : Space ι) (i : ι) : K x i = conj (x i) := rfl
@[simp] theorem K_site (i : ι) : K (site i) = site i := by
  apply lp.ext; funext j
  by_cases h : j = i
  · subst j; simp [site]
  · simp [site,lp.single_apply_ne _ _ _ h]

theorem siteDense : Dense (↑(Submodule.span ℂ (range (@site ι _))) : Set (Space ι)) := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by simp) x)
  filter_upwards with s
  apply Submodule.sum_mem
  intro i _
  have eq : lp.single 2 i (x i) = x i • site i := by
    apply lp.ext; funext j
    by_cases h : j = i
    · subst j; simp [site]
    · simp [site,lp.single_apply_ne _ _ _ h]
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))

def dom (q : ι → ℝ) : Set (Space ι) := {x | ∃ y : Space ι, ∀ i, y i = (q i : ℂ) * x i}
def diag (q : ι → ℝ) (x : Space ι) : Space ι := by
  classical
  exact if h : x ∈ dom q then Classical.choose h else 0

omit [DecidableEq ι] in
theorem diag_apply {q : ι → ℝ} {x : Space ι} (h : x ∈ dom q) (i : ι) :
    diag q x i = (q i : ℂ) * x i := by
  rw [diag,dite_eq_left h]; exact Classical.choose_spec h i

theorem siteDom (q : ι → ℝ) (i : ι) : site i ∈ dom q := by
  refine ⟨(q i : ℂ) • site i,fun j => ?_⟩
  by_cases h : j = i
  · subst j; rfl
  · simp [site,lp.single_apply_ne _ _ _ h]

theorem domDense (q : ι → ℝ) : Dense (dom q) := by
  apply siteDense.mono
  intro x hx
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact siteDom q i
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b,by simp [ha,hb,mul_add]⟩
  | smul a x hx ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨a • b,by intro i; simp [hb,mul_left_comm]⟩

omit [DecidableEq ι] in
theorem diagSymm (q : ι → ℝ) (x : Space ι) (hx : x ∈ dom q)
    (y : Space ι) (hy : y ∈ dom q) : ⟪diag q x,y⟫ = ⟪x,diag q y⟫ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr; intro i
  rw [diag_apply hx,diag_apply hy]
  change y i * conj ((q i : ℂ) * x i) = (q i : ℂ) * y i * conj (x i)
  rw [map_mul,Complex.conj_ofReal]; ring

def potential (c : ℝ) (ω : ι → ℝ) (i : ι) : ℝ := c * ω i
def ham (L : Space ι →L[ℂ] Space ι) (c : ℝ) (ω : ι → ℝ) (x : Space ι) :=
  L x + diag (potential c ω) x

theorem changeDiag {i : ι} {q r : ι → ℝ} (same : ∀ j, j ≠ i → r j = q j)
    {x : Space ι} (hx : x ∈ dom q) :
    x ∈ dom r ∧ diag r x = diag q x + (((r i - q i : ℝ) : ℂ) * x i) • site i := by
  have h : ∀ j, (diag q x + (((r i - q i : ℝ) : ℂ) * x i) • site i) j = (r j : ℂ) * x j := by
    intro j
    by_cases hj : j = i
    · subst j; simp [site,diag_apply hx]; ring
    · simp [same j hj,diag_apply hx,site,lp.single_apply_ne _ _ _ hj]
  have hr : x ∈ dom r := ⟨_, h⟩
  exact ⟨hr, lp.ext (funext fun j => (diag_apply hr j).trans (h j).symm)⟩

theorem changeHam (L : Space ι →L[ℂ] Space ι) {c : ℝ} (hc : c ≠ 0)
    (i : ι) (ω η : ι → ℝ) (h : diffSite i ω η) :
    Perturbs (fun w => dom (potential c w)) (ham L c) site i ω η := by
  have hs : ∀ j, j ≠ i → potential c η j = potential c ω j :=
    fun j hj => congrArg (c * ·) (h.2 j hj)
  refine ⟨Set.Subset.antisymm (fun x hx => (changeDiag (fun j hj => (hs j hj).symm) hx).1)
    (fun x hx => (changeDiag hs hx).1),potential c η i - potential c ω i,?_,?_⟩
  · exact sub_ne_zero.mpr (mul_right_injective₀ hc |>.ne h.1)
  · intro x hx
    rw [ham,ham,(changeDiag hs hx).2,atSite,add_assoc]

theorem modelEliminate [Countable ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (nd : ∀ x, μ ≠ dirac x) {c : ℝ} (hc : c ≠ 0)
    {L : Space ι →L[ℂ] Space ι} (sym : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫)
    {F : (ι → ℝ) → Flow (Space ι) K} {A : ∀ ω, Velocity (F ω)}
    {R : ℝ → Space ι → Space ι} {p m : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hm : Tendsto m atTop atBot)
    (good : ∀ᵐ ω ∂infinitePi (fun _ : ι => μ),
      Solves (F ω) (dom (potential c ω)) (ham L c ω) ∧
      Seen (A ω) R p ∧ Seen (A ω) R m) :
    ∀ᵐ ω ∂infinitePi (fun _ : ι => μ), (A ω).V = 0 := by
  apply iidEliminate nd siteDense K_site (changeHam L hc) hp hm (R := R)
  filter_upwards [good] with ω h
  refine ⟨domDense _,h.1,?_,h.2⟩
  intro x hx y hy
  rw [ham,ham,inner_add_left,inner_add_right,sym,diagSymm _ x hx y hy]
#print axioms modelEliminate
end Ballistic
