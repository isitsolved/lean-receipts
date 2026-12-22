module
public import Localisation_I_Blocks_v001
/-!
# Joining the trace estimate to the common limit and zero current
-/
@[expose] public section
noncomputable section
namespace Ballistic
open MeasureTheory Filter Set Ballistic.Dual
open scoped Topology ComplexInnerProductSpace
variable {ι Ω E : Type*}
abbrev Op (ι : Type*) := Space ι →L[ℂ] Space ι
variable {X : ι → ℝ} {F : Flow (Space ι) K} {V : Op ι} {C : ℝ → Op ι} {L : ℝ}

theorem PositionIdentity.displacement (p : PositionIdentity X F C)
    {x : Space ι} (hx : x ∈ dom X) (t : ℝ) :
    t • C t x = F.U (-t) (diag X (F.U t x)) - diag X x := by
  by_cases ht : t = 0
  · subst t; simp [F.init]
  have e := congrArg (fun y => t • y) (p.eq x hx t ht)
  dsimp only [pull,scaled] at e
  rw [ContinuousLinearMap.map_smul_of_tower,smul_inv_smul₀ ht,smul_add,
    smul_inv_smul₀ ht] at e
  rw [e,add_sub_cancel_left]

theorem PositionIdentity.cocycle (p : PositionIdentity X F C) (g : GroupLaw F)
    {x : Space ι} (hx : x ∈ dom X) (t s : ℝ) :
    F.U s ((t+s) • C (t+s) x - s • C s x) = t • C t (F.U s x) := by
  rw [p.displacement hx,p.displacement hx,p.displacement (p.inv x hx s),sub_sub_sub_cancel_right,
    map_sub,g,g.cancel,g,show s + -(t+s) = -t by ring]

def residual (C : ℝ → Op ι) (V : Op ι) (x : Space ι) (t : ℝ) := t • ((C t - V) x)

theorem PositionIdentity.residualShift (p : PositionIdentity X F C) (g : GroupLaw F)
    (comm : ∀ t x, V (F.U t x) = F.U t (V x))
    {x : Space ι} (hx : x ∈ dom X) (t s : ℝ) :
    F.U s (residual C V x (t+s) - residual C V x s) = residual C V (F.U s x) t := by
  change F.U s ((t+s) • (C (t+s) x - V x) - s • (C s x - V x)) =
    t • (C t (F.U s x) - V (F.U s x))
  rw [smul_sub,smul_sub,sub_sub_sub_comm,map_sub,p.cocycle g hx,add_smul,
    add_sub_cancel_right,ContinuousLinearMap.map_smul_of_tower,smul_sub,comm]

variable [DecidableEq ι]

def err (F : Flow (Space ι) K) (C : ℝ → Op ι) (V : Op ι) (i : ι) (r t s : ℝ) :=
  ‖(C (r*t) - V) (F.U (r*s) (site i))‖

theorem PositionIdentity.increments (p : PositionIdentity X F C) (g : GroupLaw F)
    (comm : ∀ t x, V (F.U t x) = F.U t (V x))
    (bd : ∀ t, ‖C t - V‖ ≤ L) (i : ι) {r : ℝ} (hr : |r| = 1) :
    Increments L (fun t => residual C V (site i) (r*t)) (err F C V i r) := by
  refine ⟨by simp [residual],?_,?_⟩
  · intro t s _ _
    refine ⟨norm_nonneg _,?_⟩
    have h := (C (r*t) - V).le_of_opNorm_le (bd (r*t)) (F.U (r*s) (site i))
    rw [F.norm,site,lp.norm_single (by simp),norm_one,mul_one] at h
    exact h
  · intro t s ht _
    rw [mul_add,← F.norm (r*s),p.residualShift g comm (siteDom X i),residual,norm_smul,
      Real.norm_eq_abs,abs_mul,hr,abs_of_nonneg ht,one_mul]
    rfl

theorem strongOfBasis (bd : ∀ t, ‖C t - V‖ ≤ L)
    (h : ∀ i, Tendsto (fun t => (C t - V) (site i)) both (𝓝 0)) : Strong C V := by
  have hd : ∀ x ∈ Submodule.span ℂ (range (@site ι _)),
      Tendsto (fun t => (C t - V) x) both (𝓝 0) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
    | zero => simp
    | add x y _ _ ha hb => simpa only [map_add,zero_add] using ha.add hb
    | smul a x _ ha => simpa only [map_smul,smul_zero] using ha.const_smul a
  have hl := (norm_nonneg _).trans (bd 0)
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  refine extendZero (g := fun t u => (C t - V) u) siteDense hl ?_ hd x
  intro t u v
  rw [← map_sub]
  exact (C t - V).le_of_opNorm_le (bd t) _

variable [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → Flow (Space ι) K}
    {A : Ω → ℝ → Op ι} {W : Ω → Op ι}

def ColumnData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Measure Ω) (U : Ω → Flow (Space ι) K) (A : Ω → ℝ → Op ι) (W : Ω → Op ι) : Prop :=
  ∀ i (r : ℝ), |r| = 1 → ∃ T : EventTests P E, Nonempty
    (TraceData T (fun ω => err (U ω) (A ω) (W ω) i r))

def Motion (X : ι → ℝ) (F : Flow (Space ι) K) (C : ℝ → Op ι) (V : Op ι) (L : ℝ) : Prop :=
  PositionIdentity X F C ∧ GroupLaw F ∧
  (∀ t x, V (F.U t x) = F.U t (V x)) ∧ ∀ t, ‖C t - V‖ ≤ L

theorem ColumnData.signed (h : ColumnData E P U A W)
    (mot : ∀ᵐ ω ∂P, Motion X (U ω) (A ω) (W ω) L)
    (i : ι) {r : ℝ} (hr : |r| = 1) :
    ∀ᵐ ω ∂P, Tendsto (fun t => (A ω (r*t) - W ω) (site i)) atTop (𝓝 0) := by
  obtain ⟨T,⟨z⟩⟩ := h i r hr
  have inc : ∀ᵐ ω ∂P, Increments L (fun t => residual (A ω) (W ω) (site i) (r*t))
      (err (U ω) (A ω) (W ω) i r) :=
    mot.mono fun _ u => u.1.increments u.2.1 u.2.2.1 u.2.2.2 i hr
  filter_upwards [z.converges inc (fun _ _ => norm_nonneg _)] with ω hω
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [err,mul_zero,Flow.init] using hω

theorem ColumnData.strong [Countable ι] (h : ColumnData E P U A W)
    (mot : ∀ᵐ ω ∂P, Motion X (U ω) (A ω) (W ω) L) :
    ∀ᵐ ω ∂P, Strong (A ω) (W ω) := by
  have pos := ae_all_iff.mpr fun i => h.signed mot i (r := 1) (by simp)
  have neg := ae_all_iff.mpr fun i => h.signed mot i (r := -1) (by simp)
  filter_upwards [pos,neg,mot] with ω hp hn hm
  apply strongOfBasis hm.2.2.2
  intro i
  apply Tendsto.sup
  · simpa only [one_mul] using hp i
  · simpa only [Function.comp_def,neg_mul,one_mul,neg_neg] using
      (hn i).comp tendsto_neg_atBot_atTop

/-- General conditional result. W is the bounded invariant representative
provided by the trace limit. No samplewise limit occurs in the premises. -/
theorem fromTrace [Countable ι] {D : Ω → Set (Space ι)} {H : Ω → Space ι → Space ι}
    (partners : Partners P (Perturbs D H site))
    (data : ColumnData E P U A W)
    (good : ∀ᵐ ω ∂P, Dense (D ω) ∧ Solves (U ω) (D ω) (H ω) ∧
      (∀ x ∈ D ω, ∀ y ∈ D ω, ⟪H ω x,y⟫ = ⟪x,H ω y⟫) ∧
      PositionIdentity X (U ω) (A ω) ∧
      (∀ t x, W ω ((U ω).U t x) = (U ω).U t (W ω x)) ∧
      ∀ t, ‖A ω t - W ω‖ ≤ L) :
    ∀ᵐ ω ∂P, W ω = 0 ∧ Strong (A ω) 0 ∧ ZeroTransport X (U ω) := by
  have conv := data.strong (X := X) (L := L) (good.mono fun ω h =>
    ⟨h.2.2.2.1,h.2.1.groupLaw h.1 h.2.2.1,h.2.2.2.2⟩)
  have reg : ∀ᵐ ω ∂P, Regular (D ω) (H ω) X (U ω) := by
    filter_upwards [good,conv] with ω h c
    exact ⟨h.1,h.2.1,h.2.2.1,W ω,h.2.2.2.1.limits c⟩
  filter_upwards [zeroWithPartners partners reg,good,conv] with ω z g c
  have e := z.1 _ (g.2.2.2.1.limits c)
  exact ⟨e,e ▸ c,z⟩

theorem traceIID [Countable ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    {B : Op ι} (nd : ∀ x, μ ≠ Measure.dirac x) (hc : c ≠ 0)
    (sym : ∀ x y, ⟪B x,y⟫ = ⟪x,B y⟫)
    {U : (ι → ℝ) → Flow (Space ι) K} {A : (ι → ℝ) → ℝ → Op ι} {W : (ι → ℝ) → Op ι}
    (data : ColumnData E (Measure.infinitePi (fun _ : ι => μ)) U A W)
    (good : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ι => μ),
      Solves (U ω) (dom (potential c ω)) (ham B c ω) ∧
      PositionIdentity X (U ω) (A ω) ∧
      (∀ t x, W ω ((U ω).U t x) = (U ω).U t (W ω x)) ∧
      ∀ t, ‖A ω t - W ω‖ ≤ L) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ι => μ),
      W ω = 0 ∧ Strong (A ω) 0 ∧ ZeroTransport X (U ω) := by
  apply fromTrace (D := fun ω => dom (potential c ω)) (H := ham B c) (L := L) _ data
  · filter_upwards [good] with ω h
    refine ⟨domDense _,h.1,?_,h.2⟩
    intro x hx y hy
    rw [ham,ham,inner_add_left,inner_add_right,sym,diagSymm _ x hx y hy]
  · intro i g h
    filter_upwards [iidPartners μ nd i g h] with ω hω
    obtain ⟨η,hη,hchange⟩ := hω
    exact ⟨η,hη,changeHam B hc _ _ _ hchange⟩

#print axioms ColumnData.strong
#print axioms fromTrace
#print axioms traceIID
end Ballistic
