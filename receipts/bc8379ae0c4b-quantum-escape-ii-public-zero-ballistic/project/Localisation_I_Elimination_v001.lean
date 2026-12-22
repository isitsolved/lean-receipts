module
public import Localisation_I_Invariance_v001
/-!
# Zero velocity from the existence of a common limit

The common limit is existential and sample-dependent. There is no joint
measurability assumption on its choice. No uniform norm bound is needed here.
-/
@[expose] public section
noncomputable section
namespace Ballistic
open MeasureTheory Measure Filter Set
open scoped lp Topology ComplexConjugate ComplexInnerProductSpace
abbrev both : Filter ℝ := atTop ⊔ atBot
variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {X : ι → ℝ} {F G : Flow (Space ι) K}
    {V W : Space ι →L[ℂ] Space ι}

theorem siteZero {D : Set (Space ι)} {H J : Space ι → Space ι}
    (hd : Dense D) (hf : Solves F D H) (hg : Solves G D J)
    (sym : ∀ x ∈ D, ∀ y ∈ D, ⟪H x,y⟫ = ⟪x,H y⟫)
    (sym' : ∀ x ∈ D, ∀ y ∈ D, ⟪J x,y⟫ = ⟪x,J y⟫)
    {i : ι} {b : ℝ} (hb : b ≠ 0)
    (pert : ∀ x ∈ D, J x = H x + ((b : ℂ) * ⟪site i,x⟫) • site i)
    (a : Limits X F V) (d : Limits X G W) : V (site i) = 0 := by
  have f := hf.groupLaw hd sym
  have g := hg.groupLaw hd sym'
  let M := 2*(‖V‖+‖W‖+1)
  have hm : 0 < M := by unfold M; positivity
  have av : ‖(a.velocity f).V‖ ≤ M/2 := by
    change ‖V‖ ≤ M/2; unfold M; linarith [norm_nonneg W]
  have dw : ‖(d.velocity g).V‖ ≤ M/2 := by
    change ‖W‖ ≤ M/2; unfold M; linarith [norm_nonneg V]
  have hp : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn := tendsto_neg_atTop_atBot.comp hp
  exact (pairOnDomain hd hf hg sym pert (K_site i) hb (a.velocity f) (d.velocity g) hp hn
    ((a.tracks f a.pos).seen hm av hp) ((d.tracks g d.pos).seen hm dw hp)
    ((a.tracks f a.neg).seen hm av hn) ((d.tracks g d.neg).seen hm dw hn)).1

def Regular (D : Set (Space ι)) (H : Space ι → Space ι) (X : ι → ℝ)
    (F : Flow (Space ι) K) : Prop :=
  Dense D ∧ Solves F D H ∧ (∀ x ∈ D, ∀ y ∈ D, ⟪H x,y⟫ = ⟪x,H y⟫) ∧ ∃ V, Limits X F V

def ZeroTransport (X : ι → ℝ) (F : Flow (Space ι) K) : Prop :=
  (∀ V, Limits X F V → V = 0) ∧
  (∀ x ∈ dom X, Tendsto (fun t => ‖diag X (F.U t x)‖ / |t|) both (𝓝 0)) ∧
  ∀ x (v : ℝ), 0 < v → Tendsto (fun t => ‖tail X v t (F.U t x)‖^2) both (𝓝 0)

theorem zeroConsequences (g : GroupLaw F) (h : ∃ V, Limits X F V)
    (hz : ∀ V, Limits X F V → V = 0) : ZeroTransport X F := by
  obtain ⟨V,hv⟩ := h
  have hv0 := hz V hv
  subst V
  have ht : ∀ x ∈ dom X, Tendsto (fun t => pull X F t x) both (𝓝 0) :=
    fun x hx => (hv.pos x hx).sup (hv.neg x hx)
  refine ⟨hz,?_,?_⟩
  · intro x hx
    have hh := (ht x hx).norm
    simpa only [pull,F.norm,scaled,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_eq_div,
      norm_zero] using hh
  · intro x v hh
    have hw := (hv.tracks g ht).exterior hh (by change ‖(0 : Space ι →L[ℂ] Space ι)‖ ≤ _
                                                rw [norm_zero]; positivity) x
    simpa using (hw.norm.pow 2)

theorem zeroWithPartners [Countable ι] {P : Measure Ω}
    {D : Ω → Set (Space ι)} {H : Ω → Space ι → Space ι}
    {U : Ω → Flow (Space ι) K}
    (partners : Partners P (Perturbs D H site))
    (good : ∀ᵐ ω ∂P, Regular (D ω) (H ω) X (U ω)) :
    ∀ᵐ ω ∂P, ZeroTransport X (U ω) := by
  have all := ae_all_iff.mpr fun i => partners i _ good
  filter_upwards [good,all] with ω h hω
  apply zeroConsequences (h.2.1.groupLaw h.1 h.2.2.1) h.2.2.2
  intro V a
  apply ContinuousLinearMap.ext_on siteDense
  rintro _ ⟨i,rfl⟩
  obtain ⟨η,hη,dom,b,hb,pert⟩ := hω i
  rw [dom] at hη
  obtain ⟨W,d⟩ := hη.2.2.2
  exact siteZero h.1 h.2.1 hη.2.1 h.2.2.1 hη.2.2.1 hb pert a d

variable [Countable ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {c : ℝ} {L : Space ι →L[ℂ] Space ι} {U : (ι → ℝ) → Flow (Space ι) K}

theorem zeroIID (nd : ∀ x, μ ≠ dirac x) (hc : c ≠ 0)
    (sym : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫)
    (good : ∀ᵐ ω ∂infinitePi (fun _ : ι => μ),
      Solves (U ω) (dom (potential c ω)) (ham L c ω) ∧ ∃ V, Limits X (U ω) V) :
    ∀ᵐ ω ∂infinitePi (fun _ : ι => μ), ZeroTransport X (U ω) := by
  apply zeroWithPartners (D := fun ω => dom (potential c ω)) (H := ham L c)
  · intro i g h
    filter_upwards [iidPartners μ nd i g h] with ω hω
    obtain ⟨η,hη,hchange⟩ := hω
    exact ⟨η,hη,changeHam L hc _ _ _ hchange⟩
  · filter_upwards [good] with ω h
    refine ⟨domDense _,h.1,?_,h.2⟩
    intro x hx y hy
    rw [ham,ham,inner_add_left,inner_add_right,sym,diagSymm _ x hx y hy]

/-- The position identity, with C the averaged current. -/
structure PositionIdentity (X : ι → ℝ) (F : Flow (Space ι) K)
    (C : ℝ → Space ι →L[ℂ] Space ι) : Prop where
  inv : ∀ x ∈ dom X, ∀ t, F.U t x ∈ dom X
  eq : ∀ x ∈ dom X, ∀ t : ℝ, t ≠ 0 →
    pull X F t x = t⁻¹ • diag X x + C t x

def Strong (C : ℝ → Space ι →L[ℂ] Space ι) (V : Space ι →L[ℂ] Space ι) : Prop :=
  ∀ x, Tendsto (fun t => C t x) both (𝓝 (V x))

omit [Countable ι] [DecidableEq ι] in
theorem PositionIdentity.limits {C : ℝ → Space ι →L[ℂ] Space ι}
    (h : PositionIdentity X F C) (hc : Strong C V) : Limits X F V := by
  have hh : ∀ x ∈ dom X, Tendsto (fun t => pull X F t x) both (𝓝 (V x)) := by
    intro x hx
    have a := ((tendsto_inv_atTop_zero.sup tendsto_inv_atBot_zero).smul_const
      (diag X x)).add (hc x)
    rw [zero_smul,zero_add] at a
    apply a.congr'
    have hn : ∀ᶠ t in both, t ≠ 0 := eventually_sup.mpr
      ⟨(eventually_gt_atTop _).mono fun _ ht => ht.ne',
       (eventually_lt_atBot _).mono fun _ ht => ht.ne⟩
    exact hn.mono fun t ht => (h.eq x hx t ht).symm
  exact ⟨h.inv,fun x hx => (tendsto_sup.mp (hh x hx)).1,
    fun x hx => (tendsto_sup.mp (hh x hx)).2⟩

theorem currentIID (nd : ∀ x, μ ≠ dirac x) (hc : c ≠ 0)
    (sym : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫)
    {C : (ι → ℝ) → ℝ → Space ι →L[ℂ] Space ι}
    (good : ∀ᵐ ω ∂infinitePi (fun _ : ι => μ),
      Solves (U ω) (dom (potential c ω)) (ham L c ω) ∧
      PositionIdentity X (U ω) (C ω) ∧ ∃ V, Strong (C ω) V) :
    ∀ᵐ ω ∂infinitePi (fun _ : ι => μ), Strong (C ω) 0 ∧ ZeroTransport X (U ω) := by
  have hz := zeroIID (U := U) (X := X) nd hc sym (good.mono fun ω h =>
    ⟨h.1,h.2.2.imp fun _ hv => h.2.1.limits hv⟩)
  filter_upwards [hz,good] with ω z h
  obtain ⟨V,hv⟩ := h.2.2
  exact ⟨z.1 V (h.2.1.limits hv) ▸ hv,z⟩

#print axioms zeroWithPartners
#print axioms currentIID
end Ballistic
