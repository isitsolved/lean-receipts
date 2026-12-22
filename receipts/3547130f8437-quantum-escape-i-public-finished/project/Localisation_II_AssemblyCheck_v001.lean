import Localisation_II_Target_v001
import Localisation_II_ContinuumCheck_v001
open MeasureTheory Filter Set
open scoped Topology Real ENNReal ComplexConjugate InnerProductSpace LinearPMap
noncomputable section
namespace AssemblyII
open TargetII LocalisationII

/- The scalar-measure specification fixes the sign and requires uniqueness
among all finite positive measures. No independence or density is implicit. -/
theorem scalar_unique {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → E →L[ℂ] E} {z : E} {μ ν : Measure ℝ}
    (h : Scalar U z μ) (k : Scalar U z ν) : μ = ν := by
  have := h.1
  have := k.1
  apply Measure.ext_of_charFun
  funext t
  have e := (h.2 (-t)).symm.trans (k.2 (-t))
  simpa [charFun_apply_real,mul_comm] using e

theorem away : ∀ᶠ t : ℝ in late, 1 ≤ |t| := by
  rw [late,← cocompact_eq_atBot_atTop]
  exact Scatter.Line.large_time

theorem square_pos {t : ℝ} (ht : 1 ≤ |t|) : 0 < t^2 := by
  rw [← sq_abs]
  exact sq_pos_of_pos (zero_lt_one.trans_le ht)

/-- Extended moments stay extended in the lower estimate. -/
theorem positive_liminf {m : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ t in late, ENNReal.ofReal (c * t^2) ≤ m t) :
    0 < liminf (fun t => m t / ENNReal.ofReal (t^2)) late := by
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc) (le_liminf_of_le (h := ?_))
  filter_upwards [hm,away] with t h ht
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (square_pos ht)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rwa [← ENNReal.ofReal_mul hc.le]

theorem finite_bound {m : ℝ → ℝ≥0∞} {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ᶠ t in late, m t ≤ ENNReal.ofReal (C * t^2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in late, m t / ENNReal.ofReal (t^2) ≤ ENNReal.ofReal B := by
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hm,away] with t h ht
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (square_pos ht)).ne'
    ENNReal.ofReal_ne_top).mpr
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C+1)]
  exact h.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))

section ChainPart
open LocalisationII.Scatter

theorem chain_unique {W : ℤ → ℝ} {A B : Chain →L[ℂ] Chain}
    (ha : onChain W A) (hb : onChain W B) : A = B := by
  ext z : 1
  apply lp.ext
  funext j
  exact (ha.2 z j).trans (hb.2 z j).symm

/-- No input other than the hypotheses in the lattice statement. -/
theorem lattice_closed : TargetII.lattice := by
  intro W M hw
  have h : onChain W (Scatter.Line.H hw) :=
    ⟨Scatter.Line.self hw,Scatter.Line.action hw⟩
  refine ⟨⟨_,h,fun _ ha => chain_unique ha h⟩,?_⟩
  intro A ha
  rw [chain_unique ha h]
  let hs := Scatter.Line.self hw
  refine ⟨AC hs, AC_complete hs, ?_, ?_, ?_⟩
  · intro z
    have hz : Scalar (fun t : ℝ => NormedSpace.exp ((-Complex.I * (t:ℂ)) • Scatter.Line.H hw))
        z (endpointMeasure hs z) := by
      refine ⟨inferInstance,fun t => ?_⟩
      have e := corr hs z t
      rw [U_eq] at e
      exact e
    exact ⟨_,hz,fun _ hν => scalar_unique hν hz,mem_AC hs z⟩
  · intro a hac r hr
    exact Scatter.Line.Check.physical hw a (μ := endpointMeasure hs a)
      (fun f hf => vector_integral hs a f hf) ((mem_AC hs a).mp hac) hr.1 hr.2
  intro z _
  refine ⟨fun r hr => Scatter.Line.Check.mixed hw z hr.1 hr.2,?_⟩
  intro ha
  obtain ⟨v,c,hv,hc,he⟩ := Scatter.Line.ballistic_lower hw z ha
  rw [cocompact_eq_atBot_atTop] at he
  refine ⟨⟨v,hv,?_⟩,positive_liminf hc ?_,?_⟩
  · filter_upwards [he] with t ht
    have e := ht.1
    rw [Scatter.Line.exterior_sum,U_eq] at e
    exact e
  · filter_upwards [he] with t ht
    simpa only [U_eq,Scatter.Line.secondMoment] using ht.2
  intro hz _
  refine finite_bound (sq_nonneg (Real.sqrt (Scatter.Line.secondMoment z).toReal + 2*‖z‖)) ?_
  filter_upwards [away] with t ht
  simpa only [U_eq,Scatter.Line.secondMoment] using Scatter.Line.ballistic_upper hw z hz ht

end ChainPart

/- The assembly uses two hypotheses. Both are closed
propositions. Neither contains any transport conclusion. -/
open LocalisationII.Orbit
open LocalisationII.Separation hiding Line

def ScalarExistence : Prop :=
  ∀ (W : ℝ → ℝ) (M : ℝ) (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (z : Line),
    ∃ μ : Measure ℝ, Scalar (evolution hm hw) z μ

def DerivativeIdentification : Prop :=
  ∀ z p : Line, WeakD z p ↔
    ∃ a : ℂ, First (pos z) (pos p) a ∧ First (neg z) (-(neg p)) a

section Domains
variable {W : ℝ → ℝ} {M : ℝ} {x p q y : Space} {a b : ℂ}

/-- Both the derivative and the value trace change sign under negation. -/
theorem first_neg (h : First x p a) : First (-x) (-p) (-a) := by
  obtain ⟨u,hx,h0,hr,hd⟩ := h
  refine ⟨-u,?_,congrArg Neg.neg h0,fun r h => (hr r h).neg,?_⟩
  · filter_upwards [hx,Lp.coeFn_neg x] with t h h'
    rw [h',Pi.neg_apply,Pi.neg_apply,h]
  filter_upwards [hd,Lp.coeFn_neg p] with t h h'
  rw [h',Pi.neg_apply]
  exact h.neg

/-- Split a second-order profile into two first-order requirements. -/
theorem side_iff (hq : ∀ᵐ t ∂dx, q t = (W t:ℂ)*x t - y t) :
    Profile W x y a b ↔ ∃ v, First x v a ∧ First v q b := by
  constructor
  · rintro ⟨u,v,hx,ha,hb,hv,h1,h2,h3,h4⟩
    have e := hv.coeFn_toLp
    refine ⟨hv.toLp v,⟨u,hx,ha,h1,?_⟩,v,e.symm,hb,h2,?_⟩
    · filter_upwards [e,h3] with t ht ht'
      rwa [ht]
    filter_upwards [hq,hx,h4] with t ht hxt hdt
    rwa [ht,← hxt]
  rintro ⟨v,⟨u,hx,ha,h1,h3⟩,⟨w,hv,hb,h2,h4⟩⟩
  refine ⟨u,w,hx,ha,hb,(Lp.memLp v).ae_eq hv.symm,h1,h2,?_,?_⟩
  · filter_upwards [hv,h3] with t ht ht'
    rwa [ht]
  filter_upwards [hq,hx,h4] with t ht hxt hdt
  rwa [hxt,← ht]

end Domains

section Glue
variable {W : ℝ → ℝ} {M : ℝ} {z y q : Line}

theorem product_exists (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (z : Line) :
    ∃ u : Line, ∀ᵐ x : ℝ ∂volume, u x = (W x:ℂ) * z x := by
  have hb : ∀ᵐ x : ℝ ∂volume, ‖(Complex.ofReal ∘ W) x‖ ≤ M :=
    Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hw x
  exact ⟨_,Orbit.mult_ae (Complex.continuous_ofReal.measurable.comp hm) hb z⟩

theorem all_actions (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) :
    H2 z ↔ ∃ y, Action W z y := by
  constructor
  · rintro ⟨p,q,hp,hq⟩
    obtain ⟨u,hu⟩ := product_exists hm hw z
    refine ⟨u-q,p,q,hp,hq,?_⟩
    filter_upwards [hu,Lp.coeFn_sub u q] with x h he
    rw [he,Pi.sub_apply,h]
  rintro ⟨_,p,q,hp,hq,_⟩
  exact ⟨p,q,hp,hq⟩

theorem two_sides (d : DerivativeIdentification)
    (hq : ∀ᵐ x : ℝ ∂volume, q x = (W x:ℂ) * z x - y x) :
    Matched W z y ↔ ∃ p, WeakD z p ∧ WeakD p q := by
  have hr : ∀ᵐ t ∂dx, pos q t = (W t:ℂ) * pos z t - pos y t := by
    filter_upwards [pos_ae q,pos_ae z,pos_ae y,ae_restrict_of_ae (s := Ici 0) hq]
      with t h1 h2 h3 h4
    rw [h1,h2,h3,h4]
  have hl : ∀ᵐ t ∂dx, neg q t = (W (-t):ℂ) * neg z t - neg y t := by
    filter_upwards [neg_ae q,neg_ae z,neg_ae y,
      ae_restrict_of_ae (s := Ici 0) (neg_ae_pull hq)] with t h1 h2 h3 h4
    rw [h1,h2,h3,h4]
  constructor
  · rintro ⟨a,b,hR,hL⟩
    obtain ⟨r,hr₀,hr₁⟩ := (side_iff hr).mp hR
    obtain ⟨l,hl₀,hl₁⟩ := (side_iff (W := fun t => W (-t)) hl).mp hL
    refine ⟨joinSides r (-l),(d _ _).mpr ⟨a,?_,?_⟩,(d _ _).mpr ⟨b,?_,?_⟩⟩
    · rwa [join_pos]
    · rwa [join_neg,neg_neg]
    · rwa [join_pos]
    · rw [join_neg]
      simpa only [neg_neg] using first_neg hl₁
  rintro ⟨p,hp,hp'⟩
  obtain ⟨a,hr₀,hl₀⟩ := (d _ _).mp hp
  obtain ⟨b,hr₁,hl₁⟩ := (d _ _).mp hp'
  refine ⟨a,b,(side_iff hr).mpr ⟨_,hr₀,hr₁⟩,
    (side_iff (W := fun t => W (-t)) hl).mpr ⟨_,hl₀,?_⟩⟩
  simpa only [neg_neg] using first_neg hl₁

theorem graph_iff (d : DerivativeIdentification)
    (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) :
    Matched W z y ↔ Action W z y := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := product_exists hm hw z
    have hq : ∀ᵐ x : ℝ ∂volume, (u-y) x = (W x:ℂ) * z x - y x := by
      filter_upwards [hu,Lp.coeFn_sub u y] with t h1 h2
      rw [h2,Pi.sub_apply,h1]
    obtain ⟨p,h₁,h₂⟩ := (two_sides d hq).mp h
    refine ⟨p,u-y,h₁,h₂,?_⟩
    filter_upwards [hq] with x hx
    rw [hx,sub_sub_cancel]
  rintro ⟨p,q,hp,hq,he⟩
  have h' : ∀ᵐ x : ℝ ∂volume, q x = (W x:ℂ) * z x - y x := by
    filter_upwards [he] with x hx
    rw [hx,sub_sub_cancel]
  exact (two_sides d h').mpr ⟨p,hp,hq⟩

end Glue

theorem form_iff (d : DerivativeIdentification) (z : Line) :
    H1 z ↔ ∃ p q, FormData z p q := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨pos p,-(neg p),(d z p).mp hp⟩
  rintro ⟨p,q,a,h₁,h₂⟩
  refine ⟨joinSides p (-q),(d _ _).mpr ⟨a,?_,?_⟩⟩
  · rwa [join_pos]
  · rwa [join_neg,neg_neg]

theorem realization_iff (d : DerivativeIdentification)
    {W : ℝ → ℝ} {M : ℝ} (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (U : ℝ → Line →L[ℂ] Line) : onLine W U ↔ Physical W U := by
  constructor
  · rintro ⟨A,ha,_,hg,h₀,h₁,h₂,h₃,h₄⟩
    exact ⟨A,ha,fun z y => (graph_iff d hm hw).trans (hg z y),⟨h₀,h₁,h₂,h₃⟩,h₄⟩
  rintro ⟨A,ha,hg,hd,hgen⟩
  have ht : ExactGraph (Action W) A :=
    fun z y => (graph_iff d hm hw).symm.trans (hg z y)
  refine ⟨A,ha,?_,ht,hd.start,hd.add,hd.isom,hd.cont,hgen⟩
  intro z
  rw [all_actions hm hw]
  constructor
  · intro hz
    exact ⟨A ⟨z,hz⟩,(ht _ _).mpr ⟨⟨z,hz⟩,rfl,rfl⟩⟩
  rintro ⟨y,hy⟩
  obtain ⟨u,hu,_⟩ := (ht z y).mp hy
  exact hu ▸ u.property

theorem scalar_subspace (s : ScalarExistence)
    {W : ℝ → ℝ} {M : ℝ} (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) :
    Spectral (evolution hm hw) (spaceAC (evolution hm hw)) := by
  obtain ⟨_,_,_,hu,_⟩ := evolution_spec hm hw
  intro z
  obtain ⟨μ,hμ⟩ := s W M hm hw z
  have := hμ.1
  exact ⟨μ,hμ,fun _ hν => scalar_unique hν hμ,in_spaceAC hu (μ := μ) hμ.2⟩

/-- No existence hypothesis for a nonzero absolutely continuous state. -/
theorem continuum_from (d : DerivativeIdentification) (s : ScalarExistence) :
    TargetII.continuum := by
  intro W M hm hw
  have hu := realization_iff d hm hw
  have hp := physical_exists hm hw
  have hv := evolution_spec hm hw
  refine ⟨⟨_,(hu _).mpr hv,fun _ h => hp.unique ((hu _).mp h) hv⟩,?_⟩
  intro U hU
  rw [hp.unique ((hu U).mp hU) hv]
  refine ⟨spaceAC (evolution hm hw), completeAC, scalar_subspace s hm hw, ?_, ?_⟩
  · intro a ha r hr
    have hlim := (intrinsic_escape hm hw ha hr.1 hr.2).pow 2
    simpa only [inside_sq,zero_pow (by decide : 2 ≠ 0)] using hlim
  intro z _
  refine ⟨fun r hr => intrinsic_mixed hm hw z hr.1 hr.2,?_⟩
  intro hα
  obtain ⟨v,c,hv',hc,he⟩ := intrinsic_lower hm hw (z := z) hα
  refine ⟨⟨v,hv',he.mono fun _ h => h.1⟩,
    positive_liminf hc (he.mono fun _ h => h.2),?_⟩
  intro hx hz
  obtain ⟨p,q,hf⟩ := (form_iff d z).mp hz
  obtain ⟨_,_,_,_,hb⟩ := intrinsic_ratio hm hw hα hf hx
  let C := (√(second z).toReal + 2 * √(energyX W M z p q))^2
  have hc' : 0 ≤ C := sq_nonneg _
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hb,away] with t ht ht'
  have hr := ENNReal.ofReal_le_ofReal
    (ht.2.2.2.trans (show C ≤ C+1 by linarith))
  rw [ENNReal.ofReal_div_of_pos (square_pos ht'),ENNReal.ofReal_toReal ht.2.1] at hr
  exact hr

/-- Conditional assembly only. The target itself has no premises. -/
theorem assemble (d : DerivativeIdentification) (s : ScalarExistence) :
    TargetII.TheoremII := ⟨lattice_closed,continuum_from d s⟩

end AssemblyII

#print axioms AssemblyII.scalar_unique
#print axioms AssemblyII.positive_liminf
#print axioms AssemblyII.finite_bound
#print axioms AssemblyII.chain_unique
#print axioms AssemblyII.lattice_closed
#print axioms AssemblyII.side_iff
#print axioms AssemblyII.all_actions
#print axioms AssemblyII.two_sides
#print axioms AssemblyII.graph_iff
#print axioms AssemblyII.form_iff
#print axioms AssemblyII.realization_iff
#print axioms AssemblyII.scalar_subspace
#print axioms AssemblyII.continuum_from
#print axioms AssemblyII.assemble
