import M0Open104

/-!
# M0: all old equations on a single open real branch; nearby injective realization
Private draft. Equality on the patch is proved by generic lifts and continuity.
-/

open Filter
open scoped Topology

noncomputable section
namespace Erdos104M0.RealLift

variable {ι A : Type} [Fintype ι] {K E : Type*} [Field K] [Field E]
    [Algebra K E] [Algebra (Params ι) K] [IsFractionRing (Params ι) K]
    {b : PowerBasis K E} {a : A → E}

def chart (c : ∀ i, Coordinate (Params ι) b (a i)) (ψ : (ι → ℝ) → ℝ)
    (t : ι → ℝ) (i : A) : ℝ := readAt (c i) (t, ψ t)

omit [IsFractionRing (Params ι) K] in
theorem analytic_chart (c : ∀ i, Coordinate (Params ι) b (a i)) {ψ : (ι → ℝ) → ℝ}
    {t : ι → ℝ} (hψ : AnalyticAt ℝ ψ t) (i : A) (hd : value t (c i).den ≠ 0) :
    AnalyticAt ℝ (fun x => chart c ψ x i) t := by
  have hn := (analytic_run (c i).num (t, ψ t)).comp₂
    (f := fun x => x) analyticAt_id hψ
  exact hn.div (analytic_value (c i).den t) hd

/-- The chart simultaneously records an old physical sample, an open sign
gate, the primitive root equation, and exact generic embeddings on that patch. -/
structure Sheet (c : ∀ i, Coordinate (Params ι) b (a i))
    (old : A → ℝ) (gate : Set (A → ℝ)) where
  base : ι → ℝ
  ψ : (ι → ℝ) → ℝ
  patch : Set (ι → ℝ)
  op : IsOpen patch
  mem : base ∈ patch
  origin : chart c ψ base = old
  regular : ∀ t ∈ patch, AnalyticAt ℝ ψ t ∧
    run (primitive (Params ι) b).num (t, ψ t) = 0 ∧
    run (primitive (Params ι) b).num.derivative (t, ψ t) ≠ 0 ∧
    (∀ i, value t (c i).den ≠ 0) ∧ chart c ψ t ∈ gate

variable {c : ∀ i, Coordinate (Params ι) b (a i)} {old : A → ℝ} {gate : Set (A → ℝ)}

theorem Sheet.cont (s : Sheet c old gate) {t : ι → ℝ} (ht : t ∈ s.patch) :
    ContinuousAt (chart c s.ψ) t := by
  obtain ⟨han, _, _, hd, _⟩ := s.regular t ht
  exact continuousAt_pi.mpr fun i => (analytic_chart c han i (hd i)).continuousAt

theorem Sheet.lift (s : Sheet c old gate) {t : ι → ℝ} (ht : t ∈ s.patch)
    (hi : AlgebraicIndependent ℚ t) :
    ∃ e : E →+* ℝ, e.comp (ground (Params ι) K E) = value t ∧
      e b.gen = s.ψ t ∧ chart c s.ψ t = e ∘ a := by
  obtain ⟨e, hg, hu⟩ := extend b (value t) hi (s.ψ t) (s.regular t ht).2.1
  exact ⟨e, hg, hu, funext fun i => (c i).read e _ _ hg hu⟩

/-- A replacement can be found in every smaller neighborhood of the old base. -/
theorem Sheet.nearby (s : Sheet c old gate) {V : Set (ι → ℝ)} (hv : V ∈ 𝓝 s.base) :
    ∃ t ∈ s.patch ∩ V, AlgebraicIndependent ℚ t ∧
      ∃ e : E →+* ℝ, e.comp (ground (Params ι) K E) = value t ∧
        e b.gen = s.ψ t ∧ chart c s.ψ t = e ∘ a := by
  obtain ⟨t, ht, hp, hV⟩ :=
    (rational_dense (ι := ι)).inter_nhds_nonempty (inter_mem (s.op.mem_nhds s.mem) hv)
  exact ⟨t, ⟨hp, hV⟩, ht, s.lift hp ht⟩

/-- No per-equation polynomial division: every continuous identity respected
by all embeddings holds at every point of this patch, even at the old base. -/
theorem Sheet.closed (s : Sheet c old gate) {C : Set (A → ℝ)}
    (hc : IsClosed C) (hh : ∀ e : E →+* ℝ, e ∘ a ∈ C)
    {t : ι → ℝ} (ht : t ∈ s.patch) : chart c s.ψ t ∈ C := by
  by_contra h
  have hn : (chart c s.ψ) ⁻¹' Cᶜ ∈ 𝓝 t :=
    (s.cont ht).preimage_mem_nhds (hc.isOpen_compl.mem_nhds h)
  obtain ⟨x, hi, hp, hbad⟩ :=
    (rational_dense (ι := ι)).inter_nhds_nonempty (inter_mem (s.op.mem_nhds ht) hn)
  obtain ⟨e, _, _, hx⟩ := s.lift hp hi
  change chart c s.ψ x ∉ C at hbad
  apply hbad
  rw [hx]
  exact hh e

/-- In particular a rational algebraic equality is an identity on the patch. -/
theorem Sheet.identity [Fintype A] [CharZero E] (s : Sheet c old gate) (p : Params A)
    (hp : MvPolynomial.aeval a p = 0) {t : ι → ℝ} (ht : t ∈ s.patch) :
    MvPolynomial.aeval (chart c s.ψ t) p = 0 := by
  have hc : IsClosed {x : A → ℝ | MvPolynomial.aeval x p = 0} :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun x =>
      (analytic_value p x).continuousAt) continuous_const
  refine s.closed hc ?_ ht
  intro e
  have he := congrArg e hp
  rw [MvPolynomial.map_aeval, map_zero,
    show e.comp (algebraMap ℚ E) = algebraMap ℚ ℝ from Subsingleton.elim _ _] at he
  exact he

theorem makeSheet [Fintype A] (z : Box ι)
    (h : run (primitive (Params ι) b).num z = 0)
    (hs : run (primitive (Params ι) b).num.derivative z ≠ 0)
    (hc : ∀ i, value z.1 (c i).den ≠ 0 ∧ readAt (c i) z = old i)
    (ho : IsOpen gate) (hg : old ∈ gate) : Nonempty (Sheet c old gate) := by
  let P := (primitive (Params ι) b).num
  obtain ⟨ψ, hb, ha, he⟩ := real_root P z h hs
  have hor : chart c ψ z.1 = old := by
    funext i
    change readAt (c i) (z.1, ψ z.1) = old i
    rw [hb, Prod.eta]
    exact (hc i).2
  have hcon : ContinuousAt (chart c ψ) z.1 :=
    continuousAt_pi.mpr fun i => (analytic_chart c ha i (hc i).1).continuousAt
  have hg' : ∀ᶠ t in 𝓝 z.1, chart c ψ t ∈ gate :=
    hcon.preimage_mem_nhds (ho.mem_nhds (by rw [hor]; exact hg))
  have hde : ∀ᶠ t in 𝓝 z.1, ∀ i, value t (c i).den ≠ 0 :=
    Filter.eventually_all.mpr fun i =>
      (analytic_value (c i).den z.1).continuousAt.eventually_ne (hc i).1
  have ha' : AnalyticAt ℝ (fun t => run P.derivative (t, ψ t)) z.1 :=
    (analytic_run P.derivative (z.1, ψ z.1)).comp₂
      (f := fun x => x) analyticAt_id ha
  have hs' := ha'.continuousAt.eventually_ne
    (show run P.derivative (z.1, ψ z.1) ≠ 0 by rw [hb, Prod.eta]; exact hs)
  have hall := ha.eventually_analyticAt.and (he.and (hs'.and (hde.and hg')))
  obtain ⟨U, hsub, op, hm⟩ := mem_nhds_iff.mp hall
  exact ⟨⟨z.1, ψ, U, op, hm, hor, fun _ hu => hsub hu⟩⟩

/-- For a prescribed arbitrary open gate, all sufficiently good old indices in
that gate admit the same construction, not one new index per record. -/
theorem realize [Fintype A] {J : Type*} {L : Filter J} [Algebra.IsSeparable K E]
    (φ : E →+* Germ L ℝ) (f : J → A → ℝ)
    (hf : ∀ i, ((fun j => f j i) : Germ L ℝ) = φ (a i))
    (c : ∀ i, Coordinate (Params ι) b (a i)) :
    ∀ᶠ j in L, ∀ O : Set (A → ℝ), IsOpen O → f j ∈ O → Nonempty (Sheet c (f j) O) := by
  filter_upwards [samples b φ c f hf] with j hj
  obtain ⟨z, hz, hs, hc⟩ := hj
  intro O ho hg
  exact makeSheet z hz hs hc ho hg

end Erdos104M0.RealLift
