import PlanarTreewidth.Part10

/-!
# Names, pins and interface changes
-/

set_option linter.unusedSectionVars false

-- Planar.SweepUniformGroup
section
/-!
# Group bounds in the recursive marked search

The ordinary graph and the original family of masks stay unchanged as
the interval and the signed order vary. These results specialize the
global minimum and the two packing bounds to a capped branch.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] [Fintype α]
  {es : Edges α} {ds : Charges α} {fs : List (Finset α)}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}
  {l : List α} {s : Bool} {β : Refined} {p q r : List (Step α)} {e : Step α}

abbrev marked (es : Edges α) (ds : Charges α) (masks : Finset α → Prop)
    (c : ℤ) (A : Finset α) :=
  refined ds es (Permitted es ds masks c A)

abbrev chronology (es : Edges α) (ds : Charges α) (masks : Finset α → Prop)
    (c : ℤ) (A : Finset α) (l : List α) (s : Bool) :=
  make ds es (Permitted es ds masks c A) l s

abbrev unsigned (k : Signed) := (ofLex k).1

theorem Model.Stable.marked_minimal (hi : (marked es ds masks c A).Stable L N β)
    (hc : Connects es) (hl : ∀ a, a ∈ l) (hd : ∀ d ∈ ds, Spans es d.1)
    (hpin : ∃ a : α, a ∉ A) (hint : ∃ a : α, a ∈ L ∨ a ∉ N)
    (hp : (chronology es ds masks c A l s).Capped ((· < β) ∘ unsigned) L N T p q)
    (he : e ∈ p) : MinimalGroup es ds masks c A (e.2 \ e.1) := by
  have hh := Permitted.hereditary es ds masks c A
  have he' : e ∈ p ++ q := List.mem_append_left _ he
  obtain ⟨_,hxy,_,hper⟩ := hp.optimum.passage.mem he'
  have hsp := signed_group_spans hp.optimum he' hh hl hd
  apply MinimalGroup.of_permitted (sdiff_nonempty.mpr hxy.2) hsp hper
  intro U hb hu
  obtain ⟨a,ha⟩ := hpin
  exact hi.group_min hp.optimum hp.chain he (make_laws ds es hh l s)
    (refined_laws ds es hh) (refined_separates ds _ hc hint)
    (signed_refines (marked es ds masks c A) l s) (refined_symmetric ..).states
    (refined_movementLaw ..) (refined_separates ds _ hc ⟨a,.inr fun ha' => ha (hu.free ha')⟩)
    hb hu

theorem Model.Uniform.marked_minimal (hi : (marked es ds masks c Pᶜ).Uniform es fs K L N β)
    (hc : Connects es) (hl : ∀ a, a ∈ l) (hd : ∀ d ∈ ds, Spans es d.1)
    (hpin : P.Nonempty) (hfree : N \ L ⊆ Pᶜ)
    (hp : (chronology es ds masks c Pᶜ l s).Capped ((· < β) ∘ unsigned) L N T p q)
    (he : e ∈ p) : MinimalGroup es ds masks c Pᶜ (e.2 \ e.1) := by
  obtain ⟨a,ha⟩ := hpin
  have ha' : a ∉ Pᶜ := fun h => mem_compl.mp h ha
  have hint : a ∈ L ∨ a ∉ N := or_iff_not_imp_left.mpr
    (fun h hn => ha' (hfree (mem_sdiff.mpr ⟨hn,h⟩)))
  exact hi.stable.marked_minimal hc hl hd ⟨a,ha'⟩ ⟨a,hint⟩ hp he

theorem Model.Uniform.disallowed_le_three
    (hi : (marked es ds masks c A).Uniform es fs K L N β)
    (hfit : (marked es ds masks c A).Fits L N β X X)
    (w : α → ℕ) {t : Finset (Finset α)}
    (ht : ∀ D ∈ t, Component es D X ∧ D ⊆ A ∧ ¬ Permitted es ds masks c A D)
    (hm : 2 * mass w univ ≤ 3 * (K : ℤ))
    (hinit : ∀ D, Component es D X → D ⊆ A →
      5 * cutSize es D + 8 * mass w D < 8 * ((K : ℤ) + 1) → Direct ds masks c D) :
    t.card ≤ 3 :=
  small_free w K ht hm (hi.gap hfit).1 hinit

/-- All packing conclusions for one group, including multiplicity of
ordinary edges, with only the §5 geometric premises. -/
theorem MinimalGroup.weighted_pack {ι : Type*} {u : Finset ι} {f : ι → Finset α}
    (h : MinimalGroup es (weighted es fs (weight K fs.length)) masks
      (threshold (weight K fs.length) Λ) Pᶜ B)
    (hc : Connects es) (hf : ∀ F ∈ fs, Spans es F)
    (hr : RimBound es fs) (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3)
    (hj : Joining es (weighted es fs (weight K fs.length)) masks
      (threshold (weight K fs.length) Λ) K)
    {w : α → ℕ} (hs : SmallDirect es (weighted es fs (weight K fs.length)) masks
      (threshold (weight K fs.length) Λ) Λ w)
    (hfree : ∀ i ∈ u, f i ⊆ Pᶜ \ B) (hpair : (u : Set ι).PairwiseDisjoint f) :
    let ds := weighted es fs (weight K fs.length)
    let M := marked es ds masks (threshold (weight K fs.length) Λ) Pᶜ
    ∃ t ⊆ u, t.card ≤ 3 ∧ ∀ i ∈ u, i ∉ t → ∀ ⦃Y⦄, Y.Nonempty → Y ⊆ f i →
      M.price B < M.price (B ∪ Y) := by
  have ht := weight_dominates K fs.length
  have ho := weighted_low hr (show Λ < (weight K fs.length : ℤ) by omega)
  exact h.group_pack hc (weighted_spans hf _) ho
    (weighted_priority es (weight_priority ..)) (hj.attachment ho hK) hs hfree hpair

end Planar.Sweep
end

-- Planar.TreeSweep
section
/-!
# From name saturation to the hypotheses of the marked sweep

For fixed marks, the sweep's mask predicate consists of exactly their
upper masks. This module verifies the filling, exterior, joining,
attachment and light-small-mask hypotheses. It uses the actual lists of
weighted ordinary and star charges for a rotation of the input graph.
-/

open SimpleGraph

namespace Planar.Tree

namespace Incidence.Representatives

variable {V α : Type*} [DecidableEq α] {G : SimpleGraph V} {I : Incidence G α}

def weights (R : I.Representatives) (W : Finset V) (x : α) : ℕ := R.mass W {x}

lemma sweep_mass (R : I.Representatives) (W : Finset V) (X : Finset α) :
    Sweep.mass (R.weights W) X = (R.mass W X : ℤ) := by
  induction X using Finset.induction_on with
  | empty => simp [Sweep.mass]
  | @insert a X ha ih =>
    have hh := R.mass_add_sdiff W (Finset.subset_insert a X)
    have he : insert a X \ X = {a} := by
      ext b
      by_cases h : b = a
      · simp [h, ha]
      · simp [h]
    rw [he] at hh
    unfold Sweep.mass at *
    rw [Finset.sum_insert ha, ih, weights, ← hh, Nat.cast_add]

end Incidence.Representatives

namespace Medial

variable {V α N : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {X Y : Finset α} {R : I.Representatives} {W : Finset V}
    {es : Demand.Edges α} {ds : Demand.Charges α} {c q : ℤ}

/-- The two integer thresholds are the low-state cutoff inclusive and
the movement cutoff exclusive. -/
structure Pricing (M : Medial I) (K : ℕ) (es : Demand.Edges α)
    (ds : Demand.Charges α) (c q : ℤ) : Prop extends M.Realizes es where
  low : ∀ X, Demand.cost ds X X ≤ c ↔ M.Low K X
  movement : ∀ X Y, X ⊆ Y → (Demand.cost ds X Y < q ↔ M.Affordable K X Y)
  spans : ∀ d ∈ ds, Sweep.Spans es d.1
  priority : Sweep.Priority es ds

omit [DecidableEq V] in
lemma orderRule_of_realizes (hr : M.Realizes es)
    (hl : ∀ X, Demand.cost ds X X ≤ c ↔ M.Low K X) :
    Sweep.OrderRule es ds c (lowLimit K) := by
  intro X
  rw [hl, hr.size, Low]
  omega

lemma Pricing.orderRule (h : M.Pricing K es ds c q) : Sweep.OrderRule es ds c (lowLimit K) :=
  orderRule_of_realizes h.toRealizes h.low

section Plane

open OMA.S_b2_tcs_0771

variable {n : ℕ} {H : SimpleGraph (Fin n)} [Fintype H.Dart] [DecidableRel H.Adj]
    {σ : Equiv.Perm H.Dart}

theorem pricing_ofPlane (h : Rotation.Plane σ) (hn : ∀ x, ∃ y, H.Adj x y)
    (ho : Rotation.HasOther H) (K : ℕ) :
    let r := Sweep.Medial.rims h
    let t := Sweep.weight K n
    (ofPlane h hn).Pricing K r.edges (Sweep.weighted r.edges r.stars t)
      (Sweep.threshold t (lowLimit K)) (Sweep.threshold t ((K : ℤ) + 1)) := by
  let r := Sweep.Medial.rims h
  refine ⟨realizes_ofPlane h hn ho, ?_, ?_, r.charges_spanned _, ?_⟩
  · intro X
    have hlt : lowLimit K < Sweep.weight K n := by
      have := lowLimit_le K
      unfold Sweep.weight
      omega
    exact r.order_iff_low hlt X
  · intro X Y hxy
    have ha := Sweep.Medial.affordability h hn (fun _ => True) K hxy
    dsimp only at ha
    rw [Demand.refined_step_lt, Nat.mul_add, Nat.mul_one] at ha
    exact ha
  · apply Sweep.weighted_priority
    rw [Sweep.Medial.star_count]
    exact Sweep.weight_priority _ _

end Plane

namespace Names

variable {A : M.Names R K W N} {S : Finset N}

def masks (A : M.Names R K W N) (S : Finset N) (U : Finset α) : Prop :=
  ∃ n ∈ S, A.upper n = U

lemma direct_iff (hp : M.Pricing K es ds c q) :
    A.Direct S X ↔ Sweep.Direct ds (A.masks S) c X := by
  rw [Direct, Sweep.Direct, hp.low]
  constructor
  · rintro ⟨hl, n, hn, hu⟩
    exact ⟨hl, _, ⟨n, hn, rfl⟩, hu⟩
  · rintro ⟨hl, _, ⟨n, hn, rfl⟩, hu⟩
    exact ⟨hl, n, hn, hu⟩

namespace Context

lemma filling (ctx : A.Context S) (hp : M.Pricing K es ds c q) :
    Sweep.Filling es ds (A.masks S) c := by
  intro X Y hn hs hd hxy ht
  apply (direct_iff hp).mp
  refine ctx.closed.fill ctx.coherent ctx.large ctx.balanced ctx.consistent
    (hp.connected.mpr ⟨hn, hs⟩) ((direct_iff hp).mpr hd) hxy ?_
  intro E he
  exact (ht (hp.component.mp he)).imp_left (fun h => ⟨h.1, (direct_iff hp).mpr h.2⟩)

lemma exterior (ctx : A.Context S) (hp : M.Pricing K es ds c q) :
    Sweep.ExteriorRule es ds (A.masks S) c := by
  intro B hn hs hl D E hd he hu hv
  by_contra hne
  have hc := hp.connected.mpr ⟨hn, hs⟩
  exact hv ((direct_iff hp).mp (ctx.ready.other_direct ctx.coherent ctx.large ctx.balanced
    hc ((hp.low _).mp hl) (hp.component.mpr hd) (fun h => hu ((direct_iff hp).mp h))
    (hp.component.mpr he) (Ne.symm hne)))

lemma joining (ctx : A.Context S) (hp : M.Pricing K es ds c q) :
    Sweep.Joining es ds (A.masks S) c K := by
  intro X Y hx hy hdx hdy hdis ht hl hm
  rw [hp.mixed hdis] at hm
  apply (direct_iff hp).mp
  apply Pair.join _ ctx
  exact ⟨(direct_iff hp).mpr hdx, (direct_iff hp).mpr hdy, hdis, hp.touch.mpr ht,
    hp.connected.mpr ⟨ht.nonempty_left, hx⟩, hp.connected.mpr ⟨ht.symm.nonempty_left, hy⟩,
    (hp.low _).mp hl, by omega⟩

lemma attachment (ctx : A.Context S) (hp : M.Pricing K es ds c q) :
    Sweep.Attachment es ds (A.masks S) c (lowLimit K) :=
  (ctx.joining hp).attachment hp.orderRule (by unfold lowLimit; omega)

lemma small_direct (ctx : A.Context S) (hp : M.Pricing K es ds c q) :
    Sweep.SmallDirect es ds (A.masks S) c (lowLimit K) (R.weights W) := by
  intro D hn hs hl hm
  rw [hp.size] at hl
  rw [R.sweep_mass, R.sweep_mass, R.mass_univ] at hm
  apply (direct_iff hp).mp
  exact ctx.ready.easy_connected ctx.coherent ctx.large ctx.balanced
    (hp.connected.mpr ⟨hn, hs⟩) (by omega) (by unfold pinLimit; omega)

lemma initial_direct (ctx : A.Context S) (hp : M.Pricing K es ds c q)
    (hd : Sweep.Component es X Y)
    (he : 5 * Sweep.cutSize es X + 8 * Sweep.mass (R.weights W) X < 8 * ((K : ℤ) + 1)) :
    Sweep.Direct ds (A.masks S) c X := by
  rw [hp.size, R.sweep_mass] at he
  exact (direct_iff hp).mp (ctx.ready.initial_direct ctx.coherent ctx.large ctx.balanced
    (hp.component.mpr hd).connected (by omega))

end Context
end Names
end Medial
end Planar.Tree
end

-- Planar.TreeQuery
section
/-!
# Exact passage formulation of the progress query

The sweep implementation allows each ordinary component of a movement
a separate direct cover. The elementary progress definition requires
one cover for the whole movement. A price-optimal signed passage has
connected movements, so the two formulations yield exactly the same
reachable endpoints.
-/

open SimpleGraph

namespace Planar.Tree.Medial.Names

variable {V α N : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {X Y Z : Finset α} {R : I.Representatives} {W : Finset V}
    {A : M.Names R K W N} {S : Finset N}
    {es : Demand.Edges α} {ds : Demand.Charges α} {c q : ℤ}

omit [Fintype α] in
lemma transfer_steps {β γ : Type*} {m : Sweep.Model α β} {f : Sweep.Model α γ}
    {l : List (Sweep.Step α)} (h : m.Passage X Y l)
    (ht : ∀ e ∈ l, f.permit (e.2 \ e.1)) : f.Passage X Y l := by
  induction h with
  | nil => exact .nil _
  | cons hxy _ _ ih =>
    exact .cons hxy (ht _ List.mem_cons_self)
      (ih (fun _ he => ht _ (List.mem_cons_of_mem _ he)))

lemma marked_of_built (hp : M.Pricing K es ds c q) (hb : M.Built K (A.Direct S) Z) :
    (Sweep.marked es ds (A.masks S) c Z).Reaches (· < Demand.cap q) ∅ Z := by
  refine Sweep.Model.Reaches.transfer hb ?_ ?_
  · rintro B ⟨D, hs, hu, hd⟩
    exact ((direct_iff hp).mp hd).permits hu hs
  · intro X Y _ hxy _ hm
    exact (Demand.refined_step_lt ..).mpr ((hp.movement _ _ hxy.1).mpr hm)

lemma built_of_marked (hp : M.Pricing K es ds c q)
    (h : (Sweep.marked es ds (A.masks S) c Z).Reaches (· < Demand.cap q) ∅ Z) :
    M.Built K (A.Direct S) Z := by
  let l := (Finset.univ : Finset α).toList
  have hl : ∀ a, a ∈ l := fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)
  let p := Sweep.Permitted es ds (A.masks S) c Z
  have hr := (Demand.make_reaches ds es p l true q).mpr h
  obtain ⟨w, hw, _⟩ := hr
  obtain ⟨u, ho⟩ := hw.exists_fixedOpt
  have hr' := (Demand.make_reaches ds es p l true q).mpr h
  have hcap := ho.under (Demand.make_keys _ _ _ hl true _ _)
    (Sweep.downward_lt _) (Finset.Subset.refl _) rfl hr'
  refine ⟨u, transfer_steps ho.passage ?_, ?_⟩
  · intro e he
    obtain ⟨_, hxy, _, he'⟩ := ho.passage.mem he
    have hs := Sweep.signed_group_spans ho he
      (Sweep.Permitted.hereditary ..) hl hp.spans
    have hp' : Sweep.Permitted es ds (A.masks S) c Z (e.2 \ e.1) := he'
    obtain ⟨D, hd, hu, hdir⟩ := hp'.cover (Finset.sdiff_nonempty.mpr hxy.2) hs
    exact ⟨D, hd, hu, (direct_iff hp).mpr hdir⟩
  · intro e he
    exact (hp.movement _ _ (ho.passage.mem he).2.1.1).mp
      ((Demand.signed_step_lt ..).mp (hcap e he))

theorem built_iff_marked (hp : M.Pricing K es ds c q) :
    M.Built K (A.Direct S) Z ↔
      (Sweep.marked es ds (A.masks S) c Z).Reaches (· < Demand.cap q) ∅ Z :=
  ⟨marked_of_built hp, built_of_marked hp⟩

lemma all_direct_iff (hp : M.Pricing K es ds c q) :
    Sweep.AllDirect es ds (A.masks S) c Z ↔
      ∀ C, Component M.graph Z C → A.Direct S C :=
  ⟨fun h _ hc => (direct_iff hp).mpr (h (hp.component.mp hc)),
    fun h C hc => (direct_iff hp).mp (h C (hp.component.mpr hc))⟩

/-- Characterization using precisely the marked sweep's own cut, cap,
reachability and all-components tests. -/
theorem progress_iff_marked (hp : M.Pricing K es ds c q) :
    M.Progress K (A.Direct S) Z ↔
      Z ≠ Finset.univ ∧ Demand.cost ds Z Z ≤ c ∧
        (Sweep.marked es ds (A.masks S) c Z).Reaches (· < Demand.cap q) ∅ Z ∧
          ¬Sweep.AllDirect es ds (A.masks S) c Z := by
  rw [hp.low, ← built_iff_marked hp, all_direct_iff hp]
  constructor
  · intro h
    obtain ⟨C, hc, hn⟩ := h.missing
    exact ⟨h.proper, h.low, h.built, fun he => hn (he C hc)⟩
  · rintro ⟨hne, hl, hb, hm⟩
    push Not at hm
    exact ⟨hne, hl, hb, hm⟩

end Planar.Tree.Medial.Names
end

-- Planar.TreeMinProgress
section
/-!
# Minimum-order progress has a disk endpoint

An integer-price minimum on a terminal interval preserves the caps and
the direct covers under intersection. In particular a missing component
is itself a progress endpoint. Filling a direct exterior component costs
only the starting binary cut. Both changes strictly decrease the order
unless the corresponding shore was already connected.
-/

open SimpleGraph

namespace Planar.Tree.Medial

variable {V α N : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {X Y Z D E : Finset α} {R : I.Representatives} {W : Finset V}
    {es : Demand.Edges α} {ds : Demand.Charges α} {c q : ℤ}

omit [Fintype α] in
lemma cut_pos_of_split {e : α × α} (he : e ∈ es)
    (hs : Demand.Split {e.1, e.2} X) : 0 < Sweep.cutSize es X := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rw [Sweep.cutSize_cons]
    rcases List.mem_cons.mp he with rfl | he
    · have hpos : Demand.edgeFee X X e = 1 := by
        simp [Demand.edgeFee, Demand.fee, Demand.bit, Demand.Pays, hs]
      rw [hpos]
      have h := Sweep.cutSize_nonneg es X
      omega
    · exact add_pos_of_nonneg_of_pos (Demand.edgeFee_digit X X a).1 (ih he)

omit [DecidableEq V] in
lemma Realizes.order_pos (hr : M.Realizes es) (hm : M.Coherent)
    (hx : X.Nonempty) (hn : X ≠ Finset.univ) : 0 < M.order X := by
  have hc := hr.edges.connects.mpr hm.connected.preconnected
  have hsub : X ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hn⟩
  obtain ⟨_, he, _, hs⟩ := Sweep.spans_univ hc X hsub hx
  have hh := cut_pos_of_split he hs
  rw [hr.size] at hh
  omega

lemma Pricing.priority_order (hp : M.Pricing K es ds c q)
    (h : Demand.cost ds X X ≤ Demand.cost ds Y Y) : M.order X ≤ M.order Y := by
  have hl := hp.priority h
  rw [hp.size, hp.size] at hl
  omega

lemma Pricing.component_min (hp : M.Pricing K es ds c q) (hc : Component M.graph Z X) :
    (Sweep.raw ds).MinOn X Z X := by
  refine ⟨Finset.Subset.refl _, hc.subset, ?_⟩
  intro Y hxy hyz
  exact ((hp.component.mp hc).restrict hxy hyz).cost_le hp.spans

lemma Pricing.afford_exterior (hp : M.Pricing K es ds c q) (hl : M.Low K Z)
    (hd : Component M.graph Zᶜ D) : M.Affordable K Z (Z ∪ D) := by
  have ha : M.Affordable K Z Z := by
    have hu := hl.bound
    constructor
    · simpa using hl.boundary
    · rw [Finset.sdiff_self, M.empty]
      omega
  have he := (hp.component.mp hd).initial_price (p := fun _ => True) hp.spans
  have he' : Demand.cost ds Z (Z ∪ D) = Demand.cost ds Z Z :=
    congrArg (fun r : Demand.Refined => (ofLex r).1) he
  rw [← hp.movement _ _ Finset.subset_union_left, he']
  exact (hp.movement _ _ (Finset.Subset.refl _)).mpr ha

namespace Names

variable {A : M.Names R K W N} {S : Finset N}

/-- The integer coordinate with the original single-cover permission. -/
def coverModel (ds : Demand.Charges α) (A : M.Names R K W N) (S : Finset N)
    (Z : Finset α) : Sweep.Model α ℤ :=
  ⟨permit (A.Direct S) Z, Demand.cost ds⟩

lemma coverModel_laws : (coverModel ds A S Z).Laws :=
  ⟨fun _ _ h => permit_hered h, (Sweep.raw_laws ds).meet, (Sweep.raw_laws ds).join⟩

lemma built_iff_coverModel (hp : M.Pricing K es ds c q) :
    M.Built K (A.Direct S) Z ↔
      (coverModel ds A S Z).Reaches (· < q) ∅ Z := by
  constructor
  · intro h
    exact Sweep.Model.Reaches.transfer h (fun _ => id)
      (fun X Y _ hxy _ => (hp.movement X Y hxy.1).mpr)
  · intro h
    exact Sweep.Model.Reaches.transfer h (fun _ => id)
      (fun X Y _ hxy _ => (hp.movement X Y hxy.1).mp)

lemma project_cover (hp : M.Pricing K es ds c q)
    (hx : (Sweep.raw ds).MinOn X Z X) (hsub : Y ⊆ X)
    (h : permit (A.Direct S) Z Y) : permit (A.Direct S) X Y := by
  obtain ⟨D, hy, hd, hl, hdir⟩ := h
  have he : Demand.cost ds (D ∩ X) (D ∩ X) ≤ Demand.cost ds D D :=
    (Sweep.raw_laws ds).meet_le (Finset.Subset.refl _)
      (hx.le Finset.subset_union_right (Finset.union_subset hd hx.upper))
  obtain ⟨n, hn, hu⟩ := hdir
  exact ⟨D ∩ X, Finset.subset_inter hy hsub, Finset.inter_subset_right,
    (hp.low _).mp (he.trans ((hp.low _).mpr hl)), n, hn, Finset.inter_subset_left.trans hu⟩

lemma project_built (hp : M.Pricing K es ds c q) (hb : M.Built K (A.Direct S) Z)
    (hx : (Sweep.raw ds).MinOn X Z X) : M.Built K (A.Direct S) X := by
  have hmin : (coverModel ds A S Z).MinOn X Z X :=
    ⟨hx.lower, hx.upper, fun _ hs ht => hx.le hs ht⟩
  have hr := ((built_iff_coverModel hp).mp hb).meet coverModel_laws
    (Sweep.downward_lt _) hmin (Finset.empty_subset _)
  obtain ⟨l, hl, hu⟩ := hr
  apply (built_iff_coverModel hp).mpr
  refine ⟨l, transfer_steps hl ?_, hu⟩
  intro e he
  obtain ⟨_, _, heX, hpermit⟩ := hl.mem he
  exact project_cover hp hx (Finset.sdiff_subset.trans heX) hpermit

lemma progress_component (hp : M.Pricing K es ds c q) (hm : M.Coherent)
    (h : M.Progress K (A.Direct S) Z) (hc : Component M.graph Z X)
    (hn : ¬A.Direct S X) : M.Progress K (A.Direct S) X := by
  have hne : X ≠ Finset.univ := by
    intro he
    exact h.proper (Finset.eq_univ_of_forall (fun _ => hc.subset (by rw [he]; simp)))
  exact ⟨hne, hm.low h.low hc, project_built hp h.built (hp.component_min hc),
    X, ⟨Finset.Subset.refl _, hc.connected, fun _ _ _ hy _ => hy⟩, hn⟩

/-- Among progress endpoints it suffices to minimize ordinary order. -/
structure Minimum (A : M.Names R K W N) (S : Finset N) (Z : Finset α) : Prop where
  progress : M.Progress K (A.Direct S) Z
  le : ∀ X, M.Progress K (A.Direct S) X → M.order Z ≤ M.order X

lemma exists_minimum (h : ∃ Z, M.Progress K (A.Direct S) Z) : ∃ Z, A.Minimum S Z := by
  classical
  let F := Finset.univ.filter (M.Progress K (A.Direct S))
  obtain ⟨Z, hz⟩ := h
  have he : F.Nonempty := ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  obtain ⟨X, hx, hmin⟩ := Finset.exists_min_image F M.order he
  exact ⟨X, (Finset.mem_filter.mp hx).2,
    fun Y hy => hmin Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)⟩

namespace Minimum

lemma not_direct (h : A.Minimum S Z) (hm : M.Coherent) : ¬A.Direct S Z := by
  intro hd
  obtain ⟨C, hc, hn⟩ := h.progress.missing
  exact hn (hd.component hm hc)

lemma connected (h : A.Minimum S Z) (hp : M.Pricing K es ds c q) (hm : M.Coherent) :
    (M.graph.induce (Z : Set α)).Connected := by
  obtain ⟨C, hc, hn⟩ := h.progress.missing
  have he := h.le C (progress_component hp hm h.progress hc hn)
  have heq : Z = C := by
    refine Finset.Subset.antisymm ?_ hc.subset
    intro x hx
    by_contra hnx
    have hne : Z \ C ≠ Finset.univ := by
      intro hu
      exact h.progress.proper (Finset.eq_univ_of_forall (fun a =>
        Finset.sdiff_subset (show a ∈ Z \ C by rw [hu]; simp)))
    have hh := hp.order_pos hm ⟨x, Finset.mem_sdiff.mpr ⟨hx, hnx⟩⟩ hne
    have ho := hm.remove hc
    omega
  rw [heq]
  exact hc.connected

lemma nonempty (h : A.Minimum S Z) : Z.Nonempty := by
  obtain ⟨C, hc, _⟩ := h.progress.missing
  exact hc.nonempty.mono hc.subset

lemma full_of_direct_exterior (h : A.Minimum S Z) (hp : M.Pricing K es ds c q)
    (hm : M.Coherent) (hd : Component M.graph Zᶜ D) (hdir : A.Direct S D) :
    Z ∪ D = Finset.univ := by
  by_contra hne
  have hconn := (hm.touch h.nonempty hd).symm.connected (h.connected hp hm) hd.connected
  have hlow : M.Low K (Z ∪ D) := (hm.exterior_le hd).trans h.progress.low
  have hnew : M.Progress K (A.Direct S) (Z ∪ D) := by
    refine ⟨hne, hlow, h.progress.built.append hdir (hp.afford_exterior h.progress.low hd),
      Z ∪ D, ⟨Finset.Subset.refl _, hconn, fun _ _ _ hy _ => hy⟩, ?_⟩
    exact fun hu => h.not_direct hm (hu.subset Finset.subset_union_left h.progress.low)
  have he := h.le _ hnew
  have hproper : D ≠ Finset.univ := by
    intro heq
    exact hne (by simp [heq])
  have hs := hp.order_pos hm hd.nonempty hproper
  have ho := hm.exterior_order hd
  omega

lemma disk (h : A.Minimum S Z) (hp : M.Pricing K es ds c q) (ctx : A.Context S) :
    M.Disk Z := by
  classical
  have hc := h.connected hp ctx.coherent
  refine ⟨hc, ?_⟩
  have hdx : Zᶜ.Nonempty := by
    by_contra hn
    exact h.progress.proper (Finset.eq_univ_of_forall fun x => by
      by_contra hx
      exact hn ⟨x, Finset.mem_compl.mpr hx⟩)
  obtain ⟨x, hx⟩ := hdx
  let D := componentFrom M.graph Zᶜ x
  have hd : Component M.graph Zᶜ D := componentFrom_spec M.graph hx
  have heq : D = Zᶜ := by
    refine Finset.Subset.antisymm hd.subset ?_
    intro y hy
    by_contra hyn
    have hu : ¬A.Direct S D := by
      intro hdir
      have hh := h.full_of_direct_exterior hp ctx.coherent hd hdir
      have hym : y ∈ Z ∪ D := by rw [hh]; simp
      exact hyn ((Finset.mem_union.mp hym).resolve_left (Finset.mem_compl.mp hy))
    have he := componentFrom_spec M.graph hy
    have hym := mem_componentFrom M.graph hy
    have hne : componentFrom M.graph Zᶜ y ≠ D := fun heq => hyn (heq ▸ hym)
    have hdir := ctx.ready.other_direct ctx.coherent ctx.large ctx.balanced
      hc h.progress.low hd hu he hne
    have hh := h.full_of_direct_exterior hp ctx.coherent he hdir
    have hxm : x ∈ Z ∪ componentFrom M.graph Zᶜ y := by rw [hh]; simp
    exact hne (he.unique hd ((Finset.mem_union.mp hxm).resolve_left (Finset.mem_compl.mp hx))
      (mem_componentFrom M.graph hx))
  rw [← heq]
  exact hd.connected

end Minimum
end Names
end Planar.Tree.Medial
end

-- Planar.TreeTerminal
section
/-!
# Finding progress among the stored representatives

A minimum-order progress endpoint is a disk. We intersect its passage
with the price-minimizing representative of its name, then continue by
the packet passage for that representative. Since price respects order,
the new endpoint also has minimum order. Conversely a passage to an
unmarked disk representative suffices. Thus only stored representatives
with a nonempty forbidden region need to be tested.
-/

open SimpleGraph

namespace Planar.Tree.Medial.Names

variable {V α N : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {X Z : Finset α} {R : I.Representatives} {W : Finset V}
    {A : M.Names R K W N} {S : Finset N} {n : N}
    {es : Demand.Edges α} {ds : Demand.Charges α} {c q : ℤ}

/-- Three properties of the table of names used by the representative scan. -/
structure Prepared (A : M.Names R K W N) (ds : Demand.Charges α) : Prop where
  minimum : ∀ n, (Sweep.raw ds).MinOn (A.lower n) (A.upper n) (A.rep n)
  proper : ∀ Z, M.Low K Z → M.Disk Z →
    ∃ n, A.lower n ⊆ Z ∧ Z ⊆ A.upper n ∧ A.upper n ≠ Finset.univ
  zero : ∀ n, ∃ m, A.lower m = ∅ ∧ A.upper n \ A.lower n ⊆ A.upper m

namespace Prepared

lemma intersection (h : A.Prepared ds) (hl : A.lower n ⊆ Z) (hu : Z ⊆ A.upper n) :
    (Sweep.raw ds).MinOn (Z ∩ A.rep n) Z (Z ∩ A.rep n) := by
  refine ⟨Finset.Subset.refl _, Finset.inter_subset_left, ?_⟩
  intro X hx hx'
  have heq : X ∩ A.rep n = Z ∩ A.rep n := Finset.Subset.antisymm
    (Finset.inter_subset_inter_right hx')
    (Finset.subset_inter hx Finset.inter_subset_right)
  have hlo : A.lower n ⊆ X := (Finset.subset_inter hl (A.lower_le n)).trans hx
  have hmin := (h.minimum n).le (hlo.trans Finset.subset_union_left)
    (Finset.union_subset (hx'.trans hu) (A.le_upper n))
  rw [← heq]
  exact (Sweep.raw_laws ds).meet_le (Finset.Subset.refl _) hmin

lemma minimizes_off (h : A.Prepared ds) (hp : M.Pricing K es ds c q) (n : N)
    (D : Finset α) (hd : AgreesOff (A.upper n \ A.lower n) (A.rep n) D) :
    M.order (A.rep n) ≤ M.order D := by
  apply hp.priority_order
  apply (h.minimum n).le
  · intro a ha
    exact (hd a (fun hm => (Finset.mem_sdiff.mp hm).2 ha)).mp (A.lower_le n ha)
  · intro a ha
    by_contra hn
    exact hn (A.le_upper n ((hd a (fun hm => hn (Finset.mem_sdiff.mp hm).1)).mpr ha))

lemma zero_direct (h : A.Prepared ds) (hr : A.Ready S)
    (hx : X ⊆ A.upper n \ A.lower n) (hl : M.Low K X) : A.Direct S X := by
  obtain ⟨m, hm, hu⟩ := h.zero n
  exact ⟨hl, m, hr.init m ⟨∅, hm.le, by simp [M.empty]⟩, hx.trans hu⟩

lemma move (h : A.Prepared ds) (hp : M.Pricing K es ds c q) (hr : A.Ready S)
    (hl : A.lower n ⊆ Z) (hi : M.Low K (Z ∩ A.rep n)) :
    (M.progressModel K (A.Direct S) (A.rep n)).Reaches id (Z ∩ A.rep n) (A.rep n) := by
  have heq : Z ∩ A.rep n ∪ A.rep n = A.rep n :=
    Finset.union_eq_right.mpr Finset.inter_subset_right
  have hdiff : A.rep n \ (Z ∩ A.rep n) ⊆ A.upper n \ A.lower n := by
    intro a ha
    obtain ⟨hr', hn⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨A.le_upper n hr', fun hlow =>
      hn (Finset.mem_inter.mpr ⟨hl hlow, hr'⟩)⟩
  have hx := A.packets n (Z ∩ A.rep n) (A.rep n) hi (by rw [heq]; exact A.low n)
    hdiff (h.minimizes_off hp n)
  rw [heq] at hx
  refine hx.transfer ?_ (fun _ _ _ _ _ => id)
  rintro B ⟨D, hs, hd, hl', _⟩
  exact ⟨D, hs, hd.trans Finset.inter_subset_right,
    h.zero_direct hr (hd.trans Finset.inter_subset_left) hl'⟩

lemma to_rep (h : A.Prepared ds) (hp : M.Pricing K es ds c q) (hr : A.Ready S)
    (hl : A.lower n ⊆ Z) (hu : Z ⊆ A.upper n) (hz : M.Low K Z)
    (hb : M.Built K (A.Direct S) Z) : M.Built K (A.Direct S) (A.rep n) := by
  have hmin := h.intersection hl hu
  have hi : M.Low K (Z ∩ A.rep n) := (hp.low _).mp
    (hmin.le_right.trans ((hp.low _).mpr hz))
  have hb' := project_built hp hb hmin
  exact (hb'.extend_endpoint Finset.inter_subset_right).trans (h.move hp hr hl hi)

end Prepared

/-- A terminal trial at a representative, before the reachability test. -/
structure Terminal (A : M.Names R K W N) (S : Finset N) (n : N) : Prop where
  unmarked : n ∉ S
  forbidden : A.upper n ≠ Finset.univ
  disk : M.Disk (A.rep n)

lemma Terminal.not_direct (h : A.Terminal S n) (hr : A.Ready S) : ¬A.Direct S (A.rep n) :=
  fun hd => h.unmarked (hr.inherit_mark _ _ hd (A.lower_le n))

lemma Terminal.progress (h : A.Terminal S n) (hr : A.Ready S)
    (hb : M.Built K (A.Direct S) (A.rep n)) : M.Progress K (A.Direct S) (A.rep n) :=
  ⟨h.disk.proper, A.low n, hb, A.rep n, h.disk.component, h.not_direct hr⟩

lemma Terminal.extension (h : A.Terminal S n) (hr : A.Ready S) :
    A.Extension S (A.rep n) n := by
  refine ⟨A.rep n, (A.rep n)ᶜ, h.disk.component, h.not_direct hr,
    .inr h.disk.compl.component, ?_, ?_, ?_⟩
  · intro E he hn
    obtain ⟨x, hx⟩ := he.nonempty
    exact False.elim (hn (he.unique h.disk.compl.component hx (he.subset hx)))
  · rw [compl_compl]
    exact A.lower_le n
  · rw [compl_compl]
    exact A.le_upper n

theorem Minimum.representative (h : A.Minimum S Z) (hp : M.Pricing K es ds c q)
    (ctx : A.Context S) (ha : A.Prepared ds) :
    ∃ n, A.Terminal S n ∧ A.Minimum S (A.rep n) := by
  have hd := h.disk hp ctx
  obtain ⟨n, hl, hu, hf⟩ := ha.proper Z h.progress.low hd
  have hn : n ∉ S := fun hn => h.not_direct ctx.coherent ⟨h.progress.low, n, hn, hu⟩
  have hpn : A.rep n ≠ Finset.univ := by
    intro he
    exact hf (Finset.eq_univ_of_forall (fun a =>
      A.le_upper n (show a ∈ A.rep n by rw [he]; simp)))
  have hb := ha.to_rep hp ctx.ready hl hu h.progress.low h.progress.built
  have hm : A.Minimum S (A.rep n) := by
    refine ⟨⟨hpn, A.low n, hb, ?_⟩, ?_⟩
    · by_contra he
      push Not at he
      exact hn (ctx.closed.all_components (A.low n) he (A.lower_le n))
    · have hle : Demand.cost ds (A.rep n) (A.rep n) ≤ Demand.cost ds Z Z :=
        (ha.minimum n).le hl hu
      exact fun _ hx => (hp.priority_order hle).trans (h.le _ hx)
  exact ⟨n, ⟨hn, hf, hm.disk hp ctx⟩, hm⟩

theorem progress_iff_terminal (hp : M.Pricing K es ds c q)
    (ctx : A.Context S) (ha : A.Prepared ds) :
    (∃ Z, M.Progress K (A.Direct S) Z) ↔
      ∃ n, A.Terminal S n ∧ M.Built K (A.Direct S) (A.rep n) := by
  constructor
  · intro he
    obtain ⟨Z, hz⟩ := exists_minimum he
    obtain ⟨n, ht, hm⟩ := hz.representative hp ctx ha
    exact ⟨n, ht, hm.progress.built⟩
  · rintro ⟨n, ht, hb⟩
    exact ⟨A.rep n, ht.progress ctx.ready hb⟩

theorem progress_iff_marked_terminal (hp : M.Pricing K es ds c q)
    (ctx : A.Context S) (ha : A.Prepared ds) :
    (∃ Z, M.Progress K (A.Direct S) Z) ↔
      ∃ n, A.Terminal S n ∧
        (Sweep.marked es ds (A.masks S) c (A.rep n)).Reaches (· < Demand.cap q) ∅ (A.rep n) := by
  simp only [progress_iff_terminal hp ctx ha, built_iff_marked hp]

end Planar.Tree.Medial.Names
end

-- Planar.TreeNaming
section
/-!
# A table of complementary minimum-price representatives

The first pin chooses one orientation of each pair. The minimum-cut
routine can break ties arbitrarily. In the opposite orientation we
complement that same output. This gives exact complement symmetry,
even if many different tied cuts exist.
-/

open SimpleGraph

namespace Planar.Tree.Medial

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {X Y : Finset α} {R : I.Representatives} {W : Finset V}
    {ds : Demand.Charges α}

/-- Interface with the connected pins construction. No disjointness
hypothesis is needed here, since an incompatible assignment is discarded
by the constrained minimum-cut test. -/
structure Partitions (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (L : List (List (Finset α))) : Prop where
  listed : L ≠ []
  nonempty : ∀ p ∈ L, p ≠ []
  connected : ∀ p ∈ L, ∀ U ∈ p, (M.graph.induce (U : Set α)).Connected
  disk : ∀ X, M.Low K X → M.Disk X → ∃ p ∈ L,
    (∀ U ∈ p, U ⊆ X ∨ Disjoint U X) ∧ (∃ U ∈ p, ¬U ⊆ X)
  packets : ∀ p ∈ L, M.PacketPassages R K W (Row.free p)

structure Catalog (α : Type*) where
  parts : List (List (Finset α))
  cost : Finset α → Finset α → ℕ
  minimize : Finset α → Finset α → Finset α

namespace Catalog

variable {D : Catalog α} {r : Row α} {b : ℕ}

def rows (D : Catalog α) (K : ℕ) : List (Row α) :=
  Row.retained D.parts D.cost (lowLimit K)

structure Name (D : Catalog α) (K : ℕ) where
  row : Row α
  mem : row ∈ D.rows K

theorem Name.ext {a b : D.Name K} (h : a.row = b.row) : a = b := by
  cases a
  cases b
  simp_all

instance (D : Catalog α) (K : ℕ) : DecidableEq (D.Name K) :=
  fun n m => decidable_of_iff (n.row = m.row) ⟨Name.ext, congrArg Name.row⟩

def enum (D : Catalog α) (K : ℕ) : List (D.Name K) :=
  (D.rows K).attach.map (fun r => ⟨r.1, r.2⟩)

lemma mem_enum (n : D.Name K) : n ∈ D.enum K := by
  refine List.mem_map.mpr ⟨⟨n.row, n.mem⟩, ?_, rfl⟩
  simp

instance (D : Catalog α) (K : ℕ) : Fintype (D.Name K) :=
  Fintype.ofList (D.enum K) mem_enum

lemma length_enum (K : ℕ) (h : ∀ p ∈ D.parts, p.length ≤ b) :
    (D.enum K).length ≤ D.parts.length * 2 ^ b := by
  rw [enum, List.length_map, List.length_attach]
  exact Row.retained_length h

lemma card_names (K : ℕ) (h : ∀ p ∈ D.parts, p.length ≤ b) :
    Fintype.card (D.Name K) ≤ D.parts.length * 2 ^ b :=
  (List.toFinset_card_le (D.enum K)).trans (length_enum K h)

def rep (D : Catalog α) (r : Row α) : Finset α :=
  if r.first then D.minimize r.lower r.upper else (D.minimize r.flip.lower r.flip.upper)ᶜ

def connected (H : SimpleGraph α) [DecidableRel H.Adj] (X : Finset α) : Bool :=
  decide (X ∈ components H X)

omit [Fintype α] in
lemma connected_iff (H : SimpleGraph α) [DecidableRel H.Adj] :
    connected H X = true ↔ (H.induce (X : Set α)).Connected := by
  rw [connected, decide_eq_true_eq, mem_components]
  exact ⟨fun h => h.connected, fun h => ⟨Finset.Subset.refl _, h, fun _ _ _ hy _ => hy⟩⟩

def eligible (H : SimpleGraph α) [DecidableRel H.Adj] (n : D.Name K) : Bool :=
  decide (n.row.upper ≠ Finset.univ) && connected H (D.rep n.row) &&
    connected H (D.rep n.row)ᶜ

omit [DecidableEq V] in
lemma eligible_iff [DecidableRel M.graph.Adj] (n : D.Name K) :
    eligible M.graph n = true ↔ n.row.upper ≠ Finset.univ ∧ M.Disk (D.rep n.row) := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, connected_iff, and_assoc, Disk]

/-- The order cut selects feasible assignments. The price cut selects
a representative in each surviving interval. -/
structure Spec (D : Catalog α) (M : Medial I) (R : I.Representatives) (K : ℕ)
    (W : Finset V) (ds : Demand.Charges α) : Prop where
  parts : M.Partitions R K W D.parts
  cuts : CoverTest.Cuts M.order (lowLimit K) D.cost
  minimum : ∀ l u, l ⊆ u → (Sweep.raw ds).MinOn l u (D.minimize l u)
  priority : ∀ X Y, Demand.cost ds X X ≤ Demand.cost ds Y Y → M.order X ≤ M.order Y

namespace Spec

variable (h : D.Spec M R K W ds)

include h

lemma valid (n : D.Name K) :
    n.row.parts ∈ D.parts ∧ n.row.bits ⊆ n.row.parts.toFinset ∧
    ∃ Z, n.row.lower ⊆ Z ∧ Z ⊆ n.row.upper ∧ M.Low K Z :=
  (Row.mem_retained h.cuts).mp n.mem

def bar (n : D.Name K) : D.Name K :=
  ⟨n.row.flip, Row.flip_mem h.cuts M.compl n.mem⟩

lemma involutive : Function.Involutive h.bar := by
  intro n
  exact Name.ext (Row.flip_flip (h.valid n).2.1)

lemma flip_rep (n : D.Name K) : D.rep n.row.flip = (D.rep n.row)ᶜ := by
  have hn := h.parts.nonempty _ (h.valid n).1
  simp only [rep, Row.first_flip hn, Row.flip_flip (h.valid n).2.1]
  cases n.row.first <;> simp

lemma minimizes (n : D.Name K) :
    (Sweep.raw ds).MinOn n.row.lower n.row.upper (D.rep n.row) := by
  obtain ⟨_, hb, X, hx, hu, _⟩ := h.valid n
  unfold rep
  split
  · exact h.minimum _ _ (hx.trans hu)
  · have hs : n.row.flip.lower ⊆ n.row.flip.upper := by
      rw [Row.flip_lower, Row.flip_upper hb]
      exact compl_le_compl (hx.trans hu)
    have hm := (Sweep.raw_symmetric ds).states.minOn (h.minimum _ _ hs)
    rw [Row.flip_upper hb, Row.flip_lower, compl_compl, compl_compl] at hm
    rw [Row.flip_upper hb, Row.flip_lower]
    exact hm

lemma low (n : D.Name K) : M.Low K (D.rep n.row) := by
  obtain ⟨_, _, X, hx, hu, hl⟩ := h.valid n
  exact Nat.le_trans (h.priority _ _ ((h.minimizes n).le hx hu)) hl

lemma first_parts : D.parts.headD [] ∈ D.parts := by
  have hn := h.parts.listed
  cases he : D.parts with
  | nil => contradiction
  | cons => simp

lemma proper (X : Finset α) (hl : M.Low K X) (hd : M.Disk X) :
    ∃ n : D.Name K, n.row.lower ⊆ X ∧ X ⊆ n.row.upper ∧ n.row.upper ≠ Finset.univ := by
  obtain ⟨p, hp, hs, ho⟩ := h.parts.disk X hl hd
  exact ⟨⟨Row.select p X, Row.select_mem h.cuts hp hl hs⟩, Row.select_lower _ _,
    Row.select_upper hs, Row.select_proper ho⟩

lemma cover (X : Finset α) (hl : M.Low K X) (hd : M.Disk X ∨ X = ∅ ∨ X = Finset.univ) :
    ∃ n : D.Name K, n.row.lower ⊆ X ∧ X ⊆ n.row.upper := by
  rcases hd with hd | hv
  · obtain ⟨n, hx, hu, _⟩ := h.proper X hl hd
    exact ⟨n, hx, hu⟩
  have hs : ∀ U ∈ D.parts.headD [], U ⊆ X ∨ Disjoint U X := by
    intro U _
    rcases hv with rfl | rfl <;> simp
  exact ⟨⟨_, Row.select_mem h.cuts h.first_parts hl hs⟩, Row.select_lower _ _, Row.select_upper hs⟩

def zero (p : List (Finset α)) (hp : p ∈ D.parts) : D.Name K :=
  ⟨⟨p, ∅⟩, (Row.mem_retained h.cuts).mpr ⟨hp, Finset.empty_subset _, ∅, by
    simp [Row.lower, Row.ones, joinMasks], Finset.empty_subset _, by simp [M.empty]⟩⟩

def names : M.Names R K W (D.Name K) where
  lower n := n.row.lower
  upper n := n.row.upper
  rep n := D.rep n.row
  bar := h.bar
  involutive := h.involutive
  lower_le n := (h.minimizes n).lower
  le_upper n := (h.minimizes n).upper
  low := h.low
  lower_bar n := Row.flip_lower _
  rep_bar := h.flip_rep
  packets n := by
    rw [Row.diff]
    exact h.parts.packets _ (h.valid n).1
  name := h.cover

def pins : h.names.Pins where
  zero n := n.row.flip.ones
  cover n := congrArg id (Row.flip_lower n.row)
  connected := fun n _ hu => h.parts.connected _ (h.valid n).1 _ (Row.mem_zeros.mp hu).1

lemma zero_length (hb : ∀ p ∈ D.parts, p.length ≤ b) (n : D.Name K) :
    (h.pins.zero n).length ≤ b := by
  change n.row.flip.ones.length ≤ b
  exact (List.length_filter_le _ _).trans (hb _ (h.valid n).1)

lemma prepared : h.names.Prepared ds := by
  refine ⟨h.minimizes, h.proper, ?_⟩
  intro n
  let m := h.zero _ (h.valid n).1
  have hm : m.row.lower = ∅ := by simp [m, zero, Row.lower, Row.ones, joinMasks]
  refine ⟨m, hm, ?_⟩
  change n.row.upper \ n.row.lower ⊆ m.row.upper
  have he := Row.diff m.row
  rw [hm, Finset.sdiff_empty] at he
  rw [Row.diff, he]
  exact Finset.Subset.refl _

end Spec
end Catalog
end Planar.Tree.Medial
end

-- Planar.PacketTrial
section
/-!
# Connected pins for every low disk

The constants in this reduction are deliberately generous. Only the
existence of a single polynomial is needed. The fallback partition
with one pin also handles the case of no eligible low disk.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}
open Radial Radial.Arcs

variable {E D : Type*} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
    {L : Arcs E α} {N : Arcs E D} {t : Arcs.Trial E α D} {p : Pick E D}
    {h c : ℕ} [DecidableEq V]

def height (K : ℕ) := K / 6000

def budget (h : ℕ) := 18*h + 2

def samples := 24000

lemma height_pos (hk : 6000 ≤ K) : 0 < height K := by
  unfold height
  omega

lemma budget_le (hk : 6000 ≤ K) : 300 * budget (height K) ≤ K := by
  unfold budget height
  omega

lemma count_le (hk : 6000 ≤ K) : 2*K ≤ height K * samples := by
  unfold height samples
  omega

omit [DecidableEq V] in
lemma free_eq (t : Arcs.Trial E α D) (N : Arcs E D) (L : Arcs E α) (h : ℕ) :
    Row.free (t.pins N L h) = t.free N L h := by
  ext x
  rw [Row.free,mem_compl,mem_joinMasks,← not_iff_not,not_not,t.marks_free N L h x]
  constructor
  · rintro ⟨Q,hQ,hx⟩
    obtain ⟨z,hz,rfl⟩ := (t.pins_eq _ _ _ _).mp hQ
    exact ⟨z,List.mem_toFinset.mpr hz,(mem_piece.mp hx).symm⟩
  rintro ⟨z,hz,hx⟩
  exact ⟨_,(t.pins_eq _ _ _ _).mpr ⟨z,List.mem_toFinset.mp hz,rfl⟩,mem_piece.mpr hx.symm⟩

lemma fallback (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V) :
    M.PacketPassages R K W (Row.free [univ]) := by
  intro P U _ _ hp _
  have hs : U ⊆ P := by
    intro x hx
    by_contra hn
    have := hp (mem_sdiff.mpr ⟨hx,hn⟩)
    simp [Row.free,joinMasks] at this
  rw [union_eq_left.mpr hs]
  exact .refl _

variable [Nonempty E] [Nonempty α] [Nonempty D]

lemma trial_pass (hd : L.Dual N) (hl : L.Local N) (hp : N.Picks p)
    (he : M.Realizes es) (hc : ∀ X, (L.border X).card = 2*M.order X)
    (hk : 6000 ≤ K) (hw : W.card ≤ K+1)
    (ht : t.Valid N L p (height K) R.site W) :
    M.PacketPassages R K W (Row.free (t.pins N L (height K))) := by
  obtain ⟨l,h⟩ := Arcs.Trial.panels hd hl hp (height_pos hk) ht
  rw [free_eq]
  have hr := region_of_panels (R := R) h hd hc (b := budget (height K))
    (by unfold budget; omega) (by unfold budget; omega) (budget_le hk) hw ht.2.2
  exact hr.passages he

omit [DecidableEq V] in
lemma trial_disk (hd : L.Dual N) (hg : L.Displays M.graph) (hp : N.Picks p)
    (hc : ∀ X, (L.border X).card = 2*M.order X)
    (hk : 6000 ≤ K) (hx : M.Low K X) (hD : M.Disk X)
    (R : I.Representatives) (W : Finset V) :
    ∃ t : Arcs.Trial E α D, t.Bounded (height K) samples ∧ t.Valid N L p (height K) R.site W ∧
      (∀ U ∈ t.pins N L (height K), U ⊆ X ∨ Disjoint U X) ∧
      (∃ U ∈ t.pins N L (height K), ¬U ⊆ X) := by
  have hh : (L.border X).card ≤ height K * samples := by
    rw [hc]
    exact (Nat.mul_le_mul_left _ (hx.trans (lowLimit_le K))).trans (count_le hk)
  obtain ⟨t,ht,ht',hs,hm⟩ := (hg.disk hD.1 hD.2).trial hd hp (height_pos hk) hh R.site W
  exact ⟨t,ht,ht',Arcs.Trial.covers hs hm⟩

end Planar.Tree.Medial.Packet
end

-- Planar.PacketList
section
/-!
# Listing connected pins for the name construction

Each assigned list starts with the all-sites partition. Append the
pin lists of exactly the trials passing the predicates on components
and mass. Duplicates and tie choices are harmless.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}
open Radial Radial.Arcs

variable {E D : Type*} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
    {L : Arcs E α} {N : Arcs E D} {t : Arcs.Trial E α D} {p : Pick E D}
    {h c : ℕ} [DecidableEq V]

variable {trials : List (Arcs.Trial E α D)}

def pinCount := guessBound (3*samples+1) samples

def Complete (trials : List (Arcs.Trial E α D)) (h : ℕ) :=
  ∀ t, t ∈ trials ↔ t.Bounded h samples

open scoped Classical in
noncomputable def collect (N : Arcs E D) (L : Arcs E α) (p : Pick E D) (h : ℕ)
    (R : I.Representatives) (W : Finset V) (trials : List (Arcs.Trial E α D)) :=
  [univ] :: (trials.filter (fun t => decide (t.Valid N L p h R.site W))).map
    (fun t => t.pins N L h)

variable {row : List (Finset α)}

omit [DecidableEq V] [Fintype V] in
lemma mem_collect :
    row ∈ collect N L p h R W trials ↔ row = [univ] ∨
      ∃ t ∈ trials, t.Valid N L p h R.site W ∧ t.pins N L h = row := by
  classical
  simp [collect,and_assoc]

omit [DecidableEq V] [Fintype V] in
lemma collected_length (ht : Complete trials h) (hr : row ∈ collect N L p h R W trials) :
    row.length ≤ pinCount+1 := by
  rcases mem_collect.mp hr with rfl|⟨t,ht',_,rfl⟩
  · simp
  rw [Arcs.Trial.pins,List.length_map]
  exact ((ht t).mp ht').marks.trans (Nat.le_succ _)

variable [Nonempty E] [Nonempty α] [Nonempty D]

theorem partitions (hd : L.Dual N) (hl : L.Local N) (hg : L.Displays M.graph)
    (hp : N.Picks p) (he : M.Realizes es)
    (hc : ∀ X, (L.border X).card = 2*M.order X)
    (hk : 6000 ≤ K) (hw : W.card ≤ K+1)
    (ht : Complete trials (height K)) :
    M.Partitions R K W (collect N L p (height K) R W trials) := by
  refine ⟨List.cons_ne_nil _ _,?_,?_,?_,?_⟩
  · intro row hr
    rcases mem_collect.mp hr with rfl|⟨t,ht',_,rfl⟩
    · simp
    simpa [Arcs.Trial.pins] using ((ht t).mp ht').nonempty
  · intro row hr Q hQ
    rcases mem_collect.mp hr with rfl|⟨t,_,_,rfl⟩
    · rw [List.mem_singleton.mp hQ]
      exact hg.full hd.left
    obtain ⟨x,_,rfl⟩ := (t.pins_eq _ _ _ _).mp hQ
    exact hg.pin _ _
  · intro X hx hD
    obtain ⟨t,hb,hv,hh⟩ := trial_disk hd hg hp hc hk hx hD R W
    exact ⟨_,mem_collect.mpr (.inr ⟨t,(ht _).mpr hb,hv,rfl⟩),hh⟩
  intro row hr
  rcases mem_collect.mp hr with rfl|⟨t,_,hv,rfl⟩
  · exact fallback _ _ _ _
  exact trial_pass hd hl hp he hc hk hw hv

end Planar.Tree.Medial.Packet
end

-- Planar.PacketPlane
section
/-!
# The pin theorem for the ordinary medial graph of a plane rotation
-/

namespace Planar.Tree.Medial.Packet
open Equiv Rotation Radial OMA.S_b2_tcs_0771 Sweep.Medial

variable {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart] [DecidableRel G.Adj]
    {σ : Perm G.Dart} {K : ℕ} {W : Finset (Fin n)}

lemma displays_of_plane (h : Plane σ) (hn : ∀ x, ∃ y, G.Adj x y) (ho : HasOther G) :
    (ordinary σ).Displays (ofPlane h hn).graph := by
  intro x y
  rw [(realizes_ofPlane h hn ho).edges]
  constructor
  · rintro (he|he)
    · obtain ⟨e,_,he⟩ := List.mem_map.mp he
      exact ⟨e,.inl ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩⟩
    obtain ⟨e,_,he⟩ := List.mem_map.mp he
    exact ⟨e,.inr ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩⟩
  rintro ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact .inl ((rims h).edge_mem e)
  exact .inr ((rims h).edge_mem e)

theorem plane_partitions (h : Plane σ) (hn : ∀ x, ∃ y, G.Adj x y)
    (ho : HasOther G) (hg : G.Preconnected) (root : Edge G)
    (R : (Incidence.ofEdges G hn).Representatives)
    {p : Arcs.Pick G.Dart (Vertex σ)} (hp : (radial σ).Picks p)
    {L : List (Arcs.Trial G.Dart (Edge G) (Vertex σ))} (ht : Complete L (height K))
    (hk : 6000 ≤ K) (hw : W.card ≤ K+1) :
    (ofPlane h hn).Partitions R K W (collect (radial σ) (ordinary σ) p (height K) R W L) := by
  let _ : Nonempty (Edge G) := ⟨root⟩
  let _ : Nonempty G.Dart := ⟨dart root⟩
  let _ : Nonempty (Vertex σ) := ⟨.inl root.val.1⟩
  refine partitions (dual h hg hn) (local_radial h) (displays_of_plane h hn ho)
    hp (realizes_ofPlane h hn ho) ?_ hk hw ht
  intro X
  rw [Arcs.card_border]
  exact Radial.order h X

end Planar.Tree.Medial.Packet
end

-- Planar.PinWave
section
/-!
# Computing simultaneous breadth-first distances on the stack machine

Each round scans the indexed edges using a membership table for the
previous round. All vertex and edge types vary with the original input.
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
    {a b : ∀ i, V i} {s : ∀ i, E i}

namespace ArcAccess

def flood {I W : Type} (A : Arcs I W) (F : Finset I) (U : Finset W)
    (P : W → Prop) (b : W) :=
  b ∈ U ∨ ∃ e ∈ F, (A.tail e = b ∧ P (A.head e)) ∨ (A.head e = b ∧ P (A.tail e))

theorem flood_eq {I W : Type} [DecidableEq I] (A : Arcs I W) (F : Finset I)
    (U : Finset W) (n : ℕ) :
    (flood A F U)^[n] (· ∈ U) = A.Near F U n := by
  induction n with
  | zero =>
    funext a
    exact propext near_zero.symm
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext a
    apply propext
    rw [near_succ]
    unfold flood
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨s,hs,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩
      · exact ⟨s,hs,_,.inl ⟨h₁,rfl⟩,h₂⟩
      exact ⟨s,hs,_,.inr ⟨rfl,h₁⟩,h₂⟩
    rintro ⟨s,hs,b,⟨h₁,h₂⟩|⟨h₁,h₂⟩,hb⟩
    · exact ⟨s,hs,.inl ⟨h₁,h₂.symm ▸ hb⟩⟩
    exact ⟨s,hs,.inr ⟨h₂,h₁.symm ▸ hb⟩⟩

theorem flood_step (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i))) :
    Decides v.updateWord (fun u => flood (A u.arg) (F u.arg) (U u.arg) u.old u.cell) := by
  have ha := v.memberOf Update.arg (a := Update.cell) (S := fun u => U u.arg)
    (v.updateOuter.trans (hu.reindex Update.arg)) v.updateCell
  let d := e.pull Update.arg v.updateOuter
  apply ha.or
  apply d.ex (fun u s => s ∈ F u.arg ∧
    ((A u.arg).tail s = u.cell ∧ u.old ((A u.arg).head s) ∨
     (A u.arg).head s = u.cell ∧ u.old ((A u.arg).tail s)))
  let f := fun t : Σ u : Update V, E u.arg => t.1.arg
  have hx := d.lift v.updateOuter
  have ht := g.tail.call f Sigma.snd hx d.var
  have hh := g.head.call f Sigma.snd hx d.var
  have hs := e.memberOf f (a := Sigma.snd) (S := fun u => F (f u))
    (hx.trans (hf.reindex f)) d.var
  have h₁ := v.eq f (a := fun t => (A (f t)).tail t.2) (b := fun t => t.1.cell) ht (d.lift v.updateCell)
  have h₂ := v.eq f (a := fun t => (A (f t)).head t.2) (b := fun t => t.1.cell) hh (d.lift v.updateCell)
  have h₃ := v.lookup (arg := f) (p := fun t => t.1.old)
    (a := fun t => (A (f t)).tail t.2) (d.lift v.updateOld) ht
  have h₄ := v.lookup (arg := f) (p := fun t => t.1.old)
    (a := fun t => (A (f t)).head t.2) (d.lift v.updateOld) hh
  exact hs.and ((h₁.and h₄).or (h₂.and h₃))

variable [∀ i, DecidableEq (E i)]

theorem flood_table (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i)))
    (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => v.table i ((A i).Near (F i) (U i) (n i))) := by
  apply (v.iterate (fun i => (· ∈ U i)) (fun i => flood (A i) (F i) (U i))
    hn hu (g.flood_step hf hu)).congr
  intro i
  rw [flood_eq]

theorem near_test (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i)))
    (hn : Can x (fun i => unary (n i))) (ha : Can x (fun i => v.code i (a i))) :
    Decides x (fun i => (A i).Near (F i) (U i) (n i) (a i)) :=
  v.lookup (arg := id) (p := fun i => (A i).Near (F i) (U i) (n i))
    (a := a) (g.flood_table hf hu hn) ha

theorem wave [∀ i, Fintype (V i)] (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i)))
    (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => v.subsetCode i ((A i).wave (F i) (U i) (n i))) := by
  apply (g.flood_table hf hu hn).congr
  intro i
  exact congrArg (v.table i) (funext fun z => propext mem_wave.symm)

end ArcAccess

end Planar.Stack
end

-- Planar.PinDepth
section
/-!
# Selecting the least breadth-first distance

The machine tests a candidate radius and its predecessor. The unused
sentinel above the edge count is exactly the distance of an unreachable
vertex.
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
    {a b : ∀ i, V i} {s : ∀ i, E i}

variable [∀ i, DecidableEq (E i)]
namespace ArcAccess

theorem depth_ok {I W : Type} (A : Arcs I W) (F : Finset I) (U : Finset W)
    (x : W) (n : ℕ) (hn : n < F.card+2) :
    ((n ≤ F.card → A.Near F U n x) ∧ (0 < n → ¬ A.Near F U (n-1) x)) ↔ n = A.depth F U x := by
  rw [near_iff_depth,near_iff_depth]
  have := A.depth_le F U x
  omega

theorem depth_code (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i)))
    (ha : Can x (fun i => v.code i (a i))) :
    Can x (fun i => unary ((A i).depth (F i) (U i) (a i))) := by
  let d := Domain.fin ((e.card hf).plus 2)
  let p := fun i (t : Fin ((F i).card+2)) => t.val = (A i).depth (F i) (U i) (a i)
  have hc : Can d.bind (fun t => unary t.2.val) := d.var
  have hp := g.pull Sigma.fst d.outer
  have h₁ := hp.near_test (d.lift hf) (d.lift hu) hc (d.lift ha)
  have h₂ := hp.near_test (d.lift hf) (d.lift hu)
    (hc.unary_sub (b := fun _ => 1) (Can.const _ _)) (d.lift ha)
  have h₃ := hc.testLe (d.lift (e.card hf))
  have h₄ := Can.testLt (a := fun _ => 0) (Can.const _ _) hc
  have ht : Decides d.bind (fun t => p t.1 t.2) :=
    ((h₃.imp h₁).and (h₄.imp h₂.neg)).congr (fun t => depth_ok _ _ _ _ _ t.2.isLt)
  obtain ⟨q,hq,hc⟩ := d.pick p ht (fun i =>
    ⟨⟨_,Nat.lt_succ_of_le ((A i).depth_le (F i) (U i) (a i))⟩,rfl⟩)
  exact hc.congr (fun i => congrArg unary (hq i))

theorem linked_test (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (ha : Can x (fun i => v.code i (a i)))
    (hb : Can x (fun i => v.code i (b i))) :
    Decides x (fun i => (A i).Linked (F i) (a i) (b i)) := by
  apply (g.near_test hf (v.singleton hb) (e.card hf) ha).congr
  intro i
  constructor
  · rintro ⟨z,hz,S,hs,hh,_⟩
    rw [Finset.mem_singleton.mp hz] at hh
    exact hh.linked.mono hs
  intro h
  obtain ⟨S,hs,hh⟩ := h.stroke
  exact ⟨_,Finset.mem_singleton_self _,S,hs,hh,Finset.card_le_card hs⟩

theorem piece_code [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (ha : Can x (fun i => v.code i (a i))) :
    Can x (fun i => v.subsetCode i ((A i).piece (F i) (a i))) := by
  refine v.collectSet _ ?_
  exact ((g.pull Sigma.fst v.outer).linked_test (v.lift hf) (v.lift ha) v.var).congr
    (fun _ => mem_piece.symm)

end ArcAccess

end Planar.Stack
end

-- Planar.PinEdges
section
/-!
# Membership tests for indexed ordinary and radial edges
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
    {a b : ∀ i, V i} {s : ∀ i, E i}

namespace ArcAccess
theorem ends_test (g : ArcAccess e v A)
    (hu : Can x (fun i => v.subsetCode i (U i))) :
    Decides e.bind (fun t => (A t.1).tail t.2 ∈ U t.1) ∧
    Decides e.bind (fun t => (A t.1).head t.2 ∈ U t.1) := by
  have ht := g.tail.call Sigma.fst Sigma.snd e.outer e.var
  have hh := g.head.call Sigma.fst Sigma.snd e.outer e.var
  exact ⟨v.memberOf Sigma.fst (a := fun t => (A t.1).tail t.2) (S := fun t => U t.1)
    (e.lift hu) ht,v.memberOf Sigma.fst (a := fun t => (A t.1).head t.2) (S := fun t => U t.1)
    (e.lift hu) hh⟩

theorem internal_code [∀ i, DecidableEq (V i)] (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i))) :
    Can x (fun i => e.subsetCode i ((A i).internalEdges (F i) (U i))) := by
  obtain ⟨ht,hh⟩ := g.ends_test hu
  exact e.collectSet _ (((e.has hf).and (ht.and hh)).congr (fun _ => mem_inside.symm))

theorem ends_in (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i))) :
    Decides x (fun i => (A i).EndsIn (F i) (U i)) := by
  obtain ⟨ht,hh⟩ := g.ends_test hu
  exact e.all _ ((e.has hf).imp (ht.and hh))

theorem border_code [∀ i, Fintype (E i)] [∀ i, DecidableEq (V i)]
    (g : ArcAccess e v A) (hu : Can x (fun i => v.subsetCode i (U i))) :
    Can x (fun i => e.subsetCode i ((A i).border (U i))) := by
  obtain ⟨ht,hh⟩ := g.ends_test hu
  exact e.collectSet _ ((ht.iff hh).neg.congr (fun _ => mem_border.symm))

theorem active_test (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (ha : Can x (fun i => v.code i (a i))) :
    Decides x (fun i => (A i).Active (F i) (a i)) := by
  have ht := g.tail.call Sigma.fst Sigma.snd e.outer e.var
  have hh := g.head.call Sigma.fst Sigma.snd e.outer e.var
  have h₁ := v.eq Sigma.fst (a := fun t => (A t.1).tail t.2) (b := fun t => a t.1) ht (e.lift ha)
  have h₂ := v.eq Sigma.fst (a := fun t => (A t.1).head t.2) (b := fun t => a t.1) hh (e.lift ha)
  exact e.ex _ ((e.has hf).and (h₁.or h₂))

theorem clumped [∀ i, DecidableEq (E i)] (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) :
    Decides x (fun i => (A i).Clumped (F i)) := by
  let d := v.pull Sigma.fst v.outer
  let h := g.pull Sigma.fst v.outer
  have hs := v.lift hf
  have ha := h.active_test hs v.var
  have h' := h.pull Sigma.fst d.outer
  have hb := h'.active_test (d.lift hs) d.var
  have hl := h'.linked_test (d.lift hs) (d.lift v.var) d.var
  exact v.all _ (ha.imp (d.all _ (hb.imp hl)))

end ArcAccess

end Planar.Stack
end

-- Planar.PinParent
section
/-!
# A uniform parent rule on indexed arcs

Select an arbitrary decreasing edge by scanning the given edge
domain. At a root or unreachable vertex the value is irrelevant.
The same selector works for every pair of edge and root subsets.
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
    {a b : ∀ i, V i} {s : ∀ i, E i}

variable [∀ i, DecidableEq (E i)]
namespace ArcAccess

def ParentOK {I W : Type} (A : Arcs I W) (F : Finset I) (U : Finset W) (a : W) (s : I) :=
  A.Near F U F.card a → a ∉ U →
    s ∈ F ∧ ∃ b, A.Step s a b ∧ A.depth F U b < A.depth F U a

theorem parent_test (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i)))
    (ha : Can x (fun i => v.code i (a i))) (hs : Can x (fun i => e.code i (s i))) :
    Decides x (fun i => ParentOK (A i) (F i) (U i) (a i) (s i)) := by
  have ht := g.tail.call id s (Can.refl _) hs
  have hh := g.head.call id s (Can.refl _) hs
  have hd := g.depth_code hf hu ha
  have dt := g.depth_code (a := fun i => (A i).tail (s i)) hf hu ht
  have dh := g.depth_code (a := fun i => (A i).head (s i)) hf hu hh
  have et := v.eq id (a := fun i => (A i).tail (s i)) (b := a) ht ha
  have eh := v.eq id (a := fun i => (A i).head (s i)) (b := a) hh ha
  have hm := e.member hf hs
  refine (g.near_test hf hu (e.card hf) ha).imp ((v.member hu ha).neg.imp (hm.and ?_))
  apply ((et.and (dh.testLt hd)).or (eh.and (dt.testLt hd))).congr
  intro i
  constructor
  · rintro (⟨he,h⟩|⟨he,h⟩)
    · exact ⟨_,.inl ⟨he,rfl⟩,h⟩
    exact ⟨_,.inr ⟨rfl,he⟩,h⟩
  rintro ⟨b,⟨h₁,h₂⟩|⟨h₁,h₂⟩,hb⟩
  · exact .inl ⟨h₁,h₂.symm ▸ hb⟩
  exact .inr ⟨h₂,h₁.symm ▸ hb⟩

theorem parent_pick [∀ i, Nonempty (E i)] (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i)))
    (ha : Can x (fun i => v.code i (a i))) :
    Produces x e.code (fun i => ParentOK (A i) (F i) (U i) (a i)) := by
  have ht := (g.pull Sigma.fst e.outer).parent_test (e.lift hf) (e.lift hu) (e.lift ha) e.var
  have hh (i : X) : ∃ s, ParentOK (A i) (F i) (U i) (a i) s := by
    obtain ⟨t,ht⟩ := parents_exist (A i) (F i) (U i)
    exact ⟨_,ht (a i)⟩
  obtain ⟨s,hs,hc⟩ := e.pick _ ht hh
  exact ⟨s,hc,hs⟩

end ArcAccess

def ParentAccess (e : Domain x E) (v : Domain x V) (p : ∀ i, Arcs.Pick (E i) (V i)) :=
  Uniform x (fun i (u : Finset (E i) × Finset (V i) × V i) =>
    pair (e.subsetCode i u.1) (pair (v.subsetCode i u.2.1) (v.code i u.2.2)))
    (fun i u => e.code i (p i u.1 u.2.1 u.2.2))

theorem ArcAccess.select_parent [∀ i, Nonempty (E i)] (g : ArcAccess e v A) :
    ∃ p, ParentAccess e v p ∧ ∀ i, (A i).Picks (p i) := by
  let code := fun i (u : Finset (E i) × Finset (V i) × V i) =>
    pair (e.subsetCode i u.1) (pair (v.subsetCode i u.2.1) (v.code i u.2.2))
  let ok := fun i (u : Finset (E i) × Finset (V i) × V i) =>
    ArcAccess.ParentOK (A i) u.1 u.2.1 u.2.2
  suffices ∃ f : ∀ i, Finset (E i) × Finset (V i) × V i → E i,
      Uniform x code (fun i u => e.code i (f i u)) ∧ ∀ i u, ok i u (f i u) by
    obtain ⟨f,hf,ho⟩ := this
    exact ⟨fun i F U a => f i (F,U,a),hf,fun i F U a => ho i (F,U,a)⟩
  apply Uniform.build
  intro Y y arg u hx hu
  exact (g.pull arg hx).parent_pick (F := fun j => (u j).1) (U := fun j => (u j).2.1)
    (a := fun j => (u j).2.2) hu.fst hu.snd.fst hu.snd.snd

end Planar.Stack
end

-- Planar.PinForest
section
/-!
# Listing the selected parent edges on a set
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
    {a b : ∀ i, V i} {s : ∀ i, E i}

variable {p : ∀ i, Arcs.Pick (E i) (V i)} {W : ∀ i, Finset (V i)}
theorem ParentAccess.pull (g : ParentAccess e v p) (arg : Y → X)
    (hx : Can y (fun j => x (arg j))) :
    ParentAccess (e.pull arg hx) (v.pull arg hx) (fun j => p (arg j)) :=
  Uniform.pull g arg hx

theorem ParentAccess.apply_parent (g : ParentAccess e v p)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i)))
    (ha : Can x (fun i => v.code i (a i))) :
    Can x (fun i => e.code i (p i (F i) (U i) (a i))) :=
  Uniform.call g id (fun i => (F i,U i,a i)) (Can.refl _) (hf.pair (hu.pair ha))

theorem Domain.imageSet {f : ∀ i, V i → E i} [∀ i, DecidableEq (E i)]
    (v : Domain x V) (e : Domain x E)
    (h : Uniform x v.code (fun i a => e.code i (f i a)))
    (hu : Can x (fun i => v.subsetCode i (U i))) :
    Can x (fun i => e.subsetCode i ((U i).image (f i))) := by
  let w := v.pull Sigma.fst e.outer
  let arg := fun u : Σ t : Σ i, E i, V t.1 => u.1.1
  have ha := w.has (S := fun t : Σ i, E i => U t.1) (e.lift hu)
  have hc := h.call arg Sigma.snd (w.lift e.outer) w.var
  have he := e.eq arg (a := fun u => f (arg u) u.2) (b := fun u => u.1.2) hc (w.lift e.var)
  exact e.collectSet _ ((w.ex (fun t a => a ∈ U t.1 ∧ f t.1 a = t.2)
    (ha.and he)).congr (by intro i; simp))

theorem ParentAccess.forest [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (V i)]
    (g : ParentAccess e v p) (hf : Can x (fun i => e.subsetCode i (F i)))
    (hu : Can x (fun i => v.subsetCode i (U i))) (hw : Can x (fun i => v.subsetCode i (W i))) :
    Can x (fun i => e.subsetCode i (parents (p i (F i) (U i)) (W i) (U i))) := by
  apply v.imageSet e (f := fun i => p i (F i) (U i)) _ (v.diff hw hu)
  apply Uniform.of_call
  intro Y y arg u hx hv
  exact (g.pull arg hx).apply_parent (F := fun j => F (arg j)) (U := fun j => U (arg j))
    (a := u) (hx.trans (hf.reindex arg)) (hx.trans (hu.reindex arg)) hv

end Planar.Stack
end

-- Planar.PlaneSubset
section
/-!
# Effective domains for subtypes and images
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}

namespace Domain
variable {A B : X → Type} (d : Domain x A)

theorem lift_list {A B : Type} (f : B → A) (l : List A) (h : ∀ a ∈ l, ∃ b, f b = a) :
    ∃ r : List B, r.map f = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨b,rfl⟩ := h a List.mem_cons_self
    obtain ⟨r,hr⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨b :: r,by rw [List.map_cons,hr]⟩

noncomputable def ofInjection (f : ∀ i, B i → A i) (inj : ∀ i, Function.Injective (f i))
    (test : Decides d.bind (fun u => ∃ b, f u.1 b = u.2)) : Domain x B := by
  let p := fun i a => ∃ b, f i b = a
  let l := fun i => d.selected i (p i)
  have he (i : X) := lift_list (f i) (l i)
    (fun _ ha => (d.mem_selected _ _ _).mp ha)
  let r := fun i => (he i).choose
  have hr (i : X) : (r i).map (f i) = l i := (he i).choose_spec
  refine ⟨fun i a => d.code i (f i a),fun i => (d.inj i).comp (inj i),r,?_,?_,?_⟩
  · intro i b
    have hm : f i b ∈ l i := (d.mem_selected _ _ _).mpr ⟨b,rfl⟩
    rw [← hr] at hm
    obtain ⟨a,ha,hh⟩ := List.mem_map.mp hm
    exact inj i hh ▸ ha
  · intro i
    exact List.Nodup.of_map (f i) (by rw [hr]; exact d.selected_nodup _ _)
  apply (d.collect p test).congr
  intro i
  change pack _ (l i) = _
  rw [← hr,Pack.map]

noncomputable def ofSurjection [∀ i, DecidableEq (B i)]
    (f : ∀ i, A i → B i) (surj : ∀ i, Function.Surjective (f i))
    (code : ∀ i, B i → Word) (inj : ∀ i, Function.Injective (code i))
    (h : Uniform x d.code (fun i a => code i (f i a))) : Domain x B where
  code := code
  inj := inj
  rows := fun i => ((d.rows i).map (f i)).dedup
  nodup := fun _ => List.nodup_dedup _
  covers := by
    intro i b
    obtain ⟨a,rfl⟩ := surj i b
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨_,d.covers _ _,rfl⟩)
  listed := (h.map (b := code) (f := f) d.listed).dedup inj

end Domain
end Planar.Stack
end

-- Planar.PlaneLabels
section
/-!
# Listing face labels and computing the incident face
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}

namespace PlaneAccess
open Rotation Arcs

variable {E : X → Type} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {e : Domain x E} {ρ : ∀ i, Perm (E i)}

theorem group_eq {D : Type} [Fintype D] [DecidableEq D] (π : Perm D) (u : D) :
    Cycles.group π u = (Cycles.arcs π).piece Finset.univ u := by
  ext v
  rw [Cycles.mem_group,mem_piece]
  constructor
  · intro hm p hp
    exact Iff.of_eq (orb_const (f := p) (fun d => propext (hp d (Finset.mem_univ _))) v u hm).symm
  intro hl
  have hc : ∀ d ∈ (Finset.univ : Finset D), orb π (π d) u ↔ orb π d u := by
    intro d _
    exact ⟨(orb π).trans ((orb π).symm (orb_apply π d)),(orb π).trans (orb_apply π d)⟩
  exact (hl (fun d => orb π d u) hc).mp ((orb π).refl u)

theorem group_uniform (e : Domain x E)
    (h : Uniform x e.code (fun i a => e.code i (ρ i a))) :
    Uniform x e.code (fun i a => e.subsetCode i (Cycles.group (ρ i) a)) := by
  have g : ArcAccess e e (fun i => Cycles.arcs (ρ i)) := ⟨h,e.var⟩
  apply Uniform.of_call
  intro Y y arg u hx hv
  let d := e.pull arg hx
  apply ((g.pull arg hx).piece_code (a := u) d.univSet hv).congr
  intro j
  rw [group_eq]
  rfl

noncomputable def labels (e : Domain x E) (ρ : ∀ i, Perm (E i))
    (h : Uniform x e.code (fun i a => e.code i (ρ i a))) :
    Domain x (fun i => Cycles.Label (ρ i)) :=
  e.ofSurjection (fun i => Cycles.label (ρ i)) (fun _ => Cycles.onto _)
    (fun i z => e.subsetCode i z.val) (fun i => (e.subsetCode_injective i).comp Subtype.val_injective)
    (group_uniform (ρ := ρ) e h)

end PlaneAccess
end Planar.Stack
end

-- Planar.MachineFilterAccess
section
/-!
# Access to the rotation system used in the proposal filter

A face is coded by the set of its darts. This gives a domain of
faces, separate from the domain of ordinary and charged indices.
-/

namespace Planar.Stack
open Equiv Rotation Sweep Sweep.Paths
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {D V : X → Type}
    {σ τ : ∀ i, Perm (D i)} {v : ∀ i, D i → V i}

structure FilterAccess (x : X → Word) {D V : X → Type}
    (σ τ : ∀ i, Perm (D i)) (v : ∀ i, D i → V i) where
  sites : Domain x V
  darts : Domain x D
  around : Uniform x darts.code (fun i a => darts.code i (σ i a))
  turn : Uniform x darts.code (fun i a => darts.code i (τ i a))
  site : Uniform x darts.code (fun i a => sites.code i (v i a))

namespace FilterAccess

variable (h : FilterAccess x σ τ v)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    FilterAccess y (fun j => σ (arg j)) (fun j => τ (arg j)) (fun j => v (arg j)) where
  sites := h.sites.pull arg hx
  darts := h.darts.pull arg hx
  around := h.around.pull arg hx
  turn := h.turn.pull arg hx
  site := h.site.pull arg hx

theorem next : Uniform x h.darts.code (fun i a => h.darts.code i ((σ i * τ i) a)) :=
  h.around.call Sigma.fst (fun u : Σ i, D i => τ u.1 u.2) h.darts.outer h.turn

noncomputable def shapeCode (i : X) (r : Sweep.Filter.Shape (V i) (D i)) :=
  pair (h.sites.subsetCode i r.L) (h.darts.table i (· ∈ r.marks))

theorem shape_iff {r : ∀ i, Sweep.Filter.Shape (V i) (D i)} :
    Can x (fun i => h.shapeCode i (r i)) ↔
      Can x (fun i => h.sites.subsetCode i (r i).L) ∧
        Decides h.darts.bind (fun u => u.2 ∈ (r u.1).marks) := by
  unfold shapeCode
  constructor
  · intro ht
    exact ⟨ht.fst,h.darts.lookup (p := fun u : Σ i, D i => (· ∈ (r u.1).marks))
      (arg := Sigma.fst) (a := Sigma.snd) (h.darts.lift ht.snd) h.darts.var⟩
  exact fun hp => hp.1.pair (h.darts.collect (fun i => (· ∈ (r i).marks)) hp.2)

end FilterAccess

end Planar.Stack

namespace Planar.Stack.FilterAccess
open Equiv Rotation Sweep Sweep.Paths
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {D V : X → Type}
    {σ τ : ∀ i, Perm (D i)} {v : ∀ i, D i → V i}
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (h : FilterAccess x σ τ v)
    {r t : ∀ i, Sweep.Filter.Shape (V i) (D i)} {B : ∀ i, Finset (Face (σ i * τ i))}
    {a b d e j : ∀ i, D i} {p q : ∀ i, Face (σ i * τ i)}
    {A : ∀ i, Finset (V i)}

noncomputable def corners (i : X) (F : Face (σ i * τ i)) :=
  Finset.univ.filter (fun d => face (σ i * τ i) d = F)

theorem mem_corners (i : X) (F : Face (σ i * τ i)) (d : D i) :
    d ∈ corners i F ↔ face (σ i * τ i) d = F := by
  simp [corners]

theorem corners_inj (i : X) : Function.Injective (corners (σ := σ) (τ := τ) i) := by
  intro F G he
  induction F using Quotient.inductionOn with
  | _ a =>
    exact (mem_corners ..).mp (he ▸ (mem_corners i (face (σ i * τ i) a) a).mpr rfl)

theorem corners_uniform : Uniform x h.darts.code
    (fun i a => h.darts.subsetCode i (corners i (face (σ i * τ i) a))) := by
  apply Can.congr (PlaneAccess.group_uniform (ρ := fun i => σ i * τ i) h.darts h.next)
  intro u
  apply congrArg (h.darts.subsetCode u.1)
  ext a
  exact (Tree.Radial.Cycles.mem_group ..).trans
    (Quotient.eq.symm.trans (mem_corners ..).symm)

noncomputable def faces : Domain x (fun i => Face (σ i * τ i)) :=
  h.darts.ofSurjection (fun i => face (σ i * τ i)) (by
    intro i F
    induction F using Quotient.inductionOn with
    | _ a => exact ⟨a,rfl⟩)
    (fun i F => h.darts.subsetCode i (corners i F))
    (fun i => (h.darts.subsetCode_injective i).comp (corners_inj i)) h.corners_uniform

theorem faceOf : Uniform x h.darts.code
    (fun i d => h.faces.code i (face (σ i * τ i) d)) :=
  h.corners_uniform

theorem orbit (ha : Can x (fun i => h.darts.code i (a i))) (hb : Can x (fun i => h.darts.code i (b i))) :
    Decides x (fun i => orb (σ i * τ i) (a i) (b i)) := by
  have he := h.faces.eq id (a := fun i => face (σ i * τ i) (a i))
    (b := fun i => face (σ i * τ i) (b i)) (h.faceOf.call id a (Can.refl x) ha)
    (h.faceOf.call id b (Can.refl x) hb)
  exact he.congr (fun _ => Quotient.eq)

end Planar.Stack.FilterAccess
end

-- Planar.FilterCoherent
section
/-!
# Outside the breaks the marked darts are exactly the changes of the masked future
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face φ)} {q : Face φ}

namespace Shape.coherent
variable (h : r.coherent φ τ v B k)
include h

theorem changes_side (hd : d ∈ r.marks) : ¬ (v d ∈ r.L ↔ v (τ d) ∈ r.L) :=
  fun he => h.cross hd (propext he)

theorem moves (d : D) : d ∈ moved (keep h.inv h.stable) ↔ d ∈ r.marks := by
  rw [moved_keep,mem_moved]
  exact ⟨And.right,fun hd => ⟨fun he => h.changes_side hd (by rw [he]),hd⟩⟩

theorem active_iff (q : Face φ) : q ∈ active φ (keep h.inv h.stable) ↔ r.live φ q := by
  rw [mem_active]
  exact exists_congr fun d => and_congr_left' (h.moves d)

theorem switches (hq : r.live φ q) (hb : q ∉ B) :
    (Interface.changes φ q (fun a => v a ∈ r.L)).card = 2 := by
  obtain ⟨he,hc⟩ := h.regular q ((h.active_iff q).mpr hq) hb
  rw [← he]
  exact hc

theorem on_live (hd : face φ d = q) (hq : r.live φ q) (hb : q ∉ B) :
    d ∈ r.marks ↔ ¬ (v d ∈ r.L ↔ v (φ d) ∈ r.L) := by
  have he := (h.regular q ((h.active_iff q).mpr hq) hb).1
  have hh := Finset.ext_iff.mp he d
  rw [mem_corners,h.moves,Interface.mem_changes] at hh
  exact ⟨fun ha => (hh.mp ⟨ha,hd⟩).2,fun ha => (hh.mpr ⟨hd,ha⟩).1⟩

theorem masked (d : D) (hb : face φ d ∉ B) :
    d ∈ r.marks ↔ ¬ (r.future φ v B d ↔ r.future φ v B (φ d)) := by
  by_cases hl : r.live φ (face φ d)
  · rw [r.future_iff rfl hl hb,r.future_iff (same_face φ d) hl hb]
    exact h.on_live rfl hl hb
  have hn : d ∉ r.marks := fun h => hl ⟨d,h,rfl⟩
  simp [future,same_face,hl,hn]

theorem exceptional_count : (r.exceptional φ B).card ≤ k := by
  have he : r.exceptional φ B ⊆ B.biUnion (corners φ (keep h.inv h.stable)) := by
    intro a ha
    obtain ⟨hm,hb⟩ := r.mem_exceptional.mp ha
    exact mem_biUnion.mpr ⟨_,hb,mem_corners.mpr ⟨(h.moves _).mpr hm,rfl⟩⟩
  exact (card_le_card he).trans (card_biUnion_le.trans h.bound)

end Shape.coherent

end Planar.Sweep.Filter
end

-- Planar.FilterParity
section
/-!
# A potential for the difference of two sets of marked darts

On the breaks the two markings agree pointwise. On every other face
the two masked future predicates give the local potential.
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face φ)} {q : Face φ}

structure Comparable (φ τ : Perm D) (v : D → α) (B : Finset (Face φ)) (k : ℕ)
    (r t : Shape α D) : Prop where
  left : r.coherent φ τ v B k
  right : t.coherent φ τ v B k
  breaks : r.exceptional φ B = t.exceptional φ B

noncomputable def toggle (r t : Shape α D) (d : D) : Bool :=
  decide (d ∈ r.marks) ^^ decide (d ∈ t.marks)

noncomputable def bitAt (r : Shape α D) (φ : Perm D) (v : D → α) (B : Finset (Face φ))
    (d : D) := decide (r.future φ v B d)

noncomputable def potential (r t : Shape α D) (φ : Perm D) (v : D → α)
    (B : Finset (Face φ)) (d : D) :=
  bitAt r φ v B d ^^ bitAt t φ v B d

theorem Shape.coherent.bit (h : r.coherent φ τ v B k) (d : D) (hb : face φ d ∉ B) :
    bitAt r φ v B (φ d) = (bitAt r φ v B d ^^ decide (d ∈ r.marks)) := by
  have he := h.masked d hb
  by_cases hx : r.future φ v B d <;> by_cases hy : r.future φ v B (φ d) <;>
    simp [bitAt,he,hx,hy]

namespace Comparable
variable (h : Comparable φ τ v B k r t)
include h

theorem local_step (d : D) :
    potential r t φ v B (φ d) = (potential r t φ v B d ^^ toggle r t d) := by
  by_cases hb : face φ d ∈ B
  · have hh : d ∈ r.marks ↔ d ∈ t.marks := by
      have hh := Finset.ext_iff.mp h.breaks d
      simpa only [Shape.mem_exceptional,hb,and_true] using hh
    simp [potential,bitAt,Shape.future,Shape.same_face,hb,toggle,hh]
  rw [potential,h.left.bit d hb,h.right.bit d hb,potential,toggle]
  generalize bitAt r φ v B d = a
  generalize bitAt t φ v B d = b
  generalize decide (d ∈ r.marks) = i
  generalize decide (d ∈ t.marks) = j
  cases a <;> cases b <;> cases i <;> cases j <;> rfl

theorem toggle_edge (d : D) : toggle r t (τ d) = toggle r t d := by
  simp [toggle,h.left.stable d,h.right.stable d]

theorem toggle_fixed (d : D) (hd : τ d = d) : toggle r t d = false := by
  have hn : d ∉ r.marks := fun ha => h.left.changes_side ha (by rw [hd])
  have hn' : d ∉ t.marks := fun ha => h.right.changes_side ha (by rw [hd])
  simp [toggle,hn,hn']

theorem signs (hf : Flat φ τ) :
    ∃ z, Sides φ τ (toggle r t) z := by
  obtain ⟨w,hw⟩ := edge_sign h.left.inv h.toggle_edge h.toggle_fixed
  exact Sheets.integrate (Sheets.twice hf h.toggle_edge _ w h.local_step hw)

end Comparable

end Planar.Sweep.Filter
end

-- Planar.SweepContact
section
/-!
# Contacts of the central classes

The central sites are H minus U. A class contains every central site
joined to it by a demand that misses one of the outside shores. Thus
demands shared with other classes are constantly mixed during the
central sweep.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop}
  {X Y S O D A B C W U V E H P Q L N T Z G : Finset α}

structure Central (es : Edges α) (ds : Charges α) (U H C : Finset α) : Prop where
  nonempty : C.Nonempty
  subset : C ⊆ H \ U
  closed : ∀ ⦃D⦄, Billed es ds D → ¬ Disjoint D C → ¬ Disjoint D ((H \ U) \ C) →
    ¬ Disjoint D U ∧ ¬ Disjoint D Hᶜ

def Contact (es : Edges α) (ds : Charges α) (U C G T : Finset α) :=
  ∃ D, Billed es ds D ∧ ¬ Disjoint D C ∧ ¬ Disjoint D G ∧ (Disjoint D U ∨ Disjoint D T)

omit [Fintype α] in
theorem classes_union (hu : U ⊆ H) (hc : C ⊆ H \ U) :
    U ∪ C ∪ ((H \ U) \ C) = H := by
  rw [union_assoc,union_sdiff_of_subset hc,union_sdiff_of_subset hu]

omit [Fintype α] in
theorem classes_diff (hu : U ⊆ H) (hc : C ⊆ H \ U) :
    U ∪ ((H \ U) \ C) = H \ C := by
  have hh : U ⊆ H \ C := subset_sdiff.mpr ⟨hu,(subset_sdiff.mp hc).2.symm⟩
  rw [sdiff_right_comm,union_sdiff_of_subset hh]

theorem Central.independent (h : Central es ds U H C) (hu : U ⊆ H) :
    Independent es ds U C ((H \ U) \ C) := by
  intro D hd h₁ h₂
  rw [classes_union hu h.subset]
  exact h.closed hd h₁ h₂

theorem Central.price (h : Central es ds U H C) (hu : U ⊆ H) (perm : Finset α → Prop) :
    (refined ds es perm).price (U ∪ C) + (refined ds es perm).price (H \ C) =
      (refined ds es perm).price U + (refined ds es perm).price H := by
  have hh := (h.independent hu).price perm
  rwa [classes_union hu h.subset,classes_diff hu h.subset] at hh

theorem Central.drop (h : Central es ds U H C)
    (hm : (refined ds es perm).MinOn U H U) (hs : (refined ds es perm).Separates U H) :
    (refined ds es perm).price (H \ C) < (refined ds es perm).price H := by
  have hsub : U ⊂ U ∪ C := by
    obtain ⟨a,ha⟩ := h.nonempty
    exact ⟨subset_union_left,fun hh => (mem_sdiff.mp (h.subset ha)).2 (hh (mem_union_right _ ha))⟩
  have hlt := hm.lt_of_ssuperset hs hsub (union_subset hm.upper (h.subset.trans sdiff_subset))
  by_contra! hn
  exact (add_lt_add_of_lt_of_le hlt hn).ne (h.price hm.upper perm).symm

theorem Central.missing (h : Central es ds U H C) (hu : U ⊆ H)
    (hn : ¬ Contact es ds U C G (H ∪ G)ᶜ) :
    Independent es ds (H \ C) C G := by
  intro D hd h₁ h₂
  have hn' : ¬ (Disjoint D U ∨ Disjoint D (H ∪ G)ᶜ) :=
    fun hh => hn ⟨D,hd,h₁,h₂,hh⟩
  have hh : U ⊆ H \ C := subset_sdiff.mpr ⟨hu,(subset_sdiff.mp h.subset).2.symm⟩
  rw [sdiff_union_of_subset (h.subset.trans sdiff_subset)]
  exact ⟨fun h => hn' (.inl (h.mono_right hh)), fun h => hn' (.inr h)⟩

theorem Central.drop_extended (h : Central es ds U H C)
    (hm : (refined ds es perm).MinOn U H U) (hs : (refined ds es perm).Separates U H)
    (hn : ¬ Contact es ds U C G (H ∪ G)ᶜ) :
    (refined ds es perm).price (H \ C ∪ G) < (refined ds es perm).price (H ∪ G) := by
  have he := (h.missing hm.upper hn).price perm
  rw [sdiff_union_of_subset (h.subset.trans sdiff_subset)] at he
  by_contra! hle
  exact (add_lt_add_of_lt_of_le (h.drop hm hs) hle).ne he.symm

theorem Central.contact_last (h : Central es ds U H C)
    (hm : (refined ds es perm).MinOn U H U) (hs : (refined ds es perm).Separates U H)
    (hy : (refined ds es perm).MinOn U (H ∪ G) (H ∪ G)) :
    Contact es ds U C G (H ∪ G)ᶜ := by
  by_contra hn
  have hh : U ⊆ H \ C := subset_sdiff.mpr ⟨hm.upper,(subset_sdiff.mp h.subset).2.symm⟩
  exact (h.drop_extended hm hs hn).not_ge (hy.le (hh.trans subset_union_left)
    (union_subset_union_left sdiff_subset))

theorem Central.missing_future (h : Central es ds U H C)
    (hm : (refined ds es perm).MinOn U H U) (hs : (refined ds es perm).Separates U H)
    (hg : Disjoint H G) (hn : ¬ Contact es ds U C (H ∪ G)ᶜ G) :
    (refined ds es perm).price (G ∪ C) < (refined ds es perm).price G := by
  have he : (H ∪ (H ∪ G)ᶜ)ᶜ = G := by
    ext a
    by_cases ha : a ∈ H
    · simp [ha,disjoint_left.mp hg ha]
    · simp [ha]
  have he' : (H \ C ∪ (H ∪ G)ᶜ)ᶜ = G ∪ C := by
    ext a
    have hc : a ∈ C → a ∈ H := fun ha => (mem_sdiff.mp (h.subset ha)).1
    have hd : a ∈ H → a ∉ G := fun ha => disjoint_left.mp hg ha
    by_cases h₁ : a ∈ H <;> by_cases h₂ : a ∈ C <;> simp_all
  have hn' : ¬ Contact es ds U C (H ∪ G)ᶜ (H ∪ (H ∪ G)ᶜ)ᶜ := by rwa [he]
  have hlt := h.drop_extended hm hs hn'
  have sy := (refined_symmetric ds es perm).states
  rwa [← sy (H \ C ∪ (H ∪ G)ᶜ),← sy (H ∪ (H ∪ G)ᶜ),he,he'] at hlt

end Planar.Sweep
end

-- Planar.SweepFew
section
/-!
# Counting selected components

A bound applies to each finite family of distinct components satisfying
the predicate. This formulation permits projecting components of a
larger shore to components of either of two smaller shores.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r : Finset α → Prop} {m n : ℕ}

noncomputable def components (es : Edges α) (X : Finset α) : Finset (Finset α) := by
  classical
  exact X.powerset.filter fun D => Component es D X

@[simp] theorem mem_components : D ∈ components es X ↔ Component es D X := by
  classical
  unfold components
  rw [mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_powerset.mpr h.subset,h⟩⟩

def Few (es : Edges α) (X : Finset α) (p : Finset α → Prop) (n : ℕ) :=
  ∀ ⦃t : Finset (Finset α)⦄, (∀ D ∈ t, Component es D X ∧ p D) → t.card ≤ n

theorem Few.all : Few es X (fun _ => True) n ↔ (components es X).card ≤ n := by
  constructor
  · intro h
    exact h (fun _ h => ⟨mem_components.mp h,trivial⟩)
  · intro h _ ht
    exact (card_le_card (fun D h => mem_components.mpr (ht D h).1)).trans h

theorem Few.filter [DecidablePred p] :
    Few es X p n ↔ ((components es X).filter p).card ≤ n := by
  constructor
  · intro h
    exact h (fun _ h => ⟨mem_components.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  · intro h _ ht
    exact (card_le_card (fun D h => mem_filter.mpr
      ⟨mem_components.mpr (ht D h).1,(ht D h).2⟩)).trans h

theorem Few.mono (h : Few es X p m) (hh : m ≤ n) : Few es X p n :=
  fun _ ht => (h ht).trans hh

theorem Few.of_imp (h : Few es X p n)
    (hi : ∀ ⦃D⦄, Component es D X → q D → p D) : Few es X q n :=
  fun _ ht => h (fun _ hd => ⟨(ht _ hd).1,hi (ht _ hd).1 (ht _ hd).2⟩)

theorem Few.zero (h : ∀ ⦃D⦄, Component es D X → ¬ p D) : Few es X p n := by
  intro t ht
  have he : t = ∅ := eq_empty_of_forall_notMem fun D hd => h (ht D hd).1 (ht D hd).2
  simp [he]

theorem Few.one (h : ∀ ⦃D E⦄, Component es D X → Component es E X → p D → p E → D = E) :
    Few es X p 1 := by
  intro t ht
  exact card_le_one.mpr (fun D hd E he => h (ht D hd).1 (ht E he).1 (ht D hd).2 (ht E he).2)

theorem Few.eq (h : Few es X p 1) (hd : Component es D X) (he : Component es E X)
    (h₁ : p D) (h₂ : p E) : D = E := by
  have hh : ({D,E} : Finset (Finset α)).card ≤ 1 := by
    apply h
    intro W hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨hd,h₁⟩
    · rw [mem_singleton.mp hw]
      exact ⟨he,h₂⟩
  exact card_le_one.mp hh D (show D ∈ ({D,E} : Finset (Finset α)) by simp)
    E (show E ∈ ({D,E} : Finset (Finset α)) by simp)

theorem Few.combine (hp : Few es X p n) (hq : Few es X q m)
    (hr : ∀ ⦃D⦄, Component es D X → r D → p D ∨ q D) : Few es X r (n + m) := by
  classical
  intro t ht
  have h₁ : (t.filter p).card ≤ n := by
    apply hp
    intro D hd
    exact ⟨(ht D (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  have h₂ : (t.filter fun D => ¬ p D).card ≤ m := by
    apply hq
    intro D hd
    obtain ⟨hd,hp'⟩ := mem_filter.mp hd
    obtain ⟨he,hr'⟩ := ht D hd
    exact ⟨he,(hr he hr').resolve_left hp'⟩
  have hh := card_filter_add_card_filter_not (s := t) p
  omega

theorem Few.meeting (h : Spans es P) (hs : P ⊆ X) :
    Few es X (fun D => ¬ Disjoint D P) 1 := by
  apply one
  intro D E hd he hD hE
  obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hD
  obtain ⟨b,hb,hb'⟩ := not_disjoint_iff.mp hE
  have hsub := h.trapped hs hd.closed ⟨a,ha',ha⟩
  exact hd.same he (fun hh => disjoint_left.mp hh (hsub hb') hb)

theorem Few.lift (h : Few es Y q n)
    (hp : ∀ ⦃D⦄, Component es D X → p D → ∃ E, Component es E Y ∧ q E ∧ E ⊆ D) :
    Few es X p n := by
  classical
  intro t ht
  have he : ∀ D ∈ t, ∃ E, Component es E Y ∧ q E ∧ E ⊆ D :=
    fun D hD => hp (ht D hD).1 (ht D hD).2
  let f : Finset α → Finset α := fun D => if hD : D ∈ t then (he D hD).choose else ∅
  have hf : ∀ D ∈ t, Component es (f D) Y ∧ q (f D) ∧ f D ⊆ D := by
    intro D hD
    simp [f,hD]
    exact (he D hD).choose_spec
  have hinj : Set.InjOn f (↑t : Set (Finset α)) := by
    intro D hD E hE he
    obtain ⟨a,ha⟩ := (hf D hD).1.nonempty
    exact (ht D hD).1.same (ht E hE).1 (fun hh =>
      disjoint_left.mp hh ((hf D hD).2.2 ha) ((hf E hE).2.2 (he ▸ ha)))
  rw [← card_image_of_injOn hinj]
  apply h
  intro E hE
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hE
  exact ⟨(hf D hD).1,(hf D hD).2.1⟩

theorem Component.contains (h : Component es D X) (hy : Y ⊆ X)
    (hh : ¬ Disjoint D Y) : ∃ E, Component es E Y ∧ E ⊆ D := by
  obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hh
  obtain ⟨E,he,hsub⟩ := (spans_singleton es a).component (singleton_nonempty a)
    (singleton_subset_iff.mpr ha')
  exact ⟨E,he,he.connected.trapped (he.subset.trans hy) h.closed
    ⟨a,hsub (mem_singleton_self _),ha⟩⟩

end Planar.Sweep
end

-- Planar.SweepJoins
section
/-!
# Classes joined on demands missing a shore

For connectivity, the spokes of one face center can be represented
by pairwise adjacency between its sites. This graph is used only for
components. All costs continue to use the original ordinary edges.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es es' : Edges α}
  {ds : Charges α} {perm : Finset α → Prop}
  {X Y S O D A B C W U V E H P Q L N T Z G : Finset α}

theorem Spans.lift (h : Spans es X) (he : ∀ e ∈ es, e ∈ es') : Spans es' X := by
  intro C hc hn
  obtain ⟨e,he',hh⟩ := h C hc hn
  exact ⟨e,he e he',hh⟩

omit [DecidableEq α] in
theorem Links.lift (h : Links es X Y) (he : ∀ e ∈ es, e ∈ es') : Links es' X Y := by
  obtain ⟨e,he',hh⟩ := h
  exact ⟨e,he e he',hh⟩

theorem Component.covers {x : α} (es : Edges α) (h : x ∈ X) :
    ∃ D, Component es D X ∧ x ∈ D := by
  obtain ⟨D,hd,hsub⟩ := (spans_singleton es x).component (singleton_nonempty x)
    (singleton_subset_iff.mpr h)
  exact ⟨D,hd,hsub (mem_singleton_self _)⟩

theorem components_partition (es : Edges α) (X : Finset α) :
    ((components es X : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id ∧
      (components es X).biUnion id = X := by
  constructor
  · exact fun _ h _ h' hn => (mem_components.mp h).disjoint (mem_components.mp h') hn
  · ext x
    constructor
    · intro hx
      obtain ⟨D,hD,ha⟩ := mem_biUnion.mp hx
      exact (mem_components.mp hD).subset ha
    · intro hx
      obtain ⟨D,hD,ha⟩ := Component.covers es hx
      exact mem_biUnion.mpr ⟨D,mem_components.mpr hD,ha⟩

variable [Fintype α]

noncomputable def joins (es : Edges α) (ds : Charges α) (U O : Finset α) : Edges α := by
  classical
  exact es ++ ((univ ×ˢ univ).filter (fun e : α × α => ∃ D, Billed es ds D ∧ e.1 ∈ D ∧ e.2 ∈ D ∧
    (Disjoint D U ∨ Disjoint D O))).toList

theorem mem_joins {e : α × α} :
    e ∈ joins es ds U O ↔ e ∈ es ∨ ∃ D, Billed es ds D ∧ e.1 ∈ D ∧ e.2 ∈ D ∧
      (Disjoint D U ∨ Disjoint D O) := by
  classical
  unfold joins
  rw [List.mem_append,mem_toList,mem_filter]
  simp only [mem_product,mem_univ,true_and]

theorem ordinary_joins (ds : Charges α) (U O : Finset α) :
    ∀ e ∈ es, e ∈ joins es ds U O :=
  fun _ h => mem_joins.mpr (.inl h)

theorem joins_mono (hu : X ⊆ U) (ho : Y ⊆ O) :
    ∀ e ∈ joins es ds U O, e ∈ joins es ds X Y := by
  intro e he
  rw [mem_joins] at he ⊢
  rcases he with h | ⟨D,hd,h₁,h₂,hh⟩
  · exact .inl h
  · exact .inr ⟨D,hd,h₁,h₂,hh.imp (fun h => h.mono_right hu) (fun h => h.mono_right ho)⟩

theorem joins_swap : ∀ e ∈ joins es ds U O, e ∈ joins es ds O U := by
  intro e he
  rw [mem_joins] at he ⊢
  rcases he with h | ⟨D,hd,h₁,h₂,hh⟩
  · exact .inl h
  · exact .inr ⟨D,hd,h₁,h₂,hh.symm⟩

theorem Contact.link (h : Contact es ds U C G T) : Links (joins es ds U T) C G := by
  obtain ⟨D,hd,hc,hg,hh⟩ := h
  obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hc
  obtain ⟨b,hb,hb'⟩ := not_disjoint_iff.mp hg
  exact ⟨(a,b),mem_joins.mpr (.inr ⟨D,hd,ha,hb,hh⟩),.inl ⟨ha',hb'⟩⟩

theorem Component.central (h : Component (joins es ds U Hᶜ) C (H \ U)) :
    Central es ds U H C := by
  refine ⟨h.nonempty,h.subset,?_⟩
  intro D hd h₁ h₂
  have hn : ¬ (Disjoint D U ∨ Disjoint D Hᶜ) := by
    intro hh
    exact h.closed (Contact.link (es := es) (ds := ds) ⟨D,hd,h₁,h₂,hh⟩)
  exact not_or.mp hn

end Planar.Sweep
end

-- Planar.SweepInterfaceCells
section
/-!
# Components within cells

A component belongs to a unique cell because it is nonempty. This
permits using the family of all cell components directly, without
requiring any ambient enumeration of labels.
-/

namespace Planar.Sweep.Interface

open Finset Demand

variable {V C : Type} [DecidableEq V] [Fintype V] {es : Edges V}
  {c : V → C} {a : C} {X : Finset V} {x y : V}

noncomputable def cell (c : V → C) (a : C) : Finset V := by
  classical
  exact univ.filter (fun x => c x = a)

omit [DecidableEq V] in
@[simp] theorem mem_cell : x ∈ cell c a ↔ c x = a := by
  classical
  simp [cell]

noncomputable def pieces (es : Edges V) (c : V → C) : Finset (Finset V) := by
  classical
  exact univ.powerset.filter (fun X => ∃ a, Component es X (cell c a))

theorem mem_pieces : X ∈ pieces es c ↔ ∃ a, Component es X (cell c a) := by
  classical
  simp [pieces]

theorem exists_piece (es : Edges V) (c : V → C) (x : V) :
    ∃ X, Component es X (cell c (c x)) ∧ x ∈ X :=
  Component.covers es (mem_cell.mpr rfl)

noncomputable def piece (es : Edges V) (c : V → C) (x : V) :=
  (exists_piece es c x).choose

theorem piece_component (es : Edges V) (c : V → C) (x : V) :
    Component es (piece es c x) (cell c (c x)) :=
  (exists_piece es c x).choose_spec.1

theorem mem_piece (es : Edges V) (c : V → C) (x : V) : x ∈ piece es c x :=
  (exists_piece es c x).choose_spec.2

theorem piece_eq (h : Component es X (cell c a)) (hx : x ∈ X) :
    piece es c x = X := by
  have he := piece_component es c x
  rw [mem_cell.mp (h.subset hx)] at he
  exact he.same h (fun hn => disjoint_left.mp hn (mem_piece ..) hx)

theorem piece_same (h : Links es {x} {y}) (hc : c x = c y) :
    piece es c x = piece es c y := by
  have he := piece_component es c y
  apply piece_eq he
  by_contra hn
  have hh : {x} ⊆ cell c (c y) \ piece es c y :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_cell.mpr hc,hn⟩)
  exact he.closed (h.symm.mono (singleton_subset_iff.mpr (mem_piece ..)) hh)

theorem binary_count (es : Edges V) (X : Finset V) :
    (pieces es (· ∈ X)).card = (components es X).card + (components es Xᶜ).card := by
  have he : pieces es (· ∈ X) = components es X ∪ components es Xᶜ := by
    have h₁ : cell (· ∈ X) True = X := by ext x; simp [mem_cell]
    have h₂ : cell (· ∈ X) False = Xᶜ := by ext x; simp [mem_cell]
    ext D
    rw [mem_pieces,mem_union,mem_components,mem_components]
    constructor
    · rintro ⟨p,hp⟩
      by_cases h : p
      · rw [propext (iff_true_intro h),h₁] at hp
        exact .inl hp
      · rw [propext (iff_false_intro h),h₂] at hp
        exact .inr hp
    · rintro (h|h)
      · exact ⟨True,by rwa [h₁]⟩
      · exact ⟨False,by rwa [h₂]⟩
  rw [he,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro D h₁ h₂
  have hd := mem_components.mp h₁
  obtain ⟨x,hx⟩ := hd.nonempty
  exact mem_compl.mp ((mem_components.mp h₂).subset hx) (hd.subset hx)

end Planar.Sweep.Interface
end

-- Planar.SweepChanges
section
/-!
# Changes of labels around one part of a plane bipartite map

The multigraph is represented by its dart rotation and edge involution.
For each face we reserve two distinct darts at which a change cannot
occur. If a face has length two it supplies both darts. Otherwise two
darts based at the opposite color suffice.
-/

namespace Planar.Sweep

open Finset Equiv Rotation

variable {D B : Type} [Fintype D]
  {σ τ : Perm D} {color : D → Bool} {label : D → B}

structure Bipartite (σ τ : Perm D) (color : D → Bool) : Prop where
  flat : Flat σ τ
  edge : Function.Involutive τ
  vertex : ∀ d, color (σ d) = color d
  flip : ∀ d, color (τ d) = !color d

/-- The two neighboring exits at the first part's vertex are d and σd. -/
def ChangesAt (σ τ : Perm D) (color : D → Bool) (label : D → B) (d : D) : Prop :=
  color d = true ∧ label (τ d) ≠ label (τ (σ d))

instance [DecidableEq B] (σ τ : Perm D) (color : D → Bool) (label : D → B) (d : D) :
    Decidable (ChangesAt σ τ color label d) := by
  unfold ChangesAt
  infer_instance

theorem Bipartite.face_flip (h : Bipartite σ τ color) (d : D) :
    color ((σ * τ) d) = !color d := (h.vertex _).trans (h.flip _)

theorem Bipartite.edge_bound (h : Bipartite σ τ color) : cyc τ * 2 ≤ Fintype.card D := by
  have hn : ∀ d, τ d ≠ d := by
    intro d he
    have hh := h.flip d
    rw [he] at hh
    cases color d <;> simp_all
  apply cyc_mul_le _ (fun d i => if i = 0 then d else τ d)
  · intro d i
    split
    · exact (orb _).refl _
    · exact orb_apply _ _
  · intro d i j he
    dsimp only at he
    split at he <;> split at he <;> first | omega | exact (hn d he).elim | exact (hn d he.symm).elim

theorem Bipartite.no_change_of_color (h : Bipartite σ τ color) {d : D}
    (hd : color d = true) : ¬ ChangesAt σ τ color label (τ d) := by
  intro hc
  have h' := hc.1
  rw [h.flip,hd] at h'
  contradiction

theorem Bipartite.no_change_of_digon (h : Bipartite σ τ color)
    (hl : ∀ d, label (σ d) = label d) {d : D} (hd : (σ * τ) ((σ * τ) d) = d) :
    ¬ ChangesAt σ τ color label (τ d) := by
  intro hc
  apply hc.2
  rw [h.edge d]
  exact (congrArg label hd.symm).trans (hl _)

theorem Bipartite.reserve (h : Bipartite σ τ color) (hl : ∀ d, label (σ d) = label d) (d : D) :
    ∃ a b, orb (σ * τ) a d ∧ orb (σ * τ) b d ∧ a ≠ b ∧
      ¬ ChangesAt σ τ color label (τ a) ∧ ¬ ChangesAt σ τ color label (τ b) := by
  obtain ⟨a,ha,ha'⟩ : ∃ a, orb (σ * τ) a d ∧ color a = true := by
    cases he : color d with
    | true => exact ⟨d,(orb _).refl _,he⟩
    | false => exact ⟨(σ * τ) d,orb_apply ..,by rw [h.face_flip,he]; rfl⟩
  have hb := (orb _).trans (orb_apply (σ * τ) a) ha
  by_cases hh : (σ * τ) ((σ * τ) a) = a
  · have hn : a ≠ (σ * τ) a := by
      intro he
      have hh' := h.face_flip a
      rw [← he,ha'] at hh'
      contradiction
    exact ⟨a,(σ * τ) a,ha,hb,hn,h.no_change_of_color ha',
      h.no_change_of_digon hl (congrArg (fun z => (σ * τ) z) hh)⟩
  · exact ⟨a,(σ * τ) ((σ * τ) a),ha,(orb _).trans (orb_apply ..) hb,Ne.symm hh,
      h.no_change_of_color ha',h.no_change_of_color (by rw [h.face_flip,h.face_flip,ha'];rfl)⟩

theorem Bipartite.unchanged [DecidableEq B] (h : Bipartite σ τ color)
    (hl : ∀ d, label (σ d) = label d) :
    cyc (σ * τ) * 2 ≤ (univ.filter fun d => ¬ ChangesAt σ τ color label d).card := by
  classical
  let s := univ.filter fun d => ¬ ChangesAt σ τ color label d
  choose a b ha hb hn h₁ h₂ using h.reserve hl
  let f (z : Quotient (orb (σ * τ)) × Fin 2) : s :=
    if z.2 = 0 then ⟨τ (a z.1.out),mem_filter.mpr ⟨mem_univ _,h₁ _⟩⟩
    else ⟨τ (b z.1.out),mem_filter.mpr ⟨mem_univ _,h₂ _⟩⟩
  have he (q : Quotient (orb (σ * τ))) (i : Fin 2) :
      Quotient.mk (orb (σ * τ)) (τ (f (q,i)).val) = q := by
    dsimp only [f]
    split
    · rw [h.edge]
      exact (Quotient.sound (ha q.out)).trans (Quotient.out_eq _)
    · rw [h.edge]
      exact (Quotient.sound (hb q.out)).trans (Quotient.out_eq _)
  have hi : Function.Injective f := by
    rintro ⟨q,i⟩ ⟨r,j⟩ hij
    have hq : q = r := (he q i).symm.trans
      ((congrArg (fun x : s => Quotient.mk (orb (σ * τ)) (τ x.val)) hij).trans (he r j))
    subst r
    refine Prod.ext rfl ?_
    change i = j
    have hv := congrArg Subtype.val hij
    dsimp only [f] at hv
    split at hv <;> split at hv <;> dsimp only at *
    · omega
    · exact (hn _ (τ.injective hv)).elim
    · exact (hn _ (τ.injective hv.symm)).elim
    · omega
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Fin 2),Fintype.card_fin,
    Nat.card_eq_fintype_card (α := s),Fintype.card_coe] at hc
  exact hc

end Planar.Sweep
end

-- Planar.SweepChangesBound
section
/-!
# Plane bipartite change bound

The Euler inequality counts the nonempty vertex orbits and allows
any additional isolated vertices in the supplied part sizes.
-/

namespace Planar.Sweep

open Finset Equiv Rotation

variable {D B : Type} [Fintype D] [DecidableEq B]
  {σ τ : Perm D} {color : D → Bool} {label : D → B}
  {t b : ℕ}

def changes (σ τ : Perm D) (color : D → Bool) (label : D → B) :=
  (univ.filter (ChangesAt σ τ color label)).card

theorem Bipartite.change_bound [Nonempty D] (h : Bipartite σ τ color)
    (hl : ∀ d, label (σ d) = label d) :
    changes σ τ color label + 4 ≤ 2 * cyc σ := by
  have hh := h.unchanged hl
  have he := h.edge_bound
  have hv := h.flat
  have : Nonempty (Quotient (conn σ τ)) := ⟨Quotient.mk _ (Classical.choice ‹Nonempty D›)⟩
  have hc : 0 < comps σ τ := Nat.card_pos
  have hf := card_filter_add_card_filter_not (s := univ) (ChangesAt σ τ color label)
  rw [card_univ] at hf
  unfold changes
  unfold Flat at hv
  omega

theorem Bipartite.changes_le [Nonempty D] (h : Bipartite σ τ color)
    (hl : ∀ d, label (σ d) = label d) (hv : cyc σ ≤ t + b) :
    changes σ τ color label ≤ 2 * (t + b) - 4 := by
  have := h.change_bound hl
  omega

theorem Bipartite.circle [Nonempty D] (h : Bipartite σ τ color)
    (hl : ∀ d, label (σ d) = label d) (hv : cyc σ ≤ 1 + b) :
    changes σ τ color label ≤ 2 * b - 2 := by
  have := h.change_bound hl
  omega

theorem Bipartite.three_parts (h : Bipartite σ τ color)
    (hl : ∀ d, label (σ d) = label d) (hv : cyc σ ≤ t + b)
    (ht : 3 * t ≤ changes σ τ color label) : t ≤ 2 * b - 4 := by
  by_cases hn : Nonempty D
  · have := h.change_bound hl
    omega
  · have he : (univ : Finset D) = ∅ := eq_empty_of_forall_notMem fun d _ => hn ⟨d⟩
    simp [changes,he] at ht
    omega

end Planar.Sweep
end

-- Planar.SweepChangeWitness
section
/-!
# Three contacts give three changes

A rotation orbit with distinct labels contains a change after the last
occurrence of each label before the next different one. Only the
existence of such a corner is needed. This avoids assuming that each
label occurs exactly once or that the map is simple.
-/

namespace Planar.Sweep

open Finset Equiv Rotation

variable {D B I : Type} [Fintype D]
  {σ τ : Perm D} {color : D → Bool} {label : D → B}

theorem rotation_invariant (σ : Perm D) (p : D → Prop)
    (h : ∀ d, p d → p (σ d)) : ∀ d, p (σ d) = p d := by
  classical
  let s := univ.filter p
  have he : s.image σ = s := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_univ _,h d (mem_filter.mp hd).2⟩
    · rw [card_image_of_injective _ σ.injective]
  intro d
  apply propext
  refine ⟨?_,h d⟩
  intro hd
  have hs : σ d ∈ s := mem_filter.mpr ⟨mem_univ _,hd⟩
  rw [← he] at hs
  obtain ⟨a,ha,ha'⟩ := mem_image.mp hs
  exact σ.injective ha' ▸ (mem_filter.mp ha).2

theorem Bipartite.change_after (h : Bipartite σ τ color)
    {a b : D} (ha : color a = true) (hV : orb σ a b)
    (hne : label (τ a) ≠ label (τ b)) :
    ∃ d, orb σ a d ∧ ChangesAt σ τ color label d ∧ label (τ d) = label (τ a) := by
  by_contra hn
  let p := fun d => orb σ a d ∧ label (τ d) = label (τ a)
  have hp : ∀ d, p d → p (σ d) := by
    rintro d ⟨hd,he⟩
    refine ⟨(orb σ).trans hd ((orb σ).symm (orb_apply σ d)),?_⟩
    have hc : color d = true := (orb_const h.vertex a d hd).symm.trans ha
    by_contra hh
    exact hn ⟨d,hd,⟨hc,fun e => hh (e.symm.trans he)⟩,he⟩
  have hb : p b := (orb_const (rotation_invariant σ p hp) a b hV) ▸
    (show p a from ⟨(orb σ).refl a,rfl⟩)
  exact hne hb.2.symm

variable [Fintype I] [DecidableEq B]

theorem Bipartite.many_changes (h : Bipartite σ τ color) (d : I → Fin 3 → D)
    (hc : ∀ i j, color (d i j) = true)
    (hv : ∀ i j i' j', orb σ (d i j) (d i' j') ↔ i = i')
    (hl : ∀ i, Function.Injective (fun j => label (τ (d i j)))) :
    3 * Fintype.card I ≤ changes σ τ color label := by
  have hh (i : I) (j : Fin 3) : ∃ a, orb σ (d i j) a ∧ ChangesAt σ τ color label a ∧
      label (τ a) = label (τ (d i j)) := by
    obtain ⟨k,hk⟩ : ∃ k : Fin 3, j ≠ k := by
      by_cases hj : j = 0
      · exact ⟨1,by omega⟩
      · exact ⟨0,hj⟩
    exact h.change_after (hc i j) ((hv i j i k).mpr rfl) (fun he => hk (hl i he))
  choose a ha hchange he using hh
  let s := univ.filter (ChangesAt σ τ color label)
  let f (z : I × Fin 3) : s := ⟨a z.1 z.2,mem_filter.mpr ⟨mem_univ _,hchange _ _⟩⟩
  have hi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ hf
    have heq : a i j = a i' j' := congrArg Subtype.val hf
    have h₁ := ha i j
    rw [heq] at h₁
    have hii := (hv i j i' j').mp ((orb σ).trans h₁ ((orb σ).symm (ha i' j')))
    subst i'
    exact Prod.ext rfl (hl i ((he i j).symm.trans
      ((congrArg (fun x => label (τ x)) heq).trans (he i j'))))
  have hs := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.mul_comm] at hs
  exact hs

theorem Bipartite.three_neighbors {b : ℕ} (h : Bipartite σ τ color)
    (hv : cyc σ ≤ Fintype.card I + b) (hlabel : ∀ d, label (σ d) = label d)
    (d : I → Fin 3 → D) (hc : ∀ i j, color (d i j) = true)
    (horb : ∀ i j i' j', orb σ (d i j) (d i' j') ↔ i = i')
    (hl : ∀ i, Function.Injective (fun j => label (τ (d i j)))) :
    Fintype.card I ≤ 2 * b - 4 :=
  h.three_parts hlabel hv (h.many_changes d hc horb hl)

end Planar.Sweep
end

-- Planar.SweepThreeParts
section
/-!
# Three-part count on a plane graph and its minors

The incidence graph of disjoint connected networks can be represented
as a graph minor. Once every first-part vertex has three distinct
neighbors, its part has at most twice the size of the second part.
Isolated vertices in the second part are harmless.
-/

namespace Planar.Sweep

open Finset Equiv Rotation

variable {V D : Type} {G : SimpleGraph V} [Fintype G.Dart] {σ : Perm G.Dart}

theorem bipartite_rotation (h : Plane σ) (color : V → Bool)
    (hb : ∀ ⦃x y⦄, G.Adj x y → color y = !color x) :
    Bipartite σ (reverse G) (fun d => color d.toProd.1) :=
  ⟨h.flat,SimpleGraph.Dart.symm_symm,fun d =>
    congrArg color ((h.order ..).mp (orb_apply σ d)),fun d => hb d.adj⟩

variable [Fintype V]

section
variable [DecidableEq V]

theorem three_part_bound (h : Plane σ) (s : Finset V)
    (hb : ∀ ⦃x y⦄, G.Adj x y → (x ∈ s ↔ y ∉ s))
    (hn : ∀ x ∈ s, ∃ f : Fin 3 → V, Function.Injective f ∧ ∀ j, G.Adj x (f j)) :
    s.card ≤ 2 * sᶜ.card - 4 := by
  let col := fun x => decide (x ∈ s)
  have hc : ∀ ⦃x y⦄, G.Adj x y → col y = !col x := by
    intro x y he
    by_cases ha : x ∈ s
    · simp [col,ha,(hb he).mp ha]
    · have h' : y ∈ s := Classical.byContradiction (fun hh => ha ((hb he).mpr hh))
      simp [col,ha,h']
  have hh := bipartite_rotation h col hc
  choose f hf hG using (fun i : s => hn i i.property)
  let d (i : s) (j : Fin 3) : G.Dart := ⟨(i.val,f i j),hG i j⟩
  let label := fun a : G.Dart => a.toProd.1
  have hv : cyc σ ≤ Fintype.card s + sᶜ.card := by
    rw [Fintype.card_coe,card_add_card_compl]
    exact h.vertex_count
  have hl : ∀ a, label (σ a) = label a := fun a => (h.order ..).mp (orb_apply ..)
  have hf' : ∀ i j, col (d i j).toProd.1 = true := fun i _ => decide_eq_true i.property
  have hd : ∀ i j i' j', orb σ (d i j) (d i' j') ↔ i = i' := by
    intro i j i' j'
    rw [h.order]
    exact Subtype.ext_iff.symm
  have hi : ∀ i, Function.Injective (fun j => label (reverse G (d i j))) := hf
  simpa only [Fintype.card_coe] using hh.three_neighbors hv hl d hf' hd hi

end

theorem three_part_minor {W : Type} [LinearOrder V] [Fintype D]
    {H : SimpleGraph W} {ρ τ : Perm D} {v : D → W}
    (hp : Presentation H ρ τ v) (hm : Drawing.IsMinor G H) (s : Finset V)
    (hb : ∀ ⦃x y⦄, G.Adj x y → (x ∈ s ↔ y ∉ s))
    (hn : ∀ x ∈ s, ∃ f : Fin 3 → V, Function.Injective f ∧ ∀ j, G.Adj x (f j)) :
    s.card ≤ 2 * (Fintype.card V - s.card) - 4 := by
  obtain ⟨_,_,_,hr⟩ := hp.minor hm
  obtain ⟨_,h⟩ := hr.plane
  have hc := three_part_bound h s hb hn
  have ht := card_add_card_compl s
  omega

end Planar.Sweep
end

-- Planar.SweepNetworkBound
section
/-!
# Disjoint connected networks meeting three exterior pieces

Contract the members of each family in a single plane presentation.
No edge between two members of the same family is needed in the
minor. Each network of the first family needs exits to just three
distinct members of the second.
-/

namespace Planar.Sweep

open Finset Equiv Rotation

variable {V D I J : Type} {G : SimpleGraph V}

def Touching (G : SimpleGraph V) (X Y : Set V) :=
  ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

def incidence (G : SimpleGraph V) (X : I → Set V) (Y : J → Set V) :
    SimpleGraph (I ⊕ J) where
  Adj
    | .inl i, .inr j => Touching G (X i) (Y j)
    | .inr j, .inl i => Touching G (X i) (Y j)
    | _, _ => False
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> exact id
  loopless := ⟨by intro x; cases x <;> exact id⟩

theorem incidence_minor {X : I → Set V} {Y : J → Set V}
    (hx : ∀ i, (G.induce (X i)).Connected) (hy : ∀ j, (G.induce (Y j)).Connected)
    (hxx : ∀ i i', i ≠ i' → Disjoint (X i) (X i'))
    (hyy : ∀ j j', j ≠ j' → Disjoint (Y j) (Y j'))
    (hxy : ∀ i j, Disjoint (X i) (Y j)) :
    Drawing.IsMinor (incidence G X Y) G := by
  refine ⟨Sum.elim X Y,?_,?_,?_⟩
  · rintro (i | j)
    · exact hx i
    · exact hy j
  · rintro (i | j) (i' | j') h
    · exact hxx i i' (fun h' => h (congrArg Sum.inl h'))
    · exact hxy i j'
    · exact (hxy i' j).symm
    · exact hyy j j' (fun h' => h (congrArg Sum.inr h'))
  · rintro (i | j) (i' | j') h
    · exact False.elim h
    · exact h
    · obtain ⟨x,hx,y,hy,he⟩ := h
      exact ⟨y,hy,x,hx,he.symm⟩
    · exact False.elim h

theorem network_bound [Fintype I] [Fintype J] [Fintype D]
    {ρ τ : Perm D} {v : D → V} (hp : Presentation G ρ τ v)
    {X : I → Set V} {Y : J → Set V}
    (hx : ∀ i, (G.induce (X i)).Connected) (hy : ∀ j, (G.induce (Y j)).Connected)
    (hxx : ∀ i i', i ≠ i' → Disjoint (X i) (X i'))
    (hyy : ∀ j j', j ≠ j' → Disjoint (Y j) (Y j'))
    (hxy : ∀ i j, Disjoint (X i) (Y j))
    (ht : ∀ i, ∃ f : Fin 3 → J, Function.Injective f ∧ ∀ k, Touching G (X i) (Y (f k))) :
    Fintype.card I ≤ 2 * Fintype.card J - 4 := by
  classical
  let e := Fintype.equivFin (I ⊕ J)
  let : LinearOrder (I ⊕ J) := LinearOrder.lift' e e.injective
  let H := incidence G X Y
  let s : Finset (I ⊕ J) := univ.image Sum.inl
  have hs : s.card = Fintype.card I := by
    rw [show s = univ.image (Sum.inl : I → I ⊕ J) from rfl,
      card_image_of_injective _ Sum.inl_injective,card_univ]
  have hleft (i : I) : Sum.inl i ∈ s := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hright (j : J) : Sum.inr j ∉ s := by
    intro h
    obtain ⟨_,_,he⟩ := mem_image.mp h
    contradiction
  have hb : ∀ ⦃x y⦄, H.Adj x y → (x ∈ s ↔ y ∉ s) := by
    rintro (i | j) (i' | j') h
    · exact False.elim h
    · exact iff_of_true (hleft i) (hright j')
    · exact iff_of_false (hright j) (not_not.mpr (hleft i'))
    · exact False.elim h
  have hn : ∀ x ∈ s, ∃ f : Fin 3 → I ⊕ J, Function.Injective f ∧ ∀ k, H.Adj x (f k) := by
    rintro (i | j) h
    · obtain ⟨f,hf,ha⟩ := ht i
      exact ⟨Sum.inr ∘ f,Sum.inr_injective.comp hf,ha⟩
    · exact (hright j h).elim
  have hm := incidence_minor hx hy hxx hyy hxy
  have hh := three_part_minor hp hm s hb hn
  rw [hs,Fintype.card_sum] at hh
  omega

end Planar.Sweep
end

-- Planar.SweepOrdinaryGraph
section
/-!
# The simple graph underlying a list of ordinary edges

The induced connected sets and the contacts across disjoint sets are
unchanged when loops and duplicate edges are discarded. This allows
the count for disjoint networks to be used on lists of ordinary edges.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation

variable {V D I J : Type} {es : Edges V} {X Y : Finset V}

def ordinaryGraph (es : Edges V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x,y) ∈ es ∨ (y,x) ∈ es)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem Links.touching (h : Links es X Y) (hd : Disjoint X Y) :
    Touching (ordinaryGraph es) (X : Set V) (Y : Set V) := by
  obtain ⟨⟨x,y⟩,he,h|h⟩ := h
  · exact ⟨x,h.1,y,h.2,fun e => disjoint_left.mp hd h.1 (e.symm ▸ h.2),.inl he⟩
  · exact ⟨y,h.1,x,h.2,fun e => disjoint_left.mp hd h.1 (e.symm ▸ h.2),.inr he⟩

theorem Links.of_touching (h : Touching (ordinaryGraph es) (X : Set V) (Y : Set V)) :
    Links es X Y := by
  obtain ⟨x,hx,y,hy,_,he|he⟩ := h
  · exact ⟨_,he,.inl ⟨hx,hy⟩⟩
  · exact ⟨_,he,.inr ⟨hx,hy⟩⟩

variable [DecidableEq V]

theorem ordinary_enumerates (es : Edges V) :
    Enumerates (ordinaryGraph es) (es.filter fun e => decide (e.1 ≠ e.2)) := by
  intro x y
  change x ≠ y ∧ _ ↔ _
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨h,h'|h'⟩
    · exact .inl ⟨h',h⟩
    · exact .inr ⟨h',h.symm⟩
  · rintro (⟨h,h'⟩|⟨h,h'⟩)
    · exact ⟨h',.inl h⟩
    · exact ⟨h'.symm,.inr h⟩

theorem spans_ordinary : Spans es X ↔ ((ordinaryGraph es).induce (X : Set V)).Preconnected := by
  rw [← (ordinary_enumerates es).spans]
  constructor
  · intro h A ha hn
    obtain ⟨⟨x,y⟩,he,hs,hc⟩ := h A ha hn
    have hne : x ≠ y := by
      intro hxy
      subst y
      exact (split_pair ..).mp hc Iff.rfl
    exact ⟨_,List.mem_filter.mpr ⟨he,decide_eq_true hne⟩,hs,hc⟩
  · intro h A ha hn
    obtain ⟨e,he,hs,hc⟩ := h A ha hn
    exact ⟨e,(List.mem_filter.mp he).1,hs,hc⟩

theorem Spans.ordinary (h : Spans es X) (hn : X.Nonempty) :
    ((ordinaryGraph es).induce (X : Set V)).Connected := by
  have : Nonempty (X : Set V) := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  exact ⟨spans_ordinary.mp h⟩

def ThreePartBound (es : Edges V) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (X : I → Finset V) (Y : J → Finset V),
    (∀ i, Spans es (X i) ∧ (X i).Nonempty) →
    (∀ j, Spans es (Y j) ∧ (Y j).Nonempty) →
    (∀ i i', i ≠ i' → Disjoint (X i) (X i')) →
    (∀ j j', j ≠ j' → Disjoint (Y j) (Y j')) →
    (∀ i j, Disjoint (X i) (Y j)) →
    (∀ i, ∃ f : Fin 3 → J, Function.Injective f ∧ ∀ k, Links es (X i) (Y (f k))) →
    Fintype.card I ≤ 2 * Fintype.card J - 4

theorem three_part_of_presentation [Fintype D] {ρ τ : Perm D} {v : D → V}
    (hp : Presentation (ordinaryGraph es) ρ τ v) : ThreePartBound es := by
  intro I J _ _ X Y hx hy hxx hyy hxy ht
  apply network_bound hp (X := fun i => X i) (Y := fun j => Y j)
    (fun i => (hx i).1.ordinary (hx i).2) (fun j => (hy j).1.ordinary (hy j).2)
  · exact fun i i' he => disjoint_coe.mpr (hxx i i' he)
  · exact fun j j' he => disjoint_coe.mpr (hyy j j' he)
  · exact fun i j => disjoint_coe.mpr (hxy i j)
  · intro i
    obtain ⟨f,hf,hl⟩ := ht i
    exact ⟨f,hf,fun k => (hl k).touching (hxy _ _)⟩

end Planar.Sweep
end

-- Planar.SweepInterfaceMap
section
/-!
# Comparing primal orbits with the ordinary components of cells

A plane presentation can contain extra edges. For the component
identity, every step of its edge involution must be an ordinary edge
or stay at the same site. The medial presentation has this property.
-/

namespace Planar.Sweep.Interface

open Finset Demand Equiv Rotation

variable {V D C : Type} [Fintype D] {es : Edges V}
  {σ τ : Perm D} {v : D → V}

structure RotationMap (es : Edges V) (σ τ : Perm D) (v : D → V) : Prop
    extends Presentation (ordinaryGraph es) σ τ v where
  actual : ∀ d, v d ≠ v (τ d) → (ordinaryGraph es).Adj (v d) (v (τ d))

theorem RotationMap.same_vertex (h : RotationMap es σ τ v)
    (ρ : Perm D) {d e : D} (he : v d = v e) : conn σ ρ d e :=
  orb_in_conn σ ρ d e ((h.vertices _ _).mpr he)

theorem RotationMap.lift (h : RotationMap es σ τ v) (ρ : Perm D)
    {A : Set V} (he : ∀ d, v d ∈ A → v (τ d) ∈ A → ρ d = τ d)
    (ha : ((ordinaryGraph es).induce A).Preconnected)
    {d e : D} (hd : v d ∈ A) (he' : v e ∈ A) : conn σ ρ d e := by
  let R := conn σ ρ
  let p (x : A) := ∃ a : D, v a = x ∧ R a e
  have move {x y : A} (hadj : ((ordinaryGraph es).induce A).Adj x y)
      (hp : p x) : p y := by
    obtain ⟨a,ha,hr⟩ := hp
    obtain ⟨b,hb,hb'⟩ := h.edges x y hadj
    have hh := edge_in_conn σ ρ b
    rw [he b (hb.symm ▸ x.property) (hb'.symm ▸ y.property)] at hh
    exact ⟨τ b,hb',R.trans hh (R.trans (h.same_vertex _ (hb.trans ha.symm)) hr)⟩
  have hh := reach_iff p (fun _ _ h => ⟨move h,move h.symm⟩) (ha ⟨_,hd⟩ ⟨_,he'⟩)
  obtain ⟨a,ha,hh'⟩ := hh.mpr ⟨e,rfl,R.refl e⟩
  exact R.trans (h.same_vertex _ ha.symm) hh'

variable [Fintype V] [DecidableEq V]

theorem RotationMap.conn_piece (h : RotationMap es σ τ v) (c : V → C) (d e : D) :
    conn σ (primal h.inv (c ∘ v)) d e ↔ piece es c (v d) = piece es c (v e) := by
  constructor
  · refine conn_const (f := fun a => piece es c (v a)) ?_ ?_ d e
    · intro a
      rw [(h.vertices ..).mp (orb_apply σ a)]
    · intro a
      by_cases ha : c (v a) = c (v (τ a))
      · have hm : a ∈ (crossing τ (c ∘ v))ᶜ := fun he => he ha
        rw [primal,keep_eq _ _ hm]
        by_cases hv : v a = v (τ a)
        · rw [hv]
        have hl := h.actual a hv
        exact (piece_same (Links.of_touching
          ⟨v a,mem_singleton_self _,v (τ a),mem_singleton_self _,hl⟩) ha).symm
      · have hm : a ∉ (crossing τ (c ∘ v))ᶜ := fun h => h ha
        rw [primal,keep_ne _ _ hm]
  intro hh
  have hp := piece_component es c (v d)
  apply h.lift _ _ (spans_ordinary.mp hp.connected) (mem_piece ..)
  · rw [hh]
    exact mem_piece ..
  · intro a h₁ h₂
    have hm : c (v a) = c (v (τ a)) :=
      (mem_cell.mp (hp.subset h₁)).trans (mem_cell.mp (hp.subset h₂)).symm
    exact keep_eq _ _ (fun he => he hm)

theorem RotationMap.cell_count (h : RotationMap es σ τ v) (c : V → C) :
    comps σ (primal h.inv (c ∘ v)) = (pieces es c).card := by
  let f (d : D) : pieces es c :=
    ⟨piece es c (v d),mem_pieces.mpr ⟨_,piece_component ..⟩⟩
  have hs : Function.Surjective f := by
    rintro ⟨X,hX⟩
    obtain ⟨a,ha⟩ := mem_pieces.mp hX
    obtain ⟨x,hx⟩ := ha.nonempty
    obtain ⟨d,rfl⟩ := h.onto x
    exact ⟨d,Subtype.ext (piece_eq ha hx)⟩
  have he := count_labels f hs (fun d e => (h.conn_piece c d e).trans
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
  rw [Nat.card_eq_fintype_card (α := pieces es c),Fintype.card_coe] at he
  exact he

end Planar.Sweep.Interface
end

-- Planar.SweepInterfaceRim
section
/-!
# Transitions of a set along a face

A rim meeting both shores of a mask has a change, hence at least two
changes. Each successive pair of sites is equal or joined by an
ordinary edge. These facts apply even to a boundary walk with repeated
sites and darts representing unused edge slots.
-/

namespace Planar.Sweep.Interface

open Finset Demand Rotation Equiv

variable {V D : Type} [Fintype D] [DecidableEq V] {σ τ : Perm D}
  {v : D → V} {es : Edges V} {q : Quotient (orb σ)} {X Y : Finset V}

noncomputable def rim (v : D → V) (q : Quotient (orb σ)) : Finset V := by
  classical
  exact (univ.filter fun d => Quotient.mk _ d = q).image v

theorem mem_rim {x : V} :
    x ∈ rim v q ↔ ∃ d, Quotient.mk _ d = q ∧ v d = x := by
  classical
  simp [rim]

theorem rim_pair {d : D} (hd : Quotient.mk _ d = q) :
    v d ∈ rim v q ∧ v (σ d) ∈ rim v q :=
  ⟨mem_rim.mpr ⟨d,hd,rfl⟩,
    mem_rim.mpr ⟨σ d,(Quotient.sound (orb_apply σ d)).trans hd,rfl⟩⟩

theorem rim_changes (h : Split (rim v q) X) :
    2 ≤ (changes σ q (fun d => v d ∈ X)).card := by
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := h
  obtain ⟨a,ha,rfl⟩ := mem_rim.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_rim.mp hy
  let p := fun d => v d ∈ X
  have hh : (changes σ q p).Nonempty := by
    by_contra hn
    let r := fun d => Quotient.mk (orb σ) d = q ∧ p d
    have hc (d : D) : r (σ d) = r d := by
      unfold r
      rw [show Quotient.mk (orb σ) (σ d) = Quotient.mk _ d from Quotient.sound (orb_apply ..)]
      apply propext
      apply and_congr_right
      intro hd
      by_contra h'
      exact hn ⟨d,mem_changes.mpr ⟨hd,fun h => h' h.symm⟩⟩
    have he := orb_const hc a b (Quotient.exact (ha.trans hb.symm))
    exact hy' (he.mp ⟨ha,hx'⟩).2
  obtain ⟨n,hn⟩ := even_changes σ q p
  have := card_pos.mpr hh
  change 2 ≤ (changes σ q p).card
  omega

omit [DecidableEq V] in
theorem RotationMap.next (h : RotationMap es σ τ v) (d : D) :
    v ((σ * τ) d) = v (τ d) := (h.vertices ..).mp (orb_apply σ _)

omit [DecidableEq V] in
theorem RotationMap.adjacent (h : RotationMap es σ τ v) (d : D) :
    v d = v ((σ * τ) d) ∨ (ordinaryGraph es).Adj (v d) (v ((σ * τ) d)) := by
  rw [h.next]
  exact or_iff_not_imp_left.mpr (h.actual d)

omit [DecidableEq V] in
theorem RotationMap.no_step (h : RotationMap es σ τ v)
    (hn : ¬ Links es X Y) (hd : Disjoint X Y) {d : D} :
    v d ∈ X → v ((σ * τ) d) ∉ Y := by
  intro hx hy
  rcases h.adjacent d with he | he
  · exact disjoint_left.mp hd hx (he.symm ▸ hy)
  · exact hn (Links.of_touching ⟨_,hx,_,hy,he⟩)

end Planar.Sweep.Interface
end

-- Planar.FilterLabels
section
/-!
# A common binary label of the test components
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

structure Labels (σ τ : Perm D) (v : D → α) (B : Finset (Face (σ * τ)))
    (r t : Shape α D) (f : α → Bool) : Prop where
  edge : ∀ d, d ∉ r.marks → d ∉ t.marks → f (v d) = f (v (τ d))
  face : ∀ d e, orb (σ * τ) d e →
    (r.future (σ * τ) v B d ↔ r.future (σ * τ) v B e) →
    (f (v d) = f (v e) ↔ (t.future (σ * τ) v B d ↔ t.future (σ * τ) v B e))

theorem Comparable.labels (h : Comparable (σ * τ) τ v B k r t)
    (hm : RotationMap es σ τ v) : ∃ f, Labels σ τ v B r t f := by
  obtain ⟨z,hz⟩ := h.signs (dual_flat hm.flat hm.inv)
  have he (d : D) : z (σ d) = z d := by
    have hh := hz.1 (τ d)
    rw [Perm.mul_apply,hm.inv,h.toggle_edge,hz.2] at hh
    simpa using hh
  choose pick hp using hm.onto
  let f := z ∘ pick
  have hf (d) : f (v d) = z d :=
    orb_const he _ _ ((hm.vertices _ _).mpr (hp (v d)))
  have ht (d : D) :
      (z ((σ * τ) d) ^^ potential r t (σ * τ) v B ((σ * τ) d)) =
      (z d ^^ potential r t (σ * τ) v B d) := by
    rw [hz.1,h.local_step]
    cases z d <;> cases potential r t (σ * τ) v B d <;> cases toggle r t d <;> rfl
  refine ⟨f,?_,?_⟩
  · intro d hd hd'
    rw [hf,hf,hz.2]
    simp [toggle,hd,hd']
  intro d e ho hc
  have hh := orb_const (f := fun a => z a ^^ potential r t (σ * τ) v B a) ht d e ho
  have hb : bitAt r (σ * τ) v B d = bitAt r (σ * τ) v B e := by simp [bitAt,hc]
  simp only [potential,hb] at hh
  have hw : z d = z e ↔ bitAt t (σ * τ) v B d = bitAt t (σ * τ) v B e := by
    revert hh
    cases z d <;> cases z e <;> cases bitAt r (σ * τ) v B e <;>
      cases bitAt t (σ * τ) v B d <;> cases bitAt t (σ * τ) v B e <;> decide
  rw [hf,hf,hw]
  exact ⟨fun h => by simpa [bitAt] using (show bitAt t (σ * τ) v B d = true ↔
      bitAt t (σ * τ) v B e = true from by rw [h]),fun h => by simp [bitAt,h]⟩

end Planar.Sweep.Filter
end

-- Planar.TreeLocalProfile
section
/-!
# Incidence hypotheses for one demand in the test-gain comparison

The component D is a subset of the active sites. The booleans in a
proposal give an unordered pair of rival slots before a trial chooses
the negative one. A component meeting a nonuniform terminal part
internally contains a whole rival slot there.
-/

namespace Planar.Sweep.Local.Test

open Finset Demand
variable {α : Type} [DecidableEq α]

abbrev Slots (α : Type) := Option (Finset α × Finset α)

namespace Slots
variable (s : Slots α)

def Valid (E : Finset α) :=
  ∀ M N, s = some (M,N) → Disjoint M N ∧ M ∪ N = E ∧ M.Nonempty ∧ N.Nonempty

def One (U : Finset α) :=
  ∀ M N, s = some (M,N) → U ⊆ M ∨ U ⊆ N

def Whole (U : Finset α) :=
  ∃ M N, s = some (M,N) ∧ (U = M ∨ U = N)

structure Part (D U : Finset α) : Prop where
  unique : s.One (U ∩ D)
  connected : s.One U → ¬ Disjoint U D → U ⊆ D

end Slots

/-- Component-level facts. Clean means all boundary incidences of this
component are accounted for by runs, including the case of no runs. -/
structure Status where
  zero : Prop
  one : Prop
  clean : Prop

namespace Stage
variable (a : Stage α)

/-- Ordinary edges and regular charged faces. -/
structure Regular (D E : Finset α) (s : Slots α) (t : Status) : Prop where
  binary : ¬ a.c.tri E
  boundary : s.Part D (a.AX E)
  terminal : s.Part D (a.AY E)
  active : ¬ a.Changed E → E ⊆ a.A → ¬ Disjoint E D → ¬ E ⊆ D → s.Whole (E ∩ D)
  type_zero : s.One (a.AY E) → ¬ Disjoint (a.AY E) D → ¬ Disjoint E a.B → t.zero
  type_one : s.One (a.AY E) → ¬ Disjoint (a.AY E) D →
    ¬ Disjoint E a.F ∨ a.Changed E → t.one
  internal : ¬ s.One (a.AY E) → ¬ Disjoint (a.AY E) D →
    (Disjoint E a.B ∨ ¬ t.zero) → ((Disjoint E a.F ∧ ¬ a.Changed E) ∨ ¬ t.one) →
    s.Whole (a.AY E ∩ D)
  accounted : t.clean → ¬ Disjoint (a.AX E) D → ¬ E ⊆ a.AX E → s.Whole (a.AX E ∩ D)

/-- The only incidence requirements at charged breaks. -/
inductive Break (D E : Finset α) (t : Status) : Prop
  | binary (mark : a.c.omega E) (terminal : ¬ Disjoint (E ∩ a.S) D → t.one)
      (boundary : t.clean → Disjoint (E ∩ a.c.L) D)
  | tricolor (mark : a.c.tri E)
      (full : t.clean → ¬ Disjoint E D → a.full = true → t.one)
      (type_zero : t.clean → ¬ Disjoint E D → a.full = false → ¬ t.zero → ¬ Disjoint E a.F)
      (type_one : t.clean → ¬ Disjoint E D → a.full = false → ¬ t.one → ¬ Disjoint E a.B)

structure Profile (D E : Finset α) (s : Slots α) (skip : Bool) (t : Status) : Prop where
  valid : s.Valid E
  at_break : skip = true → a.Break D E t
  regular : skip = false → a.Regular D E s t

end Stage

def First (E D : Finset α) (s : Slots α) (skip t : Bool) (p : List (Step α)) :=
  ∀ M N, skip = false → slitAtom E skip s t = .slots M N → ¬ Disjoint E D →
    ∃ e ∈ p, Disjoint E e.1 ∧ ¬ Disjoint N e.2

def Ordered (p : List (Step α)) (R S : Finset α) :=
  ∀ e ∈ p, ¬ Disjoint S e.2 → R ⊆ e.1

variable {ι : Type} [DecidableEq ι]

def Profiles (a : Stage α) (d : ι → Finset α) (b : Boundary ι α)
    (breaks : Finset ι) (D : Finset α) (t : Status) :=
  ∀ i, a.Profile D (d i) (b i).2 (decide (i ∈ breaks)) t

def Oriented (d : ι → Finset α) (b : Boundary ι α) (breaks : Finset ι)
    (ρ : ι → Bool) (D : Finset α) (p : List (Step α)) :=
  ∀ i, First (d i) D (b i).2 (decide (i ∈ breaks)) (ρ i) p

end Planar.Sweep.Local.Test
end

-- Planar.FilterSlots
section
/-!
# Single slots on a set of corners
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D}
  {k n : ℕ}

noncomputable def splitSlots (E L : Finset α) (h : Prop) : Slots α :=
  if h then some (E \ L,E ∩ L) else none

variable {E L U : Finset α} {b : Prop}

lemma slots_valid (h : b → (E \ L).Nonempty ∧ (E ∩ L).Nonempty) :
    (splitSlots E L b).Valid E := by
  intro M N he
  by_cases hb : b
  · rw [splitSlots,if_pos hb] at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2,
      sdiff_union_inter ..,h hb⟩
  simp [splitSlots,hb] at he

lemma slots_one (hu : U ⊆ E) :
    (splitSlots E L b).One U ↔ (b → ∀ x ∈ U, ∀ y ∈ U, (x ∈ L ↔ y ∈ L)) := by
  constructor
  · intro h hb x hx y hy
    rcases h _ _ (if_pos hb) with hm|hn
    · exact iff_of_false (mem_sdiff.mp (hm hx)).2 (mem_sdiff.mp (hm hy)).2
    exact iff_of_true (mem_inter.mp (hn hx)).2 (mem_inter.mp (hn hy)).2
  intro h M N he
  by_cases hb : b
  · rw [splitSlots,if_pos hb] at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    by_cases hn : Disjoint U L
    · exact .inl (fun _ hx => mem_sdiff.mpr ⟨hu hx,disjoint_left.mp hn hx⟩)
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
    exact .inr (fun y hy => mem_inter.mpr ⟨hu hy,(h hb _ hx _ hy).mp hx'⟩)
  simp [splitSlots,hb] at he

lemma slots_whole (hb : b) (hu : U ⊆ E) (x : α)
    (h : ∀ y ∈ E, y ∈ U ↔ (x ∈ L ↔ y ∈ L)) : (splitSlots E L b).Whole U := by
  refine ⟨_,_,if_pos hb,?_⟩
  by_cases hx : x ∈ L
  · right
    exact Subset.antisymm (fun y hy => mem_inter.mpr ⟨hu hy,((h y (hu hy)).mp hy).mp hx⟩)
      fun y hy => (h y (mem_inter.mp hy).1).mpr (iff_of_true hx (mem_inter.mp hy).2)
  left
  exact Subset.antisymm (fun y hy => mem_sdiff.mpr ⟨hu hy,mt ((h y (hu hy)).mp hy).mpr hx⟩)
    fun y hy => (h y (mem_sdiff.mp hy).1).mpr (iff_of_false hx (mem_sdiff.mp hy).2)

namespace Shape

variable [Fintype D] (r : Shape α D) {B : Finset (Face φ)} {q : Face φ}

noncomputable def slots (φ : Perm D) (v : D → α) (q : Face φ) :=
  splitSlots (rim v q) r.L (r.live φ q)

noncomputable def edgeSlots (τ : Perm D) (v : D → α) (d : D) :=
  splitSlots {v d,v (τ d)} r.L (d ∈ r.marks)

lemma uniform (hb : q ∉ B) (hu : U ⊆ rim v q) :
    (r.slots φ v q).One U ↔ ∀ d e, face φ d = q → face φ e = q → v d ∈ U → v e ∈ U →
      (r.future φ v B d ↔ r.future φ v B e) := by
  rw [slots,slots_one hu]
  constructor
  · intro h d e hd he hx hy
    by_cases hl : r.live φ q
    · rw [r.future_iff hd hl hb,r.future_iff he hl hb]
      exact h hl _ hx _ hy
    simp [future,hd,he,hl]
  intro h hl x hx y hy
  obtain ⟨d,hd,rfl⟩ := mem_rim.mp (hu hx)
  obtain ⟨e,he,rfl⟩ := mem_rim.mp (hu hy)
  exact (r.future_iff hd hl hb).symm.trans ((h _ _ hd he hx hy).trans (r.future_iff he hl hb))

end Shape

end Planar.Sweep.Filter
end

-- Planar.SweepStellation
section
/-!
# Inserting a face center and all its spokes

An old dart labels its ordinary edge occurrence and one corner. A
spoke in that corner contributes two new darts. The center rotation
reverses the face walk, producing one triangular face for each old
dart. Repeated corners stay distinct.
-/

namespace Planar.Sweep.Stellation

open Equiv Rotation

variable {D : Type}

/-- Ordinary dart, site end of a spoke, center end of a spoke. -/
abbrev Slot (D : Type) := D × Option Bool

abbrev old (d : D) : Slot D := (d,none)
abbrev spoke (d : D) : Slot D := (d,some false)
abbrev ray (d : D) : Slot D := (d,some true)

def around (ρ τ : Perm D) : Perm (Slot D) where
  toFun p := match p.2 with
    | none => spoke (ρ p.1)
    | some false => old p.1
    | some true => ray ((ρ * τ)⁻¹ p.1)
  invFun p := match p.2 with
    | none => spoke p.1
    | some false => old (ρ⁻¹ p.1)
    | some true => ray ((ρ * τ) p.1)
  left_inv := by
    rintro ⟨d,_|(_|_)⟩ <;> simp [spoke,old,ray,perm_inv_apply_self]
  right_inv := by
    rintro ⟨d,_|(_|_)⟩ <;> simp [spoke,old,ray]

def turn (τ : Perm D) : Perm (Slot D) where
  toFun p := match p.2 with
    | none => old (τ p.1)
    | some false => ray p.1
    | some true => spoke p.1
  invFun p := match p.2 with
    | none => old (τ⁻¹ p.1)
    | some false => ray p.1
    | some true => spoke p.1
  left_inv := by
    rintro ⟨d,_|(_|_)⟩ <;> simp [spoke,old,ray,perm_inv_apply_self]
  right_inv := by
    rintro ⟨d,_|(_|_)⟩ <;> simp [spoke,old,ray]

theorem turn_inv {τ : Perm D} (hi : Function.Involutive τ) :
    Function.Involutive (turn τ) := by
  rintro ⟨d,_|(_|_)⟩
  · exact congrArg old (hi d)
  · rfl
  · rfl

variable (ρ τ : Perm D)

/-- The three occurrences around a triangle, labeled by the old dart. -/
def triangle (p : Slot D) : D :=
  match p.2 with
  | none => p.1
  | some false => (ρ * τ)⁻¹ p.1
  | some true => p.1

theorem triangle_count [Fintype D] :
    cyc (around ρ τ * turn τ) = Fintype.card D := by
  rw [← Nat.card_eq_fintype_card]
  let R := orb (around ρ τ * turn τ)
  have he (p : Slot D) : R (old (triangle ρ τ p)) p := by
    rcases p with ⟨x,_|(_|_)⟩
    · exact R.refl _
    · exact R.trans (orb_apply _ (ray ((ρ * τ)⁻¹ x))) (orb_apply _ (spoke x))
    · exact orb_apply _ (ray x)
  apply cyc_labels (triangle ρ τ) (fun d => ⟨old d,rfl⟩)
  · rintro ⟨x,_|(_|_)⟩
    · exact perm_inv_apply_self (ρ * τ) x
    · rfl
    · rfl
  · intro p q hh
    have hh' := he p
    rw [hh] at hh'
    exact R.trans (R.symm hh') (he q)

def edgeLabel (p : Slot D) : Quotient (orb τ) ⊕ D :=
  match p.2 with
  | none => .inl (Quotient.mk _ p.1)
  | some _ => .inr p.1

theorem edge_count [Fintype D] : cyc (turn τ) = cyc τ + Fintype.card D := by
  have hc : cyc (turn τ) = Nat.card (Quotient (orb τ) ⊕ D) := by
    apply cyc_labels (edgeLabel τ)
    · rintro (q|d)
      · induction q using Quotient.inductionOn with
        | _ d => exact ⟨old d,rfl⟩
      · exact ⟨spoke d,rfl⟩
    · rintro ⟨d,_|(_|_)⟩
      · exact congrArg Sum.inl (Quotient.sound (orb_apply _ d))
      · rfl
      · rfl
    · rintro ⟨d,_|(_|_)⟩ ⟨e,_|(_|_)⟩ <;> simp only [edgeLabel,Sum.inl.injEq,Sum.inr.injEq,
        reduceCtorEq, false_implies]
      · intro he
        exact orb_le (t := Setoid.comap old (orb (turn τ)))
          (fun d => orb_apply _ (old d)) _ _ (Quotient.exact he)
      · rintro rfl
        exact (orb _).refl _
      · rintro rfl
        exact orb_apply _ (ray d)
      · rintro rfl
        exact orb_apply _ (spoke d)
      · rintro rfl
        exact (orb _).refl _
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α := D)] at hc
  exact hc

end Planar.Sweep.Stellation
end

-- Planar.SweepStellationFlat
section
/-!
# Flatness after stellating every face

Vertex cycles consist precisely of the old vertices and the new face
centers. Components are unchanged. Together with the edge and triangle
counts these identities verify Euler equality.
-/

namespace Planar.Sweep.Stellation

open Equiv Rotation

variable {V D : Type} (ρ τ : Perm D)

abbrev Face := Quotient (orb (ρ * τ))

def vertex (v : D → V) (p : Slot D) : V ⊕ Face ρ τ :=
  match p.2 with
  | none => .inl (v p.1)
  | some false => .inl (v p.1)
  | some true => .inr (Quotient.mk _ p.1)

theorem vertex_onto {v : D → V} (hs : Function.Surjective v) :
    Function.Surjective (vertex ρ τ v) := by
  rintro (x|q)
  · obtain ⟨d,rfl⟩ := hs x
    exact ⟨old d,rfl⟩
  · induction q using Quotient.inductionOn with
    | _ d => exact ⟨ray d,rfl⟩

theorem orb_vertex {v : D → V} (hv : ∀ a b, orb ρ a b ↔ v a = v b)
    (p q : Slot D) : orb (around ρ τ) p q ↔ vertex ρ τ v p = vertex ρ τ v q := by
  constructor
  · refine orb_const ?_ p q
    rintro ⟨d,_|(_|_)⟩
    · exact congrArg Sum.inl ((hv _ _).mp (orb_apply _ d))
    · rfl
    · exact congrArg Sum.inr (Quotient.sound (orb_back (ρ * τ) _ _ (orb_apply _ d)))
  let R := orb (around ρ τ)
  have he (d : D) : R (old d) (spoke d) := orb_apply _ (spoke d)
  have ho {d e : D} (h : v d = v e) : R (old d) (old e) :=
    orb_le (t := Setoid.comap old R)
      (fun x => R.trans (he _) (orb_apply _ (old x))) _ _ ((hv _ _).mpr h)
  rcases p with ⟨d,_|(_|_)⟩ <;> rcases q with ⟨e,_|(_|_)⟩ <;>
    simp only [vertex,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,false_implies]
  · exact ho
  · exact fun h => R.trans (ho h) (he _)
  · exact fun h => R.trans (R.symm (he _)) (ho h)
  · exact fun h => R.trans (R.symm (he _)) (R.trans (ho h) (he _))
  · intro h
    have hh : orb (ρ * τ) d e := Quotient.exact h
    rw [← orb_inverse] at hh
    exact orb_le (t := Setoid.comap ray R) (fun d => orb_apply _ (ray d)) _ _ hh

theorem vertex_count [Fintype D] :
    cyc (around ρ τ) = cyc ρ + cyc (ρ * τ) :=
  (count_labels _ (vertex_onto ρ τ (v := Quotient.mk (orb ρ)) Quotient.mk_surjective)
    (orb_vertex ρ τ (fun _ _ => ⟨Quotient.sound,Quotient.exact⟩))).trans Nat.card_sum

theorem conn_count : comps (around ρ τ) (turn τ) = comps ρ τ := by
  let f (p : Slot D) := Quotient.mk (conn ρ τ) p.1
  let R := conn (around ρ τ) (turn τ)
  have he (p : Slot D) : R (old p.1) p := by
    rcases p with ⟨d,_|(_|_)⟩
    · exact R.refl _
    · exact vert_in_conn _ _ (spoke d)
    · exact R.trans (vert_in_conn _ _ (spoke d)) (edge_in_conn _ _ (ray d))
  apply conn_labels f
  · intro q
    induction q using Quotient.inductionOn with
    | _ d => exact ⟨old d,rfl⟩
  · rintro ⟨d,_|(_|_)⟩
    · exact Quotient.sound (vert_in_conn ρ τ d)
    · rfl
    · exact orb_unchanged (Quotient.mk (conn ρ τ)) (ρ := ρ * τ)
        (fun d => Quotient.sound ((conn ρ τ).trans (vert_in_conn ρ τ (τ d))
          (edge_in_conn ρ τ d))) d
  · rintro ⟨d,_|(_|_)⟩
    · exact Quotient.sound (edge_in_conn ρ τ d)
    · rfl
    · rfl
  · intro p q hh
    have h : conn ρ τ p.1 q.1 := Quotient.exact hh
    have h' : R (old p.1) (old q.1) := by
      refine closure_orbit_le (t := Setoid.comap old R) ?_ _ _ h
      rintro g (rfl|rfl) d
      · exact R.trans (he (spoke (g d))) (vert_in_conn _ _ (old d))
      · exact edge_in_conn _ _ (old d)
    exact R.trans (R.symm (he p)) (R.trans h' (he q))

theorem flat [Fintype D] (hf : Flat ρ τ) : Flat (around ρ τ) (turn τ) := by
  unfold Flat at *
  rw [vertex_count,edge_count,triangle_count,conn_count]
  change _ = Fintype.card (D × Option Bool) + _
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_bool]
  omega

end Planar.Sweep.Stellation
end
