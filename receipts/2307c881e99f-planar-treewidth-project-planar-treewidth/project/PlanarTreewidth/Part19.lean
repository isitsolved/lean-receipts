import PlanarTreewidth.Part18

/-!
# Reading orders and slit prices
-/

set_option linter.unusedSectionVars false

-- Planar.SweepReadLinked
section
/-!
# Restoring the concrete reading data

The reference crossing and its two low-run witnesses give the
hypotheses of the reading lemma. A parent pressure witness through
the anchor can be obtained from any capped route to the shore.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

variable {A B D : Finset V}

theorem ReadSide.of_anchor
    (a : Conditions es ds masks c l K P)
    (hf : N \ L ⊆ Pᶜ)
    (ha : (chronology es ds masks c Pᶜ l s).Anchor L U e.1 Z X
      ((chronology es ds masks c Pᶜ l s).key e) p)
    (ho : (chronology es ds masks c Pᶜ l s).FixedOpt L N (p ++ q ++ r))
    (hq : (chronology es ds masks c Pᶜ l s).Passage U Y q)
    (hr : (chronology es ds masks c Pᶜ l s).Passage Y N r)
    (he : (chronology es ds masks c Pᶜ l s).Peak q e)
    (hd : Disjoint U O) (hn : Oᶜ ⊆ N) :
    ReadSide es ds (Permitted es ds masks c Pᶜ) P l s L N U O X e := by
  refine ⟨Permitted.hereditary es ds masks c Pᶜ,a.marking.connected,a.marking.listed,
    a.nonempty,hf,hd,hn,?_⟩
  obtain ⟨u,v,rfl,h₁,h₂,_⟩ := he.split hq
  have hh := hq.mem he.mem
  refine ⟨Z,p,u,v++r,ha,?_,h₁,.cons hh.2.1 hh.2.2.2 (h₂.append hr)⟩
  simpa only [List.append_assoc,List.cons_append] using ho

theorem ReadSide.reaches
    (h : ReadSide es ds (Permitted es ds masks c Pᶜ) P l s L N U O X e)
    (hb : (chronology es ds masks c Pᶜ l s).Band ((· < β) ∘ unsigned) L N U Y p) :
    (marked es ds masks c Pᶜ).Reaches (· < β) L X := by
  obtain ⟨_,_,_,_,ha,_⟩ := h.reference
  obtain ⟨_,_,_,hc,_,hg,_⟩ := hb
  have href := make_refines ds es (Permitted es ds masks c Pᶜ) l s
  have hr := href.reaches.mp
    (hc.chain.passage.start.reaches hg hg.subsets.1 hc.chain.under)
  have hm := ha.min.from_self.restrict Subset.rfl Subset.rfl h.shore ha.shore.upper
  exact hr.meet (refined_laws ds es h.hered) (downward_lt _) (href.minOn hm) h.lower

end Planar.Sweep
end

-- Planar.SweepTrackPair
section
/-!
# Both directions of a tracked crossing

Choose the two anchors, restore the concrete side data and rebase
the parent in its original orientation. The same proof handles
a departure against the original orientation.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

variable {A B D : Finset V} {θ : Refined}

namespace TrackedCrossing

variable (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
include h

theorem base
    (hl : ReadSide es ds (Permitted es ds masks c Pᶜ) P l s L N U Yᶜ X e)
    (hr : ReadSide es ds (Permitted es ds masks c Pᶜ) P l (!s) Nᶜ Lᶜ Yᶜ U Z (revStep e)) :
    ∃ D θ, ReadBase (marked es ds masks c Pᶜ) β L N X Z D θ := by
  have hf := refined_laws ds es hl.hered
  rcases h.band with ⟨hb,_,hh⟩ | ⟨hb,_,hh⟩
  · exact ReadBase.forward hb.branch.uniform.stable.pressure hf (hl.reaches hh)
      (hl.shore.trans hl.inside) hr.lower
  · exact ReadBase.backward hb.branch.uniform.stable.pressure hf (hr.reaches hh)
      (hr.shore.trans hr.inside) hl.lower

theorem left_side
    (ha : (chronology es ds masks c Pᶜ l s).Anchor L U e.1 Z X
      ((chronology es ds masks c Pᶜ l s).key e) p)
    (hu : U ⊆ S) (hy : S ⊆ Y) :
    ReadSide es ds (Permitted es ds masks c Pᶜ) P l s L N U Sᶜ X e := by
  apply ReadSide.of_anchor h.conditions h.band.oriented.parent.free ha h.optimum
    h.departure.passage h.right h.peak
  · exact disjoint_left.mpr fun _ h h' => mem_compl.mp h' (hu h)
  · rw [compl_compl]
    exact hy.trans h.right.subset

theorem right_side
    (ha : (chronology es ds masks c Pᶜ l (!s)).Anchor Nᶜ Yᶜ (revStep e).1 Z X
      ((chronology es ds masks c Pᶜ l (!s)).key (revStep e)) (revPass r)) :
    ReadSide es ds (Permitted es ds masks c Pᶜ) P l (!s) Nᶜ Lᶜ Yᶜ U X (revStep e) := by
  have hb := h.band.reverse.oriented.parent
  have ho := hb.fixedOpt
  rw [revPass_append,revPass_append,← List.append_assoc] at ho
  exact ReadSide.of_anchor h.conditions hb.free ha ho h.departure.passage.flip h.left.flip
    (h.peak.flip h.departure.passage)
    (disjoint_left.mpr fun _ ha' hu => mem_compl.mp ha' (h.departure.passage.subset hu))
    (compl_subset_compl.mpr h.left.subset)

theorem saving : (marked es ds masks c Pᶜ).price Yᶜ < (marked es ds masks c Pᶜ).price U := by
  have hsep := h.band.oriented.separates h.conditions.marking h.conditions.nonempty
  have hh := (make_refines ds es _ l s).save hsep h.left.subset
    h.departure.passage.subset h.right.subset
  rw [(refined_symmetric ds es _).states]
  exact hh.mp h.departure.saving

end TrackedCrossing

end Planar.Sweep
end

-- Planar.SweepTrackRead
section
/-!
# The semantic choice at a true departure

All three child calls satisfy the branch invariants. The price
choice specifies which two prefixes are actually required for
the proposal, including its orientation.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

variable {A B D : Finset V} {θ : Refined}

structure TrackedRead (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (l : List V) (fs : List (Finset V)) (K : ℕ) (P : Finset V)
    (s : Bool) (β : Refined) (L N U H Y X Z D : Finset V) (e : Step V)
    (θ : Refined) : Prop where
  pair : ReadPair es ds (Permitted es ds masks c Pᶜ) P l s L N U Yᶜ X Z e β D θ
  held : ReadSide es ds (Permitted es ds masks c Pᶜ) P l s L N U Hᶜ X e
  left_call : Active es ds masks c fs K P (Model.child Yᶜ U) (Model.child Yᶜ X)
    (childCap es ds masks c P U Yᶜ e)
  held_call : Active es ds masks c fs K P (Model.child Hᶜ U) (Model.child Hᶜ X)
    (childCap es ds masks c P U Hᶜ e)
  right_call : Active es ds masks c fs K P (Model.child U Yᶜ) (Model.child U Z)
    (childCap es ds masks c P Yᶜ U (revStep e))
  choice : ReadChoice es ds (Permitted es ds masks c Pᶜ) l s U Hᶜ Yᶜ X Z e θ

theorem Model.child_nonempty (h : U ⊂ Y) : (Model.child Yᶜ U).Nonempty := by
  obtain ⟨x,hx,hx'⟩ := exists_of_ssubset h
  exact ⟨x,mem_compl.mpr (notMem_union.mpr ⟨hx',notMem_compl.mpr hx⟩)⟩

theorem TrackedCrossing.read (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e) :
    ∃ X Z D θ, TrackedRead es ds masks c l fs K P s β L N U H Y X Z D e θ := by
  obtain ⟨A,X,ha,h₁,h₂⟩ := h.left_calls
  obtain ⟨B,Z,hb,h₃⟩ := h.right_call
  have hl := h.left_side ha h.departure.passage.subset Subset.rfl
  have hh := h.left_side ha h.lower.1 h.upper
  have hr := h.right_side hb
  obtain ⟨D,θ,hbase⟩ := h.base hl hr
  have hpair : ReadPair es ds (Permitted es ds masks c Pᶜ) P l s L N U Yᶜ X Z e β D θ :=
    ⟨hl,hr,Model.child_nonempty h.departure.proper,hbase,h.key⟩
  exact ⟨X,Z,D,θ,hpair,hh,h₁,h₂,h₃,hpair.choose hh (compl_subset_compl.mpr h.upper)
    (Model.child_nonempty h.lower) h.conditions.single h.saving⟩

end Planar.Sweep
end

-- Planar.SweepTrackLast
section
/-!
# The last distinguished group is not paid at the peak

Every preterminal step misses the whole group. The final step
changes all its sites at once, so neither of its end states splits
the group either.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

variable {A B D : Finset V} {θ : Refined}

omit [Fintype V] in
theorem not_split_group (h : X ⊆ H) : ¬ Split (Y \ H) X := by
  rintro ⟨⟨a,ha,ha'⟩,_⟩
  exact (mem_sdiff.mp ha).2 (h ha')

namespace TrackedCrossing

variable (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
include h

theorem peak_group : ¬ Pays (Y \ H) e.1 e.2 := by
  obtain ⟨a,he,ha⟩ := h.departure.passage.last_split h.last
  have hh := h.peak.mem
  rw [he] at hh
  rcases List.mem_append.mp hh with hb | hb
  · obtain ⟨_,h₁,h₂,_⟩ := ha.mem hb
    exact not_or.mpr ⟨not_split_group (h₁.1.trans h₂),not_split_group h₂⟩
  · have := List.mem_singleton.mp hb
    subst e
    refine not_or.mpr ⟨not_split_group Subset.rfl,?_⟩
    rintro ⟨_,b,hb,hb'⟩
    exact hb' (mem_sdiff.mp hb).1

theorem released (ht : TrackedRead es ds masks c l fs K P s β L N U H Y X Z D e θ)
    (hr : Released (marked es ds masks c Pᶜ) U Hᶜ Yᶜ X e) :
    let F := marked es ds masks c Pᶜ
    ∃ ν, F.key e - F.price Y < ν ∧ F.Fixed (F.relative U ν) U ((Y \ H) ∪ U) := by
  intro F
  obtain ⟨S,hs,hlt⟩ := hr
  have hh : Y \ H ⊆ Hᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have hn : Y \ H ⊆ N := sdiff_subset.trans h.right.subset
  have hf := ht.held.insertion hs hh hn
  refine ⟨F.reset Hᶜ U (F.key e) - F.price S,?_,hf⟩
  rw [Model.allowance]
  apply (sub_lt_sub_iff_left _).mpr
  rw [(refined_symmetric ds es _).states] at hlt
  exact hlt

end TrackedCrossing

end Planar.Sweep
end

-- Planar.SweepReadBarrier
section
/-!
# Strict comparison witnesses for the local projections

The original pinned site separates every comparison, including the
exterior comparison. For the held case the opposite original shore
is fixed inward all the way up to the peak.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

variable {T Y V R : Finset α} {θ : Refined}

open Local
variable {ν η : Refined}

theorem barrier_of_free (hc : Connects es) (hp : P.Nonempty)
    (hx : X ⊆ Pᶜ) (hd : Disjoint X W) (hlt : ν < η)
    (hf : (refined ds es perm).Fixed ((refined ds es perm).relative W η) W (X ∪ W)) :
    Barrier (refined ds es perm) ν W X := by
  obtain ⟨a,ha⟩ := hp
  have hh : a ∈ W ∨ a ∉ X ∪ W :=
    or_iff_not_imp_left.mpr fun hn hh =>
      mem_compl.mp (hx ((mem_union.mp hh).resolve_right hn)) ha
  exact ⟨hd,refined_separates ds perm hc ⟨a,hh⟩,η,hlt,hf⟩

theorem ReadSide.fixed_shore (h : ReadSide es ds perm P l s L N U O X e) :
    let F := refined ds es perm
    F.Fixed (F.relative U (F.key e - F.price U)) U N := by
  intro F
  have hp : Position F U O X e (child O U) :=
    ⟨h.start,.refl _,Subset.rfl,Subset.rfl,fun _ ha hb =>
      (congrArg F.price (Subset.antisymm ha hb)).le⟩
  obtain ⟨W,_,hw,heq,_,_,he,_⟩ := h.restore hp
  have := child_unique Subset.rfl hw h.disjoint heq
  subst W
  exact (make_refines ds es perm l s).relative_fixed he.fixed (by rw [h.bound])

namespace ReadPair

variable (h : ReadPair es ds perm P l s L N U T X Y e β D θ)
include h

theorem exterior (hθ : θ ≤ ν) :
    Barrier (refined ds es perm) ((refined ds es perm).key e - ν) D (Pᶜ \ D) := by
  have hp := h.base.pressure
  unfold Pressure at hp
  rw [compl_compl] at hp
  exact barrier_of_free h.left.connected h.left.nonempty sdiff_subset disjoint_sdiff_self_left
    (((sub_lt_sub_iff_right ν).mpr h.peak).trans_le (sub_le_sub le_rfl hθ))
    (hp.restrict (subset_univ _))

end ReadPair

end Planar.Sweep
end

-- Planar.SweepReadBarriersHeld
section
/-!
# The two held barriers and insertion of the last group

The distinguished group remains inside the rebased domain. The
opposite shore is fixed strictly above the chosen allowance even
on the entire old shore and distinguished group together.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

variable {T Y V R : Finset α} {θ : Refined}

open Local
variable {ν η : Refined}

namespace ReadPair

variable (h : ReadPair es ds perm P l s L N U T X Y e β D θ)
include h

theorem barriers_held (h₀ : ReadSide es ds perm P l s L N U O X e)
    (ht : T ⊆ O) (hp : HeldRead es ds perm l s U O T X e θ S p)
    (ha : A ⊆ U) (hs : S = child O A) :
    let F := refined ds es perm
    let C := readColors ha h₀.disjoint ht
    let ν := F.key e - F.adjusted U O S
    HeldBarriers C F ν Pᶜ D C.G ∧ F.Fixed (F.relative U ν) U (C.G ∪ U) := by
  intro F C ν
  obtain ⟨_,hr⟩ := hp.first
  have hh := h₀.position hr.portion
  have hg : C.G ⊆ D := by
    intro x hx
    obtain ⟨ho,hn⟩ := mem_sdiff.mp hx
    exact h.base.active (mem_compl.mpr (notMem_union.mpr
      ⟨fun h' => disjoint_right.mp h₀.disjoint ho (h₀.shore h'),
       fun h' => hn (h.right.shore h')⟩))
  have hd : D ⊆ Lᶜ := fun _ h' => mem_compl.mpr (mem_sdiff.mp (h.base.free h')).2
  have hd' : D ⊆ N := h.base.free.trans sdiff_subset
  have hlt : ν < F.key (revStep e) - F.price T := by
    have he : F.key (revStep e) = F.key e := refined_reverse ds es perm e.1 e.2
    rw [he]
    exact (sub_lt_sub_iff_left _).mpr hp.range.2
  refine ⟨⟨?_,hg,h.exterior hp.covered,?_⟩,?_⟩
  · have hc : C.L = S := (readColors_L ha h₀.disjoint ht).trans hs.symm
    rw [hc]
    exact hh.bound.trans (h.base.covers (h.right.shore.trans ht))
  · have hh' : Disjoint (D ∩ (C.P ∪ C.G)) T :=
      (disjoint_union_left.mpr ⟨C.pt,C.gt⟩).mono_left inter_subset_right
    exact barrier_of_free h.left.connected h.left.nonempty (inter_subset_left.trans h.free)
      hh' hlt (h.right.fixed_shore.restrict (union_subset (inter_subset_left.trans hd)
        h.right.inside))
  · have hf := h₀.insertion hh (D := C.G) sdiff_subset (hg.trans hd')
    unfold ν
    rw [← allowance]
    exact hf

end ReadPair

omit [Fintype α] in
theorem Local.HeldBarriers.restrict {C : Colors α} {F : Model α Refined}
    (h : HeldBarriers C F ν N D C.G) (ha : A ⊆ C.G) :
    HeldBarriers C F ν N D A :=
  ⟨h.active,h.last,h.outside,h.exclude.smaller
    (inter_subset_inter_left (union_subset_union_right ha))⟩

end Planar.Sweep
end

-- Planar.SweepReadBarriersFull
section
/-!
# The three full barriers

Insertion after the opposite threshold gain protects the old shore.
At the same allowance the opposite anchor protects its own deletion
side. Together with the parent pressure these hypotheses suffice for
the three local intersections.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

variable {T Y V R : Finset α} {θ : Refined}

open Local
variable {ν η : Refined}

namespace ReadPair

variable (h : ReadPair es ds perm P l s L N U T X Y e β D θ)
include h

theorem barriers_full (hp : FullRead es ds perm l s U T X Y e θ S W p q)
    (ha : A ⊆ U) (hs : S = child T A) :
    let F := refined ds es perm
    let C := readColors ha h.disjoint (Subset.rfl (s := T))
    FullBarriers C F (F.key e - F.adjusted U T S) Pᶜ D Y := by
  intro F C
  have hc : C.L = S := (readColors_L ha h.disjoint Subset.rfl).trans hs.symm
  have ho : C.O = T := readColors_O ha h.disjoint Subset.rfl
  have hr := h.right.position hp.opposite
  have hy : Y ⊆ T := h.right.shore
  have hd : D ⊆ Lᶜ := fun _ h' => mem_compl.mpr (mem_sdiff.mp (h.base.free h')).2
  have hdn : D ⊆ Nᶜᶜ := by rw [compl_compl]; exact h.base.free.trans sdiff_subset
  have hlt : F.key e - F.adjusted U T S < F.reset U T (F.key (revStep e)) - F.price W := by
    have he : F.key (revStep e) = F.key e := refined_reverse ds es perm e.1 e.2
    rw [allowance,he]
    exact (sub_lt_sub_iff_left _).mpr hp.sorted.target
  obtain ⟨_,hm⟩ := hp.first
  refine ⟨?_,?_,h.exterior hp.covered,?_,?_⟩
  · rw [hc]
    exact (h.left.position hm.portion).bound.trans (h.base.covers hy)
  · rw [ho]
    exact hy
  · rw [ho]
    exact barrier_of_free h.left.connected h.left.nonempty (inter_subset_left.trans h.free)
      (C.pt.mono_left inter_subset_right) hlt
      (h.right.insertion hr (inter_subset_right.trans ha) (inter_subset_left.trans hd))
  · have hh : Disjoint (D ∩ Y) Yᶜ :=
      disjoint_left.mpr fun _ hy' hn => mem_compl.mp hn (mem_inter.mp hy').2
    exact barrier_of_free h.left.connected h.left.nonempty (inter_subset_left.trans h.free)
      hh hlt ((h.right.deletion hr).restrict (union_subset (inter_subset_left.trans hdn)
        (compl_subset_compl.mpr h.right.lower)))

end ReadPair

end Planar.Sweep
end

-- Planar.SweepReadActual
section
/-!
# The local thresholds in the true coloring

The two cases use the same adjusted price at the chosen endpoint.
The projection hypotheses are now stated directly with the proof
price used by the local comparison.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

variable {T Y V R : Finset α} {θ : Refined}

open Local
variable {ν η : Refined}

theorem read_before (ha : A ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) :
    (readColors ha hd ht).beforeLast = Oᶜ := by
  rw [Colors.beforeLast,readColors_P,readColors_L]
  ext x
  by_cases hx : x ∈ A
  · simp [hx,disjoint_left.mp hd (ha hx)]
  · simp [child,hx]

theorem read_after (ha : A ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) :
    (readColors ha hd ht).afterLast = Tᶜ := by
  rw [Colors.afterLast,read_before,readColors_G]
  ext x
  by_cases hx : x ∈ T
  · simp [hx,ht hx]
  · by_cases ho : x ∈ O <;> simp [hx,ho]

theorem read_price (full : Bool) (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (ha : A ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) (hs : S = child O A) :
    let C := readColors ha hd ht
    (proofModel full ds es perm C.U C.O).price C.P =
      (refined ds es perm).adjusted U O S := by
  dsimp only
  rw [readColors_U,readColors_O,readColors_P,hs]
  exact left_price full ds es perm hd ha

theorem ReadPair.full_actual (h : ReadPair es ds perm P l s L N U T X Y e β D θ)
    (hp : FullRead es ds perm l s U T X Y e θ S W p q)
    (ha : A ⊆ U) (hs : S = child T A) :
    let F := refined ds es perm
    let C := readColors ha h.disjoint (Subset.rfl (s := T))
    let H := proofModel true ds es perm C.U C.O
    FullBarriers C F (F.key e - H.price C.P) Pᶜ D Y := by
  dsimp only
  rw [read_price true ds es perm ha h.disjoint Subset.rfl hs]
  exact h.barriers_full hp ha hs

end Planar.Sweep
end

-- Planar.SweepTrackBarriers
section
/-!
# All held comparison witnesses

The final distinguished movement supplies the strict separation
for the computed credit, and both barriers use the same threshold.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

variable {A B D : Finset V} {θ : Refined}

open Local Model

structure HeldWitness (es : Edges V) (ds : Charges V) (perm : Finset V → Prop)
    (P D : Finset V) (C : Colors V) (e : Step V) : Prop where
  barriers :
    let F := refined ds es perm
    let H := Held.model ds es perm C.U C.O
    HeldBarriers C F (F.key e - H.price C.P) Pᶜ D C.G
  connected : Spans es C.G
  peak : ¬ Pays C.G e.1 e.2
  insert :
    let F := refined ds es perm
    let H := Held.model ds es perm C.U C.O
    F.Fixed (F.relative C.U (F.key e - H.price C.P)) C.U (C.G ∪ C.U)
  saving :
    let H := Held.model ds es perm C.U C.O
    H.price C.afterLast < H.price C.P
  step :
    (Held.model ds es perm C.U C.O).step C.beforeLast C.afterLast ≤
      (refined ds es perm).key e

namespace TrackedCrossing

variable (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
include h

theorem last_le : (marked es ds masks c Pᶜ).step H Y ≤ (marked es ds masks c Pᶜ).key e := by
  have href := make_refines ds es (Permitted es ds masks c Pᶜ) l s
  have hh : (chronology es ds masks c Pᶜ l s).key (H,Y) ≤
      (chronology es ds masks c Pᶜ l s).key e := by
    by_cases hne : (H,Y) = e
    · exact le_of_eq (congrArg _ hne)
    · exact (h.peak.greatest _ h.last hne).le
  exact href.mono hh

theorem held_actual
    (ht : TrackedRead es ds masks c l fs K P s β L N U H Y X Z D e θ)
    (hp : HeldRead es ds (Permitted es ds masks c Pᶜ) l s U Hᶜ Yᶜ X e θ S u)
    (ha : A ⊆ U) (hs : S = child Hᶜ A) :
    HeldWitness es ds (Permitted es ds masks c Pᶜ) P D
      (readColors ha ht.held.disjoint (compl_subset_compl.mpr h.upper)) e := by
  let perm := Permitted es ds masks c Pᶜ
  let C := readColors ha ht.held.disjoint (compl_subset_compl.mpr h.upper)
  let F := refined ds es perm
  let M := Held.model ds es perm C.U C.O
  have hu : C.U = U := readColors_U ha ht.held.disjoint _
  have hg : C.G = Y \ H := by
    rw [show C.G = Hᶜ \ Yᶜ from rfl,rev_movement]
  have hb : C.beforeLast = H := (read_before ha ht.held.disjoint _).trans (compl_compl _)
  have hy : C.afterLast = Y := (read_after ha ht.held.disjoint _).trans (compl_compl _)
  have he : M.price C.P = F.adjusted U Hᶜ S :=
    read_price false ds es perm ha ht.held.disjoint (compl_subset_compl.mpr h.upper) hs
  obtain ⟨hb',hf⟩ := ht.pair.barriers_held ht.held (compl_subset_compl.mpr h.upper) hp ha hs
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change HeldBarriers C F (F.key e - M.price C.P) Pᶜ D C.G
    rw [he]
    exact hb'
  · change Spans es C.G
    rw [hg]
    exact h.center.group
  · change ¬ Pays C.G e.1 e.2
    rw [hg]
    exact h.peak_group
  · change F.Fixed (F.relative C.U (F.key e - M.price C.P)) C.U (C.G ∪ C.U)
    rw [he,hu]
    exact hf
  · change M.price C.afterLast < M.price C.P
    rw [he,hy]
    have hm : M.price Y = F.price Y :=
      Held.model_right ds es perm C.O (hu.symm ▸ h.departure.passage.subset) Subset.rfl
    rw [hm,← (refined_symmetric ds es perm).states Y]
    exact hp.range.2
  · change M.step C.beforeLast C.afterLast ≤ F.key e
    rw [hb,hy]
    have hm : M.step H Y = F.step H Y :=
      Held.model_right ds es perm C.O (hu.symm ▸ h.lower.1) h.upper
    exact hm.trans_le h.last_le

end TrackedCrossing

end Planar.Sweep
end

-- Planar.TreeLocalSource
section
/-!
# From a tracked crossing and short paths to the held comparison

The seed may be chosen at the highest indexed site of the last
movement. Its protection then works simultaneously for every
combination of displacement masks that avoids it.
-/

namespace Planar.Sweep.Local.Input

open Finset Demand Incidence
variable {α ι κ : Type} [DecidableEq α] [Fintype α] [Fintype ι]
    {m : Input ι α} {c : Colors α} {b : Class ι α}
    {B S A P : Finset α} {peak : Step α} {r : List (Step α)}
    {R : κ → ι → Prop} {J : κ → Finset α}
    {masks : Finset α → Prop} {z Λ : ℤ} {K : ℕ} {s : Bool} {v : α}

lemma tracked (hw : HeldWitness m.edges m.demands m.permit P B c peak)
    (hp : m.available = Pᶜ)
    (hc : Complete false m.demands m.edges m.permit m.sites s c.U c.O c.P c.afterLast S peak
      (r ++ [(c.beforeLast,c.afterLast)]))
    (hB : B ⊆ S) (hf : c.lastSites A ⊆ m.available)
    (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A) (hg : Local.Protected m.sites v A) :
    m.HeldSource c s B S A v peak r := by
  refine ⟨hc,?_,hB,hf,hv,hn,hg,hw.connected,hw.peak,hw.insert⟩
  rw [hp]
  exact hw.barriers.restrict ha

variable [Fintype κ] [DecidableEq κ]

theorem Valid.credit (hm : m.Valid)
    (h : Corrections c m.d m.w m.ord v R J)
    (hp : m.permit = Permitted m.edges m.demands masks z m.available)
    (hj : Joining m.edges m.demands masks z K) (ho : OrderRule m.edges m.demands z Λ)
    (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3)
    (hg : m.permit c.G) (hl : cutSize m.edges c.G ≤ 2 * Λ)
    (hs : ∀ i, cutSize m.edges (J i) ≤ Λ) :
    m.Credit c (joined J univ) := by
  refine ⟨h.decreases hm.expansion.nonneg hm.ordinary.detects _,
    h.strict hm.expansion.nonneg hm.ordinary.detects,?_⟩
  intro C hc hv
  rw [hp] at hg hc ⊢
  exact h.permit hm.expansion hm.ordinary hm.order hj ho hK hg hl hs hc hv

theorem Valid.retain_held (hm : m.Valid)
    (hw : HeldWitness m.edges m.demands m.permit P B c peak)
    (hp : m.available = Pᶜ)
    (hc : Complete false m.demands m.edges m.permit m.sites b.sign c.U c.O c.P c.afterLast S peak
      (r ++ [(c.beforeLast,c.afterLast)]))
    (hB : B ⊆ S) (hf : c.lastSites (joined J univ) ⊆ m.available)
    (h : Corrections c m.d m.w m.ord b.data.seed R J)
    (hv : b.data.seed ∈ c.G) (hg : Local.Protected m.sites b.data.seed (joined J univ))
    (he : m.permit = Permitted m.edges m.demands masks z m.available)
    (hj : Joining m.edges m.demands masks z K) (ho : OrderRule m.edges m.demands z Λ)
    (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3)
    (hl : cutSize m.edges c.G ≤ 2 * Λ)
    (hs : ∀ i, cutSize m.edges (J i) ≤ Λ)
    (hd : b.data.Correct c m.d (joined J univ) m.corner)
    (ht : b.data.visible = c.visible m.d m.ord) (hb : b.full = false) :
    m.Retained b (c.heldMoves (joined J univ) r) := by
  have hh := tracked hw hp hc hB hf (h.subset univ) hv (h.avoids _) hg
  have hh' := hm.credit h he hj ho hK hh.permit_group hl hs
  exact hh.retain hm hd ht hh' hb

end Planar.Sweep.Local.Input
end

-- Planar.TreeLocalParity
section
/-!
# Integrating the visible ordinary differences

On an ordinary edge within the complement of the central shore only
a parity is needed. A private contact guess supplies the change of
the visible bit. The common normalized labels supply the other bit.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α ι : Type} [DecidableEq α] {D S T P A X Y : Finset α}
    {x y : α} {c : Colors α}

lemma split_flip (hd : Disjoint S T) (x y : α) :
    Split {x,y} (S ∪ T) ↔ ¬ (Split {x,y} S ↔ Split {x,y} T) := by
  simp only [split_pair,mem_union]
  have hx := fun h : x ∈ S => disjoint_left.mp hd h
  have hy := fun h : y ∈ S => disjoint_left.mp hd h
  tauto

namespace Colors

abbrev contact (c : Colors α) (D : Finset α) :=
  ¬ Disjoint D c.G ∧ ¬ Disjoint D c.T

lemma hidden_split (c : Colors α) (D : Finset α) :
    Split D (c.source D) ↔ c.hidden D := by
  have he := c.alpha_osc D
  rw [Incidence.osc_ind,fee_state] at he
  exact bit_eq.mp he

lemma neither (hd : Disjoint D c.J) (hx : x ∈ D) (hn : x ∉ c.G) :
    x ∈ c.U ∨ x ∈ c.T := by
  rcases mem_union.mp (c.noJ.mpr hd hx) with hu | ho
  · exact .inl hu
  · exact .inr ((mem_union.mp ho).resolve_left hn)

lemma split_last (hd : Disjoint D c.J) :
    Split D c.G ↔ ¬ (c.hidden D ↔ c.contact D) := by
  constructor
  · rintro ⟨hg,x,hx,hn⟩ h
    have hg' := not_disjoint_iff.mpr hg
    by_cases ht : Disjoint D c.T
    · have hu := (neither hd hx hn).resolve_right (disjoint_left.mp ht hx)
      exact (h.mp ⟨not_disjoint_iff.mpr ⟨x,hx,hu⟩,hd,hg',ht⟩).2 ht
    · exact ht (h.mpr ⟨hg',ht⟩).2.2.2
  · intro hn
    by_cases hh : c.hidden D
    · obtain ⟨x,hx,hu⟩ := not_disjoint_iff.mp hh.1
      exact ⟨not_disjoint_iff.mp hh.2.2.1,x,hx,disjoint_left.mp c.ug hu⟩
    · have h := not_not.mp (fun h => hn (iff_of_false hh h))
      obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp h.2
      exact ⟨not_disjoint_iff.mp h.1,x,hx,disjoint_left.mp c.gt.symm ht⟩

private lemma parity_transfer {P Q R S : Prop}
    (h : (¬ (P ↔ Q)) ↔ ¬ (R ↔ S)) : R ↔ ¬ (¬ (P ↔ S) ↔ Q) := by
  tauto

theorem private_edge (ha : A ⊆ c.G) (hd : Disjoint {x,y} c.J) :
    Split {x,y} (c.G \ A) ↔ ¬ (Split {x,y} (c.marks {x,y} A) ↔ c.contact {x,y}) := by
  have hh := split_flip (source_disjoint ha {x,y}) x y
  rw [hidden_split] at hh
  have hg := split_flip (show Disjoint (c.G \ A) A from
    disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2) x y
  rw [sdiff_union_of_subset ha,split_last hd] at hg
  rw [split_marks,hh]
  exact parity_transfer hg

end Colors

variable {d : ι → Finset α} {ord : List ι} {J : Finset α} {a : ι → Finset α}
    {b : ι → Bool} {v : α}

def Channel (d : ι → Finset α) (ord : List ι) (J : Finset α)
    (a : ι → Finset α) (b : ι → Bool) (x y : α × Bool) :=
  x.1 ∉ J ∧ y.1 ∉ J ∧ ∃ i ∈ ord, d i = {x.1,y.1} ∧
    (x.2 = y.2 ↔ (Split (d i) (a i) ↔ b i = true))

noncomputable def integrate [Fintype α] (d : ι → Finset α) (ord : List ι) (J : Finset α)
    (a : ι → Finset α) (b : ι → Bool) (v : α) : Finset α := by
  classical
  exact univ.filter (fun x => Relation.ReflTransGen (Channel d ord J a b) (v,true) (x,true))

lemma Channel.extend {i : ι} (hi : i ∈ ord) (he : d i = {x,y}) (hx : x ∉ J) (hy : y ∉ J)
    (s : Bool) (a : ι → Finset α) (b : ι → Bool) :
    ∃ t, Channel d ord J a b (x,s) (y,t) := by
  by_cases hh : Split (d i) (a i) ↔ b i = true
  · exact ⟨s,hx,hy,i,hi,he,iff_of_true rfl hh⟩
  · exact ⟨!s,hx,hy,i,hi,he,iff_of_false (by change s ≠ !s; cases s <;> decide) hh⟩

private lemma parity_step {s t : Bool} {P Q R : Prop} (ht : s = t ↔ R)
    (hk : (¬ (P ↔ Q)) ↔ ¬ R) (hs : s = true ↔ P) : t = true ↔ Q := by
  cases s <;> cases t <;> simp only [Bool.false_eq_true,Bool.true_eq_false] at * <;> tauto

lemma Channel.step {s t : Bool} (h : Channel d ord c.J (fun i => c.marks (d i) A) b (x,s) (y,t))
    (ha : A ⊆ c.G) (hb : ∀ i ∈ ord, Disjoint (d i) c.J → (b i = true ↔ c.contact (d i)))
    (hs : s = true ↔ x ∈ c.G \ A) : t = true ↔ y ∈ c.G \ A := by
  obtain ⟨hx,hy,i,hi,he,ht⟩ := h
  change d i = {x,y} at he
  have hd : Disjoint {x,y} c.J := by simp [hx,hy]
  have hh := hb i hi (by rw [he];exact hd)
  dsimp only at ht
  rw [hh,he] at ht
  have hk := Colors.private_edge ha hd
  rw [split_pair] at hk
  change s = t ↔ _ at ht
  exact parity_step ht hk hs

end Planar.Sweep.Local
end

-- Planar.TreeLocalIntegrate
section
/-!
# The integrated mask is the distinguished movement

Every site of the connected last group can be reached with some
parity. Induction on the propagation then identifies precisely the
sites outside the displaced part. The residual set itself need not
be connected.
-/

namespace Planar.Sweep.Local

open Finset Demand Relation
variable {α ι : Type} [DecidableEq α] {d : ι → Finset α} {ord : List ι}
    {e : ι → α × α} {J G A : Finset α} {a : ι → Finset α} {c : Colors α}
    {b : ι → Bool} {v x : α} {s : Bool}

lemma reaches_group (ha : Spans (ord.map e) G) (hj : Disjoint G J)
    (hp : ∀ i ∈ ord, d i = {(e i).1,(e i).2}) (hv : v ∈ G)
    (a : ι → Finset α) (b : ι → Bool) (hx : x ∈ G) :
    ∃ t, ReflTransGen (Channel d ord J a b) (v,true) (x,t) := by
  classical
  let f := Channel d ord J a b
  let S := G.filter (fun y => ∃ t, ReflTransGen f (v,true) (y,t))
  have hs : S ⊆ G := filter_subset ..
  have hne : S.Nonempty := ⟨v,mem_filter.mpr ⟨hv,true,.refl⟩⟩
  have ht : G ⊆ S := by
    by_contra hn
    obtain ⟨p,hp',hpG,hπ⟩ := ha S ⟨hs,hn⟩ hne
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp'
    apply (split_pair _ _ _).mp hπ
    have hu := hpG (mem_insert_self ..)
    have hw := hpG (mem_insert_of_mem (mem_singleton_self _))
    have hj₁ := disjoint_left.mp hj hu
    have hj₂ := disjoint_left.mp hj hw
    constructor
    · intro hm
      obtain ⟨_,s,hs⟩ := mem_filter.mp hm
      obtain ⟨t,ht⟩ := Channel.extend hi (hp i hi) hj₁ hj₂ s a b
      exact mem_filter.mpr ⟨hw,t,hs.tail ht⟩
    · intro hm
      obtain ⟨_,s,hs⟩ := mem_filter.mp hm
      obtain ⟨t,ht⟩ := Channel.extend hi ((hp i hi).trans (pair_comm ..)) hj₂ hj₁ s a b
      exact mem_filter.mpr ⟨hu,t,hs.tail ht⟩
  exact (mem_filter.mp (ht hx)).2

lemma Channel.reached (ha : A ⊆ c.G) (hv : v ∈ c.G \ A)
    (hb : ∀ i ∈ ord, Disjoint (d i) c.J → (b i = true ↔ c.contact (d i)))
    {u : α × Bool} (hr : ReflTransGen (Channel d ord c.J (fun i => c.marks (d i) A) b)
        (v,true) u) : u.2 = true ↔ u.1 ∈ c.G \ A := by
  induction hr with
  | refl => exact iff_of_true rfl hv
  | tail _ h ih => exact Channel.step h ha hb ih

theorem integrate_eq [Fintype α] (ha : A ⊆ c.G) (hv : v ∈ c.G \ A)
    (hg : Spans (ord.map e) c.G) (hp : ∀ i ∈ ord, d i = {(e i).1,(e i).2})
    (hb : ∀ i ∈ ord, Disjoint (d i) c.J → (b i = true ↔ c.contact (d i))) :
    integrate d ord c.J (fun i => c.marks (d i) A) b v = c.G \ A := by
  classical
  ext x
  rw [integrate,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · intro h
    exact (Channel.reached ha hv hb h).mp rfl
  · intro hx
    have hj : Disjoint c.G c.J := (disjoint_union_left.mp c.jo.symm).1
    obtain ⟨s,hs⟩ := reaches_group hg hj hp (mem_sdiff.mp hv).1
      (fun i => c.marks (d i) A) b (mem_sdiff.mp hx).1
    have hh : s = true := (Channel.reached ha hv hb hs).mpr hx
    rwa [hh] at hs

end Planar.Sweep.Local
end

-- Planar.TreeLocalNormalize
section
/-!
# Recovering the class masks from sums of short path outputs

A representative of incidence labels can be translated independently
on every demand. Taking the complement of the minimum slot on its
support gives the same bit mask for every such representative.
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence
variable {α ι κ : Type} [DecidableEq α] {d : ι → Finset α}
    {a b a' b' : ι → α → ℤ} {c : Colors α} {A : Finset α}

def markTable (d : ι → Finset α) (a : ι → α → ℤ) := fun i => d i \ low (d i) (a i)

lemma markTable_congr (h : Equivalent d a b) : markTable d a = markTable d b := by
  funext i
  have he : low (d i) (a i) = low (d i) (b i) := by
    ext x
    rw [mem_low,mem_low]
    refine and_congr_right (fun hx => forall_congr' fun y => forall_congr' fun hy => ?_)
    have := h i x hx y hy
    omega
  rw [markTable,markTable,he]

lemma above_low (D X : Finset α) :
    D \ low D (ind X) = if D ⊆ X then ∅ else D ∩ X := by
  by_cases h : D ⊆ X
  · rw [if_pos h]
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact hn (mem_low.mpr ⟨hx,fun y hy => by simp [ind,bit,h hx,h hy]⟩)
  · rw [if_neg h]
    obtain ⟨y,hy,hn⟩ := not_subset.mp h
    ext x
    rw [mem_sdiff,mem_inter]
    refine and_congr_right fun hx => ?_
    constructor
    · intro he
      by_contra ht
      exact he (mem_low.mpr ⟨hx,fun y _ => by
        simpa [ind,bit,ht] using (ind_bounds X y).1⟩)
    · intro ht he
      have hh := (mem_low.mp he).2 y hy
      simp [ind,bit,ht,hn] at hh

lemma markTable_eq (ha : A ⊆ c.G) (h : Equivalent d a (c.alpha d + lift (ind A))) :
    markTable d a = fun i => c.marks (d i) A := by
  rw [markTable_congr h]
  funext i
  change d i \ low (d i) (ind (c.source (d i)) + ind A) = _
  rw [← ind_union (Colors.source_disjoint ha (d i)),above_low]
  rfl

omit [DecidableEq α] in
lemma add_equiv (h : Equivalent d a b) (h' : Equivalent d a' b') :
    Equivalent d (a + a') (b + b') := by
  intro i x hx y hy
  have := h i x hx y hy
  have := h' i x hx y hy
  simp only [Pi.add_apply]
  omega

variable {u : κ → ι → α → ℤ} {R : κ → ι → Prop} {J : κ → Finset α}
    {s : Finset κ}

omit [DecidableEq α] in
lemma sum_equiv {u' : κ → ι → α → ℤ} (h : ∀ k, Equivalent d (u k) (u' k)) :
    Equivalent d (∑ k ∈ s, u k) (∑ k ∈ s, u' k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ _ _ => by simp
  | insert j s hj ih => rw [sum_insert hj,sum_insert hj]; exact add_equiv (h j) ih

lemma sum_lifts (hd : ∀ k l, k ≠ l → Disjoint (J k) (J l)) :
    (∑ k ∈ s, lift (ind (J k)) : ι → α → ℤ) = lift (ind (joined J s)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    funext i x
    simp [lift,ind,bit,joined]
  | insert j s hj ih =>
    rw [sum_insert hj,ih,joined_insert,lift_union (joined_disjoint hd hj)]

theorem recover_sum (hd : ∀ k l, k ≠ l → Disjoint (J k) (J l))
    (hf : Equivalent d (a + ∑ k ∈ s, labels c.U (R k)) (c.alpha d))
    (he : ∀ k, Equivalent d (u k) (labels c.U (R k) + lift (ind (J k)))) :
    Equivalent d (a + ∑ k ∈ s, u k) (c.alpha d + lift (ind (joined J s))) := by
  have hh := add_equiv (show Equivalent d a a from fun _ _ _ _ _ => rfl)
    (sum_equiv (s := s) he)
  rw [sum_add_distrib,sum_lifts hd,← add_assoc] at hh
  have hl := add_equiv hf (show Equivalent d (lift (ind (joined J s)))
    (lift (ind (joined J s))) from fun _ _ _ _ _ => rfl)
  exact fun i x hx y hy => (hh i x hx y hy).trans (hl i x hx y hy)

end Planar.Sweep.Local
end

-- Planar.TreeLocalResidual
section
/-!
# The undisplaced part and the corrected path representatives
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence
variable {α ι κ : Type} [DecidableEq α] [Fintype κ] {d : ι → Finset α}
    {a : ι → α → ℤ} {c : Colors α} {U : Finset α} {H N : ι → Prop}
    {u : κ → ι → α → ℤ} {R : κ → ι → Prop} {J : κ → Finset α}

lemma total_labels (active : ∀ k i, R k i → H i)
    (exclusive : ∀ k l i, R k i → R l i → k = l)
    (residual : ∀ i, N i ↔ H i ∧ ¬ ∃ k, R k i) (U : Finset α) :
    labels U N + ∑ k, labels U (R k) = labels U H := by
  classical
  funext i
  have hs (s : Finset κ) :
      (∑ k ∈ s, labels U (R k)) i = ∑ k ∈ s, labels U (R k) i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => rw [sum_insert hk,sum_insert hk,Pi.add_apply,ih]
  rw [Pi.add_apply,hs]
  by_cases he : ∃ k, R k i
  · obtain ⟨k,hk⟩ := he
    rw [sum_eq_single k]
    · have h : ¬ N i := fun h => ((residual i).mp h).2 ⟨k,hk⟩
      simp [labels,h,hk,active k i hk]
    · intro l _ hl
      have hh : ¬ R l i := fun h => hl (exclusive l k i h hk)
      simp [labels,hh]
    · simp
  · rw [sum_eq_zero]
    · have hn := (residual i).trans (and_iff_left he)
      simp [labels,hn]
    · intro k _
      have hh : ¬ R k i := fun h => he ⟨k,h⟩
      simp [labels,hh]

variable [Fintype α] [Fintype ι] {w : ι → Refined} {ord : List ι} {v : α}

theorem Corrections.recover (h : Corrections c d w ord v R J)
    (hw : ∀ i, 0 ≤ w i) (hd : Detects d w)
    (hn : ∀ i, N i ↔ c.hidden (d i) ∧ ¬ ∃ k, R k i)
    (he : Equivalent d a (labels c.U N + ∑ k, (labels c.U (R k) + lift (ind (J k))))) :
    markTable d a = fun i => c.marks (d i) (joined J univ) := by
  apply markTable_eq (h.subset _)
  rw [sum_add_distrib,← add_assoc,total_labels h.active h.exclusive hn,
    sum_lifts (h.disjoint hw hd),← alpha_labels] at he
  exact he

end Planar.Sweep.Local
end

-- Planar.TreeLocalKit
section
/-!
# Making offers from a screened proposal

Before grouping the offers we normalize their common incidence
labels, integrate the distinguished movement and retain its visible
length. The private contact and the central shore are then discarded.
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence
variable {α ι κ : Type} [DecidableEq α] [DecidableEq ι]

structure Kit (ι α : Type) where
  seed : α
  flag : Finset ι
  last : Finset ι
  bit : Finset ι
  matrix : ι → α → ℤ

namespace Kit

variable (q : Kit ι α)

def data (d : ι → Finset α) (b : Boundary ι α) (n : ℤ) : HeldData ι α :=
  ⟨b,fun i => decide (i ∈ q.flag),fun i => decide (i ∈ q.last),fun i => decide (i ∈ q.bit),
    markTable d q.matrix,q.seed,n⟩

structure Fits (c : Colors α) (d : ι → Finset α) (A : Finset α) (corner : ι → α) : Prop where
  flags : ∀ i, i ∈ q.flag ↔ c.flag (d i)
  lasts : ∀ i, c.tri (d i) → (i ∈ q.last ↔ Disjoint (d i) c.T)
  bits : ∀ i, c.tri (d i) → Disjoint (d i) c.T → (i ∈ q.bit ↔ corner i ∈ c.lastSites A)
  marks : markTable d q.matrix = fun i => c.marks (d i) A
  displaced : A ⊆ c.G

lemma Fits.correct {q : Kit ι α} {c : Colors α} {d : ι → Finset α} {A : Finset α}
    {corner : ι → α} (h : q.Fits c d A corner)
    {b : Boundary ι α} (hb : b = c.boundary d) (n : ℤ) :
    (q.data d b n).Correct c d A corner :=
  ⟨hb,fun i => decide_eq_true_iff.trans (h.flags i),
    fun i hi => decide_eq_true_iff.trans (h.lasts i hi),
    fun i hi ht => decide_eq_true_iff.trans (h.bits i hi ht),
    fun i => congrFun h.marks i,h.displaced⟩

end Kit

abbrev Proposal (α ι : Type) := Filter.Source α ι × Finset α

abbrev CandidateOffer (ι α : Type) := Offer (Class ι α) α

def fullClass (b : Boundary ι α) (s : Bool) (v : α) : Class ι α :=
  ⟨s,true,⟨b,fun _ => false,fun _ => false,fun _ => false,fun _ => ∅,v,0⟩⟩

def fullOffer (a : Proposal α ι) (s : Bool) (v : α) : CandidateOffer ι α :=
  (fullClass a.1.boundary s v,a.1.active ++ [a.2])

namespace Input
variable [Fintype α] (m : Input ι α) (a : Proposal α ι)
    (s : Bool) (q : Kit ι α) (z : Finset ι)

def heldClass (b : Boundary ι α) (s : Bool) (q : Kit ι α) (n : ℤ) : Class ι α :=
  ⟨s,false,q.data m.d b n⟩

noncomputable def group :=
  integrate m.d m.ord a.1.J (markTable m.d q.matrix) (fun i => decide (i ∈ z)) q.seed

noncomputable def lengthGuess :=
  Colors.trialLength m.d m.ord (fun i => ind (markTable m.d q.matrix i)) (m.group a q z)

noncomputable def heldOffer : CandidateOffer ι α :=
  (m.heldClass a.1.boundary s q (m.lengthGuess a q z),a.1.active ++ [m.group a q z])

variable [Fintype ι] {m : Input ι α} {a : Proposal α ι} {q : Kit ι α} {z : Finset ι}
    {A : Finset α} {c : Colors α}

theorem Valid.group_eq (hm : m.Valid)
    (hj : a.1.J = c.J) (hc : Spans m.edges c.G)
    (hq : q.Fits c m.d A m.corner) (hv : q.seed ∈ c.G \ A)
    (hz : ∀ i ∈ m.ord, Disjoint (m.d i) c.J → (i ∈ z ↔ c.contact (m.d i))) :
    m.group a q z = c.G \ A ∧ m.lengthGuess a q z = c.visible m.d m.ord := by
  rw [hm.order] at hc
  have he : m.group a q z = c.G \ A := by
    rw [group,hj,hq.marks]
    exact integrate_eq hq.displaced hv hc hm.ordinary.paired
      (fun i hi hd => decide_eq_true_iff.trans (hz i hi hd))
  refine ⟨he,?_⟩
  rw [lengthGuess,hq.marks,he]
  exact Colors.true_length hq.displaced m.d m.ord

end Input
end Planar.Sweep.Local
end

-- Planar.TreeLocalSubmit
section
/-!
# Enumerating the offers of a round

The number of proposals may depend on the input table. The classes
are drawn from a separate list whose size uses only the number of
distinct screened boundaries and the common guesses.
-/

namespace Planar.Sweep.Local.Input

open Finset Demand Incidence
open scoped Classical
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype α]
    (m : Input ι α) (a : Proposal α ι) (q : Kit ι α) (z : Finset ι)
    (Q : List (Kit ι α)) (Z : List (Finset ι)) (T : List (Proposal α ι))

theorem lengthGuess_bounds :
    0 ≤ m.lengthGuess a q z ∧ m.lengthGuess a q z ≤ (m.ord.length : ℤ) * 2 := by
  refine ⟨length_nonneg ..,Incidence.total_bound ?_⟩
  intro i _
  refine osc_le (by decide) ?_
  intro x _ y _
  change ind _ x + ind _ x - (ind _ y + ind _ y) ≤ 2
  have := ind_bounds (markTable m.d q.matrix i) x
  have := ind_bounds (markTable m.d q.matrix i) y
  have := ind_bounds (m.group a q z) x
  have := ind_bounds (m.group a q z) y
  omega

noncomputable def prepare (s : Bool) :=
  m.sites.map (fullOffer a s) ++ Q.flatMap fun q => Z.map fun z => m.heldOffer a s q z

noncomputable def submit :=
  T.flatMap fun a => m.prepare a Q Z false ++ m.prepare a Q Z true

variable {m : Input ι α} {a : Proposal α ι} {q : Kit ι α} {z : Finset ι}
    {Q : List (Kit ι α)} {Z : List (Finset ι)} {T : List (Proposal α ι)}
    {s : Bool} {v : α} {u : CandidateOffer ι α}

lemma submit_iff : u ∈ m.submit Q Z T ↔ ∃ a ∈ T, ∃ s, u ∈ m.prepare a Q Z s := by
  simp only [submit,List.mem_flatMap,List.mem_append]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  constructor
  · exact fun h => h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  · rintro ⟨s,h⟩
    cases s
    · exact .inl h
    · exact .inr h

lemma submit_full (ha : a ∈ T) (hv : v ∈ m.sites) (s : Bool) :
    fullOffer a s v ∈ m.submit Q Z T :=
  submit_iff.mpr ⟨a,ha,s,List.mem_append_left _ (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩

lemma submit_held (ha : a ∈ T) (hq : q ∈ Q) (hz : z ∈ Z) (s : Bool) :
    m.heldOffer a s q z ∈ m.submit Q Z T :=
  submit_iff.mpr ⟨a,ha,s,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨q,hq,List.mem_map.mpr ⟨z,hz,rfl⟩⟩)⟩

variable (m : Input ι α) (Q : List (Kit ι α)) (C : List (Boundary ι α))

def shelf (b : Boundary ι α) (s : Bool) :=
  m.sites.map (fullClass b s) ++ Q.flatMap fun q =>
    (List.range (m.ord.length * 2 + 1)).map fun n : ℕ => m.heldClass b s q (n : ℤ)

def classes := C.flatMap fun b => m.shelf Q b false ++ m.shelf Q b true

def capacity (k : ℕ) :=
  k * ((m.sites.length + Q.length * (m.ord.length * 2 + 1)) * 2)

omit [Fintype α] in
lemma classes_length : (m.classes Q C).length ≤ m.capacity Q C.length := by
  apply flat_length
  intro b _
  have hs (s : Bool) : (m.shelf Q b s).length ≤ m.sites.length + Q.length * (m.ord.length * 2 + 1) := by
    rw [shelf,List.length_append,List.length_map]
    exact Nat.add_le_add_left (flat_length _ _ _ (by simp)) _
  rw [List.length_append,mul_two]
  exact Nat.add_le_add (hs false) (hs true)

variable {m : Input ι α} {Q : List (Kit ι α)} {C : List (Boundary ι α)}

theorem classes_cover (hb : ∀ a ∈ T, a.1.boundary ∈ C) (h : u ∈ m.submit Q Z T) :
    u.1 ∈ m.classes Q C := by
  obtain ⟨a,ha,s,hu⟩ := submit_iff.mp h
  have hh : u.1 ∈ m.shelf Q a.1.boundary s := by
    rcases List.mem_append.mp hu with hm | hm
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      exact List.mem_append_left _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
    · obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hm
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hz
      have := m.lengthGuess_bounds a q z
      have hn : (m.lengthGuess a q z).toNat ∈ List.range (m.ord.length * 2 + 1) :=
        List.mem_range.mpr (by omega)
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr
        ⟨(m.lengthGuess a q z).toNat,hn,?_⟩⟩)
      rw [Int.toNat_of_nonneg this.1]
      rfl
  refine List.mem_flatMap.mpr ⟨_,hb a ha,?_⟩
  cases s
  · exact List.mem_append_left _ hh
  · exact List.mem_append_right _ hh

end Planar.Sweep.Local.Input
end

-- Planar.TreeLocalRound
section
/-!
# Correctness of one class filtering round
-/

namespace Planar.Sweep.Local.Input

open Finset Demand Incidence
open scoped Classical
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype ι]
    (m : Input ι α) (Q : List (Kit ι α)) (Z : List (Finset ι)) (T : List (Proposal α ι))

noncomputable def eligible (o : List (CandidateOffer ι α)) :=
  o.filter (fun u => decide (m.accepts u))

noncomputable def compute := table m.model (m.eligible (m.submit Q Z T))

def size (k : ℕ) := limit (Fintype.card α) (m.capacity Q k)

def Recovered (p : List (Step α)) :=
  Table.proper p = [] ∨
    ∃ b u, (b,u) ∈ m.submit Q Z T ∧ m.Retained b u ∧ Table.proper p ∈ windows u

def Screened (T : List (Proposal α ι)) (k : ℕ) :=
  ∃ C : List (Boundary ι α), C.length ≤ k ∧ ∀ a ∈ T, a.1.boundary ∈ C

variable {m : Input ι α} {Q : List (Kit ι α)} {Z : List (Finset ι)}
    {T : List (Proposal α ι)} {k : ℕ} {u : CandidateOffer ι α}
    {o : List (CandidateOffer ι α)}

omit [DecidableEq ι] [Fintype α] in
lemma eligible_iff : u ∈ m.eligible o ↔ u ∈ o ∧ m.accepts u := by simp [eligible]

theorem Valid.round (hm : m.Valid)
    {asks : Table.Requests α} {B : Table.Entries α}
    (hs : Screened T k)
    (hh : ∀ n t p, asks n t p → Table.Before asks n t B → m.Recovered Q Z T p) :
    Table.Round (m.size Q k) asks B (m.compute Q Z T) := by
  obtain ⟨C,hk,hb⟩ := hs
  have ha : ∀ u ∈ m.eligible (m.submit Q Z T), m.accepts u :=
    fun _ hu => (eligible_iff.mp hu).2
  refine Local.round (fun u hu => accepted_good u (ha u hu)) hm.separate
    (C := (m.classes Q C).toFinset) ?_ ?_ ?_
  · intro u hu
    exact List.mem_toFinset.mpr (classes_cover hb (eligible_iff.mp hu).1)
  · exact (List.toFinset_card_le _).trans ((m.classes_length Q C).trans
      (Nat.mul_le_mul_right _ hk))
  · intro n t p hp hbefore
    rcases hh n t p hp hbefore with he | ⟨b,u,hu,hr,hw⟩
    · exact .inl he
    · refine .inr ⟨(b,u),eligible_iff.mpr ⟨hu,hr.valid⟩,hr.minimal ha,?_⟩
      change Table.proper p ∈ windows (moves (path u))
      rwa [hr.normal]

end Planar.Sweep.Local.Input
end

-- Planar.MachineBoxMinimum
section
/-!
# Polynomial-time minimization of weighted incidence oscillation

The iteration starts at zero and performs one exact box minimization
per round. A uniform bound on the represented potentials follows from
their pointwise bounds at the current round. Normalization uses one
protected site after the final round.
-/

namespace Planar.Stack
open Planar.Sweep.Incidence
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V A : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {D : ∀ i, A i → Finset (V i)} {ord fac : ∀ i, List (A i)} {t : X → ℕ}
    {v : ∀ i, A i → V i → ℤ} {P : ∀ i, Finset (V i)} {z : ∀ i, V i → ℤ}

namespace BoxInput
variable (b : BoxInput x D ord fac t)

def budget (_b : BoxInput x D ord fac t) (i : X) (m : ℕ) :=
  iterations (Fintype.card (V i)) (t i) (ord i).length (fac i).length m

theorem limit {B : X → ℕ} (h : Can x (fun i => unary (B i))) :
    Can x (fun i => unary (b.budget i (B i))) := by
  have ha := (b.weight.unary_mul (b.ordinary.listLength.unary_mul h)).unary_add
    (b.facial.listLength.unary_mul h)
  exact b.sites.count.unary_mul (ha.scale 2)

omit [∀ i, Fintype (V i)] in
open Planar.Stack.Bound in
theorem space {k : X → ℕ} (hk : Can x (fun i => unary (k i))) :
    ∃ p : Bound, ∀ i (z : V i → ℤ), (∀ a, 0 ≤ z a ∧ z a ≤ (k i : ℤ)) →
      (b.sites.potentialCode i z).length ≤ p (x i).length := by
  obtain ⟨p,hp⟩ := b.sites.listed.length
  obtain ⟨q,hq⟩ := hk.unary_bound
  refine ⟨p * (2 * (2 * p + (2 * q + 1) + 1) + 1),?_⟩
  intro i z hz
  apply b.sites.array_bound i (fun v => zcode (z v)) (hp i) (q := 2 * q (x i).length + 1)
  intro a
  rw [zcode,length_pair,length_unary,length_unary]
  have := hz a
  have := hq i
  omega

variable [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)]

theorem minimize (hv : b.Values v)
    (hp : Can x (fun i => b.sites.subsetCode i (P i))) (nonempty : ∀ i, (P i).Nonempty) :
    Produces x b.sites.potentialCode (fun i =>
      Minimum (D i) (Sweep.Incidence.weights (ord i) (fac i) (t i)) (v i) (P i)) := by
  obtain ⟨B,hB,osc⟩ := b.sites.oscillation_bound b.labels D (v := v) hv
  let k := fun i => b.budget i (B i)
  let inv := fun i r => Iter (D i) (Sweep.Incidence.weights (ord i) (fac i) (t i)) (v i) (P i) (k i) r
  have hk := b.limit hB
  have run : Produces x b.sites.potentialCode (fun i => inv i (k i)) := by
    apply Produces.rounds _ k inv hk
    · exact ⟨_,b.sites.zeroPotential,fun i =>
        init (b.positive i) (nonempty i) (osc i) (b.paired i) (b.connects i) _⟩
    · obtain ⟨p,h⟩ := b.space hk
      refine ⟨p,fun i r hr u hu => h i u ?_⟩
      intro a
      have := hu.bounded a
      unfold k at hr
      omega
    · intro Y y arg r z hx _ hz hr hu
      let c := b.pull arg hx
      have hw : c.Values (fun j => v (arg j)) := Uniform₂.pull hv arg hx
      have h := c.step hw (P := fun j => P (arg j)) (z := z) (hx.trans (hp.reindex arg))
        hz (fun j => (hu j).level)
      exact h.mono (fun j _ hj => (hu j).step hj (weights_positive _ _ _).le
        (weights_ordinary (b.paired (arg j)) (b.connects (arg j)) _ _).detects (hr j))
  obtain ⟨z,hz,ok⟩ := run
  obtain ⟨a,ha,ca⟩ := b.sites.pick (fun i a => a ∈ P i) (b.sites.has hp) nonempty
  exact ⟨_,b.sites.normalizePotential hz ca,fun i => (ok i).finish (ha i)⟩

end BoxInput
end Planar.Stack
end

-- Planar.MachineRepresentative
section
/-!
# Translating the incidence minimization problem

The protected potential is determined only up to the supplied
representative. Demand-wise additive constants are immaterial.
-/

namespace Planar.Sweep.Incidence
variable {V A : Type} {D : A → Finset V} {v u : A → V → ℤ}
    {P : Finset V} {w : A → Demand.Refined} {z : V → ℤ}

def Representative (D : A → Finset V) (P : Finset V) (v u : A → V → ℤ) :=
  ∃ z, Protected P z ∧ Equivalent D v (u + lift z)

def Answer (D : A → Finset V) [Fintype A] (w : A → Demand.Refined)
    (P : Finset V) (u v : A → V → ℤ) :=
  ∃ z, Minimum D w u P z ∧ Equivalent D v (u + lift z)

theorem Equivalent.add (h : Equivalent D v u) (b : A → V → ℤ) :
    Equivalent D (v + b) (u + b) := by
  intro i x hx y hy
  have := h i x hx y hy
  simp only [Pi.add_apply]
  omega

theorem Equivalent.correct {r : V → ℤ} (h : Equivalent D v (u + lift z))
    (hr : ∀ a ∈ P, r a = z a) :
    Representative D P (v - lift r) u := by
  refine ⟨z - r,fun a ha => sub_eq_zero.mpr (hr a ha).symm,?_⟩
  intro i x hx y hy
  have := h i x hx y hy
  simp only [Pi.add_apply,Pi.sub_apply,lift] at this ⊢
  omega

theorem Representative.answer [Fintype A] (h : Representative D P v u)
    (m : Minimum D w v P z) : Answer D w P u (v + lift z) := by
  obtain ⟨r,hr,he⟩ := h
  have hh (f : V → ℤ) : Equivalent D (v + lift f) (u + lift (r + f)) := by
    rw [show (lift (r + f) : A → V → ℤ) = lift r + lift f from rfl,← add_assoc]
    exact he.add _
  refine ⟨r + z,⟨fun a ha => ?_,?_⟩,hh z⟩
  · simp [hr a ha,m.fixed a ha]
  intro f hf
  have hp : Protected P (f - r) := fun a ha => sub_eq_zero.mpr ((hf a ha).trans (hr a ha).symm)
  have hl := m.le _ hp
  rw [(hh z).phi_eq w,(hh (f - r)).phi_eq w,add_sub_cancel] at hl
  exact hl

end Planar.Sweep.Incidence
end

-- Planar.MachineMatrix
section
/-!
# Number matrices indexed by demands and sites

Every column reads the same potential, so a shift and its inverse are
uniform computations on array codes.
-/

namespace Planar.Stack.Domain
open Planar.Sweep.Incidence
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V A : X → Type}
    (d : Domain x V) (e : Domain x A)
    {v : ∀ i, A i → V i → ℤ} {z : ∀ i, V i → ℤ}

def matrixCode (i : X) (v : A i → V i → ℤ) :=
  (e.product d).potentialCode i (fun p => v p.1 p.2)

theorem matrix (h : Uniform₂ x e.code d.code (fun i a b => zcode (v i a b))) :
    Can x (fun i => d.matrixCode e i (v i)) :=
  (e.product d).storePotential (z := fun i p => v i p.1 p.2) h

theorem matrixAt (h : Can x (fun i => d.matrixCode e i (v i))) :
    Uniform₂ x e.code d.code (fun i a b => zcode (v i a b)) :=
  (e.product d).potentialAt (z := fun i p => v i p.1 p.2) h

theorem shiftMatrix (h : Can x (fun i => d.matrixCode e i (v i)))
    (hz : Can x (fun i => d.potentialCode i (z i))) :
    Can x (fun i => d.matrixCode e i (v i + Sweep.Incidence.lift (z i))) := by
  apply d.matrix e
  apply Uniform₂.of_call
  intro Y y arg j a hx hj ha
  exact ((d.matrixAt e h).call arg j a hx hj ha).zadd ((d.potentialAt hz).call arg a hx ha)

theorem correctMatrix (h : Can x (fun i => d.matrixCode e i (v i)))
    (hz : Can x (fun i => d.potentialCode i (z i))) :
    Can x (fun i => d.matrixCode e i (v i - Sweep.Incidence.lift (z i))) := by
  apply d.matrix e
  apply Uniform₂.of_call
  intro Y y arg j a hx hj ha
  exact ((d.matrixAt e h).call arg j a hx hj ha).zsub ((d.potentialAt hz).call arg a hx ha)

theorem potentialAbs (i : X) (g : V i → ℤ) (a : V i) :
    (g a).natAbs ≤ (d.potentialCode i g).length := by
  have hh := d.potential_length i g a
  rw [zcode,length_pair,length_unary,length_unary] at hh
  omega

end Planar.Stack.Domain
end

-- Planar.TreeLocalCodes
section
/-!
# Access to local model data

A single family of calls shares the demand indexing and the ordered
site list. Neither the edges nor the charged demands need to be
reconstructed from the encoded offers.
-/

namespace Planar.Stack
open Planar.Sweep Planar.Sweep.Local Planar.Demand
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I V : X → Type}
    {m : ∀ i, Input (I i) (V i)}

structure LocalAccess (x : X → Word) (m : ∀ i, Input (I i) (V i)) where
  sites : Domain x V
  labels : Domain x I
  support : Uniform x labels.code (fun i j => sites.subsetCode i ((m i).d j))
  ordinary : Can x (fun i => pack (labels.code i) (m i).ord)
  listing : Can x (fun i => pack (sites.code i) (m i).sites)
  weights : Uniform x labels.code (fun i j => refCode ((m i).w j))
  corner : Uniform x labels.code (fun i j => sites.code i ((m i).corner j))
  available : Can x (fun i => sites.subsetCode i (m i).available)
  permit : Uniform x sites.subsetCode (fun i S => [decide ((m i).permit S)])

namespace LocalAccess
variable (h : LocalAccess x m)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    LocalAccess y (fun j => m (arg j)) where
  sites := h.sites.pull arg hx
  labels := h.labels.pull arg hx
  support := h.support.pull arg hx
  ordinary := hx.trans (h.ordinary.reindex arg)
  listing := hx.trans (h.listing.reindex arg)
  weights := h.weights.pull arg hx
  corner := h.corner.pull arg hx
  available := hx.trans (h.available.reindex arg)
  permit := h.permit.pull arg hx

theorem permitted {S : ∀ i, Finset (V i)} (hs : Can x (fun i => h.sites.subsetCode i (S i))) :
    Decides x (fun i => (m i).permit (S i)) :=
  (h.permit.call id S (Can.refl _) hs).decides (fun _ => decide_eq_true_iff)

end LocalAccess

namespace Domain
variable (d : Domain x V) (e : Domain x I)

noncomputable def proposalCode (i : X) :=
  prodCode (d.sourceCode e i) (d.subsetCode i)

noncomputable def kitCode (i : X) (q : Kit (I i) (V i)) :=
  pair (d.code i q.seed)
    (pair (e.subsetCode i q.flag)
      (pair (e.subsetCode i q.last)
        (pair (e.subsetCode i q.bit) (d.matrixCode e i q.matrix))))

noncomputable def dataCode (i : X) (b : HeldData (I i) (V i)) :=
  pair (d.boundaryCode e i b.boundary)
    (pair (e.bitTable i b.flag)
      (pair (e.bitTable i b.last)
        (pair (e.bitTable i b.bit)
          (pair (d.maskTable e i b.marks)
            (pair (d.code i b.seed) (wide b.visible))))))

noncomputable def classCode (i : X) (b : Class (I i) (V i)) :=
  pair [b.sign] (pair [b.full] (d.dataCode e i b.data))

noncomputable def candidateCode (i : X) :=
  prodCode (d.classCode e i) (d.orderCode i)

theorem dataCode_inj (i : X) : Function.Injective (d.dataCode e i) := by
  rintro ⟨b,f,l,t,z,v,n⟩ ⟨b',f',l',t',z',v',n'⟩ h
  obtain ⟨hb,h⟩ := pair_injective h
  obtain ⟨hf,h⟩ := pair_injective h
  obtain ⟨hl,h⟩ := pair_injective h
  obtain ⟨ht,h⟩ := pair_injective h
  obtain ⟨hz,h⟩ := pair_injective h
  obtain ⟨hv,hn⟩ := pair_injective h
  have eb : b = b' := d.boundaryCode_inj e i hb
  have ef : f = f' := e.bitTable_inj i hf
  have el : l = l' := e.bitTable_inj i hl
  have et : t = t' := e.bitTable_inj i ht
  have ez : z = z' := d.maskTable_inj e i hz
  have ev : v = v' := d.inj i hv
  have en : n = n' := wide_injective hn
  rw [eb,ef,el,et,ez,ev,en]

theorem classCode_inj (i : X) : Function.Injective (d.classCode e i) := by
  rintro ⟨s,t,b⟩ ⟨s',t',b'⟩ h
  obtain ⟨hs,h⟩ := pair_injective h
  obtain ⟨ht,hb⟩ := pair_injective h
  have es : s = s' := (List.cons.inj hs).1
  have et : t = t' := (List.cons.inj ht).1
  have eb : b = b' := d.dataCode_inj e i hb
  rw [es,et,eb]

end Domain
end Planar.Stack
end

-- Planar.TreeLocalSum
section
/-!
# Summing refined prices over the finite demand domain
-/

namespace Planar.Stack
open Planar.Sweep Planar.Sweep.Local Planar.Demand
variable {X : Type} {x : X → Word} {I : X → Type}

private theorem sum_refined {ι : Type} [DecidableEq ι] {l : List ι}
    (hl : l.Nodup) (f : ι → Refined) :
    (l.map (fun i => (ofLex (f i)).1)).sum = (ofLex (∑ i ∈ l.toFinset, f i)).1 ∧
    (l.map (fun i => (ofLex (f i)).2)).sum = (ofLex (∑ i ∈ l.toFinset, f i)).2 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    have hh := ih hl
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hn)]
    simp only [List.map_cons,List.sum_cons,hh.1,hh.2]
    exact ⟨rfl,rfl⟩

theorem Domain.refSum [∀ i, Fintype (I i)] (e : Domain x I) {f : ∀ i, I i → Refined}
    (hf : Uniform x e.code (fun i j => refCode (f i j))) :
    Can x (fun i => refCode (∑ j, f i j)) := by
  classical
  have hd := hf.call (fun u : Entry e.rows => u.arg) Entry.val
    (Can.outer x e.code e.rows) (Can.item x e.code e.rows)
  unfold refCode at hd
  have ha := e.listed.wideSum (digit := fun i j => (ofLex (f i j)).1) hd.fst
  have hb := e.listed.wideSum (digit := fun i j => (ofLex (f i j)).2) hd.snd
  apply (ha.pair hb).congr
  intro i
  have he : (e.rows i).toFinset = Finset.univ := by ext a; simp [e.covers]
  have hs := sum_refined (e.nodup i) (f i)
  rw [he] at hs
  rw [hs.1,hs.2]
  rfl

theorem Decides.refBit {p : X → Prop} [∀ i, Decidable (p i)] {w : X → Refined}
    (h : Decides x p) (hw : Can x (fun i => refCode (w i))) :
    Can x (fun i => refCode (Demand.bit (p i) • w i)) := by
  apply (h.ite hw (Can.const _ (refCode 0))).congr
  intro i
  by_cases hp : p i <;> simp [Demand.bit,hp]

theorem Decides.chooseCode {p : X → Prop} [∀ i, Decidable (p i)]
    (h : Decides x p) (f : ∀ i, I i → Word) {a b : ∀ i, I i}
    (ha : Can x (fun i => f i (a i))) (hb : Can x (fun i => f i (b i))) :
    Can x (fun i => f i (if p i then a i else b i)) := by
  apply (h.ite ha hb).congr
  intro i
  by_cases hp : p i <;> simp [hp]

end Planar.Stack
end

-- Planar.TreeLocalAtom
section
/-!
# Computing a weighted local charge
-/

namespace Planar.Stack.Domain

open Planar.Sweep Planar.Sweep.Local Planar.Demand Finset
variable {X : Type} {x : X → Word} {V : X → Type} [∀ i, DecidableEq (V i)]
    (d : Domain x V) {S T D H K M : ∀ i, Finset (V i)} {v : ∀ i, V i}
    {w : X → Refined}

theorem mixedCharge (hd : Can x (fun i => d.subsetCode i (D i)))
    (hs : Can x (fun i => d.subsetCode i (S i))) (ht : Can x (fun i => d.subsetCode i (T i)))
    (hw : Can x (fun i => refCode (w i))) :
    Can x (fun i => refCode ((Atom.mixed (D i)).charge (S i) (T i) • w i)) :=
  (d.pays hd hs ht).refBit hw

theorem slotCharge (hh : Can x (fun i => d.subsetCode i (H i)))
    (hk : Can x (fun i => d.subsetCode i (K i)))
    (hs : Can x (fun i => d.subsetCode i (S i))) (ht : Can x (fun i => d.subsetCode i (T i)))
    (hw : Can x (fun i => refCode (w i))) :
    Can x (fun i => refCode ((Atom.slots (H i) (K i)).charge (S i) (T i) • w i)) := by
  have ha := (d.disjoint hh ht).neg.refBit hw
  have he := (d.eqSet hk d.emptySet).neg.congr
    (Q := fun i => (K i).Nonempty) (fun _ => nonempty_iff_ne_empty.symm)
  have hb := (he.and (d.subset hk hs)).refBit hw
  apply (ha.refSub hb).congr
  intro i
  rw [Atom.slots_charge,sub_zsmul]
  rfl

lemma replace_formula {α : Type} [DecidableEq α] (v : α) (M D : Finset α) :
    Local.replace v M D = (D \ M) ∪ (if Disjoint D M then ∅ else {v}) := by
  ext a
  rw [Local.replace,mem_image,mem_union]
  constructor
  · rintro ⟨y,hy,rfl⟩
    by_cases h : y ∈ M
    · have h' : ¬ Disjoint D M := not_disjoint_iff.mpr ⟨y,hy,h⟩
      exact .inr (by simp [h,h'])
    · exact .inl (by simp [h,hy])
  · rintro (ha | ha)
    · obtain ⟨hd,h⟩ := mem_sdiff.mp ha
      exact ⟨a,hd,if_neg h⟩
    · split at ha
      · simp at ha
      · rename_i h
        obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp h
        exact ⟨y,hy,(if_pos hy').trans (mem_singleton.mp ha).symm⟩

theorem replaced (hv : Can x (fun i => d.code i (v i)))
    (hm : Can x (fun i => d.subsetCode i (M i)))
    (hd : Can x (fun i => d.subsetCode i (D i))) :
    Can x (fun i => d.subsetCode i (Local.replace (v i) (M i) (D i))) := by
  simp only [replace_formula]
  exact d.union (d.diff hd hm) ((d.disjoint hd hm).chooseCode d.subsetCode
    d.emptySet (d.singleton hv))

end Planar.Stack.Domain
end

-- Planar.MachineSlitCharge
section
/-!
# One weighted charge at a slit

A skipped index contributes zero. Otherwise the encoded slot flag
distinguishes a mixed charge from a directed pair of slots.
-/

namespace Planar.Stack.Domain
open Planar.Sweep Planar.Sweep.Local Planar.Demand
open scoped Classical
variable {X : Type} {x : X → Word} {V : X → Type} [∀ i, DecidableEq (V i)]
    (v : Domain x V) {S T D : ∀ i, Finset (V i)}
    {s : ∀ i, Option (Finset (V i) × Finset (V i))} {t : X → Bool}
    {skip : X → Prop} [∀ i, Decidable (skip i)] {w : X → Refined}

theorem slitCharge (hd : Can x (fun i => v.subsetCode i (D i))) (he : Decides x skip)
    (ho : Can x (fun i => [(s i).isSome]))
    (hh : Can x (fun i => v.subsetCode i (((s i).getD (∅,∅)).1)))
    (hk : Can x (fun i => v.subsetCode i (((s i).getD (∅,∅)).2)))
    (hr : Can x (fun i => [t i]))
    (hs : Can x (fun i => v.subsetCode i (S i))) (ht : Can x (fun i => v.subsetCode i (T i)))
    (hw : Can x (fun i => refCode (w i))) :
    Can x (fun i => refCode
      ((slitAtom (D i) (decide (skip i)) (s i) (t i)).charge (S i) (T i) • w i)) := by
  have hf := v.slotCharge hh hk hs ht hw
  have hb := v.slotCharge hk hh hs ht hw
  have hm := v.mixedCharge hd hs ht hw
  have hr' := hr.decides (P := fun i => t i = true) (fun _ => Iff.rfl)
  have ho' := ho.decides (P := fun i => (s i).isSome = true) (fun _ => Iff.rfl)
  apply (he.ite (Can.const _ (refCode 0)) (ho'.ite (hr'.ite hf hb) hm)).congr
  intro i
  by_cases h : skip i
  · simp [slitAtom,h,Atom.slots_charge,Full.hit,bit]
  cases s i <;> cases t i <;> simp [h,slitAtom]

end Planar.Stack.Domain
end

-- Planar.TreeFlowJoin
section
/-!
# Supports of signed flows

Two vertices lie in one support component when a unit flow joining
them can be routed on the allowed edges. Rigidity of a circulation
forces its support to be connected. We then find common terminals for
the three families of edges in a fork.
-/

namespace Planar.Tree.Radial.Arcs

variable {E X : Type*} [Fintype E] {B : Arcs E X} {a b c f g : E → ℤ}
    {x y z : X}

/-- Support inclusion for signed functions. -/
def Within (f c : E → ℤ) := ∀ e, c e = 0 → f e = 0

def On (B : Arcs E X) (c : E → ℤ) (x : X) :=
  ∃ e, c e ≠ 0 ∧ (x = B.tail e ∨ x = B.head e)

def Joined (B : Arcs E X) (c : E → ℤ) (x y : X) :=
  ∃ f, B.Flow f x y ∧ Within f c

def OnePiece (B : Arcs E X) (c : E → ℤ) :=
  ∀ x y, B.On c x → B.On c y → B.Joined c x y

/-- All circulations on the given support are integer multiples. -/
def Rigid (B : Arcs E X) (c : E → ℤ) :=
  ∀ f, B.Closed f → Within f c → ∃ k : ℤ, ∀ e, f e = k * c e

lemma pair_add (a b c : E → ℤ) : pair (a + b) c = pair a c + pair b c := by
  simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma pair_sub (a b c : E → ℤ) : pair (a - b) c = pair a c - pair b c := by
  simp only [pair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma pair_neg (a b : E → ℤ) : pair (-a) b = -pair a b := by
  simp only [pair, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma pair_scale (a b : E → ℤ) (k : ℤ) :
    pair (fun e => k * a e) b = k * pair a b := by
  simp only [pair, mul_assoc, Finset.mul_sum]

lemma Flow.sub_closed (hf : B.Flow f x y) (hg : B.Flow g x y) : B.Closed (f - g) := by
  intro p
  rw [pair_sub, hf, hg, sub_self]

lemma Joined.refl (B : Arcs E X) (c : E → ℤ) (x : X) : B.Joined c x x :=
  ⟨0, by simp [Flow, pair], fun _ _ => rfl⟩

lemma Joined.symm (h : B.Joined c x y) : B.Joined c y x := by
  obtain ⟨f,hf,hs⟩ := h
  exact ⟨-f, fun p => by rw [pair_neg, hf, neg_sub], fun e he => by simp [hs e he]⟩

lemma Joined.trans (h : B.Joined c x y) (h' : B.Joined c y z) : B.Joined c x z := by
  obtain ⟨f,hf,hs⟩ := h
  obtain ⟨g,hg,ht⟩ := h'
  exact ⟨f + g, fun p => by rw [pair_add, hf, hg]; omega,
    fun e he => by simp [hs e he, ht e he]⟩

lemma Joined.edge (B : Arcs E X) {e : E} (he : c e ≠ 0) :
    B.Joined c (B.tail e) (B.head e) := by
  classical
  refine ⟨unit (e,true), fun p => ?_, fun i hi => ?_⟩
  · rw [pair_unit]
    rfl
  · have hn : i ≠ e := by rintro rfl; contradiction
    simp [unit, hn]

lemma Closed.weight (hc : B.Closed c) {p : X → ℤ}
    (hp : ∀ e, c e ≠ 0 → p (B.tail e) = p (B.head e)) :
    B.Closed (fun e => p (B.tail e) * c e) := by
  intro q
  rw [← hc (p * q)]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : c e = 0
  · simp [he]
  · simp only [gradient, Pi.mul_apply, hp e he, ← mul_sub]
    rw [mul_comm (p _), mul_assoc]

lemma Rigid.connected (h : B.Rigid c) (hc : B.Closed c) : B.OnePiece c := by
  classical
  intro x y hx hy
  let p (z : X) : ℤ := if B.Joined c x z then 1 else 0
  have hp (e : E) (he : c e ≠ 0) : p (B.tail e) = p (B.head e) := by
    have hh := Joined.edge B he
    have hj : B.Joined c x (B.tail e) ↔ B.Joined c x (B.head e) :=
      ⟨fun h => h.trans hh, fun h => h.trans hh.symm⟩
    simp [p, hj]
  obtain ⟨k,hk⟩ := h _ (hc.weight hp) (fun e he => by simp [he])
  have heq (z : X) (hz : B.On c z) : p z = k := by
    obtain ⟨e,he,rfl|rfl⟩ := hz
    · exact mul_right_cancel₀ he (hk e)
    · exact (hp e he).symm.trans (mul_right_cancel₀ he (hk e))
  have hh := (heq y hy).trans (heq x hx).symm
  simpa [p, Joined.refl] using hh

/-- If the imbalance of a nonclosed flow is also realized on a second
support, then some component of the first meets the second in two
different vertices. -/
lemma two_points (hn : ¬B.Closed a) (he : ∀ p, pair a (B.gradient p) =
    pair b (B.gradient p)) (hb : Within b c) :
    ∃ x y, x ≠ y ∧ B.On c x ∧ B.On c y ∧ B.Joined a x y := by
  classical
  by_contra ht
  apply hn
  intro p
  let group (x : X) := {y : X | B.On c y ∧ B.Joined a x y}
  let choose (S : Set X) := if h : S.Nonempty then p h.choose else 0
  let q (x : X) := choose (group x)
  have hc (x : X) (hx : B.On c x) : q x = p x := by
    have hs : (group x).Nonempty := ⟨x, hx, Joined.refl ..⟩
    have hh := hs.choose_spec
    have hxe : x = hs.choose := by_contra (fun he => ht ⟨x, _, he, hx, hh.1, hh.2⟩)
    simp only [q, choose, dif_pos hs]
    exact congrArg p hxe.symm
  have ha (e : E) (he : a e ≠ 0) : B.gradient q e = 0 := by
    have hh := Joined.edge B he
    apply sub_eq_zero.mpr
    apply congrArg choose
    exact Set.ext (fun y => and_congr_right (fun _ =>
      ⟨fun h => hh.symm.trans h, fun h => hh.trans h⟩))
  have hpq : pair b (B.gradient p) = pair b (B.gradient q) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hz : c e = 0
    · simp [hb e hz]
    · rw [gradient, gradient, hc _ ⟨e,hz,.inl rfl⟩, hc _ ⟨e,hz,.inr rfl⟩]
  rw [he p, hpq, ← he q]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases hz : a e = 0
  · rw [hz, zero_mul]
  · rw [ha e hz, mul_zero]

lemma flow_of_multiple (hf : B.Flow f x y) (hne : x ≠ y)
    (hm : ∃ k : ℤ, ∀ e, f e = k * a e) :
    B.Flow a x y ∨ B.Flow a y x := by
  classical
  obtain ⟨k,hk⟩ := hm
  have he (p : X → ℤ) : k * pair a (B.gradient p) = p x - p y := by
    rw [← pair_scale, ← funext hk]
    exact hf p
  have hd : k ∣ (1 : ℤ) := by
    let p : X → ℤ := fun z => if z = x then 1 else 0
    exact ⟨pair a (B.gradient p), by rw [he]; simp [p, hne.symm]⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with h | h
  · left
    intro p
    simpa [h] using he p
  · right
    intro p
    have hh := he p
    rw [h, neg_one_mul] at hh
    omega

/-- Rigidity on one side of a union and connectedness of the other
side force the first flow to have unit imbalance at exactly two points. -/
theorem terminals (hn : ¬B.Closed a) (he : ∀ p, pair a (B.gradient p) =
    pair b (B.gradient p)) (hb : Within b c) (hc : B.OnePiece c)
    (hd : ∀ e, a e ≠ 0 → c e = 0)
    (hr : ∀ t, B.Closed t → (∀ e, a e = 0 → c e = 0 → t e = 0) →
      ∃ k : ℤ, ∀ e, a e ≠ 0 → t e = k * a e) :
    ∃ x y, x ≠ y ∧ B.Flow a x y := by
  obtain ⟨x,y,hne,hx,hy,f,hf,hs⟩ := two_points hn he hb
  obtain ⟨g,hg,ht⟩ := hc x y hx hy
  obtain ⟨k,hk⟩ := hr _ (hf.sub_closed hg) (fun e ha hc => by simp [hs e ha,ht e hc])
  have hm : ∀ e, f e = k * a e := by
    intro e
    by_cases hz : a e = 0
    · simp [hs e hz, hz]
    · simpa only [Pi.sub_apply, ht e (hd e hz), sub_zero] using hk e hz
  rcases flow_of_multiple hf hne ⟨k,hm⟩ with h | h
  · exact ⟨x,y,hne,h⟩
  · exact ⟨y,x,hne.symm,h⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.TreeFlowTriple
section
/-!
# Three interfaces with common terminals

On a partition into three touching connected regions, a closed flow
supported on mixed edges is a combination of the three interfaces.
The three coefficients add to zero. This condition alone forces each
interface to be an acyclic unit flow, with the same two terminals.
-/

namespace Planar.Tree.Radial.Arcs

variable {E X : Type*} [Fintype E] {B : Arcs E X} {a b c f : E → ℤ}

def Forest (B : Arcs E X) (a : E → ℤ) :=
  ∀ f, B.Closed f → Within f a → ∀ e, f e = 0

def Separate (a b c : E → ℤ) :=
  ∀ e, (b e = 0 ∧ c e = 0) ∨ (c e = 0 ∧ a e = 0) ∨ (a e = 0 ∧ b e = 0)

structure Triple (B : Arcs E X) (a b c : E → ℤ) : Prop where
  separate : Separate a b c
  hits : (∃ i, a i ≠ 0) ∧ (∃ j, b j ≠ 0) ∧ (∃ l, c l ≠ 0)
  divergence : ∀ p, pair a (B.gradient p) = pair b (B.gradient p) ∧
    pair b (B.gradient p) = pair c (B.gradient p)
  span : ∀ f, B.Closed f → (∀ e, a e = 0 → b e = 0 → c e = 0 → f e = 0) →
    ∃ r s t : ℤ, r + s + t = 0 ∧ ∀ e, f e = r * a e + s * b e + t * c e

omit [Fintype E] in
lemma Separate.rotate (h : Separate a b c) : Separate b c a := by
  intro e
  have hh := h e
  tauto

omit [Fintype E] in
lemma Separate.left (h : Separate a b c) {e : E} (he : a e ≠ 0) :
    b e = 0 ∧ c e = 0 := by
  have hh := h e
  tauto

namespace Triple

variable (h : B.Triple a b c)
include h

lemma rotate : B.Triple b c a := by
  refine ⟨h.separate.rotate, ⟨h.hits.2.1,h.hits.2.2,h.hits.1⟩, ?_, ?_⟩
  · intro p
    have hh := h.divergence p
    exact ⟨hh.2,(hh.1.trans hh.2).symm⟩
  · intro f hf hs
    obtain ⟨r,s,t,hz,he⟩ := h.span f hf (fun e ha hb hc => hs e hb hc ha)
    exact ⟨s,t,r,by omega,fun e => by rw [he]; omega⟩

lemma forest : B.Forest a := by
  intro f hf hs
  obtain ⟨r,s,t,hz,he⟩ := h.span f hf (fun e ha _ _ => hs e ha)
  obtain ⟨j,hj⟩ := h.hits.2.1
  obtain ⟨l,hl⟩ := h.hits.2.2
  obtain ⟨jc,ja⟩ := h.separate.rotate.left hj
  obtain ⟨la,lb⟩ := h.separate.rotate.rotate.left hl
  have sj : s * b j = 0 := by
    simpa [ja,jc,hs j ja] using (he j).symm
  have tl : t * c l = 0 := by
    simpa [la,lb,hs l la] using (he l).symm
  have sz := (mul_eq_zero.mp sj).resolve_right hj
  have tz := (mul_eq_zero.mp tl).resolve_right hl
  have rz : r = 0 := by omega
  intro e
  simp [he,sz,tz,rz]

lemma open_left : ¬B.Closed a := by
  intro hc
  obtain ⟨e,he⟩ := h.hits.1
  exact he (h.forest a hc (fun _ => id) e)

lemma no_overlap {e : E} (he : a e ≠ 0) : (b - c) e = 0 := by
  obtain ⟨hb,hc⟩ := h.separate.left he
  simp [hb,hc]

lemma zero_pair {e : E} (he : (b - c) e = 0) : b e = 0 ∧ c e = 0 := by
  have hs := h.separate e
  rw [Pi.sub_apply] at he
  omega

lemma rigid_right : B.Rigid (b - c) := by
  intro f hf hs
  obtain ⟨r,s,t,hz,he⟩ := h.span f hf (fun e _ hb hc => hs e (by simp [hb,hc]))
  obtain ⟨i,hi⟩ := h.hits.1
  obtain ⟨ib,ic⟩ := h.separate.left hi
  have ri : r * a i = 0 := by
    simpa [ib,ic,hs i (h.no_overlap hi)] using (he i).symm
  have rz := (mul_eq_zero.mp ri).resolve_right hi
  have tz : t = -s := by omega
  exact ⟨s,fun e => by simp [he,rz,tz,mul_add,sub_eq_add_neg]⟩

lemma one_piece : B.OnePiece (b - c) := by
  apply h.rigid_right.connected
  intro p
  rw [pair_sub, (h.divergence p).2, sub_self]

lemma split : ∃ x y, x ≠ y ∧ B.Flow a x y := by
  refine terminals h.open_left (b := b) (fun p => (h.divergence p).1)
    (fun e he => (h.zero_pair he).1) h.one_piece (fun _ => h.no_overlap) ?_
  intro f hf hs
  obtain ⟨r,s,t,_,he⟩ := h.span f hf (fun e ha hb hc => hs e ha (by simp [hb,hc]))
  refine ⟨r, fun e ha => ?_⟩
  obtain ⟨hb,hc⟩ := h.separate.left ha
  simp [he,hb,hc]

theorem flows : ∃ x y, x ≠ y ∧ B.Flow a x y ∧ B.Flow b x y ∧ B.Flow c x y := by
  obtain ⟨x,y,hne,ha⟩ := h.split
  refine ⟨x,y,hne,ha,fun p => ?_,fun p => ?_⟩
  · rw [← (h.divergence p).1,ha]
  · rw [← (h.divergence p).2,← (h.divergence p).1,ha]

end Triple
end Planar.Tree.Radial.Arcs
end

-- Planar.TreeStroke
section
/-!
# A parity table for one arm of a fork

Each row records length, endpoints and one parity bit per specified
site. The table stores no walks. A retained row admits a supported
unit flow of no greater size. Conversely, an acyclic unit flow supplies
a row at its precise size.
-/

namespace Planar.Tree.Radial.Stroke

open Arcs

variable {E α ρ : Type*} [Fintype E] [DecidableEq α] {B : Arcs E ρ}
    {U S : Finset α} {w : α → E → ℤ} {permit : E → Bool}
    {c : E → ℤ} {x y : ρ} {k : ℕ}

def Allows (permit : E → Bool) (c : E → ℤ) := ∀ e, c e ≠ 0 → permit e = true

def signature (U : Finset α) (w : α → E → ℤ) (c : E → ℤ) :=
  U.filter (fun i => pair c (w i) % 2 = 1)

def shift (U : Finset α) (w : α → E → ℤ) (d : E × Bool) (S : Finset α) :=
  U.filter (fun i => (bit S i + cost (w i) d) % 2 = 1)

lemma bit_signature {i : α} (hi : i ∈ U) :
    bit (signature U w c) i = pair c (w i) % 2 := by
  simp only [bit, signature, Finset.mem_filter, hi, true_and]
  split <;> omega

omit [DecidableEq α] in
@[simp] lemma signature_zero (U : Finset α) (w : α → E → ℤ) :
    signature U w 0 = ∅ := by simp [signature, pair]

lemma shift_signature [DecidableEq E] (U : Finset α) (w : α → E → ℤ)
    (d : E × Bool) (c : E → ℤ) :
    shift U w d (signature U w c) = signature U w (c + unit d) := by
  ext i
  by_cases hi : i ∈ U
  · rw [shift, Finset.mem_filter, bit_signature hi, signature, Finset.mem_filter,
      pair_add_unit]
    exact and_congr_right (fun _ => by omega)
  · exact iff_of_false (fun h => hi (Finset.mem_filter.mp h).1)
      (fun h => hi (Finset.mem_filter.mp h).1)

abbrev State (ρ α : Type*) := ρ × ρ × Finset α

variable [Fintype ρ] [DecidableEq ρ]

def layer (B : Arcs E ρ) (U : Finset α) (w : α → E → ℤ)
    (permit : E → Bool) : ℕ → Finset (State ρ α)
  | 0 => Finset.univ.image (fun x => (x,x,∅))
  | k+1 =>
    (layer B U w permit k).biUnion fun t =>
      (Finset.univ.filter fun d => B.tgt d = t.1 ∧ permit d.1 = true).image
        (fun d => (B.src d, t.2.1, shift U w d t.2.2))

lemma cons_layer {d : E × Bool} (hd : permit d.1 = true)
    (ht : (B.tgt d,y,S) ∈ layer B U w permit k) :
    (B.src d,y,shift U w d S) ∈ layer B U w permit (k+1) :=
  Finset.mem_biUnion.mpr ⟨_,ht,Finset.mem_image.mpr
    ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hd⟩,rfl⟩⟩

lemma layer_sound (hs : (x,y,S) ∈ layer B U w permit k) :
    ∃ c, B.Flow c x y ∧ Allows permit c ∧ size c ≤ k ∧ signature U w c = S := by
  classical
  induction k generalizing x y S with
  | zero =>
    obtain ⟨a,_,he⟩ := Finset.mem_image.mp hs
    cases he
    exact ⟨0, by simp [Flow, pair], by simp [Allows], by simp [size], signature_zero _ _⟩
  | succ k ih =>
    obtain ⟨⟨a,b,t⟩, ht, hm⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hm
    obtain ⟨_,hda,hp⟩ := Finset.mem_filter.mp hd
    dsimp only at hda he
    subst a
    cases he
    obtain ⟨c,hf,ha,hk,rfl⟩ := ih ht
    refine ⟨c + unit d, hf.add_unit, ?_,
      (size_add_unit_le d c).trans (Nat.add_le_add_right hk _), (shift_signature ..).symm⟩
    intro e hh
    by_cases h : e = d.1
    · exact h.symm ▸ hp
    · exact ha e (by simpa [unit,h] using hh)

lemma layer_complete (hf : B.Flow c x y) (ha : Allows permit c) (ht : B.Forest c)
    (U : Finset α) (w : α → E → ℤ) :
    (x,y,signature U w c) ∈ layer B U w permit (size c) := by
  classical
  induction hn : size c using Nat.strong_induction_on generalizing c x with
  | h n ih =>
    by_cases h : x = y
    · subst x
      have hz : c = 0 := funext (ht c hf.closed (fun _ => id))
      subst c
      simp only [size, Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero] at hn
      subst n
      simp [layer]
    obtain ⟨d,rfl,hd⟩ := hf.advance h
    have hc : c d.1 ≠ 0 := by
      intro he
      simp [cost, he] at hd
    have hw : Within (c - unit d) c := by
      intro e he
      have hne : e ≠ d.1 := by rintro rfl; contradiction
      simp [unit, he, hne]
    have hs := size_sub_unit hd
    have ha' : Allows permit (c - unit d) := fun e he => ha e (mt (hw e) he)
    have ht' : B.Forest (c - unit d) :=
      fun f hh hsub => ht f hh (fun e he => hsub e (hw e he))
    have hh := cons_layer (ha _ hc) (ih _ (by omega) hf.sub_unit ha' ht' rfl)
    rw [shift_signature, sub_add_cancel] at hh
    rwa [← hn, hs]

abbrev Record (ρ α : Type*) := ℕ × State ρ α

def table (B : Arcs E ρ) (U : Finset α) (w : α → E → ℤ)
    (permit : E → Bool) (bound : ℕ) : Finset (Record ρ α) :=
  (Finset.range (bound + 1)).biUnion fun i => (layer B U w permit i).image (Prod.mk i)

variable {bound : ℕ}

lemma mem_table :
    (k,x,y,S) ∈ table B U w permit bound ↔
      k ≤ bound ∧ (x,y,S) ∈ layer B U w permit k := by
  simp [table, Nat.lt_succ_iff]

lemma card_table (B : Arcs E ρ) (U : Finset α) (w : α → E → ℤ)
    (permit : E → Bool) (bound : ℕ) :
    (table B U w permit bound).card ≤
      (bound + 1) * (Fintype.card ρ * (Fintype.card ρ * 2 ^ U.card)) := by
  have hs : table B U w permit bound ⊆
      Finset.range (bound + 1) ×ˢ ((Finset.univ : Finset ρ) ×ˢ
        ((Finset.univ : Finset ρ) ×ˢ U.powerset)) := by
    rintro ⟨k,x,y,S⟩ ht
    obtain ⟨hk,hl⟩ := mem_table.mp ht
    obtain ⟨c,_,_,_,rfl⟩ := layer_sound hl
    simp [Nat.lt_succ_iff, hk, signature, Finset.filter_subset]
  simpa only [Finset.card_product, Finset.card_range, Finset.card_univ,
    Finset.card_powerset] using Finset.card_le_card hs

end Planar.Tree.Radial.Stroke
end

-- Planar.TreeForkInterface
section
/-!
# Interfaces of three site regions

The three signed functions record the contacts with the exterior, and
the common boundary between the two inside regions. A whole binary
boundary is the difference of two of the signed functions.
-/

namespace Planar.Tree.Radial

open SimpleGraph

variable {V E α ρ : Type*} {A : Arcs E α} {B : Arcs E ρ}
    {X Y Z : Finset α} {a b c : E → ℤ}

namespace Arcs

lemma Separate.size_sub [Fintype E] (h : Separate a b c) :
    size (a - b) = size a + size b := by
  rw [size, size, size, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hs := h e
  rw [Pi.sub_apply]
  omega

variable [DecidableEq α]

def leftFlow (A : Arcs E α) (X Y : Finset α) (e : E) : ℤ :=
  if A.cut Y e = 0 then A.cut X e else 0

def rightFlow (A : Arcs E α) (X Y : Finset α) (e : E) : ℤ :=
  if A.cut X e = 0 then -(A.cut Y e) else 0

def middleFlow (A : Arcs E α) (X Y : Finset α) (e : E) : ℤ :=
  if A.cut Y e = 0 then 0 else -(A.cut X e)

lemma separate (A : Arcs E α) (X Y : Finset α) :
    Separate (A.leftFlow X Y) (A.rightFlow X Y) (A.middleFlow X Y) := by
  intro e
  by_cases hx : A.cut X e = 0 <;> by_cases hy : A.cut Y e = 0 <;>
    simp [leftFlow, rightFlow, middleFlow, hx, hy]

lemma cut_zero_iff (A : Arcs E α) (X : Finset α) (e : E) :
    A.cut X e = 0 ↔ (A.tail e ∈ X ↔ A.head e ∈ X) := by
  by_cases ht : A.tail e ∈ X <;> by_cases hh : A.head e ∈ X <;>
    simp [cut, gradient, bit, ht, hh]

lemma cut_union (A : Arcs E α) (hd : Disjoint X Y) :
    A.cut (X ∪ Y) = A.cut X + A.cut Y := by
  have he (v : α) : bit (X ∪ Y) v = bit X v + bit Y v := by
    by_cases h : v ∈ X
    · simp [bit,h,Finset.disjoint_left.mp hd h]
    · simp [bit,h]
  funext e
  simp only [cut, gradient, Pi.add_apply, he]
  omega

lemma left_sub_middle (A : Arcs E α) (X Y : Finset α) :
    A.leftFlow X Y - A.middleFlow X Y = A.cut X := by
  funext e
  by_cases h : A.cut Y e = 0 <;> simp [leftFlow, middleFlow, h]

lemma right_sub_middle (A : Arcs E α) (hd : Disjoint X Y) :
    A.rightFlow X Y - A.middleFlow X Y = -(A.cut Y) := by
  funext e
  by_cases hx : A.cut X e = 0
  · simp [rightFlow, middleFlow, hx]
  by_cases hy : A.cut Y e = 0
  · simp [rightFlow, middleFlow, hx, hy]
  have hu : A.cut (X ∪ Y) e = 0 := by
    rw [cut_zero_iff]
    simp only [cut_zero_iff] at hx hy
    have ht := (fun h : A.tail e ∈ X => Finset.disjoint_left.mp hd h)
    have hh := (fun h : A.head e ∈ X => Finset.disjoint_left.mp hd h)
    simp only [Finset.mem_union]
    tauto
  rw [A.cut_union hd, Pi.add_apply] at hu
  simp only [Pi.sub_apply, rightFlow, middleFlow, hx, hy, ↓reduceIte, Pi.neg_apply]
  omega

lemma left_sub_right (A : Arcs E α) (hd : Disjoint X Y) :
    A.leftFlow X Y - A.rightFlow X Y = A.cut (X ∪ Y) := by
  rw [A.cut_union hd, ← A.left_sub_middle X Y, ← neg_neg (A.cut Y),
    ← A.right_sub_middle hd]
  rw [← sub_eq_add_neg, sub_sub_sub_cancel_right]

lemma size_pairs [Fintype E] (A : Arcs E α) (hd : Disjoint X Y) :
    size (A.leftFlow X Y) + size (A.middleFlow X Y) = size (A.cut X) ∧
    size (A.rightFlow X Y) + size (A.middleFlow X Y) = size (A.cut Y) ∧
    size (A.leftFlow X Y) + size (A.rightFlow X Y) = size (A.cut (X ∪ Y)) := by
  have hs := A.separate X Y
  have h₁ := hs.rotate.rotate.size_sub
  have h₂ := hs.rotate.size_sub
  have h₃ := hs.size_sub
  have hn (f : E → ℤ) : size (-f) = size f := by simp [size]
  rw [← neg_sub, left_sub_middle, hn, add_comm] at h₁
  rw [right_sub_middle A hd, hn] at h₂
  rw [left_sub_right A hd] at h₃
  exact ⟨h₁.symm,h₂.symm,h₃.symm⟩

def mixed [Fintype E] (A : Arcs E α) (X Y Z : Finset α) : ℕ :=
  ∑ e, if A.cut X e ≠ 0 ∨ A.cut Y e ≠ 0 ∨ A.cut Z e ≠ 0 then 1 else 0

def inside (A : Arcs E α) (U : Finset α) (e : E) :=
  A.tail e ∈ U ∧ A.head e ∈ U

end Arcs

open Arcs

variable [Fintype V] [DecidableEq V] [Fintype E] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}

structure Contacts (M : Medial I) (A : Arcs E α) : Prop where
  adjacency : ∀ x y, M.graph.Adj x y ↔
    ∃ e, (A.tail e = x ∧ A.head e = y) ∨ (A.tail e = y ∧ A.head e = x)
  order : ∀ X, size (A.cut X) = 2 * M.order X
  stars : ∀ X Y Z, 2 * (I.boundary X ∪ I.boundary Y ∪ I.boundary Z).card ≤ A.mixed X Y Z

namespace Contacts

variable (h : Contacts M A)
include h

lemma constant {T : Type*} (p : α → T) (hc : (M.graph.induce (X : Set α)).Connected)
    (hp : ∀ e, A.inside X e → p (A.tail e) = p (A.head e)) :
    ∀ x ∈ X, ∀ y ∈ X, p x = p y := by
  intro x hx y hy
  let f (z : (X : Set α)) : Prop := p z = p y
  refine (Demand.reach_iff f ?_ (hc.preconnected ⟨x,hx⟩ ⟨y,hy⟩)).mpr rfl
  rintro ⟨u,hu⟩ ⟨v,hv⟩ huv
  obtain ⟨e, he⟩ := (h.adjacency u v).mp (induce_adj.mp huv)
  change p u = p y ↔ p v = p y
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [hp e ⟨hu,hv⟩]
  · rw [hp e ⟨hv,hu⟩]

lemma touch (ht : M.Touch X Y) :
    ∃ e, (A.tail e ∈ X ∧ A.head e ∈ Y) ∨ (A.tail e ∈ Y ∧ A.head e ∈ X) := by
  obtain ⟨x,hx,y,hy,he⟩ := ht
  obtain ⟨e,he⟩ := (h.adjacency x y).mp he
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨e,.inl ⟨hx,hy⟩⟩
  · exact ⟨e,.inr ⟨hy,hx⟩⟩

end Contacts
end Planar.Tree.Radial
end

-- Planar.TreeStrokePins
section
/-!
# Prescriptions on connected pins

One reference path per pin gives its parity equation. For each of the
two walks in this equation, forbid all ordinary edges internal to the
pin. The potential at its sample then propagates to every site of the
pin. The same test applies to all three forms.
-/

namespace Planar.Tree.Radial.Stroke

open Arcs SimpleGraph

variable {V E α ρ : Type*} [Fintype E] [DecidableEq α] {A : Arcs E α} {B : Arcs E ρ}
    {L : List E} {root : α} {P Q T : List (Finset α)} {s : Finset α → α}
    {w : α → E → ℤ} {S : Finset α} {a b c : E → ℤ} {p q : α → ℤ} {r t : ℤ}

def avoid (A : Arcs E α) (P : List (Finset α)) (e : E) : Bool :=
  P.all fun U => decide (A.tail e ∉ U ∨ A.head e ∉ U)

def both (A : Arcs E α) (P Q : List (Finset α)) (e : E) : Bool :=
  avoid A P e && avoid A Q e

omit [Fintype E] in
lemma allows_both :
    Allows (both A P Q) a ↔ Allows (avoid A P) a ∧ Allows (avoid A Q) a := by
  simp only [Allows, both, Bool.and_eq_true]
  exact ⟨fun h => ⟨fun e he => (h e he).1,fun e he => (h e he).2⟩,
    fun ⟨hp,hq⟩ e he => ⟨hp e he,hq e he⟩⟩

omit [Fintype E] in
lemma allows_avoid :
    Allows (avoid A P) a ↔ ∀ U ∈ P, ∀ e, A.inside U e → a e = 0 := by
  simp only [Allows, avoid, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h U hu e he
    by_contra hn
    exact (h e hn U hu).elim (fun h => h he.1) (fun h => h he.2)
  · intro h e he U hu
    by_cases ht : A.tail e ∈ U
    · exact .inr (fun hh => he (h U hu e ⟨ht,hh⟩))
    · exact .inl ht

def samples (s : Finset α → α) (P Q T : List (Finset α)) : Finset α :=
  ((P ++ Q ++ T).map s).toFinset

omit [Fintype E] in
lemma card_samples (s : Finset α → α) (P Q T : List (Finset α)) :
    (samples s P Q T).card ≤ P.length + Q.length + T.length := by
  unfold samples
  exact (List.toFinset_card_le _).trans (by simp [Nat.add_assoc])

def equation (s : Finset α → α) (P : List (Finset α)) (S T : Finset α)
    (r t : ℤ) : Bool :=
  P.all (fun U => decide ((bit S (s U) - bit T (s U) + r) % 2 = t))

def Ground (A : Arcs E α) (w : α → E → ℤ) (root : α) : Prop :=
  ∀ i p, pair (A.gradient p) (w i) = p i - p root

def paths [Fintype α] [DecidableEq E] (A : Arcs E α) (L : List E) (root : α) :
    α → E → ℤ :=
  A.route L root (Fintype.card α)

lemma paths_ground [Fintype α] [DecidableEq E] (h : A.Connected) (he : ∀ e, e ∈ L) :
    Ground A (paths A L root) root := by
  intro i p
  have hh := (route_spec he (h.full root i)).1 p
  simpa only [paths, pair, mul_comm] using hh

lemma Ground.equation (hw : Ground A w root) (hp : A.gradient p = a - b)
    (hr : p root = r) (hs : ∀ U ∈ P, s U ∈ S) :
    equation s P (signature S w a) (signature S w b) r t = true ↔
      ∀ U ∈ P, p (s U) % 2 = t := by
  rw [Stroke.equation, List.all_eq_true]
  simp only [decide_eq_true_eq]
  refine forall_congr' (fun U => forall_congr' (fun hu => ?_))
  rw [bit_signature (hs U hu), bit_signature (hs U hu)]
  have he := hw (s U) p
  rw [hp, pair_sub, hr] at he
  omega

variable [Fintype V] [DecidableEq V] [Fintype α] {G : SimpleGraph V}
    {I : Incidence G α} {M : Medial I}

structure Pins (M : Medial I) (s : Finset α → α) (P : List (Finset α)) : Prop where
  connected : ∀ U ∈ P, (M.graph.induce (U : Set α)).Connected
  sample : ∀ U ∈ P, s U ∈ U

lemma Pins.propagate (h : Pins M s P) (hc : Contacts M A) (ha : Allows (avoid A P) a)
    (hb : Allows (avoid A P) b) (hp : A.gradient p = a - b)
    (hs : ∀ U ∈ P, p (s U) % 2 = t) :
    ∀ x ∈ Medial.joinMasks P, p x % 2 = t := by
  intro x hx
  obtain ⟨U,hu,hx⟩ := Medial.mem_joinMasks.mp hx
  have he (e) (hi : A.inside U e) : p (A.tail e) = p (A.head e) := by
    have hh := congrFun hp e
    simpa [gradient, allows_avoid.mp ha U hu e hi, allows_avoid.mp hb U hu e hi,
      sub_eq_zero] using hh
  rw [hc.constant p (h.connected _ hu) he x hx _ (h.sample _ hu)]
  exact hs U hu

omit [Fintype E] [DecidableEq V] in
lemma Pins.sample_mem (h : Pins M s P) (U) (hu : U ∈ P) : s U ∈ Medial.joinMasks P :=
  Medial.mem_joinMasks.mpr ⟨U,hu,h.sample U hu⟩

omit [Fintype E] [DecidableEq V] in
lemma Pins.sample_values (h : Pins M s P) (hp : ∀ x ∈ Medial.joinMasks P, p x % 2 = t) :
    ∀ U ∈ P, p (s U) % 2 = t :=
  fun U hu => hp _ (h.sample_mem U hu)

omit [Fintype E] [Fintype α] in
lemma avoid_of_constant (hp : A.gradient p = a - b) (hd : Separate a b c)
    (ht : ∀ x ∈ Medial.joinMasks P, p x = t) :
    Allows (avoid A P) a ∧ Allows (avoid A P) b := by
  have he (U) (hu : U ∈ P) (e) (hi : A.inside U e) : a e = 0 ∧ b e = 0 := by
    have hh := congrFun hp e
    rw [gradient, ht _ (Medial.mem_joinMasks.mpr ⟨U,hu,hi.1⟩),
      ht _ (Medial.mem_joinMasks.mpr ⟨U,hu,hi.2⟩), Pi.sub_apply] at hh
    have hs := hd e
    omega
  exact ⟨allows_avoid.mpr (fun U hu e hi => (he U hu e hi).1),
    allows_avoid.mpr (fun U hu e hi => (he U hu e hi).2)⟩

end Planar.Tree.Radial.Stroke
end

-- Planar.TreeReferencePaths
section
/-!
# Computing a system of reference paths

Each site is connected to the same root by a path of length at most
the number of sites. We use its signed coefficients both for balance
and for testing the parity prescriptions in the fork rule.
-/

namespace Planar.Stack.ArcAccess

open Tree.Radial

variable {X : Type} {x : X → Word} {E V : X → Type}
    {B : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {a b : ∀ i, V i}

theorem trivialLabels (e : Domain x E) :
    LabelTest e (Domain.unit x) (fun _ _ _ _ => True) :=
  fun _ _ _ _ _ _ _ _ => Decides.const _ True

variable [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (E i)] [∀ i, Fintype (E i)]

theorem route (h : ArcAccess e v B) (hc : ∀ i, (B i).Connected)
    (ha : Can x (fun i => v.code i (a i))) (hb : Can x (fun i => v.code i (b i))) :
    Produces x (fun i => pack (e.directions.code i))
      (fun i l => (B i).Flow (Arcs.traceFlow l) (b i) (a i)) := by
  let d := Domain.fin (v.count.plus 1)
  let p := fun i (k : Fin (Fintype.card (V i)+1)) =>
    (B i).Route (fun _ _ _ => True) (a i,()) (b i,()) k
  have ht : Decides d.bind (fun t => p t.1 t.2) := by
    let T := Σ i, Fin (Fintype.card (V i)+1)
    let arg := fun t : T => t.1
    refine (h.pull arg d.outer).decide (u := Domain.unit d.bind)
      (r := fun _ _ _ _ => True) (trivialLabels (e.pull arg d.outer))
      (a := fun t : T => (a t.1,())) (b := fun t : T => (b t.1,())) (k := fun t : T => t.2.val)
      ?_ ?_ d.var
    · exact (d.lift ha).pair (Can.const _ [])
    · exact (d.lift hb).pair (Can.const _ [])
  obtain ⟨k,hk,hw⟩ := d.pick p ht (fun i => (hc i).route_exists (a i) (b i))
  have hz := h.extract (u := Domain.unit x) (r := fun _ _ _ _ => True) (trivialLabels e)
    (a := fun i => (a i,())) (b := fun i => (b i,())) (k := fun i => (k i).val)
    (ha.pair (Can.const _ [])) (hb.pair (Can.const _ [])) hw hk
  exact hz.mono (fun _ _ ht => Arcs.flow_of_trace ht.2)

theorem references (h : ArcAccess e v B) (hc : ∀ i, (B i).Connected)
    (ha : Can x (fun i => v.code i (a i))) :
    ∃ w : ∀ i, V i → E i → ℤ, Uniform₂ x v.code e.code (fun i b d => zcode (w i b d)) ∧
      ∀ i, Stroke.Ground (B i) (w i) (a i) := by
  have hh : ∃ L : ∀ i, V i → List (E i × Bool),
      Uniform x v.code (fun i b => pack (e.directions.code i) (L i b)) ∧
      ∀ i b, (B i).Flow (Arcs.traceFlow (L i b)) b (a i) := by
    apply Uniform.build v.code (fun i => pack (e.directions.code i))
      (fun i b l => (B i).Flow (Arcs.traceFlow l) b (a i))
    intro Y y arg b hx hb
    exact (h.pull arg hx).route (a := fun j => a (arg j)) (b := b)
      (fun j => hc (arg j)) (hx.trans (ha.reindex arg)) hb
  obtain ⟨L,hl,hf⟩ := hh
  refine ⟨fun i b => Arcs.traceFlow (L i b),?_,?_⟩
  · apply Uniform₂.of_call
    intro Y y arg b d hx hb hd
    exact Domain.traceValue (e := e.pull arg hx) (l := fun j => L (arg j) (b j))
      (z := d) (hl.call arg b hx hb) hd
  · intro i b p
    have := hf i b p
    simpa only [Arcs.pair,mul_comm] using this

end Planar.Stack.ArcAccess
end

-- Planar.MachineIntegrate
section
/-!
# Integrating differences on a connected part of a graph

Keep the requested arcs, turn the other arcs into loops, and attach
every outside vertex to the chosen root by an artificial arc. A single
reference system on this connected graph recovers every potential
with the prescribed differences, up to translation on the part.
-/

namespace Planar.Stack.Integrate
open Tree.Radial Sweep.Incidence

variable {V E : Type} {A : Arcs E V} {S : Finset V} {T : Finset E} {r : V}

structure Part (A : Arcs E V) (S : Finset V) (T : Finset E) : Prop where
  inside : ∀ a ∈ T, A.tail a ∈ S ∧ A.head a ∈ S
  even : ∀ u : V → ℤ, (∀ a ∈ T, u (A.tail a) = u (A.head a)) → Level S u

def Realizes (A : Arcs E V) (S : Finset V) (T : Finset E)
    (c : E → ℤ) (z : V → ℤ) : Prop :=
  (∀ a ∉ S, z a = 0) ∧ ∀ u, (∀ e ∈ T, A.gradient u e = c e) →
    ∀ x ∈ S, ∀ y ∈ S, z x - z y = u x - u y

variable [DecidableEq V] [DecidableEq E]

def extend (A : Arcs E V) (S : Finset V) (T : Finset E) (r : V) : Arcs (E ⊕ V) V where
  tail := Sum.elim A.tail id
  head := Sum.elim (fun a => if a ∈ T then A.head a else A.tail a)
    (fun a => if a ∈ S then a else r)

def pad (T : Finset E) (c : E → ℤ) : E ⊕ V → ℤ :=
  Sum.elim (fun a => if a ∈ T then c a else 0) (fun _ => 0)

def normalize (S : Finset V) (r : V) (u : V → ℤ) (v : V) : ℤ :=
  if v ∈ S then u v else u r

theorem Part.connected (h : Part A S T) (hr : r ∈ S) : (extend A S T r).Connected := by
  intro u hu x y
  have he : Level S u := h.even u (by
    intro a ha
    simpa [extend,ha] using hu (.inl a))
  have hx (x : V) : u x = u r := by
    by_cases h : x ∈ S
    · exact he x h r hr
    · simpa [extend,h] using hu (.inr x)
  exact (hx x).trans (hx y).symm

theorem Part.gradient {c : E → ℤ} {u : V → ℤ}
    (h : Part A S T) (hr : r ∈ S) (hc : ∀ e ∈ T, A.gradient u e = c e) :
    (extend A S T r).gradient (normalize S r u) = pad T c := by
  funext a
  rcases a with a | a
  · by_cases ha : a ∈ T
    · obtain ⟨hl,hh⟩ := h.inside a ha
      simpa [Arcs.gradient,extend,pad,normalize,ha,hl,hh] using hc a ha
    · simp [Arcs.gradient,extend,pad,ha]
  · by_cases ha : a ∈ S <;> simp [Arcs.gradient,extend,pad,ha,normalize,hr]

theorem Part.realizes [Fintype V] [Fintype E] {c : E → ℤ} {w : V → E ⊕ V → ℤ}
    (h : Part A S T) (hr : r ∈ S) (hw : Stroke.Ground (extend A S T r) w r) :
    Realizes A S T c (fun v => if v ∈ S then Arcs.pair (pad T c) (w v) else 0) := by
  refine ⟨fun v hv => if_neg hv,?_⟩
  intro u hu x hx y hy
  dsimp only
  rw [if_pos hx,if_pos hy,← h.gradient hr hu,hw,hw]
  simp [normalize,hx,hy]

end Planar.Stack.Integrate
end

-- Planar.MachineIndex
section
/-!
# Indexing ordinary and facial demands

Use darts to distinguish ordinary occurrences, and original vertices
to distinguish charged faces. The occurrence lists determine the
perturbation order. The expansion preserves the price of every
function of a demand support.
-/

namespace Planar.Sweep.Incidence.Indexed
open Planar.Demand
variable {V E F : Type} [DecidableEq V]

def support (edge : E → V × V) (star : F → Finset V) : E ⊕ F → Finset V
  | .inl a => {(edge a).1,(edge a).2}
  | .inr a => star a

def ord (l : List E) : List (E ⊕ F) := l.map .inl
def fac (r : List F) : List (E ⊕ F) := r.map .inr

variable (edge : E → V × V) (star : F → Finset V) (l : List E) (r : List F)

theorem integer (t : ℕ) (f : Finset V → ℤ) :
    Held.weight (weighted (l.map edge) (r.map star) t) f =
      t * total (ord l) (fun i => f (support edge star i)) +
        total (fac r) (fun i => f (support edge star i)) := by
  simp only [Held.weight,weighted,ordinary,faces,ord,fac,total,List.map_append,List.map_map,
    Function.comp_def,support,List.sum_append,Int.natCast_one,one_mul]
  congr 1
  induction l with
  | nil => simp
  | cons _ l ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem secondary (f : Finset V → ℤ) :
    Held.ordinary (l.map edge) f =
      place 16 (ord l) (fun i => f (support edge star i)) := by
  induction l with
  | nil => rfl
  | cons a l ih => change f _ + 16 * _ = _; exact congrArg (fun z => f _ + 16 * z) ih

theorem expansion [DecidableEq E] [DecidableEq F] [Fintype E] [Fintype F] (t : ℕ) :
    Local.Expansion (weighted (l.map edge) (r.map star) t) (l.map edge)
      (support edge star) (weights (ord l) (fac r) t) := by
  refine ⟨(weights_positive _ _ _).le,fun f => ?_⟩
  rw [Held.eval,integer,secondary edge star,Local.total,weights_code]
  rfl

end Planar.Sweep.Incidence.Indexed
end

-- Planar.MachineIncidenceData
section
/-!
# Determining differences from a routed flow

The discrepancy on a face records the departure of two consecutive
incidence values from the difference on their ordinary edge. The routed
flow fixes the ordinary differences. Integration of the corrected
differences on the face recovers the remaining labels.
-/

namespace Planar.Stack.Integrate
open Tree.Radial Sweep.Incidence Sweep.Incidence.Indexed
variable {V E F R : Type} {A : Arcs E V} {B : Arcs E R}
    {star : F → Finset V} {rim : F → Finset E}
    {v : E ⊕ F → V → ℤ} {c : E → ℤ} {δ : F → E → ℤ}
    {z : V → ℤ} {f : F → V → ℤ}

def ends (A : Arcs E V) (a : E) := (A.tail a,A.head a)

def flow (A : Arcs E V) (v : E ⊕ F → V → ℤ) (a : E) :=
  A.gradient (v (.inl a)) a

def Discrepancy (A : Arcs E V) (rim : F → Finset E)
    (v : E ⊕ F → V → ℤ) (δ : F → E → ℤ) :=
  ∀ j, ∀ a ∈ rim j, A.gradient (v (.inr j)) a = flow A v a + δ j a

variable [DecidableEq V]

def vector (A : Arcs E V) (c : E → ℤ) (f : F → V → ℤ) : E ⊕ F → V → ℤ
  | .inl a => fun x => if x = A.tail a then c a else 0
  | .inr j => f j

theorem vector_eq (hz : A.gradient z = c - flow A v)
    (hd : Discrepancy A rim v δ)
    (hf : ∀ j, Realizes A (star j) (rim j) (c + δ j) (f j)) :
    Equivalent (support (ends A) star) (vector A c f) (v + lift z) := by
  intro i x hx y hy
  rcases i with a | j
  · have he := congrFun hz a
    simp only [Arcs.gradient,Pi.sub_apply,flow] at he
    simp only [support,ends,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp only [vector,Pi.add_apply,lift] <;> split_ifs <;> grind
  · apply (hf j).2 (v (.inr j) + z) _ x hx y hy
    intro a ha
    have he := congrFun hz a
    have hh := hd j a ha
    simp only [Pi.add_apply,Pi.sub_apply,Arcs.gradient] at he hh ⊢
    omega

end Planar.Stack.Integrate
end

-- Planar.MachineOffsets
section
/-!
# Polynomial offset guesses for protected components

The routed flow determines a gradient. After normalization at a
protected root its magnitude is bounded by the number of sites times
one plus the absolute size of the routed flow. Two connected parts
and one extra site require three offsets.
-/

namespace Planar.Stack.Integrate
open Tree.Radial Sweep.Incidence Sweep.Incidence.Indexed
variable {V E F R : Type} {A : Arcs E V} {B : Arcs E R}
    {star : F → Finset V} {rim : F → Finset E}
    {v : E ⊕ F → V → ℤ} {c : E → ℤ} {δ : F → E → ℤ}
    {z : V → ℤ} {f : F → V → ℤ}

variable [Fintype V] [DecidableEq V] [Fintype E]

def limit (c : E → ℤ) (V : Type) [Fintype V] :=
  Fintype.card V * (Arcs.size c + 1)

theorem bound (ha : A.Connected) {r : V} (hr : z r = 0)
    (hz : A.gradient z = c - flow A v)
    (hv : ∀ a, -1 ≤ flow A v a ∧ flow A v a ≤ 1) (x : V) :
    (z x).natAbs ≤ limit c V := by
  classical
  let l := Finset.univ.toList.map (ends A)
  have hc : Demand.Connects l := by
    intro p hp a b
    have hh := ha (fun y => if p y then 1 else 0) (by
      intro e
      have he := hp (ends A e) (List.mem_map.mpr ⟨e,by simp,rfl⟩)
      simp only [ends] at he
      simp [he]) a b
    by_cases h : p a <;> by_cases k : p b <;> simp [h,k] at hh ⊢
  have he : ∀ e ∈ l, osc {e.1,e.2} z ≤ (Arcs.size c : ℤ) + 1 := by
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    have hm : (c a).natAbs ≤ Arcs.size c := Finset.single_le_sum
      (f := fun b => (c b).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hh := congrFun hz a
    have := hv a
    rw [osc_pair,abs_le]
    simp only [ends,Arcs.gradient,Pi.sub_apply] at hh ⊢
    omega
  have h₁ := connected_le hc (by omega) he x r
  have h₂ := connected_le hc (by omega) he r x
  have h₃ : (limit c V : ℤ) = (Fintype.card V : ℤ) * ((Arcs.size c : ℤ) + 1) := by
    simp [limit]
  omega

abbrev Guesses := ℤ × ℤ × ℤ

def offset (P Q : Finset V) (x : V) (h k : V → ℤ) (m : Guesses) (a : V) :=
  if a ∈ P then h a + m.1 else if a ∈ Q then k a + m.2.1 else if a = x then m.2.2 else 0

def valid (M : ℕ) (m : Guesses) :=
  m.1.natAbs ≤ M ∧ m.2.1.natAbs ≤ M ∧ m.2.2.natAbs ≤ M

omit [Fintype V] [Fintype E] in
theorem offset_exists {P Q : Finset V} {h k : V → ℤ} {M U W : ℕ}
    (hp : P.Nonempty) (hq : Q.Nonempty)
    (hz : ∀ a, (z a).natAbs ≤ M) (hu : ∀ a, (h a).natAbs ≤ U) (hw : ∀ a, (k a).natAbs ≤ W)
    (he : ∀ a ∈ P, ∀ b ∈ P, h a - h b = z a - z b)
    (hf : ∀ a ∈ Q, ∀ b ∈ Q, k a - k b = z a - z b) (x : V) :
    ∃ m, valid (M + U + W) m ∧ ∀ a ∈ P ∪ Q ∪ {x}, offset P Q x h k m a = z a := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  refine ⟨(z p - h p,z q - k q,z x),?_,?_⟩
  · have := hz x
    have := hz p
    have := hz q
    have := hu p
    have := hw q
    simp only [valid]
    omega
  intro a ha
  by_cases ha' : a ∈ P
  · simp only [offset,ha',if_true]
    have := he a ha' p hp
    omega
  by_cases hb : a ∈ Q
  · simp only [offset,ha',hb,if_true,if_false]
    have := hf a hb q hq
    omega
  have hx : a = x := by simpa [ha',hb] using ha
  simp [offset,ha',hb,← hx]

end Planar.Stack.Integrate
end

-- Planar.MachineGuessCode
section
/-!
# Enumerating the three signed offsets
-/

namespace Planar.Stack.Integrate
variable {X : Type} {x : X → Word} {M : X → ℕ} {V : X → Type}

abbrev SignedIndex (M : ℕ) := Fin (2 * M + 1)
abbrev Choice (M : ℕ) := SignedIndex M × SignedIndex M × SignedIndex M

def amount {m : ℕ} (a : SignedIndex m) : ℤ := a.val - (m : ℤ)
def guess {m : ℕ} (a : Choice m) : Guesses := (amount a.1,amount a.2.1,amount a.2.2)

theorem amount_exists {a : ℤ} {m : ℕ} (h : a.natAbs ≤ m) : ∃ t : SignedIndex m, amount t = a := by
  refine ⟨⟨(a + m).toNat,by omega⟩,?_⟩
  simp only [amount]
  omega

theorem guess_exists {m : ℕ} {k : Guesses} (h : valid m k) : ∃ t : Choice m, guess t = k := by
  obtain ⟨a,ha⟩ := amount_exists h.1
  obtain ⟨b,hb⟩ := amount_exists h.2.1
  obtain ⟨c,hc⟩ := amount_exists h.2.2
  exact ⟨(a,b,c),by simp [guess,ha,hb,hc]⟩

def guessCode := prodCode zcode (prodCode zcode zcode)

def choices (h : Can x (fun i => unary (M i))) : Domain x (fun i => Choice (M i)) :=
  let d := Domain.fin ((h.scale 2).plus 1)
  d.product (d.product d)

theorem canGuess (h : Can x (fun i => unary (M i))) {t : ∀ i, Choice (M i)}
    (ht : Can x (fun i => (choices h).code i (t i))) :
    Can x (fun i => guessCode (guess (t i))) := by
  change Can x (fun i => pair (unary (t i).1.val)
    (pair (unary (t i).2.1.val) (unary (t i).2.2.val))) at ht
  exact (ht.fst.znat.zsub h.znat).pair
    ((ht.snd.fst.znat.zsub h.znat).pair (ht.snd.snd.znat.zsub h.znat))

variable [∀ i, DecidableEq (V i)] (d : Domain x V)
    {P Q : ∀ i, Finset (V i)} {a : ∀ i, V i}
    {u v : ∀ i, V i → ℤ} {k : X → Guesses}

theorem canOffset (hp : Can x (fun i => d.subsetCode i (P i)))
    (hq : Can x (fun i => d.subsetCode i (Q i)))
    (ha : Can x (fun i => d.code i (a i)))
    (hu : Can x (fun i => d.potentialCode i (u i)))
    (hv : Can x (fun i => d.potentialCode i (v i)))
    (hk : Can x (fun i => guessCode (k i))) :
    Can x (fun i => d.potentialCode i (offset (P i) (Q i) (a i) (u i) (v i) (k i))) := by
  unfold guessCode prodCode at hk
  have hh := ((d.potentialAt hu).call Sigma.fst Sigma.snd d.outer d.var).zadd (d.lift hk.fst)
  have ht := ((d.potentialAt hv).call Sigma.fst Sigma.snd d.outer d.var).zadd (d.lift hk.snd.fst)
  have hc := (d.eq Sigma.fst d.var (d.lift ha)).ite (d.lift hk.snd.snd) (Can.const _ (zcode 0))
  apply d.storePotential
  apply ((d.has hp).ite hh ((d.has hq).ite ht hc)).congr
  intro j
  simp only [offset,apply_ite zcode]

end Planar.Stack.Integrate
end

-- Planar.MachineGuesses
section
/-!
# All valid guessed thresholds and their exact encodings

We enumerate a signed primary offset, one occurrence of an ordinary
index, and one sign bit. The secondary price itself is then computed
in binary from a single nonzero hexadecimal digit.
-/

namespace Planar.Sweep.Local
open Stack.Integrate
variable {ι : Type} {ord fac : List ι} {n : ℕ} {z : Guess ι}

def Guess.ofIndex {m : ℕ} (a : SignedIndex m × ι × Bool) : Guess ι :=
  ⟨amount a.1,a.2.1,a.2.2⟩

def Guess.list (ord fac : List ι) (n : ℕ) :=
  let m := Guess.limit ord fac n
  (List.finRange (2*m+1) ×ˢ (ord ×ˢ [false,true])).map Guess.ofIndex

theorem Guess.mem_list : z ∈ Guess.list ord fac n ↔ z.Valid ord fac n := by
  let m := Guess.limit ord fac n
  constructor
  · intro h
    obtain ⟨⟨a,j,t⟩,ha,rfl⟩ := List.mem_map.mp h
    refine ⟨(List.mem_product.mp (List.mem_product.mp ha).2).1,?_⟩
    have := a.isLt
    change (amount a).natAbs ≤ Guess.limit ord fac n
    unfold amount
    omega
  · intro h
    obtain ⟨a,ha⟩ := amount_exists h.2
    exact List.mem_map.mpr ⟨(a,z.mark,z.positive),List.mem_product.mpr ⟨List.mem_finRange a,
      List.mem_product.mpr ⟨h.1,by cases z.positive <;> simp⟩⟩,by simp [ofIndex,ha]⟩

end Planar.Sweep.Local

namespace Planar.Stack.Domain
open Planar.Sweep Planar.Sweep.Local Planar.Demand
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I : X → Type}
    (e : Domain x I) {ord fac : ∀ i, List (I i)} {n : X → ℕ} {z : ∀ i, Guess (I i)}

def guessCode (i : X) (g : Guess (I i)) := pair (wide g.primary) (pair (e.code i g.mark) [g.positive])

theorem guesses (ho : Can x (fun i => pack (e.code i) (ord i)))
    (hf : Can x (fun i => pack (e.code i) (fac i))) (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => pack (e.guessCode i) (Guess.list (ord i) (fac i) (n i))) := by
  let m := fun i => Guess.limit (ord i) (fac i) (n i)
  have hm : Can x (fun i => unary (m i)) :=
    (hn.unary_mul (ho.listLength.scale 4)).unary_add (hf.listLength.scale 4)
  let t := fun i => List.finRange (2 * m i + 1) ×ˢ (ord i ×ˢ [false,true])
  let f := fun i => prodCode (fun j : Fin (2*m i+1) => unary j.val)
    (prodCode (e.code i) (fun a : Bool => [a]))
  have ht : Can x (fun i => pack (f i) (t i)) :=
    ((hm.scale 2).plus 1).finRange.product (ho.product (Domain.bool x).listed)
  apply ht.mapList e.guessCode (fun _ => Guess.ofIndex)
  have hz := Can.item x f t
  unfold f prodCode at hz
  have ha := hm.inEntry f t
  exact (hz.fst.wideNat.wideSub ha.wideNat).pair hz.snd

end Planar.Stack.Domain
end
