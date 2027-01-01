import PlanarTreewidth.Part03

/-!
# Barriers and devices
-/

set_option linter.unusedSectionVars false

-- Planar.SweepReadPair
section
/-!
# Both anchor directions with a common parent rebase

The paired input is invariant under reversal. The pins are outside
both child domains and lie on the two original shores.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

variable {T Y V R : Finset α} {θ : Refined}

structure ReadPair (es : Edges α) (ds : Charges α) (perm : Finset α → Prop) (P : Finset α)
    (l : List α) (s : Bool) (L N U T X Y : Finset α) (e : Step α)
    (β : Refined) (D : Finset α) (θ : Refined) : Prop where
  left : ReadSide es ds perm P l s L N U T X e
  right : ReadSide es ds perm P l (!s) Nᶜ Lᶜ T U Y (revStep e)
  center : (child T U).Nonempty
  base : ReadBase (refined ds es perm) β L N X Y D θ
  peak : (refined ds es perm).key e < β

namespace ReadPair

variable (h : ReadPair es ds perm P l s L N U T X Y e β D θ)
include h

theorem reverse :
    ReadPair es ds perm P l (!s) Nᶜ Lᶜ T U Y X (revStep e) β D θ := by
  refine ⟨h.right,?_,?_,h.base.reverse,(refined_reverse ds es perm e.1 e.2).trans_lt h.peak⟩
  · simpa only [Bool.not_not,compl_compl,revStep_revStep] using h.left
  · rw [child,union_comm]
    exact h.center

theorem pins : P ⊆ U ∪ T :=
  h.left.pin.trans (union_subset_union_left h.left.shore)

theorem disjoint : Disjoint U T := h.left.disjoint

theorem free : D ⊆ Pᶜ := h.base.free.trans h.left.free

theorem separate (hp : Position (refined ds es perm) U T X e S)
    (hq : Position (refined ds es perm) T U Y (revStep e) W) :
    (refined ds es perm).adjusted U T S ≠ (refined ds es perm).adjusted T U W :=
  distinct_adjusted h.left.connected h.disjoint h.center h.left.nonempty h.pins
    hp.supported.1.subset (hp.bound.trans (h.left.narrow.trans h.left.free))
    hq.supported.1.subset (hq.bound.trans (h.right.narrow.trans h.right.free))

theorem covered (hp : Position (refined ds es perm) U T X e S)
    (hq : Position (refined ds es perm) T U Y (revStep e) W)
    (hle : (refined ds es perm).adjusted T U W ≤ (refined ds es perm).adjusted U T S) :
    θ ≤ (refined ds es perm).adjusted U T S := by
  rcases h.base.choice with hh | hh
  · exact hh.trans (h.left.range hp).1
  · exact hh.trans ((h.right.range hq).1.trans hle)

end ReadPair

end Planar.Sweep
end

-- Planar.SweepReadFull
section
/-!
# Choosing both full prefixes

The first price is the larger adjusted terminal price. The other
side crosses this value strictly after its initial endpoint.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

variable {T Y V R : Finset α} {θ : Refined}

structure FullRead (es : Edges α) (ds : Charges α) (perm : Finset α → Prop) (l : List α)
    (s : Bool) (U T X Y : Finset α) (e : Step α) (θ : Refined) (S W : Finset α)
    (p q : List (Step α)) : Prop where
  first : ∃ r, Run es ds perm l (!s) U T X e S p r
  opposite : Portion es ds perm l s T U Y (revStep e) W q
  sorted :
    let F := refined ds es perm
    (make ds es perm l s).Sorted (child U T) (child U Y)
      (fun A => F.adjusted T U A < F.adjusted U T S) W q
  before : ∀ a ∈ q, (refined ds es perm).adjusted U T S ≤ (refined ds es perm).adjusted T U a.1
  covered : θ ≤ (refined ds es perm).adjusted U T S
  range :
    let F := refined ds es perm
    F.adjusted U T S ≤ F.price U ∧ F.adjusted U T S < F.price T

namespace ReadPair

variable (h : ReadPair es ds perm P l s L N U T X Y e β D θ)
include h

theorem full (ha : Run es ds perm l (!s) U T X e S p q)
    (hb : Run es ds perm l s T U Y (revStep e) W u v)
    (hlt : (refined ds es perm).adjusted T U W < (refined ds es perm).adjusted U T S)
    (hr : (refined ds es perm).adjusted U T S < (refined ds es perm).price T) :
    ∃ V r, FullRead es ds perm l s U T X Y e θ S V p r := by
  obtain ⟨V,r,hp,ho,hb'⟩ := h.right.threshold hb hlt
  have hs := h.left.position ha.portion
  have hw := h.right.position hb.portion
  exact ⟨V,r,⟨q,ha⟩,hp,ho,hb',h.covered hs hw hlt.le,(h.left.range hs).2,hr⟩

theorem orient (ha : Run es ds perm l (!s) U T X e S p q)
    (hb : Run es ds perm l s T U Y (revStep e) W u v)
    (ht : (refined ds es perm).price T < (refined ds es perm).price U)
    (hr : (refined ds es perm).adjusted U T S < (refined ds es perm).price T) :
    (∃ V r, FullRead es ds perm l s U T X Y e θ S V p r) ∨
      (∃ V r, FullRead es ds perm l (!s) T U Y X (revStep e) θ W V u r) := by
  have hs := h.left.position ha.portion
  have hw := h.right.position hb.portion
  rcases lt_or_gt_of_ne (h.separate hs hw) with hlt | hlt
  · have hb' : Run es ds perm l (!!s) T U Y (revStep e) W u v := by
      rwa [Bool.not_not]
    have ha' : Run es ds perm l (!s) U T X (revStep (revStep e)) S p q := by
      rwa [revStep_revStep]
    exact .inr (h.reverse.full hb' ha' hlt ((h.right.range hw).2.trans_lt ht))
  · exact .inl (h.full ha hb hlt hr)

end ReadPair

end Planar.Sweep
end

-- Planar.SweepReadRecovery
section
/-!
# Exact recovery of the next departure

The signed child model may use either sign. Its least affordable gain
survives the enlarged interval determined solely by pinned and marked
sites.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

namespace ReadSide

variable (h : ReadSide es ds perm P l s L N U O X e)
include h

theorem insertion (hp : Position (refined ds es perm) U O X e S)
    (hd : D ⊆ O) (hn : D ⊆ N) :
    let F := refined ds es perm
    F.Fixed (F.relative U (F.reset O U (F.key e) - F.price S)) U (D ∪ U) := by
  intro F
  obtain ⟨W,hx,_,hS,hm,hr,he,_⟩ := h.restore hp
  have hr' : (F.changeShore O).Reaches
      (· < F.reset O U (ofLex ((make ds es perm l s).key e)).1) W U := by
    rw [h.bound]
    exact hr
  obtain ⟨a,ha⟩ := h.nonempty
  have hpin : ∃ a : α, a ∈ W ∪ O ∨ a ∉ U ∪ O :=
    ⟨a,.inl (union_subset_union_left hx (h.pin ha))⟩
  have hf := Held.concrete_insertion he h.inside hd hn h.hered h.connected hpin h.disjoint hm hr'
  rw [h.bound] at hf
  rw [hS,child,(refined_symmetric ds es perm).states]
  exact hf

theorem deletion (hp : Position (refined ds es perm) U O X e S) :
    let F := refined ds es perm
    F.Fixed (F.relative Xᶜ (F.reset O U (F.key e) - F.price S)) Xᶜ Lᶜ := by
  intro F
  obtain ⟨_,_,_,_,ha,_⟩ := h.reference
  apply (make_refines ds es perm l s).outward_fixed (refined_symmetric ds es perm) ha.fixed
  rw [h.bound,allowance]
  exact sub_le_sub le_rfl (h.range hp).1

theorem recovery (hp : Position (refined ds es perm) U O X e S)
    (hd : child O X ⊆ D) (hd' : D ⊆ N \ L)
    (hz : Z ⊆ O) (hi : Independent es ds U (child O U) (O \ Z))
    (hf : let F := refined ds es perm
          F.Pressure Dᶜ (F.reset O U (F.key e) - F.price S))
    (hg : (make ds es perm l t).LeastGain S (child O X) A p)
    (hb : let F := refined ds es perm
          (make ds es perm l t).Under ((· < F.reset O U (F.key e)) ∘ (fun k => (ofLex k).1)) p) :
    (make ds es perm l t).LeastGain S (Pᶜ \ Z) A p := by
  have hl := refined_laws ds es h.hered
  have hd₁ := (subset_sdiff.mp hd').1
  have hd₂ : D ⊆ Lᶜ := fun _ ha => mem_compl.mpr (mem_sdiff.mp (hd' ha)).2
  have hv := hi.fixed (D := D ∩ (O \ Z)) inter_subset_right hl
    (h.insertion hp (inter_subset_right.trans sdiff_subset) (inter_subset_left.trans hd₁))
  have he : U ∪ child O U = Oᶜ := by
    ext a
    by_cases ha : a ∈ U
    · simp [child,ha,disjoint_left.mp h.disjoint ha]
    · simp [child,ha]
  rw [he] at hv
  refine hg.read (make_refines ds es perm l t) hl (make_keys ds es perm h.listed t _ _)
    (h.narrow.trans h.free) hz hd hd₂ h.lower ?_ hf (h.deletion hp) hv hb
  intro B
  obtain ⟨a,ha⟩ := h.nonempty
  exact refined_separates ds perm h.connected ⟨a,or_iff_not_imp_left.mpr fun hn hh =>
    mem_compl.mp ((mem_union.mp hh).resolve_right hn) ha⟩

end ReadSide

end Planar.Sweep
end

-- Planar.SweepReadHeld
section
/-!
# The signed held barrier at a supported position

The auxiliary minimum has a passage back to the original shore
strictly below the signed peak. Peak exclusion in the parent then
rules out every saving in the held model below that key.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

namespace ReadSide

variable (h : ReadSide es ds perm P l s L N U O X e)
include h

theorem held (hp : Position (refined ds es perm) U O X e S) :
    let F := refined ds es perm
    let H := Held.model ds es perm U O
    let M := make ds es perm l s
    let G := signed H l s
    ∃ W, X ⊆ W ∧ W ⊆ U ∧ S = child O W ∧
      F.adjusted U O S = H.price W ∧ G.Fixed (· < M.key e) W N := by
  intro F H M G
  obtain ⟨W,hx,hw,hS,hm,hr,he,_⟩ := h.restore hp
  have hr' : (F.changeShore O).Reaches
      (· < F.reset O U (ofLex (M.key e)).1) W U := by
    rw [h.bound]
    exact hr
  obtain ⟨a,ha⟩ := h.nonempty
  have hpin : ∃ a : α, a ∈ W ∪ O ∨ a ∉ U ∪ O :=
    ⟨a,.inl (union_subset_union_left hx (h.pin ha))⟩
  have hH : H.Laws := Held.model_laws ds es h.hered U O
  have hsep : H.Separates W U :=
    Held.model_sep h.disjoint (refined_separates ds perm h.connected hpin)
  have href := signed_refines H l s
  have hm' : G.MinOn W U W := (href.minOn_iff hH hsep).mpr (Held.model_min h.disjoint hm)
  have hr'' : G.Reaches (· < M.key e) W U :=
    href.strict_cap (Held.model_reaches h.disjoint hr')
  have hdom : ∀ ⦃A B⦄, W ⊆ A → A ⊆ B → B ⊆ N → M.step A B ≤ G.step A B :=
    fun _ _ _ hab _ => lex_le (Held.model_dom ds es perm U O hab) le_rfl
  have heq : ∀ ⦃T⦄, U ⊆ T → T ⊆ N → G.price T = M.price T := by
    intro T ht _
    change toLex ((Held.model ds es perm U O).step T T, siteCode l s T T) =
      toLex ((refined ds es perm).step T T, siteCode l s T T)
    rw [Held.model_right ds es perm O ht Subset.rfl]
  refine ⟨W,hx,hw,hS,?_,he.peak_bound h.inside (signed_laws hH l s)
    (fun _ hh => hh) hdom heq hm' hr''⟩
  rw [hS,adjusted,child,(refined_symmetric ds es perm).states]
  exact (Held.model_step ds es perm h.disjoint Subset.rfl hw).symm

end ReadSide

end Planar.Sweep
end

-- Planar.SweepReadChoice
section
/-!
# The held or full choice

If the held terminal remains above the original terminal price,
use its whole initialSegment. Otherwise it witnesses release, and adjoining
the missing group lets the full initialSegment cross the same price.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

variable {T Y V R : Finset α} {θ : Refined}

structure HeldRead (es : Edges α) (ds : Charges α) (perm : Finset α → Prop) (l : List α)
    (s : Bool) (U O T X : Finset α) (e : Step α) (θ : Refined) (S : Finset α)
    (p : List (Step α)) : Prop where
  first : ∃ r, Run es ds perm l (!s) U O X e S p r
  covered : θ ≤ (refined ds es perm).adjusted U O S
  range :
    let F := refined ds es perm
    F.adjusted U O S ≤ F.price U ∧ F.price T < F.adjusted U O S

def Released (F : Model α Refined) (U O T X : Finset α) (e : Step α) : Prop :=
  ∃ S, Position F U O X e S ∧ F.adjusted U O S < F.price T

def ReadChoice (es : Edges α) (ds : Charges α) (perm : Finset α → Prop) (l : List α)
    (s : Bool) (U O T X Y : Finset α) (e : Step α) (θ : Refined) :=
  (∃ S p, HeldRead es ds perm l s U O T X e θ S p) ∨
    Released (refined ds es perm) U O T X e ∧
      ((∃ S W p q, FullRead es ds perm l s U T X Y e θ S W p q) ∨
       (∃ S W p q, FullRead es ds perm l (!s) T U Y X (revStep e) θ S W p q))

namespace ReadPair

variable (h : ReadPair es ds perm P l s L N U T X Y e β D θ)
include h

theorem choose (h₀ : ReadSide es ds perm P l s L N U O X e)
    (ht : T ⊆ O) (hJ : (child O U).Nonempty)
    (hs : ∀ a ∈ Pᶜ, perm {a})
    (hlt : (refined ds es perm).price T < (refined ds es perm).price U) :
    ReadChoice es ds perm l s U O T X Y e θ := by
  obtain ⟨A,u,v,hh⟩ := h₀.run (!s) hs
  have ha := h₀.position hh.portion
  have hne := distinct_held (ds := ds) (perm := perm) h₀.connected h.disjoint ht hJ
    h₀.nonempty h.pins ha.supported.1.subset (ha.bound.trans (h₀.narrow.trans h₀.free))
  rcases lt_or_gt_of_ne hne with hr | hr
  · obtain ⟨B,p,q,hb⟩ := h.left.run (!s) hs
    obtain ⟨C,r,u,hc⟩ := h.right.run s hs
    refine .inr ⟨⟨A,ha,hr⟩,?_⟩
    rcases h.orient hb hc hlt ((h.left.release hb ht ha).trans_lt hr) with
      ⟨W,a,hw⟩ | ⟨W,a,hw⟩
    · exact .inl ⟨B,W,p,a,hw⟩
    · exact .inr ⟨C,W,r,a,hw⟩
  · refine .inl ⟨A,u,⟨v,hh⟩,?_,(h₀.range ha).2,hr⟩
    rcases h.base.choice with hh | hh
    · exact hh.trans (h₀.range ha).1
    · obtain ⟨_,_,_,_,ha',_⟩ := h.right.reference
      have hy := (make_refines ds es perm l (!s)).le
        (ha'.min.from_self.le h.right.shore ha'.shore.upper)
      exact (hh.trans hy).trans hr.le

end ReadPair

end Planar.Sweep
end

-- Planar.SweepReadColors
section
/-!
# The true local coloring

The auxiliary endpoint determines the remaining old shore. In
the full case the two future shores coincide and the distinguished
movement is empty.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

open Local
variable {T : Finset α}

def readColors (hw : W ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) : Colors α where
  P := W
  R := U \ W
  J := child O U
  G := O \ T
  T := T
  pr := disjoint_sdiff_self_right
  uj := by
    rw [union_sdiff_of_subset hw]
    exact disjoint_left.mpr fun _ h h' => mem_compl.mp h' (mem_union_left _ h)
  ujo := by
    rw [union_sdiff_of_subset hw,sdiff_union_of_subset ht]
    exact disjoint_union_left.mpr ⟨hd,
      disjoint_left.mpr fun _ h h' => mem_compl.mp h (mem_union_right _ h')⟩
  gt := disjoint_sdiff_self_left
  cover := by
    intro a
    rw [union_sdiff_of_subset hw,sdiff_union_of_subset ht,union_right_comm]
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun hn => mem_compl.mpr hn)

theorem readColors_U (hw : W ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) :
    (readColors hw hd ht).U = U :=
  union_sdiff_of_subset hw

theorem readColors_O (hw : W ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) :
    (readColors hw hd ht).O = O :=
  sdiff_union_of_subset ht

theorem readColors_L (hw : W ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) :
    (readColors hw hd ht).L = child O W := by
  change U \ W ∪ child O U = child O W
  rw [child_eq hw hd,union_comm]

theorem readColors_P (hw : W ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) :
    (readColors hw hd ht).P = W := rfl

theorem readColors_G (hw : W ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) :
    (readColors hw hd ht).G = O \ T := rfl

theorem readColors_J (hw : W ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) :
    (readColors hw hd ht).J = child O U := rfl

theorem readColors_T (hw : W ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) :
    (readColors hw hd ht).T = T := rfl

end Planar.Sweep
end

-- Planar.FilterBarriers
section
/-!
# The selected first auxiliary run supplies all slit barriers
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α : Type} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {L N P Q S T U W O X Y Z A B J : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α} {full : Bool}
variable {θ β : Refined} {D I E V : Finset α} {a b : List (Step α)}

theorem slit_barriers (h : ReadSide es ds perm I l s L N U O X e)
    (hb : ReadBase (refined ds es perm) β L N X Y D θ)
    (hy : Y ⊆ O) (hk : (refined ds es perm).key e < β)
    (hr : Run es ds perm l (!s) U O X e S p r)
    (hc : θ ≤ (refined ds es perm).adjusted U O S)
    (ha : A ⊆ U) (hs : S = child O A) (ht : T ⊆ O) :
    let F := refined ds es perm
    let C := readColors ha h.disjoint ht
    SlitBarriers C F (Held.model ds es perm C.U C.O) (F.key e - F.adjusted U O S) D := by
  intro F C
  have hp := h.position hr.portion
  obtain ⟨W,hw,hw',he,he',hf⟩ := h.held hp
  have heq : A = W := child_unique ha hw' h.disjoint (hs.symm.trans he)
  subst W
  have hu : C.U = U := readColors_U ha h.disjoint ht
  have ho : C.O = O := readColors_O ha h.disjoint ht
  have hl : C.L = S := (readColors_L ha h.disjoint ht).trans hs.symm
  have hd : D ⊆ Lᶜ := fun _ h' => mem_compl.mpr (mem_sdiff.mp (hb.free h')).2
  have hN : D ⊆ N := hb.free.trans sdiff_subset
  have ha' := h.deletion hp
  have hv := hb.valid hk hc
  unfold Model.Pressure at hv
  rw [compl_compl] at hv
  rw [hu,ho,← allowance]
  refine ⟨hl.symm ▸ hp.bound.trans (hb.covers hy),hv,?_,?_⟩
  · let H := Held.model ds es perm U O
    let M := make ds es perm l s
    let G := signed H l s
    have hg : G.Refines H (fun x => (ofLex x).1) := signed_refines H l s
    rw [allowance,he']
    rintro ⟨Z,hz,hh,hs'⟩
    have hk' : H.Reaches (· < (ofLex (M.key e)).1) A Z := by
      apply hh.weaken
      intro k he
      rw [h.bound]
      exact (sub_lt_sub_iff_right _).mp he
    exact hf ⟨Z,hz.trans (union_subset hN (ha.trans h.inside)),hg.strict_cap hk',hg.lt hs'⟩
  rw [hl]
  have hfixed : F.Fixed (F.relative S (F.reset O U (F.key e) - F.price S)) S (child O X) := by
    rintro ⟨Z,hz,hh,he⟩
    exact h.fixed_child hr ⟨Z,hz,hh.weaken (fun _ he => (sub_lt_sub_iff_right _).mp he),he⟩
  rw [hs] at hfixed ha' ⊢
  exact deletion_fixed (refined_laws ds es h.hered) hd h.lower hw
    (h.disjoint.mono_left ha) ha' hfixed

end Planar.Sweep.Local
end

-- Planar.SweepReadDigit
section
/-!
# An ordinary digit separates the peak from the offset

At each ordinary edge the shifted price has the parity of the cut
of the restored shore. If its digit agreed with the single bit at
the peak it would therefore equal the unshifted cut bit.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop}
  {A U O X Y : Finset α} {e : Step α}

theorem shift_agree (ha : A ⊆ U) (hd : Disjoint U O) (x : α) :
    (x ∈ U ↔ x ∈ A ∪ O) ↔ (x ∈ U ∪ O ↔ x ∈ A) := by
  by_cases hx : x ∈ U
  · simp [hx,disjoint_left.mp hd hx]
  · have hn : x ∉ A := fun h => hx (ha h)
    simp [hx,hn]

theorem shift_digit (ha : A ⊆ U) (hd : Disjoint U O) (a b : α)
    (h : edgeFee X Y (a,b) + edgeFee (U ∪ O) (U ∪ O) (a,b) =
      edgeFee U U (a,b) + edgeFee (A ∪ O) (A ∪ O) (a,b)) :
    edgeFee X Y (a,b) = edgeFee A A (a,b) := by
  have he : edgeFee U U (a,b) = edgeFee (A ∪ O) (A ∪ O) (a,b) ↔
      edgeFee (U ∪ O) (U ∪ O) (a,b) = edgeFee A A (a,b) := by
    rw [edge_agree_iff,edge_agree_iff,shift_agree ha hd,shift_agree ha hd]
  have h₁ := edgeFee_digit X Y (a,b)
  have h₂ := edgeFee_digit (U ∪ O) (U ∪ O) (a,b)
  have h₃ := edgeFee_digit U U (a,b)
  have h₄ := edgeFee_digit (A ∪ O) (A ∪ O) (a,b)
  have h₅ := edgeFee_digit A A (a,b)
  omega

theorem step_sum_digit (X Y U : Finset α) (e : α × α) :
    0 ≤ edgeFee X Y e + edgeFee U U e ∧ edgeFee X Y e + edgeFee U U e < 16 := by
  have := edgeFee_digit X Y e
  have := edgeFee_digit U U e
  omega

variable [Fintype α]

theorem ordinary_agreement (ha : A ⊆ U) (hd : Disjoint U O)
    (h : (ofLex ((refined ds es perm).key e -
      (refined ds es perm).adjusted U O (child O A))).2 = 0) :
    ∀ z ∈ es, edgeFee e.1 e.2 z = edgeFee A A z := by
  rw [(refined_symmetric ds es perm).states.position] at h
  have hz : edgeCode es e.1 e.2 - (edgeCode es U U +
      edgeCode es (A ∪ O) (A ∪ O) - edgeCode es (U ∪ O) (U ∪ O)) = 0 := h
  have he : edgeCode es e.1 e.2 + edgeCode es (U ∪ O) (U ∪ O) =
      edgeCode es U U + edgeCode es (A ∪ O) (A ∪ O) := by omega
  unfold edgeCode at he
  rw [← place_add,← place_add] at he
  have hf := place_inj (r := 16) (l := es) (by decide)
    (fun z _ => step_sum_digit e.1 e.2 (U ∪ O) z)
    (fun z _ => edge_sum_digit U (A ∪ O) z) he
  rintro ⟨a,b⟩ hab
  exact shift_digit ha hd a b (hf (a,b) hab)

end Planar.Sweep
end

-- Planar.SweepReadDigitEqual
section
/-!
# Lifting equality from ordinary digits to every demand

If the earlier cut and the peak agree on all ordinary charges then
the earlier cut already equals the lower endpoint of the peak. A
connected charged support can split at the upper endpoint only if
some ordinary edge in it does.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop}
  {A U O X Y D : Finset α} {e : Step α}

theorem lower_equal (ha : A ⊆ X) (hx : X ⊆ Y)
    (h : fee D X Y = fee D A A) : fee D X X = fee D A A := by
  rw [fee_state] at h
  have hh : Split D X ∨ Split D Y ↔ Split D A := bit_eq.mp h
  rw [fee_state,fee_state,bit_eq]
  refine ⟨fun h => hh.mp (.inl h),?_⟩
  intro ht
  rcases hh.mpr ht with h | h
  · exact h
  obtain ⟨a,ha',ha''⟩ := ht.1
  obtain ⟨b,hb,hb'⟩ := h.2
  exact ⟨⟨a,ha',ha ha''⟩,b,hb,fun h => hb' (hx h)⟩

theorem lower_eq_of_edges (hc : Connects es) (ha : A ⊆ X) (hx : X ⊂ Y)
    (h : ∀ z ∈ es, edgeFee X Y z = edgeFee A A z) : X = A := by
  have hs : ∀ z ∈ es, (z.1 ∈ X ↔ z.1 ∈ A) ↔ (z.2 ∈ X ↔ z.2 ∈ A) :=
    fun z hz => same_edge (X := X) (Y := A) (lower_equal ha hx.1 (h z hz))
  obtain ⟨a,_,hn⟩ := exists_of_ssubset hx
  have hh : a ∈ X ↔ a ∈ A := ⟨fun h => (hn h).elim,fun h => ha h⟩
  exact Finset.ext fun b => (hc (fun x => x ∈ X ↔ x ∈ A) hs a b).mp hh

theorem connected_fee (hd : Spans es D) (h : ∀ z ∈ es, edgeFee X Y z = edgeFee X X z) :
    fee D X Y = fee D X X := by
  rw [fee_state,fee,bit_eq]
  refine ⟨?_,Or.inl⟩
  rintro (hs | hs)
  · exact hs
  obtain ⟨z,hz,hsub,he⟩ := hd.split_edge hs
  have hh : fee {z.1,z.2} X Y = fee {z.1,z.2} X X := h z hz
  rw [fee_state,fee,bit_eq] at hh
  obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := hh.mp (.inr he)
  exact ⟨⟨a,hsub ha,ha'⟩,b,hsub hb,hb'⟩

theorem connected_price (hd : ∀ d ∈ ds, Spans es d.1)
    (h : ∀ z ∈ es, edgeFee X Y z = edgeFee X X z) :
    (refined ds es perm).step X Y = (refined ds es perm).price X := by
  have he : edgeCode es X Y = edgeCode es X X := place_congr 16 h
  have hh : cost ds X Y = cost ds X X := by
    unfold cost
    congr 1
    apply List.map_congr_left
    intro d hd'
    rw [connected_fee (hd _ hd') h]
  exact congrArg toLex (Prod.ext hh he)

end Planar.Sweep
end

-- Planar.SweepReadNonzero
section
/-!
# The threshold always has a nonzero ordinary coordinate

This applies at every supported child endpoint, including the empty
initialSegment. All hypotheses are independent of the child's sign.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

namespace ReadSide

variable (h : ReadSide es ds perm P l s L N U O X e)
include h

theorem nonzero_at (hd : ∀ d ∈ ds, Spans es d.1)
    (hk : (refined ds es perm).price U < (refined ds es perm).key e)
    (ha : A ⊆ U) :
    (ofLex ((refined ds es perm).key e -
      (refined ds es perm).adjusted U O (child O A))).2 ≠ 0 := by
  intro he
  obtain ⟨_,_,_,_,han,_⟩ := h.reference
  have hh := ordinary_agreement ha h.disjoint he
  have hx := lower_eq_of_edges h.connected (ha.trans han.shore.upper) h.keys hh
  have hu : U = e.1 := han.shore.upper.antisymm ((subset_of_eq hx).trans ha)
  have heq : A = e.1 := hx.symm
  rw [heq] at hh
  rw [hu] at hk
  exact hk.ne (connected_price hd hh).symm

omit h in
theorem initial_positive
    (hk : let F := refined ds es perm
          F.price (child O U) < F.reset O U (F.key e)) :
    (refined ds es perm).price U < (refined ds es perm).key e := by
  let F := refined ds es perm
  have hh : 0 < F.reset O U (F.key e) - F.price (child O U) := sub_pos.mpr hk
  rw [allowance,(refined_symmetric ds es perm).states.start] at hh
  exact sub_pos.mp hh

theorem nonzero (hd : ∀ d ∈ ds, Spans es d.1)
    (hk : let F := refined ds es perm
          F.price (child O U) < F.reset O U (F.key e))
    (hp : Position (refined ds es perm) U O X e S) :
    (ofLex ((refined ds es perm).key e - (refined ds es perm).adjusted U O S)).2 ≠ 0 := by
  obtain ⟨A,_,ha,rfl,_⟩ := h.restore hp
  exact h.nonzero_at hd (initial_positive hk) ha

theorem nonzero_initial (hd : ∀ d ∈ ds, Spans es d.1)
    (hk : let F := refined ds es perm
          F.price (child O U) < F.reset O U (F.key e)) :
    (ofLex ((refined ds es perm).key e - (refined ds es perm).price U)).2 ≠ 0 := by
  have hh := h.nonzero_at hd (initial_positive hk) (Subset.rfl (s := U))
  rwa [(refined_symmetric ds es perm).states.start] at hh

end ReadSide

end Planar.Sweep
end

-- Planar.FilterExact
section
/-!
# A valid guess for the actual threshold
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}
open Incidence
variable [DecidableEq ι] {ord fac : List ι} {f g : ι → ℤ} {n : ℕ}
    {b : Boundary ι α} {E : Finset ι} {ρ : ι → Bool} {v : α}
variable [Fintype ι] {e : Step α}

theorem price_pivot (ex : Expansion ds es d (weights ord fac n))
    (hz : (ofLex ((refined ds es perm).key e - (Held.model ds es perm U O).price P)).2 ≠ 0) :
    ∃ z, Guess.Exact z ord fac n
      ((refined ds es perm).key e - (Held.model ds es perm U O).price P) := by
  let f := fun i => fee (d i) e.1 e.2 - Held.heldFee U O (d i) P P
  have he : (refined ds es perm).key e - (Held.model ds es perm U O).price P =
      code ord fac n f := by
    rw [key,price,Held.refined_eval]
    simp only [Held.model,ex.eval,Local.total,weights_code]
    rw [← map_sub]
    rfl
  rw [he] at hz ⊢
  apply exact_pivot _ hz
  intro i
  have hh : 0 ≤ fee (d i) e.1 e.2 ∧ fee (d i) e.1 e.2 ≤ 1 := bit_bounds _
  have ht := proofFee_bound false U O (d i) P P
  change 0 ≤ Held.heldFee U O (d i) P P ∧ Held.heldFee U O (d i) P P ≤ 3 at ht
  unfold f
  omega

variable [Fintype α] {I : Finset α} {l : List α} {s : Bool}

theorem actual_pivot (ex : Expansion ds es d (weights ord fac n))
    (h : ReadSide es ds perm I l s L N U O X e)
    (hd : ∀ a ∈ ds, Spans es a.1)
    (hk : let F := refined ds es perm
          F.price (child O U) < F.reset O U (F.key e))
    (hp : Position (refined ds es perm) U O X e S) :
    let F := refined ds es perm
    ∃ z, Guess.Exact z ord fac n (F.key e - F.adjusted U O S) := by
  intro F
  have hz := h.nonzero hd hk hp
  obtain ⟨P,_,_,_,he,_⟩ := h.held hp
  rw [he] at hz
  change ∃ z, Guess.Exact z ord fac n
    ((refined ds es perm).key e - (refined ds es perm).adjusted U O S)
  rw [he]
  exact price_pivot ex hz

end Planar.Sweep.Local
end

-- Planar.FilterProtected
section
/-!
# An exact slit gain test at a guessed pivot
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}
open Incidence
variable [DecidableEq ι] {ord fac : List ι} {f g : ι → ℤ} {n : ℕ}
    {b : Boundary ι α} {E : Finset ι} {ρ : ι → Bool} {v : α}
variable [Fintype ι] {z : Guess ι} {p : List (Step α)}

def SlitGain (d : ι → Finset α) (w : ι → Refined) (perm : Finset α → Prop)
    (ord : List ι) (z : Guess ι) (b : Boundary ι α) (E : Finset ι) (ρ : ι → Bool)
    (v : α) (X : Finset α) (p : List (Step α)) : Prop :=
  let M := (slit d b E ρ v).model w perm
  Disjoint (d z.mark) X ∧ M.Passage ∅ X p ∧ M.Under (· < z.threshold ord) p ∧ M.price X < 0

theorem Guess.Exact.gain_iff (hg : z.Exact ord fac n q)
    (h : Within d b) (hd : Disjoint (d z.mark) X)
    (hp : ((slit d b E ρ v).model (weights ord fac n) perm).Passage ∅ X p) :
    let M := (slit d b E ρ v).model (weights ord fac n) perm
    SlitGain d (weights ord fac n) perm ord z b E ρ v X p ↔
      M.Under (· ≤ q) p ∧ M.price X < 0 := by
  intro M
  refine ⟨fun g => ⟨?_,g.2.2.2⟩,fun g => ⟨hd,hp,?_,g.2⟩⟩
  · intro a ha
    obtain ⟨_,hh,he,_⟩ := hp.mem ha
    have hc := hg.slit_step_cmp (E := E) (ρ := ρ) (perm := perm) (v := v)
      h hh.1 (hd.mono_right he)
    exact (hc.2.mp (g.2.2.1 a ha)).le
  intro a ha
  obtain ⟨_,hh,he,_⟩ := hp.mem ha
  have hc := hg.slit_step_cmp (E := E) (ρ := ρ) (perm := perm) (v := v)
    h hh.1 (hd.mono_right he)
  exact hc.2.mpr (lt_of_le_of_ne (g.1 a ha) hc.1)

theorem slit_protected [Fintype α] (ex : Expansion ds es d (weights ord fac n))
    (h : ∀ i ∈ E, c.omega (d i) ∨ c.tri (d i))
    (hp : ∀ ⦃X Y⦄, X ⊆ Y → perm Y → perm X)
    (hb : SlitBarriers c (refined ds es perm) (Held.model ds es perm c.U c.O) q D)
    (hg : z.Exact ord fac n q) :
    ¬ SlitGain d (weights ord fac n) perm ord z (c.boundary d) E ρ v X p := by
  rintro ⟨hd,ha,hh,ht⟩
  apply slit_safe (v := v) (ρ := ρ) ex h hp hb
  refine ⟨X,subset_univ _,⟨p,ha,?_⟩,by rwa [Price.zero]⟩
  intro a he
  obtain ⟨_,hx,hy,_⟩ := ha.mem he
  exact (hg.slit_step_cmp (E := E) (ρ := ρ) (perm := perm) (v := v)
    (c.within d) hx.1 (hd.mono_right hy)).2.mp (hh a he)

end Planar.Sweep.Local
end

-- Planar.FilterChain
section
/-!
# Optimal pieces at a minimum gap

The central portion of an extended reference comes from a wider
interval. Its successive departures must be compared with all
departures possible in that wider interval.
-/

namespace Planar.Sweep.Model
open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K]
    {M H : Model α K} {cap : K → Prop}
    {A B P S T U V W X Y Z L N : Finset α} {p q r u v : List (Step α)} {e : Step α}

variable [AddCommGroup K] [IsOrderedAddMonoid K]

theorem FixedOpt.chain_to_min (ho : M.FixedOpt S N (p ++ q))
    (hp : M.Passage S T p) (hq : M.Passage T N q) (hm : M.MinOn S T T)
    (hl : M.Laws) (hs : M.Separates S N) (hk : M.SeparateKeys S N) :
    M.GainChain N (fun _ => True) S T p := by
  generalize he : p.length = n
  induction n using Nat.strong_induction_on generalizing S p with
  | h n ih =>
    by_cases h : S = T
    · subst S
      rw [hp.empty_of_same]
      exact .nil _
    have ht : M.price T < M.price S := by
      have hh : S ⊂ T := ⟨hp.subset,fun he => h (Subset.antisymm hp.subset he)⟩
      exact lt_of_le_of_ne hm.le_left (Ne.symm (hs Subset.rfl hh hq.subset))
    obtain ⟨X,l,r,rfl,ha,hb,hx,h₀⟩ := hp.first_below le_rfl ht
    have hg : M.Departure S X l := ⟨ha,hx,h₀⟩
    rw [List.append_assoc] at ho
    have hf := hb.append hq
    have hh := ho.least_departure hg hf hl hs hk closedGoal_end
    have he' : r.length < n := by
      have hn : l ≠ [] := by
        intro he
        subst l
        cases ha
        exact lt_irrefl _ hx
      have := List.length_pos_iff.mpr hn
      rw [List.length_append] at he
      omega
    exact .cons hh (fun _ _ => trivial)
      (ih _ he' (ho.suffix ha hf) hb (hm.restrict ha.subset hb.subset Subset.rfl Subset.rfl)
        (hs.restrict ha.subset Subset.rfl) (hk.restrict ha.subset Subset.rfl) rfl)

theorem GainChain.finish_fixed (hc : M.GainChain N cap S T p)
    (ho : M.FixedOpt T N q) (hl : M.Laws) (hs : M.Separates S N)
    (hk : M.SeparateKeys S N) : M.FixedOpt S N (p ++ q) := by
  obtain ⟨l,h⟩ := (hc.passage.append ho.passage).exists_fixedOpt
  obtain ⟨r,rfl,hr⟩ := hc.initialSegment h hl hs hk
  rw [(ho.unique hr (hk.restrict hc.passage.subset Subset.rfl)).2]
  exact h

end Planar.Sweep.Model
end

-- Planar.FilterThreshold
section
/-!
# Prefixes before a threshold reference
-/

namespace Planar.Sweep.Model
open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K]
    {M H : Model α K} {cap : K → Prop}
    {A B P S T U V W X Y Z L N : Finset α} {p q r u v : List (Step α)} {e : Step α}
variable [AddCommGroup K] [IsOrderedAddMonoid K]

theorem GainChain.finish_threshold {R : Type*} [Preorder R] {π : K → R} {θ : R}
    (hp : M.GainChain N cap S T p) (hπ : Monotone π) (hq : M.Sorted T N (fun X => π (M.price X) < θ) Z q)
    (hf : ∀ a ∈ p, ¬ π (M.price a.1) < θ)
    (hl : M.Laws) (hs : M.Separates S N) (hk : M.SeparateKeys S N) :
    M.Sorted S N (fun X => π (M.price X) < θ) Z (p ++ q) := by
  induction hp with
  | nil => exact hq
  | @cons s u t a b hg hb hrest ih =>
    have hsu := hg.passage.subset
    have hs' := hs.restrict hsu (Subset.rfl (s := N))
    have hk' := hk.restrict hsu (Subset.rfl (s := N))
    have htail := ih hq (fun e he => hf e (List.mem_append_right _ he)) hs' hk'
    have hns : ¬ π (M.price s) < θ := by
      rcases hg.passage.start.next with he | ⟨e, he, he'⟩
      · exact (hg.departure.proper.2 (subset_of_eq he.symm)).elim
      · rw [← he']; exact hf e (List.mem_append_left _ he)
    obtain ⟨T, p, ho⟩ := M.exists_sorted (S := s) (N := N)
      (goal := fun X => π (M.price X) < θ)
      ⟨Z, _, htail.upper, hq.target, hg.passage.append htail.passage⟩
    have hne : s ≠ T := by
      intro he
      subst T
      exact hns ho.target
    obtain ⟨U, p₀, p₁, rfl, hg', ht'⟩ := ho.threshold_least hπ hne hl hs hk
    obtain ⟨hu, he⟩ := hg.unique hg' hk
    subst U
    subst p₀
    obtain ⟨ht, he⟩ := htail.unique ht' hk'
    subst T
    subst p₁
    rw [List.append_assoc]
    exact ho

end Planar.Sweep.Model
end

-- Planar.FilterRaise
section
/-!
# Moving actual least departures to a dearer price model
-/

namespace Planar.Sweep.Model
open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K]
    {M H : Model α K} {cap : K → Prop}
    {A B P S T U V W X Y Z L N : Finset α} {p q r u v : List (Step α)} {e : Step α}

structure Raises (M H : Model α K) : Prop where
  permit : ∀ F, M.permit F ↔ H.permit F
  cost : ∀ X Y, X ⊆ Y → M.step X Y ≤ H.step X Y

def MatchesOn (M H : Model α K) (S T : Finset α) :=
  ∀ ⦃X Y⦄, S ⊆ X → X ⊆ Y → Y ⊆ T → M.step X Y = H.step X Y

omit [DecidableEq α] in
theorem Raises.price (h : M.Raises H) (X : Finset α) : M.price X ≤ H.price X :=
  h.cost X X Subset.rfl

omit [DecidableEq α] [LinearOrder K] in
theorem MatchesOn.price (h : M.MatchesOn H S T) (hs : S ⊆ X) (ht : X ⊆ T) :
    M.price X = H.price X := h hs Subset.rfl ht

omit [DecidableEq α] [LinearOrder K] in
theorem MatchesOn.restrict (h : M.MatchesOn H S T) (hs : S ⊆ X) (ht : Y ⊆ T) :
    M.MatchesOn H X Y := fun _ _ ha hb hc => h (hs.trans ha) hb (hc.trans ht)

theorem Raises.reverse [Fintype α] (h : M.Raises H) : M.reverse.Raises H.reverse :=
  ⟨h.permit,fun _ _ he => h.cost _ _ (compl_subset_compl.mpr he)⟩

omit [LinearOrder K] in
theorem MatchesOn.reverse [Fintype α] (h : M.MatchesOn H S T) : M.reverse.MatchesOn H.reverse Tᶜ Sᶜ := by
  intro X Y ha hb hc
  apply h _ (compl_subset_compl.mpr hb)
  · simpa only [compl_compl] using compl_subset_compl.mpr ha
  simpa only [compl_compl] using compl_subset_compl.mpr hc

theorem LeastGain.raise (ho : M.LeastGain S N T p)
    (h : M.Raises H) (hm : M.MatchesOn H S T)
    (ht : T ⊆ U) (hu : U ⊆ N) : H.LeastGain S U T p := by
  have hp := ho.passage
  have he := hm.price Subset.rfl hp.subset
  refine ⟨hp.transfer (fun _ => (h.permit _).mp),ht,?_,?_⟩
  · rw [← he,← hm.price hp.subset Subset.rfl]
    exact ho.target
  intro V q hv hg hq hb
  obtain ⟨e,he',hne,hh⟩ := hb
  have ht' : M.price V < M.price S := (h.price V).trans_lt (hg.trans_eq he.symm)
  apply ho.best (hv.trans hu) ht' (hq.transfer (fun _ => (h.permit _).mpr))
  refine ⟨e,he',hne,?_⟩
  intro a ha hn
  obtain ⟨hl,hd,hz,_⟩ := hp.mem he'
  have hc : M.key e = H.key e := hm hl hd.1 hz
  exact (h.cost _ _ (hq.mem ha).2.1.1).trans_lt ((hh a ha hn).trans_eq hc.symm)

theorem GainChain.raise (ho : M.GainChain N cap S T p) (h : M.Raises H)
    (hm : M.MatchesOn H S T) (ht : T ⊆ U) (hu : U ⊆ N) :
    H.GainChain U (fun _ => True) S T p := by
  induction ho with
  | nil => exact .nil _
  | cons hg _ hh ih =>
    have h₁ := hg.passage.subset
    have h₂ := hh.passage.subset
    exact .cons (hg.raise h (hm.restrict Subset.rfl h₂) (h₂.trans ht) hu)
      (fun _ _ => trivial) (ih (hm.restrict h₁ Subset.rfl) ht)

end Planar.Sweep.Model
end

-- Planar.FilterPeak
section
/-!
# Optimality with a forced peak

An optimal competitor must use the exact same step as soon as the
threshold and key separation force that step. The two sides then have
independent optimality criteria.
-/

namespace Planar.Sweep.Model
open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K]
    {M H : Model α K} {cap : K → Prop}
    {A B P S T U V W X Y Z L N : Finset α} {p q r u v : List (Step α)} {e : Step α}

theorem sorted_of_peak {goal : Finset α → Prop}
    (hp : M.FixedOpt S e.1 p) (hq : M.Sorted e.2 N goal T q)
    (ht : e.1 ⊂ e.2) (hm : M.permit (e.2 \ e.1))
    (hk : M.SeparateKeys S N) (hu : M.Under (· ≤ M.key e) (p ++ e :: q))
    (hforce : ∀ U l, U ⊆ N → goal U → M.Passage S U l → ¬ M.Under (· < M.key e) l) :
    M.Sorted S N goal T (p ++ e :: q) := by
  have hh : M.Passage S T (p ++ e :: q) := hp.passage.append (.cons ht hm hq.passage)
  obtain ⟨U,l,ho⟩ := M.exists_sorted (goal := goal) (S := S) (N := N)
    ⟨T,_,hq.upper,hq.target,hh⟩
  have hb := ho.under hk (downward_le _) hq.upper hq.target ⟨_,hh,hu⟩
  have he : e ∈ l := by
    by_contra hn
    apply hforce U l ho.upper ho.target ho.passage
    intro a ha
    obtain ⟨h₁,h₂,h₃,_⟩ := ho.passage.mem ha
    refine lt_of_le_of_ne (hb _ ha) (fun h => hn ?_)
    rw [← hk h₁ h₂ (h₃.trans ho.upper) hp.passage.subset ht
      (hq.passage.subset.trans hq.upper) h]
    exact ha
  obtain ⟨a,b,rfl,ha,hb'⟩ := ho.passage.split_step he
  have hl := ho.initialSegment ha (.cons ht hm hb')
  have hr : M.Sorted e.2 N goal U b := by
    rw [show a ++ e :: b = (a ++ [e]) ++ b by simp] at ho
    exact ho.suffix (ha.append (.single ht hm)) hb'
  have h₁ := hp.unique hl (hk.restrict Subset.rfl (ht.1.trans
    (hq.passage.subset.trans hq.upper)))
  have h₂ := hq.unique hr (hk.restrict (hp.passage.subset.trans ht.1) Subset.rfl)
  rw [h₁.2,h₂.1,h₂.2]
  exact ho

end Planar.Sweep.Model
end

-- Planar.FilterSplice
section
/-!
# Splicing the two sides at the forced peak
-/

namespace Planar.Sweep.Model
open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K]
    {M H : Model α K} {cap : K → Prop}
    {A B P S T U V W X Y Z L N : Finset α} {p q r u v : List (Step α)} {e : Step α}
variable [AddCommGroup K] [IsOrderedAddMonoid K]
    {l : List (Step α)} {R : Type*} [LinearOrder R] {π : K → R} {θ : R}

theorem FixedOpt.shift_left [Fintype α]
    (ho : M.FixedOpt L X (l ++ p)) (hl : M.Passage L U l) (hp : M.Passage U X p)
    (hu : H.FixedOpt P U u) (hb : L ⊆ P) (hm : M.MinOn U X U)
    (hra : M.Raises H) (hmatch : M.MatchesOn H U X)
    (hM : M.Laws) (hS : M.Separates L X) (hK : M.SeparateKeys L X)
    (hH : H.Laws) (hs : H.Separates P X) (hk : H.SeparateKeys P X) :
    H.FixedOpt P X (u ++ p) := by
  have hr := ho.reverse
  rw [revPass_append] at hr
  have hc := hr.chain_to_min hp.reverse hl.reverse hm.reverse hM.reverse hS.reverse hK.reverse
  have ha := hc.raise hra.reverse hmatch.reverse hu.passage.reverse.subset
    (compl_subset_compl.mpr hb)
  simpa only [reverse_reverse,compl_compl,revPass_append,revPass_revPass] using
    (ha.finish_fixed hu.reverse hH.reverse hs.reverse hk.reverse).reverse

theorem FixedOpt.shift_right
    (ho : M.FixedOpt X T (q ++ r)) (hq : M.Passage X Y q) (hr : M.Passage Y T r)
    (hv : H.Sorted Y N (fun W => π (H.price W) < θ) Z v)
    (hb : N ⊆ T) (hm : M.MinOn X Y Y)
    (hf : ∀ a ∈ q, ¬ π (H.price a.1) < θ) (hπ : Monotone π)
    (hra : M.Raises H) (hmatch : M.MatchesOn H X Y)
    (hM : M.Laws) (hS : M.Separates X T) (hK : M.SeparateKeys X T)
    (hH : H.Laws) (hs : H.Separates X N) (hk : H.SeparateKeys X N) :
    H.Sorted X N (fun W => π (H.price W) < θ) Z (q ++ v) := by
  have hc := ho.chain_to_min hq hr hm hM hS hK
  have ha := hc.raise hra hmatch (hv.passage.subset.trans hv.upper) hb
  exact ha.finish_threshold hπ hv hf hH hs hk

end Planar.Sweep.Model
end

-- Planar.FilterShift
section
/-!
# The canonical extended order
-/

namespace Planar.Sweep.Model
open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K]
    {M H : Model α K} {cap : K → Prop}
    {A B P S T U V W X Y Z L N : Finset α} {p q r u v : List (Step α)} {e : Step α}
variable [AddCommGroup K] [IsOrderedAddMonoid K]
    {l : List (Step α)} {R : Type*} [LinearOrder R] {π : K → R} {θ : R}

omit [AddCommGroup K] [IsOrderedAddMonoid K] in
theorem Raises.force (h : M.Raises H) (hπ : Monotone π)
    (hp : M.price P = H.price P) (he : M.key e = H.key e)
    (hf : M.Fixed (· < M.key e) P N) (hu : U ⊆ N)
    (hg : π (H.price U) < π (H.price P)) (ho : H.Passage P U p) :
    ¬ H.Under (· < H.key e) p := by
  intro hb
  apply hf
  refine ⟨U,hu,⟨p,ho.transfer (fun _ => (h.permit _).mpr),?_⟩,?_⟩
  · intro a ha
    rw [he]
    exact (h.cost _ _ (ho.mem ha).2.1.1).trans_lt (hb a ha)
  rw [hp]
  exact (h.price U).trans_lt (lt_of_not_ge (fun hn => hg.not_ge (hπ hn)))

omit [AddCommGroup K] [IsOrderedAddMonoid K] in
theorem Refines.least_of_sorted {F : Model α R} (h : H.Refines F π)
    (hs : F.Separates P N)
    (ho : H.Sorted P N (fun W => π (H.price W) < π (H.price P)) Z p) :
    H.LeastGain P N Z p := by
  refine ⟨ho.passage,ho.upper,lt_of_not_ge (fun hn => ho.target.not_ge (h.mono hn)),?_⟩
  intro U q hu hg hq
  apply ho.best hu _ hq
  rw [h.price,h.price]
  exact (h.save hs Subset.rfl hq.subset hu).mp hg

theorem shiftmin [Fintype α] {F : Model α R}
    (ho : M.FixedOpt L e.1 (l ++ p)) (hl : M.Passage L U l) (hp : M.Passage U e.1 p)
    (ho' : M.FixedOpt e.2 T (q ++ r)) (hq : M.Passage e.2 Y q) (hr : M.Passage Y T r)
    (ht : e.1 ⊂ e.2) (he : M.permit (e.2 \ e.1))
    (hu : H.FixedOpt P U u)
    (hv : H.Sorted Y N (fun W => π (H.price W) < π (H.price P)) Z v)
    (hb : L ⊆ P) (hb' : N ⊆ T) (hm : M.MinOn U e.1 U) (hm' : M.MinOn e.2 Y Y)
    (hra : M.Raises H) (hmatch : M.MatchesOn H U Y)
    (hM : M.Laws) (hS : M.Separates L T) (hK : M.SeparateKeys L T)
    (hH : H.Laws) (href : H.Refines F π) (hs : F.Separates P N) (hk : H.SeparateKeys P N)
    (hf : ∀ a ∈ q, ¬ π (H.price a.1) < π (H.price P))
    (hc : H.Under (· ≤ H.key e) ((u ++ p) ++ e :: (q ++ v)))
    (hforce : ∀ W w, W ⊆ N → π (H.price W) < π (H.price P) → H.Passage P W w →
      ¬ H.Under (· < H.key e) w) :
    H.LeastGain P N Z ((u ++ p) ++ e :: (q ++ v)) := by
  have ha := hp.subset
  have ha' := hq.subset
  have h₁ := (hu.passage.subset.trans ha).trans ht.1
  have h₂ := ht.1.trans (ha'.trans (hv.passage.subset.trans hv.upper))
  have hs' := href.separates hs
  have hleft := ho.shift_left hl hp hu hb hm hra (hmatch.restrict Subset.rfl (ht.1.trans ha'))
    hM (hS.restrict Subset.rfl (h₂.trans hb')) (hK.restrict Subset.rfl (h₂.trans hb'))
    hH (hs'.restrict Subset.rfl h₂) (hk.restrict Subset.rfl h₂)
  have hright := ho'.shift_right hq hr hv hb' hm' hf href.mono hra
    (hmatch.restrict (ha.trans ht.1) Subset.rfl)
    hM (hS.restrict (hb.trans h₁) Subset.rfl) (hK.restrict (hb.trans h₁) Subset.rfl)
    hH (hs'.restrict h₁ Subset.rfl) (hk.restrict h₁ Subset.rfl)
  exact href.least_of_sorted hs
    (sorted_of_peak hleft hright ht ((hra.permit _).mp he) hk hc hforce)

end Planar.Sweep.Model
end

-- Planar.FilterModels
section
/-!
# The held and full comparison models on the three intervals
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α : Type*} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {L N P Q S T U W O X Y Z A B J : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α} {full : Bool}

def proofOrder (full : Bool) (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (l : List α) (s : Bool) (U O : Finset α) :=
  signed (proofModel full ds es perm U O) l s

theorem order_laws (full : Bool) (ds : Charges α) (es : Edges α)
    (hp : ∀ ⦃B C⦄, B ⊆ C → perm C → perm B) (l : List α) (s : Bool) (U O : Finset α) :
    (proofOrder full ds es perm l s U O).Laws := by
  cases full
  · exact signed_laws (Held.model_laws ds es hp U O) l s
  exact signed_laws (Full.model_laws ds es hp U O) l s

omit [Fintype α] in
theorem order_keys (full : Bool) (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (hl : ∀ a, a ∈ l) (s : Bool) (U O P N : Finset α) :
    (proofOrder full ds es perm l s U O).SeparateKeys P N := by
  intro a b _ ha _ _ hb _ he
  have hh := signed_inj (M := proofModel full ds es perm U O) hl s ha.1 hb.1 he
  exact Prod.ext hh.1 hh.2

omit [Fintype α] in
theorem order_raises (full : Bool) (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (l : List α) (s : Bool) (U O : Finset α) :
    (make ds es perm l s).Raises (proofOrder full ds es perm l s U O) := by
  refine ⟨fun _ => Iff.rfl,?_⟩
  intro X Y h
  have hd := Held.model_dom ds es perm U O h
  cases full
  · exact lex_le hd le_rfl
  exact lex_le (hd.trans (Full.model_dom ds es perm U O X Y)) le_rfl

omit [Fintype α] in
theorem order_above (full : Bool) (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (l : List α) (s : Bool) (U O : Finset α) :
    (proofOrder false ds es perm l s U O).Raises (proofOrder full ds es perm l s U O) := by
  refine ⟨fun _ => Iff.rfl,?_⟩
  intro X Y _
  cases full
  · exact le_rfl
  exact lex_le (Full.model_dom ds es perm U O X Y) le_rfl

omit [Fintype α] in
theorem order_center (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (l : List α) (s : Bool) (U O : Finset α) (hd : full = true → Disjoint T O) :
    (make ds es perm l s).MatchesOn (proofOrder full ds es perm l s U O) U T := by
  intro X Y hx h hy
  cases full
  · exact congrArg (fun z => toLex (z,siteCode l s X Y)) (Held.model_right ds es perm O hx h).symm
  exact congrArg (fun z => toLex (z,siteCode l s X Y))
    (Full.model_center ds es perm hx h ((hd rfl).mono_left hy)).symm

omit [Fintype α] in
theorem proof_left (full : Bool) (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (hd : Disjoint U O) (h : X ⊆ Y) (hy : Y ⊆ U) :
    (proofModel full ds es perm U O).step X Y =
      (refined ds es perm).delta O U + (refined ds es perm).step (X ∪ O) (Y ∪ O) := by
  rw [delta,sub_add_eq_add_sub,eq_sub_iff_add_eq]
  cases full
  · exact Held.model_left ds es perm hd h hy
  exact Full.model_left ds es perm hd h hy

end Planar.Sweep.Local
end

-- Planar.FilterAdjoin
section
/-!
# Adding a fixed set to every step of a passage
-/

namespace Planar.Sweep.Model
open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K]
    {M H : Model α K} {cap : K → Prop}
    {A B P S T U V W X Y Z L N : Finset α} {p q r u v : List (Step α)} {e : Step α}
variable {O : Finset α}

def adjoinStep (O : Finset α) (e : Step α) : Step α := (e.1 ∪ O,e.2 ∪ O)

omit [LinearOrder K] in
theorem Passage.adjoin (hp : M.Passage S T p) (hd : Disjoint T O) :
    M.Passage (S ∪ O) (T ∪ O) (p.map (adjoinStep O)) := by
  induction hp with
  | nil => exact .nil _
  | @cons s x t l he hm ht ih =>
    have hx := hd.mono_left ht.subset
    have hu : s ∪ O ⊂ x ∪ O := by
      refine ⟨union_subset_union_left he.1,fun h => he.2 ?_⟩
      exact fun _ ha => (mem_union.mp (h (mem_union_left _ ha))).resolve_right
        (disjoint_left.mp hx ha)
    have hw : (x ∪ O) \ (s ∪ O) = x \ s := by
      refine Subset.antisymm (join_move_subset _ _ _) ?_
      intro a ha
      obtain ⟨hb,hc⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨mem_union_left _ hb,notMem_union.mpr ⟨hc,disjoint_left.mp hx hb⟩⟩
    exact .cons hu (hw.symm ▸ hm) (ih hd)

omit [LinearOrder K] in
theorem Passage.strip (hp : M.Passage S T p) (hs : O ⊆ S) :
    ∃ q, p = q.map (adjoinStep O) ∧ M.Passage (S \ O) (T \ O) q := by
  induction hp with
  | nil => exact ⟨[],rfl,.nil _⟩
  | @cons s x t l he hm ht ih =>
    have hx := hs.trans he.1
    obtain ⟨q,rfl,hq⟩ := ih hx
    have hu : s \ O ⊂ x \ O := by
      refine ⟨sdiff_subset_sdiff he.1 Subset.rfl,fun h => he.2 ?_⟩
      intro a ha
      by_cases ho : a ∈ O
      · exact hs ho
      exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨ha,ho⟩))).1
    have hw : (x \ O) \ (s \ O) = x \ s := by
      refine Subset.antisymm (diff_move_subset _ _ _) ?_
      intro a ha
      obtain ⟨hb,hc⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hb,fun h => hc (hs h)⟩,fun h => hc (mem_sdiff.mp h).1⟩
    refine ⟨_,?_,.cons hu (hw.symm ▸ hm) hq⟩
    simp [adjoinStep,sdiff_union_of_subset hs,sdiff_union_of_subset hx]

theorem adjoin_inj (ha : Disjoint e.2 O) (ha' : e.1 ⊆ e.2)
    {b : Step α} (hb : Disjoint b.2 O) (hb' : b.1 ⊆ b.2)
    (hh : adjoinStep O e = adjoinStep O b) : e = b := by
  have hc : ∀ X Y : Finset α, Disjoint X O → Disjoint Y O → X ∪ O = Y ∪ O → X ⊆ Y := by
    intro X Y hx _ he a hu
    have ht : a ∈ X ∪ O := mem_union_left _ hu
    rw [he] at ht
    exact (mem_union.mp ht).resolve_right (disjoint_left.mp hx hu)
  have he := congrArg Prod.fst hh
  have he' := congrArg Prod.snd hh
  exact Prod.ext
    (Subset.antisymm (hc _ _ (ha.mono_left ha') (hb.mono_left hb') he)
      (hc _ _ (hb.mono_left hb') (ha.mono_left ha') he.symm))
    (Subset.antisymm (hc _ _ ha hb he') (hc _ _ hb ha he'.symm))

end Planar.Sweep.Model
end

-- Planar.FilterAdds
section
/-!
# Comparisons after adding a fixed set
-/

namespace Planar.Sweep.Model
open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K]
    {M H : Model α K} {cap : K → Prop}
    {A B P S T U V W X Y Z L N : Finset α} {p q r u v : List (Step α)} {e : Step α}
variable {O : Finset α} [AddCommGroup K] [IsOrderedAddMonoid K]
  {c : K} {goal goal' : Finset α → Prop}

structure Adds (M H : Model α K) (S N O : Finset α) (c : K) : Prop where
  permit : ∀ F, M.permit F ↔ H.permit F
  disjoint : Disjoint N O
  shift : ∀ ⦃X Y⦄, S ⊆ X → X ⊆ Y → Y ⊆ N →
    H.step (X ∪ O) (Y ∪ O) = c + M.step X Y

theorem Adds.better (h : M.Adds H S N O c) (hp : M.Passage S T p)
    (hq : M.Passage S U q) (ht : T ⊆ N) (hu : U ⊆ N)
    (hb : H.Better (q.map (adjoinStep O)) (p.map (adjoinStep O))) : M.Better q p := by
  obtain ⟨f,hf,hn,hh⟩ := hb
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
  refine ⟨e,he,fun ha => hn (List.mem_map_of_mem ha),?_⟩
  intro a ha hne
  obtain ⟨hl,hd,hr,_⟩ := hq.mem ha
  obtain ⟨hl',hd',hr',_⟩ := hp.mem he
  have hc := hh (adjoinStep O a) (List.mem_map_of_mem ha) (by
    intro hy
    obtain ⟨b,hb,hb'⟩ := List.mem_map.mp hy
    have hm := hp.mem hb
    have heq := adjoin_inj (h.disjoint.mono_left (hm.2.2.1.trans ht)) hm.2.1.1
      (h.disjoint.mono_left (hr.trans hu)) hd.1 hb'
    exact hne (heq ▸ hb))
  exact (add_lt_add_iff_left c).mp
    ((h.shift hl hd.1 (hr.trans hu)).symm.trans_lt
      (hc.trans_eq (h.shift hl' hd'.1 (hr'.trans ht))))

theorem Adds.sorted (h : M.Adds H S N O c) (ho : M.Sorted S N goal T p)
    (hg : ∀ X, S ⊆ X → X ⊆ N → (goal X ↔ goal' (X ∪ O))) :
    H.Sorted (S ∪ O) (N ∪ O) goal' (T ∪ O) (p.map (adjoinStep O)) := by
  have ht := h.disjoint.mono_left ho.upper
  have hs := ht.mono_left ho.passage.subset
  refine ⟨(ho.passage.adjoin ht).transfer (fun _ => (h.permit _).mp),
    union_subset_union_left ho.upper,(hg _ ho.passage.subset ho.upper).mp ho.target,?_⟩
  intro U q hu hgoal hq hb
  have h₁ : O ⊆ U := subset_union_right.trans hq.subset
  obtain ⟨r,rfl,hr⟩ := hq.strip (O := O) subset_union_right
  rw [show (S ∪ O) \ O = S by
    ext a
    by_cases ha : a ∈ O
    · simp [ha,disjoint_left.mp hs.symm ha]
    simp [ha]] at hr
  have hm := hr.transfer (fun _ => (h.permit _).mpr)
  have he : U \ O ⊆ N := fun _ h' =>
    (mem_union.mp (hu (mem_sdiff.mp h').1)).resolve_right (mem_sdiff.mp h').2
  exact ho.best he ((hg _ hr.subset he).mpr (by rwa [sdiff_union_of_subset h₁]))
    hm (h.better ho.passage hm ho.upper he hb)

theorem Adds.fixedOpt (h : M.Adds H S T O c) (ho : M.FixedOpt S T p) :
    H.FixedOpt (S ∪ O) (T ∪ O) (p.map (adjoinStep O)) := by
  refine h.sorted ho ?_
  intro X _ hx
  refine ⟨fun h => by rw [h],fun he => Subset.antisymm hx ?_⟩
  intro a ha
  have hv : a ∈ T ∪ O := mem_union_left _ ha
  rw [← he] at hv
  exact (mem_union.mp hv).resolve_right (disjoint_left.mp h.disjoint ha)

end Planar.Sweep.Model
end

-- Planar.FilterLift
section
/-!
# Restoring a child comparison in the parent coordinates
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α : Type*} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {L N P Q S T U W O X Y Z A B J : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α} {full : Bool}

lemma child_apart (O W : Finset α) : Disjoint (child O W) O :=
  disjoint_left.mpr fun _ h h' => mem_compl.mp h (mem_union_right _ h')

lemma child_plus (h : Disjoint X O) : child O X ∪ O = Xᶜ := by
  ext a
  by_cases ha : a ∈ O
  · simp [child,ha,disjoint_left.mp h.symm ha]
  simp [child,ha]

lemma child_in (h : child O U ⊆ X) : child O X ⊆ U := by
  intro a ha
  have hn := notMem_union.mp (mem_compl.mp ha)
  by_contra hu
  exact hn.1 (h (mem_compl.mpr (notMem_union.mpr ⟨hu,hn.2⟩)))

lemma child_price (full : Bool) (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (hd : Disjoint U O) (hx : child O U ⊆ X) (h : X ⊆ Y) (hy : Disjoint Y O) :
    (proofModel full ds es perm U O).step (child O Y) (child O X) =
    (refined ds es perm).delta O U + (refined ds es perm).step X Y := by
  have hs : child O Y ⊆ child O X := compl_subset_compl.mpr (union_subset_union_left h)
  rw [proof_left full ds es perm hd hs (child_in hx),child_plus hy,child_plus (hy.mono_left h),
    refined_reverse ds es perm]

def shiftCost (F : Model α Refined) (l : List α) (s : Bool) (U O : Finset α) : Signed :=
  toLex (F.delta O U, place 3 l (increment s O))

theorem adds_left (full : Bool) (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (l : List α) (s : Bool) (hd : Disjoint U O) (W : Finset α) :
    (make ds es perm l (!s)).Adds (proofOrder full ds es perm l s U O).reverse
      (child O U) (child O W) O (shiftCost (refined ds es perm) l (!s) U O) := by
  refine ⟨fun _ => Iff.rfl,child_apart _ _,?_⟩
  intro X Y hx h hy
  have he := (child_apart O W).mono_left hy
  apply congrArg toLex
  refine Prod.ext (child_price full ds es perm hd hx h he) ?_
  change siteCode l s (Y ∪ O)ᶜ (X ∪ O)ᶜ =
    place 3 l (increment (!s) O) + siteCode l (!s) X Y
  have ha := siteCode_reverse l (!s) (show X ∪ O ⊆ Y ∪ O from union_subset_union_left h)
  rw [Bool.not_not] at ha
  rw [ha,siteCode_shift l _ h he,add_comm]

theorem adds_right (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (l : List α) (s : Bool) (hd : Disjoint U O) (W : Finset α) :
    (make ds es perm l s).Adds (proofOrder true ds es perm l s U O)
      (child U O) (child U W) U (shiftCost (refined ds es perm) l s O U) := by
  refine ⟨fun _ => Iff.rfl,child_apart _ _,?_⟩
  intro X Y hx h hy
  have he := (child_apart U W).mono_left hy
  apply congrArg toLex
  refine Prod.ext ?_ ?_
  · exact (Full.model_reverse ds es perm U O (X ∪ U) (Y ∪ U)).symm.trans
      (child_price true ds es perm hd.symm hx h he)
  change siteCode l s (X ∪ U) (Y ∪ U) = place 3 l (increment s U) + siteCode l s X Y
  rw [siteCode_shift l _ h he,add_comm]

end Planar.Sweep.Local
end

-- Planar.FilterCap
section
/-!
# Transferring a cap and a goal to the restored order
-/

namespace Planar.Sweep.Model
open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K]
    {M H : Model α K} {cap : K → Prop}
    {A B P S T U V W X Y Z L N : Finset α} {p q r u v : List (Step α)} {e : Step α}
variable {O : Finset α} [AddCommGroup K] [IsOrderedAddMonoid K]
  {c : K} {goal goal' : Finset α → Prop}

omit [LinearOrder K] [IsOrderedAddMonoid K] in
theorem Adds.under (h : M.Adds H S N O c) (hp : M.Passage S T p)
    (ht : T ⊆ N) (hb : ∀ a ∈ p, cap (c + M.key a)) :
    H.Under cap (p.map (adjoinStep O)) := by
  intro b hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hl,hd,hr,_⟩ := hp.mem ha
  change cap (H.step (a.1 ∪ O) (a.2 ∪ O))
  rw [h.shift hl hd.1 (hr.trans ht)]
  exact hb a ha

omit [LinearOrder K] [IsOrderedAddMonoid K] in
theorem Adds.price (h : M.Adds H S N O c) (hl : S ⊆ X) (hr : X ⊆ N) :
    H.price (X ∪ O) = c + M.price X :=
  h.shift hl Subset.rfl hr

end Planar.Sweep.Model
end

-- Planar.FilterAux
section
/-!
# The actual auxiliary orders meet the two optimality conditions
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α : Type*} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {L N P Q S T U W O X Y Z A B J : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α} {full : Bool}
variable {k : Signed} {θ : Refined}

theorem left_opt (full : Bool) (hd : Disjoint U O) (hp : P ⊆ U)
    (hu : (make ds es perm l (!s)).FixedOpt (child O U) (child O P) u) :
    (proofOrder full ds es perm l s U O).FixedOpt P U (revPass (u.map (adjoinStep O))) := by
  have hh := (adds_left full ds es perm l s hd P).fixedOpt hu
  rw [child_plus hd,child_plus (hd.mono_left hp)] at hh
  simpa only [reverse_reverse,compl_compl] using hh.reverse

theorem left_price (full : Bool) (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (hd : Disjoint U O) (hp : P ⊆ U) :
    (proofModel full ds es perm U O).price P =
      (refined ds es perm).adjusted U O (child O P) := by
  rw [adjusted,price,proof_left full ds es perm hd Subset.rfl hp,child,
    price,refined_reverse]

theorem right_opt (hd : Disjoint U O) (hx : X ⊆ O) (ht : T ⊆ O)
    (hv : (make ds es perm l s).Sorted (child U O) (child U X)
      (fun W => (refined ds es perm).adjusted O U W < θ) (child U T) v) :
    (proofOrder true ds es perm l s U O).Sorted Oᶜ Xᶜ
      (fun W => (proofModel true ds es perm U O).price W < θ)
      Tᶜ (v.map (adjoinStep U)) := by
  have h := adds_right ds es perm l s hd X
  have hh := h.sorted (goal' := fun W => (proofModel true ds es perm U O).price W < θ)
    hv (by
      intro W hw he
      have hh := congrArg (fun z : Signed => (ofLex z).1) (h.price hw he)
      exact (congrArg (· < θ) (show (proofModel true ds es perm U O).price (W ∪ U) =
        (refined ds es perm).adjusted O U W from hh)).symm.to_iff)
  rw [child_plus hd.symm,child_plus (hd.symm.mono_left hx),child_plus (hd.symm.mono_left ht)] at hh
  exact hh

omit [Fintype α] in
theorem shifted_cap (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (l : List α) (s : Bool)
    (hh : (refined ds es perm).key e < (refined ds es perm).reset O U (ofLex k).1) :
    shiftCost (refined ds es perm) l s U O + (make ds es perm l s).key e < k := by
  apply lt_of_not_ge
  intro hn
  have hm := (make_refines ds es perm l s).mono hn
  apply hh.not_ge
  rw [reset,sub_le_iff_le_add,add_comm]
  exact hm

theorem left_under (full : Bool) (hd : Disjoint U O)
    (hu : (make ds es perm l (!s)).Passage (child O U) (child O P) u)
    (hh : let F := refined ds es perm
      F.Under (· < F.reset O U (ofLex k).1) u) :
    (proofOrder full ds es perm l s U O).Under (· < k) (revPass (u.map (adjoinStep O))) := by
  have h := (adds_left full ds es perm l s hd P).under (cap := (· < k)) hu Subset.rfl
    (fun a ha => shifted_cap ds es perm l (!s) (hh a ha))
  simpa only [reverse_reverse] using h.reverse

theorem right_under (hd : Disjoint U O)
    (hv : (make ds es perm l s).Passage (child U O) (child U T) v)
    (hh : let F := refined ds es perm
      F.Under (· < F.reset U O (ofLex k).1) v) :
    (proofOrder true ds es perm l s U O).Under (· < k) (v.map (adjoinStep U)) :=
  (adds_right ds es perm l s hd T).under hv Subset.rfl
    (fun a ha => shifted_cap ds es perm l s (hh a ha))

end Planar.Sweep.Local
end

-- Planar.FilterCenter
section
/-!
# Data from the central part of the true reference
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α : Type*} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {L N P Q S T U W O X Y Z A B J : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α} {full : Bool}

structure Central (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (l : List α) (s : Bool) (L B U Y : Finset α) (e : Step α)
    (p q : List (Step α)) : Prop where
  hered : ∀ ⦃D E⦄, D ⊆ E → perm E → perm D
  connected : Connects es
  pin : ∃ a : α, a ∈ L ∨ a ∉ B
  listed : ∀ a, a ∈ l
  valid : e.1 ⊂ e.2
  permit : perm (e.2 \ e.1)
  left : (make ds es perm l s).Passage U e.1 p
  right : (make ds es perm l s).Passage e.2 Y q
  physical :
    let M := make ds es perm l s
    ∃ a b, M.Passage L U a ∧ M.Passage Y B b ∧ M.FixedOpt L B ((a ++ p) ++ e :: (q ++ b))
  start : (make ds es perm l s).MinOn U e.1 U
  finish : (make ds es perm l s).MinOn e.2 Y Y
  peak :
    let M := make ds es perm l s
    M.Under (· ≤ M.key e) (p ++ e :: q)

namespace Central
variable (h : Central ds es perm l s L B U Y e p q)
include h

omit [Fintype α] in
theorem passage : (make ds es perm l s).Passage U Y (p ++ e :: q) :=
  h.left.append (.cons h.valid h.permit h.right)

omit [Fintype α] in
theorem bound : (ofLex ((make ds es perm l s).key e)).1 = (refined ds es perm).key e :=
  (make_refines ds es perm l s).step h.valid.1

omit [Fintype α] in
theorem peak_eq (hd : full = true → Disjoint Y O) :
    (make ds es perm l s).key e = (proofOrder full ds es perm l s U O).key e :=
  order_center ds es perm l s U O hd h.left.subset h.valid.1 h.right.subset

omit [Fintype α] in
theorem under (hd : full = true → Disjoint Y O)
    (hu : (proofOrder full ds es perm l s U O).Under (· < (make ds es perm l s).key e) u)
    (hv : (proofOrder full ds es perm l s U O).Under (· < (make ds es perm l s).key e) v) :
    let H := proofOrder full ds es perm l s U O
    H.Under (· ≤ H.key e) ((u ++ p) ++ e :: (q ++ v)) := by
  intro H
  have he : (make ds es perm l s).key e = H.key e := h.peak_eq hd
  rw [← he]
  have hc : H.Under (· ≤ (make ds es perm l s).key e) (p ++ e :: q) := by
    intro a ha
    obtain ⟨hl,ht,hr,_⟩ := h.passage.mem ha
    exact (order_center ds es perm l s U O hd hl ht.1 hr).symm.trans_le (h.peak _ ha)
  simp only [under_append,under_cons] at hc ⊢
  exact ⟨⟨fun _ ha => (hu _ ha).le,hc.1⟩,hc.2.1,hc.2.2,fun _ ha => (hv _ ha).le⟩

theorem force (hd : full = true → Disjoint Y O) (ho : Disjoint U O) (hp : P ⊆ U)
    (hf : (proofOrder false ds es perm l s U O).Fixed (· < (make ds es perm l s).key e) P N) :
    let H := proofOrder full ds es perm l s U O
    ∀ W w, W ⊆ N → (ofLex (H.price W)).1 < (ofLex (H.price P)).1 → H.Passage P W w →
      ¬ H.Under (· < H.key e) w := by
  intro H
  have he := h.peak_eq (O := O) (full := false) (by simp)
  have ht := he.symm.trans (h.peak_eq hd)
  rw [he] at hf
  have hh : (proofOrder false ds es perm l s U O).price P = H.price P := by
    apply congrArg (fun z => toLex (z,siteCode l s P P))
    exact (left_price false ds es perm ho hp).trans (left_price full ds es perm ho hp).symm
  intro W w hw hg hq
  exact (order_above full ds es perm l s U O).force
    (make_refines ds es perm l s).mono hh ht hf hw hg hq

end Central

end Planar.Sweep.Local
end

-- Planar.FilterCanonical
section
/-!
# Canonical extended order for actual charged models
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α : Type*} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {L N P Q S T U W O X Y Z A B J : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α} {full : Bool}

namespace Central
variable (h : Central ds es perm l s L B U Y e p q)
include h

omit [Fintype α] in
theorem separates (full : Bool) (ho : Disjoint U O) (hl : L ⊆ P) (hn : N ⊆ B) :
    (proofModel full ds es perm U O).Separates P N := by
  obtain ⟨a,ha⟩ := h.pin
  exact proof_separates full ds perm h.connected ho ⟨a,ha.imp (fun g => hl g) (mt (fun g => hn g))⟩

theorem canonical (hd : full = true → Disjoint Y O) (ho : Disjoint U O)
    (hl : L ⊆ P) (hp : P ⊆ U) (hn : N ⊆ B)
    (hfix : (proofOrder false ds es perm l s U O).Fixed (· < (make ds es perm l s).key e) P N)
    (hu : (proofOrder full ds es perm l s U O).FixedOpt P U u)
    (hv : (proofOrder full ds es perm l s U O).Sorted Y N
      (fun W => (proofModel full ds es perm U O).price W <
        (refined ds es perm).adjusted U O (child O P)) Z v)
    (hf : ∀ a ∈ q, (refined ds es perm).adjusted U O (child O P) ≤
      (refined ds es perm).price a.1)
    (hb : (proofOrder full ds es perm l s U O).Under (· < (make ds es perm l s).key e) u)
    (hb' : (proofOrder full ds es perm l s U O).Under (· < (make ds es perm l s).key e) v) :
    (proofOrder full ds es perm l s U O).LeastGain P N Z ((u ++ p) ++ e :: (q ++ v)) := by
  let M := make ds es perm l s
  let H := proofOrder full ds es perm l s U O
  let F := proofModel full ds es perm U O
  obtain ⟨a,b,ha,hb₀,hopt⟩ := h.physical
  have hp₁ := ha.append h.left
  have hp₂ := h.right.append hb₀
  have hm := order_center ds es perm l s U O hd
  have h₁ := hopt.initialSegment hp₁ (.cons h.valid h.permit hp₂)
  rw [show (a ++ p) ++ e :: (q ++ b) = ((a ++ p) ++ [e]) ++ (q ++ b) by simp] at hopt
  have h₂ := hopt.suffix (hp₁.append (.single h.valid h.permit)) hp₂
  have hsep := (make_refines ds es perm l s).separates
    (refined_separates ds perm h.connected h.pin)
  have he := left_price full ds es perm ho hp
  rw [← he] at hv
  have href : H.Refines F (fun z => (ofLex z).1) := signed_refines F l s
  refine shiftmin h₁ ha h.left h₂ h.right hb₀ h.valid h.permit hu hv hl hn
    h.start h.finish (order_raises full ds es perm l s U O) hm
    (make_laws ds es h.hered l s) hsep (make_keys ds es perm h.listed s L B)
    (order_laws full ds es h.hered l s U O) href (h.separates full ho hl hn)
    (order_keys full ds es perm h.listed s U O P N) ?_ (h.under hd hb hb') (h.force hd ho hp hfix)
  intro x hx
  obtain ⟨hl',he',hn',_⟩ := h.right.mem hx
  have heq := hm.price ((h.left.subset.trans h.valid.1).trans hl') (he'.1.trans hn')
  change ¬ (ofLex (H.price x.1)).1 < F.price P
  rw [he,← heq]
  exact (hf x hx).not_gt

end Central

end Planar.Sweep.Local
end

-- Planar.FilterComplete
section
/-!
# The certificate supplied by the comparison to the filtering tests
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α : Type*} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {L N P Q S T U W O X Y Z A B J : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α} {full : Bool}
variable {θ β : Refined} {D I E V : Finset α} {a b : List (Step α)}

structure Complete (full : Bool) (ds : Charges α) (es : Edges α) (perm : Finset α → Prop)
    (l : List α) (s : Bool) (U O P Z N : Finset α) (e : Step α) (p : List (Step α)) : Prop where
  separated : (proofModel full ds es perm U O).Separates P N
  gain : (proofOrder full ds es perm l s U O).LeastGain P N Z p
  under : (proofOrder full ds es perm l s U O).Under (· ≤ (make ds es perm l s).key e) p

namespace Complete
variable (h : Complete full ds es perm l s U O P Z N e p)
include h

omit [Fintype α] in
theorem departure : (proofModel full ds es perm U O).Departure P Z p :=
  (signed_refines _ l s).departure h.separated h.gain.upper h.gain.departure

omit [Fintype α] in
theorem cap :
    (proofModel full ds es perm U O).Under (· ≤ (refined ds es perm).key e) p :=
  fun _ ha => (make_refines ds es perm l s).mono (h.under _ ha)

theorem minimum (hp : ∀ ⦃D E⦄, D ⊆ E → perm E → perm D) :
    (proofModel full ds es perm U O).MinOn P Z Z := by
  have href := signed_refines (proofModel full ds es perm U O) l s
  exact href.minOn (h.gain.min_end (order_laws full ds es hp l s U O) (href.separates h.separated))

theorem before (hp : ∀ ⦃D E⦄, D ⊆ E → perm E → perm D) {f : Step α} (hf : f ∈ p) :
    (proofModel full ds es perm U O).MinOn P f.1 P := by
  have href := signed_refines (proofModel full ds es perm U O) l s
  have hs := href.separates (h.separated.restrict Subset.rfl h.gain.upper)
  exact href.minOn (h.gain.departure.min_before h.gain.fixedEnds
    (order_laws full ds es hp l s U O) hs hf)

end Complete

def extended (O U : Finset α) (u p : List (Step α)) (e : Step α) (q v : List (Step α)) :=
  (revPass (u.map (adjoinStep O)) ++ p) ++ e :: (q ++ v.map (adjoinStep U))

theorem Central.complete (h : Central ds es perm l s L B U Y e p q)
    (hd : full = true → Disjoint Y O) (ho : Disjoint U O)
    (hl : L ⊆ P) (hp : P ⊆ U) (hn : N ⊆ B)
    (hfix : (proofOrder false ds es perm l s U O).Fixed (· < (make ds es perm l s).key e) P N)
    (hu : Portion es ds perm l (!s) U O X e (child O P) u)
    (hv : (proofOrder full ds es perm l s U O).Sorted Y N
      (fun W => (proofModel full ds es perm U O).price W <
        (refined ds es perm).adjusted U O (child O P)) Z (v.map (adjoinStep U)))
    (hf : ∀ a ∈ q, (refined ds es perm).adjusted U O (child O P) ≤
      (refined ds es perm).price a.1)
    (hb : (proofOrder full ds es perm l s U O).Under (· < (make ds es perm l s).key e)
      (v.map (adjoinStep U))) :
    Complete full ds es perm l s U O P Z N e (extended O U u p e q v) := by
  have ha := left_under (k := (make ds es perm l s).key e) full ho hu.chain.passage (by
    intro F
    rw [h.bound]
    exact ((make_refines ds es perm l (!s)).under hu.chain.passage).mp hu.chain.under)
  refine ⟨h.separates full ho hl hn,h.canonical hd ho hl hp hn hfix
    (left_opt full ho hp hu.optimum) hv hf ha hb,?_⟩
  have hh := h.under hd ha hb
  rw [h.peak_eq hd]
  exact hh

end Planar.Sweep.Local
end

-- Planar.TreeLocalStage
section
/-!
# The active and terminal sites for the comparison of families

The data depend only on the true extended order. Its penultimate
and final states are H and Z. S consists of the active sites beyond
the central passage. The last group B and the unselected part F are
the two terminal sets.
-/

namespace Planar.Sweep.Local.Test

open Finset Demand
variable {α : Type} [DecidableEq α]

structure Stage (α : Type) [DecidableEq α] where
  c : Colors α
  full : Bool
  S : Finset α
  B : Finset α
  F : Finset α
  sb : Disjoint S B
  sf : Disjoint S F
  bf : Disjoint B F
  far : c.O = S ∪ B ∪ F
  held : full = false → S = ∅

namespace Stage
variable (a : Stage α)

def A := a.c.L ∪ a.S
def H := a.c.P ∪ a.A
def Z := a.H ∪ a.B

lemma S_far : a.S ⊆ a.c.O := by rw [a.far]; exact subset_union_left.trans subset_union_left
lemma B_far : a.B ⊆ a.c.O := by rw [a.far]; exact subset_union_right.trans subset_union_left
lemma F_far : a.F ⊆ a.c.O := by rw [a.far]; exact subset_union_right

lemma ps : Disjoint a.c.P a.S := a.c.po.mono_right a.S_far
lemma ls : Disjoint a.c.L a.S := a.c.lo.mono_right a.S_far
lemma pa : Disjoint a.c.P a.A := disjoint_union_right.mpr ⟨a.c.pl,a.ps⟩
lemma pb : Disjoint a.c.P a.B := a.c.po.mono_right a.B_far
lemma pf : Disjoint a.c.P a.F := a.c.po.mono_right a.F_far
lemma ab : Disjoint a.A a.B := disjoint_union_left.mpr ⟨a.c.lo.mono_right a.B_far,a.sb⟩
lemma af : Disjoint a.A a.F := disjoint_union_left.mpr ⟨a.c.lo.mono_right a.F_far,a.sf⟩
lemma hb : Disjoint a.H a.B := disjoint_union_left.mpr ⟨a.pb,a.ab⟩
lemma hf : Disjoint a.H a.F := disjoint_union_left.mpr ⟨a.pf,a.af⟩
lemma zf : Disjoint a.Z a.F := disjoint_union_left.mpr ⟨a.hf,a.bf⟩

lemma all (x : α) : x ∈ a.c.P ∨ x ∈ a.A ∨ x ∈ a.B ∨ x ∈ a.F := by
  have hh := a.c.sides x
  rw [a.far] at hh
  simpa only [A,mem_union,or_assoc] using hh

lemma sides (x : α) : x ∈ a.H ∨ x ∈ a.B ∨ x ∈ a.F := by
  simpa only [H,mem_union,or_assoc] using a.all x

lemma z_compl [Fintype α] : a.Zᶜ = a.F := by
  ext x
  rw [mem_compl]
  exact ⟨fun h => ((or_assoc.mpr (a.sides x)).resolve_left (mt mem_union.mpr h)),
    fun h => disjoint_left.mp a.zf.symm h⟩

lemma h_compl [Fintype α] : a.Hᶜ = a.B ∪ a.F := by
  ext x
  rw [mem_compl,mem_union]
  exact ⟨fun h => (a.sides x).resolve_left h,fun h => h.elim
    (fun hb => disjoint_left.mp a.hb.symm hb) (fun hf => disjoint_left.mp a.hf.symm hf)⟩

def Changed (E : Finset α) := ¬ Disjoint E a.c.U ∧ ¬ Disjoint E a.c.O

def AX (E : Finset α) :=
  if Disjoint E a.c.O then E ∩ a.c.L else if Disjoint E a.c.U then ∅ else E ∩ a.c.R

def AY (E : Finset α) :=
  if Disjoint E a.c.O then ∅ else if Disjoint E a.c.U then E ∩ (a.c.J ∪ a.S) else E ∩ a.S

def g := proofFee a.full a.c.U a.c.O

def reverseInc (D E X Y : Finset α) :=
  a.g E ((a.c.P ∪ D) \ Y) ((a.c.P ∪ D) \ X) - a.g E (a.c.P ∪ D) (a.c.P ∪ D)

def forwardInc (D E X Y : Finset α) :=
  a.g E ((a.H \ D) ∪ X) ((a.H \ D) ∪ Y) - a.g E (a.H \ D) (a.H \ D)

def deleteInc (D E : Finset α) := a.g E (a.Z \ D) (a.Z \ D) - a.g E a.Z a.Z

def groupInc (D E : Finset α) := fee E (a.B ∪ D) (a.B ∪ D) - fee E a.B a.B

end Stage

end Planar.Sweep.Local.Test
end

-- Planar.FilterShape
section
/-!
# The two observable parts of a proposal

The marked darts are observable from the ordinary entries of the
boundary. All active corners on a regular visit are identified using
just those darts, the breaks and the given near set.
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D}
  {k n : ℕ}

structure Shape (α D : Type) where
  L : Finset α
  marks : Set D

namespace Shape

variable (r : Shape α D)

def live (φ : Perm D) (q : Face φ) := ∃ d ∈ r.marks, face φ d = q

def future (φ : Perm D) (v : D → α) (B : Finset (Face φ)) (d : D) : Prop :=
  v d ∈ r.L ∧ r.live φ (face φ d) ∧ face φ d ∉ B

def coherent [Fintype D] (φ τ : Perm D) (v : D → α) (B : Finset (Face φ)) (k : ℕ) :=
  Setup φ τ (fun d => v d ∈ r.L) r.marks B k

noncomputable def exceptional (φ : Perm D) (B : Finset (Face φ)) [Fintype D] : Finset D :=
  univ.filter (fun d => d ∈ r.marks ∧ face φ d ∈ B)

theorem mem_exceptional [Fintype D] {B : Finset (Face φ)} :
    d ∈ r.exceptional φ B ↔ d ∈ r.marks ∧ face φ d ∈ B := by simp [exceptional]

theorem same_face (φ : Perm D) (d : D) : face φ (φ d) = face φ d :=
  Quotient.sound (orb_apply φ d)

theorem future_iff {q : Face φ} {B : Finset (Face φ)}
    (h : face φ d = q) (hl : r.live φ q) (hb : q ∉ B) :
    r.future φ v B d ↔ v d ∈ r.L :=
  ⟨And.left,fun hd => ⟨hd,h.symm ▸ hl,h.symm ▸ hb⟩⟩

end Shape

end Planar.Sweep.Filter
end

-- Planar.MachineCutPath
section
/-!
# Residual paths for unit-capacity directed cuts

Parallel arcs have separate labels. To select a path without searching over
all possible walks, discard each arc in a fixed order whenever reachability
survives. Every remaining arc is then indispensable. The remaining set is
exactly the set of labels on a trail, so flipping them reduces the outgoing
capacity of every separating cut by one.
-/

namespace Planar.Stack.Cut
open Relation
open scoped Classical
variable {V A : Type}

/-- An orientation, together with a chosen set of active arc labels. -/
structure Network (V A : Type) where
  src : V
  dst : V
  different : src ≠ dst
  tail : A → V
  head : A → V
  active : A → Prop

inductive Trail (u v : A → V) : V → V → List A → Prop
  | nil (s) : Trail u v s s []
  | cons (e : A) {t l} : Trail u v (v e) t l → Trail u v (u e) t (e :: l)

theorem Trail.suffix {u v : A → V} {s t : V} {l : List A} {e : A}
    (h : Trail u v s t l) (he : e ∈ l) : ∃ r, Trail u v (u e) t r ∧ List.Sublist r l := by
  induction h with
  | nil => simp at he
  | cons a h ih =>
    rcases List.mem_cons.mp he with he | he
    · subst a
      exact ⟨_, .cons e h, List.Sublist.refl _⟩
    · obtain ⟨r, hr, hs⟩ := ih he
      exact ⟨r, hr, hs.cons _⟩

def Arc (u v : A → V) (E : A → Prop) (s t : V) : Prop :=
  ∃ e, E e ∧ u e = s ∧ v e = t

theorem Trail.reach {u v : A → V} {s t : V} {l : List A} {E : A → Prop}
    (h : Trail u v s t l) (hen : ∀ e ∈ l, E e) : ReflTransGen (Arc u v E) s t := by
  induction h with
  | nil => exact .refl
  | cons a _ ih =>
    exact .head ⟨a, hen _ List.mem_cons_self, rfl, rfl⟩
      (ih fun b hb => hen b (List.mem_cons_of_mem _ hb))

theorem trail_of_reach {u v : A → V} {s t : V} {E : A → Prop}
    (h : ReflTransGen (Arc u v E) s t) :
    ∃ l, Trail u v s t l ∧ l.Nodup ∧ ∀ e ∈ l, E e := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .nil _, .nil, by simp⟩
  | head h _ ih =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    obtain ⟨l, hl, hn, ha⟩ := ih
    by_cases hmem : e ∈ l
    · obtain ⟨r, hr, hs⟩ := hl.suffix hmem
      exact ⟨r, hr, hn.sublist hs, fun a h => ha a (hs.subset h)⟩
    · refine ⟨e :: l, .cons e hl, List.nodup_cons.mpr ⟨hmem, hn⟩, ?_⟩
      intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact he
      · exact ha _ h

noncomputable def bit (p : Prop) : ℤ := if p then 1 else 0

theorem Trail.balance {u v : A → V} {s t : V} {l : List A}
    (h : Trail u v s t l) (hn : l.Nodup) (S : V → Prop) :
    ∑ e ∈ l.toFinset, (bit (S (u e)) - bit (S (v e))) = bit (S s) - bit (S t) := by
  induction h with
  | nil => simp
  | cons a h ih =>
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hne), ih hn]
    omega

namespace Network
variable (N : Network V A)

noncomputable def fromV (f : A → Prop) (e : A) : V := if f e then N.head e else N.tail e
noncomputable def toV (f : A → Prop) (e : A) : V := if f e then N.tail e else N.head e

def Route (f E : A → Prop) : Prop :=
  ReflTransGen (Arc (N.fromV f) (N.toV f) E) N.src N.dst

theorem route_mono {f E F : A → Prop} (h : N.Route f E) (le : E ≤ F) : N.Route f F := by
  obtain ⟨_, path, _, ha⟩ := trail_of_reach h
  exact path.reach fun a h => le a (ha a h)

def remove (E : A → Prop) (e a : A) : Prop := E a ∧ a ≠ e

noncomputable def trim (f E : A → Prop) (e : A) : A → Prop :=
  if N.Route f (remove E e) then remove E e else E

noncomputable def reduce (f : A → Prop) (l : List A) (E : A → Prop) : A → Prop :=
  l.foldl (N.trim f) E

theorem trim_le (f E : A → Prop) (e : A) : N.trim f E e ≤ E := by
  unfold trim
  split
  · exact fun _ h => h.1
  · exact le_rfl

theorem trim_route {f E : A → Prop} (h : N.Route f E) (e : A) :
    N.Route f (N.trim f E e) := by
  unfold trim
  split <;> assumption

theorem trim_essential (f E : A → Prop) (e : A) (he : N.trim f E e e) :
    ¬N.Route f (remove E e) := by
  intro h
  rw [trim, if_pos h] at he
  exact he.2 rfl

theorem reduce_le (f : A → Prop) (l : List A) (E : A → Prop) : N.reduce f l E ≤ E := by
  induction l generalizing E with
  | nil => exact le_rfl
  | cons a l ih => exact (ih (N.trim f E a)).trans (N.trim_le _ _ _)

theorem reduce_route (f : A → Prop) (l : List A) (E : A → Prop) (h : N.Route f E) :
    N.Route f (N.reduce f l E) := by
  induction l generalizing E with
  | nil => exact h
  | cons a l ih => exact ih _ (N.trim_route h a)

theorem reduce_essential (f : A → Prop) (l : List A) (E : A → Prop)
    (e : A) (hmem : e ∈ l) (he : N.reduce f l E e) :
    ¬N.Route f (remove (N.reduce f l E) e) := by
  induction l generalizing E with
  | nil => simp at hmem
  | cons a l ih =>
    rcases List.mem_cons.mp hmem with heq | hm
    · subst a
      have sub := N.reduce_le f l (N.trim f E e)
      intro h
      exact N.trim_essential f E e (sub e he)
        (N.route_mono h (fun a ha => ⟨N.reduce_le f (e :: l) E a ha.1, ha.2⟩))
    · exact ih (N.trim f E a) hm he

noncomputable def chosen (f : A → Prop) (l : List A) : A → Prop :=
  N.reduce f l N.active

theorem chosen_active (f : A → Prop) (l : List A) : N.chosen f l ≤ N.active :=
  N.reduce_le _ _ _

theorem chosen_trail (f : A → Prop) (l : List A) (full : ∀ a, a ∈ l)
    (h : N.Route f N.active) :
    ∃ r, Trail (N.fromV f) (N.toV f) N.src N.dst r ∧ r.Nodup ∧
      ∀ e, e ∈ r ↔ N.chosen f l e := by
  obtain ⟨r, hr, hn, ha⟩ := trail_of_reach (N.reduce_route f l N.active h)
  refine ⟨r, hr, hn, fun e => ⟨ha e, ?_⟩⟩
  intro he
  by_contra hne
  apply N.reduce_essential f l N.active e (full e) he
  exact hr.reach fun a hmem => ⟨ha _ hmem, by rintro rfl; exact hne hmem⟩

end Network
end Planar.Stack.Cut
end

-- Planar.MachineCutOpt
section
/-!
# Minimum directed cuts by arc reversal

A round reverses a trail when the sink is reachable. The invariant is an
equal decrease in the outgoing capacity of every source-sink cut. We get
both one minimizing cut and a description of *all* minimizing cuts by
forbidden residual crossings. The latter is useful for lexicographic
optimization without packing a vector into one large capacity.
-/

namespace Planar.Stack.Cut.Network
open Relation
open scoped Classical
variable {V A : Type} (N : Network V A)

def Separates (S : V → Prop) : Prop := S N.src ∧ ¬S N.dst

def outgoing (f : A → Prop) (S : V → Prop) (e : A) :=
  N.active e ∧ S (N.fromV f e) ∧ ¬S (N.toV f e)

def Closed (f : A → Prop) (S : V → Prop) : Prop := ∀ e, ¬N.outgoing f S e

noncomputable def cost (l : List A) (f : A → Prop) (S : V → Prop) : ℤ :=
  (l.toFinset.filter (N.outgoing f S)).card

theorem cost_nonneg (l : List A) (f : A → Prop) (S : V → Prop) : 0 ≤ N.cost l f S :=
  Int.natCast_nonneg _

theorem cost_le (l : List A) (f : A → Prop) (S : V → Prop) :
    N.cost l f S ≤ l.length :=
  Int.ofNat_le.mpr ((Finset.card_filter_le _ _).trans (List.toFinset_card_le _))

theorem closed_iff (l : List A) (full : ∀ a, a ∈ l) (f : A → Prop) (S : V → Prop) :
    N.Closed f S ↔ N.cost l f S = 0 := by
  simp [Closed, cost, Finset.filter_eq_empty_iff, full]

theorem closed_reach {f : A → Prop} {S : V → Prop} (h : N.Closed f S)
    {u v : V} (hr : ReflTransGen (Arc (N.fromV f) (N.toV f) N.active) u v) (hu : S u) :
    S v := by
  induction hr with
  | refl => exact hu
  | tail _ he ih =>
    obtain ⟨a, ha, rfl, rfl⟩ := he
    by_contra hn
    exact h a ⟨ha, ih, hn⟩

theorem cost_positive (l : List A) (full : ∀ a, a ∈ l) {f : A → Prop} {S : V → Prop}
    (hr : N.Route f N.active) (hs : N.Separates S) : 0 < N.cost l f S := by
  have hn : N.cost l f S ≠ 0 :=
    fun he => hs.2 (N.closed_reach ((N.closed_iff l full _ _).mpr he) hr hs.1)
  exact lt_of_le_of_ne (N.cost_nonneg _ _ _) hn.symm

def flip (f M : A → Prop) (e : A) : Prop := ¬(f e ↔ M e)

theorem delta (f M : A → Prop) (hm : M ≤ N.active) (S : V → Prop) (e : A) :
    bit (N.outgoing f S e) - bit (N.outgoing (flip f M) S e) =
      if M e then bit (S (N.fromV f e)) - bit (S (N.toV f e)) else 0 := by
  by_cases he : M e
  · have ha := hm e he
    by_cases hf : f e <;> by_cases ht : S (N.tail e) <;> by_cases hh : S (N.head e) <;>
      simp [outgoing, bit, fromV, toV, flip, he, ha, hf, ht, hh]
  · have ho : N.outgoing (flip f M) S e = N.outgoing f S e := by
      by_cases hf : f e <;> simp [outgoing, fromV, toV, flip, he, hf]
    rw [ho, if_neg he, sub_self]

theorem cost_sum (l : List A) (f : A → Prop) (S : V → Prop) :
    N.cost l f S = ∑ e ∈ l.toFinset, bit (N.outgoing f S e) := by
  unfold cost bit
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem flip_cost (l : List A) (full : ∀ a, a ∈ l)
    (f : A → Prop) (hr : N.Route f N.active) (S : V → Prop) (hs : N.Separates S) :
    N.cost l f S - N.cost l (flip f (N.chosen f l)) S = 1 := by
  obtain ⟨r, trail, nd, mem⟩ := N.chosen_trail f l full hr
  have he : l.toFinset.filter (N.chosen f l) = r.toFinset := by
    ext a
    simp [full, mem]
  rw [cost_sum, cost_sum, ← Finset.sum_sub_distrib]
  simp_rw [N.delta f _ (N.chosen_active f l)]
  rw [← Finset.sum_filter, he, trail.balance nd]
  simp [bit, hs.1, hs.2]

noncomputable def augment (l : List A) (f : A → Prop) : A → Prop :=
  if N.Route f N.active then flip f (N.chosen f l) else f

noncomputable def run (l : List A) (n : ℕ) := (N.augment l)^[n] (fun _ => False)

theorem flow_invariant (l : List A) (full : ∀ a, a ∈ l) (n : ℕ) :
    ∃ k : ℕ, (N.Route (N.run l n) N.active → k = n) ∧
      ∀ S, N.Separates S → N.cost l (fun _ => False) S = k + N.cost l (N.run l n) S := by
  induction n with
  | zero => exact ⟨0, fun _ => rfl, fun _ _ => (zero_add _).symm⟩
  | succ n ih =>
    obtain ⟨k, hk, hc⟩ := ih
    have hu : N.run l (n + 1) = N.augment l (N.run l n) := Function.iterate_succ_apply' _ _ _
    rw [hu, augment]
    split
    next hr =>
      obtain rfl := hk hr
      refine ⟨_, fun _ => rfl, ?_⟩
      intro S hS
      have := N.flip_cost l full _ hr S hS
      rw [hc S hS]
      omega
    next hn => exact ⟨k, fun hr => (hn hr).elim, hc⟩

noncomputable def final (l : List A) := N.run l l.length

theorem blocked (l : List A) (full : ∀ a, a ∈ l) : ¬N.Route (N.final l) N.active := by
  intro hr
  obtain ⟨k, hk, hc⟩ := N.flow_invariant l full l.length
  have hs : N.Separates (fun v => v = N.src) := ⟨rfl, Ne.symm N.different⟩
  have hp := N.cost_positive l full hr hs
  have hle := N.cost_le l (fun _ => False) (fun v => v = N.src)
  have he := hc _ hs
  have := hk hr
  unfold final at hp
  omega

def side (l : List A) : V → Prop :=
  ReflTransGen (Arc (N.fromV (N.final l)) (N.toV (N.final l)) N.active) N.src

theorem side_closed (l : List A) : N.Closed (N.final l) (N.side l) := by
  rintro e ⟨ha, h, hn⟩
  exact hn (h.tail ⟨e, ha, rfl, rfl⟩)

theorem side_separates (l : List A) (full : ∀ a, a ∈ l) : N.Separates (N.side l) :=
  ⟨.refl, N.blocked l full⟩

def Minimum (l : List A) (S : V → Prop) : Prop :=
  N.Separates S ∧ ∀ T, N.Separates T →
    N.cost l (fun _ => False) S ≤ N.cost l (fun _ => False) T

theorem minimum_iff (l : List A) (full : ∀ a, a ∈ l) (S : V → Prop) :
    N.Minimum l S ↔ N.Separates S ∧ N.Closed (N.final l) S := by
  have hzero := (N.closed_iff l full _ _).mp (N.side_closed l)
  have hsep := N.side_separates l full
  obtain ⟨k, _, hc⟩ := N.flow_invariant l full l.length
  rw [N.closed_iff l full]
  unfold final at hzero ⊢
  constructor
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    have h := hm _ hsep
    rw [hc _ hs, hc _ hsep, hzero] at h
    have := N.cost_nonneg l (N.run l l.length) S
    omega
  · rintro ⟨hs, he⟩
    refine ⟨hs, ?_⟩
    intro T ht
    rw [hc _ hs, hc _ ht, he]
    exact add_le_add_right (N.cost_nonneg _ _ _) _

theorem side_minimum (l : List A) (full : ∀ a, a ∈ l) : N.Minimum l (N.side l) :=
  (N.minimum_iff l full _).mpr ⟨N.side_separates l full, N.side_closed _⟩

end Planar.Stack.Cut.Network
end

-- Planar.MachineBarrier
section
/-!
# Directed cut optimization with hard implications

A constraint `R u v` forbids a cut containing u but omitting v. It is
implemented by one more parallel arc than the entire ordinary capacity.
The final residual implications describe the full set of best legal
cuts and can therefore be used in a later optimization.
-/

namespace Planar.Stack.Cut
open scoped Classical
variable {V A : Type}

def Respects (R : V → V → Prop) (P : V → Prop) : Prop :=
  ∀ u v, R u v → P u → P v

abbrev Augmented (V A : Type) (n : ℕ) := A ⊕ ((V × V) × Fin (n+1))

namespace Network
variable (N : Network V A) (R : V → V → Prop)

def enforce (n : ℕ) : Network V (Augmented V A n) where
  src := N.src
  dst := N.dst
  different := N.different
  tail := Sum.elim N.tail (fun a => a.1.1)
  head := Sum.elim N.head (fun a => a.1.2)
  active := Sum.elim N.active (fun a => R a.1.1 a.1.2)

def Best (l : List A) (P : V → Prop) : Prop :=
  N.Separates P ∧ Respects R P ∧ ∀ Q, N.Separates Q → Respects R Q →
    N.cost l (fun _ => False) P ≤ N.cost l (fun _ => False) Q

def feasible : Prop := ∃ Q, N.Separates Q ∧ Respects R Q

variable (l : List A) (L : List (Augmented V A l.length))
    (full : ∀ a, a ∈ l) (all : ∀ a, a ∈ L)

noncomputable def charged (N : Network V A) (l : List A) (P : V → Prop) : Finset A :=
  l.toFinset.filter (N.outgoing (fun _ => False) P)

theorem mem_charged (N : Network V A) (l : List A) (full : ∀ a, a ∈ l)
    (P : V → Prop) (a : A) :
    a ∈ N.charged l P ↔ N.active a ∧ P (N.tail a) ∧ ¬P (N.head a) := by
  simp [charged, full, outgoing, fromV, toV]

include full all in
theorem enforce_cost {P : V → Prop} (hp : Respects R P) :
    (N.enforce R l.length).cost L (fun _ => False) P = N.cost l (fun _ => False) P := by
  let src := N.charged l P
  let dst := (N.enforce R l.length).charged L P
  have he : dst = src.image Sum.inl := by
    ext a
    rw [mem_charged _ _ all]
    rcases a with a | ⟨⟨u,v⟩,k⟩
    · simp [src, enforce, mem_charged _ _ full]
    · constructor
      · rintro ⟨hr, hu, hv⟩
        exact (hv (hp u v hr hu)).elim
      · simp
  change (dst.card : ℤ) = src.card
  rw [he, Finset.card_image_of_injective _ Sum.inl_injective]

include all in
theorem enforce_penalty {P : V → Prop} (hp : ¬ Respects R P) :
    (l.length : ℤ) < (N.enforce R l.length).cost L (fun _ => False) P := by
  unfold Respects at hp
  push Not at hp
  obtain ⟨u,v,hr,hu,hv⟩ := hp
  let f := fun k : Fin (l.length+1) => (Sum.inr ((u,v),k) : Augmented V A l.length)
  apply Int.ofNat_lt.mpr
  rw [← Nat.succ_le_iff, ← Fintype.card_fin l.length.succ, ← Finset.card_univ]
  change (Finset.univ : Finset (Fin (l.length+1))).card ≤ ((N.enforce R l.length).charged L P).card
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro k _
    exact (mem_charged _ _ all _ _).mpr ⟨hr, hu, hv⟩
  · intro a _ b _ he
    exact (Prod.mk.inj (Sum.inr.inj he)).2

include full all in
theorem enforce_iff (hf : N.feasible R) (P : V → Prop) :
    (N.enforce R l.length).Minimum L P ↔ N.Best R l P := by
  constructor
  · rintro ⟨hp, ht⟩
    obtain ⟨Q,hq,hr⟩ := hf
    have hk : Respects R P := by
      by_contra hn
      have h := ht Q hq
      rw [N.enforce_cost R l L full all hr] at h
      exact (N.enforce_penalty R l L all hn).not_ge (h.trans (N.cost_le _ _ _))
    refine ⟨hp, hk, fun Q hq hr => ?_⟩
    have h := ht Q hq
    rwa [N.enforce_cost R l L full all hk, N.enforce_cost R l L full all hr] at h
  · rintro ⟨hp,hk,ht⟩
    refine ⟨hp, fun Q hq => ?_⟩
    rw [N.enforce_cost R l L full all hk]
    by_cases hr : Respects R Q
    · rw [N.enforce_cost R l L full all hr]
      exact ht Q hq hr
    · exact (N.cost_le _ _ _).trans (N.enforce_penalty R l L all hr).le

include full all in
theorem best_side (hf : N.feasible R) : N.Best R l ((N.enforce R l.length).side L) :=
  (N.enforce_iff R l L full all hf _).mp ((N.enforce R l.length).side_minimum L all)

def residual (N : Network V A) (l : List A) : V → V → Prop :=
  Arc (N.fromV (N.final l)) (N.toV (N.final l)) N.active

theorem residual_iff (N : Network V A) (l : List A) (full : ∀ a, a ∈ l) (P : V → Prop) :
    N.Minimum l P ↔ N.Separates P ∧ Respects (N.residual l) P := by
  rw [N.minimum_iff _ full]
  apply and_congr_right
  intro _
  constructor
  · rintro h _ _ ⟨e, he, rfl, rfl⟩ hu
    by_contra hv
    exact h e ⟨he, hu, hv⟩
  · rintro h e ⟨he, hu, hv⟩
    exact hv (h _ _ ⟨e, he, rfl, rfl⟩ hu)

include full all in
theorem best_iff (hf : N.feasible R) (P : V → Prop) :
    N.Best R l P ↔ N.Separates P ∧ Respects ((N.enforce R l.length).residual L) P :=
  (N.enforce_iff R l L full all hf P).symm.trans ((N.enforce R l.length).residual_iff L all _)

end Network
end Planar.Stack.Cut
end

-- Planar.MachineImplication
section
/-!
# Lexicographic refinements of a directed minimum cut

The full set of minimum cuts is described by residual implications.
To prefer another set of implications, add them whenever some previous
solution still satisfies them. A single reachability test suffices.
Processing the most significant digit first gives exact positional
minimization, including for codes too large to represent in unary.
-/

namespace Planar.Stack.Cut
open Relation
open scoped Classical
variable {V A : Type} {s t : V} {R S : V → V → Prop} {P : V → Prop}

def Legal (s t : V) (R : V → V → Prop) (P : V → Prop) : Prop :=
  (P s ∧ ¬P t) ∧ Respects R P

def Possible (s t : V) (R : V → V → Prop) := ¬ReflTransGen R s t

theorem Possible.side (h : Possible s t R) : Legal s t R (ReflTransGen R s) :=
  ⟨⟨.refl,h⟩,fun _ _ he hu => hu.tail he⟩

theorem Legal.possible (h : Legal s t R P) : Possible s t R := by
  intro hr
  obtain ⟨⟨hs,ht⟩,hp⟩ := h
  apply ht
  clear ht
  induction hr with
  | refl => exact hs
  | tail _ he ih => exact hp _ _ he ih

def combine (R S : V → V → Prop) (a b : V) := R a b ∨ S a b

theorem legal_combine :
    Legal s t (combine R S) P ↔ Legal s t R P ∧ Respects S P := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨⟨h,fun a b e => hh a b (.inl e)⟩,fun a b e => hh a b (.inr e)⟩
  · rintro ⟨⟨h,hr⟩,hs⟩
    exact ⟨h,fun a b he => he.elim (hr a b) (hs a b)⟩

noncomputable def insist (s t : V) (R S : V → V → Prop) :=
  if Possible s t (combine R S) then combine R S else R

noncomputable def loss (S : V → V → Prop) (P : V → Prop) : ℤ :=
  if Respects S P then 0 else 1

theorem loss_bounds (S : V → V → Prop) (P : V → Prop) : 0 ≤ loss S P ∧ loss S P ≤ 1 := by
  unfold loss
  split <;> decide

theorem Possible.insist (h : Possible s t R) (S : V → V → Prop) :
    Possible s t (Cut.insist s t R S) := by
  unfold Cut.insist
  split <;> assumption

theorem legal_insist :
    Legal s t (insist s t R S) P ↔ Legal s t R P ∧
      ∀ Q, Legal s t R Q → loss S P ≤ loss S Q := by
  unfold insist
  split
  next h =>
    rw [legal_combine]
    have hs := (legal_combine.mp h.side).2
    constructor
    · rintro ⟨hp,hr⟩
      refine ⟨hp, fun Q _ => ?_⟩
      rw [loss,if_pos hr]
      exact (loss_bounds S Q).1
    · rintro ⟨hp,hm⟩
      refine ⟨hp,?_⟩
      by_contra hn
      have hh := hm _ (legal_combine.mp h.side).1
      simp [loss,hn,hs] at hh
  next h =>
    refine ⟨fun hp => ⟨hp,?_⟩,And.left⟩
    intro Q hq
    have hn : ¬ Respects S Q := fun hs => h (legal_combine.mpr ⟨hq,hs⟩).possible
    rw [show loss S Q = 1 by simp [loss,hn]]
    exact (loss_bounds S P).2

noncomputable def greedy (s t : V) (R : V → V → Prop) (f : A → V → V → Prop) (l : List A) :=
  l.foldr (fun a r => insist s t r (f a)) R

noncomputable def key (r : ℤ) (f : A → V → V → Prop) (l : List A) (P : V → Prop) :=
  Demand.place r l (fun a => loss (f a) P)

theorem Possible.greedy (h : Possible s t R) (f : A → V → V → Prop) (l : List A) :
    Possible s t (Cut.greedy s t R f l) := by
  induction l with
  | nil => exact h
  | cons a _ ih => exact ih.insist (f a)

private theorem place_lt {r u v : ℤ} (hr : 2 ≤ r) (hu : u < v)
    (S : V → V → Prop) (P Q : V → Prop) :
    loss S P + r * u < loss S Q + r * v := by
  have he := mul_le_mul_of_nonneg_left (show u + 1 ≤ v by omega) (show 0 ≤ r by omega)
  rw [mul_add,mul_one] at he
  have := (loss_bounds S P).2
  have := (loss_bounds S Q).1
  omega

theorem legal_greedy {r : ℤ} (hr : 2 ≤ r) (f : A → V → V → Prop) (l : List A) :
    Legal s t (greedy s t R f l) P ↔
      Legal s t R P ∧ ∀ Q, Legal s t R Q → key r f l P ≤ key r f l Q := by
  induction l generalizing P with
  | nil =>
    change Legal s t R P ↔ Legal s t R P ∧ ∀ Q, Legal s t R Q → (0 : ℤ) ≤ 0
    exact ⟨fun hp => ⟨hp,fun _ _ => le_rfl⟩,And.left⟩
  | cons a l ih =>
    change Legal s t (insist s t (greedy s t R f l) (f a)) P ↔
      Legal s t R P ∧ ∀ Q, Legal s t R Q →
        loss (f a) P + r * key r f l P ≤ loss (f a) Q + r * key r f l Q
    rw [legal_insist,ih]
    constructor
    · rintro ⟨⟨hp,hm⟩,ht⟩
      refine ⟨hp,fun Q hq => ?_⟩
      rcases lt_or_eq_of_le (hm Q hq) with hlt | he
      · exact (place_lt hr hlt _ P Q).le
      · rw [he]
        exact add_le_add_left (ht Q (ih.mpr ⟨hq,fun M h => he ▸ hm M h⟩)) _
    · rintro ⟨hp,hm⟩
      have hmin (Q) (hq : Legal s t R Q) : key r f l P ≤ key r f l Q := by
        by_contra! hlt
        exact (place_lt hr hlt _ Q P).not_ge (hm Q hq)
      refine ⟨⟨hp,hmin⟩,fun Q hq => ?_⟩
      obtain ⟨h₁,h₂⟩ := ih.mp hq
      have e := le_antisymm (hmin Q h₁) (h₂ P hp)
      have := hm Q h₁
      rw [e] at this
      exact le_of_add_le_add_right this

end Planar.Stack.Cut
end

-- Planar.Machine
section
/-!
# Finite control with word stacks

The input stream is read only. The output stream can only be extended on the right.
Stack tops, along with the next input bit, are the only unbounded storage accessible
to a branch. All stacks can be edited in the same step. Popping an empty stack or
reading past the end of the input is allowed.

Each source step takes exactly two steps of the simultaneous machine from the target.
One tape per stack suffices. The head scans the first letter, with the remaining
letters to the right. A push moves the head left and writes on the second transition.
A pop erases the top and moves right. No alphabet symbols are reserved as sentinels.
-/

namespace Planar.Stack
open OMA.S_b2_tcs_0771 Turing

variable {Q ι Γ : Type}

/-- An edit acts on one stack, with the first list element at the top. -/
inductive Edit (Γ : Type)
  | keep
  | pop
  | push (a : Γ)
  | put (a : Γ)
  deriving DecidableEq

/-- Writing to an empty stack creates its first cell. -/
def Edit.act : Edit Γ → List Γ → List Γ
  | .keep, w => w
  | .pop, w => w.tail
  | .push a, w => a :: w
  | .put a, w => a :: w.tail

structure View (ι Γ : Type) where
  input : Option Bool
  top : ι → Option Γ

structure Effect (ι Γ : Type) where
  consume : Bool := false
  work : ι → Edit Γ := fun _ => .keep
  emit : Option Bool := none

structure Store (ι Γ : Type) where
  input : List Bool
  work : ι → List Γ
  output : List Bool

theorem Store.ext {s t : Store ι Γ}
    (hi : s.input = t.input) (hw : s.work = t.work)
    (ho : s.output = t.output) : s = t := by
  cases s
  cases t
  simp_all

def Store.initial (x : List Bool) : Store ι Γ := ⟨x, fun _ => [], []⟩

def Store.view (s : Store ι Γ) : View ι Γ := ⟨s.input.head?, fun i => (s.work i).head?⟩

def Store.act (s : Store ι Γ) (a : Effect ι Γ) : Store ι Γ where
  input := if a.consume then s.input.tail else s.input
  work := fun i => (a.work i).act (s.work i)
  output := s.output ++ a.emit.toList

@[simp] theorem Store.act_empty (s : Store ι Γ) : s.act {} = s := by
  simp [Store.act, Edit.act]

/-- A transition can update storage on the same step as it halts. -/
structure Program (Q ι Γ : Type) where
  start : Q
  table : Q → View ι Γ → Option Q × Effect ι Γ

abbrev State (Q ι Γ : Type) := Option Q × Store ι Γ

namespace Program

def step (p : Program Q ι Γ) : State Q ι Γ → State Q ι Γ
  | (none, s) => (none, s)
  | (some q, s) =>
    let a := p.table q s.view
    (a.1, s.act a.2)

def run (p : Program Q ι Γ) (x : List Bool) (t : ℕ) : State Q ι Γ :=
  p.step^[t] (some p.start, Store.initial x)

theorem halting_mono (p : Program Q ι Γ) {x : List Bool} {t u : ℕ} {s : Store ι Γ}
    (h : p.run x t = (none, s)) (le : t ≤ u) : p.run x u = (none, s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  unfold run at *
  rw [Nat.add_comm, Function.iterate_add_apply, h]
  exact Function.iterate_fixed (f := p.step) (x := (none, s)) rfl d

end Program

/-! ## Tape representations -/

namespace TapeCode

def word (l r : List Bool) : Tape (Option Bool) :=
  Tape.mk₂ (l.reverse.map some) (r.map some)

theorem word_right (l r : List Bool) (b : Bool) :
    (word l (b :: r)).move .right = word (l ++ [b]) r := by
  simp [word, Tape.mk₂]

theorem word_nth (l r : List Bool) (i : ℤ) :
    (word l r).nth i = (bitTape (l ++ r)).nth (l.length + i) := by
  induction l using List.reverseRecOn generalizing r i with
  | nil => simp [word, bitTape, Tape.mk₁]
  | append_singleton l b ih =>
    rw [← word_right, Tape.move_right_nth, ih]
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton,
      Int.natCast_add, Int.natCast_one]
    rw [add_assoc, add_comm (1 : ℤ)]

def rightIf (c : Bool) : Option Dir := if c then some .right else none

theorem input_head (l r : List Bool) : (word l r).head = r.head? := by cases r <;> rfl

theorem input_shift (l r : List Bool) (c : Bool) :
    shift (word l r) (rightIf (c && r.head?.isSome)) =
      word (l ++ if c then r.head?.toList else []) (if c then r.tail else r) := by
  cases c
  · simp [rightIf, shift]
  · cases r
    · simp [rightIf, shift, word, Tape.mk₂]
    · simp [rightIf, shift, word_right]

@[simp] theorem blank_cell {α : Type} :
    ListBlank.mk [(none : Option α)] = ListBlank.mk [] :=
  ListBlank.cons_head_tail (ListBlank.mk ([] : List (Option α)))

theorem output_shift (l : List Bool) (b : Option Bool) :
    shift ((word l []).write b) (rightIf b.isSome) = word (l ++ b.toList) [] := by
  cases b
  · simp [rightIf, shift, word, Tape.mk₂]
  · simp [rightIf, shift, word, Tape.mk₂]

theorem output_pos (l : List Bool) (b : Option Bool) :
    (l.length : ℤ) + displacement (rightIf b.isSome) = (l ++ b.toList).length := by
  cases b <;> simp [rightIf, displacement]

end TapeCode

variable [Finite ι] [Finite Γ] [Finite Q]

noncomputable section

namespace TapeCode

/-- A stack contains no symbols to the left of the head. -/
def stack (w : List Γ) : Tape (Option (Fin (Nat.card Γ))) :=
  Tape.mk₁ (w.map fun a => some (Finite.equivFin Γ a))

private theorem default_none {α : Type} : (default : Option α) = none := rfl

theorem stack_head (w : List Γ) :
    (stack w).head.map (Finite.equivFin Γ).symm = w.head? := by
  cases w <;> simp [stack, Tape.mk₁, Tape.mk₂, default_none]

def firstWrite (a : Edit Γ) (b : Option (Fin (Nat.card Γ))) : Option (Fin (Nat.card Γ)) :=
  match a with
  | .pop => none
  | .put x => some (Finite.equivFin Γ x)
  | _ => b

def direction : Edit Γ → Option Dir
  | .push _ => some .left
  | .pop => some .right
  | _ => none

def pending : Edit Γ → Option Γ
  | .push a => some a
  | _ => none

def secondWrite (a : Option Γ) (b : Option (Fin (Nat.card Γ))) : Option (Fin (Nat.card Γ)) :=
  match a with
  | some x => some (Finite.equivFin Γ x)
  | none => b

def firstEdit (w : List Γ) (a : Edit Γ) : Tape (Option (Fin (Nat.card Γ))) :=
  shift ((stack w).write (firstWrite a (stack w).head)) (direction a)

theorem stack_act (w : List Γ) (a : Edit Γ) :
    (firstEdit w a).write (secondWrite (pending a) (firstEdit w a).head) =
      stack (a.act w) := by
  cases a <;> simp only [firstEdit, firstWrite, secondWrite, pending, direction, shift,
    Tape.write_self, Edit.act]
  all_goals cases w <;> simp [stack, Tape.mk₁, Tape.mk₂, default_none]

end TapeCode

namespace Program
open TapeCode

/-- The extra phase remembers the next control state and all pending pushes. -/
abbrev Phase (Q ι Γ : Type) := Q ⊕ Option Q × (ι → Option Γ)

private def phaseCode : Phase Q ι Γ ≃ Fin (Nat.card (Phase Q ι Γ)) := by
  classical
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite Γ
  letI := Fintype.ofFinite Q
  exact Finite.equivFin _

private abbrev Scanned (ι Γ : Type) := Fin (Nat.card ι) → Option (Fin (Nat.card Γ))
private abbrev Transition (Q ι Γ : Type) :=
  Action (Nat.card (Phase Q ι Γ)) (Nat.card Γ) (Nat.card ι)

private def scan (i : Option Bool) (w : Scanned ι Γ) : View ι Γ :=
  ⟨i, fun j => (w (Finite.equivFin ι j)).map (Finite.equivFin Γ).symm⟩

private def first (i : Option Bool) (w : Scanned ι Γ)
    (a : Option Q × Effect ι Γ) : Transition Q ι Γ where
  nextState := some (phaseCode (.inr (a.1, fun j => pending (a.2.work j))))
  inputMove := rightIf (a.2.consume && i.isSome)
  workWrite := fun j => firstWrite (a.2.work ((Finite.equivFin ι).symm j)) (w j)
  workMove := fun j => direction (a.2.work ((Finite.equivFin ι).symm j))
  outputWrite := a.2.emit
  outputMove := rightIf a.2.emit.isSome

private def second (w : Scanned ι Γ) (o : Option Bool)
    (a : Option Q × (ι → Option Γ)) : Transition Q ι Γ where
  nextState := a.1.map fun q => phaseCode (.inl q : Phase Q ι Γ)
  inputMove := none
  workWrite := fun j => secondWrite (a.2 ((Finite.equivFin ι).symm j)) (w j)
  workMove := fun _ => none
  outputWrite := o
  outputMove := none

/-- All indexing uses finite equivalences fixed once and for all. -/
def compile (p : Program Q ι Γ) : Machine where
  states := Nat.card (Phase Q ι Γ)
  letters := Nat.card Γ
  tapes := Nat.card ι
  start := phaseCode (.inl p.start : Phase Q ι Γ)
  table := fun q i w o =>
    match (phaseCode (Q := Q) (ι := ι) (Γ := Γ)).symm q with
    | .inl r => first i w (p.table r (scan i w))
    | .inr a => second w o a

/-- `l` is the consumed initialSegment of the input, nearest cell last. -/
def reprState (p : Program Q ι Γ) (l : List Bool) (c : State Q ι Γ) : Config p.compile where
  state := c.1.map fun q => phaseCode (.inl q : Phase Q ι Γ)
  input := word l c.2.input
  work := fun j => stack (c.2.work ((Finite.equivFin ι).symm j))
  output := word c.2.output []
  outputPos := c.2.output.length

private def mid (p : Program Q ι Γ) (l : List Bool) (s : Store ι Γ)
    (a : Option Q × Effect ι Γ) : Config p.compile where
  state := some (phaseCode (.inr (a.1, fun j => pending (a.2.work j))))
  input := word (l ++ if a.2.consume then s.input.head?.toList else []) (s.act a.2).input
  work := fun j =>
    let k := (Finite.equivFin ι).symm j
    firstEdit (s.work k) (a.2.work k)
  output := word (s.act a.2).output []
  outputPos := (s.act a.2).output.length

private theorem scan_eq (s : Store ι Γ) :
    scan s.input.head? (fun j => (stack (s.work ((Finite.equivFin ι).symm j))).head) = s.view := by
  simp only [scan, Store.view, Equiv.symm_apply_apply, stack_head]

private theorem step_first (p : Program Q ι Γ) (l : List Bool) (s : Store ι Γ) (q : Q) :
    p.compile.step (p.reprState l (some q, s)) = p.mid l s (p.table q s.view) := by
  simp only [Machine.step, reprState, mid, compile, Option.map, Equiv.symm_apply_apply,
    input_head, scan_eq, first, input_shift, output_shift, output_pos, firstEdit, Store.act]
  rfl

private theorem step_second (p : Program Q ι Γ) (l : List Bool) (s : Store ι Γ)
    (a : Option Q × Effect ι Γ) :
    p.compile.step (p.mid l s a) =
      p.reprState (l ++ if a.2.consume then s.input.head?.toList else []) (a.1, s.act a.2) := by
  simp only [Machine.step, reprState, mid, compile, Equiv.symm_apply_apply, second,
    shift, Tape.write_self, Store.act, displacement, add_zero]
  congr 1
  funext j
  exact stack_act _ _

theorem simulate_step (p : Program Q ι Γ) (l : List Bool) (c : State Q ι Γ) :
    ∃ l', p.compile.step (p.compile.step (p.reprState l c)) = p.reprState l' (p.step c) ∧
      l' ++ (p.step c).2.input = l ++ c.2.input := by
  rcases c with ⟨_ | q, s⟩
  · exact ⟨l, rfl, rfl⟩
  rw [step_first, step_second]
  refine ⟨_, rfl, ?_⟩
  simp only [step, Store.act, List.append_assoc]
  split <;> cases s.input <;> rfl

/-- Exact simulation. The same equation holds after halting because both semantics freeze. -/
theorem simulate (p : Program Q ι Γ) (x : List Bool) (t : ℕ) :
    ∃ l, p.compile.step^[2 * t] (p.compile.initial x) = p.reprState l (p.run x t) ∧
      l ++ (p.run x t).2.input = x := by
  induction t with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ t ih =>
    obtain ⟨l, h, hinput⟩ := ih
    obtain ⟨l', hstep, hinput'⟩ := p.simulate_step l (p.run x t)
    have hrun : p.run x (t + 1) = p.step (p.run x t) := Function.iterate_succ_apply' _ _ _
    rw [hrun, Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, h]
    exact ⟨l', hstep, hinput'.trans hinput⟩

theorem reprState_writes (p : Program Q ι Γ) (l : List Bool) (c : State Q ι Γ) :
    Writes (p.reprState l c) c.2.output := by
  intro i
  simpa only [reprState, List.append_nil] using word_nth c.2.output [] i

/-- The factor two is paid only in the leading constant. -/
theorem atClock (p : Program Q ι Γ) {x : List Bool} {C k t : ℕ} {s : Store ι Γ}
    (ht : t ≤ C * (x.length + 1) ^ k) (h : p.run x t = (none, s)) :
    (p.compile.atClock (2 * C) k x).state = none ∧
      Writes (p.compile.atClock (2 * C) k x) s.output := by
  obtain ⟨l, hsim, _⟩ := p.simulate x (C * (x.length + 1) ^ k)
  unfold Machine.atClock
  rw [Nat.mul_assoc, hsim, p.halting_mono h ht]
  exact ⟨rfl, p.reprState_writes l (none, s)⟩

end Program
end

open scoped Classical

/-- The required promise on the output. All other words impose no condition. -/
def Required (x y : List Bool) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPlanar G → encode G = x →
    ∃ w : ℤ, IsLeast (widths G) w ∧ y = signedBinary w

/-- The source may stop early. Its time bound applies to every word. -/
theorem Program.target (p : Program Q ι Γ) {C k : ℕ} (hC : 1 ≤ C) (hk : 1 ≤ k)
    (h : ∀ x : List Bool, ∃ t s, t ≤ C * (x.length + 1) ^ k ∧
      p.run x t = (none, s) ∧ Required x s.output) : Planar.Target := by
  refine ⟨p.compile, 2 * C, k, by omega, hk, ?_, ?_⟩
  · intro x
    obtain ⟨t, s, ht, hrun, _⟩ := h x
    exact (p.atClock ht hrun).1
  · intro n G hG
    obtain ⟨t, s, ht, hrun, hspec⟩ := h (encode G)
    obtain ⟨w, hw, hout⟩ := hspec n G hG rfl
    refine ⟨w, hw, ?_⟩
    rw [← hout]
    exact (p.atClock ht hrun).2

end Planar.Stack
end

-- Planar.MachineCode
section
/-!
# Structured finite-control programs

Each constructor below builds a finite control table. The `Runs` rules track exact
source time. A sequence jumps directly to the second entry point, while dispatch
and loop tests cost one transition each, including the final failed test.
The varying set of control labels in a family of branches is combined using a
finite dependent sum. Nothing besides those labels is required to remember which
branch was selected.
-/

namespace Planar.Stack
variable {Q R ι Γ α : Type}

namespace Program

/-- An exact trace ends on the first halting transition. -/
inductive Trace (p : Program Q ι Γ) : Option Q → Store ι Γ → ℕ → Store ι Γ → Prop
  | done (s) : Trace p none s 0 s
  | step {q s n t} :
      Trace p (p.table q s.view).1 (s.act (p.table q s.view).2) n t →
      Trace p (some q) s (n + 1) t

variable {p : Program Q ι Γ} {q : Option Q} {s t u : Store ι Γ} {n m : ℕ}

theorem Trace.iterate (h : p.Trace q s n t) : p.step^[n] (q, s) = (none, t) := by
  induction h with
  | done => rfl
  | step h ih =>
    rw [Function.iterate_succ_apply]
    exact ih

theorem Trace.unique (h : p.Trace q s n t) (h' : p.Trace q s m u) : n = m ∧ t = u := by
  induction h generalizing m u with
  | done =>
    cases h'
    exact ⟨rfl, rfl⟩
  | step h ih =>
    cases h' with
    | step h' =>
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

/-- Change internal labels by `f`, redirecting termination to the label `exit`. -/
def redirect (f : Q → R) (exit : Option R)
    (a : Option Q × Effect ι Γ) : Option R × Effect ι Γ :=
  (a.1.elim exit (fun l => some (f l)), a.2)

/-- A subroutine trace can be followed by the trace from its return address. -/
theorem Trace.resume {p' : Program R ι Γ} (f : Q → R) {exit : Option R}
    (hcode : ∀ l v, p'.table (f l) v = redirect f exit (p.table l v))
    (h : p.Trace q s n t) (h' : p'.Trace exit t m u) :
    p'.Trace (q.elim exit fun l => some (f l)) s (n + m) u := by
  induction h with
  | done => rw [Nat.zero_add]; exact h'
  | step h ih =>
    rw [Nat.succ_add]
    apply Trace.step
    rw [hcode]
    exact ih h'

end Program

/-- A stack program together with a finite type of control labels. -/
structure Code (ι Γ : Type) where
  Label : Type
  finite : Finite Label
  program : Program Label ι Γ

instance {I A : Type} (p : Code I A) : Finite p.Label := p.finite

namespace Code
open Program

def Runs (c : Code ι Γ) (s : Store ι Γ) (n : ℕ) (t : Store ι Γ) : Prop :=
  c.program.Trace (some c.program.start) s n t

def Within (c : Code ι Γ) (s : Store ι Γ) (n : ℕ) (t : Store ι Γ) : Prop :=
  ∃ k, k ≤ n ∧ c.Runs s k t

variable {a b c : Code ι Γ} {s t u : Store ι Γ} {n m : ℕ}

theorem Runs.within (h : c.Runs s n t) : c.Within s n t := ⟨_, le_rfl, h⟩

theorem Runs.run {x : List Bool} (h : c.Runs (Store.initial x) n t) :
    c.program.run x n = (none, t) := Trace.iterate h

theorem Within.mono (h : c.Within s n t) (hle : n ≤ m) : c.Within s m t := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨k, hk.trans hle, hr⟩

theorem Within.unique (h : c.Within s n t) (h' : c.Within s m u) : t = u := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, h'⟩ := h'
  exact (Trace.unique h h').2

def atom (f : View ι Γ → Effect ι Γ) : Code ι Γ where
  Label := Unit
  finite := inferInstance
  program := ⟨(), fun _ v => (none, f v)⟩

theorem Runs.atom (f : View ι Γ → Effect ι Γ) (s : Store ι Γ) :
    (Code.atom f).Runs s 1 (s.act (f s.view)) := Trace.step (Trace.done _)

def skip : Code ι Γ := atom (fun _ => {})

theorem Runs.skip (s : Store ι Γ) : Code.skip.Runs s 1 s := by
  simpa only [Code.skip, Store.act_empty] using Runs.atom (fun _ => {}) s

def seq (a b : Code ι Γ) : Code ι Γ where
  Label := a.Label ⊕ b.Label
  finite := by
    let _ := Fintype.ofFinite a.Label
    let _ := Fintype.ofFinite b.Label
    infer_instance
  program := {
    start := .inl a.program.start
    table := fun q v => match q with
      | .inl l => redirect .inl (some (.inr b.program.start)) (a.program.table l v)
      | .inr l => redirect .inr none (b.program.table l v) }

theorem Runs.seq (ha : a.Runs s n t) (hb : b.Runs t m u) : (a.seq b).Runs s (n + m) u := by
  have hb' : (a.seq b).program.Trace (some (.inr b.program.start)) t m u := by
    have h := Trace.resume (p' := (a.seq b).program) (exit := none) Sum.inr
      (fun _ _ => rfl) hb (Trace.done u)
    exact h
  exact Trace.resume Sum.inl (fun _ _ => rfl) ha hb'

theorem Within.seq (ha : a.Within s n t) (hb : b.Within t m u) :
    (a.seq b).Within s (n + m) u := by
  obtain ⟨i, hi, hai⟩ := ha
  obtain ⟨j, hj, hbj⟩ := hb
  exact ⟨_, Nat.add_le_add hi hj, hai.seq hbj⟩

/-- On a successful test, execute the corresponding body. Upon its return either
test again (`again = true`) or terminate. A failed test always terminates. -/
def dispatch [Finite α] (again : Bool) (test : View ι Γ → Option α)
    (body : α → Code ι Γ) : Code ι Γ where
  Label := Option ((i : α) × (body i).Label)
  finite := by
    let _ := Fintype.ofFinite α
    let _ := fun i => Fintype.ofFinite (body i).Label
    infer_instance
  program := {
    start := none
    table := fun q v => match q with
      | none =>
        ((test v).map fun i => some ⟨i, (body i).program.start⟩, {})
      | some ⟨i, l⟩ =>
        redirect (fun j => some ⟨i, j⟩) (if again then some none else none)
          ((body i).program.table l v) }

variable [Finite α] {test : View ι Γ → Option α} {body : α → Code ι Γ} {i : α}

def whileSome (test : View ι Γ → Option α) (body : α → Code ι Γ) : Code ι Γ :=
  dispatch true test body

theorem Runs.stop (body : α → Code ι Γ) (h : test s.view = none) :
    (whileSome test body).Runs s 1 s := by
  apply Trace.step
  simp only [whileSome, dispatch, h, Option.map, Store.act_empty]
  exact Trace.done _

theorem Runs.loop (h : test s.view = some i) (hb : (body i).Runs s n t)
    (hr : (whileSome test body).Runs t m u) :
    (whileSome test body).Runs s (n + m + 1) u := by
  apply Trace.step
  simp only [whileSome, dispatch, h, Option.map, Store.act_empty]
  exact Trace.resume (fun j => some ⟨i, j⟩) (fun _ _ => rfl) hb hr

theorem Within.loop (h : test s.view = some i) (hb : (body i).Within s n t)
    (hr : (whileSome test body).Within t m u) :
    (whileSome test body).Within s (n + m + 1) u := by
  obtain ⟨n', hn', hb'⟩ := hb
  obtain ⟨m', hm', hr'⟩ := hr
  exact ⟨_, Nat.succ_le_succ (Nat.add_le_add hn' hm'), Runs.loop h hb' hr'⟩

def choose (test : View ι Γ → α) (body : α → Code ι Γ) : Code ι Γ :=
  dispatch false (fun v => some (test v)) body

theorem Runs.choose (test : View ι Γ → α) (body : α → Code ι Γ)
    (hb : (body (test s.view)).Runs s n t) : (Code.choose test body).Runs s (n + 1) t := by
  apply Trace.step
  simp only [Code.choose, dispatch, Option.map, Store.act_empty]
  exact Trace.resume (p' := (Code.choose test body).program) (fun j => some ⟨test s.view, j⟩)
    (fun _ _ => rfl) hb (Trace.done t)

theorem Within.choose (test : View ι Γ → α) (body : α → Code ι Γ)
    (hb : (body (test s.view)).Within s n t) : (Code.choose test body).Within s (n + 1) t := by
  obtain ⟨k, hk, hr⟩ := hb
  exact ⟨_, Nat.succ_le_succ hk, Runs.choose test body hr⟩

theorem target [Finite ι] [Finite Γ] (c : Code ι Γ) {C k : ℕ} (hC : 1 ≤ C) (hk : 1 ≤ k)
    (h : ∀ x : List Bool, ∃ t,
      c.Within (Store.initial x) (C * (x.length + 1) ^ k) t ∧ Required x t.output) :
    Planar.Target := by
  apply c.program.target hC hk
  intro x
  obtain ⟨t, ⟨k, hk, hr⟩, hs⟩ := h x
  exact ⟨k, t, hk, hr.run, hs⟩

end Code
end Planar.Stack
end

-- Planar.MachineFrame
section
/-!
# Changing the stack indices of a subroutine

A finite program can be installed on any injective choice of stack names.
The steps and branch decisions are unchanged. Extra stacks keep their original
contents. This permits a caller to retain data while a subroutine runs.
-/

namespace Planar.Stack
open Function
variable {Q ι κ Γ : Type}

theorem Edit.length_act (a : Edit Γ) (w : List Γ) :
    (a.act w).length ≤ w.length + 1 := by
  cases a <;> simp [Edit.act]
  omega

theorem Program.Trace.length {p : Program Q ι Γ} {q : Option Q} {s t : Store ι Γ} {n : ℕ}
    (h : p.Trace q s n t) (j : ι) :
    (t.work j).length ≤ (s.work j).length + n := by
  induction h with
  | done => exact le_rfl
  | @step q s n t _ ih =>
    have hstep : ((s.act (p.table q s.view).2).work j).length ≤ (s.work j).length + 1 :=
      Edit.length_act _ _
    omega

noncomputable section

def View.restrict (v : View κ Γ) (f : ι ↪ κ) : View ι Γ :=
  ⟨v.input, fun j => v.top (f j)⟩

def Effect.extend (a : Effect ι Γ) (f : ι ↪ κ) : Effect κ Γ where
  consume := a.consume
  work := Function.extend f a.work (fun _ => .keep)
  emit := a.emit

def Store.embed (s : Store ι Γ) (f : ι ↪ κ) (extra : κ → List Γ) : Store κ Γ where
  input := s.input
  work := Function.extend f s.work extra
  output := s.output

theorem Store.view_embed (s : Store ι Γ) (f : ι ↪ κ) (extra : κ → List Γ) :
    (s.embed f extra).view.restrict f = s.view := by
  simp only [embed, view, View.restrict, f.injective.extend_apply]

theorem Store.act_embed (s : Store ι Γ) (f : ι ↪ κ) (extra : κ → List Γ) (a : Effect ι Γ) :
    (s.embed f extra).act (a.extend f) = (s.act a).embed f extra := by
  refine Store.ext rfl ?_ rfl
  funext k
  by_cases hk : ∃ j, f j = k
  · obtain ⟨j, rfl⟩ := hk
    simp only [embed, act, Effect.extend, f.injective.extend_apply]
  · simp only [embed, act, Effect.extend, Function.extend_apply' _ _ _ hk, Edit.act]

def Program.embed (p : Program Q ι Γ) (f : ι ↪ κ) : Program Q κ Γ where
  start := p.start
  table := fun q v =>
    let a := p.table q (v.restrict f)
    (a.1, a.2.extend f)

theorem Program.Trace.embed {p : Program Q ι Γ} {q : Option Q} {s t : Store ι Γ} {n : ℕ}
    (h : p.Trace q s n t) (f : ι ↪ κ) (extra : κ → List Γ) :
    (p.embed f).Trace q (s.embed f extra) n (t.embed f extra) := by
  induction h with
  | done => exact Trace.done _
  | step h ih =>
    apply Trace.step
    simp only [Program.embed, Store.view_embed, Store.act_embed]
    exact ih

def Code.embed (c : Code ι Γ) (f : ι ↪ κ) : Code κ Γ :=
  ⟨c.Label, c.finite, c.program.embed f⟩

theorem Code.Within.embed {c : Code ι Γ} {s t : Store ι Γ} {n : ℕ}
    (h : c.Within s n t) (f : ι ↪ κ) (extra : κ → List Γ) :
    (c.embed f).Within (s.embed f extra) n (t.embed f extra) := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨k, hk, Program.Trace.embed hr f extra⟩

/-- Explicit pre- and postconditions for a call. -/
theorem Code.Within.call {c : Code ι Γ} {s t : Store ι Γ} {n : ℕ}
    (h : c.Within s n t) (f : ι ↪ κ) (before after : κ → List Γ)
    (hin : ∀ j, before (f j) = s.work j) (hout : ∀ j, after (f j) = t.work j)
    (hframe : ∀ k, (¬ ∃ j, f j = k) → after k = before k) :
    (c.embed f).Within ⟨s.input, before, s.output⟩ n ⟨t.input, after, t.output⟩ := by
  have hs : s.embed f before = ⟨s.input, before, s.output⟩ := by
    refine Store.ext rfl ?_ rfl
    funext k
    by_cases hk : ∃ j, f j = k
    · obtain ⟨j, rfl⟩ := hk
      simp only [Store.embed, f.injective.extend_apply, hin]
    · exact Function.extend_apply' _ _ _ hk
  have ht : t.embed f before = ⟨t.input, after, t.output⟩ := by
    refine Store.ext rfl ?_ rfl
    funext k
    by_cases hk : ∃ j, f j = k
    · obtain ⟨j, rfl⟩ := hk
      simp only [Store.embed, f.injective.extend_apply, hout]
    · exact (Function.extend_apply' _ _ _ hk).trans (hframe k hk).symm
  rw [← hs, ← ht]
  exact h.embed f before

end

abbrev Word := List Bool

/-- A word routine uses one distinguished stack, named `none`. -/
structure Device where
  Aux : Type
  finite : Finite Aux
  code : Code (Option Aux) Bool

instance (d : Device) : Finite d.Aux := d.finite

namespace Device

def bank (x : Word) : Option ι → Word
  | none => x
  | some _ => []

def config (x input output : Word) : Store (Option ι) Bool :=
  ⟨input, bank x, output⟩

/-- Both the input and result are on the distinguished stack. Scratch is empty
on entry and must be empty again on return. -/
def Carries (d : Device) (x y : Word) (n : ℕ) : Prop :=
  ∀ input output, d.code.Within (config x input output) n (config y input output)

variable {d : Device} {x y : Word} {n m : ℕ}

theorem Carries.length (h : d.Carries x y n) : y.length ≤ x.length + n := by
  obtain ⟨k, hk, hr⟩ := h [] []
  exact (Program.Trace.length hr none).trans (Nat.add_le_add_left hk _)

theorem Carries.mono (h : d.Carries x y n) (hle : n ≤ m) : d.Carries x y m :=
  fun i o => (h i o).mono hle

theorem Carries.call (h : d.Carries x y n) (f : Option d.Aux ↪ κ)
    (before after : κ → Word) (input output : Word)
    (hin : ∀ j, before (f j) = bank x j) (hout : ∀ j, after (f j) = bank y j)
    (hframe : ∀ k, (¬ ∃ j, f j = k) → after k = before k) :
    (d.code.embed f).Within ⟨input, before, output⟩ n ⟨input, after, output⟩ :=
  (h input output).call f before after hin hout hframe

end Device
end Planar.Stack
end
