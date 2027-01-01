import PlanarTreewidth.Part14

/-!
# Local tests and retention
-/

set_option linter.unusedSectionVars false

-- Planar.TreeLocalTrace
section
/-!
# Recovering final bits on tested demands

On every internal ordinary edge the change of final selection is the
exclusive-or of the boundary flag and a change of normalized label.
Only demands without a residual-to-central or residual-to-last contact
are tested this way.
-/

namespace Planar.Sweep.Local.Colors

open Finset Demand
variable {α : Type} [DecidableEq α] {D S P A X Y : Finset α}
    {x y : α} {c : Colors α}

abbrev Clear (c : Colors α) (D : Finset α) :=
  Disjoint D c.T ∨ (Disjoint D c.G ∧ Disjoint D c.J)

lemma clear (hs : c.special D) (hf : ¬ c.flag D)
    (ht : c.tri D → Disjoint D c.T) : c.Clear D := by
  by_cases hh : Disjoint D c.T
  · exact .inl hh
  have hn : ¬ c.tri D := mt ht hh
  have hu := c.special_U hs
  have ho : ¬ Disjoint D c.O := fun h => hh (disjoint_union_right.mp h).2
  have hj : Disjoint D c.J := not_not.mp (fun h => hn ⟨hu,h,ho⟩)
  exact .inr ⟨not_not.mp (fun h => hf ⟨hu,hj,h,hh⟩),hj⟩

lemma clear_subset (hh : c.Clear D) (hs : S ⊆ D) : c.Clear S :=
  hh.imp (fun h => h.mono_left hs) (fun h => ⟨h.1.mono_left hs,h.2.mono_left hs⟩)

lemma split_marks (c : Colors α) (D A : Finset α) :
    Split D (c.marks D A) ↔ Split D (c.source D ∪ A) := by
  rw [marks]
  split
  · rename_i h
    constructor
    · rintro ⟨⟨x,_,hx⟩,_⟩
      exact (notMem_empty _ hx).elim
    · rintro ⟨_,x,hx,hn⟩
      exact (hn (h hx)).elim
  · have hh := split_image D (D ∩ (c.source D ∪ A)) (c.source D ∪ A) id
      (fun x hx => by simp [hx])
    simpa only [image_id] using hh

lemma omega_split (h : Disjoint D c.J ∨ Disjoint D c.O) :
    c.omega D ↔ Split D c.L := by
  constructor
  · rintro ⟨hh,hl,_⟩
    obtain ⟨x,hx,hm⟩ := not_disjoint_iff.mp hh
    have hn : x ∉ c.L := disjoint_left.mp (disjoint_union_left.mpr ⟨c.pl,c.lo.symm⟩) hm
    exact ⟨not_disjoint_iff.mp hl,x,hx,hn⟩
  · rintro ⟨h₁,x,hx,hn⟩
    exact ⟨not_disjoint_iff.mpr ⟨x,hx,mem_union.mpr ((c.sides x).imp_right
      (fun h => h.resolve_left hn))⟩,not_disjoint_iff.mpr h₁,h⟩

def TraceEdge (c : Colors α) (A D : Finset α) :=
  Split D (c.lastSites A) ↔ ¬ (c.omega D ↔ Split D (c.marks D A))

lemma trace_without_G (ha : A ⊆ c.G) (hg : Disjoint D c.G) (hh : c.Clear D) :
    c.TraceEdge A D := by
  have hn : ¬ c.hidden D := fun h => h.2.2.1 hg
  have he : ¬ Split D A := by
    rintro ⟨⟨x,hx,hm⟩,_⟩
    exact disjoint_left.mp hg hx (ha hm)
  have hw : Disjoint D c.J ∨ Disjoint D c.O := hh.elim
    (fun h => .inr (disjoint_union_right.mpr ⟨hg,h⟩)) (fun h => .inl h.2)
  rw [TraceEdge,split_marks,source,if_neg hn,empty_union,omega_split hw,lastSites,
    Held.split_add_disjoint (hg.mono_right sdiff_subset)]
  tauto

lemma trace_across (ha : A ⊆ c.G) (hx : x ∈ c.G) (hy : y ∈ c.U) :
    c.TraceEdge A {x,y} := by
  have hxU := disjoint_left.mp c.ug.symm hx
  have hxL := disjoint_left.mp c.lg.symm hx
  have hxJ := disjoint_left.mp c.jo.symm (mem_union_left _ hx)
  have hyG := disjoint_left.mp c.ug hy
  have hyA := mt (@ha y) hyG
  have hyJ := disjoint_left.mp c.uj hy
  have hj : Disjoint {x,y} c.J := by simp [hxJ,hyJ]
  have ht : Disjoint {x,y} c.T := by
    simp [disjoint_left.mp c.gt hx,disjoint_left.mp c.ut hy]
  have hu : ¬ Disjoint {x,y} c.U := by simp [hy]
  have hg : ¬ Disjoint {x,y} c.G := by simp [hx]
  have hh : c.hidden {x,y} := ⟨hu,hj,hg,ht⟩
  rw [TraceEdge,split_marks,source,if_pos hh,omega_split (.inl hj),
    split_pair,split_pair,split_pair,lastSites]
  simp only [mem_union,mem_sdiff,hx,hxL,hyG,hy,hxU,hyA]
  tauto

lemma trace_without_U (ha : A ⊆ c.G) (hu : Disjoint {x,y} c.U) (ht : Disjoint {x,y} c.T) :
    c.TraceEdge A {x,y} := by
  have hn : ¬ c.hidden {x,y} := fun h => h.1 hu
  have hw : ¬ c.omega {x,y} := fun h => c.omega_U h hu
  have he (z : α) (hz : z ∈ ({x,y} : Finset α)) :
      z ∈ c.lastSites A ↔ z ∉ A := by
    have hu' := disjoint_left.mp hu hz
    have ht' := disjoint_left.mp ht hz
    rcases c.colors z with hp | hr | hj | hg | ht
    · exact (hu' (mem_union_left _ hp)).elim
    · exact (hu' (mem_union_right _ hr)).elim
    · have hnot := mt (@ha z) (disjoint_left.mp c.lg (mem_union_right _ hj))
      simp [lastSites,L,hj,hnot]
    · have hl := disjoint_left.mp c.lg.symm hg
      simp [lastSites,hl,hg]
    · exact (ht' ht).elim
  rw [TraceEdge,split_marks,source,if_neg hn,empty_union,split_pair,split_pair,
    he _ (mem_insert_self ..),he _ (mem_insert_of_mem (mem_singleton_self _))]
  tauto

lemma trace_from_G (ha : A ⊆ c.G) (hx : x ∈ c.G) (hh : c.Clear {x,y}) :
    c.TraceEdge A {x,y} := by
  by_cases hy : y ∈ c.U
  · exact trace_across ha hx hy
  have hu : Disjoint {x,y} c.U := by simp [disjoint_left.mp c.ug.symm hx,hy]
  have ht := hh.resolve_right (fun h => disjoint_left.mp h.1 (mem_insert_self ..) hx)
  exact trace_without_U ha hu ht

theorem trace_edge (ha : A ⊆ c.G) (hh : c.Clear {x,y}) :
    c.TraceEdge A {x,y} := by
  by_cases hx : x ∈ c.G
  · exact trace_from_G ha hx hh
  by_cases hy : y ∈ c.G
  · rw [pair_comm] at hh ⊢
    exact trace_from_G ha hy hh
  · exact trace_without_G ha (by simp [hx,hy]) hh

end Planar.Sweep.Local.Colors
end

-- Planar.TreeLocalCheck
section
/-!
# Verifying the last selection using the boundary and labels

A single anchor per tricolor demand suffices. On a demand with
ordinary slots every low-slot site is a valid anchor. Equality of
edge changes propagates equality at the anchor across the support.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α ι : Type} [DecidableEq α] {D S P A X Y : Finset α}
    {x y : α} {c : Colors α} {es : Edges α}
    {d : ι → Finset α} {e : ι → α × α} {ord : List ι}

lemma split_same (h : Split {x,y} X ↔ Split {x,y} Y) :
    (x ∈ X ↔ x ∈ Y) ↔ (y ∈ X ↔ y ∈ Y) := by
  rw [split_pair,split_pair] at h
  tauto

lemma trace_agrees (hs : Spans es D) (hx : ∃ x ∈ D, x ∈ X ↔ x ∈ Y)
    (he : ∀ a ∈ es, {a.1,a.2} ⊆ D → (Split {a.1,a.2} X ↔ Split {a.1,a.2} Y)) :
    D ∩ X = D ∩ Y := by
  let B := D.filter (fun x => decide (x ∈ X ↔ x ∈ Y))
  have hb (x : α) : x ∈ B ↔ x ∈ D ∧ (x ∈ X ↔ x ∈ Y) := by simp [B]
  have hu : D ⊆ B := by
    by_contra hn
    obtain ⟨x,hd,hxy⟩ := hx
    obtain ⟨a,ha,hs',hh⟩ := hs B ⟨filter_subset ..,hn⟩ ⟨x,(hb x).mpr ⟨hd,hxy⟩⟩
    rw [split_pair,hb,hb] at hh
    exact hh (and_congr (iff_of_true (hs' (mem_insert_self ..))
      (hs' (mem_insert_of_mem (mem_singleton_self _)))) (split_same (he a ha hs')))
  ext x
  rw [mem_inter,mem_inter]
  exact and_congr_right (fun h => ((hb x).mp (hu h)).2)

structure HeldData (ι α : Type) where
  boundary : Boundary ι α
  flag : ι → Bool
  last : ι → Bool
  bit : ι → Bool
  marks : ι → Finset α
  seed : α
  visible : ℤ

namespace HeldData

variable (b : HeldData ι α)

def high (i : ι) := ((b.boundary i).2.getD (∅,∅)).1
def low (i : ι) := ((b.boundary i).2.getD (∅,∅)).2
def onBoundary (i : ι) := (b.boundary i).2.isSome
def three (i : ι) := (b.boundary i).1

def special (i : ι) := b.onBoundary i = true ∨ b.three i = true ∨ b.flag i = true

def test (i : ι) := b.flag i = false ∧
  (b.onBoundary i = true ∨ (b.three i = true ∧ b.last i = true))

def changes (d : ι → Finset α) (W : Finset α) (j : ι) :=
  Split (d j) W ↔ ¬ (b.onBoundary j = true ↔ Split (d j) (b.marks j))

def anchor (corner : ι → α) (W : Finset α) (i : ι) :=
  if b.onBoundary i then b.low i ⊆ W else (corner i ∈ W ↔ b.bit i = true)

structure Final (d : ι → Finset α) (ord : List ι) (corner : ι → α) (W : Finset α) : Prop where
  unmarked : ∀ i, ¬ b.special i → Disjoint (b.marks i) W
  anchored : ∀ i, b.test i → b.anchor corner W i
  edges : ∀ i, b.test i → ∀ j ∈ ord, d j ⊆ d i → b.changes d W j

structure Correct (c : Colors α) (d : ι → Finset α) (A : Finset α)
    (corner : ι → α) : Prop where
  slots : b.boundary = c.boundary d
  flags : ∀ i, b.flag i = true ↔ c.flag (d i)
  lasts : ∀ i, c.tri (d i) → (b.last i = true ↔ Disjoint (d i) c.T)
  bits : ∀ i, c.tri (d i) → Disjoint (d i) c.T →
    (b.bit i = true ↔ corner i ∈ c.lastSites A)
  labels : ∀ i, b.marks i = c.marks (d i) A
  displaced : A ⊆ c.G

namespace Correct
variable {b : HeldData ι α} {corner : ι → α} (h : b.Correct c d A corner)
include h

lemma onBoundary (i : ι) : b.onBoundary i = true ↔ c.omega (d i) := by
  rw [HeldData.onBoundary,h.slots]
  by_cases hw : c.omega (d i)
  · rw [c.slot d i hw]
    exact iff_of_true rfl hw
  · rw [c.unmarked d i hw]
    exact iff_of_false (by simp) hw

lemma three (i : ι) : b.three i = true ↔ c.tri (d i) := by
  rw [HeldData.three,h.slots]
  exact c.tricolor d i

lemma low (i : ι) (hw : c.omega (d i)) : b.low i = d i ∩ c.L := by
  rw [HeldData.low,h.slots,c.slot d i hw]
  rfl

lemma special (i : ι) : b.special i ↔ c.special (d i) := by
  rw [HeldData.special,h.onBoundary,h.three,h.flags]

lemma test_clear (i : ι) (ht : b.test i) : c.Clear (d i) := by
  obtain ⟨hf,hh⟩ := ht
  have hn : ¬ c.flag (d i) := fun h' => by
    have := (h.flags i).mpr h'
    simp [hf] at this
  rw [h.onBoundary,h.three] at hh
  exact Colors.clear (hh.elim (fun h => .inl h) (fun h => .inr (.inl h.1))) hn
    (fun h' => (h.lasts i h').mp ((hh.resolve_left (c.tri_not_omega h')).2))

lemma tested (i : ι) (hs : c.special (d i)) (ht : Disjoint (d i) c.T) : b.test i := by
  rw [HeldData.test,h.onBoundary,h.three]
  have hn : ¬ c.flag (d i) := fun hh => hh.2.2.2 ht
  have hf : b.flag i ≠ true := mt (h.flags i).mp hn
  exact ⟨Bool.eq_false_iff.mpr hf,
    (hs.imp_right (fun h => h.resolve_right hn)).imp_right fun hh => ⟨hh,(h.lasts i hh).mpr ht⟩⟩

lemma true_edges {i : ι} (ht : b.test i) {j : ι} (hs : d j ⊆ d i)
    (hj : d j = {x,y}) : b.changes d (c.lastSites A) j := by
  rw [HeldData.changes,h.onBoundary,h.labels,hj]
  rw [hj] at hs
  exact Colors.trace_edge h.displaced (Colors.clear_subset (h.test_clear _ ht) hs)

theorem true_final (he : ∀ i ∈ ord, d i = {(e i).1,(e i).2}) :
    b.Final d ord corner (c.lastSites A) := by
  refine ⟨?_,?_,fun i hi j hj hs => h.true_edges hi hs (he j hj)⟩
  · intro i hn
    rw [h.labels]
    exact (Colors.true_tested h.displaced (d i)).unmarked (mt (h.special i).mpr hn)
  · intro i hi
    rw [HeldData.anchor]
    split
    · rename_i hw
      rw [h.low i ((h.onBoundary i).mp hw)]
      exact inter_subset_right.trans subset_union_left
    · rename_i hw
      obtain ⟨ht,hl⟩ := hi.2.resolve_left hw
      have hh := (h.three i).mp ht
      exact (h.bits i hh ((h.lasts i hh).mp hl)).symm

lemma anchor_eq {W : Finset α} (hf : b.Final d ord corner W)
    (hc : ∀ i, (d i).Nonempty → corner i ∈ d i)
    {i : ι} (hs : c.special (d i)) (ht : Disjoint (d i) c.T) :
    ∃ x ∈ d i, x ∈ W ↔ x ∈ c.lastSites A := by
  have ha := hf.anchored i (h.tested i hs ht)
  rw [HeldData.anchor] at ha
  split at ha
  · rename_i hw
    have hh := (h.onBoundary i).mp hw
    obtain ⟨x,hx,hl⟩ := not_disjoint_iff.mp hh.2.1
    rw [h.low i hh] at ha
    exact ⟨x,hx,iff_of_true (ha (mem_inter.mpr ⟨hx,hl⟩)) (mem_union_left _ hl)⟩
  · rename_i hw
    have hh := (h.three i).mp (((h.tested i hs ht).2.resolve_left hw).1)
    obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp hh.1
    exact ⟨corner i,hc i ⟨x,hx⟩,ha.trans (h.bits i hh ht)⟩

theorem verify {W : Finset α} (hf : b.Final d ord corner W)
    (hc : ∀ i, (d i).Nonempty → corner i ∈ d i)
    (he : ∀ i ∈ ord, d i = {(e i).1,(e i).2})
    (hd : ∀ i, Spans (ord.map e) (d i)) (i : ι) :
    c.Tested A W (d i) := by
  constructor
  · intro hn
    rw [← h.labels i]
    exact hf.unmarked _ (mt (h.special i).mp hn)
  · intro hs ht
    apply trace_agrees (hd i) (h.anchor_eq hf hc hs ht)
    intro a ha hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    rw [← he j hj] at hm ⊢
    have hi := h.tested i hs ht
    exact (hf.edges i hi j hj hm).trans ((h.true_final he).edges i hi j hj hm).symm

end Correct
end HeldData
end Planar.Sweep.Local
end

-- Planar.TreeLocalOverlap
section
/-!
# Disjointness of independent displacements

Posimodularity removes an overlap from two path corrections at once.
On a path demand one original label is the near-shore indicator, and
its support misses both corrections. The very same inequality applies
there after adjoining that shore.
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence
variable {α ι : Type} [DecidableEq α] {D S T P U X Y A B : Finset α}
    {d : ι → Finset α} {w : ι → Refined} {v : α}

lemma ind_union (hd : Disjoint S T) : ind (S ∪ T) = ind S + ind T := by
  funext x
  by_cases hx : x ∈ S
  · have hn := disjoint_left.mp hd hx
    simp [ind,bit,hx,hn]
  · simp [ind,bit,hx]

lemma ind_subset (h : A ⊆ B) : UnitBox (ind A) (ind B) := by
  intro x
  have ha := ind_bounds A x
  have hb := ind_bounds B x
  exact ⟨bit_mono (@h x),by omega⟩

lemma ind_eq (he : ind A = ind B) : A = B := by
  ext x
  exact bit_eq.mp (congrFun he x)

lemma restrict_protected (h : Incidence.Protected P (ind B)) (ha : A ⊆ B) :
    Incidence.Protected P (ind A) := by
  intro x hx
  have hn : x ∉ B := by
    intro hm
    have := h x hx
    simp [ind,bit,hm] at this
  simp [ind,bit,mt (@ha x) hn]

variable [Fintype α]

lemma fee_posi (D X Y : Finset α) :
    fee D (X \ Y) (X \ Y) + fee D (Y \ X) (Y \ X) ≤ fee D X X + fee D Y Y := by
  have hh := fee_meet D (Subset.refl X) Yᶜ
  have he : X ∩ Yᶜ = X \ Y := by ext x; simp
  have hf : X ∪ Yᶜ = (Y \ X)ᶜ := by
    ext x
    simp only [mem_union,mem_sdiff,mem_compl]
    tauto
  rw [he,hf,fee_reverse,fee_reverse] at hh
  exact hh

lemma shifted_posi (ha : Disjoint U A) (hb : Disjoint U B) (D : Finset α) :
    osc D (ind U + ind (A \ B)) + osc D (ind (B \ A)) ≤
      osc D (ind U + ind A) + osc D (ind B) := by
  have he : (U ∪ A) \ B = U ∪ (A \ B) := by
    ext x
    simp only [mem_union,mem_sdiff]
    have := fun h : x ∈ U => disjoint_left.mp hb h
    tauto
  have hf : B \ (U ∪ A) = B \ A := by
    ext x
    simp only [mem_union,mem_sdiff]
    have := fun h : x ∈ U => disjoint_left.mp hb h
    tauto
  rw [← ind_union (ha.mono_right sdiff_subset),← ind_union ha,
    osc_ind,osc_ind,osc_ind,osc_ind,← he,← hf]
  exact fee_posi ..

noncomputable def labels (U : Finset α) (R : ι → Prop) : ι → α → ℤ := by
  classical
  exact fun i => if R i then ind U else 0

variable [Fintype ι] {R Q : ι → Prop} {f : ι → α → ℤ}

lemma phi_posi (hw : ∀ i, 0 ≤ w i) (ha : Disjoint U A) (hb : Disjoint U B)
    (hs : ∀ i, R i → ¬ Q i) :
    phi d w (labels U R + lift (ind (A \ B))) + phi d w (labels U Q + lift (ind (B \ A))) ≤
      phi d w (labels U R + lift (ind A)) + phi d w (labels U Q + lift (ind B)) := by
  apply phi_pair hw
  intro i
  by_cases hr : R i
  · simpa only [labels,hr,hs i hr,↓reduceIte,Pi.add_apply,zero_add,lift] using
      shifted_posi ha hb (d i)
  by_cases hq : Q i
  · conv_lhs => rw [add_comm]
    conv_rhs => rw [add_comm]
    simpa only [labels,hr,hq,↓reduceIte,Pi.add_apply,zero_add,lift] using
      shifted_posi hb ha (d i)
  simp only [labels,hr,hq,↓reduceIte,Pi.add_apply,zero_add,lift,osc_ind]
  exact fee_posi ..

omit [Fintype α] in
lemma strict_minimum (hd : Detects d w) (hm : Minimum d w f P (ind A))
    (hv : v ∉ A) (hs : X ⊂ A) :
    phi d w (f + lift (ind A)) < phi d w (f + lift (ind X)) := by
  refine (hm.le _ (restrict_protected hm.fixed hs.1)).lt_of_ne (fun he => ?_)
  have hz : ind X v = ind A v := by simp [ind,bit,hv,mt (@hs.1 v) hv]
  exact hs.2 (subset_of_eq (ind_eq (hd _ _ _ (ind_subset hs.1) he.symm v hz)).symm)

omit [Fintype α] in
lemma strict_save (hd : Detects d w) (hm : Minimum d w f P (ind A))
    (hv : v ∉ A) (ha : A ≠ ∅) :
    phi d w (f + lift (ind A)) < phi d w f := by
  have hh := strict_minimum hd hm hv
    (Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _,Ne.symm ha⟩)
  have he : (lift (ind (∅ : Finset α)) : ι → α → ℤ) = 0 := by
    funext i x
    simp [lift,ind,bit]
  rwa [he,add_zero] at hh

theorem disjoint_shifts (hw : ∀ i, 0 ≤ w i) (hd : Detects d w)
    (ha : Disjoint U A) (hb : Disjoint U B) (hv : v ∉ A) (hs : ∀ i, R i → ¬ Q i)
    (hm : Minimum d w (labels U R) P (ind A))
    (hn : Minimum d w (labels U Q) S (ind B)) :
    Disjoint A B := by
  apply disjoint_left.mpr
  intro x hx hy
  have he : A \ B ⊂ A := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 hy⟩
  have hl := strict_minimum hd hm hv he
  have hr := hn.le _ (restrict_protected hn.fixed (show B \ A ⊆ B from sdiff_subset))
  exact (not_lt_of_ge (phi_posi hw ha hb hs)) (add_lt_add_of_lt_of_le hl hr)

end Planar.Sweep.Local
end

-- Planar.TreeLocalCombine
section
/-!
# Combining independent contact paths

The same argument treats the refined objective and ordinary length.
No bound on the number of paths is needed for the price comparison.
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence
variable {α ι κ K : Type} [DecidableEq α] {U : Finset α} {v : α}
    {d : ι → Finset α} {w : ι → Refined} {R : κ → ι → Prop}
    {A : κ → Finset α} {s : Finset κ}

def joined (A : κ → Finset α) (s : Finset κ) := s.biUnion A

lemma mem_joined {x : α} : x ∈ joined A s ↔ ∃ k ∈ s, x ∈ A k := mem_biUnion

lemma joined_subset (hs : ∀ i, A i ⊆ U) (s : Finset κ) : joined A s ⊆ U := by
  intro x hx
  obtain ⟨i,_,hm⟩ := mem_joined.mp hx
  exact hs i hm

lemma joined_disjoint {i : κ} (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hi : i ∉ s) : Disjoint (A i) (joined A s) := by
  apply disjoint_left.mpr
  intro x hx hm
  obtain ⟨j,hj,h⟩ := mem_joined.mp hm
  exact disjoint_left.mp (ha i j (fun e => hi (e ▸ hj))) hx h

lemma joined_insert [DecidableEq κ] (A : κ → Finset α) (s : Finset κ) (i : κ) :
    joined A (insert i s) = A i ∪ joined A s := by simp [joined]

structure AdditiveCost [LinearOrder K] [AddCommGroup K]
    (cost : (ι → α → ℤ) → K) : Prop where
  sub : ∀ a b, cost (a+b) ≤ cost a + cost b
  sum : ∀ a b, (∀ i, a i = 0 ∨ b i = 0) → cost (a+b) = cost a + cost b

omit [DecidableEq α] in
lemma independent_osc (d : ι → Finset α) (a b : ι → α → ℤ)
    (h : ∀ i, a i = 0 ∨ b i = 0) (i : ι) :
    osc (d i) ((a+b) i) = osc (d i) (a i) + osc (d i) (b i) := by
  have he : osc (d i) 0 = 0 := by
    refine le_antisymm (osc_le le_rfl ?_) (osc_nonneg ..)
    simp
  rw [Pi.add_apply]
  rcases h i with he' | he' <;> simp only [he',zero_add,add_zero,he]

omit [DecidableEq α] in
lemma phi_cost [Fintype ι] (hw : ∀ i, 0 ≤ w i) (d : ι → Finset α) :
    AdditiveCost (phi d w) := by
  refine ⟨phi_add hw d,fun a b h => ?_⟩
  simp only [phi,independent_osc d a b h,add_zsmul,sum_add_distrib]

omit [DecidableEq α] in
lemma length_cost (l : List ι) (d : ι → Finset α) :
    AdditiveCost (Incidence.length l d) := by
  refine ⟨length_add l d,fun a b h => ?_⟩
  rw [Incidence.length,Incidence.length,Incidence.length,← Incidence.total_add]
  exact congrArg (Incidence.total l) (funext (independent_osc d a b h))

lemma split_labels (U : Finset α) {H R : ι → Prop} (h : ∀ i, R i → H i) :
    labels U H = labels U R + labels U (fun i => H i ∧ ¬ R i) := by
  funext i
  by_cases hr : R i
  · simp [labels,hr,h i hr]
  · by_cases hh : H i <;> simp [labels,hr,hh]

lemma labels_disjoint (U : Finset α) (H R : ι → Prop) :
    ∀ i, labels U R i = 0 ∨ labels U (fun i => H i ∧ ¬ R i) i = 0 := by
  intro i
  by_cases hr : R i <;> simp [labels,hr]

lemma lift_union {A B : Finset α} (ha : Disjoint A B) :
    (lift (ind (A ∪ B)) : ι → α → ℤ) = lift (ind A) + lift (ind B) := by
  rw [ind_union ha]
  rfl

variable [LinearOrder K] [AddCommGroup K] [IsOrderedAddMonoid K]
    {cost : (ι → α → ℤ) → K} {H : ι → Prop}

theorem combined [DecidableEq κ] (hc : AdditiveCost cost)
    (hs : ∀ k l i, R k i → R l i → k = l)
    (ha : ∀ k l, k ≠ l → Disjoint (A k) (A l))
    (hl : ∀ k, cost (labels U (R k) + lift (ind (A k))) ≤ cost (labels U (R k)))
    (hw : ∀ k ∈ s, ∀ i, R k i → H i) :
    cost (labels U H + lift (ind (joined A s))) ≤ cost (labels U H) := by
  induction s using Finset.induction_on generalizing H with
  | empty =>
    have he : (lift (ind (joined A ∅)) : ι → α → ℤ) = 0 := by
      funext i x
      simp [lift,ind,joined,bit]
    rw [he,add_zero]
  | @insert k s hk ih =>
    let T := fun i => H i ∧ ¬ R k i
    have hh : ∀ l ∈ s, ∀ i, R l i → T i := by
      intro l h i hi
      refine ⟨hw l (mem_insert_of_mem h) i hi,fun hx => ?_⟩
      exact hk ((hs l k i hi hx) ▸ h)
    rw [split_labels U (hw k (mem_insert_self ..)),joined_insert,
      lift_union (joined_disjoint ha hk),hc.sum _ _ (labels_disjoint U H (R k)),add_add_add_comm]
    exact (hc.sub _ _).trans (add_le_add (hl k) (ih hh))

theorem combined_strict [DecidableEq κ] (hc : AdditiveCost cost)
    (hs : ∀ k l i, R k i → R l i → k = l)
    (ha : ∀ k l, k ≠ l → Disjoint (A k) (A l))
    (hl : ∀ k, cost (labels U (R k) + lift (ind (A k))) ≤ cost (labels U (R k)))
    (hw : ∀ k ∈ s, ∀ i, R k i → H i)
    {k : κ} (hk : k ∈ s)
    (h : cost (labels U (R k) + lift (ind (A k))) < cost (labels U (R k))) :
    cost (labels U H + lift (ind (joined A s))) < cost (labels U H) := by
  let T := fun i => H i ∧ ¬ R k i
  have hh : ∀ l ∈ s.erase k, ∀ i, R l i → T i := by
    intro l hx i hi
    obtain ⟨hn,hm⟩ := mem_erase.mp hx
    exact ⟨hw l hm i hi,fun h => hn (hs l k i hi h)⟩
  have he : joined A s = A k ∪ joined A (s.erase k) := by
    rw [← joined_insert,insert_erase hk]
  rw [split_labels U (hw k hk),he,lift_union (joined_disjoint ha (notMem_erase _ _)),
    hc.sum _ _ (labels_disjoint U H (R k)),add_add_add_comm]
  exact (hc.sub _ _).trans_lt (add_lt_add_of_lt_of_le h (combined hc hs ha hl hh))

end Planar.Sweep.Local
end

-- Planar.TreeLocalDisplace
section
/-!
# Displacement from the true short paths

Path objectives use the same domain and weights but may protect
different sites. Each chosen minimizer may be given up to constants
on each demand.
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence
variable {α ι κ : Type} [DecidableEq α] [Fintype ι]
    {U : Finset α} {v : α} {d : ι → Finset α} {w : ι → Refined}
    {R : κ → ι → Prop} {A : κ → Finset α} {s : Finset κ}
    {c : Colors α} {ord : List ι}

structure Corrections (c : Colors α) (d : ι → Finset α) (w : ι → Refined)
    (ord : List ι) (v : α) (R : κ → ι → Prop) (A : κ → Finset α) : Prop where
  active : ∀ k i, R k i → c.hidden (d i)
  exclusive : ∀ k l i, R k i → R l i → k = l
  small : ∀ k, A k ⊆ c.G
  avoid : ∀ k, v ∉ A k
  minimum : ∀ k, ∃ P, Minimum d w (labels c.U (R k)) P (ind (A k))
  length : ∀ k, Incidence.length ord d (labels c.U (R k) + lift (ind (A k))) ≤
    Incidence.length ord d (labels c.U (R k))

omit [Fintype ι] in
lemma alpha_labels (c : Colors α) (d : ι → Finset α) :
    c.alpha d = labels c.U (fun i => c.hidden (d i)) := by
  funext i
  unfold Colors.alpha Colors.source labels
  by_cases hh : c.hidden (d i)
  · rw [if_pos hh,if_pos hh]
  · rw [if_neg hh,if_neg hh]
    funext x
    simp [ind,bit]

namespace Corrections

variable (h : Corrections c d w ord v R A)
include h

lemma subset (s : Finset κ) : joined A s ⊆ c.G := joined_subset h.small s

lemma avoids (s : Finset κ) : v ∉ joined A s := by
  intro hv
  obtain ⟨k,_,ha⟩ := mem_joined.mp hv
  exact h.avoid k ha

lemma single (k : κ) :
    phi d w (labels c.U (R k) + lift (ind (A k))) ≤ phi d w (labels c.U (R k)) := by
  obtain ⟨P,hP⟩ := h.minimum k
  have hh := hP.le 0 (fun _ _ => rfl)
  have he : (lift (0 : α → ℤ) : ι → α → ℤ) = 0 := rfl
  rwa [he,add_zero] at hh

variable [Fintype α] (hw : ∀ i, 0 ≤ w i) (hd : Detects d w)
include hw hd

lemma disjoint (k l : κ) (hn : k ≠ l) : Disjoint (A k) (A l) := by
  obtain ⟨_,hk⟩ := h.minimum k
  obtain ⟨_,hl⟩ := h.minimum l
  exact disjoint_shifts hw hd (c.ug.mono_right (h.small k)) (c.ug.mono_right (h.small l))
    (h.avoid k) (fun i h₁ h₂ => hn (h.exclusive k l i h₁ h₂)) hk hl

variable [DecidableEq κ]

lemma decreases (s : Finset κ) : c.credit d w (joined A s) ≤ c.rho d w := by
  rw [Colors.credit_eq d w (h.subset s),Colors.rho,alpha_labels]
  exact combined (phi_cost hw d) h.exclusive (h.disjoint hw hd) h.single
    (fun k _ => h.active k)

lemma strict (hn : joined A s ≠ ∅) : c.credit d w (joined A s) < c.rho d w := by
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨k,hk,hx⟩ := mem_joined.mp hx
  obtain ⟨_,hk'⟩ := h.minimum k
  rw [Colors.credit_eq d w (h.subset s),Colors.rho,alpha_labels]
  exact combined_strict (phi_cost hw d) h.exclusive (h.disjoint hw hd) h.single
    (fun k _ => h.active k) hk (strict_save hd hk' (h.avoid k) (nonempty_iff_ne_empty.mp ⟨x,hx⟩))

lemma ordinary (s : Finset κ) :
    Incidence.length ord d (c.alpha d + lift (ind (joined A s))) ≤
      Incidence.length ord d (c.alpha d) := by
  rw [alpha_labels]
  exact combined (length_cost ord d) h.exclusive (h.disjoint hw hd) h.length
    (fun k _ => h.active k)

end Corrections
end Planar.Sweep.Local
end

-- Planar.TreeLocalWinning
section
/-!
# The local selection rule

A comparison of offers uses only their local keys. For the proof,
clip a cheaper competitor to the required interval and restore the
common old shore and any displaced sites. This would give a cheaper
real gain, contradicting optimality of the given extension.
-/

namespace Planar.Sweep.Local
open Finset Demand
variable {α κ : Type} [DecidableEq α] {P D F U V N Z : Finset α} {v : α}
    {l : List α} {s held : Bool} {q : Refined} {p t r : List (Step α)}
    {M H : Model α Refined}

/-- Conditions shared by the true order and every competitor. -/
structure TrueOrder (M H : Model α Refined) (P D : Finset α) (v : α)
    (l : List α) (s : Bool) (q : Refined) (p : List (Step α)) : Prop where
  disjoint : Disjoint D P
  guarded : Protected l v D
  zero : M.price ∅ = 0
  exactKey : ∀ a ∈ p, Free P D v a ∧ H.key (imageStep P D v a) = M.key a + H.price P
  cost : M.Under (· ≤ q) p

/-- Conditions needed only on the competing order, its prefixes and
the intersections surviving the comparisons. -/
structure Trial (M H : Model α Refined) (P D : Finset α) (v : α)
    (N : Finset α) (q : Refined) (p : List (Step α))
    (held : Bool) (U F : Finset α) (r : List (Step α)) : Prop where
  passage : M.Passage ∅ U r
  saving : M.price U < 0
  clip : Clip M q U F
  full : held = false → D = ∅
  clean : Disjoint F (P ∪ D)
  fixed : ∀ a ∈ p, a.2 ⊆ F
  upper : restore P D v (U ∩ F) ⊆ N
  last : held = true → ∀ a ∈ r, v ∉ a.1
  permit : ∀ a ∈ r, ∀ B ⊆ (a.2 \ a.1) ∪ (if v ∈ a.2 then D else ∅), H.permit B
  price : ∀ X Y, X ⊆ Y → Y ⊆ U ∩ F →
    (held = true → v ∈ X → X = U ∩ F) →
    H.step (restore P D v X) (restore P D v Y) ≤ M.step X Y + H.price P

lemma restored_subset (P D : Finset α) (v : α) {X Y S T : Finset α} (hy : Y ⊆ T)
    (hx : Y \ X ⊆ T \ S) :
    restore P D v Y \ restore P D v X ⊆ (T \ S) ∪ (if v ∈ T then D else ∅) := by
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  have hn' : z ∉ X := by
    intro hh
    apply hn
    unfold restore
    split <;> simp [hh]
  have hnp : z ∉ P := fun hp => hn (mem_union_right _ hp)
  have he := (mem_union.mp hz).resolve_right hnp
  by_cases hv : v ∈ Y
  · rw [if_pos hv] at he
    rw [if_pos (hy hv)]
    exact mem_union.mpr ((mem_union.mp he).imp_left fun h => hx (mem_sdiff.mpr ⟨h,hn'⟩))
  · rw [if_neg hv] at he
    exact mem_union_left _ (hx (mem_sdiff.mpr ⟨he,hn'⟩))

namespace Trial

variable (h : Trial M H P D v N q p held U F r)
include h

lemma savingUnder (hp : TrueOrder M H P D v l s q p)
    (hb : (signed M l s).Better r p) : Saving M q U r := by
  have hdown : Downward (fun z : Signed => (ofLex z).1 ≤ q) := by
    intro a b hab hb
    exact (Prod.Lex.toLex_le_toLex'.mp hab).1.trans hb
  exact ⟨h.passage,hb.under hdown hp.cost,h.saving.trans_eq hp.zero.symm⟩

lemma free (hc : Chopped M F r t) (ht : M.Passage ∅ V t) :
    ∀ a ∈ t, Free P D v a := by
  intro a ha
  obtain ⟨e,he,rfl,_⟩ := hc a ha
  have hd := h.clean.mono_left (show e.2 ∩ F ⊆ F from inter_subset_right)
  refine ⟨(ht.mem ha).2.1.1, (disjoint_union_right.mp hd).1,
    (disjoint_union_right.mp hd).2,?_⟩
  cases hs : held with
  | false => exact .inl (h.full hs)
  | true => exact .inr (fun hm => h.last hs e he (mem_inter.mp hm).1)

lemma keys (hc : Chopped M F r t) (ht : M.Passage ∅ V t) (hv : V ⊆ U ∩ F) :
    ∀ a ∈ t, Free P D v a ∧ H.key (imageStep P D v a) ≤ M.key a + H.price P := by
  intro a ha
  refine ⟨h.free hc ht a ha, h.price a.1 a.2 (ht.mem ha).2.1.1
    ((ht.mem ha).2.2.1.trans hv) ?_⟩
  intro hs hm
  obtain ⟨e,he,rfl,_⟩ := hc a ha
  exact False.elim (h.last hs e he (mem_inter.mp hm).1)

lemma passage_image (hc : Chopped M F r t) (ht : M.Passage ∅ V t) (l : List α) (s : Bool) :
    (signed H l s).Passage P (restore P D v V) (t.map (imageStep P D v)) := by
  have hp : ∀ a ∈ t, (signed H l s).permit (restore P D v a.2 \ restore P D v a.1) := by
    intro a ha
    obtain ⟨e,he,rfl,_⟩ := hc a ha
    exact h.permit e he _ (restored_subset P D v inter_subset_left (meet_move_subset ..))
  simpa only [restore,notMem_empty,↓reduceIte,empty_union] using
    restore_passage ht (h.free hc ht) hp

lemma saves (hp : TrueOrder M H P D v l s q p)
    (hc : Chopped M F r t) (ht : Saving M q V t) (hv : V ⊆ U ∩ F) :
    H.price (restore P D v V) < H.price P := by
  have hh := h.price V V (Subset.refl _) hv
    (fun hs hm => hc.last h.passage ht.passage (h.last hs) hm)
  calc
    H.price (restore P D v V) ≤ M.price V + H.price P := hh
    _ < M.price ∅ + H.price P := add_lt_add_left ht.saves _
    _ = H.price P := by rw [hp.zero,zero_add]

theorem not_better (hp : TrueOrder M H P D v l s q p)
    (best : (signed H l s).Sorted P N (fun W => H.price W < H.price P)
      Z (p.map (imageStep P D v))) : ¬ (signed M l s).Better r p := by
  intro hb
  obtain ⟨W,t,hw,ht,hc⟩ := h.clip (Subset.refl _) (h.savingUnder hp hb)
  have he := restored s hp.disjoint hp.guarded (M := M) (H := H) (δ := H.price P)
    (p := p) (fun a ha => ⟨(hp.exactKey a ha).1,h.fixed a ha,(hp.exactKey a ha).2⟩)
    (fun _ ha => (h.passage.mem ha).2.1.1) hc (h.keys hc ht.passage hw)
  exact best.best ((restore_mono hw).trans h.upper) (h.saves hp hc ht hw)
    (h.passage_image hc ht.passage l s) (he.better hb)

end Trial

theorem winner {models : κ → Model α Signed} {o : List (Offer κ α)}
    {u : Offer κ α} (hu : u ∈ o) (hm : models u.1 = signed M l s)
    (hp : TrueOrder M H P D v l s q (path u.2))
    (best : (signed H l s).Sorted P N (fun W => H.price W < H.price P)
      Z ((path u.2).map (imageStep P D v)))
    (others : ∀ a ∈ o, a.1 = u.1 → ∃ held W F,
      Trial M H P D v N q (path u.2) held W F (path a.2)) :
    u ∈ Local.best models o := by
  refine mem_best.mpr ⟨hu,?_⟩
  intro a ha hb
  obtain ⟨hk,hh⟩ := hb
  obtain ⟨_,_,_,ht⟩ := others a ha hk
  rw [hk,hm] at hh
  exact ht.not_better hp best hh

end Planar.Sweep.Local
end

-- Planar.TreeLocalRead
section
/-!
# Reading true local offers

Removing a common initial position does not change any movements.
For a held order only the last movement is shortened. The decoded
step list restores to exactly the original step list in both cases.
-/

namespace Planar.Sweep.Local

open Finset Demand Stack.Movement
variable {α β γ : Type} [DecidableEq α] {M : Model α β} {H : Model α γ}
    {P X Y S T A : Finset α} {v : α} {p : List (Step α)}

def strip (P : Finset α) (e : Step α) : Step α := (e.1 \ P,e.2 \ P)

lemma moves_strip (hp : P ⊆ X) :
    (Y \ P) \ (X \ P) = Y \ X := by
  ext x
  simp only [mem_sdiff]
  have := @hp x
  tauto

lemma passage_strip (hp : H.Passage X Y p) (hs : P ⊆ X) (he : H.permit = M.permit) :
    M.Passage (X \ P) (Y \ P) (p.map (strip P)) := by
  induction hp with
  | nil => exact .nil _
  | @cons S X Y p hi hm _ ih =>
    have hh : S \ P ⊂ X \ P := by
      refine ⟨fun _ h => mem_sdiff.mpr ⟨hi.1 (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,
        fun h => ?_⟩
      have hh' := sdiff_eq_empty_iff_subset.mpr h
      rw [moves_strip hs] at hh'
      exact hi.2 (sdiff_eq_empty_iff_subset.mp hh')
    rw [he] at hm
    exact .cons hh (by rw [moves_strip hs]; exact hm) (ih (hs.trans hi.1))

lemma read_strip (hp : H.Passage P Y p) :
    read ∅ (moves p) = (Y \ P,p.map (strip P)) := by
  have hh := passage_strip hp Subset.rfl rfl
  have hm : moves (p.map (strip P)) = moves p := by
    rw [moves,moves,List.map_map]
    exact List.map_congr_left (fun e he => moves_strip (hp.mem he).1)
  rw [← hm]
  simpa only [sdiff_self,bot_eq_empty,moves] using read_moves hh

lemma path_strip (hp : H.Passage P Y p) : path (moves p) = p.map (strip P) := by
  rw [path,read_strip hp]

lemma path_recover (hp : H.Passage P Y p) : moves (path (moves p)) = moves p := by
  rw [path_strip hp,moves,moves,List.map_map]
  exact List.map_congr_left (fun e he => moves_strip (hp.mem he).1)

lemma restore_strip (hp : H.Passage P Y p) (h : A = ∅ ∨ v ∉ Y) :
    (path (moves p)).map (imageStep P A v) = p := by
  rw [path_strip hp,List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro e he
  have he' {Z : Finset α} (hl : P ⊆ Z) (hu : Z ⊆ Y) :
      restore P A v (Z \ P) = Z := by
    rcases h with ha | hv
    · simp [restore,ha,sdiff_union_of_subset hl]
    · have hne : v ∉ Z \ P := fun hh => hv (hu (mem_sdiff.mp hh).1)
      rw [restore,if_neg hne,sdiff_union_of_subset hl]
  obtain ⟨hl,hi,hu,_⟩ := hp.mem he
  exact Prod.ext (he' hl (hi.1.trans hu)) (he' (hl.trans hi.1) hu)

namespace Colors
variable {c : Colors α}

def heldMoves (c : Colors α) (A : Finset α) (p : List (Step α)) :=
  moves p ++ [c.G \ A]

lemma left_end (c : Colors α) : (c.P ∪ c.L) \ c.P = c.L := by
  ext x
  simp only [mem_sdiff,mem_union]
  exact ⟨fun ⟨hh,h⟩ => hh.resolve_left h,
    fun h => ⟨.inr h,disjoint_left.mp c.pl.symm h⟩⟩

lemma read_held (hp : H.Passage c.P (c.P ∪ c.L) p) (A : Finset α) :
    read ∅ (c.heldMoves A p) =
      (c.lastSites A,path (moves p) ++ [(c.L,c.lastSites A)]) := by
  rw [heldMoves,read_snoc,read_strip hp,path_strip hp,left_end]
  rfl

lemma path_held (hp : H.Passage c.P (c.P ∪ c.L) p) (A : Finset α) :
    path (c.heldMoves A p) = path (moves p) ++ [(c.L,c.lastSites A)] :=
  congrArg Prod.snd (read_held hp A)

lemma last_move (c : Colors α) (A : Finset α) :
    c.lastSites A \ c.L = c.G \ A := by
  ext x
  simp only [lastSites,mem_sdiff,mem_union]
  exact ⟨fun ⟨hh,h⟩ => hh.resolve_left h,fun h => ⟨.inr h,disjoint_left.mp c.lg.symm h.1⟩⟩

lemma moves_held (hp : H.Passage c.P (c.P ∪ c.L) p) (A : Finset α) :
    moves (path (c.heldMoves A p)) = c.heldMoves A p := by
  rw [path_held hp,moves,List.map_append]
  change moves (path (moves p)) ++ [c.lastSites A \ c.L] = _
  rw [path_recover hp,last_move]
  rfl

lemma restore_last (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A) :
    restore c.P A v (c.lastSites A) = c.P ∪ c.L ∪ c.G := by
  have hh : v ∈ c.lastSites A := mem_union_right _ (mem_sdiff.mpr ⟨hv,hn⟩)
  rw [restore,if_pos hh,lastSites,union_assoc c.L,sdiff_union_of_subset ha,
    union_comm _ c.P,← union_assoc]

lemma restore_held (hp : H.Passage c.P (c.P ∪ c.L) p)
    (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A) :
    (path (c.heldMoves A p)).map (imageStep c.P A v) =
      p ++ [(c.P ∪ c.L,c.P ∪ c.L ∪ c.G)] := by
  have hl := disjoint_left.mp c.lg.symm hv
  have hh : v ∉ c.P ∪ c.L := notMem_union.mpr ⟨disjoint_left.mp c.pg.symm hv,hl⟩
  rw [path_held hp,List.map_append,restore_strip hp (.inr hh),List.map_singleton,
    imageStep,restore_last ha hv hn]
  simp [restore,hl,union_comm]

lemma held_passage (hp : H.Passage c.P (c.P ∪ c.L) p) (he : H.permit = M.permit)
    (hv : v ∈ c.G) (hn : v ∉ A) (hm : M.permit (c.G \ A)) :
    M.Passage ∅ (c.lastSites A) (path (c.heldMoves A p)) := by
  have hh := passage_strip hp Subset.rfl he
  rw [sdiff_self,left_end,← path_strip hp] at hh
  rw [path_held hp]
  refine hh.append (Model.Passage.single ⟨subset_union_left,fun h => ?_⟩ ?_)
  · exact disjoint_left.mp c.lg.symm hv (h (mem_union_right _ (mem_sdiff.mpr ⟨hv,hn⟩)))
  · rw [c.last_move]; exact hm

end Colors
end Planar.Sweep.Local
end

-- Planar.TreeLocalOmit
section
/-!
# Removing old and displaced sites in held offers

If a nonspecial demand meets a surviving extra, the argument test
forces the entire support into the old, displaced and residual sites.
Its price therefore changes by exactly the ordinary increment.
-/

namespace Planar.Sweep.Local.Colors

open Finset Demand
variable {α ι : Type} [DecidableEq α] {D A W X Y : Finset α}
    {v : α} {c : Colors α}

lemma Tested.extra_support (h : c.Tested A W D) (ha : A ⊆ c.G)
    (hs : ¬ c.special D) (he : ¬ Disjoint D (W ∩ (c.P ∪ A))) :
    c.marks D A = ∅ ∧ D ⊆ c.P ∪ A ∪ c.T := by
  obtain ⟨x,hd,hx⟩ := not_disjoint_iff.mp he
  obtain ⟨hw,hm⟩ := mem_inter.mp hx
  have hn : x ∉ c.marks D A := fun h' => disjoint_left.mp (h.unmarked hs) h' hw
  by_cases hh : c.hidden D
  · have hs' : D ⊆ c.U ∪ A := by
      by_contra ht
      apply hn
      rw [marks,source,if_pos hh,if_neg ht]
      exact mem_inter.mpr ⟨hd,union_subset_union (show c.P ⊆ c.U from subset_union_left) (Subset.refl A) hm⟩
    have hr : Disjoint D c.R := not_not.mp (fun h => hs
      (.inl ((c.omega_out (c.hidden_O hh) hh.2.1).mpr h)))
    rw [marks,source,if_pos hh,if_pos hs']
    refine ⟨rfl,fun y hy => mem_union_left _ ?_⟩
    rcases mem_union.mp (hs' hy) with hu | ha
    · exact mem_union_left _ ((mem_union.mp hu).resolve_right (disjoint_left.mp hr hy))
    · exact mem_union_right _ ha
  · rw [marks,source,if_neg hh,empty_union] at hn ⊢
    split
    · rename_i ht
      exact ⟨rfl,ht.trans (Subset.trans subset_union_right subset_union_left)⟩
    · rename_i ht
      rw [if_neg ht] at hn
      have hp : ¬ Disjoint D c.P := not_disjoint_iff.mpr ⟨x,hd,
        (mem_union.mp hm).resolve_right (fun ha => hn (mem_inter.mpr ⟨hd,ha⟩))⟩
      have hu : ¬ Disjoint D c.U := fun h => hp (disjoint_union_right.mp h).1
      have hl := misses_L hp (fun h => hs (.inl h)) (fun h => hs (.inr (.inl h)))
      have hj := (disjoint_union_right.mp hl).2
      have hg : Disjoint D c.G := by
        by_contra hg
        by_cases ht : Disjoint D c.T
        · exact hh ⟨hu,hj,hg,ht⟩
        · exact hs (.inr (.inr ⟨hu,hj,hg,ht⟩))
      refine ⟨disjoint_iff_inter_eq_empty.mp (hg.mono_right ha),?_⟩
      intro y hy
      rcases mem_union.mp (c.noL.mpr hl hy) with hp | ho
      · exact mem_union_left _ (mem_union_left _ hp)
      · exact mem_union_right _ ((mem_union.mp ho).resolve_left (disjoint_left.mp hg hy))

lemma clean_seed (hv : v ∈ c.G) (hn : v ∉ A) : v ∉ c.P ∪ A :=
  notMem_union.mpr ⟨disjoint_left.mp c.pg.symm hv,hn⟩

variable [Fintype α]

lemma Tested.unmarked_inc (h : c.Tested A W D) (ha : A ⊆ c.G)
    (hv : v ∈ c.G) (hn : v ∉ A) (hs : ¬ c.special D)
    (hi : X ⊆ Y) (hy : Y ⊆ W ∩ (c.P ∪ A)) :
    Increment (.mixed (replace v (c.marks D A) D)) D (c.P ∪ A)ᶜ c.T X Y := by
  by_cases he : Disjoint D (W ∩ (c.P ∪ A))
  · have hd : Disjoint (replace v (c.marks D A) D) Y := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
      split at hx'
      · exact clean_seed hv hn (mem_inter.mp (hy hx')).2
      · exact disjoint_left.mp he hy' (hy hx')
    rw [Increment,Atom.charge,Atom.charge,mixed_stationary D c.T hi (he.mono_right hy),
      mixed_stationary _ _ hi hd,add_comm]
  · obtain ⟨hm,hsub⟩ := h.extra_support ha hs he
    rw [hm,replace_disjoint v (by simp)]
    have ht : Disjoint (c.P ∪ A) c.T :=
      disjoint_union_left.mpr ⟨c.pt,c.gt.mono_left ha⟩
    refine mixed_same (fun _ hx => mem_compl.mpr (disjoint_left.mp ht.symm hx)) ?_ X Y
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨hl,hr⟩ := mem_sdiff.mp hm
    exact (mem_compl.mp hl) ((mem_union.mp (hsub hx)).resolve_right hr)

lemma Tested.exclude (h : c.Tested A W D) (ha : A ⊆ c.G)
    (hv : v ∈ c.G) (hn : v ∉ A) (hi : X ⊆ Y) (hy : Y ⊆ W ∩ (c.P ∪ A)) :
    Increment (c.held v A D) D (c.P ∪ A)ᶜ c.T X Y := by
  have he (hs : c.special D) : fee D (X ∪ c.T) (Y ∪ c.T) ≤ fee D c.T c.T := by
    by_cases ht : Disjoint D c.T
    · exact le_of_eq (mixed_stationary D _ hi ((h.no_extra ha hs ht).mono_right hy))
    · exact fee_nonpos hi ht
  unfold held
  split
  · rename_i hw
    refine slots_inc _ ?_ (he (.inl hw))
    exact fun _ hx => mem_compl.mpr (disjoint_left.mp (last_clean ha)
      (mem_union_left _ (mem_inter.mp hx).2))
  · rename_i hw
    split
    · rename_i ht
      exact slots_inc _ (singleton_subset_iff.mpr (mem_compl.mpr (clean_seed hv hn)))
        (he (.inr (.inl ht.1)))
    split
    · rename_i hs
      exact slots_inc _ (empty_subset _) (he (.inr hs))
    · rename_i hs
      exact h.unmarked_inc ha hv hn (not_or.mpr ⟨hw,hs⟩) hi hy

variable [Fintype ι] {d : ι → Finset α} {w : ι → Refined}
    {ds : Charges α} {es : Edges α}

theorem held_exclude (ex : Expansion ds es d w) (p : Finset α → Prop)
    (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A) (ht : ∀ i, c.Tested A W (d i)) :
    Dominates ((c.heldPrice d w v A).model w p) (refined ds es p)
      (c.P ∪ A)ᶜ c.T (W ∩ (c.P ∪ A)) :=
  embedded ex _ _ (.inl (mem_compl.mpr (clean_seed hv hn)))
    (fun i _ _ hi hy => (ht i).exclude ha hv hn hi hy)

end Planar.Sweep.Local.Colors
end

-- Planar.TreeLocalCap
section
/-!
# The extra full-case upper bound

Reversal turns the comparison into the meet projection for a deletion
from the opposite anchor. Thus the same addition barrier works here
as for the other two intersections.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α ι : Type} [DecidableEq α] {X Y W U V L T : Finset α}
    {M : Model α Refined}

lemma shift_meet (hl : M.Laws) (hd : Disjoint U W) (hi : X ⊆ Y) (hy : Y ⊆ W) :
    M.step X Y + M.price (W ∪ U) ≤ M.step (X ∪ U) (Y ∪ U) + M.price W := by
  have he {Z : Finset α} (hz : Z ⊆ W) : (Z ∪ U) ∩ W = Z := by
    rw [union_inter_distrib_right,inter_eq_left.mpr hz,
      disjoint_iff_inter_eq_empty.mp hd,union_empty]
  have hw : Y ∪ U ∪ W = W ∪ U := by
    rw [union_right_comm,union_eq_right.mpr hy]
  have h := hl.meet (union_subset_union hi (Subset.refl U)) W
  rw [he (hi.trans hy),he hy,hw] at h
  exact h

variable [Fintype α] {ds : Charges α} {es : Edges α}
    {p : Finset α → Prop}

lemma opposite_comparison (hl : (refined ds es p).Laws) (hd : Disjoint U T)
    (hw : W ⊆ T) (hi : X ⊆ Y) :
    (refined ds es p).step (X ∪ Wᶜ) (Y ∪ Wᶜ) - (refined ds es p).price Wᶜ ≤
      (Full.model ds es p U T).step (X ∪ Wᶜ) (Y ∪ Wᶜ) -
      (Full.model ds es p U T).price Wᶜ := by
  have hi' : W \ Y ⊆ W \ X := fun _ hx =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,mt (@hi _) (mem_sdiff.mp hx).2⟩
  have he (Z : Finset α) : Z ∪ Wᶜ = (W \ Z)ᶜ := by
    ext x
    simp only [mem_union,mem_compl,mem_sdiff]
    tauto
  rw [he X,he Y,Model.price,Model.price,refined_reverse,refined_reverse,
    ← add_sub_add_right_eq_sub
      ((Full.model ds es p U T).step (W \ X)ᶜ (W \ Y)ᶜ) _ ((refined ds es p).price (T ∪ U)),
    Full.model_right ds es p hd hi' (sdiff_subset.trans hw),
    Full.model_right ds es p hd (Subset.refl W) hw,add_sub_add_left_eq_sub]
  exact sub_le_sub_iff.mpr (shift_meet hl (hd.mono_right hw) hi' sdiff_subset)

namespace Colors

variable [Fintype ι] {d : ι → Finset α} {w : ι → Refined}
    {c : Colors α}

theorem full_cap (ex : Expansion ds es d w) (hl : (refined ds es p).Laws)
    (v : α) (hw : W ⊆ c.O) :
    Dominates ((c.fullPrice d v).model w p) (refined ds es p)
      (Wᶜ \ c.P) Wᶜ W := by
  intro X Y hi hy
  have hp : c.P ⊆ Wᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp c.po hx ∘ @hw _)
  have he := opposite_comparison hl c.uo hw hi
  have hd : Disjoint (Wᶜ \ c.P) c.P := disjoint_left.mpr
    (fun _ hx => (mem_sdiff.mp hx).2)
  have hd' := disjoint_union_left.mpr ⟨c.po.symm.mono_left (hy.trans hw),hd⟩
  have hs := full_step ex c p v (union_subset_union_left hi) hd'
  have ht := full_step ex c p v (Subset.refl _) hd
  rw [sdiff_union_of_subset hp] at ht
  rw [union_assoc,union_assoc Y,sdiff_union_of_subset hp] at hs
  simp only [Model.price] at he
  rw [hs,ht,add_sub_add_right_eq_sub] at he
  exact sub_le_sub_iff.mp he

end Colors
end Planar.Sweep.Local
end

-- Planar.TreeLocalProjection
section
/-!
# Consecutive projections of local orders

The exterior and old-shore projections apply in both cases. The full
case also honors the opposite anchor. The comparison hypotheses are
ordinary fixedness statements with a strict cap above the threshold.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α ι : Type} [DecidableEq α] {N F T B C L W A X Y : Finset α}
    {M H : Model α Refined} {q : Refined} {c : Colors α} {v : α}

lemma Dominates.smaller (hd : Dominates M H F T L) (hs : C ⊆ L) :
    Dominates M H F T C :=
  fun _ _ hi hy => hd hi (hy.trans hs)

variable [Fintype α] [Fintype ι] {d : ι → Finset α} {w : ι → Refined}
    {ds : Charges α} {es : Edges α} {p : Finset α → Prop}

structure FullBarriers (c : Colors α) (H : Model α Refined)
    (q : Refined) (N B W : Finset α) : Prop where
  active : c.L ⊆ B
  anchor : W ⊆ c.O
  outside : Barrier H q B (N \ B)
  exclude : Barrier H q c.O (B ∩ c.P)
  cap : Barrier H q Wᶜ (B ∩ W)

structure HeldBarriers (c : Colors α) (H : Model α Refined)
    (q : Refined) (N B A : Finset α) : Prop where
  active : c.L ⊆ B
  last : c.G ⊆ B
  outside : Barrier H q B (N \ B)
  exclude : Barrier H q c.T (B ∩ (c.P ∪ A))

lemma full_clip (ex : Expansion ds es d w) (hl : (refined ds es p).Laws)
    (h : FullBarriers c (refined ds es p) q N B W) (v : α) :
    Clip ((c.fullPrice d v).model w p) q N ((B ∩ c.Pᶜ) ∩ (Wᶜ \ c.P)) := by
  have hm := (c.fullPrice d v).laws ex.nonneg le_rfl hl.hered
  have hz := (c.fullPrice d v).zero w p
  have h₁ := (Colors.full_exterior ex p v h.active (N \ B)).clip hm hz hl rfl
    (N := N) Subset.rfl h.outside
  have h₂ : (N ∩ B) \ c.Pᶜ ⊆ B ∩ c.P := by
    intro x hx
    obtain ⟨hh,hp⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hh).2,not_not.mp (mt mem_compl.mpr hp)⟩
  have h₂' := ((Colors.full_exclude ex p c v).smaller inter_subset_right).clip
    hm hz hl rfl h₂ h.exclude
  have h₃ : (N ∩ (B ∩ c.Pᶜ)) \ (Wᶜ \ c.P) ⊆ B ∩ W := by
    intro x hx
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hb,hp⟩ := mem_inter.mp (mem_inter.mp hh).2
    exact mem_inter.mpr ⟨hb,not_not.mp (fun h => hn
      (mem_sdiff.mpr ⟨mem_compl.mpr h,mem_compl.mp hp⟩))⟩
  exact (h₁.trans h₂').trans
    (((Colors.full_cap ex hl v h.anchor).smaller inter_subset_right).clip
      hm hz hl rfl h₃ h.cap)

lemma held_clip (ex : Expansion ds es d w) (hl : (refined ds es p).Laws)
    (h : HeldBarriers c (refined ds es p) q N B A)
    (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A)
    (hw : W ⊆ N) (ht : ∀ i, c.Tested A W (d i)) :
    Clip ((c.heldPrice d w v A).model w p) q W (B ∩ (c.P ∪ A)ᶜ) := by
  have hm := (c.heldPrice d w v A).laws ex.nonneg
    (nonnegative ex.nonneg d (c.shifted d A)) hl.hered
  have hz := (c.heldPrice d w v A).zero w p
  have h₁ := (Colors.held_exterior ex p hv ha h.active h.last (N \ B)).clip
    hm hz hl rfl (N := N) Subset.rfl h.outside
  have h₂ : (W ∩ B) \ (c.P ∪ A)ᶜ ⊆ B ∩ (c.P ∪ A) := by
    intro x hx
    obtain ⟨hh,hp⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hh).2,not_not.mp (mt mem_compl.mpr hp)⟩
  have h₃ : (W ∩ B) \ (c.P ∪ A)ᶜ ⊆ W ∩ (c.P ∪ A) := by
    intro x hx
    obtain ⟨hh,hp⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hh).1,not_not.mp (mt mem_compl.mpr hp)⟩
  exact (h₁.smaller hw).trans (((Colors.held_exclude ex p ha hv hn ht).smaller h₃).clip
    hm hz hl rfl Subset.rfl (h.exclude.smaller h₂))

end Planar.Sweep.Local
end

-- Planar.TreeLocalTrue
section
/-!
# True extended orders

A real cap is reduced by the price of the old shore. On actual steps
the same shift works in both the held and the full comparison.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α ι : Type} [DecidableEq α] {N P Z F A X Y : Finset α}
    {M H : Model α Refined} {k q : Refined} {c : Colors α} {v : α}
    {l : List α} {s : Bool} {r : List (Step α)}

lemma trueOrder_of_exact (hd : Disjoint A P) (hg : Protected l v A)
    (hz : M.price ∅ = 0)
    (he : ∀ a ∈ r, Free P A v a ∧ H.key (imageStep P A v a) = M.key a + H.price P)
    (hk : H.Under (· ≤ k) (r.map (imageStep P A v))) :
    TrueOrder M H P A v l s (k - H.price P) r := by
  refine ⟨hd,hg,hz,he,?_⟩
  intro a ha
  have hh := hk (imageStep P A v a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [(he a ha).2] at hh
  exact le_sub_iff_add_le.mpr hh

variable [Fintype ι] {d : ι → Finset α} {w : ι → Refined}
    {ds : Charges α} {es : Edges α} {p : Finset α → Prop}

namespace Colors

theorem full_order (ex : Expansion ds es d w) (v : α) (l : List α) (s : Bool)
    (hp : (Full.model ds es p c.U c.O).Passage c.P Z r)
    (hk : (Full.model ds es p c.U c.O).Under (· ≤ k) r) :
    TrueOrder ((c.fullPrice d v).model w p) (Full.model ds es p c.U c.O)
      c.P ∅ v l s (k - (Full.model ds es p c.U c.O).price c.P) (path (moves r)) := by
  refine trueOrder_of_exact (by simp) (.inl rfl) ((c.fullPrice d v).zero w p) ?_ ?_
  · intro a ha
    rw [path_strip hp] at ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    have hi : e.1 \ c.P ⊆ e.2 \ c.P := fun _ hx =>
      mem_sdiff.mpr ⟨(hp.mem he).2.1.1 (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have hd : Disjoint (e.2 \ c.P) c.P := disjoint_left.mpr
      (fun _ hx => (mem_sdiff.mp hx).2)
    refine ⟨⟨hi,hd,by simp [strip],.inl rfl⟩,?_⟩
    simpa [Model.key,imageStep,restore,strip] using full_step ex c p v hi hd
  · rw [restore_strip hp (.inl rfl)]
    exact hk

lemma held_shape (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A)
    (hp : H.Passage c.P (c.P ∪ c.L) r)
    {e : Step α} (he : e ∈ path (c.heldMoves A r)) :
    Free c.P A v e ∧ v ∉ e.1 ∧ e.2 ⊆ c.lastSites A ∧
      ∀ D, c.HeldStep A v e.1 e.2 True D := by
  have hh : e.1 ⊆ e.2 ∧ e.1 ⊆ c.L ∧ (e.2 ⊆ c.L ∨ e.2 = c.lastSites A) := by
    rw [path_held hp] at he
    rcases List.mem_append.mp he with he | he
    · have hq := passage_strip hp Subset.rfl rfl
      rw [left_end,← path_strip hp] at hq
      obtain ⟨_,hi,hu,_⟩ := hq.mem he
      exact ⟨hi.1,hi.1.trans hu,.inl hu⟩
    · rw [List.mem_singleton.mp he]
      exact ⟨subset_union_left,Subset.rfl,.inr rfl⟩
  obtain ⟨hi,hx,hy⟩ := hh
  have hfree := true_step ha hv hn ∅ hi hx hy
  have hne : v ∉ e.1 := fun hh => disjoint_left.mp c.lg (hx hh) hv
  exact ⟨⟨hi,hfree.old,hfree.removed,.inr hne⟩,hne,
    hy.elim (fun h => h.trans subset_union_left) subset_of_eq,
    fun D => true_step ha hv hn D hi hx hy⟩

theorem held_order (ex : Expansion ds es d w) (s : Bool)
    (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A) (hg : Protected l v A)
    (hp : (Held.model ds es p c.U c.O).Passage c.P (c.P ∪ c.L) r)
    (hk : (Held.model ds es p c.U c.O).Under (· ≤ k)
      (r ++ [(c.P ∪ c.L,c.P ∪ c.L ∪ c.G)])) :
    TrueOrder ((c.heldPrice d w v A).model w p) (Held.model ds es p c.U c.O)
      c.P A v l s (k - (Held.model ds es p c.U c.O).price c.P)
      (path (c.heldMoves A r)) := by
  refine trueOrder_of_exact (c.pg.symm.mono_left ha) hg ((c.heldPrice d w v A).zero w p)
    ?_ ?_
  · intro a h
    obtain ⟨hf,he,_,hs⟩ := held_shape ha hv hn hp h
    exact ⟨hf,held_eq ex p (fun i => hs (d i)) he⟩
  · rw [restore_held hp ha hv hn]
    exact hk

end Colors
end Planar.Sweep.Local
end

-- Planar.TreeLocalTerminal
section
/-!
# Local terminal savings

A held terminal pays the hidden credit before subtracting the computed
credit. Its intermediate value is bounded by the relative cost of
the last real step. If displacement is empty the correction is exact.
-/

namespace Planar.Sweep.Local

open Finset Demand Held
variable {α ι : Type} [DecidableEq α] {D S O P Z A X Y : Finset α}
    {v : α} {c : Colors α} {k : Refined}

lemma held_monotone (S O D : Finset α) (hi : X ⊆ Y) :
    heldFee S O D Y Y ≤ heldFee S O D X Y := by
  unfold heldFee
  split
  · exact fee_right ..
  · split
    · exact add_le_add (miss_anti _ hi) (miss_anti _ hi)
    · exact miss_anti _ hi

namespace Colors

def beforeLast (c : Colors α) := c.P ∪ c.L

def afterLast (c : Colors α) := c.beforeLast ∪ c.G

lemma before_G (c : Colors α) : Disjoint c.beforeLast c.G :=
  disjoint_union_left.mpr ⟨c.pg,c.lg⟩

lemma before_U (c : Colors α) : c.U ⊆ c.beforeLast :=
  union_subset_union (Subset.refl _) subset_union_left

lemma hidden_charge (hh : c.hidden D) :
    heldFee c.U c.O D c.afterLast c.afterLast + 1 =
      heldFee c.U c.O D c.beforeLast c.afterLast := by
  have hn : ¬ (Disjoint D c.U ∨ Disjoint D c.O) := not_or.mpr ⟨hh.1,c.hidden_O hh⟩
  have hs : D ∩ c.U ⊆ c.beforeLast := inter_subset_right.trans c.before_U
  have hs' : D ∩ c.U ⊆ c.afterLast := hs.trans subset_union_left
  have ho : D ∩ c.O ⊆ c.afterLast := by
    intro x hx
    obtain ⟨hd,hx⟩ := mem_inter.mp hx
    exact mem_union_right _ ((mem_union.mp hx).resolve_right (disjoint_left.mp hh.2.2.2 hd))
  have ho' : ¬ D ∩ c.O ⊆ c.beforeLast := by
    intro ht
    obtain ⟨x,hd,hx⟩ := not_disjoint_iff.mp hh.2.2.1
    exact disjoint_left.mp c.before_G (ht (mem_inter.mpr ⟨hd,mem_union_left _ hx⟩)) hx
  have hj := c.noJ.mpr hh.2.1
  simp only [heldFee,hn,hj,↓reduceIte,miss_zero hs,miss_zero hs',miss_zero ho,miss_one ho']
  omega

variable [Fintype ι] {d : ι → Finset α} {w : ι → Refined}
    {ds : Charges α} {es : Edges α} {p : Finset α → Prop}

theorem before_credit (ex : Expansion ds es d w) (c : Colors α) (p : Finset α → Prop) :
    (Held.model ds es p c.U c.O).price c.afterLast + c.rho d w ≤
      (Held.model ds es p c.U c.O).step c.beforeLast c.afterLast := by
  simp only [Held.model,Model.price,ex.eval,rho_bits]
  rw [← total_add]
  apply total_mono ex.nonneg
  intro i
  by_cases hh : c.hidden (d i)
  · rw [show bit (c.hidden (d i)) = 1 from if_pos hh]
    exact le_of_eq (hidden_charge hh)
  · rw [show bit (c.hidden (d i)) = 0 from if_neg hh,add_zero]
    exact held_monotone _ _ _ subset_union_left

theorem full_negative (ex : Expansion ds es d w) (v : α)
    (hz : c.P ⊆ Z)
    (hs : (Full.model ds es p c.U c.O).price Z < (Full.model ds es p c.U c.O).price c.P) :
    ((c.fullPrice d v).model w p).price (Z \ c.P) < 0 := by
  have hd : Disjoint (Z \ c.P) c.P := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have he := full_step ex c p v Subset.rfl hd
  rw [sdiff_union_of_subset hz] at he
  rw [Model.price,he] at hs
  exact lt_of_add_lt_add_right (hs.trans_eq (zero_add _).symm)

theorem held_negative (ex : Expansion ds es d w)
    (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A)
    (hs : (Held.model ds es p c.U c.O).price c.afterLast <
      (Held.model ds es p c.U c.O).price c.P)
    (hk : (Held.model ds es p c.U c.O).step c.beforeLast c.afterLast ≤ k)
    (hc : A ≠ ∅ → k - (Held.model ds es p c.U c.O).price c.P < c.credit d w A) :
    ((c.heldPrice d w v A).model w p).price (c.lastSites A) < 0 := by
  have he := (held_step ex p (fun i => true_last ha hv hn (d i))).2 trivial
  have hh : v ∈ c.lastSites A := mem_union_right _ (mem_sdiff.mpr ⟨hv,hn⟩)
  rw [restore_last ha hv hn,if_pos hh] at he
  simp only [Model.price,Price.step,heldPrice,if_pos hh]
  apply sub_neg.mpr
  by_cases haz : A = ∅
  · rw [haz,credit_empty]
    subst A
    rw [Model.price,afterLast,beforeLast,he] at hs
    exact sub_neg.mp (lt_of_add_lt_add_right (hs.trans_eq (zero_add _).symm))
  · apply lt_of_le_of_lt _ (hc haz)
    apply le_sub_iff_add_le.mpr
    have hh := (before_credit ex c p).trans hk
    rw [Model.price,afterLast,beforeLast,he,add_right_comm,sub_add_cancel] at hh
    exact hh

end Colors
end Planar.Sweep.Local
end

-- Planar.TreeLocalInsertion
section
/-!
# The threshold for nonempty displacements

The displaced mask would be a saving at the near shore if its credit
were below the threshold. Insertion therefore gives a weak bound. A
single ordinary edge internal to the last group rules out equality.
-/

namespace Planar.Sweep.Local.Colors

open Finset Demand Incidence
variable {α ι : Type} [DecidableEq α] {D S O P Z A X Y : Finset α}
    {v : α} {c : Colors α} {k q : Refined}

def shiftedFee (c : Colors α) (A D : Finset α) :=
  fee D (c.source D ∪ A) (c.source D ∪ A)

lemma shiftedFee_osc (ha : A ⊆ c.G) (D : Finset α) :
    c.shiftedFee A D = osc D (ind (c.source D) + ind A) := by
  have he : ind (c.source D) + ind A = ind (c.source D ∪ A) := by
    funext x
    by_cases hx : x ∈ A
    · have h' := disjoint_left.mp (source_disjoint ha D).symm hx
      simp [ind,bit,hx,h']
    · simp [ind,bit,hx]
  rw [he,osc_ind]
  rfl

lemma hidden_unit (hh : c.hidden D) : fee D c.U c.U = 1 := by
  have he := c.alpha_osc D
  rw [source,if_pos hh,osc_ind] at he
  exact he.trans (if_pos hh)

variable [Fintype α]

lemma shifted_step (c : Colors α) (A D : Finset α) :
    fee D c.U (c.U ∪ A) ≤ c.shiftedFee A D + fee D c.U c.U ∧
    fee D (c.U ∪ A) (c.U ∪ A) + bit (c.hidden D) ≤ c.shiftedFee A D + fee D c.U c.U := by
  by_cases hh : c.hidden D
  · rw [shiftedFee,source,if_pos hh,hidden_unit hh,show bit (c.hidden D) = 1 from if_pos hh]
    exact ⟨le_add_of_nonneg_of_le (bit_bounds _).1 (bit_bounds _).2,le_rfl⟩
  · rw [shiftedFee,source,if_neg hh,empty_union,show bit (c.hidden D) = 0 from if_neg hh,add_zero]
    have he := fee_join D (empty_subset A) c.U
    rw [empty_union,union_comm,empty_inter,Held.fee_disjoint (X := ∅) (Y := ∅)
      (by simp) (by simp),add_zero] at he
    have hz : fee D ∅ A = fee D A A := by
      apply bit_eq.mpr
      simp [Pays,Split]
    rw [hz] at he
    exact ⟨he,(fee_right ..).trans he⟩

variable [Fintype ι] {d : ι → Finset α} {w : ι → Refined}
    {ds : Charges α} {es : Edges α} {p : Finset α → Prop}

omit [Fintype α] in
lemma credit_formula (ex : Expansion ds es d w) (ha : A ⊆ c.G) :
    c.credit d w A = Held.eval ds es (c.shiftedFee A) := by
  rw [credit_eq d w ha,ex.eval]
  exact total_eq (fun i => (shiftedFee_osc ha (d i)).symm)

lemma insert_price (ex : Expansion ds es d w) (ha : A ⊆ c.G) (p : Finset α → Prop) :
    let M := refined ds es p
    M.step c.U (c.U ∪ A) ≤ c.credit d w A + M.price c.U ∧
    M.price (c.U ∪ A) + c.rho d w ≤ c.credit d w A + M.price c.U := by
  dsimp only [Model.price]
  rw [credit_formula ex ha,rho_bits,Held.refined_eval,Held.refined_eval,Held.refined_eval]
  simp only [ex.eval,← Local.total_add]
  exact ⟨total_mono ex.nonneg (fun i => (c.shifted_step A (d i)).1),
    total_mono ex.nonneg (fun i => (c.shifted_step A (d i)).2)⟩

theorem weak_threshold (ex : Expansion ds es d w) (ha : A ⊆ c.G)
    (hp : p A) (hs : c.credit d w A < c.rho d w)
    (hf : (refined ds es p).Fixed ((refined ds es p).relative c.U q) c.U (c.G ∪ c.U)) :
    q ≤ c.credit d w A := by
  by_contra! hlt
  obtain ⟨h₁,h₂⟩ := insert_price ex ha p
  apply hf
  refine ⟨c.U ∪ A,union_subset subset_union_right (ha.trans subset_union_left),
    Model.Reaches.one subset_union_left (fun _ => ⟨?_,?_⟩),?_⟩
  · have he : (c.U ∪ A) \ c.U = A := by
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨h,hh⟩ => h.resolve_left hh,fun h => ⟨.inr h,disjoint_left.mp c.ug.symm (ha h)⟩⟩
    change p _
    rw [he]
    exact hp
  · exact (sub_le_iff_le_add.mpr h₁).trans_lt hlt
  · have hlt' := h₂.trans_lt (add_lt_add_left hs _)
    rw [add_comm (c.rho d w)] at hlt'
    exact lt_of_add_lt_add_right hlt'

end Planar.Sweep.Local.Colors
end

-- Planar.TreeLocalVisible
section
/-!
# Visible length controls every intermediate union

The visible differences of a trial are determined by its normalized
common labels and its private last movement. Their ordinary length
can therefore be checked directly. No entry of the private movement
is part of the class.
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence
variable {α ι κ : Type} [DecidableEq α] {D S C A B X Y : Finset α}
    {d : ι → Finset α} {w : ι → Refined} {a b : ι → α → ℤ}
    {c : Colors α} {ord : List ι}

omit [DecidableEq α] in
lemma equivalent_length (he : Equivalent d a b) (l : List ι) :
    Incidence.length l d a = Incidence.length l d b :=
  congrArg (Incidence.total l) (funext fun i => osc_congr (he i))

omit [DecidableEq α] in
lemma add_same (he : Equivalent d a b) (f : ι → α → ℤ) :
    Equivalent d (a + f) (b + f) := by
  intro i x hx y hy
  have hh := he i x hx y hy
  simp only [Pi.add_apply]
  omega

lemma fee_clip (D X Y : Finset α) :
    osc D (ind (X ∪ Y)) ≤ osc D (ind X + ind Y) := by
  refine osc_le (osc_nonneg ..) ?_
  intro x hx y hy
  have h := sub_le_osc hx hy (ind X + ind Y)
  have := osc_nonneg D (ind X + ind Y)
  have hm (z : α) : ind (X ∪ Y) z = min 1 (ind X z + ind Y z) := by
    by_cases h : z ∈ X <;> by_cases k : z ∈ Y <;> simp [ind,bit,h,k]
  rw [hm,hm]
  simp only [Pi.add_apply] at h
  omega

namespace Colors

def visible (c : Colors α) (d : ι → Finset α) (ord : List ι) :=
  Incidence.length ord d (c.alpha d + lift (ind c.G))

lemma visible_osc (c : Colors α) (D : Finset α) :
    osc D (ind (c.source D) + ind c.G) + osc D (ind (c.source D)) = osc D (ind c.G) := by
  rw [← shiftedFee_osc (Subset.refl _),alpha_osc,shiftedFee,source]
  by_cases hh : c.hidden D
  · have hs : ¬ Split D (c.U ∪ c.G) := by
      rintro ⟨_,x,hx,hn⟩
      exact hn (hidden_cover hh hx)
    have hg : Split D c.G := by
      obtain ⟨x,hd,hx⟩ := not_disjoint_iff.mp hh.1
      exact ⟨not_disjoint_iff.mp hh.2.2.1,x,hd,disjoint_left.mp c.ug hx⟩
    rw [osc_ind,if_pos hh,show bit (c.hidden D) = 1 from if_pos hh]
    simp [fee,Pays,bit,hs,hg]
  · rw [osc_ind,if_neg hh,show bit (c.hidden D) = 0 from if_neg hh,empty_union,add_zero]

lemma visible_total (c : Colors α) (d : ι → Finset α) (ord : List ι) :
    c.visible d ord + Incidence.length ord d (c.alpha d) =
      Incidence.length ord d (lift (ind c.G)) := by
  rw [visible,Incidence.length,Incidence.length,Incidence.length,← Incidence.total_add]
  exact congrArg (Incidence.total ord) (funext fun i => c.visible_osc (d i))

def trialLength (d : ι → Finset α) (ord : List ι) (a : ι → α → ℤ) (C : Finset α) :=
  Incidence.length ord d (a + lift (ind C))

lemma true_length (ha : A ⊆ c.G) (d : ι → Finset α) (ord : List ι) :
    trialLength d ord (c.shifted d A) (c.G \ A) = c.visible d ord := by
  have hd : Disjoint A (c.G \ A) :=
    disjoint_left.mpr (fun _ hx ha => (mem_sdiff.mp ha).2 hx)
  rw [trialLength,equivalent_length (add_same (c.normalized d ha) _),add_assoc,
    ← lift_union hd,union_comm A,sdiff_union_of_subset ha]
  rfl

lemma intermediate_length (ha : A ⊆ c.G) (he : A = X ∪ Y) (hd : Disjoint X Y)
    (hv : trialLength d ord (c.shifted d A) C = c.visible d ord)
    (hl : Incidence.length ord d (c.alpha d + lift (ind Y)) ≤ Incidence.length ord d (c.alpha d)) :
    Incidence.length ord d (lift (ind (C ∪ X))) ≤ Incidence.length ord d (lift (ind c.G)) := by
  have h₁ : Incidence.length ord d (lift (ind (C ∪ X))) ≤
      Incidence.length ord d (lift (ind C) + lift (ind X)) :=
    Incidence.total_le (fun i _ => fee_clip (d i) C X)
  let a := c.alpha d + lift (ind A) + lift (ind C)
  let b := c.alpha d + lift (ind Y)
  have he' : lift (ind C) + lift (ind X) = a + -b := by
    unfold a b
    rw [he,lift_union hd]
    funext i x
    simp only [Pi.add_apply,Pi.neg_apply]
    omega
  have ha' : Incidence.length ord d a = c.visible d ord :=
    (equivalent_length (add_same (c.normalized d ha) (lift (ind C))) ord).symm.trans hv
  rw [he'] at h₁
  refine (h₁.trans (length_add ord d a (-b))).trans ?_
  rw [ha',length_neg,← c.visible_total]
  exact add_le_add le_rfl hl

end Colors

variable [DecidableEq κ] [Fintype κ] {J : κ → Finset α}

lemma joined_partition (ha : ∀ i j, i ≠ j → Disjoint (J i) (J j)) (s : Finset κ) :
    joined J univ = joined J s ∪ joined J sᶜ ∧ Disjoint (joined J s) (joined J sᶜ) := by
  constructor
  · ext x
    simp only [mem_union,mem_joined,mem_univ,true_and,mem_compl]
    constructor
    · rintro ⟨k,hk⟩
      by_cases hs : k ∈ s
      · exact .inl ⟨k,hs,hk⟩
      · exact .inr ⟨k,hs,hk⟩
    · exact fun h => h.elim (fun ⟨k,_,hk⟩ => ⟨k,hk⟩) (fun ⟨k,_,hk⟩ => ⟨k,hk⟩)
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,hm⟩ := mem_joined.mp hx
    obtain ⟨j,hj,hn⟩ := mem_joined.mp hy
    exact disjoint_left.mp (ha i j (fun h => mem_compl.mp hj (h ▸ hi))) hm hn

variable [Fintype α] [Fintype ι] {R : κ → ι → Prop} {v : α}

theorem Corrections.local_cover (h : Corrections c d w ord v R J)
    (hw : ∀ i, 0 ≤ w i) (hd : Detects d w)
    (hv : Colors.trialLength d ord (c.shifted d (joined J univ)) C = c.visible d ord)
    (s : Finset κ) :
    Incidence.length ord d (lift (ind (C ∪ joined J s))) ≤
      Incidence.length ord d (lift (ind c.G)) := by
  obtain ⟨he,hj⟩ := joined_partition (h.disjoint hw hd) s
  exact Colors.intermediate_length (h.subset _) he hj hv (h.ordinary hw hd _)

end Planar.Sweep.Local
end

-- Planar.TreeLocalClass
section
/-!
# Exactly the shared data used by the offer comparison

Each offer carries its own movement list. Full and held prices,
including the seed credit and all final tests, are determined by
the class and the common input.
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence Stack.Movement
variable {α ι : Type} [DecidableEq α] {d : ι → Finset α}
    {w : ι → Refined} {p : Finset α → Prop} {A N : Finset α} {c : Colors α}
    {ord : List ι} {corner : ι → α}

namespace HeldData

def terms (b : HeldData ι α) (full : Bool) (d : ι → Finset α) (i : ι) : Atom α :=
  if b.onBoundary i then .slots (if full then b.high i else ∅) (b.low i)
  else if b.three i then .slots ∅ (if full || !b.last i then ∅ else {b.seed})
  else if full then .mixed (d i)
  else if b.flag i then .slots ∅ ∅
  else .mixed (replace b.seed (b.marks i) (d i))

def labels (b : HeldData ι α) : ι → α → ℤ := fun i => ind (b.marks i)

variable [Fintype ι]

def price (b : HeldData ι α) (full : Bool) (d : ι → Finset α) (w : ι → Refined) :
    Price α ι :=
  ⟨b.terms full d,b.seed,if full then 0 else phi d w b.labels⟩

theorem price_full (b : HeldData ι α) (h : b.boundary = c.boundary d) (w : ι → Refined) :
    b.price true d w = c.fullPrice d b.seed := by
  have he : b.terms true d = fun i => c.full (d i) := by
    funext i
    rw [c.boundary_full]
    unfold terms onBoundary high low three
    rw [h]
    cases (c.boundary d i).2 <;> simp
  rw [price,he]
  rfl

omit [Fintype ι] in
lemma Correct.term {b : HeldData ι α} (h : b.Correct c d A corner) (i : ι) :
    b.terms false d i = c.held b.seed A (d i) := by
  rw [terms,Colors.held]
  by_cases hw : c.omega (d i)
  · rw [if_pos ((h.onBoundary i).mpr hw),if_pos hw,h.low i hw]
    rfl
  rw [if_neg (mt (h.onBoundary i).mp hw),if_neg hw]
  by_cases ht : c.tri (d i)
  · rw [if_pos ((h.three i).mpr ht)]
    by_cases hd : Disjoint (d i) c.T
    · rw [if_pos (And.intro ht hd),(h.lasts i ht).mpr hd]
      rfl
    · rw [if_neg (fun h : c.tri (d i) ∧ Disjoint (d i) c.T => hd h.2),if_pos (Or.inl ht),
        Bool.eq_false_iff.mpr (mt (h.lasts i ht).mp hd)]
      rfl
  rw [if_neg (mt (h.three i).mp ht),if_neg (fun h : c.tri (d i) ∧ Disjoint (d i) c.T => ht h.1)]
  by_cases hf : c.flag (d i)
  · rw [if_pos (Or.inr hf),(h.flags i).mpr hf]
    rfl
  rw [if_neg (not_or.mpr ⟨ht,hf⟩),Bool.eq_false_iff.mpr (mt (h.flags i).mp hf),h.labels]
  rfl

omit [Fintype ι] in
lemma Correct.shifted {b : HeldData ι α} (h : b.Correct c d A corner) :
    b.labels = c.shifted d A := by
  funext i
  exact congrArg ind (h.labels i)

theorem Correct.price {b : HeldData ι α} (h : b.Correct c d A corner) (w : ι → Refined) :
    b.price false d w = c.heldPrice d w b.seed A := by
  rw [HeldData.price,funext h.term,h.shifted]
  rfl

end HeldData

structure Class (ι α : Type) where
  sign : Bool
  full : Bool
  data : HeldData ι α

namespace Class

variable (b : Class ι α)

def heldTests (d : ι → Finset α) (ord : List ι) (corner : ι → α)
    (W : Finset α) (t : List (Step α)) : Prop :=
  b.data.seed ∈ W ∧ b.data.Final d ord corner W ∧
    ∀ a ∈ t, b.data.seed ∉ a.1 ∧
      (b.data.seed ∈ a.2 → Colors.trialLength d ord b.data.labels (a.2 \ a.1) = b.data.visible)

variable [Fintype ι]

def model (d : ι → Finset α) (w : ι → Refined) (p : Finset α → Prop) :=
  (b.data.price b.full d w).model w p

def signedModel (d : ι → Finset α) (w : ι → Refined) (p : Finset α → Prop)
    (l : List α) (b : Class ι α) := signed (b.model d w p) l b.sign

structure Admit (d : ι → Finset α) (w : ι → Refined) (p : Finset α → Prop)
    (N : Finset α) (ord : List ι) (corner : ι → α) (u : List (Finset α)) : Prop where
  sites : (read ∅ u).1 ⊆ N
  path_ok : (b.model d w p).Passage ∅ (read ∅ u).1 (path u)
  negative : (b.model d w p).price (read ∅ u).1 < 0
  final : b.full = false → b.heldTests d ord corner (read ∅ u).1 (path u)

lemma good {u : List (Finset α)} (h : b.Admit d w p N ord corner u) (l : List α) :
    Good (signedModel d w p l) (b,u) :=
  h.path_ok.transfer (fun _ h => h)

end Class
end Planar.Sweep.Local
end

-- Planar.TreeLocalTrial
section
/-!
# Projection certificates for competitors in a true class

The full and held certificates depend only on the common class data,
the decoded competitor and its publicly checked final selection.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α ι : Type} [DecidableEq α] [Fintype α] [Fintype ι]
    {N B W S Z F A X Y U : Finset α} {q : Refined} {c : Colors α} {v : α}
    {r t : List (Step α)} {d : ι → Finset α} {w : ι → Refined}
    {ds : Charges α} {es : Edges α} {p : Finset α → Prop}

namespace Colors

theorem full_trial (ex : Expansion ds es d w) (hl : (refined ds es p).Laws)
    (h : FullBarriers c (refined ds es p) q N B W)
    (hp : c.P ⊆ S) (hs : B ∩ Wᶜ ⊆ S)
    (hr : (Full.model ds es p c.U c.O).Passage c.P Z r)
    (hz : Z \ c.P ⊆ B ∩ Wᶜ)
    (hu : U ⊆ N) (ht : ((c.fullPrice d v).model w p).Passage ∅ U t)
    (hv : ((c.fullPrice d v).model w p).price U < 0) :
    Trial ((c.fullPrice d v).model w p) (Full.model ds es p c.U c.O)
      c.P ∅ v S q (path (moves r)) false U ((B ∩ c.Pᶜ) ∩ (Wᶜ \ c.P)) t := by
  refine ⟨ht,hv,(full_clip ex hl h v).smaller hu,fun _ => rfl,?_,?_,?_,by simp,?_,?_⟩
  · rw [union_empty]
    exact disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (mem_inter.mp hx).2).2)
  · intro a ha x hx
    have hh := passage_strip hr Subset.rfl rfl
    rw [← path_strip hr] at hh
    have hx' := (hh.mem ha).2.2.1 hx
    obtain ⟨hb,hw⟩ := mem_inter.mp (hz hx')
    have hn := (mem_sdiff.mp hx').2
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hb,mem_compl.mpr hn⟩,mem_sdiff.mpr ⟨hw,hn⟩⟩
  · simp only [restore,union_empty,ite_self]
    refine union_subset ?_ hp
    intro x hx
    obtain ⟨hb,hw⟩ := mem_inter.mp (mem_inter.mp hx).2
    exact hs (mem_inter.mpr ⟨(mem_inter.mp hb).1,(mem_sdiff.mp hw).1⟩)
  · intro a ha C hc
    simp only [ite_self,union_empty] at hc
    exact hl.hered hc (ht.mem ha).2.2.2
  · intro X Y hi hy _
    have hd : Disjoint Y c.P := disjoint_left.mpr (fun _ hx =>
      (mem_sdiff.mp (mem_inter.mp (mem_inter.mp (hy hx)).2).2).2)
    simp only [restore,union_empty,ite_self]
    exact le_of_eq (full_step ex c p v hi hd)

theorem held_trial (ex : Expansion ds es d w) (hl : (refined ds es p).Laws)
    (h : HeldBarriers c (refined ds es p) q N B A)
    (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A)
    (hp : c.P ⊆ S) (hs : B ⊆ S)
    (hr : (Held.model ds es p c.U c.O).Passage c.P (c.P ∪ c.L) r)
    (hc : c.credit d w A ≤ c.rho d w)
    (hu : U ⊆ N) (ht : ((c.heldPrice d w v A).model w p).Passage ∅ U t)
    (hz : ((c.heldPrice d w v A).model w p).price U < 0)
    (hj : ∀ i, c.Tested A U (d i)) (he : ∀ a ∈ t, v ∉ a.1)
    (hm : ∀ a ∈ t, v ∈ a.2 → p ((a.2 \ a.1) ∪ A)) :
    Trial ((c.heldPrice d w v A).model w p) (Held.model ds es p c.U c.O)
      c.P A v S q (path (c.heldMoves A r)) true U (B ∩ (c.P ∪ A)ᶜ) t := by
  have hf : c.lastSites A ⊆ B ∩ (c.P ∪ A)ᶜ :=
    subset_inter (union_subset h.active (sdiff_subset.trans h.last))
      (fun _ hx => mem_compl.mpr (disjoint_left.mp (last_clean ha) hx))
  have hd : Disjoint (B ∩ (c.P ∪ A)ᶜ) (c.P ∪ A) :=
    disjoint_left.mpr (fun _ hx => mem_compl.mp (mem_inter.mp hx).2)
  refine ⟨ht,hz,held_clip ex hl h ha hv hn hu hj,by simp,hd,?_,?_,fun _ => he,?_,?_⟩
  · intro a he
    exact (held_shape ha hv hn hr he).2.2.1.trans hf
  · unfold restore
    apply union_subset _ hp
    have hu' : U ∩ (B ∩ (c.P ∪ A)ᶜ) ⊆ S :=
      inter_subset_right.trans (inter_subset_left.trans hs)
    split
    · exact union_subset hu' (ha.trans (h.last.trans hs))
    · exact hu'
  · intro a hh C hC
    split at hC
    · exact hl.hered hC (hm a hh ‹_›)
    · rw [union_empty] at hC
      exact hl.hered hC (ht.mem hh).2.2.2
  · intro X Y hi hy hx
    exact held_le ex p (fun i => (hj i).rival ha hf hd hi hy (hx rfl)) hc

end Colors
end Planar.Sweep.Local
end

-- Planar.TreeLocalStrict
section
/-!
# An internal edge strictly separates the computed credit

At an internal edge of G, the peak and the old shore both have digit
zero. A proper nonempty displaced set cuts some such edge. The two
refined numbers therefore cannot be equal.
-/

namespace Planar.Sweep.Local.Colors

open Finset Demand
variable {α ι : Type} [DecidableEq α] {D S O P Z A X Y : Finset α}
    {v : α} {c : Colors α} {k q : Refined} {ds : Charges α}
    {es : Edges α} {p : Finset α → Prop}

lemma digit_difference (ds : Charges α) {f g : Finset α → ℤ}
    (hf : ∀ D, 0 ≤ f D ∧ f D < 16) (hg : ∀ D, 0 ≤ g D ∧ g D < 16)
    (e : α × α) (he : e ∈ es) (hn : f {e.1,e.2} ≠ g {e.1,e.2}) :
    Held.eval ds es f ≠ Held.eval ds es g := by
  intro h
  have heq : place 16 es (fun e => f {e.1,e.2}) = place 16 es (fun e => g {e.1,e.2}) :=
    congrArg (fun z => (ofLex z).2) h
  exact hn (place_inj (by decide : (0 : ℤ) < 16)
    (fun _ _ => hf _) (fun _ _ => hg _) heq e he)

lemma internal_credit (hd : D ⊆ c.G) (hs : Split D A) :
    c.shiftedFee A D + Held.heldFee c.U c.O D c.P c.P = 1 := by
  have hu := c.ug.symm.mono_left hd
  have hp := c.pg.symm.mono_left hd
  have hh : ¬ c.hidden D := fun h => h.1 hu
  rw [shiftedFee,source,if_neg hh,empty_union,Held.heldFee,if_pos (.inl hu),
    Held.fee_disjoint hp hp,add_zero]
  exact if_pos (.inl hs)

lemma internal_peak (hd : D ⊆ c.G) (hs : ¬ Pays c.G X Y) : fee D X Y = 0 := by
  have up {Z : Finset α} (h : Split D Z) : Split c.G Z := by
    obtain ⟨⟨a,ha,hm⟩,b,hb,hn⟩ := h
    exact ⟨⟨a,hd ha,hm⟩,b,hd hb,hn⟩
  exact if_neg (fun h => hs (Or.imp up up h))

variable [Fintype ι] {d : ι → Finset α} {w : ι → Refined}

theorem credit_ne (ex : Expansion ds es d w) (ha : A ⊆ c.G)
    (hv : v ∈ c.G) (hn : v ∉ A) (he : A ≠ ∅) (hg : Spans es c.G)
    (hs : ¬ Pays c.G X Y) (p : Finset α → Prop) :
    (refined ds es p).step X Y - (Held.model ds es p c.U c.O).price c.P ≠
      c.credit d w A := by
  obtain ⟨e,he,hd,hs'⟩ := hg A ⟨ha,fun h => hn (h hv)⟩ (nonempty_iff_ne_empty.mpr he)
  rw [credit_formula ex ha,ne_eq,sub_eq_iff_eq_add,Model.price,Held.model,Held.refined_eval]
  rw [← Held.eval_add]
  refine digit_difference ds ?_ ?_ e he ?_
  · intro D
    have hh : 0 ≤ fee D X Y ∧ fee D X Y ≤ 1 := bit_bounds _
    omega
  · intro D
    have hh : 0 ≤ c.shiftedFee A D ∧ c.shiftedFee A D ≤ 1 := bit_bounds _
    have hb : 0 ≤ Held.heldFee c.U c.O D c.P c.P ∧
        Held.heldFee c.U c.O D c.P c.P ≤ 3 := proofFee_bound false c.U c.O D c.P c.P
    omega
  · rw [internal_credit hd hs',internal_peak hd hs]
    decide

theorem credit_negative [Fintype α] (ex : Expansion ds es d w)
    (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A) (hp : p A)
    (hg : Spans es c.G) (hx : ¬ Pays c.G X Y)
    (hk : k = (refined ds es p).step X Y)
    (he : A ≠ ∅ → c.credit d w A < c.rho d w)
    (hf : (refined ds es p).Fixed ((refined ds es p).relative c.U
      (k - (Held.model ds es p c.U c.O).price c.P)) c.U (c.G ∪ c.U))
    (hs : (Held.model ds es p c.U c.O).price c.afterLast <
      (Held.model ds es p c.U c.O).price c.P)
    (hl : (Held.model ds es p c.U c.O).step c.beforeLast c.afterLast ≤ k) :
    ((c.heldPrice d w v A).model w p).price (c.lastSites A) < 0 := by
  apply held_negative ex ha hv hn hs hl
  intro hn'
  subst k
  exact (weak_threshold ex ha hp (he hn') hf).lt_of_ne (credit_ne ex ha hv hn hn' hg hx p)

end Planar.Sweep.Local.Colors
end

-- Planar.TreeLocalParts
section
/-!
# Partitions into connected direct sets

A family of disjoint connected direct parts may still have links
between parts. Without such links its members are precisely the
components of the union.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α : Type} [DecidableEq α] {es : Edges α} {ds : Charges α}
    {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}
    {A B C X Y : Finset α} {s t : Finset (Finset α)}

def hull (s : Finset (Finset α)) := s.biUnion id

lemma mem_hull {x : α} : x ∈ hull s ↔ ∃ D ∈ s, x ∈ D := mem_biUnion

lemma sub_hull (h : A ∈ s) : A ⊆ hull s :=
  fun _ hx => mem_hull.mpr ⟨A,h,hx⟩

lemma hull_union (s t : Finset (Finset α)) : hull (s ∪ t) = hull s ∪ hull t := by
  ext x
  simp only [mem_hull,mem_union]
  constructor
  · rintro ⟨D,hd,hx⟩
    exact hd.imp (fun h => ⟨D,h,hx⟩) (fun h => ⟨D,h,hx⟩)
  · rintro (⟨D,hd,hx⟩ | ⟨D,hd,hx⟩)
    · exact ⟨D,.inl hd,hx⟩
    · exact ⟨D,.inr hd,hx⟩

lemma hull_insert (A : Finset α) (s : Finset (Finset α)) :
    hull (insert A s) = A ∪ hull s := by simp [hull]

lemma hull_erase (ha : A ∈ s) : A ∪ hull (s.erase A) = hull s := by
  rw [← hull_insert,insert_erase ha]

lemma hull_components (es : Edges α) (X : Finset α) : hull (components es X) = X := by
  ext x
  constructor
  · intro hx
    obtain ⟨D,hd,hx⟩ := mem_hull.mp hx
    exact (mem_components.mp hd).subset hx
  · intro hx
    obtain ⟨D,hd,hm⟩ := (spans_singleton es x).component (singleton_nonempty x)
      (singleton_subset_iff.mpr hx)
    exact mem_hull.mpr ⟨D,mem_components.mpr hd,hm (mem_singleton_self _)⟩

structure Parts (es : Edges α) (ds : Charges α) (masks : Finset α → Prop) (c : ℤ)
    (s : Finset (Finset α)) : Prop where
  separate : ∀ A ∈ s, ∀ B ∈ s, A ≠ B → Disjoint A B
  span : ∀ A ∈ s, Spans es A
  nonempty : ∀ A ∈ s, A.Nonempty
  direct : ∀ A ∈ s, Direct ds masks c A

namespace Parts

lemma of_components (h : AllDirect es ds masks c X) :
    Parts es ds masks c (components es X) :=
  ⟨fun _ ha _ hb => (mem_components.mp ha).disjoint (mem_components.mp hb),
    fun _ ha => (mem_components.mp ha).connected,fun _ ha => (mem_components.mp ha).nonempty,
    fun _ ha => h (mem_components.mp ha)⟩

variable (h : Parts es ds masks c s)
include h

lemma smaller (ht : t ⊆ s) : Parts es ds masks c t :=
  ⟨fun _ ha _ hb => h.separate _ (ht ha) _ (ht hb),fun _ ha => h.span _ (ht ha),
    fun _ ha => h.nonempty _ (ht ha),fun _ ha => h.direct _ (ht ha)⟩

lemma off (ha : A ∈ s) : Disjoint A (hull (s.erase A)) := by
  apply disjoint_left.mpr
  intro x hx hm
  obtain ⟨D,hd,hx'⟩ := mem_hull.mp hm
  obtain ⟨hne,hd⟩ := mem_erase.mp hd
  exact disjoint_left.mp (h.separate _ ha _ hd (Ne.symm hne)) hx hx'

lemma union (ht : Parts es ds masks c t) (hd : Disjoint (hull s) (hull t)) :
    Parts es ds masks c (s ∪ t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro A ha B hb hne
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact h.separate _ ha _ hb hne
    · exact hd.mono (sub_hull ha) (sub_hull hb)
    · exact hd.symm.mono (sub_hull ha) (sub_hull hb)
    · exact ht.separate _ ha _ hb hne
  · exact fun A ha => (mem_union.mp ha).elim (h.span _) (ht.span _)
  · exact fun A ha => (mem_union.mp ha).elim (h.nonempty _) (ht.nonempty _)
  · exact fun A ha => (mem_union.mp ha).elim (h.direct _) (ht.direct _)

lemma isolated (hn : ∀ A ∈ s, ∀ B ∈ s, A ≠ B → ¬ Links es A B)
    (ha : A ∈ s) : Component es A (hull s) := by
  refine ⟨h.nonempty _ ha,sub_hull ha,h.span _ ha,?_⟩
  have he {x : α} (hx : x ∈ hull s \ A) : ∃ B ∈ s, A ≠ B ∧ x ∈ B := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨B,hb,hm⟩ := mem_hull.mp hx
    exact ⟨B,hb,fun h => hn (h ▸ hm),hm⟩
  rintro ⟨e,he',hh | hh⟩
  · obtain ⟨B,hb,hne,hm⟩ := he hh.2
    exact hn A ha B hb hne ⟨e,he',.inl ⟨hh.1,hm⟩⟩
  · obtain ⟨B,hb,hne,hm⟩ := he hh.2
    exact hn A ha B hb hne ⟨e,he',.inr ⟨hh.1,hm⟩⟩

lemma component (hn : ∀ A ∈ s, ∀ B ∈ s, A ≠ B → ¬ Links es A B)
    (hc : Component es A (hull s)) : A ∈ s := by
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨B,hb,hx'⟩ := mem_hull.mp (hc.subset hx)
  rw [hc.same (h.isolated hn hb) (not_disjoint_iff.mpr ⟨x,hx,hx'⟩)]
  exact hb

end Parts
end Planar.Sweep.Local
end

-- Planar.TreeLocalMerge
section
/-!
# Attaching an arbitrary small family of parts

When no linked pair has low union, any link has an endpoint of cut
size above Λ. All other parts together then have cut size below 2Λ,
so they have no links to each other. The one-center attachment lemma
now contradicts failure to find a pair.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α : Type} [DecidableEq α] {es : Edges α} {ds : Charges α}
    {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}
    {A B C X Y : Finset α} {s t : Finset (Finset α)}

def budget (es : Edges α) (s : Finset (Finset α)) := ∑ D ∈ s, cutSize es D

lemma budget_erase (es : Edges α) (ha : A ∈ s) :
    cutSize es A + budget es (s.erase A) = budget es s :=
  add_sum_erase _ _ ha

lemma budget_pair (es : Edges α) (ha : A ∈ s) (hb : B ∈ s) (hn : A ≠ B) :
    cutSize es A + cutSize es B ≤ budget es s := by
  have hh : budget es ((s.erase A).erase B) ≥ 0 := sum_nonneg (fun _ _ => cutSize_nonneg ..)
  have := budget_erase es ha
  have := budget_erase es (mem_erase.mpr ⟨Ne.symm hn,hb⟩)
  omega

lemma cut_pair (es : Edges α) (hd : Disjoint A B) :
    cutSize es (A ∪ B) ≤ cutSize es A + cutSize es B := by
  have := cutSize_union es hd
  have := crossSize_nonneg es A B
  omega

namespace Parts

def NoMerge (es : Edges α) (Λ : ℤ) (s : Finset (Finset α)) :=
  ∀ A ∈ s, ∀ B ∈ s, A ≠ B → Links es A B → 2 * Λ < cutSize es (A ∪ B)

variable (h : Parts es ds masks c s)
include h

lemma star (ho : OrderRule es ds c Λ) (hs : budget es s ≤ 3 * Λ)
    (hu : cutSize es (hull s) ≤ 2 * Λ) (hn : NoMerge es Λ s)
    (ha : A ∈ s) (hb : B ∈ s) (hne : A ≠ B) (he : Links es A B) :
    cutSize es A ≤ Λ := by
  by_contra! hh
  have hoff : ∀ X ∈ s.erase A, ∀ Y ∈ s.erase A, X ≠ Y → ¬ Links es X Y := by
    intro X hx Y hy hxy hlink
    have := budget_pair es hx hy hxy
    have := budget_erase es ha
    have hx' := (mem_erase.mp hx).2
    have hy' := (mem_erase.mp hy).2
    have := hn _ hx' _ hy' hxy hlink
    have := cut_pair es (h.separate _ hx' _ hy' hxy)
    omega
  have hB := mem_erase.mpr ⟨Ne.symm hne,hb⟩
  have hlow := (ho A).mp (h.direct A ha).1
  rw [← hull_erase ha] at hu
  obtain ⟨D,hD,hlink,hcut⟩ := low_attachment (h.off ha) (he.mono Subset.rfl (sub_hull hB))
    hlow hu
  have hmem := (h.smaller (erase_subset _ _)).component hoff hD
  obtain ⟨hne',hd⟩ := mem_erase.mp hmem
  exact (hn A ha D hd (Ne.symm hne') hlink).not_ge hcut

lemma done (ho : OrderRule es ds c Λ) (hs : budget es s ≤ 3 * Λ)
    (hu : cutSize es (hull s) ≤ 2 * Λ) (hn : NoMerge es Λ s) :
    AllDirect es ds masks c (hull s) := by
  intro D hd
  refine h.direct D (h.component ?_ hd)
  intro A ha B hb hne he
  have := h.star ho hs hu hn ha hb hne he
  have := h.star ho hs hu hn hb ha (Ne.symm hne) he.symm
  have := hn A ha B hb hne he
  have := cut_pair es (h.separate _ ha _ hb hne)
  omega

lemma merge (ha : A ∈ s) (hb : B ∈ s) (hne : A ≠ B) (he : Links es A B)
    (hd : Direct ds masks c (A ∪ B)) :
    ∃ t, t.card < s.card ∧ Parts es ds masks c t ∧
      budget es t ≤ budget es s ∧ hull t = hull s := by
  let r := (s.erase A).erase B
  have hB := mem_erase.mpr ⟨Ne.symm hne,hb⟩
  have hr : r ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have hc : Disjoint (A ∪ B) (hull r) := by
    refine disjoint_union_left.mpr ⟨(h.off ha).mono_right ?_,
      (h.smaller (erase_subset _ _)).off hB⟩
    intro x hx
    obtain ⟨D,hD,hm⟩ := mem_hull.mp hx
    exact mem_hull.mpr ⟨D,(mem_erase.mp hD).2,hm⟩
  have hne' : (A ∪ B).Nonempty := (h.nonempty A ha).mono subset_union_left
  have hnot : A ∪ B ∉ r := by
    intro hm
    obtain ⟨x,hx⟩ := hne'
    exact disjoint_left.mp hc hx (sub_hull hm hx)
  have hspan := (h.span A ha).union_link (h.span B hb) (h.separate _ ha _ hb hne) he
  have hh : Parts es ds masks c {A ∪ B} := by
    refine ⟨?_,?_,?_,?_⟩
    · simp
    · simpa only [mem_singleton,forall_eq] using hspan
    · simpa only [mem_singleton,forall_eq] using hne'
    · simpa only [mem_singleton,forall_eq] using hd
  refine ⟨insert (A ∪ B) r,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem hnot]
    have := card_pos.mpr (show (s.erase A).Nonempty from ⟨B,hB⟩)
    unfold r
    simp only [card_erase_of_mem hB,card_erase_of_mem ha] at this ⊢
    omega
  · rw [← singleton_union]
    apply hh.union (h.smaller hr)
    simpa [hull] using hc
  · unfold budget
    rw [sum_insert hnot]
    have h₁ := budget_erase es ha
    have h₂ := budget_erase es hB
    have := cut_pair es (h.separate _ ha _ hb hne)
    change cutSize es (A ∪ B) + budget es ((s.erase A).erase B) ≤ budget es s
    omega
  · rw [hull_insert,union_assoc]
    unfold r
    rw [hull_erase hB,hull_erase ha]

end Parts
end Planar.Sweep.Local
end

-- Planar.TreeLocalAttach
section
/-!
# Attaching a small set, including overlaps

The residual on one side of an overlap always has cut size no larger
than the original side. Partition both disjoint remainders into
components, and merge linked low pairs until no links remain.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α : Type} [DecidableEq α] {es : Edges α} {ds : Charges α}
    {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}
    {A B C X Y : Finset α} {s t : Finset (Finset α)}

theorem Parts.complete {s : Finset (Finset α)} (hj : Joining es ds masks c K)
    (ho : OrderRule es ds c Λ) (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3)
    (h : Parts es ds masks c s) (hs : budget es s ≤ 3 * Λ)
    (hu : cutSize es (hull s) ≤ 2 * Λ) : AllDirect es ds masks c (hull s) := by
  by_cases hn : Parts.NoMerge es Λ s
  · exact h.done ho hs hu hn
  unfold Parts.NoMerge at hn
  push Not at hn
  obtain ⟨A,ha,B,hb,hne,he,hl⟩ := hn
  have hd := h.separate _ ha _ hb hne
  have hfork : cost (ordinary es 1) A (A ∪ B) ≤ 2 * (K : ℤ) + 1 := by
    have := budget_pair es ha hb hne
    have := ordinary_fork_add es hd
    omega
  have hdir := hj (h.span _ ha) (h.span _ hb) (h.direct _ ha) (h.direct _ hb)
    hd he ((ho _).mpr hl) hfork
  obtain ⟨t,ht,ht',hlt,hh⟩ := h.merge ha hb hne he hdir
  rw [← hh]
  exact Parts.complete hj ho hK ht' (hlt.trans hs) (by rwa [hh])
termination_by s.card

lemma parts_disjoint (hd : Disjoint A B) :
    Disjoint (components es A) (components es B) := by
  apply disjoint_left.mpr
  intro D ha hb
  obtain ⟨x,hx⟩ := (mem_components.mp ha).nonempty
  exact disjoint_left.mp hd ((mem_components.mp ha).subset hx) ((mem_components.mp hb).subset hx)

theorem disjoint_attach (hj : Joining es ds masks c K)
    (ho : OrderRule es ds c Λ) (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3)
    (ha : AllDirect es ds masks c A) (hb : AllDirect es ds masks c B)
    (hd : Disjoint A B) (hs : cutSize es A + cutSize es B ≤ 3 * Λ)
    (hu : cutSize es (A ∪ B) ≤ 2 * Λ) : AllDirect es ds masks c (A ∪ B) := by
  have hh := (Parts.of_components ha).union (Parts.of_components hb)
    (by rwa [hull_components,hull_components])
  have he : hull (components es A ∪ components es B) = A ∪ B := by
    rw [hull_union,hull_components,hull_components]
  rw [← he]
  refine Parts.complete hj ho hK hh ?_ (by rwa [he])
  rw [budget,sum_union (parts_disjoint hd)]
  exact (add_le_add (cutSize_components_le (fun _ h => mem_components.mp h))
    (cutSize_components_le (fun _ h => mem_components.mp h))).trans hs

lemma direct_restrict (ho : OrderRule es ds c Λ) (ha : AllDirect es ds masks c A)
    (hx : X ⊆ A) (hl : cutSize es X ≤ 2 * Λ) : AllDirect es ds masks c X := by
  intro D hd
  obtain ⟨B,hb,hs⟩ := hd.connected.component hd.nonempty (hd.subset.trans hx)
  exact (ha hb).of_subset hs ((ho _).mpr (hd.cut_le.trans hl))

lemma permitted_direct (ho : OrderRule es ds c Λ) (ha : Permitted es ds masks c X A)
    (hl : cutSize es A ≤ 2 * Λ) : AllDirect es ds masks c A := by
  intro D hd
  obtain ⟨B,hs,_,hb⟩ := ha hd
  exact hb.of_subset hs ((ho _).mpr (hd.cut_le.trans hl))

variable [Fintype α]

lemma cut_posi (es : Edges α) (A B : Finset α) :
    cutSize es (A \ B) + cutSize es (B \ A) ≤ cutSize es A + cutSize es B := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := fee_posi {e.1,e.2} A B
    simp only [cutSize_cons,edgeFee]
    omega

theorem attach (hj : Joining es ds masks c K)
    (ho : OrderRule es ds c Λ) (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3)
    (ha : AllDirect es ds masks c A) (hb : AllDirect es ds masks c B)
    (h₁ : cutSize es A ≤ 2 * Λ) (h₂ : cutSize es B ≤ Λ)
    (hu : cutSize es (A ∪ B) ≤ 2 * Λ) : AllDirect es ds masks c (A ∪ B) := by
  have := cut_posi es A B
  by_cases h : cutSize es (A \ B) ≤ cutSize es A
  · have he : A \ B ∪ B = A ∪ B := by ext x; simp only [mem_sdiff,mem_union]; tauto
    rw [← he] at hu ⊢
    exact disjoint_attach hj ho hK (direct_restrict ho ha sdiff_subset (h.trans h₁)) hb
      (disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2) (by omega) hu
  · have he : A ∪ (B \ A) = A ∪ B := by ext x; simp only [mem_sdiff,mem_union]; tauto
    have hh : cutSize es (B \ A) ≤ 2 * Λ := by
      have := cutSize_nonneg es B
      omega
    rw [← he] at hu ⊢
    exact disjoint_attach hj ho hK ha (direct_restrict ho hb sdiff_subset hh)
      (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx) (by omega) hu

end Planar.Sweep.Local
end

-- Planar.TreeLocalPermit
section
/-!
# Permission after restoring a private last movement

Every partial union is low by the ordinary length bound. The
overlap attachment lemma therefore preserves direct components,
including when a displaced site already belongs to the rival.
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence
variable {α ι κ : Type} [DecidableEq α] {es : Edges α} {ds : Charges α}
    {masks : Finset α → Prop} {z Λ : ℤ} {K : ℕ}
    {N C X : Finset α} {A : κ → Finset α}
    {d : ι → Finset α} {w : ι → Refined} {ord : List ι} {e : ι → α × α}

lemma length_cut (he : ∀ i ∈ ord, d i = {(e i).1,(e i).2}) (X : Finset α) :
    Incidence.length ord d (lift (ind X)) = cutSize (ord.map e) X := by
  induction ord with
  | nil => simp [Incidence.length,Incidence.total]
  | cons i l ih =>
    have hh := he i List.mem_cons_self
    specialize ih (fun i hi => he i (.tail _ hi))
    simp only [Incidence.length,Incidence.total,List.map_cons,List.sum_cons,
      cutSize_cons,edgeFee,lift,osc_ind,hh] at ih ⊢
    rw [ih]

variable [Fintype α] [DecidableEq κ]

lemma attach_family (hj : Joining es ds masks z K) (ho : OrderRule es ds z Λ)
    (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3)
    (hp : Permitted es ds masks z N C)
    (ha : ∀ i, Permitted es ds masks z N (A i))
    (hs : ∀ i, cutSize es (A i) ≤ Λ)
    (hL : ∀ s, cutSize es (C ∪ joined A s) ≤ 2 * Λ) (s : Finset κ) :
    Permitted es ds masks z N (C ∪ joined A s) := by
  apply AllDirect.permits _ (union_subset hp.free (joined_subset (fun i => (ha i).free) _))
  induction s using Finset.induction_on with
  | empty => exact permitted_direct ho (by simpa [joined] using hp) (hL _)
  | @insert i s hi ih =>
    have h := hL (insert i s)
    rw [joined_insert,union_comm (A i),← union_assoc] at h ⊢
    have hh : cutSize es (A i) ≤ 2 * Λ := by
      have := cutSize_nonneg es (A i)
      have := hs i
      omega
    exact attach hj ho hK ih (permitted_direct ho (ha i) hh) (hL s) (hs i) h

variable [Fintype κ] [Fintype ι] {R : κ → ι → Prop} {v : α} {c : Colors α}

theorem Corrections.permit (h : Corrections c d w ord v R A)
    (ex : Expansion ds es d w) (he : Ordinary d w ord e) (hes : es = ord.map e)
    (hj : Joining es ds masks z K) (ho : OrderRule es ds z Λ)
    (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3)
    (hg : Permitted es ds masks z N c.G) (hl : cutSize es c.G ≤ 2 * Λ)
    (hs : ∀ i, cutSize es (A i) ≤ Λ)
    (hp : Permitted es ds masks z N C)
    (hv : Colors.trialLength d ord (c.shifted d (joined A univ)) C = c.visible d ord) :
    Permitted es ds masks z N (C ∪ joined A univ) := by
  refine attach_family hj ho hK hp (fun i => hg.hered (h.small i)) hs ?_ _
  intro s
  have hh := h.local_cover ex.nonneg he.detects hv s
  rw [length_cut he.paired,length_cut he.paired,← hes] at hh
  exact hh.trans hl

end Planar.Sweep.Local
end

-- Planar.TreeLocalInput
section
/-!
# Common sweep input for all local classes

The same model and site ordering are used by every class. A class
supplies only its own comparison price, sign and final checks.
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence Stack.Movement

structure Input (ι α : Type) where
  sites : List α
  available : Finset α
  permit : Finset α → Prop
  demands : Charges α
  edges : Edges α
  d : ι → Finset α
  w : ι → Refined
  ord : List ι
  edge : ι → α × α
  corner : ι → α

variable {α ι : Type} [DecidableEq α] [Fintype ι]
    {l : List α} {s full : Bool} {ds : Charges α} {es : Edges α} {p : Finset α → Prop}
    {U O P S Z A N B W : Finset α} {peak : Step α} {r : List (Step α)}

omit [Fintype ι] in
lemma Complete.sorted (h : Complete full ds es p l s U O P Z S peak r) :
    let H := proofModel full ds es p U O
    (signed H l s).Sorted P S (fun T => H.price T < H.price P) Z r :=
  ⟨h.gain.passage,h.gain.upper,h.departure.saving,fun _ _ hh ht hp =>
    h.gain.best hh ((signed_refines (proofModel full ds es p U O) l s).lt ht) hp⟩

namespace Input

variable (m : Input ι α)

def physical := refined m.demands m.edges m.permit

def model := Class.signedModel m.d m.w m.permit m.sites

def accepts (u : Offer (Class ι α) α) :=
  u.1.Admit m.d m.w m.permit m.available m.ord m.corner u.2

structure Valid : Prop where
  listed : ∀ a, a ∈ m.sites
  laws : m.physical.Laws
  expansion : Expansion m.demands m.edges m.d m.w
  ordinary : Ordinary m.d m.w m.ord m.edge
  order : m.edges = m.ord.map m.edge
  spans : ∀ i, Spans (m.ord.map m.edge) (m.d i)
  anchored : ∀ i, (m.d i).Nonempty → m.corner i ∈ m.d i

variable [Fintype α]

def threshold (full : Bool) (c : Colors α) (peak : Step α) :=
  m.physical.key peak -
    (proofModel full m.demands m.edges m.permit c.U c.O).price c.P

/-- Conditions outside the filtered boundary and order data for the
full comparison. -/
structure FullSource (c : Colors α) (s : Bool) (B W S Z : Finset α)
    (peak : Step α) (r : List (Step α)) : Prop where
  complete : Complete true m.demands m.edges m.permit m.sites s c.U c.O c.P Z S peak r
  barriers : FullBarriers c m.physical (m.threshold true c peak) m.available B W
  upper : B ∩ Wᶜ ⊆ S
  actual : Z \ c.P ⊆ B ∩ Wᶜ
  free : Z \ c.P ⊆ m.available

/-- Conditions independent of the rivals in a held comparison. -/
structure HeldSource (c : Colors α) (s : Bool) (B S A : Finset α)
    (v : α) (peak : Step α) (r : List (Step α)) : Prop where
  complete : Complete false m.demands m.edges m.permit m.sites s c.U c.O c.P c.afterLast S peak
    (r ++ [(c.beforeLast,c.afterLast)])
  barriers : HeldBarriers c m.physical (m.threshold false c peak) m.available B A
  upper : B ⊆ S
  free : c.lastSites A ⊆ m.available
  inside : v ∈ c.G
  safe : v ∉ A
  guarded : Protected m.sites v A
  connected : Spans m.edges c.G
  peak_ok : ¬ Pays c.G peak.1 peak.2
  insertion : m.physical.Fixed (m.physical.relative c.U (m.threshold false c peak))
    c.U (c.G ∪ c.U)

structure Credit (c : Colors α) (A : Finset α) : Prop where
  le : c.credit m.d m.w A ≤ c.rho m.d m.w
  lt : A ≠ ∅ → c.credit m.d m.w A < c.rho m.d m.w
  permit : ∀ C, m.permit C →
    Colors.trialLength m.d m.ord (c.shifted m.d A) C = c.visible m.d m.ord →
      m.permit (C ∪ A)

variable {m : Input ι α} {c : Colors α} {v : α}

omit [Fintype α] in
lemma accepted_good (u : Offer (Class ι α) α) (h : m.accepts u) : Good m.model u :=
  u.1.good h m.sites

lemma Valid.separate (h : m.Valid) (b : Class ι α) :
    (m.model b).SeparateKeys ∅ univ :=
  keys _ h.listed _

omit [Fintype α] [Fintype ι] in
lemma HeldSource.pass (h : m.HeldSource c s B S A v peak r) :
    (Held.model m.demands m.edges m.permit c.U c.O).Passage c.P c.beforeLast r := by
  have he := h.complete.departure.passage.split
  obtain ⟨T,ht,hu⟩ := he
  cases hu
  exact ht

omit [Fintype α] [Fintype ι] in
lemma HeldSource.permit_group (h : m.HeldSource c s B S A v peak r) : m.permit c.G := by
  have he := (h.complete.departure.passage.mem
    (List.mem_append_right r List.mem_cons_self)).2.2.2
  change m.permit (c.afterLast \ c.beforeLast) at he
  rw [Colors.afterLast,union_sdiff_left,sdiff_eq_self_of_disjoint c.before_G.symm] at he
  exact he

end Input
end Planar.Sweep.Local
end

-- Planar.TreeLocalRetainFull
section
/-!
# Retention of the full order

A certified offer is admitted by the public checks. No admitted offer
with the same class can beat it, even when competitors have arbitrary
breaks in their proposed orders.
-/

namespace Planar.Sweep.Local.Input

open Finset Demand Incidence Stack.Movement
variable {α ι : Type} [DecidableEq α] [Fintype ι]
    {m : Input ι α} {c : Colors α} {b : Class ι α}
    {B W S Z : Finset α} {peak : Step α} {r : List (Step α)}

structure Retained (m : Input ι α) (b : Class ι α) (u : List (Finset α)) : Prop where
  valid : m.accepts (b,u)
  normal : moves (path u) = u
  best : ∀ t, m.accepts (b,t) → ¬ (m.model b).Better (path t) (path u)

lemma Retained.minimal {u : List (Finset α)} (h : m.Retained b u)
    {o : List (Offer (Class ι α) α)} (ho : ∀ a ∈ o, m.accepts a) :
    Minimal m.model o (b,u) := by
  rintro ⟨b',t⟩ ha ⟨he,hb⟩
  change b' = b at he
  subst b'
  exact h.best t (ho _ ha) hb

variable [Fintype α]

theorem FullSource.retain
    (h : m.FullSource c b.sign B W S Z peak r) (hm : m.Valid)
    (hf : b.full = true) (hb : b.data.boundary = c.boundary m.d) :
    m.Retained b (moves r) := by
  have hp : (Full.model m.demands m.edges m.permit c.U c.O).Passage c.P Z r :=
    h.complete.departure.passage
  let L := (c.fullPrice m.d b.data.seed).model m.w m.permit
  have he : b.model m.d m.w m.permit = L := by
    rw [Class.model,hf,b.data.price_full hb]
  refine ⟨?_,path_recover hp,?_⟩
  · have hq := passage_strip (M := L) hp Subset.rfl rfl
    rw [sdiff_self,bot_eq_empty,← path_strip hp] at hq
    refine ⟨?_,?_,?_,by simp [hf]⟩
    · simpa only [read_strip hp] using h.free
    · rw [he,read_strip hp]
      exact hq
    · rw [he,read_strip hp]
      exact Colors.full_negative hm.expansion _ hp.subset h.complete.departure.saving
  · intro t ht
    have hu := ht.sites
    have hpass := ht.path_ok
    have hz := ht.negative
    change (b.model m.d m.w m.permit).Passage ∅ (read ∅ t).1 (path t) at hpass
    change (b.model m.d m.w m.permit).price (read ∅ t).1 < 0 at hz
    rw [he] at hpass hz
    have hr := Colors.full_trial hm.expansion hm.laws h.barriers
      (hp.subset.trans h.complete.gain.upper) h.upper hp h.actual hu hpass hz
    have ho := Colors.full_order hm.expansion b.data.seed m.sites b.sign hp h.complete.cap
    change ¬ (signed (b.model m.d m.w m.permit) m.sites b.sign).Better (path t) _
    rw [he]
    apply hr.not_better ho
    rw [restore_strip hp (.inl rfl)]
    exact h.complete.sorted

end Planar.Sweep.Local.Input
end

-- Planar.TreeLocalRetainHeld
section
/-!
# Retention of the held order

Every competitor in the correct class has the same visible length.
The corresponding permission lemma restores the displaced sites
without changing any class keys.
-/

namespace Planar.Sweep.Local.Input

open Finset Demand Incidence Stack.Movement
variable {α ι : Type} [DecidableEq α] [Fintype ι]
    {m : Input ι α} {c : Colors α} {b : Class ι α}
    {B S A : Finset α} {peak : Step α} {r : List (Step α)}

namespace HeldSource

variable (h : m.HeldSource c b.sign B S A b.data.seed peak r)
    (hm : m.Valid) (ha : b.data.Correct c m.d A m.corner)
    (hv : b.data.visible = c.visible m.d m.ord) (hc : m.Credit c A)
    (hf : b.full = false)
include h hm ha hv

lemma final_check :
    b.heldTests m.d m.ord m.corner (c.lastSites A) (path (c.heldMoves A r)) := by
  refine ⟨mem_union_right _ (mem_sdiff.mpr ⟨h.inside,h.safe⟩),
    ha.true_final hm.ordinary.paired,?_⟩
  intro a he
  refine ⟨(Colors.held_shape ha.displaced h.inside h.safe h.pass he).2.1,?_⟩
  rw [Colors.path_held h.pass] at he
  intro hh
  rcases List.mem_append.mp he with he | he
  · have hp := passage_strip h.pass Subset.rfl rfl
    unfold Colors.beforeLast at hp
    rw [Colors.left_end,← path_strip h.pass] at hp
    exact (disjoint_left.mp c.lg ((hp.mem he).2.2.1 hh) h.inside).elim
  · rw [List.mem_singleton.mp he,ha.shifted,hv]
    change Colors.trialLength m.d m.ord (c.shifted m.d A) (c.lastSites A \ c.L) = _
    rw [c.last_move]
    exact Colors.true_length ha.displaced _ _

variable [Fintype α]
include hc

omit hv in
lemma negative :
    ((c.heldPrice m.d m.w b.data.seed A).model m.w m.permit).price (c.lastSites A) < 0 := by
  have hl := h.complete.cap (c.beforeLast,c.afterLast)
    (List.mem_append_right r List.mem_cons_self)
  exact Colors.credit_negative (p := m.permit) (k := m.physical.key peak)
    (X := peak.1) (Y := peak.2)
    hm.expansion ha.displaced h.inside h.safe
    (hm.laws.hered ha.displaced h.permit_group) h.connected h.peak_ok rfl hc.lt
    h.insertion h.complete.departure.saving hl

include hf

theorem retain : m.Retained b (c.heldMoves A r) := by
  let L := (c.heldPrice m.d m.w b.data.seed A).model m.w m.permit
  have he : b.model m.d m.w m.permit = L := by
    rw [Class.model,hf,ha.price]
  have hp := h.pass
  have hg := h.permit_group
  refine ⟨?_,Colors.moves_held hp A,?_⟩
  · refine ⟨?_,?_,?_,?_⟩
    · rw [Colors.read_held hp]; exact h.free
    · rw [he,Colors.read_held hp]
      exact Colors.held_passage hp rfl h.inside h.safe (hm.laws.hered sdiff_subset hg)
    · rw [he,Colors.read_held hp]
      exact h.negative hm ha hc
    · rw [Colors.read_held hp]
      exact fun _ => h.final_check hm ha hv
  · intro t ht
    have hu := ht.sites
    have hpass := ht.path_ok
    have hz := ht.negative
    have hh := ht.final hf
    change (b.model m.d m.w m.permit).Passage ∅ (read ∅ t).1 (path t) at hpass
    change (b.model m.d m.w m.permit).price (read ∅ t).1 < 0 at hz
    change b.heldTests m.d m.ord m.corner (read ∅ t).1 (path t) at hh
    rw [he] at hpass hz
    have hj := ha.verify hh.2.1 hm.anchored hm.ordinary.paired hm.spans
    have hm' : ∀ a ∈ path t, b.data.seed ∈ a.2 → m.permit ((a.2 \ a.1) ∪ A) := by
      intro a hmem hseed
      have hh' := (hh.2.2 _ hmem).2 hseed
      rw [ha.shifted,hv] at hh'
      exact hc.permit _ (hpass.mem hmem).2.2.2 hh'
    have hS := h.complete.departure.passage.subset.trans h.complete.gain.upper
    have hr := Colors.held_trial hm.expansion hm.laws h.barriers ha.displaced
      h.inside h.safe hS h.upper hp hc.le hu hpass hz hj
      (fun a h => (hh.2.2 _ h).1) hm'
    have ho := Colors.held_order hm.expansion b.sign ha.displaced h.inside h.safe
      h.guarded hp h.complete.cap
    change ¬ (signed (b.model m.d m.w m.permit) m.sites b.sign).Better (path t) _
    rw [he]
    apply hr.not_better ho
    rw [Colors.restore_held hp ha.displaced h.inside h.safe]
    exact h.complete.sorted

end HeldSource
end Planar.Sweep.Local.Input
end

-- Planar.SweepRimLayer
section
/-!
# The two layers of face centers

In the first layer retain prescribed spokes of the old faces.
In the second, put a new center in each remaining sector. This
gives one plane graph with old class and terminal centers, together
with independent sector centers for the child.
-/

namespace Planar.Sweep.Stellation

open Finset Demand Equiv Rotation Interface

variable {V D : Type} {σ τ : Perm D} {v : D → V} {G : SimpleGraph V}

def Attached (ρ τ : Perm D) (v : D → V) (p : D → Prop)
    (x : V) (q : Face ρ τ) : Prop :=
  ∃ d, p d ∧ v d = x ∧ Quotient.mk _ d = q

def partialGraph (σ τ : Perm D) (G : SimpleGraph V) (v : D → V) (p : D → Prop) :
    SimpleGraph (V ⊕ Face σ τ) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr q => Attached σ τ v p x q
    | .inr q, .inl x => Attached σ τ v p x q
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (x|q) (y|r) h
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (x|q)
    · exact fun h => G.loopless.irrefl x h
    · exact id

variable [Fintype D]

theorem partial_drawing (h : Presentation G σ τ v) (p : D → Prop) :
    Presentation (partialGraph σ τ G v p) (around σ τ)
      (partialTurn h.inv p) (vertex σ τ v) := by
  refine ⟨partial_flat h.inv h.flat p,partial_inv h.inv p,
    vertex_onto _ _ h.onto,orb_vertex _ _ h.vertices,?_⟩
  rintro (x|q) (y|r) he
  · obtain ⟨d,hx,hy⟩ := h.edges x y he
    exact ⟨old d,congrArg Sum.inl hx,by rw [partial_old]; exact congrArg Sum.inl hy⟩
  · obtain ⟨d,hp,hx,hr⟩ := he
    exact ⟨spoke d,congrArg Sum.inl hx,by rw [partial_spoke _ hp]; exact congrArg Sum.inr hr⟩
  · obtain ⟨d,hp,hy,hq⟩ := he
    exact ⟨ray d,congrArg Sum.inr hq,by rw [partial_ray _ hp]; exact congrArg Sum.inl hy⟩
  · exact False.elim he

noncomputable abbrev Layer (V : Type) (σ : Perm D) (hi : Function.Involutive τ) (p : D → Prop) :=
  (V ⊕ Face σ τ) ⊕ Sector σ hi p

noncomputable abbrev layered (σ : Perm D) (hi : Function.Involutive τ)
    (G : SimpleGraph V) (v : D → V) (p : D → Prop) : SimpleGraph (Layer V σ hi p) :=
  graph (around σ τ) (partialTurn hi p) (partialGraph σ τ G v p) (vertex σ τ v)

theorem layered_plane (h : Presentation G σ τ v) (p : D → Prop) :
    ∃ (E : Type) (_ : Fintype E) (ρ β : Perm E) (w : E → Layer V σ h.inv p),
      Presentation (layered σ h.inv G v p) ρ β w :=
  ⟨Slot (Slot D),inferInstance,_,_,_,drawing (partial_drawing h p)⟩

end Planar.Sweep.Stellation
end

-- Planar.SweepRimWeave
section
/-!
# Connected drawings with two kinds of vertices

A selected link may be realized directly, by two spokes of one
center, or by an ordinary connected subset of the same region. The
last alternative permits omitting redundant centers.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation

variable {V Q W : Type} {es js : Edges V} {H : SimpleGraph W}
  {s : V → W} {r : Q → W} {c : Q → Prop} {X Y : Finset V}

def region (s : V → W) (r : Q → W) (X : Finset V) (c : Q → Prop) : Set W :=
  {z | (∃ x ∈ X, s x = z) ∨ (∃ q, c q ∧ r q = z)}

theorem site_region {x : V} (hx : x ∈ X) : s x ∈ region s r X c :=
  .inl ⟨x,hx,rfl⟩

theorem hub_region {q : Q} (hq : c q) : r q ∈ region s r X c :=
  .inr ⟨q,hq,rfl⟩

variable [DecidableEq V]

def Realized (H : SimpleGraph W) (s : V → W) (r : Q → W)
    (es : Edges V) (X : Finset V) (c : Q → Prop) (x y : V) :=
  x = y ∨ H.Adj (s x) (s y) ∨
    (∃ q, c q ∧ H.Adj (s x) (r q) ∧ H.Adj (s y) (r q)) ∨
    ∃ B, Spans es B ∧ B ⊆ X ∧ x ∈ B ∧ y ∈ B

theorem region_connected (ho : ∀ x y, (ordinaryGraph es).Adj x y → H.Adj (s x) (s y))
    (hs : Spans js X) (hn : X.Nonempty)
    (hc : ∀ q, c q → ∃ x ∈ X, H.Adj (s x) (r q))
    (hr : ∀ e ∈ js, e.1 ∈ X → e.2 ∈ X → Realized H s r es X c e.1 e.2) :
    (H.induce (region s r X c)).Connected := by
  let G := H.induce (region s r X c)
  let a : region s r X c := ⟨s hn.choose,site_region hn.choose_spec⟩
  let p (x : V) := ∃ h : x ∈ X, G.Reachable a ⟨s x,site_region h⟩
  have move (x y : V) (hx : x ∈ X) (hy : y ∈ X)
      (h : G.Reachable ⟨s x,site_region hx⟩ ⟨s y,site_region hy⟩) : p x = p y :=
    propext ⟨fun ⟨_,h'⟩ => ⟨hy,h'.trans h⟩,fun ⟨_,h'⟩ => ⟨hx,h'.trans h.symm⟩⟩
  have ord (e : V × V) (he : e ∈ es) (hx : e.1 ∈ X) (hy : e.2 ∈ X) :
      p e.1 = p e.2 := by
    by_cases h : e.1 = e.2
    · rw [h]
    exact move _ _ hx hy (show G.Adj ⟨_,site_region hx⟩ ⟨_,site_region hy⟩ from
      ho e.1 e.2 ⟨h,.inl he⟩).reachable
  have join (e : V × V) (he : e ∈ js) (hx : e.1 ∈ X) (hy : e.2 ∈ X) :
      p e.1 = p e.2 := by
    rcases hr e he hx hy with h|h|⟨q,hq,h₁,h₂⟩|⟨B,hB,hsub,h₁,h₂⟩
    · rw [h]
    · exact move _ _ hx hy (show G.Adj ⟨_,site_region hx⟩ ⟨_,site_region hy⟩ from h).reachable
    · have h₃ : G.Adj ⟨_,site_region hx⟩ ⟨_,hub_region hq⟩ := h₁
      have h₄ : G.Adj ⟨_,site_region hy⟩ ⟨_,hub_region hq⟩ := h₂
      exact move _ _ hx hy (h₃.reachable.trans h₄.symm.reachable)
    · exact hB.constant h₁ h₂ (fun e he hx hy => ord e he (hsub hx) (hsub hy))
  have site (x : V) (hx : x ∈ X) : G.Reachable a ⟨s x,site_region hx⟩ := by
    have hh := hs.constant (f := p) hn.choose_spec hx join
    exact (hh.mp ⟨hn.choose_spec,.refl a⟩).choose_spec
  have all (z : region s r X c) : G.Reachable a z := by
    rcases z with ⟨z,⟨x,hx,rfl⟩|⟨q,hq,rfl⟩⟩
    · exact site x hx
    · obtain ⟨x,hx,he⟩ := hc q hq
      have ha : G.Adj ⟨_,site_region hx⟩ ⟨_,hub_region hq⟩ := he
      exact (site _ hx).trans ha.reachable
  have : Nonempty (region s r X c) := ⟨a⟩
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

end Planar.Sweep
end

-- Planar.SweepPersist
section
/-!
# Persistence of two detached components

If two distinct permitted components are wholly free, neither can meet
the next group. Erasing one blocks every contact to the other. Applying
this at each subsequent gap preserves both as whole components.
-/

namespace Planar.Sweep

open Finset Demand

variable {α R : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c : ℤ} {l : List α} {s : Bool}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {e : Step α}

theorem Model.Refines.fixedOpt [LinearOrder R] {M F : Model α R} (h : M.Refines F id)
    (ho : M.FixedOpt L N p) : F.FixedOpt L N p := by
  refine ⟨h.passage.mp ho.passage,Subset.rfl,rfl,?_⟩
  rintro T q ht rfl hq ⟨e,he,hn,hh⟩
  apply ho.best ht rfl (h.passage.mpr hq)
  refine ⟨e,he,hn,?_⟩
  intro a ha ha'
  change id (M.step a.1 a.2) < id (M.step e.1 e.2)
  rw [h.step (hq.mem ha).2.1.1,h.step (ho.passage.mem he).2.1.1]
  exact hh a ha ha'

theorem Component.persist (h : Component es D X) (hxy : X ⊆ Y)
    (hn : ¬ Links es (Y \ X) D) : Component es D Y := by
  refine ⟨h.nonempty,h.subset.trans hxy,h.connected,?_⟩
  intro he
  have hs : Y \ D ⊆ (X \ D) ∪ (Y \ X) := by
    intro a ha
    obtain ⟨hay,had⟩ := mem_sdiff.mp ha
    by_cases hx : a ∈ X
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,had⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hay,hx⟩)
  exact (he.mono Subset.rfl hs).union_right.elim h.closed (fun h => hn h.symm)

variable [Fintype α]

theorem reverse_sign :
    (chronology es ds masks c A l s).reverse.Refines (chronology es ds masks c A l (!s)) id := by
  refine ⟨fun _ => Iff.rfl,monotone_id,?_⟩
  intro X Y h
  have hh := make_reverse ds es (Permitted es ds masks c A) l (!s) h
  rw [Bool.not_not] at hh
  exact hh

theorem Model.Sorted.flip (ho : (chronology es ds masks c A l s).FixedOpt L N p) :
    (chronology es ds masks c A l (!s)).FixedOpt Nᶜ Lᶜ (revPass p) :=
  reverse_sign.fixedOpt ho.reverse

theorem Model.Gap.flip (hg : (chronology es ds masks c A l s).Gap L N p X) :
    (chronology es ds masks c A l (!s)).Gap Nᶜ Lᶜ (revPass p) Xᶜ :=
  reverse_sign.gap hg.reverse

structure Marking (es : Edges α) (ds : Charges α)
    (masks : Finset α → Prop) (c : ℤ) (l : List α) : Prop where
  connected : Connects es
  charges : ∀ d ∈ ds, Spans es d.1
  listed : ∀ a, a ∈ l
  filling : Filling es ds masks c

theorem Marking.persist (m : Marking es ds masks c l)
    (ho : (chronology es ds masks c A l s).FixedOpt L N p) (he : (X,Y) ∈ p)
    (hD : Component es D X) (hE : Component es E X) (hne : D ≠ E)
    (hfree : E ⊆ N \ L) (hp : Permitted es ds masks c A E) :
    Component es D Y := by
  apply hD.persist (ho.passage.mem he).2.1.1
  intro h
  have hb := marked_erasure ho he m.connected m.listed m.charges m.filling hE hfree hp
  exact hb (h.mono Subset.rfl (subset_sdiff.mpr ⟨hD.subset,hD.disjoint hE hne⟩))

theorem Marking.persist_two (m : Marking es ds masks c l)
    (ho : (chronology es ds masks c A l s).FixedOpt L N p)
    (hq : (chronology es ds masks c A l s).Passage X T q) (hsub : ∀ e ∈ q, e ∈ p)
    (hD : Component es D X) (hE : Component es E X) (hne : D ≠ E)
    (hd : D ⊆ N \ L) (he : E ⊆ N \ L)
    (hp : Permitted es ds masks c A D) (hp' : Permitted es ds masks c A E) :
    Component es D T ∧ Component es E T := by
  induction hq with
  | nil => exact ⟨hD,hE⟩
  | cons _ _ _ ih =>
    have hh := hsub _ (List.mem_cons_self ..)
    exact ih (fun _ h => hsub _ (List.mem_cons_of_mem _ h))
      (m.persist ho hh hD hE hne he hp') (m.persist ho hh hE hD hne.symm hd hp)

theorem Marking.persist_gaps (m : Marking es ds masks c l)
    (ho : (chronology es ds masks c A l s).FixedOpt L N p)
    (hx : (chronology es ds masks c A l s).Gap L N p X)
    (ht : (chronology es ds masks c A l s).Gap L N p T) (hxt : X ⊆ T)
    (hD : Component es D X) (hE : Component es E X) (hne : D ≠ E)
    (hd : Disjoint D L) (he : Disjoint E L)
    (hp : Permitted es ds masks c A D) (hp' : Permitted es ds masks c A E) :
    Component es D T ∧ Component es E T := by
  have hxn := hx.subsets.2
  obtain ⟨a,b,c,rfl,_,hb,_⟩ := hx.subpassage ht hxt
  exact m.persist_two ho hb (fun _ h =>
    List.mem_append_left _ (List.mem_append_right _ h)) hD hE hne
    (subset_sdiff.mpr ⟨hD.subset.trans hxn,hd⟩)
    (subset_sdiff.mpr ⟨hE.subset.trans hxn,he⟩) hp hp'

end Planar.Sweep
end

-- Planar.SweepDetached
section
/-!
# Detached components on a reference shore

Two free permitted components persist together. Persistence is
impossible if a component must have attached at a later minimum or
if every possible exit lies on the variable sites.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c : ℤ} {l : List α} {s : Bool}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {β : Refined} {perm : Finset α → Prop}

omit [Fintype α] in
theorem Component.meets_lower (h : Component es D T)
    (hd : ∀ d ∈ ds, Spans es d.1)
    (hm : (refined ds es perm).MinOn L T T)
    (hs : (refined ds es perm).Separates L T) : ¬ Disjoint D L := by
  intro hh
  have hl := subset_sdiff.mpr ⟨hm.lower,hh.symm⟩
  have ht := Finset.sdiff_ssubset h.subset h.nonempty
  exact hs hl ht Subset.rfl (le_antisymm (h.deletion_le hd) (hm.le hl ht.1))

theorem Component.exit (h : Component es D X) (hc : Connects es)
    (hn : Xᶜ.Nonempty) : Links es D Xᶜ := by
  obtain ⟨a,ha⟩ := h.nonempty
  obtain ⟨b,hb⟩ := hn
  have hs : D ⊂ (univ : Finset α) :=
    ⟨subset_univ _,fun hh => mem_compl.mp hb (h.subset (hh (mem_univ b)))⟩
  obtain ⟨e,he,hsub,hsp⟩ := spans_univ hc D hs ⟨a,ha⟩
  have hU : univ \ D ⊆ (X \ D) ∪ Xᶜ := by
    intro x hx
    by_cases h : x ∈ X
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hx).2⟩)
    · exact mem_union_right _ (mem_compl.mpr h)
  exact ((Links.of_split he hsub hsp).mono Subset.rfl hU).union_right.resolve_left h.closed

theorem Marking.old_allowed (m : Marking es ds masks c l)
    (ho : (chronology es ds masks c A l s).FixedOpt L N p)
    (hx : (chronology es ds masks c A l s).Gap L N p X)
    (ht : (chronology es ds masks c A l s).Gap L N p T) (hxt : X ⊆ T)
    (hm : (marked es ds masks c A).MinOn L T T)
    (hs : (marked es ds masks c A).Separates L N) :
    Few es X (fun D => Disjoint D L ∧ Permitted es ds masks c A D) 1 := by
  apply Few.one
  intro D E hD hE hd he
  by_contra hn
  have hh := m.persist_gaps ho hx ht hxt hD hE hn hd.1 he.1 hd.2 he.2
  exact hh.1.meets_lower m.charges hm (hs.restrict Subset.rfl ht.subsets.2) hd.1

def Isolated (es : Edges α) (E D : Finset α) := Disjoint D E ∧ ¬ Links es D E

omit [Fintype α] [DecidableEq α] in
theorem Isolated.mono (h : Isolated es E D) (hs : X ⊆ D) : Isolated es E X :=
  ⟨h.1.mono_left hs,fun he => h.2 (he.mono hs Subset.rfl)⟩

theorem Marking.isolated_allowed (m : Marking es ds masks c l)
    (ho : (chronology es ds masks c A l s).FixedOpt L N p)
    (hx : (chronology es ds masks c A l s).Gap L N p X)
    (hl : L ⊆ E) (hn : Nᶜ ⊆ E) (hne : E.Nonempty) :
    Few es X (fun D => Isolated es E D ∧ Permitted es ds masks c A D) 1 := by
  apply Few.one
  intro D C hd hc hD hC
  by_contra h
  have h₁ := hD.1.1.mono_right hl
  have h₂ := hC.1.1.mono_right hl
  have hh := m.persist_gaps ho hx ho.passage.finish hx.subsets.2 hd hc h h₁ h₂ hD.2 hC.2
  have hsub : univ \ D ⊆ (N \ D) ∪ E := by
    intro a ha
    by_cases ha' : a ∈ N
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha',(mem_sdiff.mp ha).2⟩)
    · exact mem_union_right _ (hn (mem_compl.mpr ha'))
  obtain ⟨a,ha⟩ := hne
  obtain ⟨b,hb⟩ := hd.nonempty
  have hs : D ⊂ univ :=
    ⟨subset_univ _,fun hh => disjoint_left.mp hD.1.1 (hh (mem_univ a)) ha⟩
  obtain ⟨e,he,hu,hs⟩ := spans_univ m.connected D hs ⟨b,hb⟩
  exact ((Links.of_split he hu hs).mono Subset.rfl hsub).union_right.elim hh.1.closed hD.1.2

theorem Marking.isolated_both (m : Marking es ds masks c l)
    (ho : (chronology es ds masks c A l s).FixedOpt L N p)
    (hx : (chronology es ds masks c A l s).Gap L N p X)
    (hl : L ⊆ E) (hn : Nᶜ ⊆ E) (hne : E.Nonempty) :
    Few es X (fun D => Isolated es E D ∧ Permitted es ds masks c A D) 1 ∧
    Few es Xᶜ (fun D => Isolated es E D ∧ Permitted es ds masks c A D) 1 := by
  exact ⟨m.isolated_allowed ho hx hl hn hne,
    m.isolated_allowed ho.flip hx.flip hn (by rwa [compl_compl]) hne⟩

end Planar.Sweep
end

-- Planar.SweepCoverage
section
/-!
# Coverage by pressure and by outer anchors

A whole exterior component costs zero relative to the present shore
and gives a strict saving. Positive pressure prohibits every such
permitted move. The same argument applies to the free part of an
outer anchor.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c : ℤ} {l : List α} {s : Bool}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {β : Refined} {k : Signed} {perm : Finset α → Prop}

theorem Component.blocked (h : Component es D Pᶜ) (hc : Connects es)
    (hd : ∀ d ∈ ds, Spans es d.1) (hpin : P.Nonempty)
    {cap : Refined → Prop} (ha : cap ((refined ds es perm).price P))
    (hf : (refined ds es perm).Fixed cap P N) (hp : P ⊆ N) (hs : D ⊆ N) :
    ¬ perm D := by
  intro hper
  obtain ⟨a,ha'⟩ := hpin
  have hdis : Disjoint D P := h.exterior_disjoint
  have hstr : P ⊂ P ∪ D := by
    obtain ⟨x,hx⟩ := h.nonempty
    exact ⟨subset_union_left,fun hh => disjoint_left.mp hdis hx (hh (mem_union_right _ hx))⟩
  have he := h.initial_price (p := perm) hd
  apply hf
  refine ⟨P ∪ D,union_subset hp hs,.one hstr.1 (fun _ => ⟨?_,he.symm ▸ ha⟩),?_⟩
  · change perm ((P ∪ D) \ P)
    rwa [union_sdiff_left, sdiff_eq_self_of_disjoint hdis]
  · exact lt_of_le_of_ne ((refined_ends ds es perm hstr.1).2.trans_eq he)
      (refined_separates ds perm hc ⟨a,.inl ha'⟩ Subset.rfl hstr Subset.rfl).symm

theorem Marking.exterior_blocked (m : Marking es ds masks c l)
    (hi : (marked es ds masks c A).Pressure E β) (hb : 0 < β) (hn : Eᶜ.Nonempty)
    (h : Component es D E) : ¬ Permitted es ds masks c A D := by
  have hh : Component es D Eᶜᶜ := by rwa [compl_compl]
  exact hh.blocked m.connected m.charges hn
    (by change _ - _ < β; rwa [sub_self]) hi (subset_univ _) (subset_univ _)

theorem Marking.rebase_blocked (m : Marking es ds masks c l)
    (hi : (marked es ds masks c A).Stable L N β)
    (hx : (marked es ds masks c A).Supported (· < β) L X)
    (ht : X ⊂ N) (hb : (marked es ds masks c A).price X < β)
    (h : Component es D (N \ X)ᶜ) : ¬ Permitted es ds masks c A D := by
  have hn : (N \ X)ᶜᶜ.Nonempty := by
    rw [compl_compl]
    exact sdiff_nonempty.mpr ht.2
  exact m.exterior_blocked (hi.pressure ht.1 hx) (sub_pos.mpr hb) hn h

theorem Marking.anchor_blocked (m : Marking es ds masks c l)
    (ha : (chronology es ds masks c A l s).Anchor L S U Z X k p)
    (hb : (marked es ds masks c A).price S < unsigned k)
    (hn : Xᶜ.Nonempty) (h : Component es D X) (hfree : Disjoint D L) :
    ¬ Permitted es ds masks c A D := by
  have href := signed_refines (marked es ds masks c A) l s
  have hxs := ha.subsets.2.1
  have hs := ha.subsets.2.2
  have hz : Z ⊆ S := ha.min.lower.trans hxs
  have hlt : (marked es ds masks c A).price X < unsigned k :=
    (href.le (ha.min.le hz hs)).trans_lt hb
  have hsym := refined_symmetric ds es (Permitted es ds masks c A)
  have hf := (href.symmetric_reverse hsym).fixed_cap ha.fixed
  have hh : Component es D Xᶜᶜ := by rwa [compl_compl]
  exact hh.blocked (cap := (· < unsigned k)) m.connected m.charges hn
    ((hsym.states X).trans_lt hlt) hf (compl_subset_compl.mpr ha.subsets.1)
    (fun _ h => mem_compl.mpr (disjoint_left.mp hfree h))

omit [Fintype α] in
theorem Model.GainChain.cheap_start
    (hp : (chronology es ds masks c A l s).GainChain N ((· < β) ∘ unsigned) S T p)
    (hs : S ≠ T) : (marked es ds masks c A).price S < β := by
  have hh := hp.passage
  have hu := (signed_refines (marked es ds masks c A) l s).under hh |>.mp hp.under
  cases hh with
  | nil => exact (hs rfl).elim
  | cons hxy _ _ =>
    exact (refined_ends ds es (Permitted es ds masks c A) hxy.1).1.trans_lt
      (hu _ (List.mem_cons_self ..))

end Planar.Sweep
end

-- Planar.SweepFewFree
section
/-!
# Adding the three exceptional components

The small-free bound uses only the original initialization condition
and the total mass. A complete shore may also contain one component
meeting the original connected fixed set.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c : ℤ} {l : List α} {s : Bool}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {β : Refined} {K n : ℕ} {fs : List (Finset α)} {test : Finset α → Prop}

def SmallFree (es : Edges α) (ds : Charges α) (masks : Finset α → Prop) (c : ℤ) (K : ℕ) :=
  ∀ ⦃X A⦄, cutSize es X ≤ 4 * ((K : ℤ) + 1) →
    Few es X (fun D => D ⊆ A ∧ ¬ Permitted es ds masks c A D) 3

theorem smallFree_of_init (w : α → ℕ) (K : ℕ)
    (hm : 2 * mass w univ ≤ 3 * (K : ℤ))
    (hinit : ∀ ⦃D⦄, D.Nonempty → Spans es D →
      5 * cutSize es D + 8 * mass w D < 8 * ((K : ℤ) + 1) → Direct ds masks c D) :
    SmallFree es ds masks c K := by
  intro X A hx t ht
  exact small_free w K ht hm hx (fun _ hd _ => hinit hd.nonempty hd.connected)

omit [Fintype α] in
theorem SmallFree.count (h : SmallFree es ds masks c K) (hx : cutSize es X ≤ 4 * ((K : ℤ) + 1))
    (hf : ∀ ⦃D⦄, Component es D X → test D → D ⊆ A)
    (ha : Few es X (fun D => test D ∧ Permitted es ds masks c A D) n) :
    Few es X test (n + 3) := by
  apply ha.combine (h (A := A) hx)
  intro D hd ht
  by_cases hp : Permitted es ds masks c A D
  · exact .inl ⟨ht,hp⟩
  · exact .inr ⟨hf hd ht,hp⟩

theorem SmallFree.total (h : SmallFree es ds masks c K) (hx : cutSize es X ≤ 4 * ((K : ℤ) + 1))
    (hp : Spans es P) (hs : P ⊆ X ∨ Disjoint P X)
    (ha : Few es X (Permitted es ds masks c Pᶜ) n) :
    (components es X).card ≤ n + 4 := by
  have hh : Few es X (fun D => ¬ Disjoint D P) 1 := by
    rcases hs with hs | hs
    · exact Few.meeting hp hs
    · exact Few.zero (fun _ hd h => h (hs.symm.mono_left hd.subset))
  have hf : Few es X (fun D => Disjoint D P) (n + 3) :=
    h.count (A := Pᶜ) hx
      (fun _ _ h' _ ha => mem_compl.mpr (disjoint_left.mp h' ha))
      (ha.of_imp (fun _ _ h' => h'.2))
  exact Few.all.mp (hf.combine hh (r := fun _ => True) (fun _ _ _ => em _))

theorem SmallFree.isolated (h : SmallFree es ds masks c K)
    (hx : cutSize es X ≤ 4 * ((K : ℤ) + 1)) (hp : P ⊆ E)
    (ha : Few es X (fun D => Isolated es E D ∧ Permitted es ds masks c Pᶜ D) 1) :
    Few es X (Isolated es E) 4 :=
  h.count hx (fun _ _ h' _ ha => mem_compl.mpr
    (disjoint_left.mp (h'.1.mono_right hp) ha)) ha

theorem Marking.old_count (m : Marking es ds masks c l) (h : SmallFree es ds masks c K)
    (ho : (chronology es ds masks c A l s).FixedOpt L N p)
    (hx : (chronology es ds masks c A l s).Gap L N p X)
    (ht : (chronology es ds masks c A l s).Gap L N p T) (hxt : X ⊆ T)
    (hm : (marked es ds masks c A).MinOn L T T)
    (hs : (marked es ds masks c A).Separates L N) (hf : N \ L ⊆ A)
    (hcost : cutSize es X ≤ 4 * ((K : ℤ) + 1)) :
    Few es X (fun D => Disjoint D L) 4 :=
  h.count hcost (fun _ hd h' => (subset_sdiff.mpr
    ⟨hd.subset.trans hx.subsets.2,h'⟩).trans hf) (m.old_allowed ho hx ht hxt hm hs)

theorem Marking.exterior_count (m : Marking es ds masks c l) (h : SmallFree es ds masks c K)
    (hi : (marked es ds masks c Pᶜ).Uniform es fs K L N β)
    (hx : (marked es ds masks c Pᶜ).Supported (· < β) L X)
    (ht : X ⊂ N) (hb : (marked es ds masks c Pᶜ).price X < β)
    (hp : Spans es P) (hf : N \ L ⊆ Pᶜ) :
    (components es (N \ X)ᶜ).card ≤ 4 := by
  have hsub : P ⊆ (N \ X)ᶜ := fun _ ha =>
    mem_compl.mpr (fun hh => mem_compl.mp (hf (sdiff_subset_sdiff Subset.rfl hx.2.lower hh)) ha)
  have hc := (hi.exterior ht.1 hx).1
  exact h.total (n := 0) hc hp (.inl hsub)
    (Few.zero (fun _ hh => m.rebase_blocked hi.stable hx ht hb hh))

end Planar.Sweep
end

-- Planar.SweepFuture
section
/-!
# Components of the future shore

At the last gap in reverse order, at most one permitted component can
miss the fixed future. If two did so earlier they would persist to that
last gap. Components meeting the fixed future are instead charged to
distinct components within the fixed future itself.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c : ℤ} {l : List α} {s : Bool}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {β : Refined} {K n : ℕ}

structure Future (es : Edges α) (ds : Charges α) (masks : Finset α → Prop)
    (c : ℤ) (A L N : Finset α) : Prop where
  fixed : Few es Nᶜ (Permitted es ds masks c A) 1
  initial : Few es Lᶜ (fun D => Disjoint D Nᶜ ∧ Permitted es ds masks c A D) 1

theorem Future.root (hd : ∀ d ∈ ds, Spans es d.1)
    (hh : ∀ ⦃D⦄, Component es D Pᶜ → ¬ Direct ds masks c D) :
    Future es ds masks c Pᶜ P univ := by
  constructor
  · apply Few.zero
    intro D h _
    obtain ⟨a,ha⟩ := h.nonempty
    exact mem_compl.mp (h.subset ha) (mem_univ _)
  · exact Few.zero (fun _ h hp => hh h ((h.permitted_iff hd).mp hp.2))

theorem Future.missing (h : Future es ds masks c A L N) (m : Marking es ds masks c l)
    (ho : (chronology es ds masks c A l s).FixedOpt L N p)
    (hx : (chronology es ds masks c A l s).Gap L N p X) :
    Few es Xᶜ (fun D => Disjoint D Nᶜ ∧ Permitted es ds masks c A D) 1 := by
  apply Few.one
  intro D E hd he hD hE
  by_contra hn
  have hh := m.persist_gaps ho.flip hx.flip ho.flip.passage.finish
    (compl_subset_compl.mpr hx.subsets.1) hd he hn hD.1 hE.1 hD.2 hE.2
  exact hn (h.initial.eq hh.1 hh.2 hD hE)

theorem Future.meeting (h : Future es ds masks c A L N) (hx : X ⊆ N) :
    Few es Xᶜ (fun D => ¬ Disjoint D Nᶜ ∧ Permitted es ds masks c A D) 1 := by
  apply h.fixed.lift
  intro D hd hD
  obtain ⟨E,he,hsub⟩ := hd.contains (compl_subset_compl.mpr hx) hD.1
  exact ⟨E,he,hD.2.hered hsub,hsub⟩

theorem Future.allowed (h : Future es ds masks c A L N) (m : Marking es ds masks c l)
    (ho : (chronology es ds masks c A l s).FixedOpt L N p)
    (hx : (chronology es ds masks c A l s).Gap L N p X) :
    Few es Xᶜ (Permitted es ds masks c A) 2 := by
  apply (h.missing m ho hx).combine (h.meeting hx.subsets.2)
  intro D _ hp
  exact (em (Disjoint D Nᶜ)).imp (fun h => ⟨h,hp⟩) (fun h => ⟨h,hp⟩)

theorem Future.count (h : Future es ds masks c Pᶜ L N) (m : Marking es ds masks c l)
    (hf : SmallFree es ds masks c K) (hp : Spans es P)
    (hpin : P ⊆ L ∨ P ⊆ Nᶜ)
    (ho : (chronology es ds masks c Pᶜ l s).FixedOpt L N p)
    (hx : (chronology es ds masks c Pᶜ l s).Gap L N p X)
    (hcost : cutSize es X ≤ 4 * ((K : ℤ) + 1)) :
    (components es Xᶜ).card ≤ 6 := by
  have hc : cutSize es Xᶜ ≤ 4 * ((K : ℤ) + 1) := by rwa [cutSize_compl]
  have hs : P ⊆ Xᶜ ∨ Disjoint P Xᶜ := by
    rcases hpin with h | h
    · exact .inr (disjoint_left.mpr fun _ ha hh => mem_compl.mp hh (hx.subsets.1 (h ha)))
    · exact .inl (h.trans (compl_subset_compl.mpr hx.subsets.2))
  exact hf.total hc hp hs (h.allowed m ho hx)

theorem Future.count_missing (h : Future es ds masks c Pᶜ L N) (m : Marking es ds masks c l)
    (hf : SmallFree es ds masks c K) (hpin : P ⊆ Nᶜ)
    (ho : (chronology es ds masks c Pᶜ l s).FixedOpt L N p)
    (hx : (chronology es ds masks c Pᶜ l s).Gap L N p X)
    (hcost : cutSize es X ≤ 4 * ((K : ℤ) + 1)) :
    Few es Xᶜ (fun D => Disjoint D Nᶜ) 4 := by
  have hc : cutSize es Xᶜ ≤ 4 * ((K : ℤ) + 1) := by rwa [cutSize_compl]
  exact hf.count hc (fun _ _ h' _ ha =>
    mem_compl.mpr (disjoint_left.mp (h'.mono_right hpin) ha)) (h.missing m ho hx)

theorem Future.count_fixed (h : Future es ds masks c Pᶜ L N)
    (hf : SmallFree es ds masks c K) (hp : Spans es P) (hpin : P ⊆ L ∨ P ⊆ Nᶜ)
    (hsub : L ⊆ N) (hcost : cutSize es Nᶜ ≤ 4 * ((K : ℤ) + 1)) :
    (components es Nᶜ).card ≤ 5 := by
  have hs : P ⊆ Nᶜ ∨ Disjoint P Nᶜ := by
    rcases hpin with h | h
    · exact .inr (disjoint_left.mpr fun _ ha hh => mem_compl.mp hh (hsub (h ha)))
    · exact .inl h
  exact hf.total hcost hp hs h.fixed

end Planar.Sweep
end

-- Planar.SweepUniformChild
section
/-!
# From a capped reference to an auxiliary branch

Both possible orientations use the same parent cap. The only required
positions of the capped initialSegment are the shore and the gap just before
the opposite shore. The anchor position itself follows from optimality.
-/

namespace Planar.Sweep.Model

open Finset Demand

variable {α R J : Type*} [DecidableEq α] [LinearOrder R] [LinearOrder J]
  {F : Model α R} {M : Model α J} {π : J → R} {β : R} {k : J}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r c d : List (Step α)} {e : Step α}

omit [LinearOrder J] in
theorem Gap.reaches (hg : M.Gap L T c X) (hh : M.Gap L T c Y) (hxy : X ⊆ Y)
    {cap : J → Prop} (hu : M.Under cap c) : M.Reaches cap X Y := by
  obtain ⟨a,b,d,rfl,_,hp,_⟩ := hg.subpassage hh hxy
  exact ⟨b,hp,(under_append.mp (under_append.mp hu).1).2⟩

theorem Refines.below (href : M.Refines F π) (hr : M.Reaches (· < k) X Y)
    (hk : π k < β) : F.Reaches (· < β) X Y :=
  href.reaches.mp (hr.weaken (fun _ h => (href.mono (le_of_lt h)).trans_lt hk))

def Band (M : Model α J) (cap : J → Prop) (L N S A : Finset α) (p : List (Step α)) :=
  ∃ T c d, M.Capped cap L N T c d ∧ p = c ++ d ∧ M.Gap L T c S ∧ M.Gap L T c A

theorem Band.reaches (h : M.Band ((· < β) ∘ π) L N S A p)
    (href : M.Refines F π) (hs : S ⊆ A) : F.Reaches (· < β) S A := by
  obtain ⟨_,_,_,hc,_,hs',ha⟩ := h
  exact href.reaches.mp (hs'.reaches ha hs hc.chain.under)

variable [Fintype α] [AddCommGroup J] [IsOrderedAddMonoid J]
  [AddCommGroup R] [IsOrderedAddMonoid R]
  {es : Edges α} {fs : List (Finset α)} {K : ℕ}

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem Anchor.band_forward (ha : M.Anchor L S A Z X k p) (hr : M.Passage S N r)
    (hb : M.Band ((· < β) ∘ π) L N S B (p ++ r))
    (hl : M.Laws) (hs : M.Separates L N) (href : M.Refines F π) :
    F.Fits L N β X B := by
  obtain ⟨T,c,d,hc,he,hg,hh⟩ := hb
  have ht := hc.rest.passage
  exact ⟨(ha.fits_forward hr he hc.chain ht hg hl hs href).1,
    (hc.chain.fits ht.subset hl hs href hg hh).2⟩

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem Anchor.band_reverse (ha : M.Anchor L S A Z X k p) (hr : M.Passage S N r)
    (hb : M.reverse.Band ((· < β) ∘ π) Nᶜ Lᶜ B Sᶜ (revPass (p ++ r)))
    (hl : M.Laws) (hs : M.Separates L N) (href : M.Refines F π)
    (hsym : F.StepSymmetric) (han : A ⊆ N) (hk : π k < β) :
    F.Fits Nᶜ Lᶜ β B Xᶜ := by
  obtain ⟨T,c,d,hc,he,hh,hg⟩ := hb
  have ht := hc.rest.passage
  exact ⟨(hc.chain.fits ht.subset hl.reverse hs.reverse
    (href.symmetric_reverse hsym) hh hg).1,
    (ha.fits_reverse hr he hc.chain ht hg hl hs href hsym han hc.fixed hk).2⟩

theorem Anchor.uniform_of_band (ha : M.Anchor L S e.1 Z X (M.key e) p)
    (ho : M.FixedOpt L N (p ++ q ++ e :: r))
    (hq : M.Passage S e.1 q) (ht : M.Passage e.1 N (e :: r))
    (hl : M.Laws) (hf : F.Laws) (hs : F.Separates L N) (href : M.Refines F π)
    (hsym : F.StepSymmetric) (hmove : F.MovementLaw)
    (hd : Disjoint S O) (hk : π (M.key e) < β)
    (hparent : (F.Uniform es fs K L N β ∧
        M.Band ((· < β) ∘ π) L N S Oᶜ (p ++ q ++ e :: r)) ∨
      (F.Uniform es fs K Nᶜ Lᶜ β ∧
        M.reverse.Band ((· < β) ∘ π) Nᶜ Lᶜ Oᶜᶜ Sᶜ (revPass (p ++ q ++ e :: r)))) :
    F.Uniform es fs K (child O S) (child O X) (F.reset O S (π (M.key e))) := by
  have hso : S ⊆ Oᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp hd h)
  have hxs := href.below ha.reaches hk
  have h₁ := href.separates hs
  rcases hparent with ⟨hp,hb⟩ | ⟨hp,hb⟩
  · have hr := hb.reaches href hso
    rw [List.append_assoc] at hb
    exact ha.child_uniform ho hq ht hl hf hs href hsym hmove hd hk hxs hr
      (.inl ⟨hp,ha.band_forward (hq.append ht) hb hl h₁ href⟩)
  · have hr := hsym.reaches (hb.reaches (href.symmetric_reverse hsym)
      (compl_subset_compl.mpr hso))
    rw [compl_compl,compl_compl] at hr
    rw [List.append_assoc] at hb
    exact ha.child_uniform ho hq ht hl hf hs href hsym hmove hd hk hxs hr
      (.inr ⟨hp,ha.band_reverse (hq.append ht) hb hl h₁ href hsym ht.subset hk⟩)

end Planar.Sweep.Model
end

-- Planar.SweepBranch
section
/-!
# Branches with a fixed original free set

A branch carries a working interval and its cap. All prices and masks
refer to the original sites. Every auxiliary interval obtained at a
near-shore minimum remains a branch. Its capped reference exists,
is unique, and gives a gain decision by nonemptiness of the initialSegment.
-/

namespace Planar.Sweep

open Finset Demand

variable {α R J : Type*} [DecidableEq α] [Fintype α]
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {e : Step α}
  {es : Edges α} {fs : List (Finset α)} {K : ℕ}

namespace Model

variable [LinearOrder R] [AddCommGroup R] [LinearOrder J] [AddCommGroup J]
  {F : Model α R} {M : Model α J} {π : J → R} {β : R}

structure Branch (F : Model α R) (es : Edges α) (fs : List (Finset α))
    (K : ℕ) (A L N : Finset α) (β : R) : Prop where
  subset : L ⊆ N
  free : N \ L ⊆ A
  uniform : F.Uniform es fs K L N β

omit [Fintype α] [AddCommGroup J] in
theorem Band.fixedOpt {cap : J → Prop} (h : M.Band cap L N X Y p) :
    M.FixedOpt L N p := by
  obtain ⟨_,_,_,hc,rfl,_,_⟩ := h
  exact hc.optimum

variable [IsOrderedAddMonoid J] [IsOrderedAddMonoid R]

/-- Witnesses for either orientation of the parent. The reverse band
uses the actual reversed model, with the original cap projection. -/
def Parent (F : Model α R) (M : Model α J) (π : J → R) (es : Edges α)
    (fs : List (Finset α)) (K : ℕ) (A L N S O : Finset α) (β : R) (p : List (Step α)) :=
  (F.Branch es fs K A L N β ∧ M.Band ((· < β) ∘ π) L N S Oᶜ p) ∨
    (F.Branch es fs K A Nᶜ Lᶜ β ∧
      M.reverse.Band ((· < β) ∘ π) Nᶜ Lᶜ Oᶜᶜ Sᶜ (revPass p))

omit [IsOrderedAddMonoid R] [IsOrderedAddMonoid J] [AddCommGroup J] in
theorem Parent.free (h : F.Parent M π es fs K A L N S O β p) : N \ L ⊆ A := by
  rcases h with ⟨h,_⟩ | ⟨h,_⟩
  · exact h.free
  · simpa only [rev_movement] using h.free

omit [IsOrderedAddMonoid R] [IsOrderedAddMonoid J] [AddCommGroup J] in
theorem Parent.fixedOpt (h : F.Parent M π es fs K A L N S O β p) :
    M.FixedOpt L N p := by
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · exact h.fixedOpt
  · simpa only [reverse_reverse,compl_compl,revPass_revPass] using h.fixedOpt.reverse

/-- The anchor is constructed from the near-shore interval and its
low run, even if the run starts outside the base departure. -/
theorem Parent.child_exists (h : F.Parent M π es fs K A L N S O β (p ++ q ++ e :: r))
    (hp : M.Passage L S p) (hq : M.Passage S e.1 q) (ht : M.Passage e.1 N (e :: r))
    (hu : M.Under (· < M.key e) q) (hm : M.MinOn S e.1 S)
    (hl : M.Laws) (hf : F.Laws) (hs : F.Separates L N) (href : M.Refines F π)
    (hkeys : M.SeparateKeys L N) (hsym : F.StepSymmetric) (hmove : F.MovementLaw)
    (hd : Disjoint S O) (hk : π (M.key e) < β) :
    ∃ Z X, M.Anchor L S e.1 Z X (M.key e) p ∧
      F.Branch es fs K A (child O S) (child O X) (F.reset O S (π (M.key e))) := by
  have ho := h.fixedOpt
  have ho' := ho.initialSegment (hp.append hq) ht
  obtain ⟨Z,X,ha⟩ := ho'.anchor hp hq hu hm hl
    ((href.separates hs).restrict Subset.rfl ht.subset) (hkeys.restrict Subset.rfl ht.subset)
  have hxs := ha.subsets.2.1
  refine ⟨Z,X,ha, (child_antitone hxs Subset.rfl hd).mpr hxs,?_,?_⟩
  · rw [child_diff hxs hd]
    exact (sdiff_subset_sdiff (hq.subset.trans ht.subset) ha.subsets.1).trans h.free
  · exact ha.uniform_of_band ho hq ht hl hf hs href hsym hmove hd hk
      (h.imp (fun h => ⟨h.1.uniform,h.2⟩) (fun h => ⟨h.1.uniform,h.2⟩))

end Model

variable {ds : Charges α} {masks : Finset α → Prop} {c : ℤ}
  {l : List α} {s : Bool} {β : Refined}

theorem marked_branch_root (h : RimBound es fs) (K : ℕ)
    (masks : Finset α → Prop) (c : ℤ)
    (h₀ : cost (weighted es fs (weight K fs.length)) P P <
      threshold (weight K fs.length) ((K : ℤ) + 1)) :
    let ds := weighted es fs (weight K fs.length)
    (marked es ds masks c Pᶜ).Branch es fs K Pᶜ P univ
      (cap (threshold (weight K fs.length) ((K : ℤ) + 1))) :=
  ⟨subset_univ _,Subset.rfl,marked_uniform_root h K masks c h₀⟩

theorem Model.Branch.reference (hi : (marked es ds masks c Pᶜ).Branch es fs K Pᶜ L N β)
    (hp : P.Nonempty) (hc : Connects es) (hl : ∀ a, a ∈ l) (s : Bool)
    (hd : ∀ a ∈ Pᶜ, Direct ds masks c {a}) :
    let M := chronology es ds masks c Pᶜ l s
    let test := (· < β) ∘ unsigned
    ∃ T u v, M.Capped test L N T u v ∧
      ((marked es ds masks c Pᶜ).Gain (· < β) L N ↔ u ≠ []) ∧
      ∀ ⦃W p q⦄, M.Capped test L N W p q → T = W ∧ u = p ∧ v = q := by
  intro M test
  obtain ⟨a,ha⟩ := hp
  have hpin : a ∈ L ∨ a ∉ N := or_iff_not_imp_left.mpr
    (fun h hn => mem_compl.mp (hi.free (mem_sdiff.mpr ⟨hn,h⟩)) ha)
  have hs := refined_separates ds (Permitted es ds masks c Pᶜ) hc ⟨a,hpin⟩
  have href := make_refines ds es (Permitted es ds masks c Pᶜ) l s
  have h₁ := make_laws ds es (Permitted.hereditary es ds masks c Pᶜ) l s
  have h₂ := make_keys ds es (Permitted es ds masks c Pᶜ) hl s L N
  have h₃ : Downward test := href.downward (downward_lt β)
  have hsingle : ∀ b ∈ N \ L, M.permit {b} :=
    fun b hb => (hd b (hi.free hb)).permits (singleton_subset_iff.mpr (hi.free hb)) Subset.rfl
  obtain ⟨T,u,v,hcap⟩ := M.exists_capped hi.subset hsingle h₁ (href.separates hs) h₂ h₃
  exact ⟨T,u,v,hcap,hcap.refined_gain href h₁ hs (downward_lt β),
    fun _ _ _ h => hcap.unique h h₁ (href.separates hs) h₂ h₃⟩

end Planar.Sweep
end

-- Planar.SweepClearance
section
/-!
# Clearance at the two ends of a crossing

The refined price of the signed peak bounds every step. Since the
price of a step dominates that of its lower gap, an interior gap of
a nonsingleton crossing gives strict positivity at the near shore.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] [LinearOrder R] [LinearOrder K]
  {F : Model α R} {M : Model α K} {π : K → R}
  {S T U V W X Y Z L N : Finset α} {p q r : List (Step α)} {e a : Step α}

omit [DecidableEq α] in
theorem Peak.le (he : M.Peak p e) (ha : a ∈ p) : M.key a ≤ M.key e := by
  by_cases hh : a = e
  · rw [hh]
  · exact (he.greatest a ha hh).le

theorem Peak.refined_le (he : M.Peak p e) (hp : M.Passage S T p)
    (href : M.Refines F π) (ha : a ∈ p) : F.key a ≤ π (M.key e) := by
  have hh := href.mono (he.le ha)
  rw [key,href.step (hp.mem ha).2.1.1] at hh
  exact hh

theorem Peak.gap_le (he : M.Peak p e) (hp : M.Passage S T p)
    (href : M.Refines F π) (hg : M.Gap S T p X) (hx : X ≠ T)
    (hcov : ∀ ⦃U V⦄, U ⊆ V → F.price U ≤ F.step U V) :
    F.price X ≤ π (M.key e) := by
  obtain ⟨a,ha,ha'⟩ := hg.next.resolve_left hx
  rw [← ha']
  exact (hcov (hp.mem ha).2.1.1).trans (he.refined_le hp href ha)

variable [AddCommGroup R] [IsOrderedAddMonoid R]

theorem Departure.clearance (hd : M.Departure S T p) (he : M.Peak p e)
    (href : M.Refines F π) (hs : F.Separates S T)
    (hcov : ∀ ⦃U V⦄, U ⊆ V → F.price U ≤ F.step U V) :
    0 ≤ π (M.key e) - F.price S ∧
    (2 ≤ p.length → 0 < π (M.key e) - F.price S) := by
  have hd' := href.departure hs Subset.rfl hd
  refine ⟨sub_nonneg.mpr (he.gap_le hd.passage href hd.passage.start
    (fun h => hd.saving.ne (congrArg _ h.symm)) hcov),?_⟩
  intro hn
  obtain ⟨U,hg,hsu,hut⟩ := hd.passage.interior hn
  have hg' : F.Gap S T p U := by
    obtain ⟨q,r,he,hq,hr⟩ := hg
    exact ⟨q,r,he,href.passage.mp hq,href.passage.mp hr⟩
  exact sub_pos.mpr ((hd'.interior_lt hs hg' hsu hut).trans_le
    (he.gap_le hd.passage href hg (fun h => hut.2 (subset_of_eq h.symm)) hcov))

theorem Departure.opposite_clearance [Fintype α] (hd : M.Departure S T p)
    (href : M.Refines F π) (hs : F.Separates S T) (hsym : F.Symmetric) (k : R) :
    k - F.price S < k - F.price Tᶜ := by
  rw [hsym]
  exact sub_lt_sub_left (href.departure hs Subset.rfl hd).saving k

end Planar.Sweep.Model
end

-- Planar.SweepBranchCrossing
section
/-!
# Creating an auxiliary branch at a crossing

A crossing may be viewed from either shore. In both orientations the
near shore minimizes up to the peak. The resulting auxiliary search
has strictly fewer free sites than its parent, with a witness supplied
by the movement of the peak itself.
-/

namespace Planar.Sweep.Model

open Finset Demand

variable {α R J : Type*} [DecidableEq α] [Fintype α] [LinearOrder J]
  {M : Model α J} {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {e : Step α}

def Crossing (M : Model α J) (S T : Finset α) (q : List (Step α)) :=
  M.Departure S T q ∨ M.reverse.Departure Tᶜ Sᶜ (revPass q)

theorem Crossing.reverse (h : M.Crossing S T q) : M.reverse.Crossing Tᶜ Sᶜ (revPass q) := by
  rcases h with h | h
  · right
    simpa only [reverse_reverse,compl_compl,revPass_revPass]
  · exact .inl h

theorem Crossing.passage (h : M.Crossing S T q) : M.Passage S T q := by
  rcases h with h | h
  · exact h.passage
  · simpa only [reverse_reverse,compl_compl,revPass_revPass] using h.passage.reverse

theorem Crossing.nonempty (h : M.Crossing S T q) : S ≠ T := by
  rintro rfl
  rcases h with h | h <;> exact h.saving.false

variable [AddCommGroup J] [IsOrderedAddMonoid J]

theorem Crossing.near_min (h : M.Crossing S T q) (ho : M.FixedOpt S T q)
    (hl : M.Laws) (hs : M.Separates S T) (he : e ∈ q) :
    M.MinOn S e.1 S := by
  rcases h with h | h
  · exact h.min_before ho hl hs he
  · have hm := (h.min_end ho.reverse hl.reverse hs.reverse).reverse
    rw [reverse_reverse,compl_compl,compl_compl] at hm
    obtain ⟨hx,hxy,hy,_⟩ := ho.passage.mem he
    exact hm.restrict Subset.rfl Subset.rfl hx (hxy.1.trans hy)

omit [IsOrderedAddMonoid J] [AddCommGroup J] in
theorem Anchor.free_strict (ha : M.Anchor L S e.1 Z X (M.key e) p)
    (ht : M.Passage e.1 N (e :: r)) (hd : Disjoint S O) :
    child O X \ child O S ⊂ N \ L := by
  obtain ⟨hl,hx,hs⟩ := ha.subsets
  rw [child_diff hx hd]
  refine ⟨sdiff_subset_sdiff (hs.trans ht.subset) hl,?_⟩
  intro hh
  obtain ⟨_,he,hn,_⟩ := ht.mem (List.mem_cons_self ..)
  obtain ⟨a,ha,ha'⟩ := exists_of_ssubset he
  have hn' : a ∈ N \ L := mem_sdiff.mpr ⟨hn ha,
    fun h => ha' (hs (hx (hl h)))⟩
  exact ha' (hs (mem_sdiff.mp (hh hn')).1)

variable [LinearOrder R] [AddCommGroup R] [IsOrderedAddMonoid R]
  {F : Model α R} {π : J → R} {β : R}
  {es : Edges α} {fs : List (Finset α)} {K : ℕ}

theorem Parent.crossing_child (h : F.Parent M π es fs K A L N S O β (p ++ q ++ r))
    (hp : M.Passage L S p) (hc : M.Crossing S T q) (hr : M.Passage T N r)
    (he : M.Peak q e) (hl : M.Laws) (hf : F.Laws) (hs : F.Separates L N)
    (href : M.Refines F π) (hkeys : M.SeparateKeys L N)
    (hsym : F.StepSymmetric) (hmove : F.MovementLaw)
    (hd : Disjoint S O) (hk : π (M.key e) < β) :
    ∃ Z X, M.Anchor L S e.1 Z X (M.key e) p ∧
      F.Branch es fs K A (child O S) (child O X) (F.reset O S (π (M.key e))) ∧
      child O X \ child O S ⊂ N \ L := by
  have hq := hc.passage
  have ho := h.fixedOpt.between hp hq hr
  have hm := hc.near_min ho hl ((href.separates hs).restrict hp.subset hr.subset) he.mem
  obtain ⟨a,b,rfl,ha,hb,hu,_⟩ := he.split hq
  have hstep := hq.mem he.mem
  have ht : M.Passage e.1 N (e :: (b ++ r)) :=
    .cons hstep.2.1 hstep.2.2.2 (hb.append hr)
  have heq : p ++ (a ++ e :: b) ++ r = p ++ a ++ e :: (b ++ r) := by
    simp only [List.append_assoc,List.cons_append]
  rw [heq] at h
  obtain ⟨Z,X,han,hnew⟩ := h.child_exists hp ha ht hu hm hl hf hs href hkeys hsym hmove hd hk
  exact ⟨Z,X,han,hnew,han.free_strict ht hd⟩

end Planar.Sweep.Model
end

-- Planar.SweepFutureChild
section
/-!
# The future component bounds do not grow at a change of reference

Every permitted component of the two new future shores is disjoint
from the previous exterior. At the fixed future it cannot meet the
anchor either. This charges each such component to an isolated one
on the relevant parent shore.
-/

namespace Planar.Sweep

open Finset Demand

variable {α R J : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c : ℤ} {l : List α} {s : Bool}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {β : Refined} {K n : ℕ} {k : Signed}

omit [Fintype α] in
theorem Component.isolated_of_covered (h : Component es D X) (hsub : E ⊆ X)
    (hp : Permitted es ds masks c A D)
    (hb : ∀ ⦃H⦄, Component es H E → ¬ Permitted es ds masks c A H) :
    Isolated es E D := by
  have hh : Disjoint D E := by
    by_contra hn
    obtain ⟨H,hH,hh⟩ := h.contains hsub hn
    exact hb hH (hp.hered hh)
  exact ⟨hh,fun he => h.closed (he.mono Subset.rfl (subset_sdiff.mpr ⟨hsub,hh.symm⟩))⟩

omit [Fintype α] in
theorem Component.of_union_right (h : Component es D (X ∪ Y)) (hn : Disjoint D X) :
    Component es D Y := by
  have hs : D ⊆ Y := fun _ ha =>
    (mem_union.mp (h.subset ha)).resolve_left (disjoint_left.mp hn ha)
  exact h.restrict hs subset_union_right

theorem Future.child (hxs : X ⊆ S) (he : E ⊆ X ∪ O)
    (hb : ∀ ⦃D⦄, Component es D E → ¬ Permitted es ds masks c A D)
    (hx : ∀ ⦃D⦄, Component es D X → Disjoint D E → ¬ Permitted es ds masks c A D)
    (hs : Few es S (fun D => Isolated es E D ∧ Permitted es ds masks c A D) 1)
    (ho : Few es O (fun D => Isolated es E D ∧ Permitted es ds masks c A D) 1) :
    Future es ds masks c A (Model.child O S) (Model.child O X) := by
  constructor
  · rw [Model.child,compl_compl]
    apply ho.lift
    intro D hd hp
    have hh := hd.isolated_of_covered he hp hb
    have hdis : Disjoint D X := by
      by_contra hn
      obtain ⟨H,hH,hsub⟩ := hd.contains subset_union_left hn
      exact hx hH (hh.1.mono_left hsub) (hp.hered hsub)
    exact ⟨D,hd.of_union_right hdis,⟨hh,hp⟩,Subset.rfl⟩
  · rw [Model.child,Model.child,compl_compl,compl_compl]
    apply hs.lift
    intro D hd hp
    have hh := hd.isolated_of_covered (he.trans (union_subset_union_left hxs)) hp.2 hb
    have hd' : Component es D (O ∪ S) := by rwa [union_comm]
    exact ⟨D,hd'.of_union_right (hp.1.mono_right subset_union_right),⟨hh,hp.2⟩,Subset.rfl⟩

namespace Model

variable [LinearOrder R] [AddCommGroup R] [LinearOrder J]
  {F : Model α R} {M : Model α J} {π : J → R} {b : R}
  {fs : List (Finset α)}

omit [Fintype α] in
theorem Band.gaps {cap : J → Prop} (h : M.Band cap L N X Y p) :
    M.Gap L N p X ∧ M.Gap L N p Y := by
  obtain ⟨_,_,_,hc,rfl,hx,hy⟩ := h
  exact ⟨hx.append hc.rest.passage,hy.append hc.rest.passage⟩

theorem Parent.gaps (h : F.Parent M π es fs K A L N S O b p) :
    M.Gap L N p S ∧ M.Gap L N p Oᶜ := by
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · exact h.gaps
  · obtain ⟨ha,hb⟩ := h.gaps
    simpa only [reverse_reverse,compl_compl,revPass_revPass] using
      And.intro hb.reverse ha.reverse

end Model

theorem Marking.future_child (m : Marking es ds masks c l)
    (ho : (chronology es ds masks c A l s).FixedOpt L N p)
    (hs : (chronology es ds masks c A l s).Gap L N p S)
    (ho' : (chronology es ds masks c A l s).Gap L N p Oᶜ)
    (ha : (chronology es ds masks c A l s).Anchor L S U Z X k q)
    (hprice : (marked es ds masks c A).price S < unsigned k)
    (hn : Xᶜ.Nonempty) (hne : E.Nonempty)
    (hl : L ⊆ E) (hf : Nᶜ ⊆ E) (he : E ⊆ X ∪ O)
    (hb : ∀ ⦃D⦄, Component es D E → ¬ Permitted es ds masks c A D) :
    Future es ds masks c A (Model.child O S) (Model.child O X) := by
  apply Future.child ha.subsets.2.1 he hb
  · exact fun _ h hh => m.anchor_blocked ha hprice hn h (hh.mono_right hl)
  · exact m.isolated_allowed ho hs hl hf hne
  · simpa only [compl_compl] using (m.isolated_both ho ho' hl hf hne).2

end Planar.Sweep
end
