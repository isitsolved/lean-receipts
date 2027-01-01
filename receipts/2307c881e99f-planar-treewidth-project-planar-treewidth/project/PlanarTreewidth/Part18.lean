import PlanarTreewidth.Part17

/-!
# Region histories
-/

set_option linter.unusedSectionVars false

-- Planar.SweepRimStripsMake
section
namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V}
  {ds : Charges V} {J S O C A P : Finset V}

theorem Strips.make (hJ : J ⊆ Cᶜ)
    (hp : Component (joins es ds S O) P J) (A : Finset V) :
    ∃ t u z, Strips es J C A P t u z := by
  let t := visits es Cᶜ A
  let T := t.biUnion id
  let u := visits es Cᶜ (P \ T)
  let z := visits es J (P ∩ T)
  have he (E) (hE : E ∈ z) :
      Component es E J ∧ E ⊆ P ∧ E ⊆ shared es Cᶜ A J ∧ E ⊆ T := by
    obtain ⟨he,hp'⟩ := mem_visits.mp hE
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hp'
    obtain ⟨hP,hT⟩ := mem_inter.mp hx'
    have h₁ := (he.connected.lift (ordinary_joins ds S O)).trapped he.subset hp.closed
      ⟨x,hx,hP⟩
    obtain ⟨D,hD,hh⟩ := mem_biUnion.mp hT
    obtain ⟨hd,hA⟩ := mem_visits.mp hD
    have hs := he.connected.trapped (he.subset.trans hJ) hd.closed ⟨x,hx,hh⟩
    have hj : ¬ Disjoint D J := not_disjoint_iff.mpr ⟨x,hh,he.subset hx⟩
    exact ⟨he,h₁,fun _ h => mem_shared.mpr ⟨D,hd,hA,hj,hs h⟩,
      hs.trans (subset_biUnion_of_mem id hD)⟩
  have hd : Disjoint t u := by
    apply disjoint_left.mpr
    intro E hE hE'
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (mem_visits.mp hE').2
    exact (mem_sdiff.mp hx').2 (mem_biUnion.mpr ⟨E,hE,hx⟩)
  have hu : Disjoint T (u.biUnion id) := selection_disjoint visits_subset visits_subset hd
  refine ⟨t,u,z,rfl,rfl,rfl,hp.subset,fun E h => (he E h).2.1,fun E h => (he E h).2.2.1,
    fun E h => (he E h).2.2.2,hd,?_,?_⟩
  · apply disjoint_left.mpr
    intro E hE hE'
    obtain ⟨x,hx⟩ := (he E hE).1.nonempty
    exact disjoint_left.mp hu ((he E hE).2.2.2 hx) (mem_biUnion.mpr ⟨E,hE',hx⟩)
  let H := J ∪ (Cᶜ \ T)
  refine ⟨H,hp.subset.trans subset_union_left,visits_complete ?_ ?_⟩
  · intro E hE
    rcases mem_union.mp hE with hE|hE
    · obtain ⟨he,_,_,ht⟩ := he E hE
      refine ⟨⟨he.nonempty,he.subset.trans subset_union_left,he.connected,?_⟩,
        fun h => (mem_visits.mp hE).2 (h.mono_right inter_subset_left)⟩
      intro hl
      have hh : H \ E ⊆ (J \ E) ∪ (Cᶜ \ T) := fun x hx =>
        (mem_union.mp (mem_sdiff.mp hx).1).elim (fun h => mem_union_left _
          (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hx).2⟩)) (mem_union_right _)
      exact selection_closed (show t ⊆ components es Cᶜ from visits_subset)
        (((hl.mono Subset.rfl hh).union_right.resolve_left he.closed).mono ht Subset.rfl)
    · obtain ⟨hE',hh⟩ := mem_visits.mp hE
      have hs : E ⊆ Cᶜ \ T := subset_sdiff.mpr ⟨hE'.subset,
        hu.symm.mono_left (subset_biUnion_of_mem id hE)⟩
      exact ⟨hE'.restrict (hs.trans subset_union_right) (union_subset hJ sdiff_subset),
        fun h => hh (h.mono_right sdiff_subset)⟩
  · intro x hx
    by_cases h : x ∈ T
    · have h₁ : P ∩ T ⊆ J := inter_subset_left.trans hp.subset
      exact biUnion_subset_biUnion_of_subset_left id subset_union_left
        (visits_cover (es := es) h₁ (mem_inter.mpr ⟨hx,h⟩))
    · have h₂ : P \ T ⊆ Cᶜ := sdiff_subset.trans (hp.subset.trans hJ)
      exact biUnion_subset_biUnion_of_subset_left id subset_union_right
        (visits_cover (es := es) h₂ (mem_sdiff.mpr ⟨hx,h⟩))

end Planar.Sweep
end

-- Planar.SweepRimStripCount
section
/-!
# The cost of reaching a single joined class

A projected class visits its inner ordinary components separately.
Subtracting the two join counts from the total budget cancels the
outer labels and all components visited by the child. At most 394
inner labels and additional facial representatives are needed.
-/

namespace Planar.Sweep.Strips

open Finset Demand Equiv Rotation Interface Stellation
open scoped Classical

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es : Edges V} {ds : Charges V}
  {hm : RotationMap es σ τ v} {J S O C A K W P : Finset V}
  {t u z : Finset (Finset V)}

theorem count (h : Strips es J C A P t u z)
    (hc : Compressed hm J S C A K W) (hjs : Disjoint J S)
    (ho : O ⊆ C) (hcov : J ∪ S ∪ O = univ) (ha : A ⊆ Cᶜ) (hn : A.Nonempty)
    (he : Connects es) (hf : (components es C).card ≤ 5)
    (hd : Facial es ds (σ * τ) v) (h₁ : Spans (joins es ds J C) A)
    (h₂ : Spans (joins es ds S O) P) :
    z.card + (extraFaces (σ * τ) v A P z).card ≤ 394 := by
  have : Nonempty V := ⟨hn.choose⟩
  have hh := h.fee_bound hc hjs ho hcov ha hn he hf
  unfold stripFee at hh
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,filter_mem_eq_inter,
    univ_inter,univ_inter,univ_inter,sum_const_nat (fun _ _ => rfl),Nat.mul_one] at hh
  change (∑ q ∈ freeFaces (σ * τ) v J, joinCost v t q) +
    (∑ q ∈ classFaces (σ * τ) v J S O, joinCost v (z ∪ u) q) +
    (extraFaces (σ * τ) v A P z).card ≤ t.card + u.card + 392 at hh
  have h₃ := h.child_count hd ha h₁
  have h₄ := h.class_count hd h₂
  omega

end Planar.Sweep.Strips
end

-- Planar.SweepRimClassSelection
section
/-!
# Ordinary and facial representatives in a joined class

Keep all inner ordinary components of the class. For each additional
contact choose just one component at a class corner on the face.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es : Edges V} {ds : Charges V}
  {hm : RotationMap es σ τ v} {J S O C A K W P X G E : Finset V}
  {t u z : Finset (Finset V)}

structure CoveredClass (es : Edges V) (ρ : Perm D) (v : D → V)
    (J A P : Finset V) (s : Finset (Finset V)) : Prop where
  subset : s ⊆ components es J
  bound : s.card ≤ 394
  ordinary : ∀ E, Component es E J → ¬ Disjoint E P → Links es E A → E ∈ s
  facial : ∀ q : Quotient (orb ρ), ¬ Disjoint (rim v q) A → ¬ Disjoint (rim v q) P →
    ∃ E ∈ s, ¬ Disjoint (rim v q) E

omit [Fintype D] in
theorem Strips.ordinary (h : Strips es J C A P t u z)
    (hc : Component (joins es ds S O) P J) (hJ : J ⊆ Cᶜ) (ha : A ⊆ Cᶜ)
    (he : Component es E J) (hp : ¬ Disjoint E P) (hl : Links es E A) : E ∈ z := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hp
  have he' := (he.connected.lift (ordinary_joins ds S O)).trapped he.subset hc.closed
    ⟨x,hx,hx'⟩
  rw [h.inner]
  apply mem_visits.mpr
  refine ⟨he,?_⟩
  intro hd
  have hdis : Disjoint E (t.biUnion id) :=
    disjoint_left.mpr fun _ hy hy' => disjoint_left.mp hd hy (mem_inter.mpr ⟨he' hy,hy'⟩)
  have ht := selection_closed h.child_subset
  apply ht
  apply hl.symm.mono _ (subset_sdiff.mpr ⟨he.subset.trans hJ,hdis⟩)
  rw [h.child]
  exact visits_cover ha

theorem Strips.select (h : Strips es J C A P t u z)
    (hc : Component (joins es ds S O) P J) (hJ : J ⊆ Cᶜ) (ha : A ⊆ Cᶜ)
    (hn : z.card + (extraFaces ρ v A P z).card ≤ 394) :
    ∃ s, CoveredClass es ρ v J A P s := by
  classical
  let L := extraFaces ρ v A P z
  have hh (i : L) : ∃ E, Component es E J ∧ ¬ Disjoint (rim v i.val) E := by
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (mem_extraFaces.mp i.property).2.1
    obtain ⟨E,hE,he⟩ := Component.covers es (hc.subset hx')
    exact ⟨E,hE,not_disjoint_iff.mpr ⟨x,hx,he⟩⟩
  choose f hf ht using hh
  refine ⟨z ∪ L.attach.image f,union_subset h.inner_subset ?_,?_,
    fun _ he hp hl => mem_union_left _ (h.ordinary hc hJ ha he hp hl),?_⟩
  · intro E he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem_components.mpr (hf i)
  · exact (card_union_le ..).trans ((Nat.add_le_add_left
      (card_image_le.trans_eq (card_attach ..)) _).trans hn)
  · intro q hq hq'
    by_cases h : (touched v z q).Nonempty
    · obtain ⟨E,hE⟩ := h
      exact ⟨E,mem_union_left _ (mem_touched.mp hE).1,(mem_touched.mp hE).2⟩
    let i : L := ⟨q,mem_extraFaces.mpr ⟨hq,hq',not_nonempty_iff_eq_empty.mp h⟩⟩
    exact ⟨f i,mem_union_right _ (mem_image_of_mem _ (mem_attach _ i)),ht i⟩

end Planar.Sweep
end

-- Planar.SweepRimSelectionResult
section
/-!
# Selection across one change of reference

The selected ordinary components include every ordinary neighbor in
the preceding center and a representative of every billed contact
there. The bound is absolute, with no dependence on earlier tables.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es : Edges V} {ds : Charges V}
  {hm : RotationMap es σ τ v} {J S O C A K W P X G E : Finset V}
  {s : Finset (Finset V)}

def selectionBudget := 789 * 394

structure Selected (es : Edges V) (ds : Charges V) (A J : Finset V)
    (s : Finset (Finset V)) : Prop where
  subset : s ⊆ components es J
  bound : s.card ≤ selectionBudget
  ordinary : ∀ E, Component es E J → Links es E A → E ∈ s
  facial : ∀ E, Billed es ds E → ¬ Disjoint E A → ¬ Disjoint E J →
    ∃ B ∈ s, ¬ Disjoint E B

namespace Overlay

variable (h : Overlay V D)

theorem class_choice (hc : Compressed h.map h.J h.S h.C h.A K W)
    (hs : Spans (joins h.es h.ds h.J h.C) h.A) (hn : h.A.Nonempty)
    (he : Connects h.es)
    (ht : Transition h.es h.ds h.J h.S h.O X G) (hC : h.C = X ∪ h.O)
    (hp : Component h.classes P h.J) :
    ∃ u, CoveredClass h.es (h.σ * h.τ) h.v h.J h.A P u := by
  have hj : h.J ⊆ h.Cᶜ := by rw [hC]; exact ht.center_inside
  have ha : h.A ⊆ h.Cᶜ := fun _ h' => mem_compl.mpr (disjoint_left.mp h.ac h')
  obtain ⟨t,u,z,hz⟩ := Strips.make hj hp h.A
  exact hz.select hp hj ha (hz.count hc h.js h.target ht.cover ha hn he
    (by rw [hC]; exact ht.fixed) h.facial hs hp.connected)

theorem selection (hc : Compressed h.map h.J h.S h.C h.A K W)
    (hs : Spans (joins h.es h.ds h.J h.C) h.A) (hn : h.A.Nonempty)
    (he : Connects h.es)
    (ht : Transition h.es h.ds h.J h.S h.O X G) (hC : h.C = X ∪ h.O) :
    ∃ s, Selected h.es h.ds h.A h.J s := by
  classical
  let t := (components h.classes h.J).filter (fun P => h.blocked P ∨ h.meets P)
  have hc' (i : t) := mem_components.mp (mem_filter.mp i.property).1
  choose f hf using (fun i : t => h.class_choice hc hs hn he ht hC (hc' i))
  let s := t.attach.biUnion f
  have hsub (i : t) : f i ⊆ s := subset_biUnion_of_mem f (mem_attach _ i)
  have ho (E) (hE : Component h.es E h.J) (hl : Links h.es E h.A) : E ∈ s := by
    obtain ⟨P,hP,hE'⟩ := (hE.connected.lift (ordinary_joins h.ds h.S h.O)).component
      hE.nonempty hE.subset
    have hh := h.ordinary_contact hP (hl.mono hE' Subset.rfl)
    let i : t := ⟨P,mem_filter.mpr ⟨mem_components.mpr hP,.inr hh⟩⟩
    obtain ⟨x,hx⟩ := hE.nonempty
    exact hsub i ((hf i).ordinary E hE (not_disjoint_iff.mpr ⟨x,hx,hE' hx⟩) hl)
  refine ⟨s,?_,?_,ho,?_⟩
  · intro E hE
    obtain ⟨i,_,hh⟩ := mem_biUnion.mp hE
    exact (hf i).subset hh
  · have hh : t.card ≤ 789 := Few.filter.mp (h.selected hc hs hn ht hC)
    unfold selectionBudget
    apply le_trans _ (Nat.mul_le_mul_right 394 hh)
    have hb := card_biUnion_le_card_mul t.attach f 394 (fun i _ => (hf i).bound)
    rw [card_attach] at hb
    exact hb
  · intro E hE ha hj
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hj
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp ha
    have hne : x ≠ y := fun he => disjoint_left.mp h.js hx' (he.symm ▸ h.child hy')
    rcases (h.facial E hE).2 with ⟨⟨a,b⟩,hb,rfl⟩ | ⟨q,rfl⟩
    · obtain ⟨B,hB,hxB⟩ := Component.covers h.es hx'
      refine ⟨B,ho B hB ?_,not_disjoint_iff.mpr ⟨x,hx,hxB⟩⟩
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact (hne rfl).elim
      · exact ⟨_,hb,.inl ⟨hxB,hy'⟩⟩
      · exact ⟨_,hb,.inr ⟨hxB,hy'⟩⟩
      · exact (hne rfl).elim
    · obtain ⟨w,hw,hw',r,hr,hwr⟩ := h.face_contact ha hj
      obtain ⟨P,hP,hP'⟩ := Component.covers h.classes hw
      have hh : h.meets P := ⟨_,site_region hP',_,hub_region hr,hwr⟩
      let i : t := ⟨P,mem_filter.mpr ⟨mem_components.mpr hP,.inr hh⟩⟩
      obtain ⟨B,hB,hB'⟩ := (hf i).facial q ha (not_disjoint_iff.mpr ⟨w,hw',hP'⟩)
      exact ⟨B,hsub i hB,hB'⟩

end Overlay

end Planar.Sweep
end

-- Planar.SweepRimTransitionSelect
section
namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D Q : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V} {ds : Charges V}
  {J S O X G A : Finset V}

theorem Transition.select (h : Transition es ds J S O X G)
    (R : RimDrawing es ds Q)
    (hm : RotationMap es σ τ v) (hc : Connects es) (hf : Facial es ds (σ * τ) v)
    (ha : A ⊆ S \ X) (hsp : Spans (joins es ds J (X ∪ O)) A) (hn : A.Nonempty) :
    ∃ s, Selected es ds A J s := by
  obtain ⟨K,W,hw⟩ := h.compress R hm hc hf ha hsp
  have hj : Disjoint J (X ∪ O) :=
    disjoint_left.mpr fun _ h' => mem_compl.mp (h.center_inside h')
  have ha' : Disjoint A (X ∪ O) :=
    disjoint_left.mpr fun _ h' => mem_compl.mp (h.side_inside (ha h'))
  let L : Overlay V D := ⟨es,ds,σ,τ,v,hm,hf,J,S,O,X ∪ O,A,h.js,hj,ha',
    subset_union_right,ha.trans sdiff_subset⟩
  exact L.selection hw hsp hn hc h rfl

end Planar.Sweep
end

-- Planar.SweepRimOldContacts
section
/-!
# Reaching the preceding center within the old shore

Enlarge the child drawing to a full component of the permitted joins
on the free region. Any old component meeting or touching the drawing
and containing a preceding center site has an ordinary contact from
such a site to the enlarged drawing.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V : Type} [DecidableEq V] {es : Edges V} {ds : Charges V}
  {J C A R U E B : Finset V} {s : Finset (Finset V)}

theorem Component.leave_drawing (h : Component es E U)
    (hj : ¬ Disjoint E J) (hd : Disjoint J A) (hh : ¬ Disjoint E A ∨ Links es E A) :
    Links es (E \ A) A := by
  by_cases hn : Disjoint E A
  · rw [sdiff_eq_self_of_disjoint hn]
    exact hh.resolve_left (not_not.mpr hn)
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hj
  obtain ⟨e,he,hsub,hs⟩ := h.connected.split_edge
    (show Split E A from ⟨⟨x,hx,hx'⟩,y,hy,disjoint_left.mp hd hy'⟩)
  exact (Links.of_split he hsub hs).symm

theorem Selected.meeting (h : Selected es ds A J s) (he : Links es (E ∩ J) A) :
    ¬ Disjoint E (s.biUnion id) := by
  intro hd
  obtain ⟨e,he,hh|hh⟩ := he
  · obtain ⟨hx,hx'⟩ := mem_inter.mp hh.1
    obtain ⟨B,hB,hxB⟩ := Component.covers es hx'
    have hb := h.ordinary B hB ⟨e,he,.inl ⟨hxB,hh.2⟩⟩
    exact disjoint_left.mp hd hx (mem_biUnion.mpr ⟨B,hb,hxB⟩)
  · obtain ⟨hx,hx'⟩ := mem_inter.mp hh.1
    obtain ⟨B,hB,hxB⟩ := Component.covers es hx'
    have hb := h.ordinary B hB ⟨e,he,.inr ⟨hxB,hh.2⟩⟩
    exact disjoint_left.mp hd hx (mem_biUnion.mpr ⟨B,hb,hxB⟩)

variable [Fintype V]

theorem Selected.old (h : Selected es ds A J s) (hA : Component (joins es ds J C) A R)
    (hu : U ⊆ J ∪ R) (hd : Disjoint J R) (he : Component es E U)
    (hj : ¬ Disjoint E J) (hh : ¬ Disjoint E A ∨ Links es E A) :
    ¬ Disjoint E (s.biUnion id) := by
  have hn := he.leave_drawing hj (hd.mono_right hA.subset) hh
  have hs : E \ A ⊆ (E ∩ J) ∪ (R \ A) := by
    intro x hx
    obtain ⟨hE,hA⟩ := mem_sdiff.mp hx
    rcases mem_union.mp (hu (he.subset hE)) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hE,h⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hA⟩)
  apply h.meeting
  exact ((hn.symm.mono Subset.rfl hs).union_right.resolve_right
    (fun h => hA.closed (h.lift (ordinary_joins ds J C)))).symm

theorem Component.reached (hA : Component (joins es ds J C) A R)
    (hb : Billed es ds B) (hd : Disjoint B J) (ha : ¬ Disjoint B A) :
    B ∩ R ⊆ A := by
  intro x hx
  obtain ⟨hx',hxR⟩ := mem_inter.mp hx
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp ha
  by_contra hn
  exact hA.closed ⟨(y,x),mem_joins.mpr (.inr ⟨B,hb,hy,hx',.inl hd⟩),
    .inl ⟨hy',mem_sdiff.mpr ⟨hxR,hn⟩⟩⟩

end Planar.Sweep
end

-- Planar.SweepRimRetainOld
section
/-!
# Retaining a bounded number of ordinary components on the old side

Retain every component missing J, together with every component
containing a selected component of J. This retains all ordinary
neighbors and one old-side representative of each billed support.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {J C A R U E B I L : Finset V} {s : Finset (Finset V)} {n : ℕ}

omit [Fintype V] in
theorem Few.missing_lower (h : Few es U (fun E => Disjoint E L) n)
    (hl : L ⊆ U) (hh : ∀ D, Component es D L → ¬ Disjoint D J) :
    Few es U (fun E => Disjoint E J) n := by
  apply h.of_imp
  intro E he hd
  by_contra h'
  obtain ⟨D,hD,hh'⟩ := he.contains hl h'
  exact hh D hD (hd.mono_left hh')

theorem Selected.keep (h : Selected es ds A J s) (hA : Component (joins es ds J C) A R)
    (hj : J ⊆ U) (hu : U ⊆ J ∪ R) (hd : Disjoint J R)
    (hf : Few es U (fun E => Disjoint E J) n) :
    ∃ B, Retained es ds A U B ∧ (components es B).card ≤ n + selectionBudget := by
  classical
  let t := (components es U).filter (fun E => Disjoint E J ∨ ¬ Disjoint E (s.biUnion id))
  have ht : t ⊆ components es U := filter_subset _ _
  have hs : s.biUnion id ⊆ U := (selection_subset h.subset).trans hj
  have hn : (components es (s.biUnion id)).card ≤ selectionBudget := by
    rw [selection_eq h.subset]
    exact h.bound
  have hc : t.card ≤ n + selectionBudget :=
    Few.filter.mp (hf.combine (Few.touching hn hs) (fun _ _ h => h))
  let B := t.biUnion id
  have he (E) (hE : Component es E U) (hh : ¬ Disjoint E A ∨ Links es E A) :
      E ⊆ B := by
    have hh' : Disjoint E J ∨ ¬ Disjoint E (s.biUnion id) :=
      or_iff_not_imp_left.mpr fun h' => h.old hA hu hd hE h' hh
    exact subset_biUnion_of_mem id (show E ∈ t from mem_filter.mpr
      ⟨mem_components.mpr hE,hh'⟩)
  refine ⟨B,⟨selection_subset ht,?_,?_⟩,by rwa [selection_eq ht]⟩
  · rintro ⟨e,he',hh|hh⟩
    · obtain ⟨hx,hx'⟩ := mem_sdiff.mp hh.2
      obtain ⟨E,hE,hxE⟩ := Component.covers es hx
      exact hx' (he E hE (.inr ⟨e,he',.inr ⟨hxE,hh.1⟩⟩) hxE)
    · obtain ⟨hx,hx'⟩ := mem_sdiff.mp hh.2
      obtain ⟨E,hE,hxE⟩ := Component.covers es hx
      exact hx' (he E hE (.inr ⟨e,he',.inl ⟨hxE,hh.1⟩⟩) hxE)
  · intro D hD ha hu' hn
    by_cases hJ : Disjoint D J
    · obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hu'
      obtain ⟨E,hE,hxE⟩ := Component.covers es hx'
      have hxR := (mem_union.mp (hu hx')).resolve_left (disjoint_left.mp hJ hx)
      have hxA := hA.reached hD hJ ha (mem_inter.mpr ⟨hx,hxR⟩)
      exact disjoint_left.mp hn hx (he E hE (.inl (not_disjoint_iff.mpr ⟨x,hxE,hxA⟩)) hxE)
    · obtain ⟨F,hF,hF'⟩ := h.facial D hD ha hJ
      obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hF'
      have hxs : x ∈ s.biUnion id := mem_biUnion.mpr ⟨F,hF,hx'⟩
      obtain ⟨E,hE,hxE⟩ := Component.covers es (hs hxs)
      have het : E ∈ t := mem_filter.mpr ⟨mem_components.mpr hE,
        .inr (not_disjoint_iff.mpr ⟨x,hxE,hxs⟩)⟩
      exact disjoint_left.mp hn hx (mem_biUnion.mpr ⟨E,het,hxE⟩)

omit [Fintype V] in
theorem Retained.restrict (h : Retained es ds A U B) (hi : I ⊆ A) :
    Retained es ds I U B :=
  ⟨h.subset,fun he => h.neighbors (he.mono hi Subset.rfl),
    fun _ hd he => h.sees hd (fun h => he (h.mono_right hi))⟩

end Planar.Sweep
end

-- Planar.SweepRimRetained
section
/-!
# The retained old shore at any child crossing

The drawing I only has to be connected by joins missing the preceding
center or the fixed exterior. Even a single ordinary connected group
satisfies this condition. The enlarged drawing is chosen as the entire
component in the graph of those joins.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D Q : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V} {ds : Charges V}
  {J S O X G A I U : Finset V} {n : ℕ}

theorem Transition.retained (h : Transition es ds J S O X G)
    (R : RimDrawing es ds Q)
    (hm : RotationMap es σ τ v) (hc : Connects es) (hf : Facial es ds (σ * τ) v)
    (hj : J ⊆ U) (hu : U ⊆ (X ∪ O)ᶜ)
    (he : Few es U (fun E => Disjoint E J) n)
    (hi : I ⊆ S \ X) (hsp : Spans (joins es ds J (X ∪ O)) I) (hn : I.Nonempty) :
    ∃ B, Retained es ds I U B ∧ (components es B).card ≤ n + selectionBudget := by
  obtain ⟨A,hA,hIA⟩ := hsp.component hn hi
  obtain ⟨s,hs⟩ := h.select R hm hc hf hA.subset hA.connected hA.nonempty
  rw [h.inside] at hu
  obtain ⟨B,hB,hh⟩ := hs.keep hA hj hu (h.js.mono_right sdiff_subset) he
  exact ⟨B,hB.restrict hIA,hh⟩

end Planar.Sweep
end

-- Planar.SweepCenterBound
section
/-!
# A uniform component bound for the interior of a crossing

The components of the proper initialSegment outside its start are counted
in three groups. A component sharing a joining face with another
is charged to a branch occurrence on one of two binary cuts. A
component with no such face is a whole joined class. For these use
the three-part count, except when there is no exit to the start.
This avoids any dependence on the total number of components on
the old side of the crossing.
-/

namespace Planar.Sweep

open Finset Demand Rotation Equiv Interface

variable {V D Q : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V} {ds : Charges V}
  {I A B U O H G T : Finset V} {n a b : ℕ}

def centerBudget (a b n : ℕ) := 4 * (a + b) + 4 * (a + b + n) + (n + (a * (2 * b) + 3))

theorem Contacts.center_count (h : Contacts es ds U H G)
    (R : RimDrawing es ds Q)
    (hm : RotationMap es σ τ v) (hd : Facial es ds (σ * τ) v) (hc : Connects es)
    (hg : Disjoint H G) (hg' : Spans es G) (hu : U ⊆ H)
    (ha : Retained es ds (H \ U) U A)
    (hb : Retained es ds (H \ U) (H ∪ G)ᶜ B)
    (ha' : (components es A).card ≤ a) (hb' : (components es B).card ≤ b)
    (hf : Few es (H \ U) (fun C => ¬ Links es C U) n) :
    (components es (H \ U)).card ≤ centerBudget a b n := by
  by_cases hn : (H \ U).Nonempty
  swap
  · exact Few.all.mp (Few.zero (fun _ hd _ => hn (hd.nonempty.mono hd.subset)))
  have : Nonempty V := ⟨hn.choose⟩
  have he : G ∪ (H ∪ G)ᶜ = Hᶜ := by
    ext x
    by_cases h : x ∈ H
    · simp [h,disjoint_left.mp hg h]
    · by_cases h' : x ∈ G <;> simp [h,h']
  have ho : Retained es ds (H \ U) Hᶜ (G ∪ B) := by
    have hh := hb.left G
    rwa [he] at hh
  have h₁ : U ⊆ ((H \ U) ∪ (G ∪ B))ᶜ := by
    intro x hx
    apply mem_compl.mpr
    intro hh
    rcases mem_union.mp hh with h|h
    · exact (mem_sdiff.mp h).2 hx
    · exact mem_compl.mp (ho.subset h) (hu hx)
  have h₂ : Hᶜ ⊆ ((H \ U) ∪ A)ᶜ := compl_subset_compl.mpr
    (union_subset sdiff_subset (ha.subset.trans hu))
  have h₃ : Few es (H \ U) (fun C => ¬ Links es C (G ∪ B)) 0 :=
    Few.zero (fun _ hd h' => h' (ho.link hd.subset (h.exit hd)))
  have h₄ : (components es (G ∪ B)).card ≤ b + 1 := by
    have := component_count_union es G B
    have := connected_count hg'
    omega
  have hleft := (ha.shared hm hd hc hn h₁ h₃).mono (show
    4 * ((components es A).card + (components es (G ∪ B)).card + 0 - 1) ≤
      4 * (a + b) by omega)
  have hright := (ho.shared hm hd hc hn h₂ (ha.exceptions hf)).mono (show
    4 * ((components es (G ∪ B)).card + (components es A).card + n - 1) ≤
      4 * (a + b + n) by omega)
  let single := fun C => ¬ Shares es ds (H \ U) U C ∧ ¬ Shares es ds (H \ U) Hᶜ C
  have hj : Few es (H \ U) (fun C => single C ∧ Links es C U) (a * (2 * b) + 3) := by
    intro t ht
    apply (h.retained_classes R hg hg' hu ha hb).mono
      (Nat.add_le_add_right (Nat.mul_le_mul ha' (Nat.mul_le_mul_left 2 hb')) 3)
    intro C hC
    obtain ⟨hc,⟨hs,hs'⟩,hl⟩ := ht C hC
    have hp : H \ U ∪ U ∪ Hᶜ = univ := by rw [sdiff_union_of_subset hu,union_compl]
    exact ⟨hc.unshared hp hs hs',hl⟩
  have hs : Few es (H \ U) single (n + (a * (2 * b) + 3)) := by
    apply hf.combine hj
    intro C _ hh
    by_cases hl : Links es C U
    · exact .inr ⟨hh,hl⟩
    · exact .inl hl
  have hm' := hleft.combine hright (r := fun C => ¬ single C)
    (fun _ _ h => or_iff_not_imp_left.mpr fun h' => Classical.byContradiction
      (fun h'' => h ⟨h',h''⟩))
  exact Few.all.mp (hm'.combine hs (fun _ _ _ => or_iff_not_imp_left.mpr not_not.mp))

end Planar.Sweep
end

-- Planar.SweepSpan
section
/-!
# Unoriented crossing intervals

A crossing is determined by its two distinct gaps. Both must be
strictly cheaper than every gap strictly between them. The definition
does not depend on which end will be read first.
-/

namespace Planar.Sweep.Model

open Finset

variable {α J : Type*} [DecidableEq α] [LinearOrder J]
  {M : Model α J} {X Y S T A B C W U V L N : Finset α}
  {p q r a b c : List (Step α)}

structure Span (M : Model α J) (S T : Finset α) (p : List (Step α)) (X Y : Finset α) : Prop where
  left : M.Gap S T p X
  right : M.Gap S T p Y
  proper : X ⊂ Y
  interior : ∀ ⦃W⦄, M.Gap S T p W → X ⊂ W → W ⊂ Y →
    M.price X < M.price W ∧ M.price Y < M.price W

noncomputable def spans (M : Model α J) (S T : Finset α) (p : List (Step α)) :
    Finset (Step α) := by
  classical
  exact ((Icc S T) ×ˢ (Icc S T)).filter fun e => M.Span S T p e.1 e.2

@[simp] theorem mem_spans : (X,Y) ∈ M.spans S T p ↔ M.Span S T p X Y := by
  classical
  unfold spans
  rw [mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_product.mpr ⟨mem_Icc.mpr h.left.subsets,
    mem_Icc.mpr h.right.subsets⟩,h⟩⟩

theorem Span.prepend (h : M.Span S T p X Y) (hq : M.Passage L S q)
    (hp : M.Passage S T p) : M.Span L T (q ++ p) X Y := by
  refine ⟨h.left.prepend hq,h.right.prepend hq,h.proper,?_⟩
  intro W hw hx hy
  exact h.interior (hw.after hq hp (h.left.subsets.1.trans hx.1)) hx hy

theorem Span.append (h : M.Span S T p X Y) (hp : M.Passage S T p)
    (hq : M.Passage T N q) : M.Span S N (p ++ q) X Y := by
  refine ⟨h.left.append hq,h.right.append hq,h.proper,?_⟩
  intro W hw hx hy
  exact h.interior (hw.before hp hq (hy.1.trans h.right.subsets.2)) hx hy

theorem Span.before (h : M.Span S T (p ++ q) X Y) (hp : M.Passage S U p)
    (hq : M.Passage U T q) (hy : Y ⊆ U) : M.Span S U p X Y :=
  ⟨h.left.before hp hq (h.proper.1.trans hy),h.right.before hp hq hy,h.proper,
    fun _ hw hx hy => h.interior (hw.append hq) hx hy⟩

theorem Span.after (h : M.Span S T (p ++ q) X Y) (hp : M.Passage S U p)
    (hq : M.Passage U T q) (hx : U ⊆ X) : M.Span U T q X Y :=
  ⟨h.left.after hp hq hx,h.right.after hp hq (hx.trans h.proper.1),h.proper,
    fun _ hw hx hy => h.interior (hw.prepend hp) hx hy⟩

theorem Span.cheaper_end (h : M.Span S T p S T) (hp : M.Passage S T p)
    (hlt : M.price T < M.price S) : M.Departure S T p := by
  refine ⟨hp,hlt,?_⟩
  intro e he
  obtain ⟨hx,hxy,hy,_⟩ := hp.mem he
  by_cases hh : e.1 ⊆ S
  · rw [Subset.antisymm hx hh]
  · exact (h.interior (hp.lower_gap he) ⟨hx,hh⟩
      (Finset.ssubset_of_ssubset_of_subset hxy hy)).1.le

theorem Departure.span (hd : M.Departure S T p) (hs : M.Separates S T) :
    M.Span S T p S T := by
  have hh : S ⊂ T := ⟨hd.passage.subset,fun h =>
    hd.saving.ne (congrArg _ (Subset.antisymm h hd.passage.subset))⟩
  refine ⟨hd.passage.start,hd.passage.finish,hh,?_⟩
  intro W hw hx hy
  have h := hd.interior_lt hs hw hx hy
  exact ⟨h,hd.saving.trans h⟩

variable [Fintype α]

theorem Span.reverse (h : M.Span S T p X Y) :
    M.reverse.Span Tᶜ Sᶜ (revPass p) Yᶜ Xᶜ := by
  refine ⟨h.right.reverse,h.left.reverse,
    ⟨compl_subset_compl.mpr h.proper.1,fun hh => h.proper.2 (compl_subset_compl.mp hh)⟩,?_⟩
  intro W hw hx hy
  have hh := hw.reverse
  rw [reverse_reverse,compl_compl,compl_compl,revPass_revPass] at hh
  have hx' : X ⊂ Wᶜ := by
    have := compl_subset_compl.mpr hy.1
    rw [compl_compl] at this
    exact ⟨this,fun hn => hy.2 (by simpa only [compl_compl] using compl_subset_compl.mpr hn)⟩
  have hy' : Wᶜ ⊂ Y := by
    have := compl_subset_compl.mpr hx.1
    rw [compl_compl] at this
    exact ⟨this,fun hn => hx.2 (by simpa only [compl_compl] using compl_subset_compl.mpr hn)⟩
  rw [reverse_price,reverse_price]
  exact (h.interior hh hx' hy').symm

theorem Crossing.span (hc : M.Crossing S T p) (hs : M.Separates S T) :
    M.Span S T p S T := by
  rcases hc with h | h
  · exact h.span hs
  · simpa only [reverse_reverse,compl_compl,revPass_revPass] using (h.span hs.reverse).reverse

theorem Span.crossing (h : M.Span S T p S T) (hp : M.Passage S T p) (hs : M.Separates S T) :
    M.Crossing S T p := by
  rcases lt_or_gt_of_ne (hs Subset.rfl h.proper Subset.rfl) with hh | hh
  · exact .inr (h.reverse.cheaper_end hp.reverse (by simpa only [reverse_price] using hh))
  · exact .inl (h.cheaper_end hp hh)

/-- The factor form of a span and its orientations. -/
theorem span_iff_crossing (hs : M.Separates S T) :
    M.Span S T p X Y ↔ ∃ a b c, p = a ++ b ++ c ∧ M.Passage S X a ∧
      M.Crossing X Y b ∧ M.Passage Y T c := by
  constructor
  · intro h
    obtain ⟨a,b,c,rfl,ha,hb,hc⟩ := h.left.subpassage h.right h.proper.1
    have hh := (h.before (ha.append hb) hc Subset.rfl).after ha hb Subset.rfl
    exact ⟨a,b,c,rfl,ha,hh.crossing hb (hs.restrict ha.subset hc.subset),hc⟩
  · rintro ⟨a,b,c,rfl,ha,hb,hc⟩
    have hp := hb.passage
    exact ((hb.span (hs.restrict ha.subset hc.subset)).prepend ha hp).append (ha.append hp) hc

end Planar.Sweep.Model
end

-- Planar.SweepReady
section
/-!
# Branch initialization and component invariants

The original fixed sites always lie on one fixed shore. At a new
branch they are on the fixed future shore. The start remains below
the new cap, so the pressure test at that start excludes an allowed
component of the exterior whenever any variable sites remain.
-/

namespace Planar.Sweep

open Finset Demand

variable {α R J : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c : ℤ} {l : List α} {s : Bool}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {β : Refined} {K n : ℕ} {k : Signed}
  {fs : List (Finset α)} {e : Step α}

theorem Model.Crossing.positive [LinearOrder R] [LinearOrder J]
    {M : Model α J} {F : Model α R} {π : J → R}
    (h : M.Crossing S T q) (he : M.Peak q e) (hne : 2 ≤ q.length)
    (href : M.Refines F π) (hs : F.Separates S T)
    (hcov : ∀ ⦃U V⦄, U ⊆ V → F.price U ≤ F.step U V) :
    F.price S < π (M.key e) := by
  obtain ⟨W,hw,hsw,hwt⟩ := h.passage.interior hne
  have hh := ((h.span (href.separates hs)).interior hw hsw hwt).1
  have hl := lt_of_le_of_ne (href.le hh.le) (hs Subset.rfl hsw hwt.1)
  exact hl.trans_le (he.gap_le h.passage href hw
    (fun h => hwt.2 (subset_of_eq h.symm)) hcov)

theorem subset_exterior (h : N \ L ⊆ Pᶜ) : P ⊆ (N \ L)ᶜ :=
  fun _ ha => mem_compl.mpr (fun hh => mem_compl.mp (h hh) ha)

theorem old_exterior (L N : Finset α) : L ⊆ (N \ L)ᶜ :=
  fun _ ha => mem_compl.mpr (fun hh => (mem_sdiff.mp hh).2 ha)

theorem future_exterior (L N : Finset α) : Nᶜ ⊆ (N \ L)ᶜ :=
  compl_subset_compl.mpr sdiff_subset

theorem exterior_subset (hl : L ⊆ X) (hn : Oᶜ ⊆ N) : (N \ L)ᶜ ⊆ X ∪ O := by
  intro a ha
  by_cases ho : a ∈ O
  · exact mem_union_right _ ho
  · have hh : a ∈ L := by
      by_contra hh
      exact mem_compl.mp ha (mem_sdiff.mpr ⟨hn (mem_compl.mpr ho),hh⟩)
    exact mem_union_left _ (hl hh)

structure Ready (es : Edges α) (ds : Charges α) (masks : Finset α → Prop) (c : ℤ)
    (fs : List (Finset α)) (K : ℕ) (P L N : Finset α) (β : Refined) : Prop where
  branch : (marked es ds masks c Pᶜ).Branch es fs K Pᶜ L N β
  cheap : (marked es ds masks c Pᶜ).price L < β
  pin : P ⊆ L ∨ P ⊆ Nᶜ
  fixed_cost : cutSize es Nᶜ ≤ 4 * ((K : ℤ) + 1)
  future : Future es ds masks c Pᶜ L N

theorem ready_root (h : RimBound es fs) (K : ℕ) (masks : Finset α → Prop) (c : ℤ)
    (hd : ∀ F ∈ fs, Spans es F)
    (h₀ : cost (weighted es fs (weight K fs.length)) P P <
      threshold (weight K fs.length) ((K : ℤ) + 1))
    (ht : ∀ ⦃D⦄, Component es D Pᶜ →
      ¬ Direct (weighted es fs (weight K fs.length)) masks c D) :
    Ready es (weighted es fs (weight K fs.length)) masks c fs K P P univ
      (cap (threshold (weight K fs.length) ((K : ℤ) + 1))) :=
  ⟨marked_branch_root h K masks c h₀,(refined_step_lt ..).mpr h₀,
    .inl Subset.rfl,by rw [compl_univ,cutSize_empty]; omega,Future.root (weighted_spans hd _) ht⟩

theorem Ready.blocked (h : Ready es ds masks c fs K P L N β)
    (m : Marking es ds masks c l) (hlt : L ⊂ N)
    (hd : Component es D (N \ L)ᶜ) : ¬ Permitted es ds masks c Pᶜ D :=
  m.rebase_blocked h.branch.uniform.stable
    ⟨.refl _,Subset.rfl,Subset.rfl,fun _ ha hb => (congrArg _ (Subset.antisymm ha hb)).le⟩
    hlt h.cheap hd

theorem Ready.fixed_count (h : Ready es ds masks c fs K P L N β)
    (hf : SmallFree es ds masks c K) (hp : Spans es P) :
    (components es Nᶜ).card ≤ 5 := by
  exact h.future.count_fixed hf hp h.pin h.branch.subset h.fixed_cost

end Planar.Sweep
end

-- Planar.SweepBandCost
section
/-!
# The cost of the new fixed future

The whole auxiliary interval ends at the complement of the anchor
together with the opposite shore. That endpoint need not be reached
under the auxiliary cap. Its raw price is instead bounded in the parent
as a difference of two parent positions.
-/

namespace Planar.Sweep.Model

open Finset Demand

variable {α R J : Type*} [DecidableEq α] [Fintype α]
  [LinearOrder R] [AddCommGroup R] [LinearOrder J] [AddCommGroup J]
  [IsOrderedAddMonoid J]
  {F : Model α R} {M : Model α J} {π : J → R} {β : R} {k : J}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {e : Step α}
  {es : Edges α} {fs : List (Finset α)} {K : ℕ}

theorem Parent.band_cost (h : F.Parent M π es fs K A L N S O β (p ++ r))
    (ha : M.Anchor L S U Z X k p) (hr : M.Passage S N r)
    (hl : M.Laws) (hs : M.Separates L N) (href : M.Refines F π)
    (hsym : F.StepSymmetric) (hun : U ⊆ N)
    (hd : Disjoint S O) (hk : π k < β) :
    cutSize es (child O X)ᶜ ≤ 4 * ((K : ℤ) + 1) ∧
    cost (faces fs) (child O X)ᶜ (child O X)ᶜ ≤ 2 * (K : ℤ) := by
  have hso : S ⊆ Oᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp hd h)
  have h₁ := href.below ha.reaches hk
  have h₂ : F.Reaches (· < β) S Oᶜ := by
    rcases h with ⟨_,hb⟩ | ⟨_,hb⟩
    · exact hb.reaches href hso
    · simpa only [compl_compl] using hsym.reaches
        (hb.reaches (href.symmetric_reverse hsym) (compl_subset_compl.mpr hso))
  have hi : (F.Uniform es fs K L N β ∧ F.Fits L N β X Oᶜ) ∨
      (F.Uniform es fs K Nᶜ Lᶜ β ∧ F.Fits Nᶜ Lᶜ β Oᶜᶜ Xᶜ) :=
    h.imp (fun h => ⟨h.1.uniform,ha.band_forward hr h.2 hl hs href⟩)
      (fun h => ⟨h.1.uniform,ha.band_reverse hr h.2 hl hs href hsym hun hk⟩)
  have hxo := h₁.trans h₂
  rw [cutSize_compl,cost_reverse,child_as_diff]
  constructor
  · exact (Physical.band (D := raw (ordinary es 1))
      (hi.imp (fun h => ⟨h.1.edges,h.2⟩) (fun h => ⟨h.1.edges,h.2⟩))
      hsym (.refl _) (.refl _) (.refl _) hxo (.refl _)).2
  · exact (Physical.band (D := raw (faces fs))
      (hi.imp (fun h => ⟨h.1.stars,h.2⟩) (fun h => ⟨h.1.stars,h.2⟩))
      hsym (.refl _) (.refl _) (.refl _) hxo (.refl _)).2

end Planar.Sweep.Model
end

-- Planar.SweepReadyChild
section
/-!
# Propagating the component bounds at a crossing

The choice of the inside face of the crossing is independent of the
initial direction. In either direction, the parent exterior is the
complement of the same original interval. Its pressure excludes
permitted exterior components at the change.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c : ℤ} {l : List α} {s : Bool}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {β : Refined} {K n : ℕ} {k : Signed}
  {fs : List (Finset α)} {e : Step α}

def Oriented (es : Edges α) (ds : Charges α) (masks : Finset α → Prop) (c : ℤ)
    (fs : List (Finset α)) (K : ℕ) (P : Finset α) (l : List α) (s : Bool)
    (L N S O : Finset α) (β : Refined) (p : List (Step α)) :=
  let M := chronology es ds masks c Pᶜ l s
  (Ready es ds masks c fs K P L N β ∧ M.Band ((· < β) ∘ unsigned) L N S Oᶜ p) ∨
    (Ready es ds masks c fs K P Nᶜ Lᶜ β ∧
      M.reverse.Band ((· < β) ∘ unsigned) Nᶜ Lᶜ Oᶜᶜ Sᶜ (revPass p))

theorem Oriented.parent (h : Oriented es ds masks c fs K P l s L N S O β p) :
    (marked es ds masks c Pᶜ).Parent (chronology es ds masks c Pᶜ l s) unsigned
      es fs K Pᶜ L N S O β p :=
  Or.imp (fun h => ⟨h.1.branch,h.2⟩) (fun h => ⟨h.1.branch,h.2⟩) h

theorem Oriented.blocked (h : Oriented es ds masks c fs K P l s L N S O β p)
    (m : Marking es ds masks c l) (hlt : L ⊂ N)
    (hd : Component es D (N \ L)ᶜ) : ¬ Permitted es ds masks c Pᶜ D := by
  rcases h with ⟨h,_⟩ | ⟨h,_⟩
  · exact h.blocked m hlt hd
  · have hh : Nᶜ ⊂ Lᶜ := ⟨compl_subset_compl.mpr hlt.1,fun h => hlt.2 (compl_subset_compl.mp h)⟩
    exact h.blocked m hh (by rwa [rev_movement])

theorem Oriented.separates (h : Oriented es ds masks c fs K P l s L N S O β p)
    (m : Marking es ds masks c l) (hne : P.Nonempty) :
    (marked es ds masks c Pᶜ).Separates L N := by
  obtain ⟨a,ha⟩ := hne
  have hh : a ∈ L ∨ a ∉ N := or_iff_not_imp_left.mpr
    (fun h' hn => mem_compl.mp (h.parent.free (mem_sdiff.mpr ⟨hn,h'⟩)) ha)
  exact refined_separates _ _ m.connected ⟨a,hh⟩

theorem Oriented.child (h : Oriented es ds masks c fs K P l s L N S O β (p ++ q ++ r))
    (m : Marking es ds masks c l) (hne : P.Nonempty)
    (hp : (chronology es ds masks c Pᶜ l s).Passage L S p)
    (hc : (chronology es ds masks c Pᶜ l s).Crossing S T q)
    (hr : (chronology es ds masks c Pᶜ l s).Passage T N r)
    (he : (chronology es ds masks c Pᶜ l s).Peak q e)
    (hlen : 2 ≤ q.length) (hd : Disjoint S O)
    (hk : (marked es ds masks c Pᶜ).key e < β) :
    let M := chronology es ds masks c Pᶜ l s
    let F := marked es ds masks c Pᶜ
    ∃ Z X, M.Anchor L S e.1 Z X (M.key e) p ∧
      Ready es ds masks c fs K P (Model.child O S) (Model.child O X)
        (F.reset O S (F.key e)) ∧ Model.child O X \ Model.child O S ⊂ N \ L := by
  intro M F
  have hper := Permitted.hereditary es ds masks c Pᶜ
  have hl := make_laws ds es hper l s
  have hf := refined_laws ds es hper
  have hs := h.separates m hne
  have href : M.Refines F unsigned := make_refines ds es _ l s
  have hkeys := make_keys ds es (Permitted es ds masks c Pᶜ) m.listed s L N
  have hsym := refined_symmetric ds es (Permitted es ds masks c Pᶜ)
  have hmv := refined_movementLaw ds es (Permitted es ds masks c Pᶜ)
  have hpar := h.parent
  have hq := hc.passage
  have hstrict : S ⊂ T := ⟨hq.subset,fun hh => hc.nonempty (Subset.antisymm hq.subset hh)⟩
  have hln : L ⊂ N := Finset.ssubset_of_subset_of_ssubset hp.subset
    (Finset.ssubset_of_ssubset_of_subset hstrict hr.subset)
  have heq : unsigned (M.key e) = F.key e := href.step (hq.mem he.mem).2.1.1
  have hk' : unsigned (M.key e) < β := heq.trans_lt hk
  obtain ⟨Z,X,ha,hbr,hss⟩ :=
    hpar.crossing_child hp hc hr he hl hf hs href hkeys hsym hmv hd hk'
  have hprice : F.price S < unsigned (M.key e) :=
    hc.positive he hlen href (hs.restrict hp.subset hr.subset)
      (fun _ _ hxy => (refined_ends ds es _ hxy).1)
  have hx : Xᶜ.Nonempty := by
    obtain ⟨a,ha',ha''⟩ := exists_of_ssubset hstrict
    exact ⟨a,mem_compl.mpr (fun hh => ha'' (ha.subsets.2.1 hh))⟩
  have hpin := subset_exterior hpar.free
  have hsub := exterior_subset ha.subsets.1 hpar.gaps.2.subsets.2
  have hfuture := m.future_child hpar.fixedOpt hpar.gaps.1 hpar.gaps.2 ha hprice hx
    (hne.mono hpin) (old_exterior L N) (future_exterior L N) hsub (fun _ hd => h.blocked m hln hd)
  have hun := (hq.mem he.mem).2.1.1.trans ((hq.mem he.mem).2.2.1.trans hr.subset)
  rw [List.append_assoc] at hpar
  have hcost := (hpar.band_cost ha (hq.append hr) hl (href.separates hs) href hsym
    hun hd hk').1
  rw [← heq]
  refine ⟨Z,X,ha,⟨hbr,?_,.inr ?_,hcost,hfuture⟩,hss⟩
  · rw [hsym.states.reset_eq]
    exact lt_add_of_pos_left _ (sub_pos.mpr hprice)
  · rw [Model.child,compl_compl]
    exact hpin.trans hsub

end Planar.Sweep
end

-- Planar.SweepRough
section
/-!
# Uniform component bounds through a base departure

At a supported rebase of the capped initialSegment, the fixed exterior has at
most four components. On each later capped gap both shores have at
most four components isolated from the exterior. The future has at
most six components in total and the old shore has at most four
missing the rebase. These estimates do not assume any bound for the
number of components of the rebase itself.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c : ℤ} {l : List α} {s : Bool}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {β : Refined} {K n : ℕ} {k : Signed}
  {fs : List (Finset α)} {e : Step α}

structure Rough (es : Edges α) (L N X : Finset α) : Prop where
  exterior : (components es (N \ L)ᶜ).card ≤ 4
  isolated_old : Few es X (Isolated es (N \ L)ᶜ) 4
  isolated_future : Few es Xᶜ (Isolated es (N \ L)ᶜ) 4
  fixed_future : (components es Nᶜ).card ≤ 5
  future : (components es Xᶜ).card ≤ 6
  old : Few es X (fun D => Disjoint D L) 4

theorem Ready.separates (h : Ready es ds masks c fs K P L N β)
    (hc : Connects es) (hn : P.Nonempty) : (marked es ds masks c Pᶜ).Separates L N := by
  obtain ⟨a,ha⟩ := hn
  exact refined_separates _ _ hc ⟨a,h.pin.imp (fun h => h ha) (fun h => mem_compl.mp (h ha))⟩

theorem Ready.rough (h : Ready es ds masks c fs K P L N β)
    (m : Marking es ds masks c l) (hf : SmallFree es ds masks c K)
    (hp : Spans es P) (hn : P.Nonempty)
    (hc : (chronology es ds masks c Pᶜ l s).Capped ((· < β) ∘ unsigned) L N T u v)
    (hj : (chronology es ds masks c Pᶜ l s).Gap L T u S)
    (hm : (marked es ds masks c Pᶜ).MinOn L S S) (hs : S ⊂ N)
    (hx : (chronology es ds masks c Pᶜ l s).Gap L T u X) (hsx : S ⊆ X) :
    Rough es S N X := by
  let F := marked es ds masks c Pᶜ
  let M := chronology es ds masks c Pᶜ l s
  have href : M.Refines F unsigned := make_refines ds es _ l s
  have hl := make_laws ds es (Permitted.hereditary es ds masks c Pᶜ) l s
  have hsep := h.separates m.connected hn
  have hsep' := href.separates hsep
  have hfit := hc.chain.fits hc.rest.passage.subset hl hsep' href hx hx
  have hsup : F.Supported (· < β) L S :=
    ⟨(hc.chain.fits hc.rest.passage.subset hl hsep' href hj hj).1,hm⟩
  have hcheap := hm.le_left.trans_lt h.cheap
  have hcost := (h.branch.uniform.gap hfit).1
  have hcost' : cutSize es Xᶜ ≤ 4 * ((K : ℤ) + 1) := by rwa [cutSize_compl]
  have hfree : N \ S ⊆ Pᶜ :=
    (sdiff_subset_sdiff Subset.rfl hm.lower).trans h.branch.free
  have hpin := subset_exterior hfree
  have hfull := hc.optimum
  have hX := hx.append hc.rest.passage
  have hT := hc.chain.passage.finish.append hc.rest.passage
  have hmin : F.MinOn S T T := (href.minOn (hc.supported hl hsep').2).restrict
    hm.lower hj.subsets.2 Subset.rfl Subset.rfl
  have hfuture := h.future.count m hf hp h.pin hfull hX hcost
  obtain ⟨a,b,he,ha,hb⟩ := hj.append hc.rest.passage
  rw [he] at hfull hX hT
  have ho := hfull.suffix ha hb
  have hX' := hX.after ha hb hsx
  have hh := m.isolated_both ho hX' (old_exterior S N) (future_exterior S N) (hn.mono hpin)
  exact ⟨m.exterior_count hf h.branch.uniform hsup hs hcheap hp h.branch.free,
    hf.isolated hcost hpin hh.1,hf.isolated hcost' hpin hh.2,
    h.fixed_count hf hp,hfuture,
    m.old_count hf ho hX' (hT.after ha hb hj.subsets.2) hx.subsets.2 hmin
      (hsep.restrict hm.lower Subset.rfl) hfree hcost⟩

end Planar.Sweep
end

-- Planar.SweepHistory
section
/-!
# Bounded data at the start of a reference

Only the immediately preceding change is needed for retention. Its
two-root certificate is propagated separately. Neither estimate uses
the old component bound as input to the next center bound.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

def retentionBudget := 4 + selectionBudget
def interiorBudget := centerBudget retentionBudget retentionBudget 3
def startBudget := interiorBudget + 1
def oldBudget := startBudget + 4

variable {V D Q : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {L N P J S O X G A I U : Finset V}

structure History (es : Edges V) (ds : Charges V) (L N : Finset V) : Prop where
  prior : Prior es ds L Nᶜ
  origin : Spans es L ∨ ∃ S O X G, Transition es ds L S O X G ∧ N = (X ∪ O)ᶜ
  count : (components es L).card ≤ startBudget

theorem History.root (ds : Charges V) (h : Spans es P) : History es ds P univ :=
  ⟨Prior.full (h.lift (ordinary_joins ds P ∅)) _,.inl h,
    (connected_count h).trans (Nat.succ_pos _ : 1 ≤ startBudget)⟩

theorem History.child (ht : Transition es ds J S O X G)
    (hp : Prior es ds J (X ∪ O)) (hb : (components es J).card ≤ startBudget) :
    History es ds J (X ∪ O)ᶜ :=
  ⟨by rwa [compl_compl],.inr ⟨S,O,X,G,ht,rfl⟩,hb⟩

theorem History.old (h : History es ds L N) (hl : L ⊆ U)
    (he : Few es U (fun E => Disjoint E L) 4) :
    (components es U).card ≤ oldBudget :=
  Few.all.mp ((Few.touching h.count hl).combine he (fun _ _ _ => (Classical.em _).symm))

theorem History.keep [Fintype D] {σ τ : Perm D} {v : D → V}
    (h : History es ds L N) (R : RimDrawing es ds Q)
    (hm : RotationMap es σ τ v) (hc : Connects es) (hf : Facial es ds (σ * τ) v)
    (hl : L ⊆ U) (hu : U ⊆ N) (he : Few es U (fun E => Disjoint E L) 4)
    (hi : I ⊆ N \ L) (hsp : Spans (joins es ds L Nᶜ) I) (hn : I.Nonempty) :
    ∃ B, Retained es ds I U B ∧ (components es B).card ≤ retentionBudget := by
  rcases h.origin with hs | ⟨S,O,X,G,ht,rfl⟩
  · have hh := he.combine (Few.meeting hs hl) (r := fun _ => True) (fun _ _ _ => Classical.em _)
    exact ⟨U,Retained.all ..,(Few.all.mp hh).trans (by decide : 4 + 1 ≤ retentionBudget)⟩
  · have hI : I ⊆ S \ X := by
      rw [ht.inside] at hi
      intro x hx
      obtain ⟨hy,hn⟩ := mem_sdiff.mp (hi hx)
      exact (mem_union.mp hy).resolve_left hn
    rw [compl_compl] at hsp
    exact ht.retained R hm hc hf hl hu he hI hsp hn

theorem Transition.history (ht : Transition es ds J S O X G)
    (hb : (components es J).card ≤ startBudget) : History es ds J (X ∪ O)ᶜ := by
  apply History.child ht _ hb
  rcases ht.joined with ⟨_,hj⟩ | ⟨_,H,hJ,hO,hc⟩
  · exact Prior.full hj _
  have hh : Disjoint H G := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp (show _ ∈ Hᶜ by rw [hO]; exact ht.held h') h
  rw [← hJ]
  apply Prior.held hc ht.connected hh (ht.held.trans subset_union_right)
    _ sdiff_subset disjoint_sdiff_self_right ht.rest
  rw [compl_union,hO]
  exact fun _ hx => mem_sdiff.mpr ⟨mem_union_right _ (mem_inter.mp hx).1,
    mem_compl.mp (mem_inter.mp hx).2⟩

end Planar.Sweep
end

-- Planar.SweepHistoryShores
section
/-!
# Retaining terminals in either orientation

At two ordered gaps of a capped initialSegment, only the old shore can have
many components. The same relation also applies to the two shores
left after discarding all the moving sites between those gaps.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D Q : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {L N P J S O X G A I U T Y H Z : Finset V}

def Earlier (es : Edges V) (ds : Charges V) (U T : Finset V) :=
  ∃ L N, History es ds L N ∧ L ⊆ U ∧ Nᶜ ⊆ T ∧ Disjoint U T ∧
    Few es U (fun E => Disjoint E L) 4 ∧ (components es T).card ≤ 6

def Shores (es : Edges V) (ds : Charges V) (U T : Finset V) :=
  Earlier es ds U T ∨ Earlier es ds T U

theorem Earlier.bounds (h : Earlier es ds U T) :
    (components es U).card ≤ oldBudget ∧ (components es T).card ≤ 6 := by
  obtain ⟨_,_,hh,hl,_,_,he,hf⟩ := h
  exact ⟨hh.old hl he,hf⟩

theorem Earlier.roots (h : Earlier es ds U T) (hu : U ⊆ Z) (ht : T ⊆ Z) :
    ∃ B C W A F, Rooted es ds U B C W A F Z := by
  obtain ⟨_,_,hh,hl,hn,hd,he,_⟩ := h
  exact hh.prior.rooted hl hu (hn.trans ht) (hd.mono_right hn) he

theorem Shores.swap (h : Shores es ds U T) : Shores es ds T U := Or.symm h

theorem Shores.bounds (h : Shores es ds U T) :
    (components es U).card ≤ oldBudget ∧ (components es T).card ≤ oldBudget := by
  have hh : 6 ≤ oldBudget := by decide
  rcases h with h | h
  · exact ⟨h.bounds.1,h.bounds.2.trans hh⟩
  · exact ⟨h.bounds.2.trans hh,h.bounds.1⟩

variable [Fintype D] {σ τ : Perm D} {v : D → V}

theorem Earlier.keep (h : Earlier es ds U T) (R : RimDrawing es ds Q)
    (hm : RotationMap es σ τ v) (hc : Connects es) (hf : Facial es ds (σ * τ) v)
    (hu : Disjoint I U) (ht : Disjoint I T)
    (hsp : Spans (joins es ds U T) I) (hn : I.Nonempty) :
    ∃ B, Retained es ds I U B ∧ (components es B).card ≤ retentionBudget := by
  obtain ⟨L,N,hh,hl,hf',hd,he,_⟩ := h
  have hsub {W : Finset V} (hw : Disjoint W T) : W ⊆ N := by
    intro x hx
    by_contra hn
    exact disjoint_left.mp hw hx (hf' (mem_compl.mpr hn))
  exact hh.keep R hm hc hf hl (hsub hd) he (subset_sdiff.mpr ⟨hsub ht,hu.mono_right hl⟩)
    (hsp.lift (joins_mono hl hf')) hn

theorem Shores.keep (h : Shores es ds U T) (R : RimDrawing es ds Q)
    (hm : RotationMap es σ τ v) (hc : Connects es) (hf : Facial es ds (σ * τ) v)
    (hu : Disjoint I U) (ht : Disjoint I T)
    (hsp : Spans (joins es ds U T) I) (hn : I.Nonempty) :
    ∃ B, Retained es ds I U B ∧ (components es B).card ≤ retentionBudget := by
  rcases h with h|h
  · exact h.keep R hm hc hf hu ht hsp hn
  · exact ⟨U,Retained.all ..,h.bounds.2.trans (by decide : 6 ≤ retentionBudget)⟩

end Planar.Sweep
end

-- Planar.SweepCappedContacts
section
/-!
# Central classes in a capped reference

A last group of an oriented crossing is also a movement of the original
capped initialSegment. This is the only information needed from its original
direction. A refinement can therefore describe either orientation
without changing the original marked permission.
-/

namespace Planar.Sweep

open Finset Demand

variable {α J : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c Λ : ℤ} {l : List α} {s : Bool}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {p q r u v : List (Step α)} {β : Refined} {K n : ℕ} {k : Signed}
  {fs : List (Finset α)} {e : Step α} {w : α → ℕ}

theorem Model.Passage.free {M : Model α J} (hp : M.Passage U Y p)
    (h : ∀ B, M.permit B → B ⊆ A) : Y \ U ⊆ A := by
  induction hp with
  | nil => simp
  | @cons S X T q hxy hp hq ih =>
    rw [← sdiff_union_sdiff_cancel hq.subset hxy.1]
    exact union_subset ih (h _ hp)

variable [Fintype α]

theorem Ready.group (h : Ready es ds masks c fs K P L N β)
    (m : Marking es ds masks c l) (hn : P.Nonempty)
    (hc : (chronology es ds masks c Pᶜ l s).Capped ((· < β) ∘ unsigned) L N T u v)
    (hm : HasMove u B) : MinimalGroup es ds masks c Pᶜ B := by
  obtain ⟨e,he,rfl⟩ := hm
  exact h.branch.uniform.marked_minimal m.connected m.listed m.charges hn h.branch.free hc he

variable [LinearOrder J] [AddCommGroup J] [IsOrderedAddMonoid J]
  {M : Model α J} {π : J → Refined}

theorem Ready.contacts (h : Ready es ds masks c fs K P L N β)
    (m : Marking es ds masks c l) (hn : P.Nonempty)
    (hc : (chronology es ds masks c Pᶜ l s).Capped ((· < β) ∘ unsigned) L N T u v)
    (ho : OrderRule es ds c Λ) (hp : Priority es ds)
    (ha : Attachment es ds masks c Λ) (hsmall : SmallDirect es ds masks c Λ w)
    (hl : M.Laws) (href : M.Refines (marked es ds masks c Pᶜ) π)
    (hd : M.Departure U Y (q ++ [(H,Y)])) (hopt : M.FixedOpt U Y (q ++ [(H,Y)]))
    (hmove : HasMove u (Y \ H)) :
    Contacts es ds U H (Y \ H) := by
  have hfree := (href.passage.mp hd.passage).free
    (A := Pᶜ) (fun _ hp => Permitted.free hp)
  obtain ⟨a,ha'⟩ := hn
  have hpin : a ∈ U ∨ a ∉ Y := or_iff_not_imp_left.mpr
    (fun h hn => mem_compl.mp (hfree (mem_sdiff.mpr ⟨hn,h⟩)) ha')
  have hs := refined_separates ds (Permitted es ds masks c Pᶜ) m.connected ⟨a,hpin⟩
  have he : (H,Y) ∈ q ++ [(H,Y)] := List.mem_append_right _ (List.mem_cons_self ..)
  have hhy : H ⊆ Y := (hd.passage.mem he).2.1.1
  have hu := href.minOn (hd.min_before hopt hl (href.separates hs) he)
  have hy := href.minOn (hd.min_end hopt hl (href.separates hs))
  have hg := h.group m ⟨a,ha'⟩ hc hmove
  exact hg.contacts m.connected m.charges ho hp ha hsmall hu
    (hs.restrict Subset.rfl hhy) (by rwa [union_sdiff_of_subset hhy])
    (disjoint_left.mpr fun _ hh h' => (mem_sdiff.mp h').2 hh)
    ((sdiff_subset_sdiff hhy Subset.rfl).trans hfree)

end Planar.Sweep
end

-- Planar.SweepCenterExceptions
section
/-!
# At most three center components can lack an old exit

Suppose a component D of H outside U has no edge to U. It is a whole
component of H. Erasure of a permitted D would leave no edge from the
last group to H outside D. The final minimum forbids this, since the
component containing D would miss U.
-/

namespace Planar.Sweep

open Finset Demand

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {U H Y D A : Finset V} {p : List (Step V)} {K : ℕ}

omit [Fintype V] in
theorem Component.group_exit {perm : Finset V → Prop} (h : Component es D H)
    (hu : U ⊆ H) (hy : H ⊆ Y) (hd : Disjoint D U)
    (hc : ∀ d ∈ ds, Spans es d.1) (hm : (refined ds es perm).MinOn U Y Y)
    (hs : (refined ds es perm).Separates U Y) :
    Links es (Y \ H) (H \ D) := by
  by_contra hn
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨C,hC,hx'⟩ := Component.covers es (hy (h.subset hx))
  obtain ⟨y,hy',hy''⟩ := not_disjoint_iff.mp (hC.meets_lower hc hm hs)
  let W := D ∪ (Y \ H)
  have he : ¬ Links es W (Y \ W) := by
    intro he
    have hh : Y \ W ⊆ H \ D := by
      intro z hz
      obtain ⟨hz',hn'⟩ := mem_sdiff.mp hz
      have hh : z ∉ Y \ H := fun h => hn' (mem_union_right _ h)
      have hd' : z ∉ D := fun h => hn' (mem_union_left _ h)
      exact mem_sdiff.mpr ⟨Classical.byContradiction
        (fun h => hh (mem_sdiff.mpr ⟨hz',h⟩)),hd'⟩
    exact (he.mono Subset.rfl hh).symm.union_right.elim
      (fun h' => h.closed h'.symm) (fun h' => hn h'.symm)
  exact (mem_union.mp (hC.connected.trapped hC.subset he ⟨x,hx',mem_union_left _ hx⟩ hy')).elim
    (fun h => disjoint_left.mp hd h hy'') (fun h => (mem_sdiff.mp h).2 (hu hy''))

theorem Marking.center_exceptions (m : Marking es ds masks c l)
    (ho : (chronology es ds masks c A l s).FixedOpt U Y p)
    (he : (H,Y) ∈ p) (hm : (marked es ds masks c A).MinOn U Y Y)
    (hs : (marked es ds masks c A).Separates U Y)
    (hf : SmallFree es ds masks c K) (hcost : cutSize es H ≤ 4 * ((K : ℤ) + 1)) :
    Few es (H \ U) (fun C => ¬ Links es C U) 3 := by
  have hh := ho.passage.mem he
  have hfree := (make_refines ds es _ l s).passage.mp ho.passage
  intro t ht
  apply hf (A := A) hcost
  intro D hD
  obtain ⟨hd,hn⟩ := ht D hD
  have h := hd.extend hn
  have hs' := hd.subset.trans (sdiff_subset_sdiff hh.2.1.1 Subset.rfl)
  have ha : Y \ U ⊆ A := hfree.free (fun _ hp => Permitted.free hp)
  refine ⟨h,hs'.trans ha,?_⟩
  intro hp
  exact marked_erasure ho he m.connected m.listed m.charges m.filling h hs' hp
    (h.group_exit hh.1 hh.2.1.1 (subset_sdiff.mp hd.subset).2 m.charges hm hs)

end Planar.Sweep
end

-- Planar.SweepHistoryCenter
section
/-!
# Uniform terminal and center estimates for a crossing

The same bound applies at every depth, including references in which
the old side of a crossing is the future of the full reference.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D Q : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {U H G : Finset V}

structure CentralCut (es : Edges V) (ds : Charges V) (U H G : Finset V) : Prop where
  start : U ⊆ H
  disjoint : Disjoint H G
  group : Spans es G
  nonempty : G.Nonempty
  contacts : Contacts es ds U H G
  shores : Shores es ds U (H ∪ G)ᶜ
  count : (components es (H \ U)).card ≤ interiorBudget
  toward : ∀ ⦃D⦄, Component es D ((H \ U) ∪ G) → Links es D U

theorem CentralCut.full (h : CentralCut es ds U H G) :
    (components es ((H \ U) ∪ G)).card ≤ startBudget :=
  (component_count_union es _ _).trans (Nat.add_le_add h.count (connected_count h.group))

theorem CentralCut.held (h : CentralCut es ds U H G) :
    (components es (H \ U)).card ≤ startBudget :=
  h.count.trans (Nat.le_succ _)

theorem CentralCut.joined (h : CentralCut es ds U H G) :
    Spans (joins es ds U (H ∪ G)ᶜ) ((H \ U) ∪ G) :=
  h.contacts.joined h.nonempty h.group h.disjoint

theorem Contacts.uniform [Fintype D] {σ τ : Perm D} {v : D → V}
    (h : Contacts es ds U H G) (R : RimDrawing es ds Q)
    (hm : RotationMap es σ τ v) (hc : Connects es) (hf : Facial es ds (σ * τ) v)
    (hu : U ⊆ H) (hg : Disjoint H G) (hsp : Spans es G) (hn : G.Nonempty)
    (hs : Shores es ds U (H ∪ G)ᶜ)
    (he : Few es (H \ U) (fun C => ¬ Links es C U) 3)
    (ht : ∀ ⦃D⦄, Component es D ((H \ U) ∪ G) → Links es D U) :
    CentralCut es ds U H G := by
  have ha : Disjoint ((H \ U) ∪ G) U :=
    disjoint_union_left.mpr ⟨disjoint_sdiff_self_left,(hg.mono_left hu).symm⟩
  have hb : Disjoint ((H \ U) ∪ G) (H ∪ G)ᶜ := by
    exact disjoint_left.mpr fun _ hx hx' =>
      mem_compl.mp hx' (union_subset_union_left (t := G) sdiff_subset hx)
  have hj := h.joined hn hsp hg
  have hn' := hn.mono (subset_union_right (s₁ := H \ U))
  obtain ⟨A,hA,hA'⟩ := hs.keep R hm hc hf ha hb hj hn'
  obtain ⟨B,hB,hB'⟩ := hs.swap.keep R hm hc hf hb ha (hj.lift joins_swap) hn'
  exact ⟨hu,hg,hsp,hn,h,hs,h.center_count R hm hf hc hg hsp hu
    (hA.restrict subset_union_left) (hB.restrict subset_union_left) hA' hB' he,ht⟩

end Planar.Sweep
end

-- Planar.SweepConditions
section
/-!
# Common hypotheses for the marked recursive search

The same original marks, site order, reference weight and connectivity
data govern every parent and every child. Only the free interval, cap
and choice of orientation change.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D Q : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c Λ : ℤ} {l : List V} {s : Bool}
  {P L N T X Y : Finset V} {u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {w : V → ℕ}

structure Conditions (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (l : List V) (K : ℕ) (P : Finset V) : Prop where
  marking : Marking es ds masks c l
  small : SmallFree es ds masks c K
  pin : Spans es P
  nonempty : P.Nonempty
  single : ∀ a ∈ Pᶜ, Permitted es ds masks c Pᶜ {a}
  priority : Priority es ds
  packing : ∃ Λ w, OrderRule es ds c Λ ∧ Attachment es ds masks c Λ ∧
    SmallDirect es ds masks c Λ w
  planar : ∃ (D Q : Type) (i : Fintype D) (σ τ : Perm D) (f : D → V),
    letI := i
    Nonempty (RimDrawing es ds Q) ∧ RotationMap es σ τ f ∧ Facial es ds (σ * τ) f

theorem Conditions.ofDrawing [Fintype D] {σ τ : Perm D} {f : D → V}
    (m : Marking es ds masks c l) (hf : SmallFree es ds masks c K)
    (hp : Spans es P) (hn : P.Nonempty) (hs : ∀ a ∈ Pᶜ, Permitted es ds masks c Pᶜ {a})
    (hpr : Priority es ds) (ho : OrderRule es ds c Λ)
    (ha : Attachment es ds masks c Λ) (hd : SmallDirect es ds masks c Λ w)
    (R : RimDrawing es ds Q) (hm : RotationMap es σ τ f) (hr : Facial es ds (σ * τ) f) :
    Conditions es ds masks c l K P :=
  ⟨m,hf,hp,hn,hs,hpr,⟨Λ,w,ho,ha,hd⟩,D,Q,inferInstance,σ,τ,f,⟨R⟩,hm,hr⟩

theorem Conditions.rough (h : Conditions es ds masks c l K P)
    (hr : Ready es ds masks c fs K P L N β)
    (hc : (chronology es ds masks c Pᶜ l s).Capped ((· < β) ∘ unsigned) L N T u v)
    (hn : L ⊂ N) (hx : (chronology es ds masks c Pᶜ l s).Gap L T u X) :
    Rough es L N X :=
  hr.rough h.marking h.small h.pin h.nonempty hc hc.chain.passage.start
    ⟨Subset.rfl,Subset.rfl,fun _ ha hb => (congrArg _ (Subset.antisymm ha hb)).le⟩ hn hx hx.subsets.1

theorem Conditions.earlier (h : Conditions es ds masks c l K P)
    (hr : Ready es ds masks c fs K P L N β) (hh : History es ds L N)
    (hc : (chronology es ds masks c Pᶜ l s).Capped ((· < β) ∘ unsigned) L N T u v)
    (hn : L ⊂ N) (hx : (chronology es ds masks c Pᶜ l s).Gap L T u X)
    (hy : (chronology es ds masks c Pᶜ l s).Gap L T u Y) (hxy : X ⊆ Y) :
    Earlier es ds X Yᶜ :=
  ⟨L,N,hh,hx.subsets.1,compl_subset_compl.mpr (hy.subsets.2.trans hc.rest.passage.subset),
    disjoint_left.mpr fun _ hx' hy' => mem_compl.mp hy' (hxy hx'),
    (h.rough hr hc hn hx).old,(h.rough hr hc hn hy).future⟩

end Planar.Sweep
end

-- Planar.SweepTableFrame
section
/-!
# Requests on capped portions

The reference family is a predicate on the signed model, cap and
endpoints. A frame locates a consecutive part of a capped initialSegment in
either orientation. A departure in such a frame requests one row.
-/

namespace Planar.Sweep.Table

open Finset

abbrev Family (α J : Type*) := Model α J → (J → Prop) → Finset α → Finset α → Prop

variable {α J : Type*} [DecidableEq α] [LinearOrder J]
  {M : Model α J} {cap : J → Prop} {A : Family α J}
  {L N S T X Y : Finset α} {p q r : List (Step α)}

def Trace (M : Model α J) (cap : J → Prop) (L N S T : Finset α) (p : List (Step α)) :=
  ∃ W u v d, M.Capped cap L N W (u ++ p ++ v) d ∧
    M.Passage L S u ∧ M.Passage S T p ∧ M.Passage T W v

theorem Trace.bounds (h : Trace M cap L N S T p) :
    L ⊆ S ∧ M.Passage S T p ∧ T ⊆ N := by
  obtain ⟨_,_,_,_,hc,hu,hp,hv⟩ := h
  exact ⟨hu.subset,hp,hv.subset.trans hc.rest.passage.subset⟩

theorem Trace.parts (h : Trace M cap L N S T (p ++ q)) (hp : M.Passage S X p)
    (hq : M.Passage X T q) : Trace M cap L N S X p ∧ Trace M cap L N X T q := by
  obtain ⟨W,u,v,d,hc,hu,_,hv⟩ := h
  constructor
  · exact ⟨W,u,q++v,d,by simpa only [List.append_assoc] using hc,hu,hp,hq.append hv⟩
  · exact ⟨W,u++p,v,d,by simpa only [List.append_assoc] using hc,hu.append hp,hq,hv⟩

variable [Fintype α]

def Frame (A : Family α J) (M : Model α J) (cap : J → Prop)
    (L N S T : Finset α) (p : List (Step α)) :=
  (A M cap L N ∧ Trace M cap L N S T p) ∨
    (A M.reverse cap Nᶜ Lᶜ ∧ Trace M.reverse cap Nᶜ Lᶜ Tᶜ Sᶜ (revPass p))

theorem Frame.reverse (h : Frame A M cap L N S T p) :
    Frame A M.reverse cap Nᶜ Lᶜ Tᶜ Sᶜ (revPass p) := by
  rcases h with h | h
  · exact .inr (by simpa only [Model.reverse_reverse,compl_compl,revPass_revPass])
  · exact .inl h

theorem Frame.bounds (h : Frame A M cap L N S T p) : L ⊆ S ∧ T ⊆ N := by
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · exact ⟨h.bounds.1,h.bounds.2.2⟩
  · exact ⟨compl_subset_compl.mp h.bounds.2.2,compl_subset_compl.mp h.bounds.1⟩

theorem Frame.parts (h : Frame A M cap L N S T (p ++ q)) (hp : M.Passage S X p)
    (hq : M.Passage X T q) : Frame A M cap L N S X p ∧ Frame A M cap L N X T q := by
  rcases h with ⟨ha,h⟩ | ⟨ha,h⟩
  · obtain ⟨h₁,h₂⟩ := h.parts hp hq
    exact ⟨.inl ⟨ha,h₁⟩,.inl ⟨ha,h₂⟩⟩
  · rw [revPass_append] at h
    obtain ⟨h₁,h₂⟩ := h.parts hq.reverse hp.reverse
    exact ⟨.inr ⟨ha,h₂⟩,.inr ⟨ha,h₁⟩⟩

def asked (A : Family α J) : Requests α := fun m b p =>
  ∃ M cap L N S T, Frame A M cap L N S T p ∧ M.Departure S T p ∧
    m = (N \ L).card ∧ b = (T \ S).card

theorem Frame.asks (h : Frame A M cap L N S T p) (hd : M.Departure S T p) :
    asked A (N \ L).card (T \ S).card p :=
  ⟨M,cap,L,N,S,T,h,hd,rfl,rfl⟩

theorem admissible (A : Family α J) : Admissible (asked A) := by
  rintro _ _ p ⟨M,cap,L,N,S,T,h,hd,rfl,rfl⟩
  obtain ⟨x,hx,hx'⟩ := exists_of_ssubset hd.proper
  exact ⟨card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩,
    card_le_card (sdiff_subset_sdiff h.bounds.2 h.bounds.1),card_le_univ _⟩

end Planar.Sweep.Table
end

-- Planar.SweepRefinesId
section
/-!
# Transport along equality on increasing steps

Reversal of the signed model agrees with the opposite sign on all
increasing steps. These lemmas let us pass capped references and
departures across that equality without assuming anything about
prices on decreasing pairs.
-/

namespace Planar.Sweep.Model.Refines

open Finset

variable {α R : Type*} [DecidableEq α] [LinearOrder R]
  {M F : Model α R} {cap : R → Prop} {L N S T : Finset α}
  {p q : List (Step α)}

omit [DecidableEq α] in
theorem reverse_id (h : M.Refines F id) : F.Refines M id :=
  ⟨fun _ => (h.permit _).symm,monotone_id,fun _ _ h' => (h.step h').symm⟩

theorem same_departure (h : M.Refines F id) (hd : M.Departure S T p) :
    F.Departure S T p :=
  ⟨h.passage.mp hd.passage,by rw [← h.price,← h.price]; exact hd.saving,
    fun _ he => h.le (hd.first _ he)⟩

theorem same_gain (h : M.Refines F id) (hg : M.LeastGain S N T p) :
    F.LeastGain S N T p := by
  refine ⟨h.passage.mp hg.passage,hg.upper,(h.same_departure hg.departure).saving,?_⟩
  rintro X q hx hlt hq ⟨a,ha,hn,hh⟩
  have hm : M.price X < M.price S := by
    rw [← h.price,← h.price] at hlt
    exact hlt
  apply hg.best hx hm (h.passage.mpr hq)
  refine ⟨a,ha,hn,?_⟩
  intro b hb hb'
  change id (M.step b.1 b.2) < id (M.step a.1 a.2)
  rw [h.step (hq.mem hb).2.1.1,h.step (hg.passage.mem ha).2.1.1]
  exact hh b hb hb'

theorem same_chain (h : M.Refines F id) (hc : M.GainChain N cap L T p) :
    F.GainChain N cap L T p := by
  induction hc with
  | nil => exact .nil _
  | cons hg hu _ ih => exact .cons (h.same_gain hg) ((h.under hg.passage).mp hu) ih

theorem same_capped (h : M.Refines F id) (hc : M.Capped cap L N T p q) :
    F.Capped cap L N T p q := by
  refine ⟨h.fixedOpt hc.optimum,h.same_chain hc.chain,h.fixedOpt hc.rest,?_⟩
  rintro ⟨X,hx,hr,hl⟩
  apply hc.fixed
  rw [← h.price,← h.price] at hl
  exact ⟨X,hx,(h.reaches (cap := cap)).mpr hr,hl⟩

theorem same_trace (h : M.Refines F id) (ht : Table.Trace M cap L N S T p) :
    Table.Trace F cap L N S T p := by
  obtain ⟨W,u,v,d,hc,hu,hp,hv⟩ := ht
  exact ⟨W,u,v,d,h.same_capped hc,h.passage.mp hu,h.passage.mp hp,h.passage.mp hv⟩

end Planar.Sweep.Model.Refines
end

-- Planar.SweepTableRead
section
/-!
# Reading a first gain

The final pass need only be complete on the canonical first gain, when
one exists. The checked passage in the output is affordable under the
original cap and has a strictly cheaper endpoint.
-/

namespace Planar.Sweep.Table

open Finset

variable {α R J : Type*} [DecidableEq α] [LinearOrder R] [LinearOrder J]
  {M : Model α J} {F : Model α R} {π : J → R} {cap : R → Prop}
  {A : Family α J} {L N S T X Y : Finset α} {p q r : List (Step α)}

def First (M : Model α J) (cap : J → Prop) (L N : Finset α) (p : List (Step α)) :=
  ∃ T, Trace M cap L N L T p ∧ M.LeastGain L N T p

variable [AddCommGroup J] [IsOrderedAddMonoid J]

theorem first (h : M.Refines F π) (hl : M.Laws) (hs : F.Separates L N)
    (hk : M.SeparateKeys L N) (hc : Downward cap)
    (hp : ∀ a ∈ N \ L, M.permit {a}) (hg : F.Gain cap L N) :
    ∃ T p, F.Departure L T p ∧ F.Under cap p ∧ M.LeastGain L N T p ∧
      Trace M (cap ∘ π) L N L T p := by
  have hn : L ⊆ N := by
    obtain ⟨_,ht,hr,_⟩ := hg
    exact hr.subset.trans ht
  obtain ⟨W,u,v,hu⟩ := M.exists_capped hn hp hl (h.separates hs) hk (h.downward hc)
  have he := (hu.refined_gain h hl hs hc).mp hg
  cases hu.chain with
  | nil => exact (he rfl).elim
  | @cons _ T W p q hq hb ht =>
    refine ⟨T,p,h.departure hs hq.upper hq.departure,(h.under hq.passage).mp hb,hq,
      W,[],q,v,hu,.nil _,hq.passage,ht.passage⟩

variable [Fintype α] {limit : ℕ} {B C : Entries α}

theorem complete (ha : A M (cap ∘ π) L N) (h : M.Refines F π)
    (hl : M.Laws) (hs : F.Separates L N) (hk : M.SeparateKeys L N)
    (hc : Downward cap) (hp : ∀ a ∈ N \ L, M.permit {a})
    (hb : ok limit (asked A) (rounds α) B) (hr : Read (First M (cap ∘ π) L N) B C) :
    Output F cap L N C := by
  apply output (admissible A) hb hr
  intro hg
  obtain ⟨T,p,hd,hu,hlg,ht⟩ := first h hl hs hk hc hp hg
  have hf : Frame A M (cap ∘ π) L N L T p := .inl ⟨ha,ht⟩
  exact ⟨T,p,_,_,hd.passage,hlg.upper,hu,hd.saving,⟨T,ht,hlg⟩,hf.asks hlg.departure⟩

end Planar.Sweep.Table
end

-- Planar.SweepTableSplit
section
/-!
# The two recursive accesses of a transition

The left half is read backwards from the split point. Its missing
movement is the first movement of the parent. The right half omits
precisely the last movement of the parent.
-/

namespace Planar.Sweep.Table

open Finset

variable {α J : Type*} [DecidableEq α] {p q r : List (Step α)}

theorem movements_append (p q : List (Step α)) :
    movements (p ++ q) = movements p ++ movements q := by simp [movements]

theorem proper_prepend (p : List (Step α)) (hq : 0 < q.length) :
    proper (p ++ q) = movements p ++ proper q := by
  induction q using List.reverseRecOn with
  | nil => simp at hq
  | append_singleton q e =>
    rw [← List.append_assoc,proper_append,proper_append,movements_append]

variable [Fintype α]

theorem movements_reverse (p : List (Step α)) :
    movements (revPass p) = (movements p).reverse := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [revPass_cons,movements_append,ih]
    simp [movements,revStep,sdiff_eq_inter_compl,inter_comm]

theorem proper_reverse (e : Step α) (p : List (Step α)) :
    proper (revPass (e :: p)) = (movements p).reverse := by
  rw [revPass_cons,proper_append,movements_reverse]

variable [LinearOrder J] {M : Model α J} {cap : J → Prop} {A : Family α J}
  {L N S T X Y : Finset α} {B : Entries α} {m b : ℕ}

theorem Frame.split (h : Frame A M cap L N S T p) (hd : M.Departure S T p)
    (hs : M.Separates S T) (hlen : 2 ≤ p.length)
    (hb : Before (asked A) (N \ L).card (T \ S).card B) :
    ∃ X Y q r, p = (S,X) :: q ++ r ∧ M.Passage X Y q ∧
      Frame A M.reverse cap Nᶜ Lᶜ Yᶜ Sᶜ (revPass ((S,X) :: q)) ∧
      M.reverse.Departure Yᶜ Sᶜ (revPass ((S,X) :: q)) ∧
      Frame A M cap L N Y T r ∧ M.Departure Y T r ∧
      (movements q).reverse ∈ B ∧ proper r ∈ B ∧
      proper p = (X \ S) :: (movements q ++ proper r) := by
  obtain ⟨Y,q,r,rfl,hq,hl,hr,hdq,hdr,_⟩ := hd.split hs hlen
  obtain ⟨hf,hg⟩ := h.parts hq hdr.passage
  obtain ⟨h₁,h₂⟩ := split_sizes hl hr
  have ha := hf.reverse.asks hdq
  rw [rev_movement,rev_movement] at ha
  have hq' := hb _ _ _ ha (rank_split h₁)
  have hr' := hb _ _ _ (hg.asks hdr) (rank_split h₂)
  cases hq with
  | nil => exact (hl.2 Subset.rfl).elim
  | @cons _ X _ t _ _ ht =>
    rw [proper_reverse] at hq'
    exact ⟨X,_,t,r,rfl,ht,hf.reverse,hdq,hg,hdr,hq',hr',
      by rw [proper_prepend _ hdr.length_pos]; rfl⟩

theorem Frame.auxiliary (h : Frame A M cap L N S T p) (hd : M.Departure S T p)
    (hb : Before (asked A) m b B) (hwide : 2 ≤ b) (hsmall : (N \ L).card + b ≤ m) :
    proper p ∈ B := by
  have ha := h.asks hd
  exact hb _ _ _ ha (rank_child hwide hsmall ((admissible A _ _ _ ha).2.1))

end Planar.Sweep.Table
end

-- Planar.SweepTrack
section
/-!
# The concrete family of table requests

The family contains all references satisfying the original marked
invariants. It is closed under changing a signed price outside the
increasing steps. This allows time reversal to be represented simply
by toggling the sign.
-/

namespace Planar.Sweep

open Finset Demand

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y : Finset V} {p q r : List (Step V)} {β : Refined} {K m b : ℕ}
  {fs : List (Finset V)}

def references (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (l : List V) (fs : List (Finset V)) (K : ℕ) (P : Finset V) :
    Table.Family V Signed := fun M cap L N =>
  ∃ s β, M.Refines (chronology es ds masks c Pᶜ l s) id ∧ cap = ((· < β) ∘ unsigned) ∧
    Ready es ds masks c fs K P L N β ∧ History es ds L N

structure Stage (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (l : List V) (fs : List (Finset V)) (K : ℕ) (P : Finset V)
    (s : Bool) (β : Refined) (L N U Y : Finset V) (p : List (Step V)) : Prop where
  ready : Ready es ds masks c fs K P L N β
  history : History es ds L N
  trace : Table.Trace (chronology es ds masks c Pᶜ l s) ((· < β) ∘ unsigned) L N U Y p

def Track (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (l : List V) (fs : List (Finset V)) (K : ℕ) (P : Finset V)
    (s : Bool) (β : Refined) (L N U Y : Finset V) (p : List (Step V)) :=
  Stage es ds masks c l fs K P s β L N U Y p ∨
    Stage es ds masks c l fs K P (!s) β Nᶜ Lᶜ Yᶜ Uᶜ (revPass p)

theorem Track.frame (h : Track es ds masks c l fs K P s β L N U Y p) :
    Table.Frame (references es ds masks c l fs K P) (chronology es ds masks c Pᶜ l s)
      ((· < β) ∘ unsigned) L N U Y p := by
  rcases h with h | h
  · exact .inl ⟨⟨s,β,⟨fun _ => Iff.rfl,monotone_id,fun _ _ _ => rfl⟩,rfl,h.ready,h.history⟩,
      h.trace⟩
  · exact .inr ⟨⟨!s,β,reverse_sign,rfl,h.ready,h.history⟩,
      reverse_sign.reverse_id.same_trace h.trace⟩

theorem Track.reverse (h : Track es ds masks c l fs K P s β L N U Y p) :
    Track es ds masks c l fs K P (!s) β Nᶜ Lᶜ Yᶜ Uᶜ (revPass p) := by
  rcases h with h | h
  · exact .inr (by simpa only [Bool.not_not,compl_compl,revPass_revPass])
  · exact .inl h

theorem track_of_asked
    (h : Table.asked (references es ds masks c l fs K P) m b p) :
    ∃ s β L N U Y, Track es ds masks c l fs K P s β L N U Y p ∧
      (chronology es ds masks c Pᶜ l s).Departure U Y p ∧
      m = (N \ L).card ∧ b = (Y \ U).card := by
  obtain ⟨M,cap,L,N,U,Y,hf,hd,hm,hb⟩ := h
  rcases hf with ⟨⟨s,β,hr,rfl,h₁,h₂⟩,ht⟩ | ⟨⟨s,β,hr,rfl,h₁,h₂⟩,ht⟩
  · exact ⟨s,β,L,N,U,Y,.inl ⟨h₁,h₂,hr.same_trace ht⟩,hr.same_departure hd,hm,hb⟩
  · have hh := hr.reverse
    rw [Model.reverse_reverse] at hh
    refine ⟨!s,β,L,N,U,Y,.inr ?_,reverse_sign.same_departure (hh.same_departure hd),hm,hb⟩
    rw [Bool.not_not]
    exact ⟨h₁,h₂,hr.same_trace ht⟩

end Planar.Sweep
end

-- Planar.SweepTrackFacts
section
/-!
# Positions and movements of an oriented request

Every gap in a tracked passage has bounded ordinary order, and all
movements satisfy the original group minimum property. These
statements concern the original masks, including in reverse time.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

variable [LinearOrder R] {M : Model V R} {b : R → Prop}

omit [Fintype V] in
theorem Table.Trace.optimum (h : Table.Trace M b L N U Y p) : M.FixedOpt U Y p := by
  obtain ⟨W,a,d,t,hc,ha,hp,hd⟩ := h
  exact (hc.optimum.initialSegment hc.chain.passage hc.rest.passage).between ha hp hd

omit [Fintype V] in
theorem Table.Trace.under (h : Table.Trace M b L N U Y p) : M.Under b p := by
  obtain ⟨_,_,_,_,hc,_⟩ := h
  exact (Model.under_append.mp (Model.under_append.mp hc.chain.under).1).2

theorem Table.Frame.optimum {A : Table.Family V R} (h : Table.Frame A M b L N U Y p) :
    M.FixedOpt U Y p := by
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · exact h.optimum
  · simpa only [Model.reverse_reverse,compl_compl,revPass_revPass] using h.optimum.reverse

theorem Table.Frame.under {A : Table.Family V R}
    (h : Table.Frame A M b L N U Y p) : M.Under b p := by
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · exact h.under
  · simpa only [Model.reverse_reverse,revPass_revPass] using h.under.reverse

theorem Stage.gap (h : Stage es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P)
    (hg : (chronology es ds masks c Pᶜ l s).Gap U Y p H) :
    cutSize es H ≤ 4 * ((K : ℤ) + 1) := by
  obtain ⟨_,_,_,_,hc,hu,_,hv⟩ := h.trace
  have hh := (hg.prepend hu).append hv
  have hr := make_refines ds es (Permitted es ds masks c Pᶜ) l s
  have hl := make_laws ds es (Permitted.hereditary es ds masks c Pᶜ) l s
  have hs := hr.separates (h.ready.separates a.marking.connected a.nonempty)
  have ht := hc.chain.fits hc.rest.passage.subset hl hs hr hh hh
  exact (h.ready.branch.uniform.gap ht).1

theorem Track.gap (h : Track es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P)
    (hg : (chronology es ds masks c Pᶜ l s).Gap U Y p H) :
    cutSize es H ≤ 4 * ((K : ℤ) + 1) := by
  rcases h with h | h
  · exact h.gap a hg
  · simpa only [cutSize_compl] using h.gap a (Model.Gap.flip hg)

theorem Stage.group (h : Stage es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P) (hg : HasMove p G) :
    MinimalGroup es ds masks c Pᶜ G := by
  obtain ⟨_,_,_,_,hc,_⟩ := h.trace
  exact h.ready.group a.marking a.nonempty hc ((hg.right _).left _)

theorem Track.group (h : Track es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P) (hg : HasMove p G) :
    MinimalGroup es ds masks c Pᶜ G := by
  rcases h with h | h
  · exact h.group a hg
  · exact h.group a hg.reverse

theorem Stage.earlier (h : Stage es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P) (hne : U ⊂ Y) :
    Earlier es ds U Yᶜ := by
  obtain ⟨_,_,_,_,hc,hu,hp,hv⟩ := h.trace
  have hn : L ⊂ N := Finset.ssubset_of_subset_of_ssubset hu.subset
    (Finset.ssubset_of_ssubset_of_subset hne (hv.subset.trans hc.rest.passage.subset))
  exact a.earlier h.ready h.history hc hn ((hp.start.prepend hu).append hv)
    ((hp.finish.prepend hu).append hv) hp.subset

theorem Track.shores (h : Track es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P) (hne : U ⊂ Y) :
    Shores es ds U Yᶜ := by
  rcases h with h | h
  · exact .inl (h.earlier a hne)
  · exact .inr (by simpa only [compl_compl] using h.earlier a (compl_ssubset_compl.mpr hne))

end Planar.Sweep
end

-- Planar.SweepTrackBand
section
/-!
# Restoring the surrounding fixed reference

Both endpoints of a tracked passage are positions of the same capped
initialSegment in its original orientation. The full fixed-end order supplies
the exterior runs used to locate the two anchors.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

theorem Model.Passage.flip (h : (chronology es ds masks c Pᶜ l s).Passage U Y p) :
    (chronology es ds masks c Pᶜ l (!s)).Passage Yᶜ Uᶜ (revPass p) :=
  reverse_sign.passage.mp h.reverse

def MarkedBand (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (l : List V) (fs : List (Finset V)) (K : ℕ) (P : Finset V)
    (s : Bool) (β : Refined) (L N U Y : Finset V) (p : List (Step V)) :=
  (Ready es ds masks c fs K P L N β ∧ History es ds L N ∧
    (chronology es ds masks c Pᶜ l s).Band ((· < β) ∘ unsigned) L N U Y p) ∨
  (Ready es ds masks c fs K P Nᶜ Lᶜ β ∧ History es ds Nᶜ Lᶜ ∧
    (chronology es ds masks c Pᶜ l (!s)).Band ((· < β) ∘ unsigned) Nᶜ Lᶜ Yᶜ Uᶜ (revPass p))

theorem MarkedBand.reverse (h : MarkedBand es ds masks c l fs K P s β L N U Y p) :
    MarkedBand es ds masks c l fs K P (!s) β Nᶜ Lᶜ Yᶜ Uᶜ (revPass p) := by
  rcases h with h | h
  · exact .inr (by simpa only [Bool.not_not,compl_compl,revPass_revPass])
  · exact .inl h

theorem MarkedBand.oriented (h : MarkedBand es ds masks c l fs K P s β L N U Y p) :
    Oriented es ds masks c fs K P l s L N U Yᶜ β p := by
  rcases h with ⟨hr,_,hb⟩ | ⟨hr,_,T,u,v,hc,he,h₁,h₂⟩
  · exact .inl ⟨hr,by rwa [compl_compl]⟩
  · have hh := (reverse_sign (es := es) (ds := ds) (masks := masks)
      (c := c) (A := Pᶜ) (l := l) (s := s)).reverse_id
    refine .inr ⟨hr,T,u,v,hh.same_capped hc,he,?_,hh.gap h₂⟩
    rw [compl_compl]
    exact hh.gap h₁

theorem Stage.band (h : Stage es ds masks c l fs K P s β L N U Y p) :
    let M := chronology es ds masks c Pᶜ l s
    ∃ a b, M.Passage L U a ∧ M.Passage Y N b ∧
      MarkedBand es ds masks c l fs K P s β L N U Y (a ++ p ++ b) := by
  intro M
  obtain ⟨W,a,v,d,hc,ha,hp,hv⟩ := h.trace
  exact ⟨a,v++d,ha,hv.append hc.rest.passage,
    .inl ⟨h.ready,h.history,W,_,d,hc,(List.append_assoc ..).symm,
      (hp.start.prepend ha).append hv,(hp.finish.prepend ha).append hv⟩⟩

theorem Track.band (h : Track es ds masks c l fs K P s β L N U Y p) :
    let M := chronology es ds masks c Pᶜ l s
    ∃ a b, M.Passage L U a ∧ M.Passage Y N b ∧
      MarkedBand es ds masks c l fs K P s β L N U Y (a ++ p ++ b) := by
  intro M
  rcases h with h | h
  · exact h.band
  · obtain ⟨a,b,ha,hb,hh⟩ := h.band
    refine ⟨revPass b,revPass a,?_,?_,?_⟩
    · simpa only [Bool.not_not,compl_compl] using hb.flip
    · simpa only [Bool.not_not,compl_compl] using ha.flip
    · simpa only [Bool.not_not,compl_compl,revPass_append,revPass_revPass,List.append_assoc]
        using hh.reverse

theorem MarkedBand.limit (h : MarkedBand es ds masks c l fs K P s β L N U Y p)
    (hg : (chronology es ds masks c Pᶜ l s).Gap L N p H) (hu : U ⊆ H) (hy : H ⊆ Y) :
    MarkedBand es ds masks c l fs K P s β L N U H p := by
  rcases h with ⟨hr,hh,T,u,v,hc,he,h₁,h₂⟩ | ⟨hr,hh,T,u,v,hc,he,h₁,h₂⟩
  · rw [he] at hg
    exact .inl ⟨hr,hh,T,u,v,hc,he,h₁,hg.before hc.chain.passage hc.rest.passage
      (hy.trans h₂.subsets.2)⟩
  · have hg' := Model.Gap.flip hg
    rw [he] at hg'
    exact .inr ⟨hr,hh,T,u,v,hc,he,hg'.before hc.chain.passage hc.rest.passage
      ((compl_subset_compl.mpr hu).trans h₂.subsets.2),h₂⟩

end Planar.Sweep
end

-- Planar.SweepHistoryChange
section
/-!
# Changing a reference at either exterior shore

The rooted bound applies to the older of two shores. If the last
group is held back it is omitted when applying the rooted bound.
-/

namespace Planar.Sweep

open Finset Demand

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {U H G J S O X T : Finset V}

structure AnchoredShore (es : Edges V) (ds : Charges V) (S T X : Finset V) : Prop where
  anchor : X ⊆ S
  shores : Shores es ds X T
  exits : Few es (S \ X) (fun E => ¬ Links es E X) 6
  fixed : (components es (X ∪ T)).card ≤ 5

theorem AnchoredShore.transition (h : AnchoredShore es ds S T X)
    (hc : J ∪ S ∪ O = univ) (hjs : Disjoint J S) (hjo : Disjoint J O)
    (hso : Disjoint S O) (ho : O = T ∪ G) (ht : Disjoint T G)
    (hg : Spans es G) (hf : (components es (X ∪ O)).card ≤ 5)
    (he : Few es J (fun E => ¬ Links es E O) 1)
    (hj : (G = ∅ ∧ Spans (joins es ds S O) J) ∨
      (G.Nonempty ∧ ∃ H, H \ S = J ∧ Hᶜ = O ∧ Contacts es ds S H G)) :
    Transition es ds J S O X G := by
  have hh : G ⊆ O := ho.symm ▸ subset_union_right
  have hz : (X ∪ O) \ G = X ∪ T := by
    have hd := (hso.mono_left h.anchor).mono_right hh
    ext x
    by_cases h' : x ∈ G
    · simp [h',disjoint_left.mp hd.symm h',disjoint_left.mp ht.symm h']
    · simp [ho,h']
  refine ⟨hc,hjs,hjo,hso,h.anchor,hh,hg,hf,by rw [hz]; exact h.fixed,he,h.exits,hj,?_⟩
  rw [hz]
  rcases h.shores with hs|hs
  · left
    refine ⟨hs.roots subset_union_left subset_union_right,?_⟩
    rw [ho]
    exact (component_count_union es _ _).trans (Nat.add_le_add hs.bounds.2 (connected_count hg))
  · obtain ⟨U,L,B,F,P,hr⟩ := hs.roots subset_union_right subset_union_left
    exact .inr ⟨⟨T,U,L,B,F,P,ho,hr⟩,
      hs.bounds.2.trans (by decide : 6 ≤ 7)⟩

theorem AnchoredShore.full (h : AnchoredShore es ds S T X)
    (hc : J ∪ S ∪ T = univ) (hjs : Disjoint J S) (hjt : Disjoint J T)
    (hst : Disjoint S T) (he : Few es J (fun E => ¬ Links es E T) 1)
    (hj : Spans (joins es ds S T) J) (hb : (components es J).card ≤ startBudget) :
    History es ds J (Model.child T X) := by
  have hg : Spans es ∅ := by
    intro W hW hw
    exact (not_nonempty_empty (hw.mono hW.1)).elim
  exact (h.transition hc hjs hjt hst (union_empty _).symm (by simp) hg h.fixed he
    (.inl ⟨rfl,hj⟩)).history hb

end Planar.Sweep
end

-- Planar.SweepTrackAnchor
section
/-!
# The anchor also lies in the capped portion

For a reverse crossing the anchor lies on the farther side of the
starting shore. The final fixed state of the capped reference bounds
how far it can lie.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

theorem Rough.old_exits (h : Rough es L N U) (hl : L ⊆ X) :
    Few es (U \ X) (fun E => ¬ Links es E X) 6 := by
  apply (h.old.mono (by decide : 4 ≤ 6)).lift
  intro E he hn
  exact ⟨E,he.extend hn,(subset_sdiff.mp he.subset).2.mono_right hl,Subset.rfl⟩

theorem Rough.future_exits (h : Rough es L N U) (X : Finset V) :
    Few es (Uᶜ \ X) (fun E => ¬ Links es E X) 6 := by
  apply (Few.all.mpr h.future).lift
  intro E he hn
  exact ⟨E,he.extend hn,trivial,Subset.rfl⟩

theorem reversed_anchor {k : Signed}
    (hp : (chronology es ds masks c Pᶜ l s).Passage L U p)
    (hr : (chronology es ds masks c Pᶜ l s).Passage U N r)
    (ha : (chronology es ds masks c Pᶜ l s).Anchor L U S Z X k p)
    (hc : (chronology es ds masks c Pᶜ l (!s)).Capped ((· < β) ∘ unsigned) Nᶜ Lᶜ T u v)
    (he : revPass (p ++ r) = u ++ v)
    (hg : (chronology es ds masks c Pᶜ l (!s)).Gap Nᶜ T u Uᶜ)
    (hs : (chronology es ds masks c Pᶜ l s).Separates L S) (hk : unsigned k < β) :
    (chronology es ds masks c Pᶜ l (!s)).Gap Nᶜ T u Xᶜ := by
  have ht := Model.Gap.flip (hc.chain.passage.finish.append hc.rest.passage)
  rw [← he,revPass_revPass,Bool.not_not,compl_compl,compl_compl] at ht
  have hh := (reverse_sign (es := es) (ds := ds) (masks := masks)
    (c := c) (A := Pᶜ) (l := l) (s := s)).reverse_id.same_capped hc
  have href := make_refines ds es (Permitted es ds masks c Pᶜ) l s
  have hf : (chronology es ds masks c Pᶜ l s).reverse.Fixed (· < k) Tᶜᶜ Lᶜ := by
    rw [compl_compl]
    exact hh.fixed.weaken (fun _ hx => (href.mono (le_of_lt hx)).trans_lt hk)
  have he' := ha.not_before_fixed (ht.before hp hr (sub_of_sub_compl hg.subsets.2)) hf hs
  have hx := Model.Gap.flip (ha.gap.append hr)
  rw [he] at hx
  exact hx.before hc.chain.passage hc.rest.passage (sub_of_sub_compl he')

theorem MarkedBand.anchor {k : Signed}
    (h : MarkedBand es ds masks c l fs K P s β L N U Y (p ++ r))
    (a : Conditions es ds masks c l K P)
    (hp : (chronology es ds masks c Pᶜ l s).Passage L U p)
    (hr : (chronology es ds masks c Pᶜ l s).Passage U N r)
    (ha : (chronology es ds masks c Pᶜ l s).Anchor L U S Z X k p)
    (hk : unsigned k < β) (hs : S ⊆ N) (hn : U ⊂ Y)
    (hf : (components es (X ∪ Yᶜ)).card ≤ 5) : AnchoredShore es ds U Yᶜ X := by
  have href := make_refines ds es (Permitted es ds masks c Pᶜ) l s
  have hsep := href.separates (h.oriented.separates a.marking a.nonempty)
  have hy : Y ⊆ N := by
    simpa only [compl_compl] using h.oriented.parent.gaps.2.subsets.2
  have hln : L ⊂ N := Finset.ssubset_of_subset_of_ssubset hp.subset
    (Finset.ssubset_of_ssubset_of_subset hn hy)
  have hx := ha.subsets.2.1
  rcases h with ⟨hb,hh,T,u,v,hc,he,h₁,h₂⟩ | ⟨hb,hh,T,u,v,hc,he,h₁,h₂⟩
  · have hg := ha.gap.append hr
    rw [he] at hg
    have hg' := hg.before hc.chain.passage hc.rest.passage (hx.trans h₁.subsets.2)
    exact ⟨hx,.inl (a.earlier hb hh hc hln hg' h₂ (hx.trans hn.1)),
      (a.rough hb hc hln h₁).old_exits ha.subsets.1,hf⟩
  · have hg := reversed_anchor hp hr ha hc he h₂ (hsep.restrict Subset.rfl hs) hk
    have hln' := compl_ssubset_compl.mpr hln
    have hh' := a.earlier hb hh hc hln' h₁ hg (compl_subset_compl.mpr (hx.trans hn.1))
    have hj := (a.rough hb hc hln' h₂).future_exits X
    rw [compl_compl] at hh' hj
    exact ⟨hx,.inr hh',hj,hf⟩

end Planar.Sweep
end

-- Planar.SweepHistoryCases
section
/-!
# The three possible initial centers

A full change can be made from either side. A held change is made
from the start of the crossing and uses the future before its last
movement.
-/

namespace Planar.Sweep

open Finset Demand

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {U H G J S O X T : Finset V}

namespace CentralCut

variable (h : CentralCut es ds U H G)
include h

theorem cover : ((H \ U) ∪ G) ∪ U ∪ (H ∪ G)ᶜ = univ := by
  rw [show (H \ U) ∪ G ∪ U = (H \ U) ∪ U ∪ G from union_right_comm ..,
    sdiff_union_of_subset h.start,union_compl]

theorem old_disjoint : Disjoint ((H \ U) ∪ G) U :=
  disjoint_union_left.mpr ⟨disjoint_sdiff_self_left,(h.disjoint.mono_left h.start).symm⟩

omit h in
theorem new_disjoint : Disjoint ((H \ U) ∪ G) (H ∪ G)ᶜ :=
  disjoint_left.mpr fun _ hx hx' =>
    mem_compl.mp hx' (union_subset_union_left (t := G) sdiff_subset hx)

theorem between : Disjoint U (H ∪ G)ᶜ :=
  disjoint_left.mpr fun _ hx hx' => mem_compl.mp hx' (mem_union_left _ (h.start hx))

theorem moving_eq : (H ∪ G) \ U = (H \ U) ∪ G := by
  ext x
  by_cases hx : x ∈ G
  · simp [hx,disjoint_left.mp (h.disjoint.mono_left h.start).symm hx]
  · simp [hx]

theorem change_left (ha : AnchoredShore es ds U (H ∪ G)ᶜ X) :
    History es ds (Model.child (H ∪ G)ᶜ U) (Model.child (H ∪ G)ᶜ X) := by
  have he : Model.child (H ∪ G)ᶜ U = (H \ U) ∪ G := by
    rw [Model.child,compl_union,compl_compl,inter_comm,← sdiff_eq_inter_compl,h.moving_eq]
  rw [he]
  exact ha.full h.cover h.old_disjoint new_disjoint h.between (h.contacts.exits h.group)
    h.joined h.full

theorem change_right (ha : AnchoredShore es ds (H ∪ G)ᶜ U X) :
    History es ds (Model.child U (H ∪ G)ᶜ) (Model.child U X) := by
  have he : Model.child U (H ∪ G)ᶜ = (H \ U) ∪ G := by
    rw [Model.child,compl_union,compl_compl,← sdiff_eq_inter_compl,h.moving_eq]
  rw [he]
  exact ha.full (by rw [union_right_comm,h.cover]) new_disjoint h.old_disjoint h.between.symm
    (Few.zero (fun _ hd hn => hn (h.toward hd))) (h.joined.lift joins_swap) h.full

theorem change_held (ha : AnchoredShore es ds U (H ∪ G)ᶜ X)
    (hf : (components es (X ∪ Hᶜ)).card ≤ 5) :
    History es ds (Model.child Hᶜ U) (Model.child Hᶜ X) := by
  have he : Model.child Hᶜ U = H \ U := by
    rw [Model.child,compl_union,compl_compl,inter_comm,← sdiff_eq_inter_compl]
  have ho : Hᶜ = (H ∪ G)ᶜ ∪ G := by
    ext x
    by_cases hx : x ∈ G
    · simp [hx,disjoint_left.mp h.disjoint.symm hx]
    · simp [hx]
  have hg : Disjoint (H ∪ G)ᶜ G := disjoint_left.mpr fun _ hx hx' =>
    mem_compl.mp hx (mem_union_right _ hx')
  rw [he]
  have hh : Disjoint H Hᶜ := disjoint_left.mpr fun _ hx hx' => mem_compl.mp hx' hx
  exact (ha.transition (by rw [sdiff_union_of_subset h.start,union_compl])
    disjoint_sdiff_self_left (hh.mono_left sdiff_subset) (hh.mono_left h.start) ho hg
    h.group hf (Few.zero (fun _ hd hn => hn (h.contacts.exit hd)))
    (.inr ⟨h.nonempty,H,rfl,rfl,h.contacts⟩)).history h.held

end CentralCut

end Planar.Sweep
end

-- Planar.SweepTrackChild
section
/-!
# Choosing both auxiliary intervals

The anchor is unique by its outward fixedness. In particular the
full and held calls on the same side have exactly the same anchor.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

theorem Model.Anchor.same [LinearOrder R] {M : Model V R} {A B : Finset V} {k : R}
    (h : M.Anchor L U S A X k p) (h' : M.Anchor L U S B Y k p)
    (hs : M.Separates L S) : X = Y :=
  Subset.antisymm (h'.not_before_fixed h.gap h.fixed hs) (h.not_before_fixed h'.gap h'.fixed hs)

abbrev childCap (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (P S O : Finset V) (e : Step V) :=
  let F := marked es ds masks c Pᶜ
  F.reset O S (F.key e)

structure Active (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (fs : List (Finset V)) (K : ℕ) (P L N : Finset V) (β : Refined) : Prop where
  ready : Ready es ds masks c fs K P L N β
  history : History es ds L N

theorem MarkedBand.child (h : MarkedBand es ds masks c l fs K P s β L N U Y (p ++ q ++ r))
    (a : Conditions es ds masks c l K P)
    (hp : (chronology es ds masks c Pᶜ l s).Passage L U p)
    (hq : (chronology es ds masks c Pᶜ l s).Crossing U T q)
    (hr : (chronology es ds masks c Pᶜ l s).Passage T N r)
    (he : (chronology es ds masks c Pᶜ l s).Peak q e)
    (hk : (marked es ds masks c Pᶜ).key e < β)
    (hn : U ⊂ Y) (hlen : 2 ≤ q.length) :
    let M := chronology es ds masks c Pᶜ l s
    ∃ Z X, M.Anchor L U e.1 Z X (M.key e) p ∧ AnchoredShore es ds U Yᶜ X ∧
      Ready es ds masks c fs K P (Model.child Yᶜ U) (Model.child Yᶜ X)
        (childCap es ds masks c P U Yᶜ e) := by
  intro M
  have hd : Disjoint U Yᶜ := disjoint_left.mpr fun _ hx hx' => mem_compl.mp hx' (hn.1 hx)
  obtain ⟨Z,X,ha,hb,_⟩ :=
    h.oriented.child a.marking a.nonempty hp hq hr he hlen hd hk
  have hf := hb.fixed_count a.small a.pin
  rw [Model.child,compl_compl] at hf
  have hm := hq.passage.mem he.mem
  have hh : unsigned (M.key e) < β :=
    ((make_refines ds es _ l s).step hm.2.1.1).trans_lt hk
  rw [List.append_assoc] at h
  exact ⟨Z,X,ha,h.anchor a hp (hq.passage.append hr) ha hh
    (hm.2.1.1.trans (hm.2.2.1.trans hr.subset)) hn hf,hb⟩

end Planar.Sweep
end

-- Planar.SweepTrackCut
section
/-!
# The center bound at every requested crossing

All hypotheses for the geometric count follow from the tracked
passage itself, in either orientation.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

theorem Track.separates (h : Track es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P) :
    (marked es ds masks c Pᶜ).Separates U Y := by
  obtain ⟨hl,hn⟩ := h.frame.bounds
  have hh : (marked es ds masks c Pᶜ).Separates L N := by
    rcases h with h | h
    · exact h.ready.separates a.marking.connected a.nonempty
    · obtain ⟨x,hx⟩ := a.nonempty
      apply refined_separates _ _ a.marking.connected
      exact ⟨x,h.ready.pin.symm.imp (fun h => by simpa only [compl_compl] using h hx)
        (fun h => mem_compl.mp (h hx))⟩
  exact hh.restrict hl hn

theorem Track.center (h : Track es ds masks c l fs K P s β L N U Y (p ++ [(H,Y)]))
    (a : Conditions es ds masks c l K P)
    (hd : (chronology es ds masks c Pᶜ l s).Departure U Y (p ++ [(H,Y)])) :
    CentralCut es ds U H (Y \ H) := by
  let M := chronology es ds masks c Pᶜ l s
  let F := marked es ds masks c Pᶜ
  have hr : M.Refines F unsigned := make_refines ds es _ l s
  have hl := make_laws ds es (Permitted.hereditary es ds masks c Pᶜ) l s
  have hs := h.separates a
  have ho := h.frame.optimum
  have he : (H,Y) ∈ p ++ [(H,Y)] := List.mem_append_right _ (List.mem_cons_self ..)
  have hu : U ⊆ H := (hd.passage.mem he).1
  have hy : H ⊆ Y := (hd.passage.mem he).2.1.1
  have hmin := hr.minOn (hd.min_before ho hl (hr.separates hs) he)
  have hsave := hr.minOn (hd.min_end ho hl (hr.separates hs))
  have hg := h.group a ⟨(H,Y),he,rfl⟩
  have hfree : Y \ U ⊆ Pᶜ :=
    (hr.passage.mp hd.passage).free (fun _ hp => Permitted.free hp)
  obtain ⟨Λ,w,ho',ha,hsmall⟩ := a.packing
  have hm := a.marking
  have hc := hg.contacts hm.connected hm.charges ho' a.priority ha hsmall hmin
    (hs.restrict Subset.rfl hy) (by rwa [union_sdiff_of_subset hy]) disjoint_sdiff_self_right
    ((sdiff_subset_sdiff hy Subset.rfl).trans hfree)
  have hf := hm.center_exceptions ho he hsave hs a.small (h.gap a (hd.passage.lower_gap he))
  obtain ⟨D,Q,i,σ,τ,f,⟨R⟩,hmap,hface⟩ := a.planar
  let _ : Fintype D := i
  apply hc.uniform R hmap hm.connected hface hu disjoint_sdiff_self_right hg.spans hg.nonempty
    _ hf
  · intro E hE
    rw [union_comm,sdiff_union_sdiff_cancel hy hu] at hE
    exact hsave.all_exits hm.charges hs hE
  · rw [union_sdiff_of_subset hy]
    exact h.shores a hd.proper

end Planar.Sweep
end

-- Planar.SweepTrackCrossing
section
/-!
# A nontrivial crossing with its surrounding order

The tracked witnesses include the last group, the peak step and
the two exterior pieces of the fixed reference. This data is used
only in the completeness proof of a round.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

omit [Fintype V] in
theorem Model.Passage.last {M : Model V R}
    (h : M.Passage U Y p) (hn : 0 < p.length) :
    ∃ H, (H,Y) ∈ p := by
  induction h with
  | nil => simp at hn
  | @cons S X Y p he hp hq ih =>
    cases hq with
    | nil => exact ⟨_,List.mem_cons_self ..⟩
    | cons hxy hperm hu =>
      obtain ⟨H,hh⟩ := ih (Nat.succ_pos _)
      exact ⟨H,List.mem_cons_of_mem _ hh⟩

omit [Fintype V] in
theorem Model.Passage.last_split {M : Model V R} (h : M.Passage U Y p)
    (he : (H,Y) ∈ p) : ∃ q, p = q ++ [(H,Y)] ∧ M.Passage U H q := by
  obtain ⟨q,r,hq,h₁,h₂⟩ := h.split_step he
  exact ⟨q,by rwa [h₂.empty_of_same] at hq,h₁⟩

structure TrackedCrossing (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (l : List V) (fs : List (Finset V)) (K : ℕ) (P : Finset V)
    (s : Bool) (β : Refined) (L N U H Y : Finset V) (p q r : List (Step V))
    (e : Step V) : Prop where
  conditions : Conditions es ds masks c l K P
  track : Track es ds masks c l fs K P s β L N U Y q
  band : MarkedBand es ds masks c l fs K P s β L N U Y (p ++ q ++ r)
  left : (chronology es ds masks c Pᶜ l s).Passage L U p
  right : (chronology es ds masks c Pᶜ l s).Passage Y N r
  departure : (chronology es ds masks c Pᶜ l s).Departure U Y q
  last : (H,Y) ∈ q
  peak : (chronology es ds masks c Pᶜ l s).Peak q e
  long : 2 ≤ q.length
  center : CentralCut es ds U H (Y \ H)

theorem Track.crossing (h : Track es ds masks c l fs K P s β L N U Y q)
    (a : Conditions es ds masks c l K P)
    (hd : (chronology es ds masks c Pᶜ l s).Departure U Y q)
    (hlen : 2 ≤ q.length) :
    ∃ H p r e, TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e := by
  obtain ⟨H,he⟩ := hd.passage.last hd.length_pos
  obtain ⟨p,r,hp,hr,hb⟩ := h.band
  obtain ⟨e,hk⟩ := hd.passage.peak (fun he => hd.proper.2 (subset_of_eq he.symm))
    (make_keys ds es _ a.marking.listed s U Y)
  refine ⟨H,p,r,e,a,h,hb,hp,hr,hd,he,hk,hlen,?_⟩
  obtain ⟨_,rfl,_⟩ := hd.passage.last_split he
  exact h.center a hd

namespace TrackedCrossing

variable (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
include h

theorem upper : H ⊆ Y := (h.departure.passage.mem h.last).2.1.1

theorem lower : U ⊂ H := by
  refine ⟨h.center.start,fun hh => ?_⟩
  have he := Subset.antisymm h.center.start hh
  obtain ⟨u,he',hu⟩ := h.departure.passage.last_split h.last
  rw [← he] at hu
  have hn := h.long
  rw [he',hu.empty_of_same] at hn
  simp at hn

theorem key : (marked es ds masks c Pᶜ).key e < β :=
  ((make_refines ds es _ l s).under h.departure.passage).mp h.track.frame.under _ h.peak.mem

theorem optimum : (chronology es ds masks c Pᶜ l s).FixedOpt L N (p ++ q ++ r) :=
  h.band.oriented.parent.fixedOpt

end TrackedCrossing

end Planar.Sweep
end

-- Planar.SweepTrackCases
section
/-!
# All three child references

The held call and the full left call have a common outer anchor.
The opposite full call is the same construction at the reversed
peak. Each resulting interval is active for a new marked search.
-/

namespace Planar.Sweep

open Finset Demand

variable {V R : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z : Finset V} {p q r u v : List (Step V)} {β : Refined} {K : ℕ}
  {fs : List (Finset V)} {e : Step V}

theorem Model.Peak.flip (h : (chronology es ds masks c Pᶜ l s).Peak q e)
    (hp : (chronology es ds masks c Pᶜ l s).Passage U Y q) :
    (chronology es ds masks c Pᶜ l (!s)).Peak (revPass q) (revStep e) := by
  have href := reverse_sign (es := es) (ds := ds) (masks := masks)
    (c := c) (A := Pᶜ) (l := l) (s := s)
  refine ⟨h.reverse.mem,?_⟩
  intro b hb hne
  unfold Model.key
  rw [← href.step (hp.reverse.mem hb).2.1.1,← href.step (hp.reverse.mem h.reverse.mem).2.1.1]
  exact h.reverse.greatest b hb hne

namespace TrackedCrossing

variable (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
include h

theorem left_calls :
    let M := chronology es ds masks c Pᶜ l s
    ∃ Z X, M.Anchor L U e.1 Z X (M.key e) p ∧
      Active es ds masks c fs K P (Model.child Yᶜ U) (Model.child Yᶜ X)
        (childCap es ds masks c P U Yᶜ e) ∧
      Active es ds masks c fs K P (Model.child Hᶜ U) (Model.child Hᶜ X)
        (childCap es ds masks c P U Hᶜ e) := by
  intro M
  have ha := h.conditions
  have hq := h.departure.passage
  have hg := ((hq.lower_gap h.last).prepend h.left).append h.right
  have hb := h.band.limit hg h.center.start h.upper
  obtain ⟨Z,X,hs,hf,hr⟩ := h.band.child ha h.left (.inl h.departure) h.right h.peak
    h.key h.departure.proper h.long
  obtain ⟨W,T,ht,hg',hr'⟩ := hb.child ha h.left (.inl h.departure) h.right h.peak
    h.key h.lower h.long
  have hh := hq.mem h.peak.mem
  have hsep := (make_refines ds es _ l s).separates
    (h.band.oriented.separates ha.marking ha.nonempty)
  have he := hs.same ht (hsep.restrict Subset.rfl (hh.2.1.1.trans
    (hh.2.2.1.trans h.right.subset)))
  subst T
  have hy : H ∪ (Y \ H) = Y := union_sdiff_of_subset h.upper
  have he' : AnchoredShore es ds U (H ∪ (Y \ H))ᶜ X := by rwa [hy]
  refine ⟨Z,X,hs,⟨hr,?_⟩,hr',h.center.change_held he' hg'.fixed⟩
  simpa only [hy] using h.center.change_left he'

theorem right_call :
    let M := chronology es ds masks c Pᶜ l (!s)
    ∃ Z X, M.Anchor Nᶜ Yᶜ (revStep e).1 Z X (M.key (revStep e)) (revPass r) ∧
      Active es ds masks c fs K P (Model.child U Yᶜ) (Model.child U X)
        (childCap es ds masks c P Yᶜ U (revStep e)) := by
  intro M
  have hb := h.band.reverse
  rw [revPass_append,revPass_append,← List.append_assoc] at hb
  have hc : M.Crossing Yᶜ Uᶜ (revPass q) := by
    right
    rw [compl_compl,compl_compl,revPass_revPass]
    have hr := reverse_sign (es := es) (ds := ds) (masks := masks)
      (c := c) (A := Pᶜ) (l := l) (s := !s)
    rw [Bool.not_not] at hr
    exact hr.reverse_id.same_departure h.departure
  have he := h.peak.flip h.departure.passage
  have hk : (marked es ds masks c Pᶜ).key (revStep e) < β :=
    (refined_reverse ds es _ e.1 e.2).trans_lt h.key
  have hlen : 2 ≤ (revPass q).length := by simpa [revPass] using h.long
  obtain ⟨Z,X,hs,hf,hr⟩ := hb.child h.conditions h.right.flip hc h.left.flip he hk
    (compl_ssubset_compl.mpr h.departure.proper) hlen
  rw [compl_compl] at hf hr
  have hy : H ∪ (Y \ H) = Y := union_sdiff_of_subset h.upper
  have he' : AnchoredShore es ds (H ∪ (Y \ H))ᶜ U X := by rwa [hy]
  exact ⟨Z,X,hs,hr,by simpa only [hy] using h.center.change_right he'⟩

end TrackedCrossing

end Planar.Sweep
end

-- Planar.SweepReadTrace
section
/-!
# A recovered initialSegment retains the true requests

Every enlarged least gain is accompanied by its occurrence in the
original child reference. The latter is what puts the necessary
movement list in the table at the preceding round.
-/

namespace Planar.Sweep.Table

open Finset

variable {α R : Type*} [DecidableEq α] [LinearOrder R]
  {M : Model α R} {cap : R → Prop}
  {L N A S T X Y : Finset α} {p q : List (Step α)}

inductive Recovery (M : Model α R) (cap : R → Prop) (L N A : Finset α) :
    Finset α → Finset α → List (Step α) → Prop
  | nil (S : Finset α) : Recovery M cap L N A S S []
  | cons {S U T : Finset α} {p q : List (Step α)} :
      Trace M cap L N S U p → M.LeastGain S N U p → M.LeastGain S A U p →
      Recovery M cap L N A U T q → Recovery M cap L N A S T (p ++ q)

theorem recoverTrace (h : M.GainChain N cap S T p) (ht : Trace M cap L N S T p)
    (hp : M.GainChain N cap L S q)
    (hr : ∀ ⦃X Y a b⦄, (∃ e ∈ p, e.1 = X) → M.GainChain N cap L X a →
      M.LeastGain X N Y b → M.Under cap b → M.LeastGain X A Y b) :
    Recovery M cap L N A S T p := by
  induction h generalizing q with
  | nil => exact .nil _
  | @cons s u t p r hg hb hc ih =>
    obtain ⟨hl,hu⟩ := ht.parts hg.passage hc.passage
    have hs : ∃ e ∈ p, e.1 = s := by
      rcases hg.passage.start.next with he | hh
      · exact (hg.departure.proper.2 (subset_of_eq he.symm)).elim
      · exact hh
    obtain ⟨e,he,he'⟩ := hs
    refine .cons hl hg (hr ⟨e,List.mem_append_left _ he,he'⟩ hp hg hb)
      (ih hu (hp.snoc hg hb) ?_)
    rintro X Y a b ⟨e,he,he'⟩
    exact hr ⟨e,List.mem_append_right _ he,he'⟩

end Planar.Sweep.Table
end

-- Planar.SweepReadPreserve
section
/-!
# Reading a whole auxiliary initialSegment

A common lower bound on adjusted prices at the earlier gaps suffices
for exact recovery through the requested endpoint. For a terminal
initialSegment this bound follows from the minimum at its endpoint.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

variable {T Y V R : Finset α} {θ : Refined}

theorem Portion.trace (hp : Portion es ds perm l t U O X e S p) :
    Table.Trace (make ds es perm l t) (auxTest (refined ds es perm) U O e)
      (child O U) (child O X) (child O U) S p := by
  obtain ⟨W,q,r,hr⟩ := hp.rest
  obtain ⟨T,ht,hq⟩ := hr.chain.passage.split
  have := ht.endpoint hp.chain.passage
  subst T
  exact ⟨W,[],q,r,hr,.nil _,ht,hq⟩

namespace ReadSide

variable (h : ReadSide es ds perm P l s L N U O X e)
include h

theorem preserve (hp : Portion es ds perm l t U O X e S p)
    (hb : ReadBase (refined ds es perm) β L N X Y D θ)
    (ho : Y ⊆ O) (hk : (refined ds es perm).key e < β)
    (hh : ∀ a ∈ p, θ ≤ (refined ds es perm).adjusted U O a.1)
    (hz : Z ⊆ O) (hi : Independent es ds U (child O U) (O \ Z)) :
    Table.Recovery (make ds es perm l t) (auxTest (refined ds es perm) U O e)
      (child O U) (child O X) (Pᶜ \ Z) (child O U) S p := by
  refine Table.recoverTrace hp.chain hp.trace (.nil _) ?_
  rintro A B a b ⟨w,hw,rfl⟩ hc hg hu
  have href := make_refines ds es perm l t
  have hs : Position (refined ds es perm) U O X e w.1 :=
    ⟨hc.upper h.start,href.supported (hc.supported (make_laws ds es h.hered l t)
      (href.separates h.sep_child))⟩
  exact h.recovery hs (hb.covers ho) hb.free hz hi (hb.valid hk (hh w hw)) hg hu

theorem terminal (hp : Run es ds perm l t U O X e S p q)
    (hb : ReadBase (refined ds es perm) β L N X Y D θ)
    (ho : Y ⊆ O) (hk : (refined ds es perm).key e < β)
    (hh : θ ≤ (refined ds es perm).adjusted U O S)
    (hz : Z ⊆ O) (hi : Independent es ds U (child O U) (O \ Z)) :
    Table.Recovery (make ds es perm l t) (auxTest (refined ds es perm) U O e)
      (child O U) (child O X) (Pᶜ \ Z) (child O U) S p := by
  refine h.preserve hp.portion hb ho hk ?_ hz hi
  intro a ha
  obtain ⟨h₁,h₂,h₃,_⟩ := hp.chain.passage.mem ha
  exact hh.trans (((refined ds es perm).adjusted_le U O).mpr
    ((h.position hp.portion).supported.2.le h₁ (h₂.1.trans h₃)))

end ReadSide

end Planar.Sweep
end
