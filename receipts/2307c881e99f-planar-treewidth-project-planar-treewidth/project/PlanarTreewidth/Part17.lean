import PlanarTreewidth.Part16

/-!
# Contact and sector costs
-/

set_option linter.unusedSectionVars false

-- Planar.SweepRimVisible
section
/-!
# Older joined networks visible from shared ordinary components

Assign each visible network a neighboring ordinary component.
One component can receive at most ten assignments from networks with
both contacts. The matching estimate bounds the number of recipients
that have an ordinary exit to the held group. This argument uses no
component bound on the older center.
-/

namespace Planar.Sweep

open Finset Demand RimDrawing

variable {V Q : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {K U O B F T Y G A X Z : Finset V} {p : Finset V → Prop}

theorem Rooted.visible (h : Rooted es ds K U O B F T Z)
    (R : RimDrawing es ds Q)
    (hg : Spans es G) (hg₁ : Disjoint G Z) (hy : Disjoint Y Z) (hg₂ : Disjoint G Y)
    (hbad : Few es Y (fun E => p E ∧ ¬ Links es E G) 6) :
    Few (joins es ds U O) K (fun X => ∃ E, Component es E Y ∧ p E ∧ Links es X E) 167 := by
  classical
  have hh : Few (joins es ds U O) K (fun X => Paired es ds U B F X ∧
      ∃ E, Component es E Y ∧ p E ∧ Links es X E) 160 := by
    intro t ht
    choose f hf hp he using (fun i : t => (ht _ i.property).2.2)
    let u := t.attach.image f
    have hu (E) (hE : E ∈ u) : ∃ i : t, f i = E := by
      obtain ⟨i,_,hh⟩ := mem_image.mp hE
      exact ⟨i,hh⟩
    have hc (E) (hE : E ∈ u) : Component es E Y ∧ p E := by
      obtain ⟨i,rfl⟩ := hu E hE
      exact ⟨hf i,hp i⟩
    let s := u.filter fun E => Links es E G
    have hs (i : s) := mem_filter.mp i.property
    have hs' : s.card ≤ 10 := by
      by_cases hn : s.Nonempty
      swap
      · simp [not_nonempty_iff_eq_empty.mp hn]
      choose g hg' using (fun i : s => hu _ (hs i).1)
      have hi : Function.Injective (fun i : s => (g i).val) := by
        intro i j hij
        exact Subtype.ext ((hg' i).symm.trans ((congrArg f (Subtype.ext hij)).trans (hg' j)))
      obtain ⟨E,hE⟩ := hn
      have hG := (hs ⟨E,hE⟩).2.symm.nonempty_left
      rw [← Fintype.card_coe]
      apply h.matching R hg hG hg₁ hy hg₂ hi Subtype.val_injective
        (fun i => (ht _ (g i).property).1) (fun i => (hc _ (hs i).1).1)
        (fun i => (ht _ (g i).property).2.1) _ (fun i => (hs i).2)
      intro i
      exact hg' i ▸ he (g i)
    have hbad' : (u.filter fun E => ¬ Links es E G).card ≤ 6 := by
      apply hbad
      intro E hE
      obtain ⟨hE,hne⟩ := mem_filter.mp hE
      exact ⟨(hc E hE).1,(hc E hE).2,hne⟩
    have hcard : u.card ≤ 16 := by
      have := card_filter_add_card_filter_not (s := u) (fun E => Links es E G)
      unfold s at hs'
      omega
    apply le_trans _ (Nat.mul_le_mul_right 10 hcard)
    apply Few.indexed (t := u) (fun E hE => h.one R
      (hy.mono_left (hc E hE).1.subset) (hc E hE).1.connected (hc E hE).1.nonempty)
    intro X hX
    exact ⟨(ht X hX).1,f ⟨X,hX⟩,mem_image.mpr ⟨⟨X,hX⟩,mem_attach _ _,rfl⟩,
      (ht X hX).2.1,he ⟨X,hX⟩⟩
  apply hh.combine h.exceptions
  intro X _ hx
  by_cases hp : Paired es ds U B F X
  · exact .inl ⟨hp,hx⟩
  · exact .inr hp

end Planar.Sweep
end

-- Planar.SweepRimShared
section
/-!
# Shared ordinary components and their neighboring exterior classes

Keep the ordinary components outside C that meet both A and J. A
joined exterior class is visible if it has an ordinary edge to their
union. The older two-root estimate and the dual overlap bound now
give a uniform number of visible exterior classes.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D Q : Type} [DecidableEq V] {es js : Edges V} {ds : Charges V}
  {Z X Y K A B C J G S O E U F T : Finset V}

noncomputable def shared (es : Edges V) (Y A J : Finset V) :=
  (visits es Y A ∩ visits es Y J).biUnion id

theorem shared_subset : shared es Y A J ⊆ Y :=
  selection_subset (inter_subset_left.trans visits_subset)

theorem shared_closed : ¬ Links es (shared es Y A J) (Y \ shared es Y A J) :=
  selection_closed (inter_subset_left.trans visits_subset)

theorem mem_shared {x : V} :
    x ∈ shared es Y A J ↔
      ∃ E, Component es E Y ∧ ¬ Disjoint E A ∧ ¬ Disjoint E J ∧ x ∈ E := by
  simp only [shared,mem_biUnion,mem_inter,mem_visits,id_eq]
  exact ⟨fun ⟨E,⟨⟨h,h₁⟩,_,h₂⟩,hx⟩ => ⟨E,h,h₁,h₂,hx⟩,
    fun ⟨E,h,h₁,h₂,hx⟩ => ⟨E,⟨⟨h,h₁⟩,h,h₂⟩,hx⟩⟩

theorem Links.shared (h : Links es X (Planar.Sweep.shared es Y A J)) :
    ∃ E, Component es E Y ∧ ¬ Disjoint E A ∧ ¬ Disjoint E J ∧ Links es X E := by
  obtain ⟨e,he,h|h⟩ := h
  · obtain ⟨E,hE,h₁,h₂,hh⟩ := mem_shared.mp h.2
    exact ⟨E,hE,h₁,h₂,e,he,.inl ⟨h.1,hh⟩⟩
  · obtain ⟨E,hE,h₁,h₂,hh⟩ := mem_shared.mp h.2
    exact ⟨E,hE,h₁,h₂,e,he,.inr ⟨h.1,hh⟩⟩

noncomputable def visible (es js : Edges V) (K Z : Finset V) := by
  classical
  exact ((components js K).filter (fun E => Links es E Z)).biUnion id

theorem visible_subset : visible es js K Z ⊆ K := by
  classical
  exact selection_subset (filter_subset _ _)

theorem visible_count {n : ℕ} (h : Few js K (fun E => Links es E Z) n) :
    (components js (visible es js K Z)).card ≤ n := by
  classical
  rw [visible,selection_eq (filter_subset _ _)]
  exact Few.filter.mp h

theorem visible_closed :
    ¬ Links es Z (K \ visible es js K Z) := by
  classical
  rintro ⟨e,he',hh|hh⟩
  · obtain ⟨hK,hv⟩ := mem_sdiff.mp hh.2
    obtain ⟨D,hD,ha⟩ := Component.covers js hK
    exact hv (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨mem_components.mpr hD,
      e,he',.inr ⟨ha,hh.1⟩⟩,ha⟩)
  · obtain ⟨hK,hv⟩ := mem_sdiff.mp hh.2
    obtain ⟨D,hD,ha⟩ := Component.covers js hK
    exact hv (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨mem_components.mpr hD,
      e,he',.inl ⟨ha,hh.1⟩⟩,ha⟩)

end Planar.Sweep
end

-- Planar.SweepRimTagCount
section
/-!
# Counting distinct labels on specified shores

Labels constant on ordinary components propagate through an ordinary
closure. To bound a family attached by ordinary edges, only components
without any such edge need an additional label.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D I : Type} [DecidableEq V] [DecidableEq I] {es : Edges V}
  {X Y K : Finset V} {x y : V} {f : V → I} {t : Finset (Finset V)}

theorem component_labels (ht : t ⊆ components es X)
    (hf : ∀ C ∈ t, ∀ x ∈ C, ∀ y ∈ C, f x = f y) :
    ((t.biUnion id).image f).card ≤ t.card := by
  let g (i : t) := f (mem_components.mp (ht i.property)).nonempty.choose
  have hh : (t.biUnion id).image f ⊆ t.attach.image g := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨C,hC,hx'⟩ := mem_biUnion.mp hx
    exact mem_image.mpr ⟨⟨C,hC⟩,mem_attach _ _,hf C hC _
      (mem_components.mp (ht hC)).nonempty.choose_spec _ hx'⟩
  exact (card_le_card hh).trans (card_image_le.trans_eq (card_attach ..))

def Consistent (es : Edges V) (X : Finset V) (f : V → I) :=
  ∀ e ∈ es, e.1 ∈ X → e.2 ∈ X → f e.1 = f e.2

omit [DecidableEq I] [DecidableEq V] in
theorem Consistent.mono (h : Consistent es X f) (hy : Y ⊆ X) :
    Consistent es Y f := fun _ he h₁ h₂ => h _ he (hy h₁) (hy h₂)

omit [DecidableEq I] in
theorem Consistent.same (h : Consistent es X f) (hc : Component es K X)
    (hx : x ∈ K) (hy : y ∈ K) : f x = f y := hc.connected.constant hx hy (h.mono hc.subset)

theorem Consistent.count (h : Consistent es X f) :
    (X.image f).card ≤ (components es X).card := by
  have hh := component_labels (es := es) (X := X) Subset.rfl (f := f)
    (fun _ hc _ hx _ hy => h.same (mem_components.mp hc) hx hy)
  rwa [(components_partition _ _).2] at hh

theorem Consistent.attached {n : ℕ} (h : Consistent es (X ∪ Y) f)
    (hf : Few es X (fun C => ¬ Links es C Y) n) :
    ((X ∪ Y).image f).card ≤ (Y.image f).card + n := by
  classical
  let t := (components es X).filter (fun C => ¬ Links es C Y)
  have ht : t ⊆ components es X := filter_subset _ _
  have hx := h.mono (show X ⊆ X ∪ Y from subset_union_left)
  have hh : (X ∪ Y).image f ⊆ Y.image f ∪ (t.biUnion id).image f := by
    intro a ha
    obtain ⟨x,hx',rfl⟩ := mem_image.mp ha
    rcases mem_union.mp hx' with hX | hY
    swap
    · exact mem_union_left _ (mem_image_of_mem f hY)
    obtain ⟨C,hC,hc⟩ := Component.covers es hX
    by_cases hn : Links es C Y
    swap
    · exact mem_union_right _ (mem_image_of_mem f
        (mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨mem_components.mpr hC,hn⟩,hc⟩))
    obtain ⟨e,he,h'|h'⟩ := hn
    · exact mem_union_left _ (mem_image.mpr ⟨_,h'.2,
        (h e he (mem_union_left _ (hC.subset h'.1)) (mem_union_right _ h'.2)).symm.trans
          (hx.same hC h'.1 hc)⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨_,h'.2,
        (h e he (mem_union_right _ h'.2) (mem_union_left _ (hC.subset h'.1))).trans
          (hx.same hC h'.1 hc)⟩)
  exact (card_le_card hh).trans ((card_union_le ..).trans (Nat.add_le_add_left
    ((component_labels ht (f := f) (fun _ hc _ h₁ _ h₂ =>
      hx.same (mem_components.mp (ht hc)) h₁ h₂)).trans (Few.filter.mp hf)) _))

end Planar.Sweep
end

-- Planar.SweepRimTagBound
section
/-!
# Branch count after tying a selected set of sites

The chosen set K is entirely on one side of the cut. In each face
the spokes to K are retained. The labels of its ordinary sites then
agree along any allowed joins within K.
-/

namespace Planar.Sweep.Stellation

open Finset Demand Equiv Rotation Interface
open scoped Classical

variable {V D : Type} [Fintype D] [DecidableEq V]
  {σ τ : Perm D} {v : D → V} {es : Edges V} {ds : Charges V}
  (h : RotationMap es σ τ v) {p : D → Prop} {W K U O X : Finset V}

theorem rim_tag {q : Face σ τ} {x y : V}
    (hp : ∀ d, p d ↔ v d ∈ K) (hk : K ⊆ W)
    (hx : x ∈ rim v q) (hy : y ∈ rim v q) (h₁ : x ∈ K) (h₂ : y ∈ K) :
    tag h p W True x = tag h p W True y := by
  obtain ⟨d,hd,rfl⟩ := mem_rim.mp hx
  obtain ⟨e,he,rfl⟩ := mem_rim.mp hy
  rw [spoke_tag h p W True ((hp d).mpr h₁) (iff_true_intro (hk h₁)),
    spoke_tag h p W True ((hp e).mpr h₂) (iff_true_intro (hk h₂))]
  apply Quotient.sound
  apply orb_in_conn
  apply (orb_vertex σ τ h.vertices ..).mpr
  exact congrArg Sum.inr (hd.trans he.symm)

theorem joined_tag [Fintype V] (hf : Facial es ds (σ * τ) v)
    (hp : ∀ d, p d ↔ v d ∈ K) (hk : K ⊆ W) (U O : Finset V) :
    Consistent (joins es ds U O) K (tag h p W True) := by
  intro e he hx hy
  have hh : e.1 ∈ W ↔ e.2 ∈ W := iff_of_true (hk hx) (hk hy)
  rcases mem_joins.mp he with he | ⟨E,hE,hx',hy',_⟩
  · exact same_tag h p W True e he hh
  rcases (hf E hE).2 with ⟨⟨a,b⟩,he,rfl⟩ | ⟨q,rfl⟩
  · simp only [mem_insert,mem_singleton] at hx' hy'
    rcases hx' with h₁|h₁ <;> rcases hy' with h₂|h₂ <;> rw [h₁,h₂] at hh ⊢
    all_goals first | rfl | exact same_tag h p W True (a,b) he hh |
      exact (same_tag h p W True (a,b) he hh.symm).symm
  · exact rim_tag h hp hk hx' hy' hx hy

omit [DecidableEq V] in
theorem tag_consistent (p : D → Prop) (W : Finset V) :
    Consistent es W (tag h p W True) :=
  fun e he hx hy => same_tag h p W True e he (iff_of_true hx hy)

theorem tag_complement [Fintype V] (p : D → Prop) (W : Finset V) :
    Consistent es Wᶜ (tag h p W True) :=
  fun e he hx hy => same_tag h p W True e he (iff_of_false (mem_compl.mp hx) (mem_compl.mp hy))

omit [DecidableEq V] in
theorem tag_bound [Fintype V] (hp : ∀ d, p d → v d ∈ W) :
    branchDegree (walk σ h.inv p) (sectorDual σ h.inv p v W True) ≤
      4 * (univ.image (tag h p W True)).card := by
  let t := univ.image (tag h p W True)
  let f := fun i : t => i.val.out
  rw [← Fintype.card_coe]
  apply labelled_bound (f := f) (partial_inv h.inv p) (shade σ τ v W True)
    (partial_flat h.inv h.flat p) (shade_vertex h.vertices W True)
  intro z hz
  have hm := (moved_dual (partial_inv h.inv p) (shade σ τ v W True) z).mpr hz
  have hnone := ((moved_sector h.inv (p := p) (v := v) (W := W) (b := True)
    (fun d hd => iff_true_intro (hp d hd)) σ z).mp hm).1
  obtain ⟨d,o⟩ := z
  change o = none at hnone
  subst o
  let i : t := ⟨_,mem_image_of_mem _ (mem_univ (v d))⟩
  exact ⟨i,Quotient.exact ((old_tag h p W True d).trans (Quotient.out_eq i.val).symm)⟩

end Planar.Sweep.Stellation
end

-- Planar.SweepRimTagShore
section
/-!
# Extending two disjoint prescribed regions to a binary cut

Close the first region while avoiding the second. Every ordinary
component of either side now carries a label already present at
a prescribed site on its own side, unless the second region was empty.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D I : Type} [DecidableEq V] [DecidableEq I] {es : Edges V}
  {X Y K : Finset V} {x y : V} {f : V → I}

theorem Consistent.reaches (h : Consistent es X f)
    (hh : ∀ C, Component es C X → ¬ Disjoint C Y) : X.image f ⊆ Y.image f := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨C,hC,hx'⟩ := Component.covers es hx
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp (hh C hC)
  exact mem_image.mpr ⟨y,hy',h.same hC hy hx'⟩

theorem Consistent.closure (h : Consistent es (shore es X Y) f) :
    (shore es X Y).image f ⊆ Y.image f := by
  apply h.reaches
  intro C hc hn
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨D,hD,hx',hY⟩ := mem_shore.mp (hc.subset hx)
  exact hY (hn.mono_left (hD.connected.trapped (hD.on_shore hY) hc.closed ⟨x,hx',hx⟩))

variable [Fintype V]

theorem Consistent.both (hc : Connects es)
    (h : Consistent es (shore es Xᶜ Y) f)
    (h' : Consistent es (shore es Xᶜ Y)ᶜ f) :
    (univ.image f).card ≤ (Y.image f).card + (X.image f).card + 1 := by
  let W := shore es Xᶜ Y
  have hw : (W.image f).card ≤ (Y.image f).card := card_le_card h.closure
  have ho : (Wᶜ.image f).card ≤ (X.image f).card + 1 := by
    by_cases hn : X.Nonempty
    · exact (card_le_card (h'.reaches (fun _ hd => hd.hits_opposite hc hn))).trans
        (Nat.le_succ _)
    · have h₁ : Few es Wᶜ (fun _ => True) 1 := by
        apply Few.one
        intro C D hc' hd' _ _
        have hh (C) (hC : Component es C Wᶜ) : Component es C univ := by
          have he : ¬ Links es C W := by
            intro he
            have hh : C ⊆ Xᶜ \ W := fun x hx => mem_sdiff.mpr
              ⟨mem_compl.mpr (fun h => hn ⟨x,h⟩),mem_compl.mp (hC.subset hx)⟩
            exact shore_closed (he.symm.mono Subset.rfl hh)
          have hu : Wᶜ = univ \ W := by ext x; simp
          rw [hu] at hC
          exact hC.extend he
        exact Few.eq (Few.meeting (spans_univ hc) Subset.rfl) (hh C hc') (hh D hd')
          (not_disjoint_iff.mpr ⟨_,hc'.nonempty.choose_spec,mem_univ _⟩)
          (not_disjoint_iff.mpr ⟨_,hd'.nonempty.choose_spec,mem_univ _⟩)
      exact h'.count.trans ((Few.all.mp h₁).trans (by omega))
  have hu : univ.image f = W.image f ∪ Wᶜ.image f := by rw [← image_union,union_compl]
  rw [hu]
  exact (card_union_le ..).trans (by omega)

end Planar.Sweep
end

-- Planar.SweepRimTie
section
/-!
# A compressed binary cut

One prescribed region has a bounded ordinary component count. The
other region uses at most 167 joined classes in K, at most seven
ordinary components in B and at most six unattached components.
Retaining just the spokes to K bounds the total number of branching
occurrences while preserving all sectors away from K.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface Stellation

variable {V D I : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {X Y K A B : Finset V}

structure Tied (es : Edges V) (ds : Charges V) (A K B : Finset V) : Prop where
  few : ∃ U O, (components (joins es ds U O) K).card ≤ 167
  ordinary : (components es B).card ≤ 7
  attached : Few es A (fun C => ¬ Links es C (K ∪ B)) 6

theorem Tied.count [DecidableEq I] {f : V → I} (h : Tied es ds A K B)
    (hc : Consistent es (A ∪ (K ∪ B)) f)
    (hj : ∀ U O, Consistent (joins es ds U O) K f) :
    ((A ∪ (K ∪ B)).image f).card ≤ 180 := by
  obtain ⟨U,O,hn⟩ := h.few
  have hh := (hj U O).count.trans hn
  have hb := (hc.mono (show B ⊆ A ∪ (K ∪ B) from
    subset_union_right.trans subset_union_right)).count.trans h.ordinary
  have ha := hc.attached h.attached
  have hkb := card_union_le (K.image f) (B.image f)
  rw [← image_union] at hkb
  omega

variable [Fintype D] {σ τ : Perm D} {v : D → V}

theorem Tied.cut (h : Tied es ds A K B)
    (hm : RotationMap es σ τ v) (hc : Connects es) (hf : Facial es ds (σ * τ) v)
    (hd : Disjoint (A ∪ (K ∪ B)) X) (hx : (components es X).card ≤ 13) :
    ∃ W, A ∪ (K ∪ B) ⊆ W ∧ X ⊆ Wᶜ ∧
      let p := fun d => v d ∈ K
      branchDegree (walk σ hm.inv p) (sectorDual σ hm.inv p v W True) ≤ 776 := by
  classical
  let W := shore es Xᶜ (A ∪ (K ∪ B))
  have hs : A ∪ (K ∪ B) ⊆ W := subset_shore (fun _ hx => mem_compl.mpr (disjoint_left.mp hd hx))
  have hk : K ⊆ W := subset_union_left.trans (subset_union_right.trans hs)
  let p := fun d => v d ∈ K
  let f := tag hm p W True
  have h₁ : Consistent es W f := tag_consistent hm p W
  have h₂ : Consistent es Wᶜ f := tag_complement hm p W
  have h₃ := h.count (h₁.mono hs) (joined_tag hm hf (fun _ => Iff.rfl) hk)
  have h₄ := (h₂.mono (show X ⊆ Wᶜ from shore_opposite)).count.trans hx
  have h₅ : (univ.image f).card ≤ 194 := (Consistent.both hc h₁ h₂).trans (by omega)
  exact ⟨W,hs,shore_opposite,(tag_bound hm (p := p) (fun _ hd => hk hd)).trans
    (Nat.mul_le_mul_left 4 h₅)⟩

end Planar.Sweep
end

-- Planar.SweepRimSharedSides
section
/-!
# Restricting the two interior sides to shared components

A component of a side inside the shared region is a whole ordinary
component of that side. The exceptional-component bounds therefore
persist when only visible exterior classes are kept.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D Q : Type} [DecidableEq V] {es js : Edges V} {ds : Charges V}
  {Z X Y K A B C J G S O E U F T : Finset V} {n : ℕ}

theorem Component.restrict_closed (he : Component es E (X ∩ Z))
    (hX : X ⊆ Y) (hz : ¬ Links es Z (Y \ Z)) : Component es E X := by
  refine ⟨he.nonempty,he.subset.trans inter_subset_left,he.connected,?_⟩
  intro hl
  have hh : X \ E ⊆ ((X ∩ Z) \ E) ∪ (Y \ Z) := by
    intro x hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    by_cases hZ : x ∈ Z
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hZ⟩,h'⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hX h,hZ⟩)
  exact hz (((hl.mono Subset.rfl hh).union_right.resolve_left he.closed).mono
    (he.subset.trans inter_subset_right) Subset.rfl)

theorem Few.interior (h : Few es X (fun E => ¬ Links es E B) n)
    (hX : X ⊆ Y) (hz : ¬ Links es Z (Y \ Z))
    (ho : ¬ Links es Z (B \ K)) :
    Few es (X ∩ Z) (fun E => ¬ Links es E K) n := by
  intro t ht
  apply h
  intro E hE
  obtain ⟨he,hn⟩ := ht E hE
  refine ⟨he.restrict_closed hX hz,?_⟩
  intro hl
  have hh : B ⊆ K ∪ (B \ K) := by
    intro x hx
    by_cases h : x ∈ K
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact ho (((hl.mono Subset.rfl hh).union_right.resolve_left hn).mono
    (he.subset.trans inter_subset_right) Subset.rfl)

theorem Few.plain (h : Few es X (fun E => ¬ Links es E B) 6)
    (hX : X ⊆ Y) (hz : ¬ Links es Z (Y \ Z)) (hb : (components es B).card ≤ 7) :
    (components es (X ∩ Z ∪ B)).card ≤ 13 := by
  have ho : ¬ Links es Z (B \ B) := by
    intro he
    have := he.symm.nonempty_left
    simp at this
  have hf := h.interior hX hz ho
  apply Few.all.mp
  apply (Few.touching hb subset_union_right).combine
    (q := fun D => Disjoint D B) (m := 6)
  · apply hf.lift
    intro E hE he
    have he' : Component es E (X ∩ Z) := by
      rw [union_comm] at hE
      exact hE.of_union_right he
    exact ⟨E,he',fun h => hE.closed (h.mono Subset.rfl
      (subset_sdiff.mpr ⟨subset_union_right,he.symm⟩)),Subset.rfl⟩
  · intro E _ _
    exact or_iff_not_imp_left.mpr not_not.mp

end Planar.Sweep
end

-- Planar.SweepRimTiedSides
section
/-!
# Compressing the visible older networks on either exterior side

In a held transition, only six shared ordinary components may lack
an exit to the last group G. In a full transition G is empty. The
same construction makes the enlarged region tied in both cases.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D Q : Type} [DecidableEq V] [Fintype V] {es js : Edges V} {ds : Charges V}
  {Z X Y K A B C J G S O E U F T L P : Finset V}

theorem Rooted.shared_count (h : Rooted es ds K U O B F T (C \ G))
    (R : RimDrawing es ds Q)
    (hg : Spans es G) (hg' : G ⊆ C)
    (hbad : Few es Cᶜ (fun E => ¬ Disjoint E A ∧ ¬ Disjoint E J ∧ ¬ Links es E G) 6) :
    Few (joins es ds U O) K (fun X => Links es X (shared es Cᶜ A J)) 167 := by
  have hg₁ : Disjoint G (C \ G) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hy : Disjoint Cᶜ (C \ G) :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp h (mem_sdiff.mp h').1
  have hg₂ : Disjoint G Cᶜ := disjoint_left.mpr fun _ h h' => mem_compl.mp h' (hg' h)
  have hh : Few es Cᶜ (fun E => (¬ Disjoint E A ∧ ¬ Disjoint E J) ∧ ¬ Links es E G) 6 :=
    hbad.of_imp fun _ _ h => ⟨h.1.1,h.1.2,h.2⟩
  apply (h.visible R hg hg₁ hy hg₂ hh).of_imp
  intro X _ he
  obtain ⟨E,hE,h₁,h₂,hh⟩ := he.shared
  exact ⟨E,hE,⟨h₁,h₂⟩,hh⟩

theorem Few.tie (h : Few es X (fun E => ¬ Links es E (K ∪ B)) 6)
    (hX : X ⊆ Y) (hz : ¬ Links es Z (Y \ Z))
    (hb : (components es B).card ≤ 7)
    (hh : Few (joins es ds U O) K (fun E => Links es E Z) 167) :
    Tied es ds (X ∩ Z) (visible es (joins es ds U O) K Z) B := by
  refine ⟨⟨U,O,visible_count hh⟩,hb,h.interior hX hz ?_⟩
  intro he
  apply visible_closed (js := joins es ds U O) (K := K) (Z := Z)
  apply he.mono Subset.rfl
  intro x hx
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨(mem_union.mp ha).resolve_right (fun h => hb (mem_union_right _ h)),
    fun h => hb (mem_union_left _ h)⟩

end Planar.Sweep
end

-- Planar.SweepRimMerge
section
/-!
# Lifting the exceptional classes through a rebase

A larger old set inherits both contacts from each older class it
contains. A new class lacking a pair of contacts either misses the
preceding center or contains an older exceptional class.
-/

namespace Planar.Sweep

open Finset Demand

variable {V : Type} [DecidableEq V] {es js : Edges V} {ds : Charges V}
  {K U O B F Y G A X Z J : Finset V} {n m : ℕ}

theorem Few.coarsen (he : ∀ e ∈ es, e ∈ js) (h : Few es K (fun C => Disjoint C J) n) :
    Few js K (fun C => Disjoint C J) n := by
  classical
  intro t ht
  have hh (i : t) : ∃ C, Component es C K ∧ C ⊆ i.val := by
    have hc := (ht _ i.property).1
    obtain ⟨x,hx⟩ := hc.nonempty
    obtain ⟨C,hC,hx'⟩ := Component.covers es (hc.subset hx)
    exact ⟨C,hC,(hC.connected.lift he).trapped hC.subset hc.closed ⟨x,hx',hx⟩⟩
  choose f hf hs using hh
  have hi : Function.Injective f := by
    intro i j hij
    obtain ⟨x,hx⟩ := (hf i).nonempty
    apply Subtype.ext
    apply (ht _ i.property).1.same (ht _ j.property).1
    exact fun h => disjoint_left.mp h (hs i hx) (hs j (hij ▸ hx))
  rw [← card_attach,← card_image_of_injective t.attach hi]
  apply h
  intro C hC
  obtain ⟨i,_,rfl⟩ := mem_image.mp hC
  exact ⟨hf i,(ht _ i.property).2.mono_left (hs i)⟩

theorem Contact.mono (h : Contact es ds U X G F) (hx : X ⊆ Y) :
    Contact es ds U Y G F := by
  obtain ⟨D,hd,hx',hg,hf⟩ := h
  exact ⟨D,hd,fun h => hx' (h.mono_right hx),hg,hf⟩

theorem Paired.mono (h : Paired es ds U B F X) (hx : X ⊆ Y) : Paired es ds U B F Y :=
  ⟨h.1.mono hx,h.2.mono hx⟩

variable [Fintype V]

theorem merge_exceptions (hj : J ⊆ K) (hk : Few es K (fun C => Disjoint C J) m)
    (h : Few (joins es ds U O) J (fun C => ¬ Paired es ds U B F C) n) :
    Few (joins es ds U O) K (fun C => ¬ Paired es ds U B F C) (m + n) := by
  have hh : Few (joins es ds U O) K
      (fun C => ¬ Disjoint C J ∧ ¬ Paired es ds U B F C) n := by
    apply h.lift
    intro C hc hp
    obtain ⟨D,hd,hsub⟩ := hc.contains hj hp.1
    exact ⟨D,hd,fun h => hp.2 (h.mono hsub),hsub⟩
  apply (Few.coarsen (ordinary_joins ds U O) hk).combine hh
  intro C _ hc
  by_cases hd : Disjoint C J
  · exact .inl hd
  · exact .inr ⟨hd,hc⟩

end Planar.Sweep
end

-- Planar.SweepRimPrior
section
/-!
# The old shore at the start of a departure

The retained data are two families of ordinary future roots, with
at most six components altogether, and the contacts of all but
three joined classes. A connected old network uses no roots.
Passing to a supported minimum does not increase these numbers.
-/

namespace Planar.Sweep

open Finset Demand

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {K U O B F T Y G A X Z J H : Finset V}

def Prior (es : Edges V) (ds : Charges V) (J F : Finset V) :=
  ∃ U O B A T, B ⊆ F ∧ T ⊆ F ∧ A ⊆ T ∧ Disjoint B T ∧ B ⊆ O ∧ A ⊆ O ∧
    (components es B).card + (components es T).card ≤ 6 ∧
    Few (joins es ds U O) J (fun C => ¬ Paired es ds U B A C) 3

theorem Prior.full (h : Spans (joins es ds U O) J) (F : Finset V) :
    Prior es ds J F := by
  refine ⟨U,O,∅,∅,∅,empty_subset _,empty_subset _,empty_subset _,by simp,empty_subset _,empty_subset _,
    ?_,((Few.all.mpr (connected_count h)).mono (by decide : 1 ≤ 3)).of_imp
      (fun _ _ _ => trivial)⟩
  have hh : Spans es ∅ := by
    intro W hW hw
    exact (not_nonempty_empty (hw.mono hW.1)).elim
  have := connected_count hh
  omega

theorem Prior.held (h : Contacts es ds U H G)
    (hg : Spans es G) (hd : Disjoint H G)
    (hb : G ⊆ F) (ht : (H ∪ G)ᶜ ⊆ T) (ht' : T ⊆ F)
    (hgt : Disjoint G T) (hn : (components es T).card ≤ 5) : Prior es ds (H \ U) F := by
  refine ⟨U,Hᶜ,G,(H ∪ G)ᶜ,T,hb,ht',ht,hgt,
    fun _ h => mem_compl.mpr (fun h' => disjoint_left.mp hd h' h),
    compl_subset_compl.mpr subset_union_left,?_,?_⟩
  · have := connected_count hg
    omega
  · exact h.exceptions.of_imp fun _ hc he h' => he ⟨h.last hc,h'⟩

theorem Prior.rebase (h : Prior es ds J F) (hj : J ⊆ X)
    (hh : ∀ D, Component es D X → ¬ Disjoint D J) : Prior es ds X F := by
  obtain ⟨U,O,B,A,T,hb,ht,ha,hd,h₁,h₂,hn,he⟩ := h
  exact ⟨U,O,B,A,T,hb,ht,ha,hd,h₁,h₂,hn,
    merge_exceptions hj (Few.zero (fun D => hh D)) he⟩

theorem Prior.rooted (h : Prior es ds J F) (hj : J ⊆ K) (hk : K ⊆ Z)
    (hf : F ⊆ Z) (hd : Disjoint K F) (hh : Few es K (fun C => Disjoint C J) 4) :
    ∃ U O B A T, Rooted es ds K U O B A T Z := by
  obtain ⟨U,O,B,A,T,hb,ht,ha,hdt,h₁,h₂,hn,he⟩ := h
  exact ⟨U,O,B,A,T,hk,hb.trans hf,ht.trans hf,ha,hd.mono_right hb,hd.mono_right ht,hdt,
    h₁,h₂,hn,merge_exceptions hj hh he⟩

end Planar.Sweep
end

-- Planar.SweepCentralNetwork
section
/-!
# Joining the full center and its descendants

In either full orientation the center becomes connected after joining
on the permitted faces. Every ordinary component of a subsequent
minimum attaches to this center. The resulting connectivity statement
does not depend on the number of components of the old shore.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es es' : Edges α}
  {ds : Charges α} {perm masks : Finset α → Prop}
  {X Y S O D A B C W U V E H P Q L N T Z G : Finset α}

theorem Spans.of_core (h : Spans es B) (hn : B.Nonempty) (hx : B ⊆ X)
    (hf : ∀ a ∈ X, ∃ E, E ⊆ X ∧ Spans es E ∧ a ∈ E ∧ ¬ Disjoint E B) :
    Spans es X := by
  obtain ⟨D,hd,hsub⟩ := h.component hn hx
  have hh : X ⊆ D := by
    intro a ha
    obtain ⟨E,hE,hsp,ha',hh'⟩ := hf a ha
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hh'
    exact hsp.trapped hE hd.closed ⟨v,hv,hsub hv'⟩ ha'
  rw [Subset.antisymm hh hd.subset]
  exact hd.connected

theorem Model.MinOn.joined (hm : (refined ds es perm).MinOn B X X)
    (hd : ∀ d ∈ ds, Spans es d.1) (hs : (refined ds es perm).Separates B X)
    (hn : B.Nonempty) (hsp : Spans es' B) (he : ∀ e ∈ es, e ∈ es') :
    Spans es' X := by
  apply hsp.of_core hn hm.lower
  intro a ha
  obtain ⟨D,hD,ha'⟩ := Component.covers es ha
  exact ⟨D,hD.subset,hD.connected.lift he,ha',hD.meets_lower hd hm hs⟩

theorem Model.MinOn.all_exits (hm : (refined ds es perm).MinOn U Y Y)
    (hd : ∀ d ∈ ds, Spans es d.1) (hs : (refined ds es perm).Separates U Y)
    (hD : Component es D (Y \ U)) : Links es D U := by
  by_contra hn
  exact (hD.extend hn).meets_lower hd hm hs (subset_sdiff.mp hD.subset).2

variable [Fintype α]

theorem Contacts.joined (h : Contacts es ds U H G)
    (hn : G.Nonempty) (hg : Spans es G) (hh : Disjoint H G) :
    Spans (joins es ds U (H ∪ G)ᶜ) ((H \ U) ∪ G) := by
  have hg' := hg.lift (ordinary_joins ds U (H ∪ G)ᶜ)
  apply hg'.of_core hn subset_union_right
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨C,hC,ha'⟩ := Component.covers (joins es ds U Hᶜ) ha
    have hsub := union_subset_union_left (t := G) hC.subset
    have hsp := hC.connected.lift
      (joins_mono Subset.rfl (compl_subset_compl.mpr (subset_union_left (s₂ := G))))
    have he := (h.last hC).link
    exact ⟨C ∪ G,hsub,hsp.union_link hg' (hh.mono_left (hC.subset.trans sdiff_subset)) he,
      mem_union_left _ ha',fun h' => disjoint_left.mp h' (mem_union_right _ hn.choose_spec)
        hn.choose_spec⟩
  · exact ⟨G,subset_union_right,hg',ha,fun h' => disjoint_left.mp h' ha ha⟩

theorem Contacts.joined_reverse (h : Contacts es ds U H G)
    (hn : G.Nonempty) (hg : Spans es G) (hh : Disjoint H G) :
    Spans (joins es ds (H ∪ G)ᶜ U) ((H \ U) ∪ G) :=
  (h.joined hn hg hh).lift joins_swap

theorem Contacts.exits (h : Contacts es ds U H G) (hg : Spans es G) :
    Few es ((H \ U) ∪ G) (fun D => ¬ Links es D (H ∪ G)ᶜ) 1 := by
  apply (Few.meeting hg subset_union_right).of_imp
  intro D hd hn hdis
  have hc : Component es D (H \ U) := by
    rw [union_comm] at hd
    exact hd.of_union_right hdis
  have hh : Hᶜ ⊆ G ∪ (H ∪ G)ᶜ := by
    intro a ha
    by_cases h : a ∈ G
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_compl.mpr (fun he =>
        (mem_union.mp he).elim (mem_compl.mp ha) h))
  have he := ((h.exit hc).mono Subset.rfl hh).union_right.resolve_right hn
  exact hd.closed (he.mono Subset.rfl (subset_sdiff.mpr ⟨subset_union_right,hdis.symm⟩))

end Planar.Sweep
end

-- Planar.SweepRimTransition
section
/-!
# Data used at a change of reference

The old center J, side S and opposite shore O partition the ordinary
sites. X is the anchor in S, and G is the held group, empty for a
full change. Exactly one exterior side needs the older two-root
bound. No count for the ordinary components of J is assumed.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D Q : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {J S O X G A : Finset V}

structure Transition (es : Edges V) (ds : Charges V) (J S O X G : Finset V) : Prop where
  cover : J ∪ S ∪ O = univ
  js : Disjoint J S
  jo : Disjoint J O
  so : Disjoint S O
  anchor : X ⊆ S
  held : G ⊆ O
  connected : Spans es G
  fixed : (components es (X ∪ O)).card ≤ 5
  rest : (components es ((X ∪ O) \ G)).card ≤ 5
  center_exits : Few es J (fun E => ¬ Links es E O) 1
  side_exits : Few es (S \ X) (fun E => ¬ Links es E X) 6
  joined : (G = ∅ ∧ Spans (joins es ds S O) J) ∨
    (G.Nonempty ∧ ∃ H, H \ S = J ∧ Hᶜ = O ∧ Contacts es ds S H G)
  older : ((∃ U L B F T, Rooted es ds X U L B F T ((X ∪ O) \ G)) ∧
      (components es O).card ≤ 7) ∨
    ((∃ K U L B F T, O = K ∪ G ∧ Rooted es ds K U L B F T ((X ∪ O) \ G)) ∧
      (components es X).card ≤ 7)

namespace Transition

variable (h : Transition es ds J S O X G)

include h

theorem center_inside : J ⊆ (X ∪ O)ᶜ :=
  fun _ hj => mem_compl.mpr (disjoint_left.mp
    (disjoint_union_right.mpr ⟨h.js.mono_right h.anchor,h.jo⟩) hj)

theorem side_inside : S \ X ⊆ (X ∪ O)ᶜ := by
  intro x hx
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
  exact mem_compl.mpr (fun hh => (mem_union.mp hh).elim hn (disjoint_left.mp h.so hs))

theorem inside : (X ∪ O)ᶜ = J ∪ (S \ X) := by
  apply Subset.antisymm _ (union_subset h.center_inside h.side_inside)
  intro x hx
  have hh : x ∈ J ∪ S ∪ O := h.cover.symm ▸ mem_univ x
  have hs := (mem_union.mp hh).resolve_right (fun h => mem_compl.mp hx (mem_union_right _ h))
  exact (mem_union.mp hs).elim (mem_union_left _) fun h =>
    mem_union_right _ (mem_sdiff.mpr ⟨h,fun h => mem_compl.mp hx (mem_union_left _ h)⟩)

theorem system : ∃ U L, Spans (joins es ds U L) (J ∪ G) := by
  rcases h.joined with ⟨hg,hj⟩|⟨hn,H,hJ,hO,hc⟩
  · exact ⟨S,O,by rwa [hg,union_empty]⟩
  · have hG : G ⊆ Hᶜ := by rw [hO]; exact h.held
    have hh : Disjoint H G := disjoint_left.mpr fun _ h' h'' => mem_compl.mp (hG h'') h'
    exact ⟨S,(H ∪ G)ᶜ,hJ ▸ hc.joined hn h.connected hh⟩

theorem shared_exceptions [Fintype D] {σ τ : Perm D} {v : D → V}
    (hm : RotationMap es σ τ v) (hc : Connects es) (hf : Facial es ds (σ * τ) v)
    (ha : A ⊆ S \ X) (hsp : Spans (joins es ds J (X ∪ O)) A) :
    Few es (X ∪ O)ᶜ (fun E => ¬ Disjoint E A ∧ ¬ Disjoint E J ∧ ¬ Links es E G) 6 := by
  obtain ⟨U,L,hh⟩ := h.system
  exact (shared_exits hm hc hf (ha.trans h.side_inside) h.center_inside
    (h.held.trans subset_union_right) h.connected hsp hh).mono (Nat.add_le_add_right h.rest 1)

end Transition

end Planar.Sweep
end

-- Planar.SweepRimRegions
section
/-!
# Prescribed regions at a transition

Any ordinary edge from the shared part of J to S ends in the
shared part of S minus X or in a visible component of X. These
are exactly the endpoints needed for the compressed cut.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D Q : Type} [DecidableEq V] [Fintype V] {es js : Edges V} {ds : Charges V}
  {J S O X G A Z K B : Finset V}

namespace Transition

variable (h : Transition es ds J S O X G)

include h

theorem separate (hK : K ⊆ X) (hB : B ⊆ O) (Z : Finset V) :
    Disjoint (J ∩ Z ∪ B) ((S \ X) ∩ Z ∪ K) := by
  have hh : (S \ X) ∩ Z ∪ K ⊆ S :=
    union_subset (inter_subset_left.trans sdiff_subset) (hK.trans h.anchor)
  exact (disjoint_union_left.mpr ⟨h.js.mono_left inter_subset_left,
    h.so.symm.mono_left hB⟩).mono_right hh

theorem neighbor (hz : ¬ Links es Z ((X ∪ O)ᶜ \ Z))
    (hk : ¬ Links es Z (X \ K)) {x y : V} (hx : x ∈ Z) (hy : y ∈ S)
    (he : (ordinaryGraph es).Adj x y) : y ∈ (S \ X) ∩ Z ∪ K := by
  by_cases hX : y ∈ X
  · exact mem_union_right _ (Classical.byContradiction fun h =>
      hk (Links.of_touching ⟨x,hx,y,mem_sdiff.mpr ⟨hX,h⟩,he⟩))
  · have hy' : y ∈ S \ X := mem_sdiff.mpr ⟨hy,hX⟩
    exact mem_union_left _ (mem_inter.mpr ⟨hy',Classical.byContradiction fun h' =>
      hz (Links.of_touching ⟨x,hx,y,mem_sdiff.mpr ⟨h.side_inside hy',h'⟩,he⟩)⟩)

end Transition

omit [Fintype V] in
theorem no_extra : ¬ Links es Z (X \ X) := by
  intro he
  have := he.symm.nonempty_left
  simp at this

omit [Fintype V] in
theorem empty_components (es : Edges V) : (components es ∅).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro E he
  have h := mem_components.mp he
  exact not_nonempty_empty (h.nonempty.mono h.subset)

end Planar.Sweep
end

-- Planar.SweepRimCompression
section
/-!
# Compressing the two generations of outside shores

Keep only spokes to a subset of X or O. Every ordinary edge from
a shared J site to S is cut. The total number of branching incidences
in the resulting sectors is bounded independently of either old shore.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface Stellation

variable {V D Q : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V} {ds : Charges V}
  {J S O X G A Z K B : Finset V}

structure Compressed (hm : RotationMap es σ τ v) (J S C A K W : Finset V) : Prop where
  subset : K ⊆ C
  tied : K ⊆ W
  separated : ∀ x ∈ J ∩ shared es Cᶜ A J, ∀ y ∈ S, (ordinaryGraph es).Adj x y →
    ¬ (x ∈ W ↔ y ∈ W)
  bound : let p := fun d => v d ∈ K
    branchDegree (walk σ hm.inv p) (sectorDual σ hm.inv p v W True) ≤ 776

theorem Transition.compress (h : Transition es ds J S O X G)
    (R : RimDrawing es ds Q)
    (hm : RotationMap es σ τ v) (hc : Connects es) (hf : Facial es ds (σ * τ) v)
    (ha : A ⊆ S \ X) (hsp : Spans (joins es ds J (X ∪ O)) A) :
    ∃ K W, Compressed hm J S (X ∪ O) A K W := by
  let Z := shared es (X ∪ O)ᶜ A J
  have hz : ¬ Links es Z ((X ∪ O)ᶜ \ Z) := shared_closed
  have hb := h.shared_exceptions hm hc hf ha hsp
  have hG := h.held.trans (subset_union_right (s₁ := X))
  have hj := h.center_exits.mono (by decide : 1 ≤ 6)
  rcases h.older with ⟨⟨U,L,B,F,T,hr⟩,ho⟩|⟨⟨K,U,L,B,F,T,hO,hr⟩,hx⟩
  · have hh := hr.shared_count R h.connected hG hb
    let V' := visible es (joins es ds U L) X Z
    have hs : Few es (S \ X) (fun E => ¬ Links es E (X ∪ ∅)) 6 := by
      simpa only [union_empty] using h.side_exits
    have ht := hs.tie h.side_inside hz ((empty_components es).le.trans (Nat.zero_le _)) hh
    have hd : Disjoint ((S \ X) ∩ Z ∪ (V' ∪ ∅)) (J ∩ Z ∪ O) := by
      rw [union_empty]
      exact (h.separate visible_subset Subset.rfl Z).symm
    obtain ⟨W,hw,hw',hn⟩ := ht.cut hm hc hf hd (hj.plain h.center_inside hz ho)
    rw [union_empty] at hw
    refine ⟨V',W,visible_subset.trans subset_union_left,subset_union_right.trans hw,?_,hn⟩
    intro x hX y hy he he'
    have hY := h.neighbor hz (K := V') visible_closed (mem_inter.mp hX).2 hy he
    exact mem_compl.mp (hw' (mem_union_left _ hX)) (he'.mpr (hw hY))
  · have hh := hr.shared_count R h.connected hG hb
    let V' := visible es (joins es ds U L) K Z
    have hs : Few es J (fun E => ¬ Links es E (K ∪ G)) 6 := by rwa [← hO]
    have ht := hs.tie h.center_inside hz ((connected_count h.connected).trans (by decide)) hh
    have hk : V' ∪ G ⊆ O := hO.symm ▸ union_subset_union_left visible_subset
    have hd := h.separate Subset.rfl hk Z
    obtain ⟨W,hw,hw',hn⟩ := ht.cut hm hc hf hd (h.side_exits.plain h.side_inside hz hx)
    refine ⟨V',W,subset_union_left.trans (hk.trans subset_union_right),
      subset_union_left.trans (subset_union_right.trans hw),?_,hn⟩
    intro x hX y hy he he'
    have hY := h.neighbor hz no_extra (mem_inter.mp hX).2 hy he
    exact mem_compl.mp (hw' hY) (he'.mp (hw (mem_union_left _ hX)))

end Planar.Sweep
end

-- Planar.SweepRimSectorSplit
section
/-!
# A sector meeting both sides has two ordinary transitions

If all retained spokes go outside A, a sector of a face meeting the
complement of A still has a corner in that complement. A transition
of any smaller subset of A thus locates two ordinary transitions
of A in the sector, provided it has an A endpoint there.
-/

namespace Planar.Sweep.Stellation

open Finset Demand Equiv Rotation Interface

variable {V D : Type} [Fintype D] [DecidableEq V] {σ τ : Perm D} (hi : Function.Involutive τ)
  {v : D → V} {p : D → Prop} {W : Finset V} {b : Prop}
  {q : Face σ τ} {r : Sector σ hi p} {d : D}

omit [DecidableEq V] in
theorem sector_split (hv : ∀ a c, orb σ a c ↔ v a = v c)
    (hp : ∀ d, p d → (v d ∈ W ↔ b))
    (h₁ : ∃ z, Quotient.mk _ z = r ∧ shade σ τ v W b z)
    (h₂ : ∃ z, Quotient.mk _ z = r ∧ ¬ shade σ τ v W b z) :
    2 ≤ (sectorChanges hi v W r).card := by
  classical
  let c := shade σ τ v W b
  let B := univ.filter c
  obtain ⟨x,hx,hx'⟩ := h₁
  obtain ⟨y,hy,hy'⟩ := h₂
  have hh : Split (rim id r) B := by
    refine ⟨⟨x,mem_rim.mpr ⟨x,hx,rfl⟩,mem_filter.mpr ⟨mem_univ _,hx'⟩⟩,
      y,mem_rim.mpr ⟨y,hy,rfl⟩,fun h => hy' (mem_filter.mp h).2⟩
  have he := rim_changes hh
  simp only [id_eq,B,mem_filter,mem_univ,true_and] at he
  rw [← sector_degree hi hp r,degree]
  apply he.trans
  apply card_le_card
  intro z hz
  obtain ⟨hr,hn⟩ := mem_changes.mp hz
  refine mem_corners.mpr ⟨?_,hr⟩
  rw [sectorDual,moved_dual,ne_eq,eq_iff_iff]
  unfold c at hn
  rwa [walk,Perm.mul_apply,shade_vertex hv] at hn

theorem sector_transitions [Fintype V] (hv : ∀ a c, orb σ a c ↔ v a = v c)
    (hp : ∀ d, p d → v d ∉ W)
    (hd : Quotient.mk _ d = q) (hr : sector σ hi p d = r)
    (ha : v d ∈ W ∨ v ((σ * τ) d) ∈ W) (hn : ¬ rim v q ⊆ W) :
    2 ≤ (sectorChanges hi v W r).card := by
  obtain ⟨a,ha',ha''⟩ := not_subset.mp hn
  have hm : ¬ Disjoint (rim v q) Wᶜ :=
    not_disjoint_iff.mpr ⟨a,ha',mem_compl.mpr ha''⟩
  obtain ⟨z,hz,x,hx,hx'⟩ := sector_access (p := p) hi hd hm
    (fun _ _ _ _ h _ he _ => (he (mem_compl.mpr (hp _ h))).elim)
  apply sector_split hi hv (b := False) (fun d h => iff_false_intro (hp d h))
  · rcases ha with h|h
    · exact ⟨old d,hr,h⟩
    · exact ⟨_,(sector_step hi).trans hr,h⟩
  · refine ⟨z,hz.trans hr,?_⟩
    unfold shade
    rw [Function.comp_apply,hx']
    exact mem_compl.mp hx

end Planar.Sweep.Stellation
end

-- Planar.SweepRimDebits
section
/-!
# Branching occurrences on each original face

Record the old darts at which a compressed sector has an incidence
of a branching vertex. Counting them over all old faces is the same
as counting them once. A sector with at least three changes charges
every one of its changes to these occurrences.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface Stellation
open scoped Classical

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V}
  {hm : RotationMap es σ τ v} {J S C A K W : Finset V}
  {q : Face σ τ} {d : D}

noncomputable def debits (hm : RotationMap es σ τ v) (K W : Finset V) : Finset D := by
  classical
  let p := fun d => v d ∈ K
  let ρ := walk σ hm.inv p
  let β := sectorDual σ hm.inv p v W True
  exact univ.filter (fun d => old d ∈ namedEnds ρ β (branches ρ β))

noncomputable def faceDebits (hm : RotationMap es σ τ v) (K W : Finset V)
    (q : Face σ τ) : Finset D := by
  classical
  exact (debits hm K W).filter fun d => Quotient.mk _ d = q

omit [DecidableEq V] [Fintype V] in
theorem mem_faceDebits :
    d ∈ faceDebits hm K W q ↔ d ∈ debits hm K W ∧ Quotient.mk _ d = q := by
  classical
  exact mem_filter

namespace Compressed

variable (h : Compressed hm J S C A K W)

include h

theorem debit_count : (debits hm K W).card ≤ 776 := by
  classical
  let p := fun d => v d ∈ K
  let ρ := walk σ hm.inv p
  let β := sectorDual σ hm.inv p v W True
  have hh : (debits hm K W).image old ⊆ namedEnds ρ β (branches ρ β) := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hd).2
  have hh' := card_le_card hh
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),branch_card] at hh'
  exact hh'.trans h.bound

theorem total_debits : (∑ q : Face σ τ, (faceDebits hm K W q).card) ≤ 776 := by
  classical
  unfold faceDebits
  rw [← card_eq_sum_card_fiberwise (s := debits hm K W)
    (t := univ) (f := Quotient.mk (orb (σ * τ))) (fun _ _ => mem_univ _)]
  exact h.debit_count

theorem debit {r : Sector σ hm.inv (fun d => v d ∈ K)}
    (hd : d ∈ sectorChanges hm.inv v W r)
    (hn : 3 ≤ (sectorChanges hm.inv v W r).card) : d ∈ debits hm K W := by
  classical
  let p := fun d => v d ∈ K
  have hp (d : D) (hd : p d) : v d ∈ W ↔ True := iff_true_intro (h.tied hd)
  have he := sector_degree hm.inv hp r
  obtain ⟨hs,hd⟩ := (mem_sectorChanges hm.inv).mp hd
  have hm' := (moved_sector hm.inv hp σ (old d)).mpr ⟨rfl,hd⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,mem_namedEnds.mpr ⟨hm',mem_filter.mpr
    ⟨mem_active.mpr ⟨_,hm',rfl⟩,?_⟩⟩⟩
  subst r
  exact hn.trans_eq he.symm

end Compressed

end Planar.Sweep
end

-- Planar.SweepRimSectorCharge
section
/-!
# Charging changes in a sector

Each selected occurrence is a change of the compressed color with
an endpoint in Y. When the old rim leaves Y, there are two changes
of Y on every such sector. A sector with more than two selected
occurrences uses the branching budget instead.
-/

namespace Planar.Sweep.Compressed

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V}
  {hm : RotationMap es σ τ v} {J S C A K W Y : Finset V}
  {q : Face σ τ} {d : D} {t : Finset D}
  (h : Compressed hm J S C A K W)

include h

theorem whole (hr : rim v q ⊆ Cᶜ)
    (ht : ∀ a ∈ t, Quotient.mk _ a = q ∧ ¬ (v a ∈ W ↔ v (τ a) ∈ W))
    (hn : 3 ≤ t.card) : t ⊆ faceDebits hm K W q := by
  let p := fun d => v d ∈ K
  intro d hd
  have hp (a) (ha : Quotient.mk _ a = q) : ¬ p a :=
    fun h' => mem_compl.mp (hr (mem_rim.mpr ⟨a,ha,rfl⟩)) (h.subset h')
  have hs : t ⊆ sectorChanges hm.inv v W (sector σ hm.inv p d) := by
    intro a ha
    exact (mem_sectorChanges hm.inv).mpr
      ⟨uncut_sector hm.inv (ht _ hd).1 (ht _ ha).1 hp,(ht _ ha).2⟩
  exact mem_faceDebits.mpr ⟨h.debit (hs hd) (hn.trans (card_le_card hs)),(ht _ hd).1⟩

theorem sector_charge (hY : Y ⊆ Cᶜ) (hr : ¬ rim v q ⊆ Y)
    (ht : ∀ a ∈ t, Quotient.mk _ a = q ∧ ¬ (v a ∈ W ↔ v (τ a) ∈ W))
    (ha : ∀ a ∈ t, v a ∈ Y ∨ v ((σ * τ) a) ∈ Y)
    (hd : ∀ a ∈ t, a ∉ faceDebits hm K W q) :
    t.card ≤ (Interface.changes (σ * τ) q (fun a => v a ∈ Y)).card := by
  classical
  let p := fun d => v d ∈ K
  let f := sector σ hm.inv p
  let u := Interface.changes (σ * τ) q (fun a => v a ∈ Y)
  have he (s : Finset D) : s.card = ∑ r, (s.filter fun a => f a = r).card :=
    card_eq_sum_card_fiberwise (s := s) (t := univ) (f := f) fun _ _ => mem_univ _
  change t.card ≤ u.card
  rw [he t,he u]
  apply sum_le_sum
  intro r _
  by_cases hn : (t.filter fun a => f a = r).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _
  obtain ⟨d,hD⟩ := hn
  obtain ⟨hdt,hd'⟩ := mem_filter.mp hD
  have hs : (t.filter fun a => f a = r) ⊆ sectorChanges hm.inv v W r := by
    intro a h'
    obtain ⟨ht',he⟩ := mem_filter.mp h'
    exact (mem_sectorChanges hm.inv).mpr ⟨he,(ht a ht').2⟩
  have hh : (sectorChanges hm.inv v W r).card ≤ 2 := by
    by_contra! h'
    exact hd d hdt (mem_faceDebits.mpr ⟨h.debit (hs hD) h',(ht _ hdt).1⟩)
  have hp (a) (ha : p a) : v a ∉ Y := fun h' => mem_compl.mp (hY h') (h.subset ha)
  have hy := sector_transitions hm.inv hm.vertices hp (ht _ hdt).1 hd' (ha d hdt) hr
  apply (card_le_card hs).trans (hh.trans (hy.trans (card_le_card _)))
  intro a ha'
  obtain ⟨hr',hh'⟩ := (mem_sectorChanges hm.inv).mp ha'
  have he' : Quotient.mk (orb (σ * τ)) a = q :=
    (congrArg (original hm.inv) (hr'.trans hd'.symm)).trans (ht _ hdt).1
  exact mem_filter.mpr ⟨mem_changes.mpr ⟨he',by rwa [hm.next]⟩,hr'⟩

end Planar.Sweep.Compressed
end

-- Planar.SweepRimSectorCost
section
/-!
# Changes of a shared center component

On a joining face missing O, any step out of a shared ordinary center
component changes the compressed color. Such steps can be counted
with the ordinary transitions of a larger region and the old-face
branching allowance.
-/

namespace Planar.Sweep.Compressed

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V}
  {hm : RotationMap es σ τ v} {J S C A K W Y E : Finset V}
  {q : Face σ τ} {d : D} {t : Finset D}
  (h : Compressed hm J S C A K W)

include h

theorem cost (hY : Y ⊆ Cᶜ)
    (ht : ∀ a ∈ t, Quotient.mk _ a = q ∧ ¬ (v a ∈ W ↔ v (τ a) ∈ W))
    (ha : ∀ a ∈ t, v a ∈ Y ∨ v ((σ * τ) a) ∈ Y)
    (hn : rim v q ⊆ Y → 3 ≤ t.card) :
    t.card ≤ (Interface.changes (σ * τ) q (fun a => v a ∈ Y)).card +
      (faceDebits hm K W q).card := by
  classical
  by_cases hr : rim v q ⊆ Y
  · exact (card_le_card (h.whole (hr.trans hY) ht (hn hr))).trans (Nat.le_add_left _ _)
  let u := faceDebits hm K W q
  have hh : (t \ u).card ≤ (Interface.changes (σ * τ) q (fun a => v a ∈ Y)).card :=
    h.sector_charge hY hr (fun a h => ht a (mem_sdiff.mp h).1)
      (fun a h => ha a (mem_sdiff.mp h).1) (fun _ h => (mem_sdiff.mp h).2)
  have he := card_sdiff_add_card_inter t u
  have hi : (t ∩ u).card ≤ u.card := card_le_card inter_subset_right
  change _ ≤ _ + u.card
  omega

theorem step (hjs : Disjoint J S) (he : Component es E J)
    (hs : E ⊆ shared es Cᶜ A J) (hr : rim v q ⊆ J ∪ S)
    (hd : d ∈ Interface.changes (σ * τ) q (fun a => v a ∈ E)) :
    Quotient.mk _ d = q ∧ ¬ (v d ∈ W ↔ v (τ d) ∈ W) := by
  refine ⟨(mem_changes.mp hd).1,?_⟩
  rw [← hm.next]
  rcases hm.component_step he hr hd with ⟨hx,hy⟩|⟨hy,hx⟩
  · rcases hm.adjacent d with h'|h'
    · exact (disjoint_left.mp hjs (he.subset hx) (h'.symm ▸ hy)).elim
    exact h.separated _ (mem_inter.mpr ⟨he.subset hx,hs hx⟩) _ hy h'
  · rcases hm.adjacent d with h'|h'
    · exact (disjoint_left.mp hjs (he.subset hy) (h' ▸ hx)).elim
    exact fun hh => h.separated _ (mem_inter.mpr ⟨he.subset hy,hs hy⟩) _ hx h'.symm hh.symm

end Planar.Sweep.Compressed
end

-- Planar.SweepRimOccurrences
section
/-!
# Occurrences of selected component labels

Different ordinary components on a single shore have disjoint sets
of transition darts. Even when a face meets only one of the selected
components, it still pays for two transitions if there is another
label on the rim.
-/

namespace Planar.Sweep.Interface

open Finset Demand Equiv Rotation

variable {V D : Type} [DecidableEq V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es : Edges V}
  {X Y E C : Finset V} {q : Quotient (orb (σ * τ))}
  {t u : Finset (Finset V)} {d : D}

noncomputable abbrev events (v : D → V) (q : Quotient (orb ρ)) (E : Finset V) :=
  changes ρ q (fun a => v a ∈ E)

noncomputable def occurrences (v : D → V) (t : Finset (Finset V)) (q : Quotient (orb ρ)) :
    Finset D := by
  classical
  exact (touched v t q).biUnion (events v q)

theorem mem_occurrences :
    d ∈ occurrences v t q ↔ ∃ E ∈ touched v t q, d ∈ events v q E := by
  classical
  exact mem_biUnion

theorem RotationMap.occurrence_count [Fintype V] (hm : RotationMap es σ τ v)
    (ht : t ⊆ components es X)
    (hn : ∀ E ∈ touched v t q, ¬ rim v q ⊆ E) :
    2 * (touched v t q).card ≤ (occurrences v t q).card := by
  classical
  have hc (E) (hE : E ∈ touched v t q) := mem_components.mp (ht (mem_touched.mp hE).1)
  have hd : Disjoint X Xᶜ := disjoint_left.mpr fun _ h h' => mem_compl.mp h' h
  have hr : rim v q ⊆ X ∪ Xᶜ := by rw [union_compl]; exact subset_univ _
  have hp : (↑(touched v t q) : Set (Finset V)).PairwiseDisjoint (events v q) :=
    fun _ h _ h' he => hm.separate_changes (hc _ h) (hc _ h') he hd hr
  have hh (E) (hE : E ∈ touched v t q) : 2 ≤ (events v q E).card :=
    rim_changes ⟨not_disjoint_iff.mp (mem_touched.mp hE).2,not_subset.mp (hn E hE)⟩
  have hb := sum_le_sum hh
  rw [sum_const_nat (fun _ _ => rfl),Nat.mul_comm] at hb
  rwa [occurrences,card_biUnion hp]

theorem RotationMap.events_step (hm : RotationMap es σ τ v)
    (hh : ¬ Links es X (Y \ X))
    (hd : d ∈ events v q X) :
    (v d ∈ X ∧ v ((σ * τ) d) ∉ Y) ∨ (v ((σ * τ) d) ∈ X ∧ v d ∉ Y) := by
  obtain ⟨_,hn⟩ := mem_changes.mp hd
  have hdis : Disjoint X (Y \ X) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  by_cases ha : v d ∈ X
  · exact .inl ⟨ha,fun hy => hm.no_step hh hdis ha
      (mem_sdiff.mpr ⟨hy,fun h => hn (iff_of_true ha h)⟩)⟩
  · have hb : v ((σ * τ) d) ∈ X :=
      Classical.byContradiction fun h => hn (iff_of_false ha h)
    exact .inr ⟨hb,fun hy => hm.no_step (fun h => hh h.symm) hdis.symm
      (mem_sdiff.mpr ⟨hy,ha⟩) hb⟩

end Planar.Sweep.Interface
end

-- Planar.SweepRimOccurrenceCost
section
/-!
# Ordinary costs on disjoint selections

For two disjoint families of ordinary components from the same
shore, every change of either union is a change of the combined
selection. No ordinary dart can be charged by both families.
-/

namespace Planar.Sweep.Interface

open Finset Demand Equiv Rotation

variable {V D : Type} [DecidableEq V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es : Edges V}
  {X Y E C : Finset V} {q : Quotient (orb (σ * τ))}
  {t u : Finset (Finset V)} {d : D}

theorem selection_disjoint (ht : t ⊆ components es Y)
    (hu : u ⊆ components es Y) (hd : Disjoint t u) :
    Disjoint (t.biUnion id) (u.biUnion id) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨C,hC,hc⟩ := mem_biUnion.mp hx
  obtain ⟨E,hE,he⟩ := mem_biUnion.mp hx'
  have heq := (mem_components.mp (ht hC)).same (mem_components.mp (hu hE))
    (fun h => disjoint_left.mp h hc he)
  exact disjoint_left.mp hd hC (heq.symm ▸ hE)

theorem RotationMap.occurrence_events (hm : RotationMap es σ τ v)
    (ht : t ⊆ components es Y) :
    occurrences v t q ⊆ events v q (t.biUnion id) := by
  intro d hd
  obtain ⟨E,hE,he⟩ := mem_occurrences.mp hd
  have hh := (mem_touched.mp hE).1
  have hs : E ⊆ t.biUnion id := subset_biUnion_of_mem id hh
  refine mem_changes.mpr ⟨(mem_changes.mp he).1,?_⟩
  rcases hm.events_step (mem_components.mp (ht hh)).closed he with ⟨hx,hy⟩|⟨hy,hx⟩
  · exact fun h => hy (selection_subset ht (h.mp (hs hx)))
  · exact fun h => hx (selection_subset ht (h.mpr (hs hy)))

variable [Fintype V]

theorem RotationMap.events_cost (hm : RotationMap es σ τ v)
    (ht : t ⊆ components es Y) (hu : u ⊆ components es Y) (hd : Disjoint t u) :
    (events v q (t.biUnion id)).card + (events v q (u.biUnion id)).card ≤
      degree (σ * τ) (hm.exits ((t ∪ u).biUnion id)ᶜ) q := by
  classical
  have hs := selection_disjoint ht hu hd
  have he : Disjoint (events v q (t.biUnion id)) (events v q (u.biUnion id)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    rcases hm.events_step (selection_closed ht) h₁ with ⟨hx,hy⟩|⟨hy,hx⟩ <;>
      rcases hm.events_step (selection_closed hu) h₂ with ⟨hx',hy'⟩|⟨hy',hx'⟩
    · exact disjoint_left.mp hs hx hx'
    · exact hy (selection_subset hu hy')
    · exact hx (selection_subset hu hx')
    · exact disjoint_left.mp hs hy hy'
  rw [← card_union_of_disjoint he,degree]
  apply card_le_card
  intro d hd'
  have hsub := selection_subset (union_subset ht hu)
  have ht' : t.biUnion id ⊆ (t ∪ u).biUnion id := biUnion_subset_biUnion_of_subset_left id
    subset_union_left
  have hu' : u.biUnion id ⊆ (t ∪ u).biUnion id := biUnion_subset_biUnion_of_subset_left id
    subset_union_right
  refine mem_corners.mpr ⟨?_,(mem_union.mp hd').elim (fun h => (mem_changes.mp h).1)
    (fun h => (mem_changes.mp h).1)⟩
  rw [exits,moved_dual,Function.comp_apply,Function.comp_apply,← hm.next]
  simp only [ne_eq,eq_iff_iff,mem_compl,not_iff_not]
  rcases mem_union.mp hd' with h|h
  · rcases hm.events_step (selection_closed ht) h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact fun h => hb (hsub (h.mp (ht' ha)))
    · exact fun h => hb (hsub (h.mpr (ht' ha)))
  · rcases hm.events_step (selection_closed hu) h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact fun h => hb (hsub (h.mp (hu' ha)))
    · exact fun h => hb (hsub (h.mpr (hu' ha)))

end Planar.Sweep.Interface
end

-- Planar.SweepRimConflict
section
/-!
# Shared class faces that must be omitted in a simultaneous drawing

A face used by the child that sees J misses C. If it joins different
ordinary J components, every transition of these components is a
branching occurrence of the compressed cut.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es : Edges V}
  {hm : RotationMap es σ τ v} {J S C A K W E B : Finset V}
  {q : Face σ τ}

def Conflict (es : Edges V) (ρ : Perm D) (v : D → V) (J C A E : Finset V) :=
  ∃ q : Quotient (orb ρ), Spans es (rim v q) ∧ rim v q ⊆ Cᶜ ∧
    ¬ Disjoint (rim v q) A ∧ ¬ Disjoint (rim v q) E ∧ ¬ Disjoint (rim v q) (J \ E)

theorem Component.on_shared (he : Component es E J) (hj : J ⊆ Cᶜ)
    (hs : Spans es B) (hb : B ⊆ Cᶜ) (ha : ¬ Disjoint B A) (hh : ¬ Disjoint B E) :
    E ⊆ shared es Cᶜ A J := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hh
  obtain ⟨D,hD,hh⟩ := Component.covers es (hb hx)
  have he' := he.connected.trapped (he.subset.trans hj) hD.closed ⟨x,hx',hh⟩
  have hs' := hs.trapped hb hD.closed ⟨x,hx,hh⟩
  exact fun _ h => mem_shared.mpr ⟨D,hD,fun h => ha (h.mono_left hs'),
    not_disjoint_iff.mpr ⟨x,hh,he.subset hx'⟩,he' h⟩

theorem Compressed.conflict (h : Compressed hm J S C A K W)
    (hjs : Disjoint J S) (hj : J ⊆ Cᶜ) (hy : Cᶜ ⊆ J ∪ S)
    (he : Component es E J) (hc : Conflict es (σ * τ) v J C A E) :
    ∃ d ∈ debits hm K W, d ∈ events v (Quotient.mk (orb (σ * τ)) d) E ∧
      rim v (Quotient.mk (orb (σ * τ)) d) ⊆ J ∪ S := by
  classical
  obtain ⟨q,hsp,hr,hA,hE,hB⟩ := hc
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hE
  obtain ⟨y,hy',hy''⟩ := not_disjoint_iff.mp hB
  obtain ⟨hyJ,hyE⟩ := mem_sdiff.mp hy''
  obtain ⟨B,hb,hb'⟩ := Component.covers es hyJ
  have hn : E ≠ B := fun h => hyE (h.symm ▸ hb')
  have h₁ := he.on_shared hj hsp hr hA hE
  have h₂ := hb.on_shared hj hsp hr hA (not_disjoint_iff.mpr ⟨y,hy',hb'⟩)
  have ht := rim_changes (v := v) (q := q)
    (show Split (rim v q) E from ⟨⟨x,hx,hx'⟩,y,hy',hyE⟩)
  have hu := rim_changes (v := v) (q := q)
    (show Split (rim v q) B from ⟨⟨y,hy',hb'⟩,x,hx,disjoint_left.mp (he.disjoint hb hn) hx'⟩)
  have hs : 3 ≤ (events v q E ∪ events v q B).card := by
    rw [card_union_of_disjoint (hm.separate_changes he hb hn hjs (hr.trans hy))]
    omega
  have hd := h.whole hr (t := events v q E ∪ events v q B)
    (fun _ ha => (mem_union.mp ha).elim (h.step hjs he h₁ (hr.trans hy))
      (h.step hjs hb h₂ (hr.trans hy))) hs
  obtain ⟨d,hD⟩ := card_pos.mp ((by decide : 0 < 2).trans_le ht)
  obtain ⟨hf,hq⟩ := mem_faceDebits.mp (hd (mem_union_left _ hD))
  subst q
  exact ⟨d,hf,hD,hr.trans hy⟩

end Planar.Sweep
end

-- Planar.SweepRimConflictCount
section
/-!
# Classes with a conflicting face

If two distinct classes were assigned the same branching occurrence,
the two different ordinary components chosen there would use the same
transition dart. This is impossible on the binary center rim.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es js : Edges V}
  {hm : RotationMap es σ τ v} {J S C A K W P : Finset V}

def Conflicted (es : Edges V) (ρ : Perm D) (v : D → V) (J C A P : Finset V) :=
  ∃ E, Component es E J ∧ E ⊆ P ∧ Conflict es ρ v J C A E

theorem Compressed.conflict_count (h : Compressed hm J S C A K W)
    (hjs : Disjoint J S) (hj : J ⊆ Cᶜ) (hy : Cᶜ ⊆ J ∪ S) (js : Edges V) :
    Few js J (Conflicted es (σ * τ) v J C A) 776 := by
  intro t ht
  choose E he hs hc using (fun i : t => (ht _ i.property).2)
  choose d hd ha hb using (fun i : t => h.conflict hjs hj hy (he i) (hc i))
  let f (i : t) : debits hm K W := ⟨d i,hd i⟩
  have hi : Function.Injective f := by
    intro i j hij
    have hh : d i = d j := congrArg Subtype.val hij
    have heq : E i = E j := by
      by_contra hn
      have hh' := ha i
      rw [hh] at hh'
      exact disjoint_left.mp (hm.separate_changes (he i) (he j) hn hjs (hb j)) hh' (ha j)
    obtain ⟨x,hx⟩ := (he i).nonempty
    exact Subtype.ext ((ht _ i.property).1.same (ht _ j.property).1
      (fun h => disjoint_left.mp h (hs i hx) (hs j (heq ▸ hx))))
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_coe] at hh
  exact hh.trans h.debit_count

end Planar.Sweep
end

-- Planar.SweepRimOverlay
section
/-!
# Simultaneous drawings for a held change of reference

O consists of the two terminals, and is contained in the child
exterior C. First-layer spokes are omitted on faces used by the
child. On a face seeing S one may keep all J spokes and just one
additional spoke to a terminal. The child uses the second layer.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface Stellation

structure Overlay (V D : Type) [DecidableEq V] [Fintype V] [Fintype D] where
  es : Edges V
  ds : Charges V
  σ : Perm D
  τ : Perm D
  v : D → V
  map : RotationMap es σ τ v
  facial : Facial es ds (σ * τ) v
  J : Finset V
  S : Finset V
  O : Finset V
  C : Finset V
  A : Finset V
  js : Disjoint J S
  jc : Disjoint J C
  ac : Disjoint A C
  target : O ⊆ C
  child : A ⊆ S

namespace Overlay

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  (h : Overlay V D)

abbrev Q := Face h.σ h.τ

noncomputable abbrev on (q : h.Q) := rim h.v q

def used (q : h.Q) := ¬ Disjoint (h.on q) h.A ∧
  (Disjoint (h.on q) h.J ∨ Disjoint (h.on q) h.C)

def chosen (q : h.Q) (d : D) :=
  ∃ e : ∃ a : D, Quotient.mk _ a = q ∧ h.v a ∈ h.O, e.choose = d

def keepSpoke (d : D) :=
  let q : h.Q := Quotient.mk _ d
  ¬ h.used q ∧ (Disjoint (h.on q) h.S ∨ h.v d ∈ h.J ∨ h.chosen q d)

noncomputable abbrev World := Layer V h.σ h.map.inv h.keepSpoke

noncomputable abbrev graph :=
  layered h.σ h.map.inv (ordinaryGraph h.es) h.v h.keepSpoke

noncomputable abbrev R := Sector h.σ h.map.inv h.keepSpoke

noncomputable abbrev site (x : V) : h.World := .inl (.inl x)

noncomputable abbrev center (q : h.Q) : h.World := .inl (.inr q)

noncomputable abbrev disk (r : h.R) : h.World := .inr r

theorem plane :
    ∃ (E : Type) (_ : Fintype E) (ρ β : Perm E) (w : E → h.World),
      Presentation h.graph ρ β w :=
  layered_plane h.map.toPresentation h.keepSpoke

theorem ordinary (x y : V) (he : (ordinaryGraph h.es).Adj x y) :
    h.graph.Adj (h.site x) (h.site y) := he

theorem spoke {x : V} {q : h.Q} (hx : x ∈ h.on q) (hu : ¬ h.used q)
    (hp : Disjoint (h.on q) h.S ∨ x ∈ h.J) :
    h.graph.Adj (h.site x) (h.center q) := by
  obtain ⟨d,hd,rfl⟩ := mem_rim.mp hx
  have hh : h.keepSpoke d := by
    unfold keepSpoke
    rw [hd]
    exact ⟨hu,hp.imp_right Or.inl⟩
  exact show Attached h.σ h.τ h.v h.keepSpoke (h.v d) q from ⟨d,hh,rfl,hd⟩

theorem disk_edge {x : V} {r : h.R} {z : Slot D}
    (hz : vertex h.σ h.τ h.v z = .inl x) (hr : Quotient.mk _ z = r) :
    h.graph.Adj (h.site x) (h.disk r) :=
  show OnFace (around h.σ h.τ) (partialTurn h.map.inv h.keepSpoke)
    (vertex h.σ h.τ h.v) (.inl x) r from ⟨z,hz,hr⟩

end Overlay

end Planar.Sweep
end

-- Planar.SweepRimOverlayChild
section
/-!
# The child's drawing in the second layer

Every face used by the child remains unsplit in the first layer.
Use a second-layer center in each sector with a child site. On any
face meeting both A and J, some site of J touches the drawing.
-/

namespace Planar.Sweep.Overlay

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  (h : Overlay V D) {d e : D} {x y : V} {q : h.Q} {B : Finset V}

theorem unique (hd : h.chosen q d) (he : h.chosen q e) : d = e := by
  obtain ⟨_,rfl⟩ := hd
  obtain ⟨_,rfl⟩ := he
  rfl

theorem demand (hb : Billed h.es h.ds B) (hx : x ∈ B) (hy : y ∈ B) (hn : x ≠ y) :
    h.graph.Adj (h.site x) (h.site y) ∨ ∃ q, h.on q = B := by
  rcases (h.facial B hb).2 with ⟨⟨a,b⟩,he,rfl⟩|h
  · left
    apply h.ordinary
    refine ⟨hn,?_⟩
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (hn rfl).elim
    · exact .inl he
    · exact .inr he
    · exact (hn rfl).elim
  · exact .inr h

def usedDisk (r : h.R) := ∃ x ∈ h.A, h.graph.Adj (h.site x) (h.disk r)

noncomputable def drawing := region h.site h.disk h.A h.usedDisk

theorem uncut (hu : h.used q) (hx : x ∈ h.on q) (hy : y ∈ h.on q) :
    ∃ r : h.R, h.graph.Adj (h.site x) (h.disk r) ∧ h.graph.Adj (h.site y) (h.disk r) := by
  obtain ⟨d,hd,rfl⟩ := mem_rim.mp hx
  obtain ⟨e,he,rfl⟩ := mem_rim.mp hy
  have hp (a) (ha : Quotient.mk _ a = q) : ¬ h.keepSpoke a := by
    intro h'
    exact h'.1 (ha.symm ▸ hu)
  exact ⟨_,h.disk_edge (z := old d) rfl rfl,
    h.disk_edge (z := old e) rfl (uncut_sector h.map.inv hd he hp)⟩

theorem connected_child (hs : Spans (joins h.es h.ds h.J h.C) h.A) (hn : h.A.Nonempty) :
    (h.graph.induce h.drawing).Connected := by
  apply region_connected h.ordinary hs hn (fun _ => id)
  intro e he hx hy
  by_cases hh : e.1 = e.2
  · exact .inl hh
  rcases mem_joins.mp he with he | ⟨B,hb,hx',hy',hd⟩
  · exact .inr (.inl (h.ordinary _ _ ⟨hh,.inl he⟩))
  rcases h.demand hb hx' hy' hh with he|⟨q,rfl⟩
  · exact .inr (.inl he)
  have hu : h.used q := ⟨fun h => disjoint_left.mp h hx' hx,hd⟩
  obtain ⟨r,h₁,h₂⟩ := h.uncut hu hx' hy'
  exact .inr (.inr (.inl ⟨r,⟨_,hx,h₁⟩,h₁,h₂⟩))

theorem face_contact (ha : ¬ Disjoint (h.on q) h.A) (hj : ¬ Disjoint (h.on q) h.J) :
    ∃ x ∈ h.J, x ∈ h.on q ∧ ∃ r : h.R, h.usedDisk r ∧ h.graph.Adj (h.site x) (h.disk r) := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp ha
  obtain ⟨d,hd,rfl⟩ := mem_rim.mp hx
  have hu (a) (ha : Quotient.mk _ a = q) (hp : h.keepSpoke a)
      (hn : h.v a ∉ h.J) : h.chosen q a := by
    unfold keepSpoke at hp
    rw [ha] at hp
    exact (hp.2.resolve_left (fun h' => disjoint_left.mp h' hx (h.child hx'))).resolve_left hn
  obtain ⟨z,hz,y,hy,hy'⟩ := sector_access (p := h.keepSpoke) h.map.inv hd hj
    (fun a b ha hb h₁ h₂ h₃ h₄ => h.unique (hu a ha h₁ h₃) (hu b hb h₂ h₄))
  refine ⟨y,hy,?_,_,⟨_,hx',h.disk_edge (z := old d) rfl rfl⟩,h.disk_edge hy' hz⟩
  have hq : Quotient.mk (orb (h.σ * h.τ)) z.1 = q :=
    (congrArg (original h.map.inv) hz).trans hd
  refine mem_rim.mpr ⟨z.1,hq,?_⟩
  rcases z with ⟨a,_|(_|_)⟩ <;> simp [vertex] at hy' ⊢
  · exact hy'
  · exact hy'

end Planar.Sweep.Overlay
end

-- Planar.SweepRimOverlayClass
section
/-!
# Joined class networks in the first layer

On an omitted face meeting a nonconflicting class the relevant sites
already lie in one ordinary component. Retaining the other allowed
centers therefore suffices for connectivity.
-/

namespace Planar.Sweep.Overlay

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  (h : Overlay V D) {d e : D} {x y : V} {q : h.Q} {P E : Finset V}

noncomputable abbrev classes := joins h.es h.ds h.S h.O

def group (P : Finset V) (q : h.Q) := ¬ h.used q ∧ Billed h.es h.ds (h.on q) ∧
  ¬ Disjoint (h.on q) P ∧ (Disjoint (h.on q) h.S ∨ Disjoint (h.on q) h.O)

noncomputable def piece (P : Finset V) := region h.site h.center P (h.group P)

abbrev blocked (P : Finset V) := Conflicted h.es (h.σ * h.τ) h.v h.J h.C h.A P

theorem redundant (hp : Component h.classes P h.J) (hc : ¬ h.blocked P)
    (hu : h.used q) (hb : Billed h.es h.ds (h.on q))
    (hx : x ∈ P) (hy : y ∈ P) (hx' : x ∈ h.on q) (hy' : y ∈ h.on q) :
    ∃ B, Spans h.es B ∧ B ⊆ P ∧ x ∈ B ∧ y ∈ B := by
  obtain ⟨B,hB,hxB⟩ := Component.covers h.es (hp.subset hx)
  have he := (hB.connected.lift (ordinary_joins h.ds h.S h.O)).trapped hB.subset hp.closed
    ⟨x,hxB,hx⟩
  refine ⟨B,hB.connected,he,hxB,?_⟩
  by_contra hn
  have hd := hu.2.resolve_left (fun h => disjoint_left.mp h hx' (hp.subset hx))
  exact hc ⟨B,hB,he,q,(h.facial _ hb).1,fun _ h => mem_compl.mpr (disjoint_left.mp hd h),
    hu.1,not_disjoint_iff.mpr ⟨x,hx',hxB⟩,
    not_disjoint_iff.mpr ⟨y,hy',mem_sdiff.mpr ⟨hp.subset hy,hn⟩⟩⟩

theorem connected_piece (hp : Component h.classes P h.J) (hc : ¬ h.blocked P) :
    (h.graph.induce (h.piece P)).Connected := by
  apply region_connected h.ordinary hp.connected hp.nonempty
  · intro q hq
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hq.2.2.1
    exact ⟨x,hx',h.spoke hx hq.1 (.inr (hp.subset hx'))⟩
  · intro e he hx hy
    by_cases hn : e.1 = e.2
    · exact .inl hn
    rcases mem_joins.mp he with he | ⟨B,hb,hx',hy',hd⟩
    · exact .inr (.inl (h.ordinary _ _ ⟨hn,.inl he⟩))
    rcases h.demand hb hx' hy' hn with he|⟨q,rfl⟩
    · exact .inr (.inl he)
    by_cases hu : h.used q
    · exact .inr (.inr (.inr (h.redundant hp hc hu hb hx hy hx' hy')))
    exact .inr (.inr (.inl ⟨q,⟨hu,hb,not_disjoint_iff.mpr ⟨_,hx',hx⟩,hd⟩,
      h.spoke hx' hu (.inr (hp.subset hx)),h.spoke hy' hu (.inr (hp.subset hy))⟩))

theorem ordinary_contact (hp : Component h.classes P h.J) (he : Links h.es P h.A) :
    Touching h.graph (h.piece P) h.drawing := by
  obtain ⟨x,hx,y,hy,he⟩ := he.touching (h.js.mono hp.subset h.child)
  exact ⟨_,site_region hx,_,site_region hy,h.ordinary _ _ he⟩

end Planar.Sweep.Overlay
end

-- Planar.SweepRimOverlayTerminals
section
/-!
# Assigning the reserved terminal spokes

A terminal center on a face meeting S belongs to the component
containing the chosen O site. A face missing S keeps every spoke,
so its class network can touch either terminal directly.
-/

namespace Planar.Sweep.Overlay

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  (h : Overlay V D) {d e : D} {x y : V} {q : h.Q} {P E X B T : Finset V}

def terminal (E : Finset V) (q : h.Q) := ¬ h.used q ∧ ¬ Disjoint (h.on q) h.S ∧
  ∃ d, h.chosen q d ∧ h.v d ∈ E

noncomputable def root (E : Finset V) := region h.site h.center E (h.terminal E)

theorem reserved (ho : ¬ Disjoint (h.on q) h.O) : ∃ d, h.chosen q d := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp ho
  obtain ⟨a,ha,rfl⟩ := mem_rim.mp hx
  have hh : ∃ b : D, Quotient.mk _ b = q ∧ h.v b ∈ h.O := ⟨a,ha,hx'⟩
  exact ⟨hh.choose,hh,rfl⟩

theorem chosen_spec (hd : h.chosen q d) : Quotient.mk _ d = q ∧ h.v d ∈ h.O := by
  obtain ⟨h,rfl⟩ := hd
  exact h.choose_spec

theorem chosen_edge (hu : ¬ h.used q) (hd : h.chosen q d) :
    h.graph.Adj (h.site (h.v d)) (h.center q) := by
  have hq := (h.chosen_spec hd).1
  have hp : h.keepSpoke d := by
    unfold keepSpoke
    rw [hq]
    exact ⟨hu,.inr (.inr hd)⟩
  exact show Attached h.σ h.τ h.v h.keepSpoke (h.v d) q from ⟨d,hp,rfl,hq⟩

theorem connected_root (he : Component h.es E X) :
    (h.graph.induce (h.root E)).Connected := by
  apply region_connected h.ordinary he.connected he.nonempty
  · rintro q ⟨hu,_,d,hd,hx⟩
    exact ⟨_,hx,h.chosen_edge hu hd⟩
  · intro e he _ _
    by_cases h' : e.1 = e.2
    · exact .inl h'
    · exact .inr (.inl (h.ordinary _ _ ⟨h',.inl he⟩))

theorem reaches (hp : Component h.classes P h.J)
    (hc : Contact h.es h.ds h.S P B T) (hb : B ⊆ X) (hx : X ⊆ h.C)
    (ho : B ⊆ h.O) (ho' : h.O ⊆ B ∪ T) :
    ∃ E, Component h.es E X ∧ Touching h.graph (h.piece P) (h.root E) := by
  obtain ⟨D,hd,hp',ht,hs⟩ := hc
  obtain ⟨x,hx',hxP⟩ := not_disjoint_iff.mp hp'
  obtain ⟨y,hy,hyB⟩ := not_disjoint_iff.mp ht
  have hn : x ≠ y := fun he => disjoint_left.mp h.jc (hp.subset hxP) (he.symm ▸ hx (hb hyB))
  rcases h.demand hd hx' hy hn with ha | ⟨q,rfl⟩
  · obtain ⟨E,hE,hh⟩ := Component.covers h.es (hb hyB)
    exact ⟨E,hE,_,site_region hxP,_,site_region hh,ha⟩
  have hu : ¬ h.used q := fun h' => h'.2.elim
    (fun h => disjoint_left.mp h hx' (hp.subset hxP))
    (fun h => disjoint_left.mp h hy (hx (hb hyB)))
  by_cases hm : Disjoint (h.on q) h.S
  · obtain ⟨E,hE,hh⟩ := Component.covers h.es (hb hyB)
    have hg : h.group P q := ⟨hu,hd,hp',.inl hm⟩
    exact ⟨E,hE,_,hub_region hg,_,site_region hh,(h.spoke hy hu (.inl hm)).symm⟩
  obtain ⟨d,hd⟩ := h.reserved (fun hh => ht (hh.mono_right ho))
  obtain ⟨hq,hO⟩ := h.chosen_spec hd
  have hv : h.v d ∈ h.on q := mem_rim.mpr ⟨d,hq,rfl⟩
  have hB := (mem_union.mp (ho' hO)).resolve_right
    (disjoint_left.mp (hs.resolve_left hm) hv)
  obtain ⟨E,hE,hh⟩ := Component.covers h.es (hb hB)
  have he : h.terminal E q := ⟨hu,hm,d,hd,hh⟩
  exact ⟨E,hE,_,site_region hxP,_,hub_region he,h.spoke hx' hu (.inr (hp.subset hxP))⟩

end Planar.Sweep.Overlay
end

-- Planar.SweepRimOverlaySeparate
section
/-!
# Disjointness in the simultaneous drawing

The second layer never competes for the centers of the first.
The reserved spoke is unique, so distinct terminal components
cannot use the same center.
-/

namespace Planar.Sweep.Overlay

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  (h : Overlay V D) {P B E F X : Finset V} {c d : h.Q → Prop}

theorem apart (hs : Disjoint E F) (hr : ∀ q, c q → ¬ d q) :
    Disjoint (region h.site h.center E c) (region h.site h.center F d) := by
  apply Set.disjoint_left.mpr
  rintro z (⟨x,hx,rfl⟩|⟨q,hq,rfl⟩) (⟨y,hy,he⟩|⟨r,hr',he⟩)
  · exact disjoint_left.mp hs hx (Sum.inl.inj (Sum.inl.inj he) ▸ hy)
  · cases he
  · cases he
  · exact hr q hq (Sum.inr.inj (Sum.inl.inj he) ▸ hr')

theorem drawing_apart (hs : Disjoint h.A E) :
    Disjoint h.drawing (region h.site h.center E c) := by
  apply Set.disjoint_left.mpr
  rintro z (⟨x,hx,rfl⟩|⟨q,hq,rfl⟩) (⟨y,hy,he⟩|⟨r,hr',he⟩)
  · exact disjoint_left.mp hs hx (Sum.inl.inj (Sum.inl.inj he) ▸ hy)
  · cases he
  · cases he
  · cases he

theorem piece_disjoint (hp : Component h.classes P h.J)
    (hb : Component h.classes B h.J) (hn : P ≠ B) : Disjoint (h.piece P) (h.piece B) := by
  have hd := hp.disjoint hb hn
  apply h.apart hd
  intro q hq hq'
  have he := Contact.link (es := h.es) (ds := h.ds) (U := h.S) (C := P) (G := B)
    (T := h.O) ⟨_,hq.2.1,hq.2.2.1,hq'.2.2.1,hq.2.2.2⟩
  exact hp.closed (he.mono Subset.rfl (subset_sdiff.mpr ⟨hb.subset,hd.symm⟩))

theorem root_disjoint (hs : Disjoint E F) : Disjoint (h.root E) (h.root F) := by
  apply h.apart hs
  rintro q ⟨_,_,a,ha,ha'⟩ ⟨_,_,b,hb,hb'⟩
  exact disjoint_left.mp hs ha' ((h.unique hb ha) ▸ hb')

theorem piece_root (hp : Component h.classes P h.J) (he : E ⊆ h.C) :
    Disjoint (h.piece P) (h.root E) := by
  apply h.apart (h.jc.mono hp.subset he)
  rintro q hq ⟨_,hs,d,hd,_⟩
  obtain ⟨hQ,hO⟩ := h.chosen_spec hd
  exact disjoint_left.mp (hq.2.2.2.resolve_left hs) (mem_rim.mpr ⟨d,hQ,rfl⟩) hO

theorem piece_drawing (hp : Component h.classes P h.J) :
    Disjoint (h.piece P) h.drawing :=
  (h.drawing_apart (h.js.symm.mono h.child hp.subset)).symm

theorem drawing_root (he : E ⊆ h.C) : Disjoint h.drawing (h.root E) :=
  h.drawing_apart (h.ac.mono_right he)

end Planar.Sweep.Overlay
end

-- Planar.SweepRimOverlayCount
section
/-!
# Counting classes with a common child contact

Each unblocked class with both terminal contacts now touches three
different connected sets in one plane graph. This applies to
ordinary witnesses and to the sector witnesses on faces.
-/

namespace Planar.Sweep.Overlay

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  (h : Overlay V D) {P B E F X G T : Finset V}

def meets (P : Finset V) := Touching h.graph (h.piece P) h.drawing

theorem count (hs : Spans (joins h.es h.ds h.J h.C) h.A) (hn : h.A.Nonempty)
    (hg : G ⊆ h.O) (ht : T ⊆ h.O) (ho : h.O = G ∪ T)
    (hf : F ⊆ h.C) (hgf : Disjoint G F) (htf : T ⊆ F) :
    Few h.classes h.J (fun P => ¬ h.blocked P ∧ h.meets P ∧ Paired h.es h.ds h.S G T P)
      (2 * ((components h.es G).card + (components h.es F).card) - 2) := by
  intro t hh
  obtain ⟨_,_,_,_,_,hp⟩ := h.plane
  let X := fun i : t => h.piece i.val
  let Z := fun j : components h.es G => h.root j.val
  let W := fun k : components h.es F => h.root k.val
  have hc (i : t) := (hh _ i.property).1
  have hz (j : components h.es G) := mem_components.mp j.property
  have hw (k : components h.es F) := mem_components.mp k.property
  have hg' := hg.trans h.target
  rw [← Fintype.card_coe,← Fintype.card_coe,← Fintype.card_coe]
  apply network_three hp (X := X) (Y := h.drawing) (Z := Z) (W := W)
    (fun i => h.connected_piece (hc i) (hh _ i.property).2.1) (h.connected_child hs hn)
    (fun j => h.connected_root (hz j)) (fun k => h.connected_root (hw k))
  · exact fun i j he => h.piece_disjoint (hc i) (hc j) (fun h => he (Subtype.ext h))
  · exact fun i j he => h.root_disjoint ((hz i).disjoint (hz j) (fun h => he (Subtype.ext h)))
  · exact fun i j he => h.root_disjoint ((hw i).disjoint (hw j) (fun h => he (Subtype.ext h)))
  · exact fun i => h.piece_drawing (hc i)
  · exact fun i j => h.piece_root (hc i) ((hz j).subset.trans hg')
  · exact fun i k => h.piece_root (hc i) ((hw k).subset.trans hf)
  · exact fun j => h.drawing_root ((hz j).subset.trans hg')
  · exact fun k => h.drawing_root ((hw k).subset.trans hf)
  · exact fun j k => h.root_disjoint (hgf.mono (hz j).subset (hw k).subset)
  · exact fun i => (hh _ i.property).2.2.1
  · intro i
    obtain ⟨D,hD,he⟩ := h.reaches (hc i) (hh _ i.property).2.2.2.1
      Subset.rfl hg' hg (subset_of_eq ho)
    exact ⟨⟨D,mem_components.mpr hD⟩,he⟩
  · intro i
    obtain ⟨D,hD,he⟩ := h.reaches (hc i) (hh _ i.property).2.2.2.2
      htf hf ht (by rw [ho,union_comm])
    exact ⟨⟨D,mem_components.mpr hD⟩,he⟩

end Planar.Sweep.Overlay
end

-- Planar.SweepRimOverlaySelect
section
/-!
# Selecting entire classes of the preceding center

Keep all blocked classes, and the classes with a witness in the
simultaneous drawing. There are at most 776 of the first kind and
thirteen more in a held transition. A full transition has at most
one class altogether.
-/

namespace Planar.Sweep.Overlay

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  (h : Overlay V D) {P B E F X G T K W H : Finset V}

theorem pairs (hc : Contacts h.es h.ds h.S H G)
    (hj : H \ h.S = h.J) (ho : Hᶜ = h.O) :
    Few h.classes h.J (fun P => ¬ Paired h.es h.ds h.S G (H ∪ G)ᶜ P) 3 := by
  unfold classes
  rw [← hj,← ho]
  exact hc.exceptions.of_imp fun _ hp hn h' => hn ⟨hc.last hp,h'⟩

theorem held (hc : Contacts h.es h.ds h.S H G)
    (hj : H \ h.S = h.J) (ho : Hᶜ = h.O)
    (hs : Spans (joins h.es h.ds h.J h.C) h.A) (hn : h.A.Nonempty)
    (hg : G ⊆ h.O) (hg' : Spans h.es G) (hf : (components h.es (h.C \ G)).card ≤ 5) :
    Few h.classes h.J (fun P => ¬ h.blocked P ∧ h.meets P) 13 := by
  let T := (H ∪ G)ᶜ
  have ht : T ⊆ h.O := by rw [← ho]; exact compl_subset_compl.mpr subset_union_left
  have he : h.O = G ∪ T := by
    apply Subset.antisymm _ (union_subset hg ht)
    intro x hx
    by_cases h : x ∈ G
    · exact mem_union_left _ h
    · rw [← ho] at hx
      exact mem_union_right _ (mem_compl.mpr fun hh => (mem_union.mp hh).elim (mem_compl.mp hx) h)
  have hd : Disjoint G (h.C \ G) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have htf : T ⊆ h.C \ G := fun _ h' => mem_sdiff.mpr ⟨h.target (ht h'),
    fun h => mem_compl.mp h' (mem_union_right _ h)⟩
  have h₁ := h.count hs hn hg ht he sdiff_subset hd htf
  have h₂ := h.pairs hc hj ho
  have h₃ := connected_count hg'
  apply (h₁.mono (show 2 * ((components h.es G).card +
      (components h.es (h.C \ G)).card) - 2 ≤ 10 by omega)).combine h₂
  intro P _ hp
  by_cases hh : Paired h.es h.ds h.S G T P
  · exact .inl ⟨hp.1,hp.2,hh⟩
  · exact .inr hh

theorem selected (hc : Compressed h.map h.J h.S h.C h.A K W)
    (hs : Spans (joins h.es h.ds h.J h.C) h.A) (hn : h.A.Nonempty)
    (ht : Transition h.es h.ds h.J h.S h.O X G) (hC : h.C = X ∪ h.O) :
    Few h.classes h.J (fun P => h.blocked P ∨ h.meets P) 789 := by
  rcases ht.joined with ⟨_,hsp⟩ | ⟨_,H,hj,ho,hct⟩
  · exact ((Few.all.mpr (connected_count hsp)).mono (by decide : 1 ≤ 789)).of_imp
      (fun _ _ _ => trivial)
  have h₁ := h.held hct hj ho hs hn ht.held ht.connected (by rw [hC]; exact ht.rest)
  have hy : h.Cᶜ ⊆ h.J ∪ h.S := by
    rw [hC,ht.inside]
    exact union_subset_union_right sdiff_subset
  have h₂ := hc.conflict_count h.js (by rw [hC]; exact ht.center_inside) hy h.classes
  apply h₂.combine h₁
  intro P _ hp
  by_cases h' : h.blocked P
  · exact .inl h'
  · exact .inr ⟨h',hp.resolve_left h'⟩

end Planar.Sweep.Overlay
end

-- Planar.SweepRimSharedCost
section
/-!
# Shared-label cost on a joining face missing the opposite shore

Count two transition occurrences for every represented component.
The compressed cut pays for any excess over the ordinary transitions
of the region containing the selected components.
-/

namespace Planar.Sweep.Compressed

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V}
  {hm : RotationMap es σ τ v} {J S C A K W Y E : Finset V}
  {q : Face σ τ} {d : D} {t : Finset (Finset V)}
  (h : Compressed hm J S C A K W)

include h

theorem shared_cost (hjs : Disjoint J S) (hr : rim v q ⊆ J ∪ S)
    (ht : t ⊆ components es J) (hs : ∀ E ∈ t, E ⊆ shared es Cᶜ A J)
    (hY : Y ⊆ Cᶜ) (htY : ∀ E ∈ t, E ⊆ Y)
    (hn : ∀ E ∈ touched v t q, ¬ rim v q ⊆ E)
    (hh : rim v q ⊆ Y → 2 ≤ (touched v t q).card) :
    2 * (touched v t q).card ≤ (events v q Y).card + (faceDebits hm K W q).card := by
  have hc := hm.occurrence_count ht hn
  apply hc.trans
  apply h.cost hY
  · intro a ha
    obtain ⟨E,hE,he⟩ := mem_occurrences.mp ha
    have hh := (mem_touched.mp hE).1
    exact h.step hjs (mem_components.mp (ht hh)) (hs E hh) hr he
  · intro a ha
    obtain ⟨E,hE,he⟩ := mem_occurrences.mp ha
    have hs := htY E (mem_touched.mp hE).1
    by_cases h : v a ∈ E
    · exact .inl (hs h)
    · exact .inr (hs (Classical.byContradiction
        (fun h' => (mem_changes.mp he).2 (iff_of_false h h'))))
  · intro hY'
    have := hh hY'
    omega

end Planar.Sweep.Compressed
end

-- Planar.SweepRimStrips
section
/-!
# A second partition adapted to a joined class

Keep an entire ordinary component outside C if it misses the child
drawing A. Inside the other components keep just the sites of J.
The labels visited by a joined class P in this domain are the union
of its outside components and its individual ordinary J components
in the shared region.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V}
  {ds : Charges V} {J S O C A P E : Finset V}
  {t u z : Finset (Finset V)}

structure Strips (es : Edges V) (J C A P : Finset V)
    (t u z : Finset (Finset V)) : Prop where
  child : t = visits es Cᶜ A
  outer : u = visits es Cᶜ (P \ t.biUnion id)
  inner : z = visits es J (P ∩ t.biUnion id)
  class_sites : P ⊆ J
  inner_sites : ∀ E ∈ z, E ⊆ P
  shared_sites : ∀ E ∈ z, E ⊆ shared es Cᶜ A J
  inner_part : ∀ E ∈ z, E ⊆ t.biUnion id
  apart : Disjoint t u
  distinct : Disjoint z u
  combined : ∃ H, P ⊆ H ∧ visits es H P = z ∪ u

namespace Strips

variable (h : Strips es J C A P t u z)

include h

theorem child_subset : t ⊆ components es Cᶜ := h.child.symm ▸ visits_subset

theorem outer_subset : u ⊆ components es Cᶜ := h.outer.symm ▸ visits_subset

theorem inner_subset : z ⊆ components es J := h.inner.symm ▸ visits_subset

theorem all_components : ∃ H, z ∪ u ⊆ components es H := by
  obtain ⟨H,_,hh⟩ := h.combined
  exact ⟨H,hh ▸ visits_subset⟩

theorem separate : (↑(z ∪ u) : Set (Finset V)).PairwiseDisjoint id := by
  obtain ⟨H,hh⟩ := h.all_components
  exact fun _ h _ h' he => (mem_components.mp (hh h)).disjoint (mem_components.mp (hh h')) he

theorem class_cover : P ⊆ (z ∪ u).biUnion id := by
  obtain ⟨H,hp,hh⟩ := h.combined
  rw [← hh]
  exact visits_cover hp

theorem outer_away : Disjoint (t.biUnion id) (u.biUnion id) :=
  selection_disjoint h.child_subset h.outer_subset h.apart

end Strips

omit [Fintype V] in
theorem visits_complete {Y : Finset V}
    (ht : ∀ E ∈ t, Component es E Y ∧ ¬ Disjoint E P)
    (hp : P ⊆ t.biUnion id) : visits es Y P = t := by
  ext E
  refine ⟨?_,fun h => mem_visits.mpr (ht E h)⟩
  intro h
  obtain ⟨he,hp'⟩ := mem_visits.mp h
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hp'
  obtain ⟨D,hD,hh⟩ := mem_biUnion.mp (hp hx')
  rwa [he.same (ht D hD).1 (fun h => disjoint_left.mp h hx hh)]

end Planar.Sweep
end

-- Planar.SweepRimTouches
section
/-!
# Touches in a partition of labels

A label touched together with another disjoint label cannot contain
the rim. On a disjoint union of two families, touched cardinalities
add even when the underlying rim has repeated sites.
-/

namespace Planar.Sweep.Interface

open Finset Demand Equiv Rotation

variable {V D : Type} [DecidableEq V] [Fintype D]
  {ρ : Perm D} {v : D → V} {q : Quotient (orb ρ)}
  {X Y E C : Finset V} {t u : Finset (Finset V)}

theorem touched_union (v : D → V) (q : Quotient (orb ρ)) (hd : Disjoint t u) :
    (touched v (t ∪ u) q).card = (touched v t q).card + (touched v u q).card := by
  classical
  have he : touched v (t ∪ u) q = touched v t q ∪ touched v u q := by
    ext E
    simp only [mem_touched,mem_union,or_and_right]
  have hs : Disjoint (touched v t q) (touched v u q) :=
    disjoint_left.mpr fun _ h h' =>
      disjoint_left.mp hd (mem_touched.mp h).1 (mem_touched.mp h').1
  rw [he,card_union_of_disjoint hs]

theorem touched_proper (hd : (t : Set (Finset V)).PairwiseDisjoint id)
    (hn : 2 ≤ (touched v t q).card) (E) (hE : E ∈ touched v t q) :
    ¬ rim v q ⊆ E := by
  intro hh
  have hs : touched v t q ⊆ {E} := by
    intro C hC
    apply mem_singleton.mpr
    by_contra hn
    exact (mem_touched.mp hC).2 ((hd (mem_touched.mp hC).1
      (mem_touched.mp hE).1 hn).symm.mono_left hh)
  have := card_le_card hs
  rw [card_singleton] at this
  omega

theorem touched_empty (hs : ∀ E ∈ t, E ⊆ X) (hd : Disjoint (rim v q) X) :
    touched v t q = ∅ := by
  apply eq_empty_of_forall_notMem
  intro E hE
  exact (mem_touched.mp hE).2 (hd.mono_right (hs E (mem_touched.mp hE).1))

theorem touched_some (hs : X ⊆ t.biUnion id) (hh : ¬ Disjoint (rim v q) X) :
    1 ≤ (touched v t q).card := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hh
  obtain ⟨E,hE,he⟩ := mem_biUnion.mp (hs hx')
  exact card_pos.mpr ⟨E,mem_touched.mpr ⟨hE,not_disjoint_iff.mpr ⟨x,hx,he⟩⟩⟩

end Planar.Sweep.Interface
end

-- Planar.SweepRimStripJoins
section
/-!
# The two systems of joins on the component labels

The child uses only rims missing J for its projected joins. The
older class uses rims meeting J and missing S or O. Additional
contacts where no inner label appears are recorded separately.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {ρ : Perm D} {v : D → V} {es : Edges V} {ds : Charges V}
  {J S O C A P : Finset V} {t u z : Finset (Finset V)} {q : Quotient (orb ρ)}

noncomputable def freeFaces (ρ : Perm D) (v : D → V) (J : Finset V) := by
  classical
  exact univ.filter (fun q : Quotient (orb ρ) => Disjoint (rim v q) J)

noncomputable def classFaces (ρ : Perm D) (v : D → V) (J S O : Finset V) := by
  classical
  exact univ.filter (fun q : Quotient (orb ρ) => ¬ Disjoint (rim v q) J ∧
    (Disjoint (rim v q) S ∨ Disjoint (rim v q) O))

noncomputable def extraFaces (ρ : Perm D) (v : D → V) (A P : Finset V)
    (z : Finset (Finset V)) := by
  classical
  exact univ.filter (fun q : Quotient (orb ρ) => ¬ Disjoint (rim v q) A ∧
    ¬ Disjoint (rim v q) P ∧ touched v z q = ∅)

omit [Fintype V] in
theorem mem_freeFaces : q ∈ freeFaces ρ v J ↔ Disjoint (rim v q) J := by
  classical
  simp [freeFaces]

omit [Fintype V] in
theorem mem_classFaces : q ∈ classFaces ρ v J S O ↔ ¬ Disjoint (rim v q) J ∧
    (Disjoint (rim v q) S ∨ Disjoint (rim v q) O) := by
  classical
  simp [classFaces]

omit [Fintype V] in
theorem mem_extraFaces : q ∈ extraFaces ρ v A P z ↔ ¬ Disjoint (rim v q) A ∧
    ¬ Disjoint (rim v q) P ∧ touched v z q = ∅ := by
  classical
  simp [extraFaces]

namespace Strips

variable (h : Strips es J C A P t u z)

include h

theorem child_count (hf : Facial es ds ρ v) (ha : A ⊆ Cᶜ)
    (hsp : Spans (joins es ds J C) A) :
    t.card ≤ 1 + ∑ q ∈ freeFaces ρ v J, joinCost v t q := by
  rw [h.child]
  apply Carried.count _ Subset.rfl
  apply carried ha hsp (uses_joins hf ha _)
  intro q hq hd hr
  have hh := hd.resolve_left (fun h => hq (mem_freeFaces.mpr h))
  exact ⟨_,hr,fun _ h => mem_compl.mpr (disjoint_left.mp hh h),inter_subset_right⟩

theorem class_count (hf : Facial es ds ρ v) (hsp : Spans (joins es ds S O) P) :
    z.card + u.card ≤ 1 + ∑ q ∈ classFaces ρ v J S O, joinCost v (z ∪ u) q := by
  obtain ⟨H,hp,hh⟩ := h.combined
  rw [← card_union_of_disjoint h.distinct,← hh]
  apply Carried.count _ Subset.rfl
  apply carried hp hsp (uses_joins hf hp _)
  intro q hq hd _
  have hj : Disjoint (rim v q) J := Classical.byContradiction
    (fun h => hq (mem_classFaces.mpr ⟨h,hd⟩))
  refine ⟨∅,?_,empty_subset _,?_⟩
  · intro E he he'
    exact (not_nonempty_empty (he'.mono he.1)).elim
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    exact (disjoint_left.mp hj hb (h.class_sites ha)).elim

end Strips

end Planar.Sweep
end

-- Planar.SweepRimStripCost
section
/-!
# Cost of the older projected class on its joining faces

When S is missing, any step out of a J component immediately enters
O and leaves the child region. When O is missing, use the compressed
sector estimate. The outer labels are paid by the changes of their
own ordinary components in either case.
-/

namespace Planar.Sweep.Strips

open Finset Demand Equiv Rotation Interface Stellation

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V}
  {hm : RotationMap es σ τ v} {J S O C A K W P : Finset V}
  {q : Face σ τ} {t u z : Finset (Finset V)}
  (h : Strips es J C A P t u z)

include h

theorem inner_events (hm : RotationMap es σ τ v) (ho : O ⊆ C) (hr : rim v q ⊆ J ∪ O) :
    occurrences v z q ⊆ events v q (t.biUnion id) := by
  intro d hd
  obtain ⟨E,hE,he⟩ := mem_occurrences.mp hd
  have hz := (mem_touched.mp hE).1
  have hs : O ⊆ (t.biUnion id)ᶜ := fun _ hO => mem_compl.mpr
    fun h' => mem_compl.mp (selection_subset h.child_subset h') (ho hO)
  refine mem_changes.mpr ⟨(mem_changes.mp he).1,?_⟩
  rcases hm.component_step (mem_components.mp (h.inner_subset hz)) hr he with
    ⟨hx,hy⟩|⟨hx,hy⟩
  · exact fun h' => mem_compl.mp (hs hy) (h'.mp (h.inner_part E hz hx))
  · exact fun h' => mem_compl.mp (hs hy) (h'.mpr (h.inner_part E hz hx))

theorem class_cost (hc : Compressed hm J S C A K W) (hjs : Disjoint J S)
    (ho : O ⊆ C) (hr : rim v q ⊆ J ∪ O ∨ rim v q ⊆ J ∪ S)
    (hn : 2 ≤ (touched v (z ∪ u) q).card) :
    2 * (touched v (z ∪ u) q).card ≤
      degree (σ * τ) (hm.exits ((t ∪ u).biUnion id)ᶜ) q + (faceDebits hm K W q).card := by
  have hh := touched_proper h.separate hn
  have hz (E) (hE : E ∈ touched v z q) : ¬ rim v q ⊆ E :=
    hh E (mem_touched.mpr ⟨mem_union_left _ (mem_touched.mp hE).1,(mem_touched.mp hE).2⟩)
  have hu (E) (hE : E ∈ touched v u q) : ¬ rim v q ⊆ E :=
    hh E (mem_touched.mpr ⟨mem_union_right _ (mem_touched.mp hE).1,(mem_touched.mp hE).2⟩)
  have h₁ := (hm.occurrence_count h.outer_subset hu).trans
    (card_le_card (hm.occurrence_events h.outer_subset))
  have h₂ : 2 * (touched v z q).card ≤ (events v q (t.biUnion id)).card +
      (faceDebits hm K W q).card := by
    rcases hr with hr|hr
    · exact ((hm.occurrence_count h.inner_subset hz).trans
        (card_le_card (h.inner_events hm ho hr))).trans (Nat.le_add_right _ _)
    · apply hc.shared_cost hjs hr h.inner_subset h.shared_sites
        (selection_subset h.child_subset) h.inner_part hz
      intro hr'
      have hd : Disjoint (rim v q) (u.biUnion id) := h.outer_away.mono_left hr'
      have he := touched_empty (t := u) (fun _ h => subset_biUnion_of_mem id h) hd
      rwa [touched_union v q h.distinct,he,card_empty,Nat.add_zero] at hn
  have h₃ := hm.events_cost (q := q) h.child_subset h.outer_subset h.apart
  rw [touched_union v q h.distinct]
  omega

end Planar.Sweep.Strips
end

-- Planar.SweepRimStripDebit
section
/-!
# Charging an additional contact on a face

A contact with no inner label on the face sees an outer label and a
child label. Both occur as distinct full ordinary components of the
selected shore. The face pays one additional unit even if it is also
used to join older labels.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface Stellation
open scoped Classical

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es : Edges V}
  {hm : RotationMap es σ τ v} {J S O C A K W P : Finset V}
  {q : Face σ τ} {t u z : Finset (Finset V)}

noncomputable def stripFee (v : D → V) (J S O A P : Finset V)
    (t u z : Finset (Finset V)) (q : Quotient (orb ρ)) :=
  (if q ∈ freeFaces ρ v J then joinCost v t q else 0) +
  (if q ∈ classFaces ρ v J S O then joinCost v (z ∪ u) q else 0) +
  (if q ∈ extraFaces ρ v A P z then 1 else 0)

namespace Strips

variable (h : Strips es J C A P t u z)

include h

theorem basic_cost (hm : RotationMap es σ τ v) (hn : 2 ≤ (touched v (t ∪ u) q).card) :
    2 * (touched v (t ∪ u) q).card ≤
      degree (σ * τ) (hm.exits ((t ∪ u).biUnion id)ᶜ) q := by
  apply hm.touched_cost (fun _ => selection_component (union_subset h.child_subset h.outer_subset))
    (disjoint_left.mpr fun _ h h' => mem_compl.mp h' h) _ hn
  rw [union_compl]
  exact subset_univ _

theorem additional (ha : A ⊆ Cᶜ) (hq : q ∈ extraFaces (σ * τ) v A P z) :
    2 ≤ (touched v (t ∪ u) q).card ∧
      joinCost v (z ∪ u) q + 2 ≤ (touched v (t ∪ u) q).card := by
  obtain ⟨hA,hP,hz⟩ := mem_extraFaces.mp hq
  have ht := touched_some (t := t) (v := v) (q := q)
    (show A ⊆ t.biUnion id from h.child.symm ▸ visits_cover ha) hA
  have hu := touched_some h.class_cover hP
  unfold joinCost
  rw [touched_union v q h.distinct,hz,card_empty] at hu ⊢
  rw [touched_union v q h.apart]
  omega

theorem strip_cost (hc : Compressed hm J S C A K W) (hjs : Disjoint J S)
    (ho : O ⊆ C) (hcov : J ∪ S ∪ O = univ) (ha : A ⊆ Cᶜ)
    (hn : 0 < stripFee v J S O A P t u z q) :
    2 * stripFee v J S O A P t u z q + 2 ≤
      degree (σ * τ) (hm.exits ((t ∪ u).biUnion id)ᶜ) q + (faceDebits hm K W q).card := by
  by_cases hf : q ∈ freeFaces (σ * τ) v J
  · have hh := mem_freeFaces.mp hf
    have hc' : q ∉ classFaces (σ * τ) v J S O := fun h => (mem_classFaces.mp h).1 hh
    have he : q ∉ extraFaces (σ * τ) v A P z :=
      fun h' => (mem_extraFaces.mp h').2.1 (hh.mono_right h.class_sites)
    simp only [stripFee,hf,hc',he,if_true,if_false,Nat.add_zero,joinCost] at hn ⊢
    have ht := touched_union v q h.apart
    have := h.basic_cost hm (q := q) (by omega)
    omega
  by_cases he : q ∈ extraFaces (σ * τ) v A P z
  · obtain ⟨hb,hh⟩ := h.additional ha he
    have := h.basic_cost hm hb
    simp only [stripFee,hf,he,if_true,if_false,Nat.zero_add]
    split <;> omega
  by_cases ht : q ∈ classFaces (σ * τ) v J S O
  swap
  · simp [stripFee,hf,he,ht] at hn
  simp only [stripFee,hf,he,ht,if_true,if_false,Nat.zero_add,Nat.add_zero,joinCost] at hn ⊢
  have hr : rim v q ⊆ J ∪ O ∨ rim v q ⊆ J ∪ S := by
    have hsub : rim v q ⊆ J ∪ S ∪ O := by rw [hcov]; exact subset_univ _
    rcases (mem_classFaces.mp ht).2 with h|h
    · left
      intro x hx
      rcases mem_union.mp (hsub hx) with ha|ha
      · exact mem_union_left _ ((mem_union.mp ha).resolve_right (disjoint_left.mp h hx))
      · exact mem_union_right _ ha
    · exact .inr (fun _ hx => (mem_union.mp (hsub hx)).resolve_right (disjoint_left.mp h hx))
  have := h.class_cost hc hjs ho hr (by omega)
  omega

end Strips

end Planar.Sweep
end

-- Planar.SweepRimStripTotal
section
/-!
# Summing the local charges

The binary cut for a selected family of components has an exact
rank identity. Its degree surplus pays the projected join costs
and the additional contacts, together with the compressed allowance.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface Stellation
open scoped Classical

variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D]
  {σ τ ρ : Perm D} {v : D → V} {es : Edges V}
  {hm : RotationMap es σ τ v} {J S O C A K W P : Finset V}
  {t u z : Finset (Finset V)}

omit [DecidableEq V] [Fintype V] in
theorem all_degrees (σ τ : Perm D) :
    ∑ q, degree σ τ q = (moved τ).card := by
  rw [← degree_sum σ τ]
  symm
  apply sum_subset (subset_univ _)
  intro q _ hn
  exact Nat.eq_zero_of_not_pos (fun h => hn (positive_active h))

namespace Strips

variable (h : Strips es J C A P t u z)

include h

theorem fee_total (hc : Compressed hm J S C A K W) (hjs : Disjoint J S)
    (ho : O ⊆ C) (hcov : J ∪ S ∪ O = univ) (ha : A ⊆ Cᶜ) :
    let β := hm.exits ((t ∪ u).biUnion id)ᶜ
    2 * (∑ q : Face σ τ, stripFee v J S O A P t u z q) +
      (active (σ * τ) β).card * 2 ≤ (moved β).card + 776 := by
  intro β
  let F := active (σ * τ) β
  have hh (q : Face σ τ) (_ : q ∈ univ) :
      2 * stripFee v J S O A P t u z q + (if q ∈ F then 2 else 0) ≤
        degree (σ * τ) β q + (faceDebits hm K W q).card := by
    by_cases hn : 0 < stripFee v J S O A P t u z q
    · have h' := h.strip_cost hc hjs ho hcov ha hn
      change _ ≤ degree (σ * τ) β q + _ at h'
      split <;> omega
    split
    · rename_i hq
      have hh := dual_degree hm.inv ((· ∈ ((t ∪ u).biUnion id)ᶜ) ∘ v)
        (σ := σ) (fun d => congrArg (· ∈ ((t ∪ u).biUnion id)ᶜ)
          ((hm.vertices ..).mp (orb_apply σ d))) q hq
      change 2 ≤ degree (σ * τ) β q at hh
      omega
    · omega
  have hs := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const_nat (fun _ _ => rfl),sum_add_distrib,all_degrees] at hs
  exact hs.trans (Nat.add_le_add_left hc.total_debits _)

theorem fee_bound [Nonempty V] (hc : Compressed hm J S C A K W) (hjs : Disjoint J S)
    (ho : O ⊆ C) (hcov : J ∪ S ∪ O = univ) (ha : A ⊆ Cᶜ) (hn : A.Nonempty)
    (he : Connects es) (hf : (components es C).card ≤ 5) :
    (∑ q : Face σ τ, stripFee v J S O A P t u z q) ≤ t.card + u.card + 392 := by
  let T := t ∪ u
  have ht : T ⊆ components es Cᶜ := union_subset h.child_subset h.outer_subset
  have hn' : T.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨E,hE,_⟩ := mem_biUnion.mp (visits_cover (es := es) ha hx)
    exact ⟨E,mem_union_left _ (h.child.symm ▸ hE)⟩
  have hw := selection_complement he ht hn'
  rw [compl_compl] at hw
  have hr := (hm.binary he (T.biUnion id)ᶜ).1
  rw [compl_compl,selection_eq ht] at hr
  have hs := h.fee_total hc hjs ho hcov ha
  dsimp only at hs
  have hh : T.card = t.card + u.card := card_union_of_disjoint h.apart
  unfold edgeCount at hr
  unfold T at *
  unfold RotationMap.exits at hs
  omega

end Strips

end Planar.Sweep
end
