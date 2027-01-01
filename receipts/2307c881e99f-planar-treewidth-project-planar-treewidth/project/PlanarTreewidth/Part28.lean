import PlanarTreewidth.Part27

/-!
# Counting and reading contacts
-/

set_option linter.unusedSectionVars false

-- Planar.MachineRingDegree
section
/-!
# Counting the incidences at exceptional radial vertices

At every active vertex a primal cut entering the vertex has to leave
again. A rank bound therefore controls the total degree at vertices
whose degree in the interface exceeds two.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

theorem cut_zero (h : a ∉ P.border X) : P.cut X a = 0 := by
  have hh := P.cut_abs X a
  rw [if_neg h] at hh
  omega

theorem cut_one (h : a ∈ P.border X) : (P.cut X a).natAbs = 1 :=
  (P.cut_abs X a).trans (if_pos h)

theorem second (h : P.Dual D) (hd : regular D)
    (hs : P.border X ⊆ H) (ha : a ∈ P.border X) (hx : D.Touch x a) :
    ∃ b ∈ sectionAt D H x, b ≠ a ∧ b ∈ P.border X := by
  by_contra hn
  have hh := div_zero h hs x
  rw [div_section,sum_eq_single_of_mem a (mem_section.mpr ⟨hs ha,hx⟩)] at hh
  · have hs := fee_inside (c := P.cut X) hd hx
    rw [hh,cut_one ha] at hs
    cases hs
  · intro b hb he
    have hh : b ∉ P.border X := fun hm => hn ⟨b,hb,he,hm⟩
    rw [fee,cut_zero hh,zero_mul]

theorem deg_lower (h : P.Dual D) (hd : regular D)
    (hx : D.Active (boundary P X Y) x) :
    2 ≤ (sectionAt D (boundary P X Y) x).card := by
  obtain ⟨a,ha,ht⟩ := hx
  have hb : ∃ b ∈ sectionAt D (boundary P X Y) x, b ≠ a := by
    rcases mem_union.mp ha with hm | hm
    · obtain ⟨b,hb,he,_⟩ := second h hd (H := boundary P X Y) subset_union_left hm ht
      exact ⟨b,hb,he⟩
    · obtain ⟨b,hb,he,_⟩ := second h hd (H := boundary P X Y) subset_union_right hm ht
      exact ⟨b,hb,he⟩
  obtain ⟨b,hb,he⟩ := hb
  exact one_lt_card.mpr ⟨b,hb,a,mem_section.mpr ⟨ha,ht⟩,he⟩

theorem degree_sum (D : Arcs E R) (H : Finset E) :
    ∑ x, (sectionAt D H x).card ≤ 2 * H.card := by
  have hh (x : R) : (sectionAt D H x).card =
      ∑ a ∈ H, if D.tail a = x ∨ D.head a = x then 1 else 0 := by
    simp [sectionAt]
  simp_rw [hh]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _a ∈ H, (2 : ℕ) := by
      refine sum_le_sum (fun a _ => ?_)
      calc
        _ ≤ ∑ x, ((if x = D.tail a then 1 else 0) + (if x = D.head a then 1 else 0)) := by
          apply sum_le_sum
          intro x _
          split_ifs <;> grind
        _ = 2 := by simp [sum_add_distrib]
    _ = _ := by simp [Nat.mul_comm]

noncomputable def extras (D : Arcs E R) (H : Finset E) (x : R) :=
  if 2 < (sectionAt D H x).card then (sectionAt D H x).card else 0

theorem extras_bound (h : P.Dual D) (hd : regular D)
    (hf : F.card ≤ (active D (boundary P X Y)).card)
    (hc : (boundary P X Y \ F).card ≤ r) :
    ∑ x, extras D (boundary P X Y) x ≤ 6 * r := by
  classical
  let H := boundary P X Y
  have he : ∑ x, (extras D H x + if x ∈ active D H then 6 else 0) ≤
      ∑ x, 3 * (sectionAt D H x).card := by
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ active D H
    · have ht : 2 ≤ (sectionAt D H x).card := deg_lower h hd (mem_filter.mp hx).2
      unfold extras
      split_ifs <;> omega
    · unfold extras
      split_ifs <;> omega
  rw [sum_add_distrib,← Finset.mul_sum] at he
  have hsum : ∑ x, (if x ∈ active D H then 6 else 0) = (active D H).card * 6 := by simp
  rw [hsum] at he
  have hsize := degree_sum D H
  have hh : H.card - F.card ≤ (H \ F).card := le_card_sdiff _ _
  change ∑ x, extras D H x ≤ _
  change F.card ≤ (active D H).card at hf
  change (H \ F).card ≤ _ at hc
  omega

end Planar.Sweep.Short
end

-- Planar.MachineTrail
section
/-!
# Connected directed trails represented by edge sets

Keeping a unit flow and connected support suffices here. Concatenation is
only applied to sets with disjoint edge labels, so parallel arcs are allowed.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

structure Trail (D : Arcs E R) (c : E → ℤ) (S : Finset E) (x y : R) : Prop where
  flow : D.Flow (flux c S) x y
  clumped : D.Clumped S
  start : D.Active S x
  finish : D.Active S y

theorem Trail.nonempty (h : Trail D c S x y) : S.Nonempty := by
  obtain ⟨e,he,_⟩ := h.start
  exact ⟨e,he⟩

theorem single (h : (c a).natAbs = 1) (D : Arcs E R) :
    ∃ x y, Trail D c {a} x y := by
  have hc : D.Clumped {a} := by
    rintro x ⟨e,he,ht⟩ y ⟨f,hf,hu⟩
    rw [mem_singleton.mp he] at ht
    rw [mem_singleton.mp hf] at hu
    have hl := Linked.edge D (mem_singleton_self a)
    rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · exact Linked.refl _ _ _
    · exact hl
    · exact hl.symm
    · exact Linked.refl _ _ _
  have ht := Active.tail D (mem_singleton_self a)
  have hh := Active.head D (mem_singleton_self a)
  rcases show c a = 1 ∨ c a = -1 by omega with he|he
  · refine ⟨_,_,⟨?_,hc,ht,hh⟩⟩
    intro p
    simp [pair,flux,gradient,ite_mul,he]
  · refine ⟨_,_,⟨?_,hc,hh,ht⟩⟩
    intro p
    simp [pair,flux,gradient,ite_mul,he]

theorem active_mono (hs : S ⊆ T) (h : D.Active S x) : D.Active T x := by
  obtain ⟨e,he,ht⟩ := h
  exact ⟨e,hs he,ht⟩

theorem Trail.join {z : R} (h : Trail D c S x y) (g : Trail D c T y z)
    (hd : Disjoint S T) : Trail D c (S ∪ T) x z := by
  have hl (w : R) (hw : D.Active (S ∪ T) w) : D.Linked (S ∪ T) w y := by
    obtain ⟨e,he,ht⟩ := hw
    rcases mem_union.mp he with he | he
    · exact (h.clumped _ ⟨e,he,ht⟩ y h.finish).mono subset_union_left
    · exact (g.clumped _ ⟨e,he,ht⟩ y g.start).mono subset_union_right
  refine ⟨?_,fun u hu v hv => (hl u hu).trans (hl v hv).symm,
    active_mono subset_union_left h.start,active_mono subset_union_right g.finish⟩
  intro p
  have hs := h.flow p
  have ht := g.flow p
  simp only [pair,flux,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter] at hs ht ⊢
  rw [sum_union hd,hs,ht]
  omega

theorem Trail.single_fee (h : Trail D c {a} x y) (z : R) :
    fee D c z a = Arcs.bit {z} x - Arcs.bit {z} y := by
  simpa [div] using div_flow h.flow z

theorem Trail.prepend (h : Trail D c S x y) (hu : (c a).natAbs = 1)
    (ha : a ∉ S) (hx : fee D c x a < 0) : ∃ z, Trail D c (insert a S) z y := by
  obtain ⟨u,v,g⟩ := single hu D
  rw [g.single_fee] at hx
  have hv : v = x := by
    simp only [Arcs.bit,mem_singleton] at hx
    split_ifs at hx <;> first | assumption | omega
  subst v
  exact ⟨u,by simpa using g.join h (disjoint_singleton_left.mpr ha)⟩

theorem Trail.append (h : Trail D c S x y) (hu : (c a).natAbs = 1)
    (ha : a ∉ S) (hy : 0 < fee D c y a) : ∃ z, Trail D c (insert a S) x z := by
  obtain ⟨u,v,g⟩ := single hu D
  rw [g.single_fee] at hy
  have hu : u = y := by
    simp only [Arcs.bit,mem_singleton] at hy
    split_ifs at hy <;> first | assumption | omega
  subst u
  exact ⟨v,by simpa [union_comm] using h.join g (disjoint_singleton_right.mpr ha)⟩

end Planar.Sweep.Short
end

-- Planar.MachineContactFee
section
/-!
# The cost of the ends of the contact edges

At a vertex of degree two on a cut, conservation forces the two
incident edges to travel together. Apply this to both cuts.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

theorem section_mono (h : S ⊆ H) (D : Arcs E R) (x : R) :
    sectionAt D S x ⊆ sectionAt D H x :=
  fun _ ha => mem_section.mpr ⟨h (mem_section.mp ha).1,(mem_section.mp ha).2⟩

theorem section_tight (hd : regular D) (hs : S ⊆ H) (h : div D c S x = 0)
    (hu : oriented c S) (hx : D.Active S x) (hb : (sectionAt D H x).card ≤ 2) :
    sectionAt D S x = sectionAt D H x := by
  obtain ⟨a,ha,ht⟩ := hx
  have ha' := mem_section.mpr ⟨ha,ht⟩
  apply eq_of_subset_of_card_le (section_mono hs D x)
  apply le_trans hb
  by_contra hn
  have hh : (sectionAt D S x).card ≤ 1 := by omega
  rw [div_section,sum_eq_single_of_mem a ha'] at h
  · have hf := (fee_inside (c := c) hd ht).trans (hu a ha)
    rw [h] at hf
    cases hf
  · exact fun b h' h'' => False.elim (h'' (card_le_one.mp hh _ h' _ ha'))

theorem degree_bound (hd : regular D) (hs : S ⊆ H) (hu : oriented c S) (x : R) :
    (div D c S x).natAbs ≤ (sectionAt D H x).card := by
  apply le_trans _ (card_le_card (section_mono hs D x))
  rw [div_section]
  suffices ∀ T ⊆ sectionAt D S x, (∑ e ∈ T, fee D c x e).natAbs ≤ T.card from
    this _ (Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e t he ih =>
    intro h
    obtain ⟨ha,ht⟩ := mem_section.mp (h (mem_insert_self _ _))
    have hb := (fee_inside (c := c) hd ht).trans (hu e ha)
    have hi := ih (fun _ hm => h (mem_insert_of_mem hm))
    rw [sum_insert he,card_insert_of_notMem he]
    omega

def contact (P : Arcs E V) (X Y : Finset V) := P.border X ∩ P.border Y

theorem contact_sub (P : Arcs E V) (X Y : Finset V) : contact P X Y ⊆ boundary P X Y :=
  inter_subset_left.trans subset_union_left

theorem contact_sign (P : Arcs E V) (X Y : Finset V) : oriented (P.cut Y) (contact P X Y) :=
  fun _ h => cut_one (mem_inter.mp h).2

theorem contact_tight (h : P.Dual D) (hd : regular D)
    (hx : D.Active (contact P X Y) x) (hb : (sectionAt D (boundary P X Y) x).card ≤ 2) :
    sectionAt D (contact P X Y) x = sectionAt D (boundary P X Y) x := by
  have cut {Z : Finset V} (hs : P.border Z ⊆ boundary P X Y)
      (hz : contact P X Y ⊆ P.border Z) :
      sectionAt D (P.border Z) x = sectionAt D (boundary P X Y) x :=
    section_tight hd hs (div_zero h (Subset.refl _) x) (fun _ he => cut_one he)
      (active_mono hz hx) hb
  have hg := cut (Z := X) subset_union_left inter_subset_left
  have ht := cut (Z := Y) subset_union_right inter_subset_right
  refine Subset.antisymm (section_mono (contact_sub P X Y) D x) (fun a ha => ?_)
  exact mem_section.mpr ⟨mem_inter.mpr ⟨(mem_section.mp (hg.symm ▸ ha :
    a ∈ sectionAt D (P.border X) x)).1,(mem_section.mp (ht.symm ▸ ha :
    a ∈ sectionAt D (P.border Y) x)).1⟩,(mem_section.mp ha).2⟩

theorem mass_bound (h : P.Dual D) (hd : regular D) (X Y : Finset V) :
    mass D (P.cut Y) (contact P X Y) ≤ ∑ x, extras D (boundary P X Y) x := by
  apply sum_le_sum
  intro x _
  unfold extras
  split
  · exact degree_bound hd (contact_sub P X Y) (contact_sign P X Y) x
  · rename_i hle
    rw [div_section]
    by_cases hx : D.Active (contact P X Y) x
    · rw [contact_tight h hd hx (not_lt.mp hle),← div_section,
        div_zero h (show P.border Y ⊆ boundary P X Y from subset_union_right)]
      exact le_rfl
    · rw [sum_eq_zero]
      · exact le_rfl
      intro e he
      exact False.elim (hx ⟨e,mem_section.mp he⟩)

end Planar.Sweep.Short
end

-- Planar.MachineContactLabel
section
/-!
# Assigning pure demands to a trail

Choose the charged faces whose full gradient on the target mask
appears along the trail. The other faces only need the discrepancy
between zero and their incident ordinary labels.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open Stack.Integrate Incidence Incidence.Indexed
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {star : I → Finset V} {rim : I → Finset E}
    {owner : E → I} {j : I} {z : R}

def Pure (X Y S : Finset V) :=
  S ⊆ X ∪ Y ∧ (S ∩ X).Nonempty ∧ (S ∩ Y).Nonempty

theorem mem_contact (h : Disjoint X Y) :
    a ∈ contact P X Y ↔
      (P.tail a ∈ X ∧ P.head a ∈ Y) ∨ (P.tail a ∈ Y ∧ P.head a ∈ X) := by
  have ht := fun hh : P.tail a ∈ X => disjoint_left.mp h hh
  have hh := fun hh : P.head a ∈ X => disjoint_left.mp h hh
  rw [contact,mem_inter,mem_border,mem_border]
  tauto

theorem edge_pure (h : Disjoint X Y) (ha : a ∈ contact P X Y) :
    Pure X Y {P.tail a,P.head a} := by
  rcases (mem_contact h).mp ha with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact ⟨by simp [insert_subset_iff,hl,hr],⟨P.tail a,by simp [hl]⟩,⟨P.head a,by simp [hr]⟩⟩
  · exact ⟨by simp [insert_subset_iff,hl,hr],⟨P.head a,by simp [hr]⟩,⟨P.tail a,by simp [hl]⟩⟩

def UseFace (P : Arcs E V) (X Y : Finset V) (T : Finset E)
    (star : I → Finset V) (rim : I → Finset E) (j : I) :=
  Pure X Y (star j) ∧ P.border Y ∩ rim j ⊆ T

noncomputable def assigned (P : Arcs E V) (X Y : Finset V) (T : Finset E)
    (star : I → Finset V) (rim : I → Finset E) : Finset (E ⊕ I) :=
  univ.filter (Sum.elim (fun a => a ∈ T) (UseFace P X Y T star rim))

theorem mem_edge : Sum.inl a ∈ assigned P X Y T star rim ↔ a ∈ T := by
  simp [assigned]

theorem mem_face : Sum.inr j ∈ assigned P X Y T star rim ↔ UseFace P X Y T star rim j := by
  simp [assigned]

theorem assigned_pure (h : Disjoint X Y) (ht : T ⊆ contact P X Y) :
    ∀ i ∈ assigned P X Y T star rim, Pure X Y (support (ends P) star i) := by
  rintro (a|j) hi
  · exact edge_pure h (ht (mem_edge.mp hi))
  · exact (mem_face.mp hi).1

def labels (Y : Finset V) (L : Finset (E ⊕ I)) (i : E ⊕ I) : V → ℤ :=
  if i ∈ L then ind Y else 0

theorem labels_flow :
    flow P (labels Y (assigned P X Y T star rim)) = flux (P.cut Y) T := by
  funext e
  by_cases he : e ∈ T
  · rw [flow,labels,if_pos (mem_edge.mpr he),flux,if_pos he]
    rfl
  · rw [flow,labels,if_neg (mt mem_edge.mp he),flux,if_neg he]
    simp [gradient]

noncomputable def residue (P : Arcs E V) (X Y : Finset V) (T : Finset E)
    (star : I → Finset V) (rim : I → Finset E) (owner : E → I) (a : E) :=
  if UseFace P X Y T star rim (owner a) then 0 else - flux (P.cut Y) T a

theorem labels_discrepancy (ho : ∀ j, ∀ a ∈ rim j, owner a = j) :
    Discrepancy P rim (labels Y (assigned P X Y T star rim))
      (fun _ => residue P X Y T star rim owner) := by
  intro j a ha
  dsimp only
  rw [labels_flow,residue,ho j a ha]
  by_cases hj : UseFace P X Y T star rim j
  · rw [if_pos hj,add_zero,labels,if_pos (mem_face.mpr hj)]
    by_cases he : a ∈ T
    · rw [flux,if_pos he]
      rfl
    have hh := cut_zero (P := P) (X := Y) (a := a)
      (fun hb => he (hj.2 (mem_inter.mpr ⟨hb,ha⟩)))
    rw [flux,if_neg he]
    exact hh
  · rw [if_neg hj,add_neg_cancel,labels,if_neg (mt mem_face.mp hj)]
    simp [gradient]

theorem outside (hu : residue P X Y T star rim owner a ≠ 0) :
    a ∈ T ∧ ¬ UseFace P X Y T star rim (owner a) := by
  simp only [residue,flux] at hu
  split_ifs at hu <;> simp_all

end Planar.Sweep.Short
end

-- Planar.MachineContactRim
section
/-!
# Ordinary continuation through a charged rim

A charged rim away from the endpoints and branching vertices
has no discrepancy. Every edge changing either mask there lies
in the trail, and the rim only sees the two contact masks.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open Stack.Integrate Incidence Incidence.Indexed
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {star : I → Finset V} {rim : I → Finset E}
    {owner : E → I} {j : I} {z : R}

theorem face_pure (h : Disjoint X Y) (hp : Part P (star j) (rim j))
    (ha : a ∈ contact P X Y) (ha' : a ∈ rim j)
    (ht : ∀ e ∈ rim j, e ∈ boundary P X Y → e ∈ contact P X Y) :
    Pure X Y (star j) := by
  have he : Level (star j) (Arcs.bit (X ∪ Y)) := by
    apply hp.even
    intro e he
    by_cases hn : e ∈ boundary P X Y
    · have hq := (edge_pure h (ht e he hn)).1
      have hh := hq (mem_insert_self ..)
      have hl := hq (mem_insert_of_mem (mem_singleton_self _))
      simp [Arcs.bit,hh,hl]
    · have hh := out_border.mp (show e ∉ P.border X from fun hm => hn (mem_union_left _ hm))
      have hl := out_border.mp (show e ∉ P.border Y from fun hm => hn (mem_union_right _ hm))
      simp [Arcs.bit,hh,hl]
  obtain ⟨hl,hr⟩ := hp.inside a ha'
  have hu := (edge_pure h ha).1 (mem_insert_self ..)
  refine ⟨?_,?_⟩
  · intro v hv
    have hh := he v hv _ hl
    by_contra hn
    simp [Arcs.bit,hu,hn] at hh
  · rcases (mem_contact h).mp ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨⟨_,mem_inter.mpr ⟨hl,h₁⟩⟩,⟨_,mem_inter.mpr ⟨hr,h₂⟩⟩⟩
    · exact ⟨⟨_,mem_inter.mpr ⟨hr,h₂⟩⟩,⟨_,mem_inter.mpr ⟨hl,h₁⟩⟩⟩

theorem Trail.select (g : Trail D (P.cut Y) T x y)
    (hd : regular D) (hs : T ⊆ contact P X Y) (hxy : Disjoint X Y)
    (hp : Part P (star j) (rim j)) (ha : a ∈ T) (ha' : a ∈ rim j)
    (ht : ∀ e ∈ rim j, D.Touch z e)
    (hb : (sectionAt D (boundary P X Y) z).card ≤ 2) (hx : z ≠ x) (hy : z ≠ y) :
    UseFace P X Y T star rim j := by
  have hh : div D (P.cut Y) T z = 0 := by
    rw [div_flow g.flow]
    simp [Arcs.bit,hx.symm,hy.symm]
  have he := section_tight hd (hs.trans (contact_sub P X Y)) hh
    (fun e h => contact_sign P X Y e (hs h)) ⟨a,ha,ht a ha'⟩ hb
  have hm (e : E) (he' : e ∈ rim j) (hb' : e ∈ boundary P X Y) : e ∈ T := by
    have hh' : e ∈ sectionAt D T z := he.symm ▸ mem_section.mpr ⟨hb',ht e he'⟩
    exact (mem_section.mp hh').1
  refine ⟨face_pure hxy hp (hs ha) ha' (fun e h h' => hs (hm e h h')),?_⟩
  intro e he
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he
  exact hm e h₂ (mem_union_right _ h₁)

end Planar.Sweep.Short
end

-- Planar.MachineContactErrors
section
/-!
# A uniform bound on the number of discrepancies
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open Stack.Integrate Incidence Incidence.Indexed
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {star : I → Finset V} {rim : I → Finset E}
    {owner : E → I} {j : I} {z : R}

def stops (D : Arcs E R) (H : Finset E) (x y z : R) :=
  if 2 < (sectionAt D H z).card ∨ z = x ∨ z = y then sectionAt D H z else ∅

theorem stops_bound (D : Arcs E R) (H : Finset E) (x y : R) :
    (univ.biUnion (stops D H x y)).card ≤ (∑ z, extras D H z) + 4 := by
  apply le_trans card_biUnion_le
  have hh (z : R) : (stops D H x y z).card ≤ extras D H z +
      ((if z = x then 2 else 0) + (if z = y then 2 else 0)) := by
    unfold stops extras
    split_ifs <;> grind [Finset.card_empty]
  have hm := sum_le_sum (s := univ) (fun z _ => hh z)
  simpa [sum_add_distrib] using hm

structure Rims (P : Arcs E V) (D : Arcs E R) (star : I → Finset V)
    (rim : I → Finset E) (owner : E → I) : Prop where
  part : ∀ j, Part P (star j) (rim j)
  charged : ∀ j a, a ∈ rim j ↔ owner a = j
  same : ∀ j, ∀ a ∈ rim j, ∀ e ∈ rim j, D.tail e = D.tail a

theorem Trail.at_stop (g : Trail D (P.cut Y) T x y)
    (hd : regular D) (hs : T ⊆ contact P X Y) (hxy : Disjoint X Y)
    (hr : Rims P D star rim owner) (ha : residue P X Y T star rim owner a ≠ 0) :
    a ∈ univ.biUnion (stops D (boundary P X Y) x y) := by
  obtain ⟨ht,hf⟩ := outside ha
  have hm := (hr.charged (owner a) a).mpr rfl
  have he : 2 < (sectionAt D (boundary P X Y) (D.tail a)).card ∨
      D.tail a = x ∨ D.tail a = y := by
    by_contra! hh
    exact hf (g.select hd hs hxy (hr.part _) ht hm
      (fun e he => Or.inl (hr.same _ _ hm e he)) hh.1 hh.2.1 hh.2.2)
  refine mem_biUnion.mpr ⟨D.tail a,mem_univ _,?_⟩
  rw [stops,if_pos he]
  exact mem_section.mpr ⟨contact_sub P X Y (hs ht),Or.inl rfl⟩

theorem Trail.errors_le (g : Trail D (P.cut Y) T x y)
    (hd : regular D) (hs : T ⊆ contact P X Y) (hxy : Disjoint X Y)
    (hr : Rims P D star rim owner) {i : ℤ} (hi : i ≠ 0) :
    (univ.filter (fun a => residue P X Y T star rim owner a = i)).card ≤
      (∑ z, extras D (boundary P X Y) z) + 4 := by
  apply le_trans _ (stops_bound D (boundary P X Y) x y)
  apply card_le_card
  intro a ha
  exact g.at_stop hd hs hxy hr (fun hn => hi ((mem_filter.mp ha).2.symm.trans hn))

end Planar.Sweep.Short
end

-- Planar.MachineContactRecord
section
/-!
# Recording the ends and the discrepancies of one short trail
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open Stack.Integrate Incidence Incidence.Indexed
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {star : I → Finset V} {rim : I → Finset E}
    {owner : E → I} {j : I} {z : R}

noncomputable def observe (x y : R) (seed extra : V) (w : E → ℤ) : Record E R V where
  start := x
  finish := y
  seed := seed
  extra := extra
  pos := univ.filter (fun a => w a = 1)
  neg := univ.filter (fun a => w a = -1)

theorem flow_range (P : Arcs E V) (Y : Finset V) (T : Finset E) (a : E) :
    -1 ≤ flux (P.cut Y) T a ∧ flux (P.cut Y) T a ≤ 1 := by
  have hh := P.cut_abs Y a
  unfold flux
  split_ifs at * <;> omega

theorem discrepancy_eq {seed extra : V} :
    (observe x y seed extra (residue P X Y T star rim owner)).discrepancy =
      fun _ : I => residue P X Y T star rim owner := by
  funext j a
  let w := residue P X Y T star rim owner a
  have hw : -1 ≤ w ∧ w ≤ 1 := by
    have hh := flow_range P Y T a
    unfold w residue
    split <;> omega
  simp only [Record.discrepancy,observe,mem_filter,mem_univ,true_and,Demand.bit]
  change (if w = 1 then 1 else 0) - (if w = -1 then 1 else 0) = w
  split_ifs <;> omega

theorem Trail.small_record {seed extra : V} (g : Trail D (P.cut Y) T x y)
    (hd : regular D) (hs : T ⊆ contact P X Y) (hxy : Disjoint X Y)
    (hr : Rims P D star rim owner) {k : ℕ}
    (hk : (∑ z, extras D (boundary P X Y) z) + 4 ≤ k) :
    (observe x y seed extra (residue P X Y T star rim owner)).Small k :=
  ⟨(g.errors_le hd hs hxy hr (i := 1) (by decide)).trans hk,
    (g.errors_le hd hs hxy hr (i := -1) (by decide)).trans hk⟩

theorem Trail.measured {seed extra : V} {P₀ : Finset V} (g : Trail D (P.cut Y) T x y)
    (hs : T ⊆ contact P X Y) (hxy : Disjoint X Y) (hp : Disjoint X P₀)
    (hr : Rims P D star rim owner) (hb : T.card ≤ b)
    {A B : Finset E} (ha : Part P P₀ A) (hf : B ⊆ (D.closeEdges x b)ᶜ) :
    Measured P D rim A B x y
      (observe x y seed extra (residue P X Y T star rim owner)).discrepancy
      (labels Y (assigned P X Y T star rim)) := by
  constructor
  · rw [labels_flow]
    exact g.flow
  · rw [labels_flow]
    exact flow_range P Y T
  · rw [labels_flow]
    intro a ha'
    apply if_neg
    intro ht
    obtain ⟨hl,hh⟩ := ha.inside a ha'
    rcases (mem_contact hxy).mp (hs ht) with hh'|hh'
    · exact disjoint_left.mp hp hh'.1 hl
    · exact disjoint_left.mp hp hh'.2 hh
  · rw [labels_flow]
    intro a ha'
    exact if_neg (fun ht => mem_compl.mp (hf ha') (g.clumped.close_edges g.start hb ht))
  · rw [discrepancy_eq]
    exact labels_discrepancy (fun j a h => (hr.charged j a).mp h)

end Planar.Sweep.Short
end

-- Planar.MachineTrailMax
section
/-!
# Maximal trails of bounded length

At an end of an unsaturated trail every unused edge has the wrong sign
for an extension. This also handles vertices visited more than once.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

theorem maximal (D : Arcs E R) (hu : oriented c S) (hs : S.Nonempty) (hb : 0 < b) :
    ∃ T ⊆ S, T.card ≤ b ∧ ∃ x y, Trail D c T x y ∧
      (T.card < b → 0 ≤ div D c (S \ T) x ∧ div D c (S \ T) y ≤ 0) := by
  classical
  let A := S.powerset.filter (fun T => T.card ≤ b ∧ ∃ x y, Trail D c T x y)
  have he : A.Nonempty := by
    obtain ⟨a,ha⟩ := hs
    exact ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),
      by rw [card_singleton]; exact hb,single (hu a ha) D⟩⟩
  obtain ⟨T,ht,hm⟩ := exists_max_image A Finset.card he
  obtain ⟨ht,hb',x,y,h⟩ := mem_filter.mp ht
  have hh := mem_powerset.mp ht
  refine ⟨T,hh,hb',x,y,h,?_⟩
  intro hk
  have stop {e : E} (h₁ : e ∈ S) (h₂ : e ∉ T) (x y : R)
      (g : Trail D c (insert e T) x y) : False := by
    have hc : (insert e T).card = T.card + 1 := card_insert_of_notMem h₂
    have hh' := hm (insert e T) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset h₁ hh),by omega, x,y,g⟩)
    omega
  constructor
  · apply sum_nonneg
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    by_contra! h'
    obtain ⟨u,g⟩ := h.prepend (hu e h₁) h₂ h'
    exact stop h₁ h₂ u y g
  · apply sum_nonpos
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    by_contra! h'
    obtain ⟨u,g⟩ := h.append (hu e h₁) h₂ h'
    exact stop h₁ h₂ x u g

theorem Trail.loopSet (h : Trail D c T x x) (hu : oriented c T) : D.LoopSet T := by
  intro p
  let w (e : E) := if e ∈ T then D.gradient p e else 0
  have hw : ∑ e, w e = ∑ e ∈ T, D.gradient p e := by simp [w]
  rw [← hw]
  suffices (∑ e, w e) % 2 = pair (flux c T) (D.gradient p) % 2 by
    rw [this,h.flow.closed]
    rfl
  refine mod_sum _ w _ (fun e => ?_)
  by_cases he : e ∈ T
  · have hh := hu e he
    rcases show c e = 1 ∨ c e = -1 by omega with hc|hc <;>
      simp [flux,w,he,hc]
  · simp [w,flux,he]

end Planar.Sweep.Short
end

-- Planar.MachineTrailCost
section
/-!
# Changes of endpoint counts under trail removal
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

theorem Trail.mass_le (h : Trail D c T x y) (hs : T ⊆ S) :
    mass D c (S \ T) ≤ mass D c S + 2 := by
  have hh (z : R) : (div D c (S \ T) z).natAbs ≤ (div D c S z).natAbs +
      ((if z = x then 1 else 0) + (if z = y then 1 else 0)) := by
    have hz := div_sub hs D c z
    rw [div_flow h.flow] at hz
    simp only [Arcs.bit,mem_singleton,eq_comm (a := x),eq_comm (a := y)] at hz
    split_ifs at * <;> omega
  have he := sum_le_sum (s := univ) (fun z _ => hh z)
  simpa [mass,sum_add_distrib] using he

theorem Trail.mass_drop (h : Trail D c T x y) (hs : T ⊆ S) (hne : x ≠ y)
    (hx : 0 ≤ div D c (S \ T) x) (hy : div D c (S \ T) y ≤ 0) :
    mass D c (S \ T) + 2 = mass D c S := by
  have hh (z : R) : (div D c (S \ T) z).natAbs +
      ((if z = x then 1 else 0) + (if z = y then 1 else 0)) = (div D c S z).natAbs := by
    have hz := div_sub hs D c z
    rw [div_flow h.flow] at hz
    by_cases hz₁ : z = x
    · subst z
      simp [Arcs.bit,hne,hne.symm] at hz ⊢
      omega
    by_cases hz₂ : z = y
    · subst z
      simp [Arcs.bit,hne,hne.symm] at hz ⊢
      omega
    simp [Arcs.bit,hz₁,Ne.symm hz₁,hz₂,Ne.symm hz₂] at hz ⊢
    rw [hz]
  have he := sum_congr (s₁ := univ) rfl (fun z _ => hh z)
  simpa [mass,sum_add_distrib] using he

theorem Trail.mass_eq (h : Trail D c T x x) (hs : T ⊆ S) :
    mass D c (S \ T) = mass D c S := by
  apply sum_congr rfl
  intro z _
  have hz := div_sub hs D c z
  rw [div_flow h.flow,sub_self,add_zero] at hz
  rw [hz]

end Planar.Sweep.Short
end

-- Planar.MachineTrailSplit
section
/-!
# Splitting the signed support into a bounded number of short trails

A long trail pays for both of its possible new ends by its length.
For a short open trail count old ends instead. A short closed trail
necessarily consumes an edge outside the chosen forest.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

def budget (D : Arcs E R) (c : E → ℤ) (F : Finset E) (b : ℕ) (S : Finset E) :=
  (mass D c S + (S \ F).card) * b + 3 * S.card

theorem Trail.budget_le (h : Trail D c T x y) (hs : T ⊆ S) (hu : oriented c S)
    (hf : D.EdgeForest F) (ht : T.card ≤ b)
    (he : T.card < b → 0 ≤ div D c (S \ T) x ∧ div D c (S \ T) y ≤ 0) :
    budget D c F b (S \ T) + b ≤ budget D c F b S := by
  have hh : (S \ T) \ F ⊆ S \ F := by
    intro e ha
    obtain ⟨hl,hr⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hl).1,hr⟩
  have hn := card_le_card hh
  have hk := card_sdiff_of_subset hs
  have hl := card_le_card hs
  unfold budget
  rcases ht.eq_or_lt with rfl | ht
  · have hm := h.mass_le hs
    have hm' := Nat.mul_le_mul_right T.card
      (show mass D c (S \ T) + ((S \ T) \ F).card ≤ mass D c S + (S \ F).card + 2 by omega)
    rw [Nat.add_mul _ 2] at hm'
    omega
  have hd : mass D c (S \ T) + ((S \ T) \ F).card + 1 ≤ mass D c S + (S \ F).card := by
    by_cases hxy : x = y
    · subst y
      have h' : ((S \ T) \ F).card < (S \ F).card := by
        refine card_lt_card ⟨hh,fun hg => h.nonempty.ne_empty (hf T (fun e ha => ?_)
          (h.loopSet (fun e hem => hu e (hs hem))))⟩
        by_contra hm
        exact (mem_sdiff.mp (mem_sdiff.mp (hg (mem_sdiff.mpr ⟨hs ha,hm⟩))).1).2 ha
      rw [h.mass_eq hs]
      omega
    · obtain ⟨hx,hy⟩ := he ht
      have hm := h.mass_drop hs hxy hx hy
      omega
  have hm := Nat.mul_le_mul_right b hd
  rw [Nat.add_mul,one_mul] at hm
  omega

theorem subdivide (hf : D.EdgeForest F) (hu : oriented c S) (hb : 0 < b) :
    ∃ l : List (Finset E), l.length * b ≤ budget D c F b S ∧ l.Pairwise Disjoint ∧
      (∀ T ∈ l, T ⊆ S ∧ T.card ≤ b ∧ ∃ x y, Trail D c T x y) ∧
      ∀ e ∈ S, ∃ T ∈ l, e ∈ T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl | hs
    · exact ⟨[],by simp⟩
    obtain ⟨T,ht,hb',x,y,h,he⟩ := maximal D hu hs hb
    obtain ⟨l,hl,hp,hts,hcov⟩ := ih (S \ T) (sdiff_ssubset ht h.nonempty)
      (fun a ha => hu a (mem_sdiff.mp ha).1)
    refine ⟨T :: l,?_,?_,?_,?_⟩
    · have h' := h.budget_le ht hu hf hb' he
      rw [List.length_cons,Nat.add_mul,one_mul]
      omega
    · refine List.pairwise_cons.mpr ⟨fun U hU => ?_,hp⟩
      exact disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp ((hts U hU).1 h₂)).2 h₁)
    · intro U hU
      rcases List.mem_cons.mp hU with rfl | hU
      · exact ⟨ht,hb',x,y,h⟩
      · exact ⟨(hts U hU).1.trans sdiff_subset,(hts U hU).2⟩
    · intro e he
      by_cases hm : e ∈ T
      · exact ⟨T,List.mem_cons_self,hm⟩
      obtain ⟨U,hU,hm⟩ := hcov e (mem_sdiff.mpr ⟨he,hm⟩)
      exact ⟨U,List.mem_cons_of_mem _ hU,hm⟩

end Planar.Sweep.Short
end

-- Planar.MachineContactSplit
section
/-!
# A bounded list of short trails for one contact

The constants here only need to be uniform in the size of the graph.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

def pieces (r m : ℕ) := 7 * 2^r + 3 * m

def errors (r : ℕ) := 6 * 2^r + 4

theorem split_contact {m : ℕ} (h : P.Dual D) (hd : regular D)
    (hc : FewCuts P (boundary P X Y) (2^r)) (hb : 0 < b)
    (hl : (contact P X Y).card ≤ m * b) :
    ∃ l : List (Finset E), l.length ≤ pieces r m ∧ l.Pairwise Disjoint ∧
      (∀ T ∈ l, T ⊆ contact P X Y ∧ T.card ≤ b ∧
        ∃ x y, Trail D (P.cut Y) T x y ∧
          (∑ z, extras D (boundary P X Y) z) + 4 ≤ errors r) ∧
      ∀ e ∈ contact P X Y, ∃ T ∈ l, e ∈ T := by
  let S := contact P X Y
  rcases eq_empty_or_nonempty S with hs|hs
  · exact ⟨[],by simp [show contact P X Y = ∅ from hs]⟩
  let a := hs.choose
  let _ : Nonempty V := ⟨P.tail a⟩
  let _ : Nonempty R := ⟨D.tail a⟩
  obtain ⟨F,_,tree,hf,hr⟩ := forest h hc
  have he := extras_bound h hd hf hr
  obtain ⟨l,hk,hp,ht,hcov⟩ := subdivide tree (contact_sign P X Y) hb
  refine ⟨l,?_,hp,?_,hcov⟩
  · have hm := (mass_bound h hd X Y).trans he
    have hh : (S \ F).card ≤ 2^r := by
      apply le_trans _ hr
      apply card_le_card
      exact fun _ ha => mem_sdiff.mpr ⟨contact_sub P X Y (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
    change mass D (P.cut Y) S ≤ _ at hm
    change S.card ≤ _ at hl
    have hm' := Nat.mul_le_mul_right b (show mass D (P.cut Y) S + (S \ F).card ≤ 7 * 2^r by omega)
    change l.length * b ≤ budget D (P.cut Y) F b S at hk
    unfold budget at hk
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [pieces,Nat.add_mul,Nat.mul_assoc 3]
    omega
  · intro T hT
    obtain ⟨hs,hb',x,y,g⟩ := ht T hT
    exact ⟨hs,hb',x,y,g,Nat.add_le_add_right he 4⟩

end Planar.Sweep.Short
end

-- Planar.MachineContactLength
section
/-!
# Ordinary length of a trail and extracting the ordinary support
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open Stack.Integrate Incidence Incidence.Indexed
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {star : I → Finset V} {rim : I → Finset E}
    {owner : E → I} {j : I} {z : R}

theorem osc_edge (hs : T ⊆ contact P X Y) (a : E) :
    osc (support (ends P) star (.inl a)) (labels Y (assigned P X Y T star rim) (.inl a)) =
      if a ∈ T then 1 else 0 := by
  rw [support,osc_pair]
  change |flow P (labels Y (assigned P X Y T star rim)) a| = _
  rw [labels_flow,flux]
  by_cases ha : a ∈ T
  · have hh := contact_sign P X Y a (hs ha)
    rw [if_pos ha,if_pos ha]
    rcases show P.cut Y a = 1 ∨ P.cut Y a = -1 by omega with he|he <;> simp [he]
  · simp [ha]

theorem labels_length {l : List E} (hn : l.Nodup) (hs : T ⊆ contact P X Y) :
    Incidence.length (ord l) (support (ends P) star)
      (labels Y (assigned P X Y T star rim)) =
       ((l.toFinset.filter (fun a => a ∈ T)).card : ℤ) := by
  induction l with
  | nil => simp [ord,Incidence.length,total]
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    simp only [ord,Incidence.length,total,List.map_cons,List.sum_cons,List.toFinset_cons,
      osc_edge hs,filter_insert]
    have he := ih hn
    simp only [ord,Incidence.length,total] at he
    rw [he]
    split
    · rw [card_insert_of_notMem (by simp [ha])]
      omega
    · simp

theorem labels_short {l : List E} (hn : l.Nodup) (hs : T ⊆ contact P X Y) (hb : T.card ≤ b) :
    Incidence.length (ord l) (support (ends P) star)
      (labels Y (assigned P X Y T star rim)) ≤ b := by
  rw [labels_length hn hs]
  apply Int.ofNat_le.mpr
  exact (card_le_card (fun _ ha => (mem_filter.mp ha).2)).trans hb

def observed (P : Arcs E V) (w : E ⊕ I → V → ℤ) := univ.filter (fun a => flow P w a ≠ 0)

theorem observed_eq {w : E ⊕ I → V → ℤ} (hs : T ⊆ contact P X Y)
    (hw : Equivalent (support (ends P) star) w (labels Y (assigned P X Y T star rim))) :
    observed P w = T := by
  ext a
  have he : flow P w a = flow P (labels Y (assigned P X Y T star rim)) a :=
    hw (.inl a) _ (mem_insert_self ..) _ (mem_insert_of_mem (mem_singleton_self _))
  simp only [observed,mem_filter,mem_univ,true_and,he,labels_flow,flux]
  by_cases ha : a ∈ T
  · have hh := contact_sign P X Y a (hs ha)
    simp [ha]
    omega
  · simp [ha]

end Planar.Sweep.Short
end

-- Planar.PlaneGuard
section
/-!
# A radial guard for a plane gain call
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}

open scoped Classical
open Rotation Drawing PlaneAccess
namespace PlaneCall
variable (u : PlaneCall x G K W)

theorem guard_site (i : X) (r : Vertex (u.plane.rotation i)) :
    ∃ x, ∀ U, Disjoint U ((ordinary (u.plane.rotation i)).piece
      ((radial (u.plane.rotation i)).closeEdges r (K i / 5))ᶜ x) → Sweep.cutSize (u.plane.data.edges i) U ≤ 2*((K i/5 : ℕ) : ℤ) →
        Sweep.AllDirect (u.plane.data.edges i) (u.plane.data.charges i)
          (u.masks i) (MedialAccess.lowPrice K n i) U := by
  let _ := u.plane.darts_nonempty i
  let _ := u.plane.vertices_nonempty i
  let _ := u.plane.sites_nonempty i
  obtain ⟨s⟩ := u.plane.pins
  exact (s.dual i).guard_site (s.localArcs i) (s.order i) (u.balanced i) (u.plane.size i)
    (u.plane.pricing i) (u.ctx i) r

theorem guard (i : X) (r : Vertex (u.plane.rotation i))
    {far : Demand.Edges (Edge (G i))}
    (hf : ∀ e ∉ (radial (u.plane.rotation i)).closeEdges r (K i / 5),
      (Sweep.Medial.site e, Sweep.Medial.site (u.plane.rotation i e)) ∈ far) :
    ∃ Q : Finset (Edge (G i)), Q.Nonempty ∧ Sweep.Spans far Q ∧
      ∀ U, Disjoint U Q → Sweep.cutSize (u.plane.data.edges i) U ≤ 2*((K i/5 : ℕ) : ℤ) →
        Sweep.AllDirect (u.plane.data.edges i) (u.plane.data.charges i)
          (u.masks i) (MedialAccess.lowPrice K n i) U := by
  let _ := u.plane.darts_nonempty i
  let _ := u.plane.vertices_nonempty i
  let _ := u.plane.sites_nonempty i
  obtain ⟨s⟩ := u.plane.pins
  exact (s.dual i).guard_direct (s.localArcs i) (s.order i) (u.balanced i) (u.plane.size i)
    (u.plane.pricing i) (u.ctx i) r hf

end PlaneCall

end Planar.Stack
end

-- Planar.MachinePlaneTrail
section
/-!
# Every short trail has a protected candidate in the plane list
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Tree.Radial Integrate PlaneAccess
open Sweep.Short Finset
variable {i : X} {A H : Finset (Edge (G i))} {T : Finset (G i).Dart} {r m : ℕ}

theorem radial_regular (i : X) : regular (radial (u.plane.rotation i)) :=
  fun _ h => by cases h

theorem charged_rims (i : X) :
    Rims (ordinary (u.plane.rotation i)) (radial (u.plane.rotation i))
      (Incidence.ofEdges (G i) (u.plane.neighbor i)).star (u.plane.charged i)
      (fun a => a.toProd.1) := by
  refine ⟨u.plane.survey.part i,?_,?_⟩
  · intro j a
    exact (Sweep.Medial.rims (u.plane.plane i)).mem_darts
  intro j a ha e he
  have hh := (Sweep.Medial.rims (u.plane.plane i)).mem_darts.mp ha
  have hl := (Sweep.Medial.rims (u.plane.plane i)).mem_darts.mp he
  exact congrArg Sum.inl (hl.trans hh.symm)

def Guarded (i : X) (Q : Finset (Edge (G i))) :=
  ∀ U, Disjoint U Q → Sweep.cutSize (u.plane.data.edges i) U ≤ 2*((K i/5 : ℕ) : ℤ) →
    Sweep.AllDirect (u.plane.data.edges i) (u.plane.data.charges i)
      (u.masks i) (lowPrice K n i) U

def HasRecords (i : X) (r : ℕ) (l : List (Labels (G := G) i)) :=
  ∀ q : u.Probe i, q.Small (errors r) → u.Found i q l

noncomputable def pieceLabels (i : X) (A H : Finset (Edge (G i))) (T : Finset (G i).Dart) :=
  assigned (ordinary (u.plane.rotation i)) A H T
    (Incidence.ofEdges (G i) (u.plane.neighbor i)).star (u.plane.charged i)

theorem recorded {l : List (Labels (G := G) i)}
    (hl : u.HasRecords i r l) (v : Edge (G i)) (hp : Disjoint A (u.shore i))
    (hxy : Disjoint A H) (hs : T ⊆ contact (ordinary (u.plane.rotation i)) A H)
    (ht : T.card ≤ K i/5) {s t : Vertex (u.plane.rotation i)}
    (g : Trail (radial (u.plane.rotation i)) ((ordinary (u.plane.rotation i)).cut H) T s t)
    (hε : (∑ z, extras (radial (u.plane.rotation i))
      (boundary (ordinary (u.plane.rotation i)) A H) z) + 4 ≤ errors r) :
    ∃ Q, u.Guarded i Q ∧ ∃ z ∈ l, Sweep.Incidence.Answer (u.plane.supports i)
      (u.plane.costs i) (u.shore i ∪ Q ∪ {v}) (labels H (u.pieceLabels i A H T)) z := by
  obtain ⟨a,ha⟩ := u.guard_site i s
  have hr := u.charged_rims i
  have hh := g.small_record (seed := a) (extra := v) (u.radial_regular i) hs hxy hr hε
  refine ⟨u.safe i s a,ha,hl _ hh _ ?_⟩
  apply g.measured hs hxy hp hr ht (u.shorePart i)
  exact filter_subset _ _

theorem supports_eq (i : X) :
    u.plane.supports i = Sweep.Incidence.Indexed.support (ends (ordinary (u.plane.rotation i)))
      (Incidence.ofEdges (G i) (u.plane.neighbor i)).star := rfl

theorem piece_cost (hs : T ⊆ contact (ordinary (u.plane.rotation i)) A H)
    (ht : T.card ≤ K i/5) :
    Sweep.Incidence.length (u.plane.ordinals i) (u.plane.supports i)
      (labels H (u.pieceLabels i A H T)) ≤ ((K i/5 : ℕ) : ℤ) := by
  rw [u.supports_eq]
  unfold PlaneCase.ordinals pieceLabels
  exact labels_short (P := ordinary (u.plane.rotation i)) (X := A) (Y := H)
    (T := T) (l := (darts G u.plane.graph).rows i) (b := K i / 5)
    (star := (Incidence.ofEdges (G i) (u.plane.neighbor i)).star)
    (rim := u.plane.charged i) ((darts G u.plane.graph).nodup i) hs ht

end Planar.Stack.PlaneCall
end

-- Planar.MachineSequences
section
/-!
# Sequences of bounded length over the entries of a computed list

The input list can have repeated values and neither its contents nor
its length need to be fixed in advance. The length bound is fixed.
-/

namespace Planar.Stack
open Tree.Medial

variable {X : Type} {x : X → Word} {A : X → Type}

theorem Can.sequences {f : ∀ i, A i → Word} {l : ∀ i, List (A i)}
    (hl : Can x (fun i => pack (f i) (l i))) (k : ℕ) :
    ∃ B : ∀ i, List (List (A i)), Can x (fun i => pack (pack (f i)) (B i)) ∧
      ∀ i (L : List (A i)), L.length ≤ k → L ⊆ l i → L ∈ B i := by
  induction k with
  | zero =>
    refine ⟨fun _ => [[]],Can.const x (Stack.pair [] []),?_⟩
    intro i L h _
    simp at h
    simp [h]
  | succ k ih =>
    obtain ⟨B,hB,ok⟩ := ih
    let C := fun i => l i ×ˢ B i
    let g := fun i (p : A i × List (A i)) => p.1 :: p.2
    refine ⟨fun i => [] :: (C i).map (g i),?_,?_⟩
    · have hp := hl.product hB
      exact (Can.const x []).pair (hp.mapList (fun i => pack (f i)) g
        (Can.item x (fun i => prodCode (f i) (pack (f i))) C))
    intro i L hk hs
    cases L with
    | nil => simp
    | cons a L =>
      have hh : a ∈ l i := hs List.mem_cons_self
      have ht := ok i L (Nat.succ_le_succ_iff.mp hk)
        (fun _ hm => hs (List.mem_cons_of_mem _ hm))
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨(a,L),List.mem_product.mpr ⟨hh,ht⟩,rfl⟩)

theorem Domain.combinations (d : Domain x A) [∀ i, DecidableEq (A i)]
    {l : ∀ i, List (Finset (A i))} (hl : Can x (fun i => pack (d.subsetCode i) (l i)))
    (k : ℕ) :
    ∃ B : ∀ i, List (Finset (A i)), Can x (fun i => pack (d.subsetCode i) (B i)) ∧
      ∀ i (L : List (Finset (A i))), L.length ≤ k → L ⊆ l i → Tree.Medial.joinMasks L ∈ B i := by
  obtain ⟨B,hB,ok⟩ := hl.sequences k
  have hh : Uniform x (fun i => pack (d.subsetCode i))
      (fun i L => d.subsetCode i (Tree.Medial.joinMasks L)) := by
    apply Uniform.of_call
    intro Y y arg L hx hL
    exact (d.pull arg hx).joinMasks (ps := L) hL
  exact ⟨_,hh.map (b := d.subsetCode) (f := fun _ => Tree.Medial.joinMasks) hB,
    fun i L h hs => List.mem_map.mpr ⟨L,ok i L h hs,rfl⟩⟩

end Planar.Stack
end

-- Planar.MachineObserved
section
/-!
# Computing the support of a list of ordinary flows

The ordinary labels are read from the same signed integer matrix as
the charged labels. A union of at most a fixed number of supports can
be chosen without bounding the number of vertices of any one support.
-/

namespace Planar.Stack.Integrate
open Tree.Radial Sweep.Incidence Sweep.Incidence.Indexed
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V E F R : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (R i)]
    [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (R i)]
    {A : ∀ i, Arcs (E i) (V i)} {B : ∀ i, Arcs (E i) (R i)}
    {star : ∀ i, F i → Finset (V i)} {rim : ∀ i, F i → Finset (E i)}
    {a b : ∀ i, R i} {c : ∀ i, E i → ℤ}
    {δ : ∀ i, F i → E i → ℤ} {f : ∀ i, F i → V i → ℤ}

namespace Survey
open Sweep.Short
variable (s : Survey x A B star rim)
    {v : ∀ i, E i ⊕ F i → V i → ℤ}
    {l : ∀ i, List (E i ⊕ F i → V i → ℤ)}

theorem observe (hv : Can x (fun i => s.matrixCode i (v i))) :
    Can x (fun i => s.darts.subsetCode i (observed (A i) (v i))) := by
  have he := s.sites.matrixAt s.indices (v := v) hv
  have hj : Can s.darts.bind (fun u => s.indices.code u.1 (.inl u.2)) := s.darts.var.cons true
  have hl := he.call Sigma.fst (fun u : Σ i, E i => .inl u.2)
    (fun u => (A u.1).tail u.2) s.darts.outer hj s.primal.tail
  have hr := he.call Sigma.fst (fun u : Σ i, E i => .inl u.2)
    (fun u => (A u.1).head u.2) s.darts.outer hj s.primal.head
  apply s.darts.collectSet
  exact (hl.zeq hr).neg.congr (by
    intro u
    simp [observed,flow,Arcs.gradient,sub_eq_zero])

theorem combinations (hl : Can x (fun i => pack (s.matrixCode i) (l i))) (k : ℕ) :
    ∃ B : ∀ i, List (Finset (E i)), Can x (fun i => pack (s.darts.subsetCode i) (B i)) ∧
      ∀ i (L : List (Finset (E i))), L.length ≤ k →
      (∀ T ∈ L, ∃ z ∈ l i, observed (A i) z = T) → Tree.Medial.joinMasks L ∈ B i := by
  have hh : Uniform x s.matrixCode
      (fun i z => s.darts.subsetCode i (observed (A i) z)) := by
    apply Uniform.of_call
    intro Y y arg z hx hz
    exact (s.pull arg hx).observe (v := z) hz
  obtain ⟨B,hB,ok⟩ := s.darts.combinations (hh.map (b := s.darts.subsetCode)
    (f := fun i => observed (I := F i) (A i)) hl) k
  exact ⟨B,hB,fun i L h hs => ok i L h (fun T hT => List.mem_map.mpr (hs T hT))⟩

end Survey
end Planar.Stack.Integrate
end

-- Planar.MachineRecovery
section
/-!
# Recover a connected movement from its ordinary contacts

The contact of two shores keeps the original orientations of all
ordinary edges. The seed component after deleting that contact is
exact whenever all other available sites lie on the opposite shore.
-/

namespace Planar.Sweep.Table
open Planar.Demand Finset
variable {V : Type} [DecidableEq V] {es : Edges V}
    {X Y Z D A U T : Finset V} {s : V} {e : V × V}

def pairs (es : Edges V) (X Y : Finset V) : Finset (V × V) :=
  es.toFinset.filter (fun e => (e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2 ∈ X))

theorem mem_pairs :
    e ∈ pairs es X Y ↔ e ∈ es ∧ ((e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2 ∈ X)) := by
  simp [pairs]

theorem pairs_symm (es : Edges V) (X Y : Finset V) : pairs es X Y = pairs es Y X := by
  ext e
  rw [mem_pairs,mem_pairs,or_comm]

theorem pairs_union (es : Edges V) (D X Y : Finset V) :
    pairs es D (X ∪ Y) = pairs es D X ∪ pairs es D Y := by
  ext e
  simp only [mem_union,mem_pairs]
  tauto

def cutAway (es : Edges V) (F : Finset (V × V)) :=
  es.filter (fun e => decide (e ∉ F))

theorem mem_cutAway {F : Finset (V × V)} : e ∈ cutAway es F ↔ e ∈ es ∧ e ∉ F := by
  simp [cutAway]

variable [Fintype V]

noncomputable def recover (es : Edges V) (F : Finset (V × V)) (A : Finset V) (s : V) :=
  Stack.Shore.region (cutAway es F) A s

theorem recover_pairs (hd : Spans es D) (hs : s ∈ D) (ha : D ⊆ A)
    (ht : A \ D ⊆ T) (hh : Disjoint D T) :
    recover es (pairs es D T) A s = D := by
  apply Stack.Shore.eq _ hs
  refine ⟨⟨s,hs⟩,ha,?_,?_⟩
  · intro C hc hn
    obtain ⟨e,he,hsub,hsp⟩ := hd C hc hn
    refine ⟨e,mem_cutAway.mpr ⟨he,?_⟩,hsub,hsp⟩
    intro hp
    rcases (mem_pairs.mp hp).2 with h|h
    · exact disjoint_left.mp hh (hsub (mem_insert_of_mem (mem_singleton_self _))) h.2
    · exact disjoint_left.mp hh (hsub (mem_insert_self ..)) h.1
  · rintro ⟨e,he,h⟩
    obtain ⟨he,hn⟩ := mem_cutAway.mp he
    exact hn (mem_pairs.mpr ⟨he,h.imp (fun h => ⟨h.1,ht h.2⟩) (fun h => ⟨ht h.2,h.1⟩)⟩)

theorem recover_three (hd : Spans es D) (hs : s ∈ D) (ha : D ⊆ A)
    (ht : A \ D ⊆ X ∪ Y ∪ Z) (hh : Disjoint D (X ∪ Y ∪ Z)) :
    recover es (pairs es D X ∪ pairs es D Y ∪ pairs es D Z) A s = D := by
  rw [← pairs_union,← pairs_union]
  exact recover_pairs hd hs ha ht hh

end Planar.Sweep.Table
end

-- Planar.MachineRead
section
/-!
# Reading a final movement from the table

Testing every initialSegment with every contact and every seed avoids any need
for a separate index of winning classes.
-/

namespace Planar.Sweep.Table
open Planar.Demand Planar.Stack Finset
variable {V K : Type} [DecidableEq V] [Fintype V] {es : Edges V}
    {L N X T : Finset V} {s : V} {p q : List (Step V)} {M : Model V K}

abbrev Contacts (V : Type) := List (Finset (V × V))

noncomputable def finish (es : Edges V) (L N : Finset V)
    (l : Order V) (F : Finset (V × V)) (s : V) :=
  l ++ [recover es F (N \ (Movement.read L l).1) s]

noncomputable def readings (es : Edges V) (L N : Finset V)
    (B : Entries V) (C : Contacts V) (vs : List V) : Entries V :=
  (B ×ˢ (C ×ˢ vs)).map fun z => finish es L N z.1 z.2.1 z.2.2

theorem mem_readings {B : Entries V} {C : Contacts V} {vs : List V} {F : Finset (V × V)}
    {l : Order V} (es : Edges V) (L N : Finset V)
    (hl : l ∈ B) (hf : F ∈ C) (hs : s ∈ vs) :
    finish es L N l F s ∈ readings es L N B C vs :=
  List.mem_map.mpr ⟨(l,F,s),List.mem_product.mpr ⟨hl,List.mem_product.mpr ⟨hf,hs⟩⟩,rfl⟩

theorem finish_eq (hp : M.Passage L X p) (ht : T ⊆ N)
    (hd : Spans es (T \ X)) (hs : s ∈ T \ X) :
    finish es L N (movements p) (pairs es (T \ X) Tᶜ) s = movements (p ++ [(X,T)]) := by
  have ha : T \ X ⊆ N \ X := sdiff_subset_sdiff ht Subset.rfl
  have hh : (N \ X) \ (T \ X) ⊆ Tᶜ := by
    intro x hx
    obtain ⟨hn,h⟩ := mem_sdiff.mp hx
    exact mem_compl.mpr (fun hm => h (mem_sdiff.mpr ⟨hm,(mem_sdiff.mp hn).2⟩))
  have hdis : Disjoint (T \ X) Tᶜ := disjoint_compl_right.mono_left sdiff_subset
  simp only [finish,movements,Movement.read_moves hp,recover_pairs hd hs ha hh hdis,
    List.map_append,List.map_cons,List.map_nil]

def LastContact (M : Model V K) (es : Edges V) (L N : Finset V) (C : Contacts V)
    (p : List (Step V)) :=
  ∃ q X T, p = q ++ [(X,T)] ∧ M.Passage L X q ∧ X ⊂ T ∧ T ⊆ N ∧
    Spans es (T \ X) ∧ pairs es (T \ X) Tᶜ ∈ C

theorem read_all {start : List (Step V) → Prop} {C : Contacts V} {vs : List V}
    (hv : ∀ s, s ∈ vs) (h : ∀ p, start p → LastContact M es L N C p) (B : Entries V) :
    Read start B (readings es L N B C vs) := by
  intro p hp hb
  obtain ⟨q,X,T,rfl,hq,hx,ht,hd,hc⟩ := h p hp
  obtain ⟨s,hs⟩ := sdiff_nonempty.mpr hx.2
  rw [proper_append] at hb
  rw [← finish_eq hq ht hd hs]
  exact mem_readings _ _ _ hb hc (hv _)

end Planar.Sweep.Table
end

-- Planar.MachineReadProgram
section
/-!
# Polynomial contact recovery and candidate reading
-/

namespace Planar.Stack.Domain
open Planar.Demand Planar.Sweep
variable {X : Type} {x : X → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] (d : Domain x V)
    {es : ∀ i, Edges (V i)} {F G H : ∀ i, Finset (V i × V i)}
    {A L N : ∀ i, Finset (V i)} {s : ∀ i, V i}
    {B : ∀ i, Table.Entries (V i)} {C : ∀ i, Table.Contacts (V i)}
    {l r : ∀ i, Table.Order (V i)}

noncomputable def contactCode (i : X) := (d.product d).subsetCode i

omit [∀ i, Fintype (V i)] in
theorem cutAway (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hf : Can x (fun i => d.contactCode i (F i))) :
    Can x (fun i => pack (Cut.Hyper.edgeCode d i) (Table.cutAway (es i) (F i))) := by
  let f := Cut.Hyper.edgeCode d
  have ht := (d.product d).memberOf (fun u : Entry es => u.arg)
    (a := Entry.val) (S := fun u => F u.arg) (hf.inEntry f es) (Can.item x f es)
  exact he.filterList (fun i e => decide (e ∉ F i)) ht.neg.decide

theorem recover (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hf : Can x (fun i => d.contactCode i (F i)))
    (ha : Can x (fun i => d.subsetCode i (A i))) (hs : Can x (fun i => d.code i (s i))) :
    Can x (fun i => d.subsetCode i (Table.recover (es i) (F i) (A i) (s i))) :=
  (d.adjacency (d.cutAway he hf)).region ha hs

theorem finish (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hl : Can x (fun i => d.subsetCode i (L i)))
    (hn : Can x (fun i => d.subsetCode i (N i)))
    (hr : Can x (fun i => d.orderCode i (l i)))
    (hf : Can x (fun i => d.contactCode i (F i))) (hs : Can x (fun i => d.code i (s i))) :
    Can x (fun i => d.orderCode i (Table.finish (es i) (L i) (N i) (l i) (F i) (s i))) := by
  have ht := d.readMovements (l := l) hl hr
  unfold traceCode prodCode at ht
  have hd := d.recover he hf (d.diff hn ht.fst) hs
  apply (hr.append (hd.pair (Can.const _ []))).congr
  intro i
  simp only [orderCode,Table.finish,Pack.append,Pack.cons,Pack.nil]

theorem readings (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hl : Can x (fun i => d.subsetCode i (L i)))
    (hn : Can x (fun i => d.subsetCode i (N i)))
    (hb : Can x (fun i => d.prefixCode i (B i)))
    (hc : Can x (fun i => pack (d.contactCode i) (C i))) :
    Can x (fun i => d.prefixCode i (Table.readings (es i) (L i) (N i) (B i) (C i) (d.rows i))) := by
  let ts := fun i => B i ×ˢ (C i ×ˢ d.rows i)
  let f := fun i => prodCode (d.orderCode i) (prodCode (d.contactCode i) (d.code i))
  have ht : Can x (fun i => pack (f i) (ts i)) := by
    unfold prefixCode at hb
    exact hb.product (hc.product d.listed)
  apply ht.mapList d.orderCode
    (fun i z => Table.finish (es i) (L i) (N i) z.1 z.2.1 z.2.2)
  let b := d.pull (fun u : Entry ts => u.arg) (Can.outer x f ts)
  have hz := Can.item x f ts
  unfold f prodCode at hz
  exact b.finish (es := fun u : Entry ts => es u.arg) (L := fun u : Entry ts => L u.arg)
    (N := fun u : Entry ts => N u.arg) (l := fun u : Entry ts => u.val.1)
    (F := fun u : Entry ts => u.val.2.1) (s := fun u : Entry ts => u.val.2.2)
    (he.inEntry f ts) (hl.inEntry f ts) (hn.inEntry f ts) hz.fst hz.snd.fst hz.snd.snd

end Planar.Stack.Domain
end

-- Planar.MachinePlaneContact
section
/-!
# Listing the possible ordinary contacts in one plane call

All masks used to specify the completeness statement are hidden. The
machine receives the plane call alone. A later argument from the
sweep supplies the no-correction hypothesis at each required contact.
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Tree.Radial Integrate PlaneAccess
open Sweep.Short Finset
variable {i : X} {A H : Finset (Edge (G i))} {T : Finset (G i).Dart} {r m : ℕ}

def NoCorrection (i : X) (A H : Finset (Edge (G i))) :=
  ∀ (L : Finset (PlaneCase.DemandIndex (G := G) i)) (Q : Finset (Edge (G i))) z,
    (∀ j ∈ L, Pure A H (u.plane.supports i j)) →
    Sweep.Incidence.length (u.plane.ordinals i) (u.plane.supports i) (labels H L)
      ≤ ((K i/5 : ℕ) : ℤ) →
    u.Guarded i Q → Sweep.Incidence.Answer (u.plane.supports i) (u.plane.costs i)
      (u.shore i ∪ Q) (labels H L) z →
    Sweep.Incidence.Equivalent (u.plane.supports i) z (labels H L)

structure Bounded (i : X) (r : ℕ) (A H : Finset (Edge (G i))) : Prop where
  separate : Disjoint A H
  outer : Disjoint A (u.shore i)
  short : Sweep.cutSize (u.plane.data.edges i) A ≤ 4*((K i : ℤ)+1)
  few : (cells (u.plane.data.edges i) A H).card ≤ r

structure Need (i : X) (r : ℕ) (A H : Finset (Edge (G i))) : Prop extends u.Bounded i r A H where
  exactness : u.NoCorrection i A H

theorem piece_pure (h : Disjoint A H)
    (hs : T ⊆ contact (ordinary (u.plane.rotation i)) A H) :
    ∀ j ∈ u.pieceLabels i A H T, Pure A H (u.plane.supports i j) := by
  rw [u.supports_eq]
  unfold pieceLabels
  exact assigned_pure (star := (Incidence.ofEdges (G i) (u.plane.neighbor i)).star)
    (rim := u.plane.charged i) h hs

theorem border_cost (i : X) (A : Finset (Edge (G i))) :
    (((ordinary (u.plane.rotation i)).border A).card : ℤ) =
      Sweep.cutSize (u.plane.data.edges i) A := by
  obtain ⟨p⟩ := u.plane.pins
  rw [p.order i,(u.plane.data.real i).size]
  simp

structure Chunk (i : X) (r : ℕ) (A H : Finset (Edge (G i))) (T : Finset (G i).Dart) :
    Prop where
  subset : T ⊆ contact (ordinary (u.plane.rotation i)) A H
  short : T.card ≤ K i/5
  ends : ∃ s t, Trail (radial (u.plane.rotation i))
    ((ordinary (u.plane.rotation i)).cut H) T s t ∧
      (∑ z, extras (radial (u.plane.rotation i))
        (boundary (ordinary (u.plane.rotation i)) A H) z) + 4 ≤ errors r

variable {u : PlaneCall x G K W}

theorem Bounded.split (h : u.Bounded i r A H) :
    ∃ L : List (Finset (G i).Dart), L.length ≤ pieces r 21 ∧ L.Pairwise Disjoint ∧
      (∀ T ∈ L, u.Chunk i r A H T) ∧ joinMasks L = contact (ordinary (u.plane.rotation i)) A H := by
  let P := ordinary (u.plane.rotation i)
  have hc : FewCuts P (boundary P A H) (2^r) :=
    cells_bound (L := (darts G u.plane.graph).rows i) h.separate h.few
  have hh := u.plane.high i
  have hl : (contact P A H).card ≤ 21*(K i/5) := by
    apply le_trans (card_le_card (show contact P A H ⊆ P.border A from inter_subset_left))
    have hz : ((P.border A).card : ℤ) ≤ 4*((K i : ℤ)+1) := (u.border_cost i A).le.trans h.short
    omega
  obtain ⟨L,hk,hp,ht,ho⟩ := split_contact (u.plane.survey.pairing i)
    (u.radial_regular i) hc (by omega) hl
  refine ⟨L,hk,hp,fun T h => ⟨(ht T h).1,(ht T h).2.1,(ht T h).2.2⟩,?_⟩
  ext a
  rw [mem_joinMasks]
  exact ⟨by rintro ⟨T,hm,ha⟩; exact (ht T hm).1 ha,ho a⟩

theorem Need.seen {l : List (Labels (G := G) i)} (h : u.Need i r A H)
    (hl : u.HasRecords i r l) (ht : u.Chunk i r A H T) :
    ∃ z ∈ l, observed (ordinary (u.plane.rotation i)) z = T := by
  obtain ⟨v,hv⟩ := (u.spans i).1
  obtain ⟨s,t,g,hε⟩ := ht.ends
  obtain ⟨Q,hQ,z,hz,he⟩ := u.recorded hl v h.outer h.separate ht.subset ht.short g hε
  rw [union_eq_left.mpr (singleton_subset_iff.mpr (mem_union_left Q hv))] at he
  have hh := h.exactness _ Q z (u.piece_pure h.separate ht.subset)
    (u.piece_cost ht.subset ht.short) hQ he
  rw [u.supports_eq] at hh
  unfold pieceLabels at hh
  exact ⟨z,hz,observed_eq (star := (Incidence.ofEdges (G i) (u.plane.neighbor i)).star)
    (rim := u.plane.charged i) ht.subset hh⟩

variable (u : PlaneCall x G K W)

theorem ordinaryList (r : ℕ) :
    ∃ C : ∀ i, List (Finset (G i).Dart),
      Can x (fun i => pack (u.plane.survey.darts.subsetCode i) (C i)) ∧
        ∀ i A H, u.Need i r A H → contact (ordinary (u.plane.rotation i)) A H ∈ C i := by
  obtain ⟨l,hl,ok⟩ := u.readRecords (errors r)
  obtain ⟨C,hC,hh⟩ := u.plane.survey.combinations (l := l) hl (pieces r 21)
  refine ⟨C,hC,?_⟩
  intro i A H h
  obtain ⟨L,hk,_,ht,ho⟩ := h.toBounded.split
  rw [← ho]
  exact hh i L hk (fun T hT => h.seen (ok i) (ht T hT))

end Planar.Stack.PlaneCall
end

-- Planar.MachinePlanePairs
section
/-!
# Projection of dart contacts onto ordinary pairs
-/

namespace Planar.Sweep.Short
open Tree.Radial Stack.Integrate
variable {E V : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]
    {l : List E} {X Y : Finset V} (P : Arcs E V)

theorem to_pairs (h : Disjoint X Y) (hl : ∀ a, a ∈ l) :
    (contact P X Y).image (ends P) = Table.pairs (l.map (ends P)) X Y := by
  ext e
  rw [Finset.mem_image,Table.mem_pairs,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,hl a,rfl⟩,(mem_contact h).mp ha⟩
  · rintro ⟨⟨a,_,rfl⟩,ha⟩
    exact ⟨a,(mem_contact h).mpr ha,rfl⟩

end Planar.Sweep.Short

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Tree.Radial Integrate PlaneAccess
open Sweep.Short Finset
variable {i : X} {A H : Finset (Edge (G i))} {T : Finset (G i).Dart} {r m : ℕ}

theorem pairsList (r : ℕ) :
    ∃ C : ∀ i, Sweep.Table.Contacts (Edge (G i)),
      Can x (fun i => pack (u.a.sites.contactCode i) (C i)) ∧
        ∀ i A H, u.Need i r A H → Sweep.Table.pairs (u.plane.data.edges i) A H ∈ C i := by
  obtain ⟨L,hL,ok⟩ := u.ordinaryList r
  let f := fun i => ends (ordinary (u.plane.rotation i))
  refine ⟨fun i => (L i).map (fun T => T.image (f i)),?_,?_⟩
  · rw [u.sites]
    let s := u.plane.survey
    let d := s.sites.product s.sites
    have hh : Uniform x s.darts.subsetCode
        (fun i T => d.subsetCode i (T.image (f i))) := by
      apply Uniform.of_call
      intro Y y arg T hx ht
      have p := s.primal.pull arg hx
      exact (s.darts.pull arg hx).imageSet (d.pull arg hx) (f := fun j => f (arg j))
        (U := T) (Can.pair p.tail p.head) ht
    exact hh.map (b := d.subsetCode) (f := fun i T => T.image (f i)) hL
  · intro i A H h
    exact List.mem_map.mpr ⟨_,ok i A H h,
      to_pairs (ordinary (u.plane.rotation i)) h.separate ((darts G u.plane.graph).covers i)⟩

end Planar.Stack.PlaneCall
end

-- Planar.SweepShaveThreshold
section
/-!
# Lowering the labels of an upper set by one

An ordinary upper set can only raise a constant oscillation. If
there are no ties across the set, each split lowers the oscillation
by at least one.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}

def Upper (D : Finset α) (f : α → ℤ) (M : Finset α) :=
  ∀ x ∈ D, ∀ y ∈ D, x ∉ M → y ∈ M → f x ≤ f y

def StrictUpper (D : Finset α) (f : α → ℤ) (M : Finset α) :=
  ∀ x ∈ D, ∀ y ∈ D, x ∉ M → y ∈ M → f x < f y

theorem osc_lower_one (D M : Finset α) (f : α → ℤ) :
    osc D (f - ind M) ≤ osc D f + 1 := by
  apply osc_le (by have := osc_nonneg D f; omega)
  intro x hx y hy
  have := sub_le_osc hx hy f
  have := ind_bounds M x
  have := ind_bounds M y
  simp only [Pi.sub_apply]
  omega

theorem Upper.lower (h : Upper D f M) (ho : 0 < osc D f) :
    osc D (f - ind M) ≤ osc D f := by
  apply osc_le ho.le
  intro x hx y hy
  by_cases hm : x ∉ M ∧ y ∈ M
  · have := h x hx y hy hm.1 hm.2
    have := ind_bounds M x
    have := ind_bounds M y
    simp only [Pi.sub_apply]
    omega
  · have h' := sub_le_osc hx hy f
    have h₁ : ind M y ≤ ind M x :=
      bit_mono (fun h => Classical.byContradiction fun hn => hm ⟨hn,h⟩)
    simp only [Pi.sub_apply]
    omega

theorem StrictUpper.lower (h : StrictUpper D f M) :
    osc D (f - ind M) ≤ osc D f := by
  apply osc_le (osc_nonneg ..)
  intro x hx y hy
  have hh := sub_le_osc hx hy f
  have h₀ := osc_nonneg D f
  by_cases hx' : x ∈ M <;> by_cases hy' : y ∈ M
  · simpa [ind,bit,hx',hy'] using hh
  · simp [ind,bit,hx',hy']
    omega
  · have := h x hx y hy hx' hy'
    simp [ind,bit,hx',hy']
    omega
  · simpa [ind,bit,hx',hy'] using hh

theorem StrictUpper.drop (h : StrictUpper D f M) (hs : Split D M) :
    osc D (f - ind M) + 1 ≤ osc D f := by
  obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := hs
  have h₁ := h b hb a ha hb' ha'
  have h₂ := sub_le_osc ha hb f
  rw [← le_sub_iff_add_le]
  apply osc_le (by omega)
  intro x hx y hy
  have hh := sub_le_osc hx hy f
  by_cases hx' : x ∈ M <;> by_cases hy' : y ∈ M
  · have := h b hb y hy hb' hy'
    have := sub_le_osc hx hb f
    simp [ind,bit,hx',hy']
    omega
  · simp [ind,bit,hx',hy']
    omega
  · have := h x hx y hy hx' hy'
    simp [ind,bit,hx',hy']
    omega
  · have := h x hx a ha hx' ha'
    have := sub_le_osc ha hy f
    simp [ind,bit,hx',hy']
    omega

end Planar.Sweep.Incidence
end

-- Planar.SweepShaveMask
section
/-!
# The two masks at an integer level

On a charged support crossing the group, the exterior labels are
all raised by one or all unchanged. Accordingly one of the masks
is the strict upper set of the current labels.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}

def Outer (D B : Finset α) (f : α → ℤ) : Prop :=
  (∀ x ∈ D, f x = 0) ∨ (Split D B ∧ ∀ x ∈ D, f x = if x ∈ B then 0 else 1)

theorem Outer.zero (h : Outer D B f) (hn : ¬ Split D B) : ∀ x ∈ D, f x = 0 :=
  h.resolve_right fun h => hn h.1

theorem Outer.range (h : Outer D B f) (hx : x ∈ D) : 0 ≤ f x ∧ f x ≤ 1 := by
  rcases h with h | ⟨_,h⟩
  · rw [h x hx]
    decide
  · rw [h x hx]
    split <;> decide

theorem Outer.outside (h : Outer D B f) (hx : x ∈ D) (hy : y ∈ D)
    (hx' : x ∉ B) (hy' : y ∉ B) : f x = f y := by
  rcases h with h | ⟨_,h⟩
  · rw [h x hx,h y hy]
  · simp [h x hx,h y hy,hx',hy']

variable [Fintype α]

def band (z : α → ℤ) (n : ℤ) := univ.filter (fun x => z x = n)
def above (z : α → ℤ) (n : ℤ) := univ.filter (fun x => n < z x)
def extra (B : Finset α) (z : α → ℤ) (n : ℤ) := above z n ∪ (band z n \ B)

omit [DecidableEq α] in
@[simp] theorem mem_band : x ∈ band z n ↔ z x = n := by simp [band]

omit [DecidableEq α] in
@[simp] theorem mem_above : x ∈ above z n ↔ n < z x := by simp [above]

@[simp] theorem mem_extra : x ∈ extra B z n ↔ n < z x ∨ z x = n ∧ x ∉ B := by
  simp [extra]

theorem Outer.upper_above (h : Outer D B f) (z : α → ℤ) (n : ℤ) :
    Upper D (f + z) (Incidence.above z n) := by
  intro x hx y hy hx' hy'
  have := h.range hx
  have := h.range hy
  simp only [mem_above,Pi.add_apply] at hx' hy' ⊢
  omega

theorem Outer.upper_extra (h : Outer D B f) (z : α → ℤ) (n : ℤ) :
    Upper D (f + z) (Incidence.extra B z n) := by
  intro x hx y hy hx' hy'
  have := h.range hx
  have := h.range hy
  simp only [mem_extra,Pi.add_apply] at hx' hy' ⊢
  by_cases hh : z x = n
  · have hb : x ∈ B := Classical.byContradiction fun hn => hx' (.inr ⟨hh,hn⟩)
    have hz : f x = 0 := by
      rcases h with h | ⟨_,h⟩
      · exact h x hx
      · simp [h x hx,hb]
    omega
  · omega

theorem Outer.strict (h : Outer D B f) (z : α → ℤ) (n : ℤ) :
    StrictUpper D (f + z) (Incidence.above z n) ∨
      StrictUpper D (f + z) (Incidence.extra B z n) := by
  rcases h with hz | ⟨_,hz⟩
  · left
    intro x hx y hy hx' hy'
    simp only [mem_above,Pi.add_apply,hz x hx,hz y hy] at hx' hy' ⊢
    omega
  · right
    have hh (x : α) (hx : x ∈ D) :
        x ∈ Incidence.extra B z n ↔ n < (f + z) x := by
      rw [mem_extra,Pi.add_apply,hz x hx]
      by_cases h : x ∈ B <;> simp [h]
      omega
    intro x hx y hy hx' hy'
    exact lt_of_le_of_lt (le_of_not_gt (mt (hh x hx).mpr hx')) ((hh y hy).mp hy')

end Planar.Sweep.Incidence
end

-- Planar.SweepShaveCross
section
/-!
# Shaving at a crossing support

A tie split can increase an oscillation only when every exterior
argument is on the chosen level. The enlarged group then stops
charging this support.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}
variable [Fintype α]

theorem Outer.same_mask (h : Outer D B f)
    (hs : Split D (B ∪ band z n)) (ho : osc D (f + z) = 0) :
    osc D (f + z - ind (extra B z n)) = osc D (f + z - ind (above z n)) := by
  obtain ⟨y,hy,hy'⟩ := hs.2
  obtain ⟨hyB,hyn⟩ := notMem_union.mp hy'
  have hh (x : α) (hx : x ∈ D) : ind (extra B z n) x = ind (above z n) x := by
    apply bit_eq.mpr
    rw [mem_extra,mem_above]
    refine ⟨fun h₀ => h₀.resolve_right ?_,Or.inl⟩
    rintro ⟨he,hx'⟩
    have := h.outside hx hy hx' hyB
    have h₁ := sub_le_osc hx hy (f + z)
    have h₂ := sub_le_osc hy hx (f + z)
    simp only [Pi.add_apply,ho] at h₁ h₂
    exact hyn (mem_band.mpr (by omega))
  apply osc_congr
  intro x hx a ha
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,hh x hx,hh a ha]

def ShaveBound (D B : Finset α) (f z : α → ℤ) (n : ℤ) : Prop :=
  osc D (f + z - ind (above z n)) + osc D (f + z - ind (extra B z n)) +
    fee D (B ∪ band z n) (B ∪ band z n) ≤
      osc D (f + z) + osc D (f + z) + fee D B B

theorem Outer.cross_bound (h : Outer D B f) (hs : Split D B) (z : α → ℤ) (n : ℤ) :
    ShaveBound D B f z n := by
  unfold ShaveBound
  rw [fee_state,fee_state,bit,bit,if_pos hs]
  by_cases hh : Split D (B ∪ band z n)
  · rw [if_pos hh]
    by_cases ho : osc D (f + z) = 0
    · have he := h.same_mask hh ho
      rcases h.strict z n with h₁ | h₂
      · have := h₁.lower
        omega
      · have := h₂.lower
        omega
    · have hp := lt_of_le_of_ne (osc_nonneg D (f + z)) (Ne.symm ho)
      have := (h.upper_above z n).lower hp
      have := (h.upper_extra z n).lower hp
      omega
  · rw [if_neg hh]
    rcases h.strict z n with h₁ | h₂
    · have := h₁.lower
      have := osc_lower_one D (extra B z n) (f + z)
      omega
    · have := h₂.lower
      have := osc_lower_one D (above z n) (f + z)
      omega

end Planar.Sweep.Incidence
end

-- Planar.SweepShavePlain
section
/-!
# Shaving at supports with a constant group bit

If the enlarged group splits a previously constant support, one
of the two masks necessarily splits it. Both masks are strict
upper sets there, giving the required unit decrease.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}
variable [Fintype α]

theorem Outer.both (h : Outer D B f) (hn : ¬ Split D B) (z : α → ℤ) (n : ℤ) :
    StrictUpper D (f + z) (Incidence.above z n) ∧
      StrictUpper D (f + z) (Incidence.extra B z n) := by
  have hh := h.zero hn
  constructor
  · intro x hx y hy hx' hy'
    simp only [mem_above,Pi.add_apply,hh x hx,hh y hy] at hx' hy' ⊢
    omega
  · intro x hx y hy hx' hy'
    simp only [mem_extra,Pi.add_apply,hh x hx,hh y hy] at hx' hy' ⊢
    by_cases hxy : z x = z y
    · have hnx : x ∈ B := Classical.byContradiction fun hu =>
        hx' (.inr ⟨by omega,hu⟩)
      have hny : y ∉ B := hy'.resolve_left (by omega) |>.2
      exact (hn ⟨⟨x,hx,hnx⟩,y,hy,hny⟩).elim
    · omega

theorem shave_split (hn : ¬ Split D B) (hs : Split D (B ∪ band z n)) :
    Split D (above z n) ∨ Split D (extra B z n) := by
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := hs
  obtain ⟨hyB,hyn⟩ := notMem_union.mp hy'
  have hxB : x ∉ B := fun h => hn ⟨⟨x,hx,h⟩,y,hy,hyB⟩
  have he := mem_band.mp ((mem_union.mp hx').resolve_left hxB)
  by_cases h : n < z y
  · exact .inl ⟨⟨y,hy,mem_above.mpr h⟩,x,hx,fun h' => (mem_above.mp h').ne he.symm⟩
  · refine .inr ⟨⟨x,hx,mem_extra.mpr (.inr ⟨he,hxB⟩)⟩,y,hy,?_⟩
    exact fun h' => hyn (mem_band.mpr ((mem_extra.mp h').resolve_left h).1)

theorem Outer.bound (h : Outer D B f) (z : α → ℤ) (n : ℤ) : ShaveBound D B f z n := by
  by_cases hs : Split D B
  · exact h.cross_bound hs z n
  obtain ⟨h₁,h₂⟩ := h.both hs z n
  unfold ShaveBound
  rw [fee_state,fee_state,bit,bit,if_neg hs]
  by_cases hh : Split D (B ∪ band z n)
  · rw [if_pos hh]
    rcases shave_split hs hh with h | h
    · have := h₁.drop h
      have := h₂.lower
      omega
    · have := h₁.lower
      have := h₂.drop h
      omega
  · rw [if_neg hh]
    exact add_le_add (add_le_add h₁.lower h₂.lower) le_rfl

end Planar.Sweep.Incidence
end

-- Planar.SweepShaveSum
section
/-!
# Weighted shaving inequalities

The same expansion by occurrence is used for the ordinary price,
the facial term and the oscillation functional.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}

variable [Fintype ι] {es : Edges α} {ds : Charges α} {perm : Finset α → Prop}
  {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}

omit [DecidableEq α] in
theorem phi_total (d : ι → Finset α) (w : ι → Refined) (v : ι → α → ℤ) :
    phi d w v = Local.total w (fun i => osc (d i) (v i)) := rfl

theorem step_total (ex : Local.Expansion ds es d w) (perm : Finset α → Prop) (X Y : Finset α) :
    (refined ds es perm).step X Y = Local.total w (fun i => fee (d i) X Y) :=
  ex.eval (fun D => fee D X Y)

theorem price_total (ex : Local.Expansion ds es d w) (perm : Finset α → Prop) (X : Finset α) :
    (refined ds es perm).price X = Local.total w (fun i => fee (d i) X X) :=
  step_total ex perm X X

theorem phi_indicator (ex : Local.Expansion ds es d w) (perm : Finset α → Prop) (X : Finset α) :
    phi d w (lift (ind X)) = (refined ds es perm).price X := by
  rw [phi_total,price_total ex]
  exact Local.total_eq (fun _ => osc_ind ..)

variable [Fintype α]

theorem shave_sum (ex : Local.Expansion ds es d w) (hv : ∀ i, Outer (d i) B (v i))
    (perm : Finset α → Prop) (z : α → ℤ) (n : ℤ) :
    let F := refined ds es perm
    phi d w (v + lift (z - ind (above z n))) +
      phi d w (v + lift (z - ind (extra B z n))) + F.price (B ∪ band z n) ≤
        phi d w (v + lift z) + phi d w (v + lift z) + F.price B := by
  dsimp only
  simp only [phi_total,price_total ex,← Local.total_add]
  apply Local.total_mono ex.nonneg
  intro i
  simp only [Pi.add_apply,lift,← add_sub_assoc]
  exact (hv i).bound z n

end Planar.Sweep.Incidence
end

-- Planar.SweepShaveOrder
section
/-!
# Ordinary length is minimized first

The facial list is shorter than the weight of an ordinary edge.
Hence improving on binary incidence labels cannot increase ordinary
length, regardless of the labels of the competitor.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}

variable [Fintype ι] {es : Edges α} {ds : Charges α} {perm : Finset α → Prop}
  {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}

variable {ord fac : List ι} {e : ι → α × α} {t : ℕ}

structure Priced (es : Edges α) (ds : Charges α) (ord : List ι)
    (d : ι → Finset α) (w : ι → Refined) : Prop where
  expansion : Local.Expansion ds es d w
  detects : Detects d w
  cuts : ∀ X, length ord d (lift (ind X)) = cutSize es X
  priority : ∀ ⦃v a⦄, (∀ i, osc (d i) (v i) ≤ 1) → phi d w a ≤ phi d w v →
    length ord d a ≤ length ord d v

omit [Fintype ι] in
theorem indicator_length (hp : ∀ i ∈ ord, d i = {(e i).1,(e i).2}) (X : Finset α) :
    length ord d (lift (ind X)) = cutSize (ord.map e) X := by
  induction ord with
  | nil => rfl
  | cons i l ih =>
    have hh := hp i (.head _)
    have ht := ih (fun j hj => hp _ (.tail i hj))
    simp only [length,total,List.map_cons,List.sum_cons,cutSize_cons,lift] at ht ⊢
    rw [ht,hh,osc_ind]
    rfl

omit [DecidableEq α] in
theorem binary_priority [DecidableEq ι] (ht : fac.length < t)
    (hv : ∀ i, osc (d i) (v i) ≤ 1)
    (hh : phi d (weights ord fac t) a ≤ phi d (weights ord fac t) v) :
    length ord d a ≤ length ord d v := by
  have he := (Prod.Lex.toLex_le_toLex'.mp hh).1
  change (ofLex (phi d (weights ord fac t) a)).1 ≤
    (ofLex (phi d (weights ord fac t) v)).1 at he
  rw [phi_int,phi_int] at he
  have h₁ := length_nonneg fac d a
  have h₂ : length fac d v ≤ (fac.length : ℤ) := by
    simpa only [length,mul_one] using total_bound (l := fac) (f := fun i => osc (d i) (v i))
      (fun i _ => hv i)
  by_contra! h
  have h₃ := mul_le_mul_of_nonneg_left (show length ord d v + 1 ≤ length ord d a by omega)
    (Int.natCast_nonneg t)
  rw [mul_add,mul_one] at h₃
  omega

theorem priced [DecidableEq ι] (ht : fac.length < t)
    (ho : Ordinary d (weights ord fac t) ord e)
    (ex : Local.Expansion ds (ord.map e) d (weights ord fac t)) :
    Priced (ord.map e) ds ord d (weights ord fac t) :=
  ⟨ex,ho.detects,indicator_length ho.paired,fun _ _ => binary_priority ht⟩

end Planar.Sweep.Incidence
end

-- Planar.MachinePlanePrices
section
/-!
# The indexed prices of an actual plane case
-/

namespace Planar.Stack.PlaneCase
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open PlaneAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (p : PlaneCase x G K W)
open Sweep.Incidence Sweep.Incidence.Indexed

noncomputable def ends (i : X) : DemandIndex (G := G) i → Edge (G i) × Edge (G i) :=
  Sum.elim (Sweep.Medial.rims (p.plane i)).edge (fun _ =>
    let a := Classical.choice (p.sites_nonempty i)
    (a,a))

theorem ends_eq (i : X) :
    (p.ordinals i).map (p.ends i) = p.data.edges i := by
  rw [ordinals,ord,List.map_map]
  rfl

theorem ordinary_data (i : X) :
    Sweep.Incidence.Ordinary (p.supports i) (p.costs i) (p.ordinals i) (p.ends i) := by
  apply weights_ordinary
  · intro j hj
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
    rfl
  · rw [p.ends_eq]
    exact (p.pricing i).edges.connects.mpr (p.standard i).connected.preconnected

theorem priced (i : X) :
    Priced (p.data.edges i) (p.data.charges i) (p.ordinals i) (p.supports i) (p.costs i) := by
  have hh : (originals (G := G) i).length < scaleAt K n i := by
    simp [originals,fac,scaleAt,Sweep.weight]
  have he := p.expansion i
  rw [← p.ends_eq i] at he ⊢
  exact Sweep.Incidence.priced hh (p.ordinary_data i) he

end Planar.Stack.PlaneCase
end

-- Planar.SweepShaveGuard
section
/-!
# Consequence of protecting a radial guard

A nonzero level misses every protected site. In particular it misses
both the original pins and the guard. If attaching that level lowered
the group's price, the small-set attachment lemma would contradict
global minimality, even when the group overlaps the level.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α : Type} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c Λ b : ℤ} {K : ℕ}
  {B X P Q I : Finset α}

def Confines (es : Edges α) (ds : Charges α) (P B : Finset α) (b : ℤ) : Prop :=
  ∀ ⦃X⦄, Disjoint X P → cutSize es X ≤ 2 * b →
    (refined ds es (fun _ => True)).price B ≤
      (refined ds es (fun _ => True)).price (B ∪ X)

theorem confines (h : MinimalGroup es ds masks c Iᶜ B)
    (hj : Joining es ds masks c K) (ho : OrderRule es ds c Λ)
    (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3) (hb : 2 * b ≤ Λ)
    (hi : I ⊆ P) (hq : Q ⊆ P)
    (hg : ∀ ⦃D⦄, Disjoint D Q → cutSize es D ≤ 2 * b → AllDirect es ds masks c D) :
    Confines es ds P B b := by
  intro X hx hh
  by_contra! hlt
  have hc : cost ds (B ∪ X) (B ∪ X) ≤ cost ds B B :=
    (Prod.Lex.toLex_le_toLex'.mp hlt.le).1
  have hu := (ho _).mp (hc.trans h.direct.1)
  have he := (ho _).mp h.direct.1
  have hd := Local.attach hj ho hK (Local.permitted_direct ho h.permitted he)
    (hg (hx.mono_right hq) hh) he (hh.trans hb) hu
  have hp : X ⊆ Iᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp (hx.mono_right hi) h)
  have ht : B ⊂ B ∪ X := by
    refine ⟨subset_union_left,fun hh => hlt.ne ?_⟩
    exact congrArg _ (Subset.antisymm hh subset_union_left)
  exact hlt.not_ge (h.strict ht (hd.permits (union_subset h.free hp))).le

end Planar.Sweep.Incidence
end

-- Planar.SweepShaveLength
section
/-!
# Each nonzero level lies within the cut budget

The correction length is bounded by the triangle inequality and
the priority of ordinary length. On an edge separating a level the
potential differs by at least one.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}

variable [Fintype ι] {es : Edges α} {ds : Charges α} {perm : Finset α → Prop}
  {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}

variable {ord fac : List ι} {e : ι → α × α} {t : ℕ}

theorem Outer.osc_bound (h : Outer D B f) : osc D f ≤ 1 := by
  apply osc_le (by decide)
  intro x hx y hy
  have := h.range hx
  have := h.range hy
  omega

omit [DecidableEq α] in
theorem Minimum.original (h : Minimum d w v P z) :
    phi d w (v + lift z) ≤ phi d w v := by
  have hz : (lift (0 : α → ℤ) : ι → α → ℤ) = 0 := rfl
  simpa only [hz,add_zero] using h.le 0 (fun _ _ => rfl)

theorem Minimum.ordinary (h : Minimum d w v P z) (hc : Priced es ds ord d w)
    (hv : ∀ i, Outer (d i) B (v i)) :
    length ord d (v + lift z) ≤ length ord d v :=
  hc.priority (fun i => (hv i).osc_bound) h.original

theorem Minimum.correction (h : Minimum d w v P z) (hc : Priced es ds ord d w)
    (hv : ∀ i, Outer (d i) B (v i)) :
    length ord d (lift z) ≤ 2 * length ord d v := by
  have hh := length_add ord d (-v) (v + lift z)
  rw [← add_assoc,neg_add_cancel,zero_add,length_neg] at hh
  have := h.ordinary hc hv
  omega

variable [Fintype α]

omit [Fintype ι] in
theorem band_osc (D : Finset α) (z : α → ℤ) (n : ℤ) :
    osc D (ind (band z n)) ≤ osc D z := by
  rw [osc_ind,fee_state,bit]
  split
  · rename_i h
    obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := h
    have := sub_le_osc hx hy z
    have := sub_le_osc hy hx z
    simp only [mem_band] at hx' hy'
    omega
  · exact osc_nonneg ..

theorem Minimum.band_cost (h : Minimum d w v P z) (hc : Priced es ds ord d w)
    (hv : ∀ i, Outer (d i) B (v i)) (n : ℤ) :
    cutSize es (band z n) ≤ 2 * length ord d v := by
  rw [← hc.cuts]
  exact (total_le (fun _ _ => band_osc _ _ _)).trans (h.correction hc hv)

end Planar.Sweep.Incidence
end

-- Planar.SweepShaveCost
section
/-!
# The cost of the two changes at a minimum

The two changed potentials may have a common nonzero value on the
protected sites. Translation invariance still compares them to the
optimum. If the enlarged group is no cheaper, both changes tie.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}

variable [Fintype ι] {es : Edges α} {ds : Charges α} {perm : Finset α → Prop}
  {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}

variable [Fintype α]

theorem Protected.shave_level (hz : Protected P z) (hn : n ≠ 0) (B : Finset α) :
    Level P (z - ind (above z n)) ∧ Level P (z - ind (extra B z n)) := by
  constructor <;> intro x hx y hy <;>
    simp [Pi.sub_apply,ind,bit,hz x hx,hz y hy,Ne.symm hn]

theorem Minimum.shave (h : Minimum d w v P z) (ex : Local.Expansion ds es d w)
    (hp : P.Nonempty) (hv : ∀ i, Outer (d i) B (v i))
    (hn : n ≠ 0)
    (hb : (refined ds es perm).price B ≤
      (refined ds es perm).price (B ∪ band z n)) :
    phi d w (v + lift (z - ind (above z n))) = phi d w (v + lift z) ∧
    phi d w (v + lift (z - ind (extra B z n))) = phi d w (v + lift z) := by
  obtain ⟨hl,hr⟩ := h.fixed.shave_level hn B
  have h₁ := (h.best hp).le _ hl
  have h₂ := (h.best hp).le _ hr
  have hh := Model.cancel_le (shave_sum ex hv perm z n) hb
  refine ⟨le_antisymm (Model.cancel_le hh h₂) h₁,?_⟩
  rw [add_comm] at hh
  exact le_antisymm (Model.cancel_le hh h₁) h₂

omit [Fintype α] in
theorem Detects.shave (hd : Detects d w)
    (he : phi d w (v + lift (z - ind M)) = phi d w (v + lift z)) (hx : x ∉ M) :
    ∀ y, y ∉ M := by
  have h₁ : UnitBox (z - ind M) z := by
    intro a
    have := ind_bounds M a
    simp only [Pi.sub_apply]
    omega
  have hh := hd v _ _ h₁ he x (by simp [ind,bit,hx])
  intro y hy
  have hz : z y - ind M y = z y := congrFun hh y
  simp [ind,bit,hy] at hz

end Planar.Sweep.Incidence
end

-- Planar.SweepShaveRange
section
/-!
# A confined minimum is a binary potential inside the group

The two levels minus one and one suffice. At the positive level
the larger mask misses all protected sites. At the negative level
the smaller mask contains them.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}

variable [Fintype ι] {es : Edges α} {ds : Charges α} {perm : Finset α → Prop}
  {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}

variable [Fintype α]

theorem Minimum.binary (h : Minimum d w v P z) (ex : Local.Expansion ds es d w)
    (hd : Detects d w) (hp : P.Nonempty) (hv : ∀ i, Outer (d i) B (v i))
    (hb : ∀ n : ℤ, n ≠ 0 → (refined ds es perm).price B ≤
      (refined ds es perm).price (B ∪ band z n)) :
    ∃ A, A ⊆ B ∧ Disjoint A P ∧ z = ind A := by
  obtain ⟨x,hx⟩ := hp
  have hh := h.fixed x hx
  have h₁ := (h.shave ex ⟨x,hx⟩ hv (by decide : (1 : ℤ) ≠ 0) (hb _ (by decide))).2
  have h₂ := (h.shave ex ⟨x,hx⟩ hv (by decide : (-1 : ℤ) ≠ 0) (hb _ (by decide))).1
  have hu := hd.shave h₁ (x := x) (by simp [hh])
  have hl (a : α) : 0 ≤ z a := by
    have hg : a ∈ above z (-1) := by
      by_contra hn
      exact hd.shave h₂ hn x (by simp [hh])
    have := mem_above.mp hg
    omega
  refine ⟨band z 1,?_,?_,?_⟩
  · intro a ha
    exact Classical.byContradiction fun hn =>
      hu a (mem_extra.mpr (.inr ⟨mem_band.mp ha,hn⟩))
  · exact disjoint_left.mpr fun a ha ha' =>
      (by have := h.fixed a ha'; have := mem_band.mp ha; omega)
  · funext a
    have hh := hl a
    have hg : ¬ 1 < z a := fun h => hu a (mem_extra.mpr (.inl h))
    simp only [ind,bit,mem_band]
    split <;> omega

end Planar.Sweep.Incidence
end

-- Planar.SweepConfinement
section
/-!
# Confinement for the fully protected minimum

The minimizer is the indicator of a subset of the true group. Its
ordinary boundary costs at most twice the support length. This form
uses full protection from the start, because the representative
procedure enumerates all needed relative offsets.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}

variable [Fintype ι] {es : Edges α} {ds : Charges α} {perm : Finset α → Prop}
  {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}

variable {ord fac : List ι} {e : ι → α × α} {t : ℕ}

variable [Fintype α] {m : ℤ}

theorem Minimum.confined (h : Minimum d w v P z) (hc : Priced es ds ord d w)
    (hp : P.Nonempty) (hv : ∀ i, Outer (d i) B (v i))
    (hg : Confines es ds P B m) (hb : length ord d v ≤ m) :
    ∃ A, A ⊆ B ∧ Disjoint A P ∧ z = ind A ∧
      length ord d (v + lift (ind A)) ≤ length ord d v ∧
      cutSize es A ≤ 2 * length ord d v := by
  have hh (n : ℤ) (hn : n ≠ 0) : (refined ds es (fun _ => True)).price B ≤
      (refined ds es (fun _ => True)).price (B ∪ band z n) := by
    refine hg (disjoint_left.mpr ?_) ((h.band_cost hc hv n).trans (by omega))
    intro x hx hx'
    exact hn ((mem_band.mp hx).symm.trans (h.fixed x hx'))
  obtain ⟨A,ha,hd,he⟩ := h.binary hc.expansion hc.detects hp hv hh
  subst z
  exact ⟨A,ha,hd,rfl,h.ordinary hc hv,(hc.cuts A).symm.trans_le (h.correction hc hv)⟩

end Planar.Sweep.Incidence
end

-- Planar.SweepPureLabels
section
/-!
# Pure contact labels

A selected argument set lies in the two shores and sees both.
Its two possible labelings are negatives modulo a demand constant.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}

variable [Fintype ι] {es : Edges α} {ds : Charges α} {perm : Finset α → Prop}
  {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}

variable {ord fac : List ι} {e : ι → α × α} {t : ℕ}

open Local
variable {R : ι → Prop} {L : Finset ι} {m : ℤ}

def Across (B T D : Finset α) :=
  D ⊆ B ∪ T ∧ (D ∩ B).Nonempty ∧ (D ∩ T).Nonempty

omit [Fintype ι] in
theorem Across.flip (h : Across B T D) : Across T B D :=
  ⟨by rw [union_comm]; exact h.1,h.2.2,h.2.1⟩

omit [Fintype ι] in
theorem Across.split (h : Across B T D) (hd : Disjoint B T) : Split D B := by
  obtain ⟨x,hx⟩ := h.2.1
  obtain ⟨y,hy⟩ := h.2.2
  exact ⟨⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩,
    y,(mem_inter.mp hy).1,disjoint_right.mp hd (mem_inter.mp hy).2⟩

omit [Fintype ι] in
theorem Across.at (h : Across B T D) (hd : Disjoint B T) (hx : x ∈ D) :
    ind T x = if x ∈ B then 0 else 1 := by
  by_cases hh : x ∈ B
  · simp [ind,bit,hh,disjoint_left.mp hd hh]
  · have ht := (mem_union.mp (h.1 hx)).resolve_left hh
    simp [ind,bit,hh,ht]

omit [Fintype ι] in
theorem labels_outer (hd : Disjoint B T) (hr : ∀ i, R i → Across B T (d i)) :
    ∀ i, Outer (d i) B (labels T R i) := by
  intro i
  classical
  by_cases h : R i
  · simp only [labels,h,↓reduceIte]
    exact .inr ⟨(hr i h).split hd,fun _ => (hr i h).at hd⟩
  · exact .inl (by simp [labels,h])

omit [Fintype ι] in
theorem labels_vector [DecidableEq ι] (L : Finset ι) (T : Finset α) :
    labels T (fun i => i ∈ L) = (fun i => if i ∈ L then ind T else 0) := by
  funext i
  by_cases h : i ∈ L <;> simp [labels,h]

omit [Fintype ι] in
theorem Across.dual (h : Across B T D) (hd : Disjoint B T) (hx : x ∈ D) :
    ind T x + ind B x = 1 := by
  rw [h.at hd hx]
  by_cases hx : x ∈ B <;> simp [ind,bit,hx]

omit [Fintype ι] in
theorem labels_flip (hd : Disjoint B T) (hr : ∀ i, R i → Across B T (d i)) :
    Equivalent d (labels B R) (-labels T R) := by
  intro i x hx y hy
  by_cases h : R i
  · have := (hr i h).dual hd hx
    have := (hr i h).dual hd hy
    simp only [labels,h,↓reduceIte,Pi.neg_apply]
    omega
  · simp [labels,h]

end Planar.Sweep.Incidence
end

-- Planar.SweepPureArc
section
/-!
# A contact correction and a single addition

On each selected demand the old shore is already mixed, so the
state increment is exactly the change of oscillation. Every other
demand can begin charging only if the addition itself splits it.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}

variable [Fintype ι] {es : Edges α} {ds : Charges α} {perm : Finset α → Prop}
  {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}

variable {ord fac : List ι} {e : ι → α × α} {t : ℕ}

open Local
variable {R : ι → Prop} {L : Finset ι} {m : ℤ}

omit [Fintype ι] in
theorem fee_add_step (D T A : Finset α) :
    fee D T (T ∪ A) ≤ fee D T T + fee D A A := by
  rw [fee_state,fee_state]
  by_cases h : Pays D T (T ∪ A)
  · have hh : Split D T ∨ Split D A := h.elim Or.inl (fun h => h.union)
    have h₁ := bit_bounds (Split D T)
    have h₂ := bit_bounds (Split D A)
    rcases hh with hh | hh
    · have he : bit (Split D T) = 1 := if_pos hh
      have := bit_bounds (Pays D T (T ∪ A))
      unfold fee
      omega
    · have he : bit (Split D A) = 1 := if_pos hh
      have := bit_bounds (Pays D T (T ∪ A))
      unfold fee
      omega
  · rw [fee,bit,if_neg h]
    exact add_nonneg (bit_bounds _).1 (bit_bounds _).1

omit [Fintype ι] in
theorem arc_atom (hd : Disjoint T A) (hf : f = 0 ∨ f = ind T ∧ Split D T) :
    fee D (T ∪ A) (T ∪ A) + osc D f ≤ osc D (f + ind A) + fee D T T ∧
    fee D T (T ∪ A) ≤ osc D (f + ind A) + fee D T T := by
  rcases hf with rfl | ⟨rfl,hs⟩
  · have hz : osc D 0 = 0 := by
      exact le_antisymm (osc_le le_rfl (fun _ _ _ _ => by simp)) (osc_nonneg ..)
    rw [zero_add,hz,add_zero,osc_ind,add_comm]
    have h := fee_add_step D T A
    exact ⟨(fee_right ..).trans h,h⟩
  · rw [← ind_union hd,osc_ind,osc_ind]
    refine ⟨le_rfl,?_⟩
    rw [fee_state D T,bit,if_pos hs]
    have h₁ : fee D T (T ∪ A) ≤ 1 := (bit_bounds _).2
    have h₂ : 0 ≤ fee D (T ∪ A) (T ∪ A) := (bit_bounds _).1
    omega

theorem arc_step (ex : Local.Expansion ds es d w) (hd : Disjoint B T)
    (hr : ∀ i, R i → Across B T (d i)) (ha : A ⊆ B) (perm : Finset α → Prop) :
    let F := refined ds es perm
    let l := labels T R
    F.price (T ∪ A) + phi d w l ≤ phi d w (l + lift (ind A)) + F.price T ∧
    F.step T (T ∪ A) - F.price T ≤ phi d w (l + lift (ind A)) := by
  have hh (i : ι) : labels T R i = 0 ∨ labels T R i = ind T ∧ Split (d i) T := by
    by_cases h : R i
    · exact .inr ⟨by simp [labels,h], (hr i h).flip.split hd.symm⟩
    · exact .inl (by simp [labels,h])
  have he (i : ι) := arc_atom (hd.symm.mono_right ha) (hh i)
  dsimp only
  rw [sub_le_iff_le_add]
  simp only [phi_total,step_total ex,price_total ex,← Local.total_add]
  exact ⟨Local.total_mono ex.nonneg (fun i => (he i).1),
    Local.total_mono ex.nonneg (fun i => (he i).2)⟩

end Planar.Sweep.Incidence
end

-- Planar.SweepPureFlip
section
/-!
# Contacts of two true groups have zero correction

Changing the order of the shores negates the potential. Applying
confinement to both choices forces the two potentials to vanish.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] {M N B T A Q : Finset α} {n i : ℤ}

variable [Fintype ι] {es : Edges α} {ds : Charges α} {perm : Finset α → Prop}
  {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}

variable {ord fac : List ι} {e : ι → α × α} {t : ℕ}

open Local
variable {R : ι → Prop} {L : Finset ι} {m : ℤ}

omit [Fintype ι] [DecidableEq α] in
theorem Equivalent.length_eq (he : Equivalent d a b) (ord : List ι) :
    length ord d a = length ord d b :=
  congrArg (total ord) (funext fun i => osc_congr (he i))

omit [DecidableEq α] in
theorem Minimum.opposite (h : Minimum d w v P z) (he : Equivalent d a (-v)) :
    Minimum d w a P (-z) := by
  have hh (u : α → ℤ) : phi d w (a + lift (-u)) = phi d w (v + lift u) := by
    have hu : -v + lift (-u) = -(v + lift u) := by
      change -v + -(lift u : ι → α → ℤ) = _
      rw [neg_add]
    rw [(he.add _).phi_eq w,hu,phi_neg]
  refine ⟨fun x hx => by simp [h.fixed x hx],?_⟩
  intro u hu
  have hp : Protected P (-u) := fun x hx => by simp [hu x hx]
  have h₁ := hh (-u)
  rw [neg_neg] at h₁
  rw [hh,h₁]
  exact h.le _ hp

variable [Fintype α]

theorem Minimum.two_groups (h : Minimum d w (labels T R) P z) (hc : Priced es ds ord d w)
    (hp : P.Nonempty) (hd : Disjoint B T) (hr : ∀ i, R i → Across B T (d i))
    (hB : Confines es ds P B m) (hT : Confines es ds P T m)
    (hb : length ord d (labels T R) ≤ m) : z = 0 := by
  have he := labels_flip hd hr
  have hb' : length ord d (labels B R) ≤ m := by
    rw [he.length_eq,length_neg]
    exact hb
  obtain ⟨X,_,_,hx,_⟩ := h.confined hc hp (labels_outer hd hr) hB hb
  obtain ⟨Y,_,_,hy,_⟩ := (h.opposite he).confined hc hp
    (labels_outer hd.symm (fun i h => (hr i h).flip)) hT hb'
  funext x
  have h₁ : z x = ind X x := congrFun hx x
  have h₂ : -(z x) = ind Y x := congrFun hy x
  have := ind_bounds X x
  have := ind_bounds Y x
  change z x = 0
  omega

end Planar.Sweep.Incidence
end
