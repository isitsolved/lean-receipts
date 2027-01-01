import PlanarTreewidth.Part22

/-!
# Trial comparisons and paths
-/

set_option linter.unusedSectionVars false

-- Planar.FilterSceneBound
section
/-!
# Counting all directed disagreements through residual contacts
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

open Strip

variable [Fintype D] [Fintype α]

namespace Scene
variable (w : Scene α D) {q : Face w.turn}

open Words
variable (j : w.TestBlock) {b : Bool}

lemma two_contacts (h : (w.status j).Good) :
    ∃ x y, w.reaches j x ∧ w.reaches j y ∧ x ≠ y := by
  rcases h with ⟨hz,ho⟩|⟨hz|ho,hc⟩
  · exact ⟨.terminal false,.terminal true,hz,ho,by simp⟩
  · exact ⟨.terminal false,.outline,hz,not_not.mp hc,by simp⟩
  exact ⟨.terminal true,.outline,ho,not_not.mp hc,by simp⟩

theorem count (ho : w.Open) (E : Finset w.TestBlock)
    (hg : ∀ j, j ∉ E → (w.status j).Good) :
    (clashes w.turn w.τ w.P w.Q).card ≤ 3 * w.dark.card + 2 * E.card := by
  have hh : (clashes w.turn w.τ w.P w.Q).card ≤
      3 * w.dark.card + 2 * (E.image w.start).card := by
    refine w.paint.bound (W := w.whites) (black := Dye.black) w.hm.flat
      (fun _ hd => cut.near hd) (fun _ hd he hf => cut.released w.hm hd he hf)
      (fun _ hd => ⟨?_,w.node_free (mem_union_left _ hd.1)⟩)
      (fun _ hd => w.dark_near ho (cut.near hd))
      (fun _ hd => w.white_root (mem_union_left _ hd.1))
      (fun _ e hd => (w.near_safe (cut.near hd) e).1)
      (fun _ e hd => (w.near_safe (cut.near hd) e).2.1)
      (fun _ e hd => (w.near_safe (cut.near hd) e).2.2)
      (fun _ => w.flank) ?_
    · rw [w.near_label (cut.near hd)]
      rfl
    intro z hz hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact w.two_contacts i (hg i fun hi => hn (mem_image_of_mem w.start hi))
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ card_image_le) _)

theorem bounded (ho : w.Open) (hz : (components w.es w.a.B).card ≤ 1)
    (hu : (components w.es w.high).card ≤ n)
    (hb : w.B.card ≤ w.k)
    (hs : (∑ q ∈ w.B, (w.a.c.switches w.turn w.v q).card) ≤ w.k)
    (hg : ∃ E : Finset w.TestBlock, E.card ≤ 5 ∧ ∀ j, j ∉ E → (w.status j).Good) :
    (clashes w.turn w.τ w.P w.Q).card ≤ 3 * (4*w.k + n + 1) + 10 := by
  obtain ⟨E,he,hg⟩ := hg
  have := w.count ho E hg
  have hh := w.dark_count
  omega

end Scene
end Planar.Sweep.Filter
end

-- Planar.FilterSpokes
section
/-!
# Endpoint and boundary incidences of test components
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

open Strip

variable [Fintype D] [Fintype α]

namespace Scene
variable (w : Scene α D) {q : Face w.turn}

open Words
variable (j : w.TestBlock) {b : Bool}

theorem meets_extra {z : Dye α} (hd : w.v d ∈ j.val)
    (he : w.paint.extra (w.grid.corner d) = z) (hz : z.black = true)
    (hr : w.paint.Rooted w.dark (trace d)) (hn : ¬ Covered w.turn w.τ w.P w.Q d) :
    w.reaches j z := by
  subst z
  exact w.paint.meets_trace hz (w.node_free ((w.part j).subset hd)) hr
    (w.start_mem j) (w.at_start j hd) hn

theorem paid (h : w.Open) (hd : w.v d ∈ j.val) (hn : w.grid.near d)
    (hu : (w.status j).clean) : Covered w.turn w.τ w.P w.Q d := by
  by_contra ht
  exact hu (w.meets_extra j hd (w.near_label hn) rfl (w.dark_near h hn) ht)

theorem at_break (hd : w.v d ∈ j.val) (hs : w.v d ∈ w.a.S)
    (hb : w.atFace d ∈ w.B) : (w.status j).one := by
  have hn : ¬ w.grid.near d := fun hn => disjoint_left.mp w.a.ls.symm hs hn.1
  have he : w.paint.extra (w.grid.corner d) = .terminal true := by
    rw [w.far_label hn,secondary,if_pos hb]
  exact w.meets_extra j hd he rfl (w.dark_break hb) (fun h => h.outer.2.2 hb)

theorem meets_point (hd : w.v d ∈ j.val) (hn : ¬ w.grid.release d)
    (hm : w.paint.middle d = .terminal b)
    (hr : w.paint.Rooted w.dark (point d)) : w.reaches j (.terminal b) := by
  rw [← hm]
  exact w.paint.meets_mid hn (by rw [hm]; rfl) (w.node_free ((w.part j).subset hd))
    hr (w.start_mem j) (w.at_start j hd)

theorem meets_vertex (hd : w.v d ∈ j.val) (hn : d ∉ w.r.marks)
    (he : w.paint.node (w.τ d) = .terminal b)
    (hr : w.paint.Rooted w.dark (root (w.τ d))) : w.reaches j (.terminal b) := by
  have hm : w.paint.middle d = .terminal b := by
    rw [w.middle_else hn,w.node_at (w.part j) hd,he,Dye.white_tag]
  have hk : ¬ w.grid.release (w.τ d) := cut.keeps w.hc.left (mt (w.hc.left.stable d).mp hn)
  have ht := w.paint.root_point hk (by rw [w.paint.at_middle,he,hm])
  exact w.meets_point j hd (cut.keeps w.hc.left hn) hm (w.paint.rooted_of
    (((w.paint.point_point (orb_apply w.τ d)).symm).trans ht.symm) hr)

theorem old_pair (hx : w.v d ∈ w.a.c.J ∪ w.a.S)
    (hy : w.v (w.τ d) ∈ w.a.c.O) : d ∉ w.r.marks := by
  intro hd
  have h₁ := disjoint_left.mp (disjoint_union_left.mpr
    ⟨w.a.c.uj.symm,w.a.c.uo.symm.mono_left w.a.S_far⟩) hx
  change w.v d ∉ w.a.c.U at h₁
  have h₂ := disjoint_left.mp w.a.c.uo.symm hy
  exact w.a.c.omega_U hd (by simp [h₁,h₂])

theorem at_zero (ht : Touch w.τ w.v x y) (hd : x ∈ j.val)
    (hx : x ∈ w.a.c.J ∪ w.a.S) (hy : y ∈ w.a.B) : (w.status j).zero := by
  obtain ⟨d,rfl,rfl⟩ := ht
  exact w.meets_vertex j hd (w.old_pair hx (w.a.B_far hy)) (tint_zero w.edges hy) (w.dark_zero hy)

theorem at_one (ht : Touch w.τ w.v x y) (hd : x ∈ j.val)
    (hx : x ∈ w.a.c.J ∪ w.a.S) (hy : y ∈ w.a.F) : (w.status j).one := by
  obtain ⟨d,rfl,rfl⟩ := ht
  exact w.meets_vertex j hd (w.old_pair hx (w.a.F_far hy)) (tint_one w.edges hy)
    (w.dark_one (.inl hy))

theorem full_of_S (hx : x ∈ w.a.S) : w.a.full = true := by
  by_contra hn
  rw [w.a.held (Bool.eq_false_iff.mpr hn)] at hx
  exact notMem_empty _ hx

theorem at_front (ht : Touch w.τ w.v x y) (hd : x ∈ j.val)
    (hx : x ∈ w.a.S) (hy : y ∈ w.a.c.U) : (w.status j).one := by
  obtain ⟨d,rfl,rfl⟩ := ht
  by_cases hh : d ∈ w.r.marks
  · have hn : ¬ w.grid.release d := fun hn =>
      disjoint_left.mp w.a.ls.symm hx (w.grid.leaves d hn).1.1
    exact w.meets_point j hd hn (w.middle_at hh) (w.paint.rooted_mono (w.point_root hh) w.dark_hubs)
  have ho : ¬ Disjoint {w.v d,w.v (w.τ d)} w.a.c.O :=
    not_disjoint_iff.mpr ⟨_,mem_insert_self ..,w.a.S_far hx⟩
  have hj : Disjoint {w.v d,w.v (w.τ d)} w.a.c.J := by
    simp [disjoint_left.mp w.a.c.jo.symm (w.a.S_far hx),disjoint_left.mp w.a.c.uj hy]
  have hp := (mem_union.mp hy).resolve_right (fun hr => hh ((w.a.c.omega_out ho hj).mpr
    (not_disjoint_iff.mpr ⟨_,mem_insert_of_mem (mem_singleton_self _),hr⟩)))
  have hh' : w.High (w.v (w.τ d)) := .inr ⟨w.full_of_S hx,hp⟩
  exact w.meets_vertex j hd hh (w.high_label hh') (w.dark_one hh')

end Scene
end Planar.Sweep.Filter
end

-- Planar.FilterContactFace
section
/-!
# Contacts supplied by a uniform terminal part
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

open Strip

variable [Fintype D] [Fintype α]

namespace Scene
variable (w : Scene α D) {q : Face w.turn}

open Words
variable (j : w.TestBlock) {b : Bool}

structure Sector (j : w.TestBlock) (q : Face w.turn) : Prop where
  regular : q ∉ w.B
  binary : ¬ w.a.c.tri (rim w.v q)
  uniform : (w.t.slots w.turn w.v q).One (w.a.AY (rim w.v q))
  meets : ¬ Disjoint (w.a.AY (rim w.v q)) j.val

variable (s : w.Sector j q)
include s

theorem sector_join : w.join q := by
  obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp s.meets
  refine ⟨s.regular,?_⟩
  rw [groundY w.hm s.binary (farY hx)]
  exact s.uniform

theorem sector_at (hd : w.atFace d = q) (hn : ¬ w.grid.near d) :
    w.paint.Together (trace d) (w.start j) := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp s.meets
  have ha : x ∈ w.ground q := by rw [ground,groundY w.hm s.binary (farY hx)]; exact hx
  obtain ⟨e,he,rfl⟩ := mem_rim.mp (grounds_rim ha)
  have he' := w.same_old s.regular hd he hn (w.on_ground s.regular he ha)
  exact (w.paint.trace_trace he').trans ((w.at_ground (w.part j) (w.sector_join j s) he ha hx').trans
    (w.at_start j hx'))

theorem sector_white (hd : w.atFace d = q) (hn : ¬ w.grid.near d) :
    Dye.black (w.paint.extra (w.grid.corner d)) = false := by
  rw [w.far_label hn,hd]
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp s.meets
  have ha : x ∈ w.ground q := by rw [ground,groundY w.hm s.binary (farY hx)]; exact hx
  have hh := (w.part j).face (w.sector_join j s) (not_disjoint_iff.mpr ⟨x,ha,hx'⟩)
  rw [w.white_label s.regular ⟨_,ha⟩ hh (w.part j)]
  rfl

theorem sector_vertex (hx : x ∈ rim w.v q) (hl : x ∉ w.r.L) (he : w.color x = .terminal b)
    (hr : ∀ d, w.v d = x → w.paint.Rooted w.dark (root d)) :
    w.reaches j (.terminal b) := by
  obtain ⟨d,hd,rfl⟩ := mem_rim.mp hx
  have hn : ¬ w.grid.near d := fun hn => hl hn.1
  change w.paint.node d = _ at he
  rw [← he]
  exact w.paint.meets_site (by rw [he]; rfl) (w.sector_white j s hd hn)
    (hr d rfl) (w.start_mem j) (w.sector_at j s hd hn)

theorem sector_zero (hb : ¬ Disjoint (rim w.v q) w.a.B) : (w.status j).zero := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hb
  exact w.sector_vertex j s hx (disjoint_left.mp w.a.c.lo.symm (w.a.B_far hx'))
    (tint_zero w.edges hx') (fun d hd => w.dark_zero (hd.symm ▸ hx'))

theorem sector_high (hx : x ∈ rim w.v q) (hh : w.High x) : (w.status j).one :=
  w.sector_vertex j s hx (w.high_out hh) (w.high_label hh)
    (fun d hd => w.dark_one (hd.symm ▸ hh))

end Scene
end Planar.Sweep.Filter
end

-- Planar.FilterRegular
section
/-!
# Profiles on all regular face and ordinary demands
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {f : α → Bool} [Fintype α]

variable {E : Finset α} {u : Local.Test.Status}

variable (hm : RotationMap es σ τ v) (hc : Comparable (σ * τ) τ v B k (actual a.c τ v) t)
    (h : Piece σ τ v B (actual a.c τ v) t a.A C)
include hm hc h

variable (g : Contacts σ τ v B a t C u)
include g

theorem Contacts.face_regular (ht : ¬ a.c.tri (rim v q)) (hb : q ∉ B) :
    a.Regular C (rim v q) (t.slots (σ * τ) v q) u := by
  refine ⟨ht,boundaryPart hm ht hc hb h,terminalPart hm ht hc hb h,wholeActive hm ht hc hb h,
    g.face_zero q hb ht,g.face_one q hb ht,?_,?_⟩
  · intro hu hn hz ho
    apply wholeTerminal hm ht hc hb h hu hn
    intro d hd _
    have ht' : Touch τ v (v d) (v ((σ * τ) d)) := ⟨d,rfl,(hm.next d).symm⟩
    obtain ⟨hd',he⟩ := rim_pair (v := v) hd
    exact ⟨fun h => g.no_exit ht ht' h he hz ho,
      fun h => g.no_exit ht (touch_symm hm.inv ht') h hd' hz ho⟩
  intro hu hn hp
  apply wholeBoundary hm ht hc hb h hn hp
  intro d hd hl hx
  obtain ⟨z,hz,_⟩ := not_disjoint_iff.mp hn
  have hh := (regular_mark hm ht).mpr (properX ht ⟨z,hz⟩ hp)
  exact g.paid d hx hl (.inr (hd.symm ▸ hh)) hu

theorem Contacts.edge_regular (he : E = {v d,v (τ d)}) :
    a.Regular C E (t.edgeSlots τ v d) u := by
  refine ⟨he.symm ▸ not_tri a.c _ _,adjacent_boundary hm hc h he,adjacent_terminal hm hc h he,
    adjacent_active hm hc h he,?_,?_,fun hu hn _ _ => adjacent_internal hm hc h he hu hn,?_⟩
  · intro _ hn hz
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hz
    apply g.zero _ hx' (terminalY hx) hy'
    exact pair_touch hm.inv he (mem_inter.mp (subY a _ hx)).1 hy
      (fun he => disjoint_left.mp a.ab (h.subset hx') (he.symm ▸ hy'))
  · intro _ hn ho
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
    have hxE := (mem_inter.mp (subY a _ hx)).1
    rcases ho with hf|hc'
    · obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hf
      apply g.one _ hx' (terminalY hx) hy'
      exact pair_touch hm.inv he hxE hy
        (fun he => disjoint_left.mp a.af (h.subset hx') (he.symm ▸ hy'))
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hc'.1
    have hs := changedY hx hc'
    apply g.front _ hx' hs hy'
    exact pair_touch hm.inv he hxE hy
      (fun he => disjoint_left.mp a.c.uo.symm (a.S_far hs) (he.symm ▸ hy'))
  intro hu hn hp
  exact adjacent_accounted hc he hn hp fun x hm hl hx =>
    g.paid x hx hl (.inr ⟨x,hm,rfl⟩) hu

end Planar.Sweep.Filter
end

-- Planar.FilterContactProof
section
/-!
# All required contacts in the drawn test graph
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

open Strip

variable [Fintype D] [Fintype α]

namespace Scene
variable (w : Scene α D) {q : Face w.turn}

open Words
variable (j : w.TestBlock) {b : Bool}

theorem sector_hub (s : w.Sector j q) (hl : w.r.live w.turn q) : (w.status j).one := by
  obtain ⟨d,hd,hq⟩ := hl
  have hr := w.paint.rooted_mono (w.hub_root hd) w.dark_hubs
  have hg : w.grid.gap d := cut.gap_mark w.hc.left hd
  by_cases hn : w.grid.near d
  · have hf : ¬ w.grid.near (w.turn d) := fun h => hg (iff_of_true hn h)
    have he : w.atFace (w.turn d) = q := (Shape.same_face _ _).trans hq
    exact w.paint.meets_hub (mid d) rfl (w.sector_white j s he hf) hr (w.start_mem j)
      (w.sector_at j s he hf) (w.grid.start_contact hg hn)
  exact w.paint.meets_hub (site d) rfl (w.sector_white j s hq hn) hr (w.start_mem j)
    (w.sector_at j s hq hn) (w.grid.end_contact hg hn)

theorem sector_one (s : w.Sector j q)
    (ho : ¬ Disjoint (rim w.v q) w.a.F ∨ w.a.Changed (rim w.v q)) : (w.status j).one := by
  rcases ho with hf|hc
  · obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hf
    exact w.sector_high j s hx (.inl hx')
  by_cases hh : w.a.c.omega (rim w.v q)
  · exact w.sector_hub j s ((regular_mark w.hm s.binary).mpr hh)
  have hj := Local.Test.Stage.regular_j hc s.binary
  have hr := not_not.mp (mt (w.a.c.omega_out hc.2 hj).mpr hh)
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hc.1
  obtain ⟨y,hy,_⟩ := not_disjoint_iff.mp s.meets
  exact w.sector_high j s hx (.inr ⟨w.full_of_S (changedY hy hc),
    (mem_union.mp hx').resolve_right (disjoint_left.mp hr hx)⟩)

theorem contacts (ho : w.Open) : Contacts w.σ w.τ w.v w.B w.a w.t j.val (w.status j) :=
  ⟨fun _ hx hl ht => w.paid j ho hx ⟨hl,ht⟩,fun _ => w.at_break j,
    w.at_zero j,w.at_one j,w.at_front j,fun _ hb ht hu hn => w.sector_zero j ⟨hb,ht,hu,hn⟩,
    fun _ hb ht hu hn => w.sector_one j ⟨hb,ht,hu,hn⟩⟩

theorem regular_rim (ho : w.Open) (ht : ¬ w.a.c.tri (rim w.v q)) (hb : q ∉ w.B) :
    w.a.Regular j.val (rim w.v q) (w.t.slots w.turn w.v q) (w.status j) :=
  Contacts.face_regular w.hm w.hc (w.part j) (w.contacts j ho) ht hb

theorem regular_edge (ho : w.Open) (d : D) :
    w.a.Regular j.val {w.v d,w.v (w.τ d)} (w.t.edgeSlots w.τ w.v d) (w.status j) :=
  Contacts.edge_regular w.hm w.hc (w.part j) (w.contacts j ho) rfl

end Scene
end Planar.Sweep.Filter
end

-- Planar.FilterProfiles
section
/-!
# Profiles for every occurrence in a formatted rival
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {ι : Type} {S T : Source α ι} {p : ι → Finset α} {i : ι}
    {b : Local.Boundary ι α} {c : Colors α}

lemma both_sides {X L : Finset α} (hx : x ∈ X) (hy : y ∈ X) (hn : ¬ (x ∈ L ↔ y ∈ L)) :
    (X \ L).Nonempty ∧ (X ∩ L).Nonempty := by
  by_cases hh : x ∈ L
  · exact ⟨⟨y,mem_sdiff.mpr ⟨hy,fun h => hn (iff_of_true hh h)⟩⟩,x,mem_inter.mpr ⟨hx,hh⟩⟩
  exact ⟨⟨x,mem_sdiff.mpr ⟨hx,hh⟩⟩,y,mem_inter.mpr ⟨hy,not_not.mp fun h => hn (iff_of_false hh h)⟩⟩

theorem Format.valid (h : Format σ τ v p B t b) (hm : RotationMap es σ τ v)
    (hc : t.coherent (σ * τ) τ v B k) (hs : Supports σ τ v p) (i : ι) :
    Local.Test.Slots.Valid (b i).2 (p i) := by
  rcases hs.all i with ⟨d,hd⟩|⟨q,hq⟩
  · rw [h.edge i d hd,hd]
    apply slots_valid
    intro ht
    exact both_sides (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _))
      (hc.changes_side ht)
  cases he : (b i).1 with
  | true =>
    rw [(h.tri _ _ hq he).2]
    intro _ _ he
    contradiction
  | false =>
    rw [h.binary _ _ hq he,hq]
    apply slots_valid
    rintro ⟨d,hd,hd'⟩
    have hh := ColorBounds.on_face hm hd'
    exact both_sides (hh (mem_insert_self ..)) (hh (mem_insert_of_mem (mem_singleton_self _)))
      (hc.changes_side hd)

namespace Scene
variable [Fintype α] [Fintype ι] [DecidableEq ι] (w : Scene α D)
    (hs : Supports w.σ w.τ w.v p) (hf : Format w.σ w.τ w.v p w.B w.t b)
    (ho : w.Open) (j : w.TestBlock)
include hs hf ho

theorem profiles
    (hb : ∀ q ∈ w.B, w.a.c.tri (rim w.v q) ∨ w.a.c.omega (rim w.v q))
    (ht : w.a.c.breaks w.turn w.v ⊆ w.B) :
    Profiles w.a p b (skipped w.turn w.v p w.B) j.val (w.status j) := by
  intro i
  refine ⟨hf.valid w.hm w.hc.right hs i,?_,?_⟩
  · intro h
    obtain ⟨q,hq,he⟩ := mem_skipped.mp (of_decide_eq_true h)
    rw [he]
    exact (w.contacts j ho).at_break hq (hb q hq) (w.part j).subset
  intro h
  have hn := of_decide_eq_false h
  rcases hs.all i with ⟨d,hd⟩|⟨q,hq⟩
  · rw [hf.edge i d hd,hd]
    exact w.regular_edge j ho d
  have hq' : q ∉ w.B := fun h => hn (mem_skipped.mpr ⟨q,h,hq⟩)
  have he := Bool.eq_false_iff.mpr (fun h => hq' (hf.tri i q hq h).1)
  rw [hf.binary i q hq he,hq]
  exact w.regular_rim j ho (fun h => hq' (ht (Colors.tri_break h))) hq'

end Scene

end Planar.Sweep.Filter
end

-- Planar.FilterFits
section
/-!
# Actual boundary data pass the syntactic checks
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {ι : Type} {S T : Source α ι} {p : ι → Finset α} {i : ι}
    {b : Local.Boundary ι α} {c : Colors α}

lemma Source.Fits.shape (h : S.Fits c p) (hr : Supports σ τ v p) :
    S.shape τ v p = actual c τ v := by
  have he : (S.shape τ v p).marks = (actual c τ v).marks := by
    ext d
    change (∃ i, p i = {v d,v (τ d)} ∧ (S.boundary i).2 ≠ none) ↔ c.omega {v d,v (τ d)}
    rw [h.data]
    constructor
    · rintro ⟨i,hi,hn⟩
      rw [← hi]
      exact not_not.mp (fun h => hn (c.unmarked p i h))
    intro hh
    obtain ⟨i,hi⟩ := hr.edge d
    refine ⟨i,hi,?_⟩
    rw [c.slot p i (by rw [hi]; exact hh)]
    simp
  exact congrArg₂ Shape.mk (show (S.shape τ v p).L = (actual c τ v).L from
    congrArg₂ (· ∪ ·) h.left h.center) he

lemma complement (c : Colors α) (E : Finset α) : E ∩ (c.P ∪ c.O) = E \ c.L := by
  ext x
  rw [mem_inter,mem_sdiff]
  exact and_congr_right' ⟨fun h => disjoint_left.mp (disjoint_union_left.mpr
    ⟨c.pl,c.lo.symm⟩) h,fun h => mem_union.mpr ((c.sides x).imp_right (·.resolve_left h))⟩

lemma actual_slots (c : Colors α) (p : ι → Finset α) (i : ι) :
    (c.boundary p i).2 = splitSlots (p i) c.L (c.omega (p i)) := by
  by_cases hh : c.omega (p i) <;> simp [Colors.boundary,splitSlots,complement,hh]

theorem actual_format (hm : RotationMap es σ τ v)
    (hb : c.breaks (σ * τ) v ⊆ B) :
    Format σ τ v p B (actual c τ v) (c.boundary p) := by
  constructor
  · intro i j h
    simp [Colors.boundary,h]
  · intro i d he
    apply Prod.ext
    · exact Bool.eq_false_iff.mpr (mt (c.tricolor p i).mp (by rw [he]; exact not_tri c _ _))
    change (c.boundary p i).2 = (actual c τ v).edgeSlots τ v d
    rw [actual_slots,he]
    rfl
  · intro i q he ht
    have hh := (c.tricolor p i).mp ht
    exact ⟨hb (Colors.tri_break (he ▸ hh)),c.unmarked p i (c.tri_not_omega hh)⟩
  · intro i q he ht
    have hh : ¬ c.tri (rim v q) := he ▸ mt (c.tricolor p i).mpr (Bool.eq_false_iff.mp ht)
    rw [actual_slots,he,Shape.slots,regular_mark hm hh]
    rfl
  intro i q he ht hl d hd hs
  have hh : ¬ c.tri (rim v q) := he ▸ mt (c.tricolor p i).mpr (Bool.eq_false_iff.mp ht)
  have ho := ((regular_mark hm hh).mp hl).2.2
  have ha := ColorBounds.on_face hm hd
  change c.omega {v d,v (τ d)}
  rw [Colors.omega_split (ho.imp (fun h => h.mono_left ha) (fun h => h.mono_left ha)),
    split_pair,← hm.next]
  exact hs

end Planar.Sweep.Filter
end

-- Planar.SweepPathsMarks
section
/-!
# Recovering the marked slots from a word family

Every marked edge contributes exactly its old-to-future orientation
to the family. For recovery the ordering of the words is immaterial.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

variable [Fintype D] {s : Setup φ τ L M E k}
variable {ws : List (List D)}

theorem Family.marks (f : Family φ τ L M B k ws) (s : Setup φ τ L M E k) (d : D) :
    d ∈ M ↔ d ∈ ws.flatten ∨ τ d ∈ ws.flatten := by
  rw [f.covers,f.covers]
  constructor
  · intro hm
    by_cases hl : L d
    · exact .inr (s.front hm hl)
    exact .inl ⟨hm,hl⟩
  exact fun h => h.elim And.left (fun h => (s.stable _).mp h.1)

theorem Family.direction (f : Family φ τ L M B k ws) (s : Setup φ τ L M E k) (d : D) :
    τ d ∈ ws.flatten ↔ d ∈ M ∧ L d := by
  rw [f.covers]
  refine ⟨fun h => ?_,fun h => s.front h.1 h.2⟩
  have hh := s.back h
  rw [s.inv] at hh
  exact hh

theorem Family.same_marks {L' : D → Prop} {M' : Set D} {B' E' : Finset (Face φ)}
    {k' : ℕ} {ws' : List (List D)}
    (f : Family φ τ L M B k ws) (s : Setup φ τ L M E k)
    (g : Family φ τ L' M' B' k' ws') (t : Setup φ τ L' M' E' k')
    (he : ∀ a, a ∈ ws.flatten ↔ a ∈ ws'.flatten) : M = M' := by
  ext d
  rw [f.marks s,g.marks t,he,he]

theorem Opened.named_degree (h : Opened s B) :
    ∑ q ∈ B, (Interface.changes φ q L).card ≤ (∑ q ∈ E, (Interface.changes φ q L).card) + 2*k := by
  rw [← sum_sdiff h.old,sum_const_nat (s := B \ E) (m := 2)]
  · have := h.count
    omega
  intro q hq
  obtain ⟨he,hc⟩ := s.regular q (h.added hq) (mem_sdiff.mp hq).2
  rw [← he]
  exact hc

end Planar.Sweep.Paths
end

-- Planar.FilterOpening
section
/-!
# Choosing a valid bounded set of breaks on a true proposal
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {ι : Type} {S T : Source α ι} {p : ι → Finset α} {i : ι}
    {b : Local.Boundary ι α} {c : Colors α}

abbrev cutBudget := 3 * shapeCost

structure OpenOn (σ τ : Perm D) (v : D → α) (c : Colors α)
    (B : Finset (Face (σ * τ))) : Prop where
  old : c.breaks (σ * τ) v ⊆ B
  count : B.card ≤ cutBudget
  switches : (∑ q ∈ B, (c.switches (σ * τ) v q).card) ≤ cutBudget
  charged : ∀ q ∈ B, c.tri (rim v q) ∨ c.omega (rim v q)
  cert : Certified (σ * τ) τ (fun d => v d ∈ c.L) (c.omegaEdges τ v) B cutBudget

theorem break_charged (h : q ∈ c.breaks (σ * τ) v) :
    c.tri (rim v q) ∨ c.omega (rim v q) := by
  refine or_iff_not_imp_left.mpr ?_
  intro hn
  obtain ⟨hu,hh⟩ := (Colors.mem_breaks.mp h).resolve_left hn
  have hw : Disjoint (rim v q) c.J ∨ Disjoint (rim v q) c.O :=
    or_iff_not_imp_left.mpr fun hj => not_not.mp fun ho => hn ⟨hu,hj,ho⟩
  obtain ⟨d,hd⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hh)
  obtain ⟨hd,he⟩ := Colors.mem_switches.mp hd
  obtain ⟨hx,hy⟩ := rim_pair (v := v) hd
  apply (Colors.omega_split hw).mpr
  by_cases hx' : v d ∈ c.L
  · exact ⟨⟨_,hx,hx'⟩,_,hy,fun h => he (iff_of_true hx' h)⟩
  exact ⟨⟨_,hy,not_not.mp fun h => he (iff_of_false hx' h)⟩,_,hx,hx'⟩

theorem opening (hm : RotationMap es σ τ v) (h : BreakBounds c σ hm.inv v) :
    ∃ B, OpenOn σ τ v c B := by
  have hs := actual_setup hm h
  obtain ⟨B,hB⟩ := Setup.open_faces hs
  refine ⟨B,hB.old,?_,?_,?_,hB.certified⟩
  · refine hB.card_le.trans ((Nat.add_le_add_right h.count _).trans ?_)
    unfold cutBudget shapeCost switchBudget
    omega
  · have hh := hB.named_degree
    exact hh.trans ((Nat.add_le_add_right h.switches _).trans (by unfold cutBudget shapeCost; omega))
  intro q hq
  by_cases hb : q ∈ c.breaks (σ * τ) v
  · exact break_charged hb
  by_cases ht : c.tri (rim v q)
  · exact .inl ht
  exact .inr ((regular_mark hm ht).mp ((hs.active_iff q).mp (hB.added (mem_sdiff.mpr ⟨hq,hb⟩))))

theorem OpenOn.sound (h : OpenOn σ τ v c B) (hm : RotationMap es σ τ v)
    (hs : Supports σ τ v p) (hf : S.Fits c p) : SoundShape σ τ v p B cutBudget S := by
  unfold SoundShape
  rw [hf.shape hs,hf.data]
  exact ⟨c.omega_subset τ v,h.cert,actual_format hm h.old⟩

theorem OpenOn.skip [Fintype ι] (h : OpenOn σ τ v c B) (i : ι)
    (hi : i ∈ skipped (σ * τ) v p B) : c.omega (p i) ∨ c.tri (p i) := by
  obtain ⟨q,hq,he⟩ := mem_skipped.mp hi
  rw [he]
  exact (h.charged q hq).symm

end Planar.Sweep.Filter
end

-- Planar.TreeLocalTrialExceptions
section
/-!
# Exceptions for a disjoint family of components

Each ordinary pivot endpoint is met by at most one component. At
most three further components can fail to raise the price of the last
group upon addition.
-/

namespace Planar.Sweep.Local.Test

open Finset Demand
variable {α ι κ : Type} [DecidableEq α] {a : Stage α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {b : Boundary ι α} {breaks : Finset ι}
    {v : α} {t : κ → Status} {r : List (Step α)}
    {peak : Refined} {z : Guess ι} {ord fac : List ι} {n : ℕ}
    {u : Finset κ} {f : κ → Finset α}

lemma avoids_pair (hp : (u : Set κ).PairwiseDisjoint f) (x y : α) :
    ∃ e ⊆ u, e.card ≤ 2 ∧ ∀ i ∈ u, i ∉ e → Disjoint {x,y} (f i) := by
  classical
  let hit := fun v => u.filter (fun i => v ∈ f i)
  have hc (v : α) : (hit v).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    obtain ⟨hj,hy⟩ := mem_filter.mp hj
    exact not_not.mp fun hn => disjoint_left.mp (hp hi hj hn) hx hy
  refine ⟨hit x ∪ hit y,union_subset (filter_subset ..) (filter_subset ..),
    (card_union_le ..).trans (Nat.add_le_add (hc x) (hc y)),?_⟩
  intro i hi he
  apply disjoint_left.mpr
  intro z hz hm
  rcases mem_insert.mp hz with rfl | hz
  · exact he (mem_union_left _ (mem_filter.mpr ⟨hi,hm⟩))
  · rw [mem_singleton.mp hz] at hm
    exact he (mem_union_right _ (mem_filter.mpr ⟨hi,hm⟩))

def Stage.Packed (a : Stage α) (M : Model α Refined) :=
  ∀ {κ : Type} {u : Finset κ} (f : κ → Finset α),
    (∀ i ∈ u, f i ⊆ a.A) → (u : Set κ).PairwiseDisjoint f →
    ∃ e ⊆ u, e.card ≤ 3 ∧ ∀ i ∈ u, i ∉ e → (f i).Nonempty →
      M.price a.B < M.price (a.B ∪ f i)

theorem Stage.packed [Fintype α] {masks : Finset α → Prop} {c Λ : ℤ}
    {A : Finset α} {mass : α → ℕ}
    (h : MinimalGroup es ds masks c A a.B) (hf : a.A ⊆ A)
    (hc : Connects es) (hd : ∀ d ∈ ds, Spans es d.1)
    (ho : OrderRule es ds c Λ) (hp : Priority es ds)
    (ha : Attachment es ds masks c Λ) (hs : SmallDirect es ds masks c Λ mass) :
    a.Packed (refined ds es perm) := by
  intro κ u f hh hpair
  have he : ∀ i ∈ u, f i ⊆ A \ a.B := fun i hi _ hx =>
    mem_sdiff.mpr ⟨hf (hh i hi hx),disjoint_left.mp a.ab (hh i hi hx)⟩
  obtain ⟨e,he',hc',hp'⟩ := h.group_pack hc hd ho hp ha hs he hpair
  exact ⟨e,he',hc',fun i hi hn ht => hp' i hi hn ht Subset.rfl⟩

theorem Stage.packed_weighted [Fintype α] {masks : Finset α → Prop} {Λ : ℤ}
    {P : Finset α} {mass : α → ℕ} {K : ℕ} {fs : List (Finset α)}
    (h : MinimalGroup es (weighted es fs (weight K fs.length)) masks
      (threshold (weight K fs.length) Λ) Pᶜ a.B)
    (hu : a.A ⊆ Pᶜ) (hc : Connects es) (hf : ∀ F ∈ fs, Spans es F)
    (hr : RimBound es fs) (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3)
    (hj : Joining es (weighted es fs (weight K fs.length)) masks
      (threshold (weight K fs.length) Λ) K)
    (hs : SmallDirect es (weighted es fs (weight K fs.length)) masks
      (threshold (weight K fs.length) Λ) Λ mass) :
    a.Packed (refined (weighted es fs (weight K fs.length)) es perm) := by
  intro κ u f hh hpair
  have he : ∀ i ∈ u, f i ⊆ Pᶜ \ a.B := fun i hi _ hx =>
    mem_sdiff.mpr ⟨hu (hh i hi hx),disjoint_left.mp a.ab (hh i hi hx)⟩
  obtain ⟨e,he',hc',hp'⟩ := h.weighted_pack hc hf hr hK hj hs he hpair
  exact ⟨e,he',hc',fun i hi hn ht => hp' i hi hn ht Subset.rfl⟩

variable [Fintype α] [DecidableEq ι] [Fintype ι]

theorem good_except (h : ∀ i ∈ u, Profiles a d b breaks (f i) (t i))
    (hd : ∀ i ∈ u, f i ⊆ a.A) (he : ∀ i ∈ u, (f i).Nonempty)
    (hpair : (u : Set κ).PairwiseDisjoint f)
    (ex : Expansion ds es d w) (hb : a.Base (a.model ds es perm) peak r)
    (hw : w = Incidence.weights ord fac n)
    (hg : z.Exact ord fac n (peak - (a.model ds es perm).price a.c.P))
    (hp : ∀ i ∈ ord, ∃ x y, d i = {x,y}) (ha : a.Packed (refined ds es perm))
    (hs : ∀ i ∈ u, ∀ rev, let p := trial (f i) (moves r) rev
       ¬ SlitGain d w perm ord z b breaks (orient d b p) v (f i) p) :
    ∃ e ⊆ u, e.card ≤ 5 ∧ ∀ i ∈ u, i ∉ e → (t i).Good := by
  classical
  obtain ⟨x,y,hxy⟩ := hp z.mark hg.valid.1
  obtain ⟨p,hp',hc,hl⟩ := avoids_pair hpair x y
  obtain ⟨q,hq',hc',hr⟩ := ha f hd hpair
  refine ⟨p ∪ q,union_subset hp' hq',(card_union_le ..).trans (Nat.add_le_add hc hc'),?_⟩
  intro i hi hn
  obtain ⟨hn₁,hn₂⟩ := notMem_union.mp hn
  exact (h i hi).good (hd i hi) (he i hi) ex hb hw hg (hxy ▸ hl i hi hn₁)
    (hr i hi hn₂ (he i hi)) (hs i hi)

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalTestGain
section
/-!
# The test-gain lemma for a passing rival

A list of components may contain repetitions. The conclusion concerns
any disjoint family of nonempty components whose test appears in that
list. It requires no connectivity or maximality test in addition to
the supplied demand profiles.
-/

namespace Planar.Sweep.Local

open Finset Demand Incidence
variable {α ι κ : Type} [DecidableEq α] [Fintype α] {a : Test.Stage α}

theorem Test.Stage.packed_of_conditions {ds : Charges α} {es : Edges α}
    {perm masks : Finset α → Prop} {c : ℤ} {l : List α} {K : ℕ} {P : Finset α}
    (h : Conditions es ds masks c l K P)
    (hg : MinimalGroup es ds masks c Pᶜ a.B) (hf : a.A ⊆ Pᶜ) :
    a.Packed (refined ds es perm) := by
  obtain ⟨_,_,ho,ha,hs⟩ := h.packing
  exact Test.Stage.packed hg hf h.marking.connected h.marking.charges ho h.priority ha hs

namespace Input
open Test
variable [DecidableEq ι] [Fintype ι]
    {m : Input ι α} {s : Bool} {N : Finset α} {r : List (Step α)} {peak : Step α}
    {b : Boundary ι α} {breaks : Finset ι} {v : α} {t : κ → Status}
    {z : Guess ι} {fac : List ι} {n : ℕ} {u : Finset κ} {f : κ → Finset α}
    {L : List (Finset α)} {T : List (Proposal α ι)} {source : Proposal α ι}
    {components : Sweep.Filter.Source α ι → List (Finset α)}

theorem Valid.test_gain (hm : m.Valid)
    (hw : m.w = weights m.ord fac n)
    (hc : Complete a.full m.demands m.edges m.permit m.sites s a.c.U a.c.O a.c.P a.Z N
      peak (r ++ [(a.H,a.Z)]))
    (ho : Ordered r a.c.R a.S)
    (hg : z.Exact m.ord fac n (m.threshold a.full a.c peak))
    (ha : a.Packed m.physical)
    (hs : ¬ m.Rejects z b breaks v (moves r) L)
    (hl : ∀ i ∈ u, f i ∈ L)
    (hd : ∀ i ∈ u, f i ⊆ a.A) (he : ∀ i ∈ u, (f i).Nonempty)
    (hpair : (u : Set κ).PairwiseDisjoint f)
    (h : ∀ i ∈ u, Profiles a m.d b breaks (f i) (t i)) :
    ∃ e ⊆ u, e.card ≤ 5 ∧ ∀ i ∈ u, i ∉ e → (t i).Good := by
  apply good_except (v := v) h hd he hpair hm.expansion (a.base hc hm.laws.hered ho) hw hg
    (fun i hi => ⟨_,_,hm.ordinary.paired i hi⟩) ha
  exact fun i hi rev hr => hs ⟨_,hl i hi,rev,hr⟩

theorem Passes.good (hs : m.Passes z b breaks v T components)
    (hm : m.Valid) (hw : m.w = weights m.ord fac n)
    (hc : Complete a.full m.demands m.edges m.permit m.sites s a.c.U a.c.O a.c.P a.Z N
      peak (r ++ [(a.H,a.Z)]))
    (ho : Ordered r a.c.R a.S)
    (hg : z.Exact m.ord fac n (m.threshold a.full a.c peak))
    (ha : a.Packed m.physical)
    (hx : source ∈ T) (hr : source.1.active = moves r)
    (hl : ∀ i ∈ u, f i ∈ components source.1)
    (hd : ∀ i ∈ u, f i ⊆ a.A) (he : ∀ i ∈ u, (f i).Nonempty)
    (hpair : (u : Set κ).PairwiseDisjoint f)
    (h : ∀ i ∈ u, Profiles a m.d b breaks (f i) (t i)) :
    ∃ e ⊆ u, e.card ≤ 5 ∧ ∀ i ∈ u, i ∉ e → (t i).Good :=
  hm.test_gain hw hc ho hg ha (hr ▸ hs source hx) hl hd he hpair h

end Input
end Planar.Sweep.Local
end

-- Planar.SweepColorCases
section
/-!
# The three choices of colors

The old-side and future-side component counts are symmetric. Holding
the distinguished last group adds at most one component to the far
side. The middle and live sides come from the corresponding child.
-/

namespace Planar.Sweep

open Finset Demand Local Model

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A B D : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}

namespace TrackedCrossing

variable (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
include h

theorem side_counts :
    (components es U).card ≤ oldBudget + 1 ∧ (components es Yᶜ).card ≤ oldBudget + 1 ∧
    (components es Hᶜ).card ≤ oldBudget + 1 := by
  obtain ⟨hl,hr⟩ := (h.track.shores h.conditions h.departure.proper).bounds
  have hh := (component_count_union es Yᶜ (Y \ H)).trans
    (Nat.add_le_add hr (connected_count h.center.group))
  have he : Yᶜ ∪ (Y \ H) = Hᶜ := by
    ext x
    by_cases hx : x ∈ H
    · simp [hx,h.upper hx]
    · by_cases hy : x ∈ Y <;> simp [hx,hy]
  rw [he] at hh
  exact ⟨hl.trans (Nat.le_succ _),hr.trans (Nat.le_succ _),hh⟩

variable (ht : TrackedRead es ds masks c l fs K P s β L N U H Y X Z D e θ)
include ht

theorem colors_held
    (hp : HeldRead es ds (Permitted es ds masks c Pᶜ) l s U Hᶜ Yᶜ X e θ S u)
    (ha : A ⊆ U) (hs : S = child Hᶜ A) :
    ColorBounds es (readColors ha ht.held.disjoint (compl_subset_compl.mpr h.upper)) := by
  obtain ⟨_,hr⟩ := hp.first
  exact ht.held_call.color_bounds h.conditions h.side_counts.1 h.side_counts.2.2
    hr.portion ha ht.held.disjoint (compl_subset_compl.mpr h.upper) hs

theorem colors_full
    (hp : FullRead es ds (Permitted es ds masks c Pᶜ) l s U Yᶜ X Z e θ S W u v)
    (ha : A ⊆ U) (hs : S = child Yᶜ A) :
    ColorBounds es (readColors ha ht.pair.disjoint Subset.rfl) := by
  obtain ⟨_,hr⟩ := hp.first
  exact ht.left_call.color_bounds h.conditions h.side_counts.1 h.side_counts.2.1
    hr.portion ha ht.pair.disjoint Subset.rfl hs

theorem colors_reverse
    (hp : FullRead es ds (Permitted es ds masks c Pᶜ) l (!s) Yᶜ U Z X (revStep e) θ S W u v)
    (ha : A ⊆ Yᶜ) (hs : S = child U A) :
    ColorBounds es (readColors ha ht.pair.disjoint.symm Subset.rfl) := by
  obtain ⟨_,hr⟩ := hp.first
  exact ht.right_call.color_bounds h.conditions h.side_counts.2.1 h.side_counts.1
    hr.portion ha ht.pair.disjoint.symm Subset.rfl hs

end TrackedCrossing

end Planar.Sweep
end

-- Planar.TreeLocalVerified
section
/-!
# Interface between the true read and the screening proof

The terminal roots of type zero lie on the connected last group. In
a full read the separate type-one roots lie on components of U ∪ F.
In a held read it suffices to count the components of F.
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Incidence
variable {α ι κ : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {a : Stage α} {m : Input ι α} {fac : List ι} {n : ℕ} {z : Guess ι}
    {x : Sweep.Filter.Source α ι} {b : Boundary ι α} {breaks : Finset ι}
    {v : α} {t : κ → Status} {u : Finset κ} {f : κ → Finset α}
    {L : List (Finset α)} {T : List (Proposal α ι)}
    {components : Sweep.Filter.Source α ι → List (Finset α)}

def Stage.terminal (a : Stage α) := if a.full then a.c.U ∪ a.F else a.F

def terminalBudget := oldBudget + 6

structure Verified (m : Input ι α) (fac : List ι) (n : ℕ) (x : Sweep.Filter.Source α ι)
    (a : Stage α) (z : Guess ι) : Prop where
  fits : x.Fits a.c m.d
  outer : x.S = a.S
  colors : ColorBounds m.edges a.c
  zero : (Sweep.components m.edges a.B).card ≤ 1
  one : (Sweep.components m.edges a.terminal).card ≤ terminalBudget
  packed : a.Packed m.physical
  data : ∃ peak r D,
    x.active = moves r ∧
    a.Base (a.model m.demands m.edges m.permit) peak r ∧
    z.Exact m.ord fac n (peak - (a.model m.demands m.edges m.permit).price a.c.P) ∧
    SlitBarriers a.c m.physical (Held.model m.demands m.edges m.permit a.c.U a.c.O)
      (peak - (a.model m.demands m.edges m.permit).price a.c.P) D

namespace Verified
variable (h : Verified m fac n x a z)
include h

theorem sites : x.sites = a.A := h.fits.sites_eq.trans (congrArg _ h.outer)

theorem valid : z.Valid m.ord fac n := by
  obtain ⟨_,_,_,_,_,hg,_⟩ := h.data
  exact hg.valid

theorem passes (hm : m.Valid) (hw : m.w = weights m.ord fac n)
    (he : ∀ i ∈ breaks, a.c.omega (m.d i) ∨ a.c.tri (m.d i))
    (v : α) (T : List (Proposal α ι)) (components : Sweep.Filter.Source α ι → List (Finset α)) :
    m.Passes z x.boundary breaks v T components := by
  obtain ⟨_,_,_,_,_,hg,hs⟩ := h.data
  rw [h.fits.data]
  exact hm.passes hw he hs hg v T components

theorem accepted (hm : m.Valid) (hw : m.w = weights m.ord fac n)
    (he : ∀ i ∈ breaks, a.c.omega (m.d i) ∨ a.c.tri (m.d i))
    (v : α) (T : List (Proposal α ι)) (components : Sweep.Filter.Source α ι → List (Finset α)) :
    m.Accepted fac n x.boundary breaks v T components :=
  ⟨z,h.valid,h.passes hm hw he v T components⟩

theorem good (hm : m.Valid) (hw : m.w = weights m.ord fac n)
    (hs : ¬ m.Rejects z b breaks v x.active L)
    (hl : ∀ i ∈ u, f i ∈ L)
    (hd : ∀ i ∈ u, f i ⊆ a.A) (he : ∀ i ∈ u, (f i).Nonempty)
    (hpair : (u : Set κ).PairwiseDisjoint f)
    (hp : ∀ i ∈ u, Profiles a m.d b breaks (f i) (t i)) :
    ∃ e ⊆ u, e.card ≤ 5 ∧ ∀ i ∈ u, i ∉ e → (t i).Good := by
  obtain ⟨_,_,_,hr,hb,hg,_⟩ := h.data
  rw [hr] at hs
  apply good_except (v := v) hp hd he hpair hm.expansion hb hw hg
    (fun i hi => ⟨_,_,hm.ordinary.paired i hi⟩) h.packed
  exact fun i hi rev hr => hs ⟨_,hl i hi,rev,hr⟩

end Verified
end Planar.Sweep.Local.Test
end

-- Planar.FilterVerified
section
/-!
# From the two failed slit tests to a bounded number of disagreements
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {ι : Type} {S T : Source α ι} {p : ι → Finset α} {i : ι}
    {b : Local.Boundary ι α} {c : Colors α}

variable [Fintype α] [Fintype ι] [DecidableEq ι] {m : Local.Input ι α}
    {fac : List ι} {z₀ : Guess ι} {u : α} {L : List (Finset α)}
    {A₀ : List (Proposal α ι)}

abbrev clashBudget := 3 * (4 * cutBudget + Local.Test.terminalBudget + 1) + 10

open Words

theorem compared (hv : Verified m fac n S a z₀) (hm : RotationMap m.edges σ τ v)
    (hs : Supports σ τ v m.d) (hi : m.Valid) (hw : m.w = Incidence.weights m.ord fac n)
    (ho : OpenOn σ τ v a.c B) (hf : Format σ τ v m.d B t b)
    (hc : Comparable (σ * τ) τ v B cutBudget (actual a.c τ v) t)
    (hr : ¬ m.Rejects z₀ b (skipped (σ * τ) v m.d B) u S.active L)
    (hl : ∀ C, Piece σ τ v B (actual a.c τ v) t a.A C → C ∈ L) :
    (clashes (σ * τ) τ ((actual a.c τ v).future (σ * τ) v B)
      (t.future (σ * τ) v B)).card ≤ clashBudget := by
  let w : Scene α D := ⟨m.edges,σ,τ,v,hm,a,t,B,cutBudget,hc⟩
  have hh : w.Open := (hits_iff _ _ _ _).mpr ho.cert.2.2
  have ha (j : w.TestBlock) := w.profiles hs hf hh j ho.charged ho.old
  have hpair : (↑(univ : Finset w.TestBlock) : Set w.TestBlock).PairwiseDisjoint Subtype.val := by
    intro x _ y _ hn
    exact (w.part x).disjoint (w.part y) (mt Subtype.ext hn)
  obtain ⟨e,_,he,hg⟩ := hv.good (u := (univ : Finset w.TestBlock)) (f := Subtype.val)
    (t := w.status) hi hw hr (fun j _ => hl _ (w.part j))
    (fun j _ => (w.part j).subset) (fun j _ => (w.part j).nonempty) hpair (fun j _ => ha j)
  exact w.bounded hh hv.zero hv.one ho.count ho.switches
    ⟨e,he,fun j => hg j (mem_univ _)⟩

end Planar.Sweep.Filter
end

-- Planar.FilterScreen
section
/-!
# Screening the raw list of proposals

A proposal must pass the slit tests in its role as a rival.
In its role as a source it must challenge any comparable proposal
with too many disagreements. These two conditions are used with
the same witness guess and the same set of break faces.

-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {ι : Type} {S T : Source α ι} {p : ι → Finset α} {i : ι}
    {b : Local.Boundary ι α} {c : Colors α}

variable [Fintype α] [Fintype ι] [DecidableEq ι] {m : Local.Input ι α}
    {fac : List ι} {z₀ : Guess ι} {u : α} {L : List (Finset α)}
    {A₀ : List (Proposal α ι)}

abbrev Tests (φ : Perm D) (α ι : Type) :=
  Finset (Face φ) → Source α ι → Source α ι → List (Finset α)

variable {F : Tests (σ * τ) α ι}

def Supplies (σ τ : Perm D) (v : D → α) (p : ι → Finset α)
    (F : Tests (σ * τ) α ι) :=
  ∀ B S T C, Piece σ τ v B (S.shape τ v p) (T.shape τ v p) S.sites C → C ∈ F B S T

def Related (σ τ : Perm D) (v : D → α) (p : ι → Finset α)
    (B : Finset (Face (σ * τ))) (S T : Source α ι) :=
  (S.shape τ v p).exceptional (σ * τ) B = (T.shape τ v p).exceptional (σ * τ) B

def FewClashes (σ τ : Perm D) (v : D → α) (p : ι → Finset α)
    (B : Finset (Face (σ * τ))) (S T : Source α ι) :=
  (Words.clashes (σ * τ) τ ((S.shape τ v p).future (σ * τ) v B)
    ((T.shape τ v p).future (σ * τ) v B)).card ≤ clashBudget

def Challenges (σ τ : Perm D) (v : D → α) (m : Local.Input ι α)
    (u : α) (F : Tests (σ * τ) α ι) (B : Finset (Face (σ * τ))) (z : Guess ι)
    (S T : Source α ι) :=
  SoundShape σ τ v m.d B cutBudget T → Related σ τ v m.d B S T →
  ¬ m.Rejects z T.boundary (skipped (σ * τ) v m.d B) u S.active (F B S T) →
  FewClashes σ τ v m.d B S T

structure Pass (σ τ : Perm D) (v : D → α) (m : Local.Input ι α)
    (u : α) (F : Tests (σ * τ) α ι) (A : List (Proposal α ι)) (S : Source α ι)
    (B : Finset (Face (σ * τ))) (z : Guess ι) : Prop where
  check : SoundShape σ τ v m.d B cutBudget S
  safe : m.Passes z S.boundary (skipped (σ * τ) v m.d B) u A (fun T => F B T S)
  tests : ∀ a ∈ A, Challenges σ τ v m u F B z S a.1

def Survives (σ τ : Perm D) (v : D → α) (m : Local.Input ι α)
    (u : α) (F : Tests (σ * τ) α ι) (fac : List ι) (n : ℕ)
    (A : List (Proposal α ι)) (S : Source α ι) :=
  ∃ B : Finset (Face (σ * τ)), B.card ≤ cutBudget ∧ ∃ z : Guess ι, z.Valid m.ord fac n ∧ Pass σ τ v m u F A S B z

noncomputable def screen (σ τ : Perm D) (v : D → α) (m : Local.Input ι α)
    (u : α) (F : Tests (σ * τ) α ι) (fac : List ι) (n : ℕ)
    (A : List (Proposal α ι)) :=
  A.filter fun a => decide (Survives σ τ v m u F fac n A a.1)

theorem Pass.few {a₁ a₂ : Proposal α ι}
    (h : Pass σ τ v m u F A₀ a₁.1 B z₀) (h' : Pass σ τ v m u F A₀ a₂.1 B z₀)
    (hx : a₁ ∈ A₀) (hy : a₂ ∈ A₀) (hr : Related σ τ v m.d B a₁.1 a₂.1) :
    FewClashes σ τ v m.d B a₁.1 a₂.1 :=
  h.tests a₂ hy h'.check hr (h'.safe a₁ hx)

end Planar.Sweep.Filter
end

-- Planar.TreeLocalFormatSupport
section
/-!
# Recognizing supports of ordinary darts and charged rims

All tests use membership tables, including the table for the
set of demand indices skipped at the exceptional faces.
-/

namespace Planar.Stack.FilterAccess

open Equiv Rotation Sweep Sweep.Paths Sweep.Filter Sweep.Local Sweep.Interface
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {D V I : X → Type}
    {σ τ : ∀ i, Perm (D i)} {v : ∀ i, D i → V i}
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {m : ∀ i, Input (I i) (V i)}
    (h : FilterAccess x σ τ v) (u : LocalAccess x m)
    {r t : ∀ i, Shape (V i) (D i)} {B : ∀ i, Finset (Face (σ i * τ i))}
    {a : ∀ i, D i} {j l : ∀ i, I i} {q : ∀ i, Face (σ i * τ i)}
    {s : ∀ i, Source (V i) (I i)} {b : ∀ i, Boundary (I i) (V i)}

theorem dartSet (ha : Can x (fun i => h.darts.code i (a i))) :
    Can x (fun i => h.sites.subsetCode i {v i (a i),v i (τ i (a i))}) :=
  h.sites.insert (h.site.call id a (Can.refl x) ha)
    (h.sites.singleton (h.site.call id (fun i => τ i (a i)) (Can.refl x)
      (h.turn.call id a (Can.refl x) ha)))

theorem dartEq (hsame : h.sites = u.sites)
    (hj : Can x (fun i => u.labels.code i (j i)))
    (ha : Can x (fun i => h.darts.code i (a i))) :
    Decides x (fun i => (m i).d (j i) = {v i (a i),v i (τ i (a i))}) := by
  apply h.sites.eqSet _ (h.dartSet ha)
  rw [hsame]
  exact u.support.call id j (Can.refl x) hj

theorem rimEq (hsame : h.sites = u.sites)
    (hj : Can x (fun i => u.labels.code i (j i)))
    (hq : Can x (fun i => h.faces.code i (q i))) :
    Decides x (fun i => (m i).d (j i) = rim (v i) (q i)) := by
  apply h.sites.eqSet _ (h.rimCode hq)
  rw [hsame]
  exact u.support.call id j (Can.refl x) hj

theorem isSkipped (hsame : h.sites = u.sites)
    (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hj : Can x (fun i => u.labels.code i (j i))) :
    Decides x (fun i => j i ∈ skipped (σ i * τ i) (v i) (m i).d (B i)) := by
  let F := h.faces
  let g := h.pull Sigma.fst F.outer
  let w := u.pull Sigma.fst F.outer
  have he : g.sites = w.sites := congrArg (fun d => Domain.pull d Sigma.fst F.outer) hsame
  apply (F.ex (fun i q => q ∈ B i ∧ (m i).d (j i) = rim (v i) q)
    ((F.has hb).and (g.rimEq w he (j := fun e => j e.1) (q := Sigma.snd)
      (F.lift hj) F.var))).congr
  exact fun _ => mem_skipped.symm

theorem skippedCan (hsame : h.sites = u.sites)
    (hb : Can x (fun i => h.faces.subsetCode i (B i))) :
    Can x (fun i => u.labels.subsetCode i (skipped (σ i * τ i) (v i) (m i).d (B i))) := by
  let F := u.labels
  let g := h.pull Sigma.fst F.outer
  let w := u.pull Sigma.fst F.outer
  have he : g.sites = w.sites := congrArg (fun d => Domain.pull d Sigma.fst F.outer) hsame
  exact F.collectSet _ (g.isSkipped w he (B := fun e => B e.1) (j := Sigma.snd) (F.lift hb) F.var)

end Planar.Stack.FilterAccess
end

-- Planar.SweepPathsAligned
section
/-!
# Comparing words from different markings

With fixed first and last letters, any collection of the simple directed
paths satisfies the hypotheses for counting disagreements. A longer
initialSegment reaching the same exit would visit its face twice in that path.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}
open Words

structure Trace (φ τ : Perm D) (w : List D) : Prop where
  simple : w.Nodup
  fresh : ∀ ⦃p a x d⦄, (p ++ [a]) ++ [x] <+: w → d ∈ p ++ [a] → ¬ orb φ d x
  turn : ∀ ⦃p a x⦄, (p ++ [a]) ++ [x] <+: w → Arc φ x (τ a)

theorem Walk.trace [Fintype D] {s : Setup φ τ L M E k} (hw : Walk φ τ L M B w)
    (h : Opened s B) : Trace φ τ w :=
  ⟨h.simple hw,fun _ _ _ _ hp => hw.new_face h hp,
    fun _ _ _ hp => (hw.travel_live h hp).arc⟩

theorem Trace.fresh' (h : Trace φ τ w) (hp : r ++ [x] <+: w) (hd : d ∈ r) :
    ¬ orb φ d x := by
  induction r using List.reverseRecOn with
  | nil => simp at hd
  | append_singleton r a => exact h.fresh hp hd

variable {A : Finset (List D)}

theorem aligned (hs : ∀ w ∈ A, Trace φ τ w)
    (hf : ∀ ⦃x y⦄, Appears A [x] → Appears A [y] → x = y)
    (hl : ∀ ⦃p x r y⦄, p ++ [x] ∈ A → r ++ [y] ∈ A → x = y) :
    Aligned A φ τ := by
  refine ⟨fun _ h => (hs _ h).simple,hf,hl,?_,?_⟩
  · intro p r x hp hr ht
    obtain ⟨w,hw,hh⟩ := hr
    obtain ⟨u,hu⟩ := ht
    subst r
    cases u with
    | nil => simp
    | cons d u =>
      have hm : d ∈ p ++ d :: u := List.mem_append_right _ List.mem_cons_self
      have hh' : p ++ [d] <+: w := by
        refine List.IsPrefix.trans ?_ hh
        exact ⟨u ++ [x],by simp⟩
      exfalso
      apply (hs w hw).fresh' hh hm
      induction p using List.reverseRecOn with
      | nil =>
        have he : x = d := hf hp ⟨w,hw,hh'⟩
        subst d
        exact (orb _).refl _
      | append_singleton p a =>
        obtain ⟨v,hv,hp⟩ := hp
        exact (orb _).trans ((hs w hw).turn hh').2
          ((orb _).symm ((hs v hv).turn hp).2)
  intro p a x hh
  obtain ⟨w,hw,hp⟩ := hh
  exact (hs w hw).turn hp

end Planar.Sweep.Paths
end

-- Planar.SweepPathsAlphabet
section
/-!
# Counting the possible words individually

Group all words by their first and last letters. The comparison lemma
bounds a group using only the number of clashes of each ordered pair.
There are at most the square of the alphabet size many groups.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}
open Words

def Ends (a b : D) (w : List D) := [a] <+: w ∧ ∃ p, w = p ++ [b]

theorem has_ends (h : w ≠ []) : ∃ a b, Ends a b w := by
  have hh : ∃ a, [a] <+: w := by
    cases w with
    | nil => exact (h rfl).elim
    | cons a w => exact ⟨a,w,rfl⟩
  obtain ⟨a,ha⟩ := hh
  induction w using List.reverseRecOn with
  | nil => exact (h rfl).elim
  | append_singleton w b => exact ⟨a,b,ha,w,rfl⟩

theorem ends_aligned {A : Finset (List D)} (hs : ∀ w ∈ A, Trace φ τ w)
    (he : ∀ w ∈ A, Ends a b w) : Aligned A φ τ := by
  refine aligned hs ?_ ?_
  · rintro x y ⟨u,hu,hx⟩ ⟨v,hv,hy⟩
    exact (initial_letter hx (he u hu).1).trans (initial_letter (he v hv).1 hy)
  intro p x r y hx hy
  obtain ⟨_,hp⟩ := (he _ hx).2
  obtain ⟨_,hr⟩ := (he _ hy).2
  exact (snoc_eq hp).2.trans (snoc_eq hr).2.symm

def wordBound (n m : ℕ) := n^2 * (n+1)^(2*m+1)

variable [Fintype D] [DecidableEq D] {m : ℕ}

theorem alphabet_count (U : Finset (List D))
    (hne : ∀ w ∈ U, w ≠ []) (hs : ∀ w ∈ U, Trace φ τ w)
    (hc : ∀ u ∈ U, ∃ P, Travel φ τ P u ∧
      ∀ v ∈ U, ∃ Q, Travel φ τ Q v ∧ (clashes φ τ P Q).card ≤ m ∧
        (clashes φ τ Q P).card ≤ m) :
    U.card ≤ wordBound (Fintype.card D) m := by
  let G := fun z : D × D => U.filter (Ends z.1 z.2)
  have ht : U ⊆ univ.biUnion G := by
    intro w hw
    obtain ⟨a,b,he⟩ := has_ends (hne w hw)
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨hw,he⟩⟩
  have hg (z : D × D) : (G z).card ≤ (Fintype.card D + 1)^(2*m+1) := by
    have hu : G z ⊆ U := filter_subset _ _
    have ha := ends_aligned (a := z.1) (b := z.2) (fun w h => hs w (hu h))
      (fun _ h => (mem_filter.mp h).2)
    apply ha.bound (fun h => hne _ (hu h) rfl)
    intro w hw
    obtain ⟨P,hp,hh⟩ := hc w (hu hw)
    exact ⟨P,hp,fun v hv => hh v (hu hv)⟩
  have hh := (card_le_card ht).trans (card_biUnion_le_card_mul univ G _ (fun z _ => hg z))
  simpa only [wordBound,pow_two,card_univ,Fintype.card_prod] using hh

end Planar.Sweep.Paths
end

-- Planar.SweepPathsLists
section
/-!
# Counting short lists of representatives

Each entry is represented by its index in a finite union. Padding by
an empty slot handles lists shorter than the common length bound.
Recovery of membership alone suffices.
-/

namespace Planar.Sweep.Paths
open Finset
open scoped Classical

variable {I α : Type} [Fintype I] {n : ℕ}

theorem list_count (f : I → List α) (U : Finset α)
    (hk : ∀ i, (f i).length ≤ n) (hu : ∀ i x, x ∈ f i → x ∈ U)
    (hi : ∀ i j, (∀ x, x ∈ f i ↔ x ∈ f j) → i = j) :
    Fintype.card I ≤ (U.card + 1)^n := by
  let code (i : I) (t : Fin n) : Option U :=
    if h : t.val < (f i).length then
      some ⟨(f i)[t.val],hu i _ (List.getElem_mem h)⟩
    else none
  have he (i : I) (x : α) : x ∈ f i ↔ ∃ t y, code i t = some y ∧ y.val = x := by
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hx
      refine ⟨⟨a,ha.trans_le (hk i)⟩,⟨_,hu i _ (List.getElem_mem ha)⟩,?_,rfl⟩
      simp [code,ha]
    rintro ⟨t,y,ht,rfl⟩
    unfold code at ht
    split at ht
    · rename_i h
      rw [← Option.some.inj ht]
      exact List.getElem_mem h
    contradiction
  have hc : Function.Injective code := by
    intro i j hh
    apply hi i j
    intro x
    rw [he,he,hh]
  simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Fintype.card_option]
    using Fintype.card_le_of_injective code hc

end Planar.Sweep.Paths
end

-- Planar.SweepPathsCounting
section
/-!
# Counting families of directed words

No common ordering of the words, or agreement of the break marks, is
required. Each individual word in the entire union can use any of the
indices that realizes it.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}
open Words
variable {I : Type} [Fintype I] [Fintype D] [DecidableEq D] {m : ℕ}

def familyBound (n k m : ℕ) := (wordBound n m + 1)^(3*k)

theorem family_count (f : I → List (List D)) (P : I → D → Prop)
    (hk : ∀ i, (f i).length ≤ 3*k)
    (hw : ∀ i w, w ∈ f i → w ≠ [] ∧ Trace φ τ w ∧ Travel φ τ (P i) w)
    (hc : ∀ i j, (clashes φ τ (P i) (P j)).card ≤ m)
    (hi : ∀ i j, (∀ d, d ∈ (f i).flatten ↔ d ∈ (f j).flatten) → i = j) :
    Fintype.card I ≤ familyBound (Fintype.card D) k m := by
  let U := univ.biUnion (fun i => (f i).toFinset)
  have he (w) : w ∈ U ↔ ∃ i, w ∈ f i := by simp [U]
  have ht (w) (hm : w ∈ U) :
      w ≠ [] ∧ Trace φ τ w ∧ ∃ i, Travel φ τ (P i) w := by
    obtain ⟨i,hi⟩ := (he w).mp hm
    have hh := hw i w hi
    exact ⟨hh.1,hh.2.1,i,hh.2.2⟩
  have ha : U.card ≤ wordBound (Fintype.card D) m := by
    refine alphabet_count U (fun w h => (ht w h).1) (fun w h => (ht w h).2.1) ?_
    intro u hu
    obtain ⟨i,hi⟩ := (ht u hu).2.2
    refine ⟨P i,hi,?_⟩
    intro v hv
    obtain ⟨j,hj⟩ := (ht v hv).2.2
    exact ⟨P j,hj,hc i j,hc j i⟩
  refine le_trans (list_count f U hk (fun i w hw => (he w).mpr ⟨i,hw⟩) ?_)
    (Nat.pow_le_pow_left (Nat.succ_le_succ ha) _)
  intro i j hh
  apply hi i j
  intro d
  simp only [List.mem_flatten,hh]

end Planar.Sweep.Paths
end

-- Planar.SweepPathsCount
section
/-!
# A uniform count for certified marked interfaces

The index type need not be finite. It suffices to have a finite
collection whose members are distinguished by their directed letters.
The break set may even vary with the index.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv Words
open scoped Classical

variable {D I : Type}

def future (φ : Perm D) (B : Finset (Face φ)) (L : D → Prop) (M : Set D) (d : D) : Prop :=
  L d ∧ (∃ a ∈ M, face φ a = face φ d) ∧ face φ d ∉ B

variable [Fintype D] [DecidableEq D]

theorem count_varying (A : Finset I) (φ τ : Perm D) (B : I → Finset (Face φ)) (k m : ℕ)
    (L : I → D → Prop) (M : I → Set D) (hi : Function.Involutive τ)
    (hs : ∀ i ∈ A, Stable τ (M i))
    (ht : ∀ i ∈ A, ∀ d, L i (φ d) ↔ L i (τ d))
    (hc : ∀ i ∈ A, M i ⊆ crossing τ (L i))
    (hv : ∀ i ∈ A, Certified φ τ (L i) (M i) (B i) k)
    (hh : ∀ i ∈ A, ∀ j ∈ A,
      (clashes φ τ (future φ (B i) (L i) (M i)) (future φ (B j) (L j) (M j))).card ≤ m)
    (hinj : ∀ i ∈ A, ∀ j ∈ A, (∀ d, Letter (L i) (M i) d ↔ Letter (L j) (M j) d) → i = j) :
    A.card ≤ familyBound (Fintype.card D) k m := by
  let P := fun i : A => future φ (B i.val) (L i.val) (M i.val)
  have he (i : A) := (hv _ i.property).opened hi (hs _ i.property)
    (ht _ i.property) (hc _ i.property)
  choose f hf using fun i : A => (he i).family
  rw [← Fintype.card_coe]
  refine family_count f P (fun i => (hf i).count) ?_
    (fun i j => hh _ i.property _ j.property) ?_
  · intro i w hw
    have hu := (hf i).words w hw
    refine ⟨hu.nonempty,hu.toWalk.trace (he i),hu.toWalk.travel (he i) ?_⟩
    intro x hx hn z hz
    have hq : face φ z = face φ x := Quotient.sound hz
    exact ⟨And.left,fun hl => ⟨hl,⟨x,hx,hq.symm⟩,fun h => hn (hq ▸ h)⟩⟩
  intro i j hd
  refine Subtype.ext (hinj _ i.property _ j.property ?_)
  intro d
  exact ((hf i).covers d).symm.trans ((hd d).trans ((hf j).covers d))

theorem count (A : Finset I) (φ τ : Perm D) (B : Finset (Face φ)) (k m : ℕ)
    (L : I → D → Prop) (M : I → Set D) (hi : Function.Involutive τ)
    (hs : ∀ i ∈ A, Stable τ (M i))
    (ht : ∀ i ∈ A, ∀ d, L i (φ d) ↔ L i (τ d))
    (hc : ∀ i ∈ A, M i ⊆ crossing τ (L i))
    (hv : ∀ i ∈ A, Certified φ τ (L i) (M i) B k)
    (hh : ∀ i ∈ A, ∀ j ∈ A,
      (clashes φ τ (future φ B (L i) (M i)) (future φ B (L j) (M j))).card ≤ m)
    (hinj : ∀ i ∈ A, ∀ j ∈ A, (∀ d, Letter (L i) (M i) d ↔ Letter (L j) (M j) d) → i = j) :
    A.card ≤ familyBound (Fintype.card D) k m :=
  count_varying A φ τ (fun _ => B) k m L M hi hs ht hc hv hh hinj

end Planar.Sweep.Paths
end

-- Planar.SweepPathsTest
section
/-!
# A single path predicate on the observable shape

The predicate can be tested without already knowing that a shape comes
from a true proposal. A true shape admits at least one choice of breaks
passing the test. Every passing shape gives the geometric setup needed
for comparison.
-/

namespace Planar.Sweep.Filter.Shape
open Finset Equiv Rotation Paths Interface Words
open scoped Classical

variable {V D I : Type} [Fintype D] {φ τ : Perm D} {v : D → V}
  {E B : Finset (Face φ)} {k m : ℕ} {a x : D} {r : Shape V D}

def PathTest (r : Shape V D) (φ τ : Perm D) (v : D → V) (B : Finset (Face φ)) (k : ℕ) :=
  Stable τ r.marks ∧ r.marks ⊆ crossing τ (fun d => v d ∈ r.L) ∧
  Certified φ τ (fun d => v d ∈ r.L) r.marks B k

theorem pathTest_of_opened {s : r.coherent φ τ v E k} (h : Opened s B) :
    r.PathTest φ τ v B (3*k) := ⟨s.stable,s.cross,h.certified⟩

theorem PathTest.coherent (h : r.PathTest φ τ v B k) (hi : Function.Involutive τ)
    (ht : ∀ d, v (φ d) = v (τ d)) :
    r.coherent φ τ v B k :=
  h.2.2.setup hi h.1 (fun d => by rw [ht]) h.2.1

theorem PathTest.marks_iff (h : r.PathTest φ τ v B k) (d : D) :
    d ∈ r.marks ↔ Letter (fun x => v x ∈ r.L) r.marks d ∨
      Letter (fun x => v x ∈ r.L) r.marks (τ d) := by
  constructor
  · intro hm
    by_cases hl : v d ∈ r.L
    · exact .inr ⟨(h.1 d).mpr hm,fun hn => h.2.1 hm (propext (iff_of_true hl hn))⟩
    exact .inl ⟨hm,hl⟩
  exact fun h' => h'.elim And.left (fun h' => (h.1 d).mp h'.1)

theorem path_count [DecidableEq D] (A : Finset I) (r : I → Shape V D)
    (hi : Function.Involutive τ) (ht : ∀ d, v (φ d) = v (τ d))
    (hv : ∀ i ∈ A, (r i).PathTest φ τ v B k)
    (hh : ∀ i ∈ A, ∀ j ∈ A,
      (clashes φ τ ((r i).future φ v B) ((r j).future φ v B)).card ≤ m)
    (hinj : ∀ i ∈ A, ∀ j ∈ A, (r i).marks = (r j).marks → i = j) :
    A.card ≤ familyBound (Fintype.card D) k m := by
  refine Paths.count A φ τ B k m (fun i d => v d ∈ (r i).L) (fun i => (r i).marks)
    hi (fun i h => (hv i h).1) (fun _ _ d => by rw [ht]) (fun i h => (hv i h).2.1)
    (fun i h => (hv i h).2.2) hh ?_
  intro i h j h' he
  apply hinj i h j h'
  ext d
  rw [(hv i h).marks_iff,(hv j h').marks_iff,he,he]

end Planar.Sweep.Filter.Shape
end

-- Planar.SweepPathsObserved
section
/-!
# Observing the shape of a proposal

The R and J lists determine L. To test a dart, scan for any marked
demand with its unordered endpoint support. A matching facial
occurrence gives the same answer on every true boundary.
-/

namespace Planar.Sweep.Filter.Source
open Finset Demand Equiv Interface Local
open scoped Classical

variable {V D ι : Type} [DecidableEq V] {σ τ : Perm D} {v : D → V}
  {es : Edges V} {c : Colors V} {d : ι → Finset V} {a : Source V ι}

def observed (d : ι → Finset V) (τ : Perm D) (v : D → V) (a : Source V ι) : Shape V D :=
  ⟨a.R ∪ a.J,{x | ∃ i, d i = {v x,v (τ x)} ∧ (a.boundary i).2 ≠ none}⟩

theorem mem_observed {x : D} :
    x ∈ (a.observed d τ v).marks ↔ ∃ i, d i = {v x,v (τ x)} ∧ (a.boundary i).2 ≠ none := .rfl

theorem observed_stable (a : Source V ι) (d : ι → Finset V) (hi : Function.Involutive τ)
    (v : D → V) : Stable τ (a.observed d τ v).marks := by
  intro x
  rw [mem_observed,mem_observed,hi,pair_comm]

theorem Fits.label (h : a.Fits c d) (i : ι) :
    (a.boundary i).2 ≠ none ↔ c.omega (d i) := by
  rw [h.data]
  by_cases hm : c.omega (d i)
  · rw [c.slot d i hm]
    exact ⟨fun _ => hm,fun _ => Option.some_ne_none _⟩
  simp [c.unmarked d i hm,hm]

theorem Fits.observed [Fintype D] (h : a.Fits c d) (hm : RotationMap es σ τ v)
    (hd : ∀ e ∈ es, ∃ i, d i = {e.1,e.2}) :
    a.observed d τ v = actual c τ v := by
  have he : (a.observed d τ v).marks = c.omegaEdges τ v := by
    ext x
    rw [mem_observed]
    change _ ↔ c.omega {v x,v (τ x)}
    constructor
    · rintro ⟨i,hi,hh⟩
      exact hi ▸ (h.label i).mp hh
    intro hx
    have hn : v x ≠ v (τ x) := fun he => c.omega_subset τ v hx (congrArg (· ∈ c.L) he)
    have hh : ∃ i, d i = {v x,v (τ x)} := by
      rcases (hm.actual x hn).2 with ho|ho
      · exact hd _ ho
      rw [pair_comm]
      exact hd _ ho
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,hi,(h.label i).mpr (hi.symm ▸ hx)⟩
  change (⟨a.R ∪ a.J,(a.observed d τ v).marks⟩ : Shape V D) = ⟨c.L,c.omegaEdges τ v⟩
  rw [h.left,h.center,he]
  rfl

end Planar.Sweep.Filter.Source
end

-- Planar.SweepPathsChecks
section
/-!
# A uniform check for an opened network

The check only needs the slot domain, the two forward permutation
operations and membership in the marked and break sets. In particular
it does not require names for face or component orbits.
-/

namespace Planar.Stack.Domain
open Planar.Sweep.Paths Relation Rotation Equiv
open scoped Classical

variable {X Y : Type} {x : X → Word} {y : Y → Word} {D : X → Type}
    {d : Domain x D} {φ τ : ∀ i, Perm (D i)} {M : ∀ i, Set (D i)}
    {B : ∀ i, Finset (Face (φ i))}

theorem pathsLink (hf : Uniform x d.code (fun i a => d.code i (φ i a)))
    (ht : Uniform x d.code (fun i a => d.code i (τ i a)))
    (hm : Decides d.bind (fun u => u.2 ∈ M u.1)) :
    Decides (d.product d).bind (fun u => link (φ u.1) (τ u.1) (M u.1) u.2.1 u.2.2) := by
  let e := d.product d
  let a := fun u : Σ i, D i × D i => u.2.1
  let b := fun u : Σ i, D i × D i => u.2.2
  have hc : Can e.bind (fun u => pair (d.code u.1 (a u)) (d.code u.1 (b u))) := e.var
  have ha := hf.call Sigma.fst a e.outer hc.fst
  have hb := hf.call Sigma.fst b e.outer hc.snd
  have hr := ht.call Sigma.fst a e.outer hc.fst
  have he := d.ask (fun i v => v ∈ M i) hm Sigma.fst a e.outer hc.fst
  refine Decides.or ?_ (Decides.or ?_ (he.and ?_))
  · exact (ha.eq hc.snd).decides (by intro u; simp [a,b,(d.inj u.1).eq_iff])
  · exact (hb.eq hc.fst).decides (by intro u; simp [a,b,(d.inj u.1).eq_iff])
  exact (hr.eq hc.snd).decides (by intro u; simp [a,b,(d.inj u.1).eq_iff])

theorem pathsHits (hf : Uniform x d.code (fun i a => d.code i (φ i a)))
    (ht : Uniform x d.code (fun i a => d.code i (τ i a)))
    (hm : Decides d.bind (fun u => u.2 ∈ M u.1))
    (hb : Decides d.bind (fun u => face (φ u.1) u.2 ∈ B u.1))
    (hi : ∀ i, Function.Involutive (τ i)) (hs : ∀ i, Sweep.Interface.Stable (τ i) (M i)) :
    Decides x (fun i => Hits (φ i) (hi i) (hs i) (B i)) := by
  let e := d.pull Sigma.fst d.outer
  let r := fun i => link (φ i) (τ i) (M i)
  have he := pathsLink hf ht hm
  have he' : Decides (e.product e).bind (fun u => r u.1.1 u.2.1 u.2.2) := by
    let l := e.product e
    exact (d.product d).ask (fun i a => r i a.1 a.2) he
      (fun u : Σ j : Σ i, D i, D j.1 × D j.1 => u.1.1) Sigma.snd
      (l.lift d.outer) l.var
  have hr := e.reach (fun u => r u.1) Sigma.snd d.var he'
  have hn := e.lookup (arg := Sigma.fst) (p := fun u : Σ j : Σ i, D i, D j.1 =>
    ReflTransGen (r u.1.1) u.1.2) (a := Sigma.snd) (e.lift hr) e.var
  have hc := d.ask (fun i v => face (φ i) v ∈ B i) hb
    (fun u : Σ j : Σ i, D i, D j.1 => u.1.1) Sigma.snd (e.lift d.outer) e.var
  have hh := e.ex (fun u a => ReflTransGen (r u.1) u.2 a ∧ face (φ u.1) a ∈ B u.1) (hn.and hc)
  exact (d.all (fun i v => v ∈ M i → ∃ a, ReflTransGen (r i) v a ∧ face (φ i) a ∈ B i)
    (hm.imp hh)).congr (fun i => (hits_iff (φ i) (hi i) (hs i) (B i)).symm)

end Planar.Stack.Domain
end

-- Planar.SweepPathsOrbit
section
/-!
# Testing equality of face orbits

Run the network search with no marked slots. Only the forward face
permutation needs to be computable.
-/

namespace Planar.Sweep.Paths
open Rotation Interface Equiv Relation
open scoped Classical

variable {D : Type}

theorem face_iff (φ : Perm D) (a b : D) :
    face φ a = face φ b ↔ ReflTransGen (link φ 1 ∅) a b := by
  let hi : Function.Involutive (1 : Perm D) := fun _ => rfl
  let hs : Stable (1 : Perm D) ∅ := fun _ => .rfl
  rw [← conn_iff φ hi hs]
  refine ⟨fun h => orb_in_conn φ _ _ _ (Quotient.exact h),fun h => Quotient.sound ?_⟩
  refine closure_orbit_le ?_ _ _ h
  intro g hg x
  rcases hg with he|he
  · rw [he]
    exact orb_apply _ _
  rw [show g = keep hi hs from he,keep_ne hi hs (show x ∉ (∅ : Set D) by simp)]

end Planar.Sweep.Paths

namespace Planar.Stack.Domain
open Planar.Sweep.Paths Relation Rotation Equiv
open scoped Classical

variable {X Y : Type} {x : X → Word} {y : Y → Word} {D : X → Type}
    {d : Domain x D} {φ τ : ∀ i, Perm (D i)} {M : ∀ i, Set (D i)}
    {B : ∀ i, Finset (Face (φ i))}

theorem pathsOrbit (hf : Uniform x d.code (fun i a => d.code i (φ i a)))
    {a b : ∀ i, D i} (ha : Can x (fun i => d.code i (a i)))
    (hb : Can x (fun i => d.code i (b i))) :
    Decides x (fun i => face (φ i) (a i) = face (φ i) (b i)) := by
  have ht : Uniform x d.code (fun i a => d.code i ((1 : Perm (D i)) a)) := d.var
  have hm : Decides d.bind (fun u => u.2 ∈ (∅ : Set (D u.1))) := by
    exact (Decides.const _ False).congr (by intro u; simp)
  have he := pathsLink (M := fun _ => ∅) hf ht hm
  exact (d.reachable (fun i => link (φ i) 1 ∅) a b ha hb he).congr
    (fun i => (face_iff (φ i) _ _).symm)

end Planar.Stack.Domain
end

-- Planar.SweepPathsSlots
section
/-!
# Listing marked and changing slots

The slot lists are indexed by an arbitrary slot on the requested face.
Their cardinalities and equality can therefore be tested without
choosing names for the face orbits.
-/

namespace Planar.Stack.Domain
open Planar.Sweep.Paths Relation Rotation Equiv
open scoped Classical

variable {X Y : Type} {x : X → Word} {y : Y → Word} {D : X → Type}
    {d : Domain x D} {φ τ : ∀ i, Perm (D i)} {M : ∀ i, Set (D i)}
    {B : ∀ i, Finset (Face (φ i))}
variable [∀ i, Fintype (D i)] {L : ∀ i, D i → Prop} {k : X → ℕ} {a : ∀ i, D i}

theorem pathsBoundary (hm : Decides d.bind (fun u => u.2 ∈ M u.1))
    (hb : Decides d.bind (fun u => face (φ u.1) u.2 ∈ B u.1)) :
    Can x (fun i => d.subsetCode i (boundary (φ i) (M i) (B i))) :=
  d.collectSet _ ((hm.and hb).congr (fun _ => mem_boundary.symm))

theorem pathsMarked (hf : Uniform x d.code (fun i a => d.code i (φ i a)))
    (hm : Decides d.bind (fun u => u.2 ∈ M u.1))
    (ha : Can x (fun i => d.code i (a i))) :
    Can x (fun i => d.subsetCode i (marked (φ i) (M i) (face (φ i) (a i)))) := by
  let e := d.pull Sigma.fst d.outer
  have he := pathsOrbit (d := e) (φ := fun u => φ u.1) (hf.pull Sigma.fst d.outer)
    (a := Sigma.snd) (b := fun u => a u.1) d.var (d.lift ha)
  exact d.collectSet _ ((hm.and he).congr (fun _ => mem_marked.symm))

theorem pathsChanges (hf : Uniform x d.code (fun i a => d.code i (φ i a)))
    (hl : Decides d.bind (fun u => L u.1 u.2)) (ha : Can x (fun i => d.code i (a i))) :
    Can x (fun i => d.subsetCode i (Sweep.Interface.changes (φ i) (face (φ i) (a i)) (L i))) := by
  let e := d.pull Sigma.fst d.outer
  have he := pathsOrbit (d := e) (φ := fun u => φ u.1) (hf.pull Sigma.fst d.outer)
    (a := Sigma.snd) (b := fun u => a u.1) d.var (d.lift ha)
  have hn := d.ask L hl Sigma.fst (fun u : Σ i, D i => φ u.1 u.2) d.outer hf
  exact d.collectSet _ ((he.and (hl.iff hn).neg).congr (fun _ => Sweep.Interface.mem_changes.symm))

end Planar.Stack.Domain
end

-- Planar.SweepPathsValidator
section
/-!
# Testing certificates on arbitrary proposed shapes

This test does not require the setup hypotheses on the input. It can
reject failed guesses in a raw list before the word bound is invoked.
-/

namespace Planar.Stack.Domain
open Planar.Sweep.Paths Relation Rotation Equiv
open scoped Classical

variable {X Y : Type} {x : X → Word} {y : Y → Word} {D : X → Type}
    {d : Domain x D} {φ τ : ∀ i, Perm (D i)} {M : ∀ i, Set (D i)}
    {B : ∀ i, Finset (Face (φ i))}
variable [∀ i, Fintype (D i)] {L : ∀ i, D i → Prop} {k : X → ℕ} {a : ∀ i, D i}

theorem pathsCertified (hf : Uniform x d.code (fun i a => d.code i (φ i a)))
    (ht : Uniform x d.code (fun i a => d.code i (τ i a)))
    (hl : Decides d.bind (fun u => L u.1 u.2))
    (hm : Decides d.bind (fun u => u.2 ∈ M u.1))
    (hb : Decides d.bind (fun u => face (φ u.1) u.2 ∈ B u.1))
    (hi : ∀ i, Function.Involutive (τ i)) (hs : ∀ i, Sweep.Interface.Stable (τ i) (M i))
    (hk : Can x (fun i => unary (k i))) :
    Decides x (fun i => Certified (φ i) (τ i) (L i) (M i) (B i) (k i)) := by
  let e := d.pull Sigma.fst d.outer
  have hh := pathsHits hf ht hm hb hi hs
  have h₀ := d.card (pathsBoundary hm hb)
  have he := d.ask (fun i a => a ∈ M i) hm
    (fun u : Σ j : Σ i, D i, D j.1 => u.1.1) Sigma.snd (e.lift d.outer) e.var
  have hn := d.ask L hl
    (fun u : Σ j : Σ i, D i, D j.1 => u.1.1) Sigma.snd (e.lift d.outer) e.var
  have h₁ := pathsMarked (d := e) (a := Sigma.snd) (M := fun u => M u.1)
    (φ := fun u => φ u.1) (hf.pull Sigma.fst d.outer) he d.var
  have h₂ := pathsChanges (d := e) (a := Sigma.snd) (L := fun u => L u.1)
    (φ := fun u => φ u.1) (hf.pull Sigma.fst d.outer) hn d.var
  have h₃ : Decides d.bind (fun u => (marked (φ u.1) (M u.1) (face (φ u.1) u.2)).card = 2) :=
    ((e.card h₁).unary_eq (b := fun _ => 2) (Can.const _ (unary 2))).decides (by intro i; simp)
  refine Decides.and ((h₀.unary_le hk).decides (by intro i; simp)) (Decides.and ?_ ?_)
  · exact d.all _ (hm.imp (hb.neg.imp ((e.eqSet h₁ h₂).and h₃)))
  exact hh.congr (fun i => hits_iff (φ i) (hi i) (hs i) (B i))

end Planar.Stack.Domain
end

-- Planar.SweepPathsAccess
section
/-!
# Checking arbitrary marked shapes in the filter

The two preliminary tests concern only marked slots. Once their
success is known the reachability test and local cardinality tests
decide the path certificate.
-/

namespace Planar.Stack.FilterAccess
open Equiv Rotation Sweep Sweep.Paths
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {D V : X → Type}
    {σ τ : ∀ i, Perm (D i)} {v : ∀ i, D i → V i}
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (D i)]
    (h : FilterAccess x σ τ v)
    {r : ∀ i, Sweep.Filter.Shape (V i) (D i)} {B : ∀ i, Finset (Face (σ i * τ i))}
    {k : X → ℕ}

omit [∀ i, DecidableEq (D i)] [∀ i, Fintype (D i)] in
theorem pathStable (hr : Can x (fun i => h.shapeCode i (r i))) :
    Decides x (fun i => Interface.Stable (τ i) (r i).marks) := by
  have hm := (h.shape_iff.mp hr).2
  have ht := h.darts.ask (fun i d => d ∈ (r i).marks) hm Sigma.fst
    (fun u : Σ i, D i => τ u.1 u.2) h.darts.outer h.turn
  exact h.darts.all _ (ht.iff hm)

omit [∀ i, DecidableEq (D i)] [∀ i, Fintype (D i)] in
theorem pathLabels (hr : Can x (fun i => h.shapeCode i (r i))) :
    Decides h.darts.bind (fun u => v u.1 u.2 ∈ (r u.1).L) :=
  h.sites.memberOf Sigma.fst (a := fun u : Σ i, D i => v u.1 u.2)
    (S := fun u => (r u.1).L) (h.darts.lift (h.shape_iff.mp hr).1) h.site

omit [∀ i, DecidableEq (D i)] [∀ i, Fintype (D i)] in
theorem pathCross (hr : Can x (fun i => h.shapeCode i (r i))) :
    Decides x (fun i => (r i).marks ⊆ Interface.crossing (τ i) (fun d => v i d ∈ (r i).L)) := by
  have hl := h.pathLabels hr
  have ht := h.darts.ask (fun i d => v i d ∈ (r i).L) hl Sigma.fst
    (fun u : Σ i, D i => τ u.1 u.2) h.darts.outer h.turn
  have he := (h.shape_iff.mp hr).2.imp (hl.iff ht).neg
  exact (h.darts.all (fun i a => a ∈ (r i).marks → ¬ (v i a ∈ (r i).L ↔
    v i (τ i a) ∈ (r i).L)) he).congr (by
    intro i
    exact ⟨fun h _ hm he => h _ hm (Iff.of_eq he),fun h _ hm he => h hm (propext he)⟩)

variable [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

theorem pathCertified (hr : Can x (fun i => h.shapeCode i (r i)))
    (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hi : ∀ i, Function.Involutive (τ i)) (hs : ∀ i, Interface.Stable (τ i) (r i).marks)
    (hk : Can x (fun i => unary (k i))) :
    Decides x (fun i => Certified (σ i * τ i) (τ i) (fun d => v i d ∈ (r i).L)
      (r i).marks (B i) (k i)) := by
  have he := h.faces.memberOf Sigma.fst (S := fun u : Σ i, D i => B u.1)
    (a := fun u => face (σ u.1 * τ u.1) u.2) (h.darts.lift hb) h.faceOf
  exact Domain.pathsCertified (d := h.darts) (φ := fun i => σ i * τ i) (B := B)
    (L := fun i d => v i d ∈ (r i).L) (M := fun i => (r i).marks) h.next h.turn
    (h.pathLabels hr) (h.shape_iff.mp hr).2 he hi hs hk

end Planar.Stack.FilterAccess
end

-- Planar.SweepPathsGood
section
/-!
# A uniform program for the path test on raw shapes

Failure of symmetry is rejected before the restricted dual permutation
is needed. No regularity promises are made on input shapes.
-/

namespace Planar.Stack.FilterAccess
open Equiv Rotation Sweep Sweep.Paths
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {D V : X → Type}
    {σ τ : ∀ i, Perm (D i)} {v : ∀ i, D i → V i}
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (D i)]
    (h : FilterAccess x σ τ v)
    {r : ∀ i, Sweep.Filter.Shape (V i) (D i)} {B : ∀ i, Finset (Face (σ i * τ i))}
    {k : X → ℕ}
variable [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

theorem pathTest (hr : Can x (fun i => h.shapeCode i (r i)))
    (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hi : ∀ i, Function.Involutive (τ i)) (hk : Can x (fun i => unary (k i))) :
    Decides x (fun i => (r i).PathTest (σ i * τ i) (τ i) (v i) (B i) (k i)) := by
  let P := fun i => Interface.Stable (τ i) (r i).marks
  apply Decides.branch (h.pathStable hr)
  · let arg := fun i : {i // P i} => i.val
    let g := h.pull arg (Can.refl (fun i => x (arg i)))
    have hh := g.pathCertified (r := fun i => r (arg i)) (B := fun i => B (arg i))
      (hr.reindex arg) (hb.reindex arg) (fun i => hi (arg i))
      (fun i => i.property) (hk.reindex arg)
    exact (((h.pathCross hr).reindex arg).and hh).congr (fun i =>
      ⟨fun h => ⟨i.property,h⟩,fun h => h.2⟩)
  exact (Decides.const _ False).congr (fun i =>
    ⟨False.elim,fun h => i.property h.1⟩)

end Planar.Stack.FilterAccess
end

-- Planar.SweepPathsObserve
section
/-!
# Computing the observable shape from a source

Endpoint support is tested as an unordered pair. This works with the
original labeling of the charges and needs no search for a particular
occurrence of a duplicate ordinary edge.
-/

namespace Planar.Stack.FilterAccess
open Equiv Rotation Sweep Sweep.Paths
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {D V I : X → Type}
    {σ τ : ∀ i, Perm (D i)} {v : ∀ i, D i → V i}
    [∀ i, DecidableEq (V i)]
    (h : FilterAccess x σ τ v)
    {e : Domain x I} {d : ∀ i, I i → Finset (V i)}
    {s : ∀ i, Sweep.Filter.Source (V i) (I i)} {a : ∀ i, D i}

theorem observedAt (hd : Uniform x e.code (fun i j => h.sites.subsetCode i (d i j)))
    (hs : Can x (fun i => h.sites.sourceCode e i (s i)))
    (ha : Can x (fun i => h.darts.code i (a i))) :
    Decides x (fun i => a i ∈ ((s i).observed (d i) (τ i) (v i)).marks) := by
  obtain ⟨_,_,_,_,hb⟩ := (h.sites.source_iff e).mp hs
  have hm := ((h.sites.boundary_iff e).mp hb).2.1
  have hu := h.site.call id a (Can.refl x) ha
  have ht := h.turn.call id a (Can.refl x) ha
  have hv := h.site.call id (fun i => τ i (a i)) (Can.refl x) ht
  have he := h.sites.insert (a := fun i => v i (a i)) (S := fun i => {v i (τ i (a i))})
    hu (h.sites.singleton (a := fun i => v i (τ i (a i))) hv)
  let g := h.sites.pull Sigma.fst e.outer
  have he' := g.eqSet (S := fun u : Σ i, I i => d u.1 u.2)
    (T := fun u : Σ i, I i => {v u.1 (a u.1),v u.1 (τ u.1 (a u.1))}) hd (e.lift he)
  have hn : Decides e.bind (fun u => ((s u.1).boundary u.2).2 ≠ none) :=
    Can.decides hm (by intro u; cases ((s u.1).boundary u.2).2 <;> simp)
  exact e.ex (fun i j => d i j = {v i (a i),v i (τ i (a i))} ∧
    ((s i).boundary j).2 ≠ none) (he'.and hn)

theorem observed (hd : Uniform x e.code (fun i j => h.sites.subsetCode i (d i j)))
    (hs : Can x (fun i => h.sites.sourceCode e i (s i))) :
    Can x (fun i => h.shapeCode i ((s i).observed (d i) (τ i) (v i))) := by
  obtain ⟨hr,hj,_⟩ := (h.sites.source_iff e).mp hs
  apply h.shape_iff.mpr
  refine ⟨h.sites.union hr hj,?_⟩
  let g := h.pull Sigma.fst h.darts.outer
  exact g.observedAt (e := e.pull Sigma.fst h.darts.outer) (d := fun u => d u.1)
    (s := fun u => s u.1) (a := Sigma.snd) (hd.pull Sigma.fst h.darts.outer)
    (h.darts.lift hs) h.darts.var

end Planar.Stack.FilterAccess
end

-- Planar.SweepPathsWitness
section
/-!
# A bounded passing break set for every true source

Ordinary supports occur in the indexed demand list. A true source
therefore reproduces the actual marked shape. The extra breaks can
be chosen on active faces and add just two switches each.
-/

namespace Planar.Sweep.Local.Input
open Finset Demand Equiv Interface Planar.Sweep.Filter Paths
open scoped Classical

variable {V D ι : Type} [DecidableEq V] [Fintype D] [Fintype ι]
  {σ τ : Perm D} {v : D → V} {c : Colors V} {a : Filter.Source V ι}
  {m : Input ι V}

omit [Fintype D] in
theorem Valid.pairs (hm : m.Valid) (e : V × V) (he : e ∈ m.edges) :
    ∃ i, m.d i = {e.1,e.2} := by
  rw [hm.order] at he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact ⟨i,hm.ordinary.paired i hi⟩

theorem Valid.observed (hm : m.Valid) (h : RotationMap m.edges σ τ v)
    (ha : a.Fits c m.d) : a.observed m.d τ v = actual c τ v :=
  ha.observed h hm.pairs

theorem Valid.pathTest (hm : m.Valid) (h : RotationMap m.edges σ τ v)
    (ha : a.Fits c m.d) (hb : BreakBounds c σ h.inv v) :
    ∃ B, c.breaks (σ * τ) v ⊆ B ∧ B.card ≤ breakBudget + (switchBudget + omegaBudget) ∧
      (∑ q ∈ B, (c.switches (σ * τ) v q).card) ≤
        switchBudget + 2 * (switchBudget + omegaBudget) ∧
      (a.observed m.d τ v).PathTest (σ * τ) τ v B (3 * (switchBudget + omegaBudget)) := by
  have hs := actual_setup h hb
  obtain ⟨B,hB⟩ := Setup.open_faces hs
  refine ⟨B,hB.old,hB.card_le.trans (Nat.add_le_add_right hb.count _),
    hB.named_degree.trans (Nat.add_le_add_right hb.switches _),?_⟩
  rw [hm.observed h ha]
  exact Shape.pathTest_of_opened (s := hs) hB

end Planar.Sweep.Local.Input
end

-- Planar.SweepPathsSwitches
section
/-!
# Counting transitions at the guessed breaks

The sum over faces equals a single count on slots. This permits testing
the stronger transition bound even on a proposal whose break faces
contain unmarked switches.
-/

namespace Planar.Sweep.Paths
open Finset Equiv Interface
open scoped Classical

variable {D : Type} [Fintype D]

def switches (φ : Perm D) (L : D → Prop) : Set D := {d | ¬ (L d ↔ L (φ d))}

theorem switch_card (φ : Perm D) (L : D → Prop) (B : Finset (Face φ)) :
    (boundary φ (switches φ L) B).card = ∑ q ∈ B, (Interface.changes φ q L).card := by
  rw [card_eq_sum_card_fiberwise (s := boundary φ (switches φ L) B) (t := B)
    (f := face φ) (fun d hd => (mem_boundary.mp hd).2)]
  apply sum_congr rfl
  intro q hq
  apply congrArg Finset.card
  ext d
  rw [mem_filter,mem_boundary,mem_changes]
  change ((¬ (L d ↔ L (φ d))) ∧ face φ d ∈ B) ∧ face φ d = q ↔ face φ d = q ∧ _
  exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,h.1.symm ▸ hq⟩,h.1⟩⟩

end Planar.Sweep.Paths

namespace Planar.Stack.FilterAccess
open Equiv Rotation Sweep Sweep.Paths
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {D V : X → Type}
    {σ τ : ∀ i, Perm (D i)} {v : ∀ i, D i → V i}
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (D i)]
    (h : FilterAccess x σ τ v)
    {r : ∀ i, Sweep.Filter.Shape (V i) (D i)} {B : ∀ i, Finset (Face (σ i * τ i))}
    {k : X → ℕ}
variable [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

theorem pathBreaks (hb : Can x (fun i => h.faces.subsetCode i (B i))) :
    Decides h.darts.bind (fun u => face (σ u.1 * τ u.1) u.2 ∈ B u.1) :=
  h.faces.memberOf Sigma.fst (S := fun u : Σ i, D i => B u.1)
    (a := fun u => face (σ u.1 * τ u.1) u.2) (h.darts.lift hb) h.faceOf

theorem pathSwitches (hr : Can x (fun i => h.shapeCode i (r i)))
    (hb : Can x (fun i => h.faces.subsetCode i (B i))) :
    Can x (fun i => unary (∑ q ∈ B i, (Interface.changes (σ i * τ i) q
      (fun d => v i d ∈ (r i).L)).card)) := by
  let L := fun i d => v i d ∈ (r i).L
  let φ := fun i => σ i * τ i
  have hl := h.pathLabels hr
  have hn := h.darts.ask L hl Sigma.fst (fun u : Σ i, D i => φ u.1 u.2)
    h.darts.outer h.next
  have hm := Domain.pathsBoundary (d := h.darts) (φ := φ)
    (M := fun i => switches (φ i) (L i)) (hl.iff hn).neg (h.pathBreaks hb)
  exact (h.darts.card hm).congr (fun i => congrArg unary (switch_card (φ i) (L i) (B i)))

end Planar.Stack.FilterAccess
end

-- Planar.SweepPathsPlane
section
/-!
# Shape tests for local source data
-/

namespace Planar.Stack.FilterAccess
open Equiv Rotation Sweep Sweep.Paths
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {D V I : X → Type}
    {σ τ : ∀ i, Perm (D i)} {v : ∀ i, D i → V i}
    [∀ i, DecidableEq (V i)]
    (h : FilterAccess x σ τ v)
    {e : Domain x I} {d : ∀ i, I i → Finset (V i)}
    {s : ∀ i, Sweep.Filter.Source (V i) (I i)} {a : ∀ i, D i}
variable {m : ∀ i, Local.Input (I i) (V i)} (u : LocalAccess x m)

theorem observedSource (hsame : h.sites = u.sites)
    (hs : Can x (fun i => u.sites.sourceCode u.labels i (s i))) :
    Can x (fun i => h.shapeCode i ((s i).observed (m i).d (τ i) (v i))) := by
  apply h.observed (e := u.labels)
  · rw [hsame]
    exact u.support
  rw [hsame]
  exact hs

variable [∀ i, DecidableEq (D i)] [∀ i, Fintype (D i)] [∀ i, Fintype (V i)]
  {B : ∀ i, Finset (Face (σ i * τ i))} {k : X → ℕ}

theorem sourceTest (hsame : h.sites = u.sites)
    (hs : Can x (fun i => u.sites.sourceCode u.labels i (s i)))
    (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hi : ∀ i, Function.Involutive (τ i)) (hk : Can x (fun i => unary (k i))) :
    Decides x (fun i => ((s i).observed (m i).d (τ i) (v i)).PathTest
      (σ i * τ i) (τ i) (v i) (B i) (k i)) :=
  h.pathTest (h.observedSource u hsame hs) hb hi hk

end Planar.Stack.FilterAccess
end

-- Planar.MachineFilterTests
section
/-!
# Computing the component lists of the proposal screen

Each opened tie graph uses the sites of the first source. The same
enumeration serves both orientations of the comparison.
-/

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

open Sweep.Filter Sweep.Local Sweep.Words
variable {I : X → Type} [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {m : ∀ i, Input (I i) (V i)} (u : LocalAccess x m)
    {s : ∀ i, Source (V i) (I i)} {w : ∀ i, Boundary (I i) (V i)}
    {E : ∀ i, Finset (I i)} {z : ∀ i, Guess (I i)} {l : ∀ i, List (Finset (V i))}
variable {s' : ∀ i, Source (V i) (I i)} {L : ∀ i, List (Proposal (V i) (I i))}
    {fac : ∀ i, List (I i)} {n : X → ℕ}

set_option maxHeartbeats 600000 in
noncomputable def tests (i : X) : Tests (σ i * τ i) (V i) (I i) :=
  fun B S T => h.sites.regions i (ties (σ i) (τ i) (v i) B
    (S.shape (τ i) (v i) (m i).d) (T.shape (τ i) (v i) (m i).d) S.sites) S.sites

set_option maxHeartbeats 600000 in
theorem supplies (i : X) : Supplies (σ i) (τ i) (v i) (m i).d (h.tests (m := m) i) := by
  intro B S T C hc
  exact (h.sites.mem_regions ..).mpr hc

set_option maxHeartbeats 600000 in
theorem testList (hsame : h.sites = u.sites)
    (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hs : Can x (fun i => u.sites.sourceCode u.labels i (s i)))
    (ht : Can x (fun i => u.sites.sourceCode u.labels i (s' i))) :
    Can x (fun i => u.sites.orderCode i (h.tests (m := m) i (B i) (s i) (s' i))) := by
  obtain ⟨hl,hj,hs',_⟩ := (u.sites.source_iff u.labels).mp hs
  have hd : Can x (fun i => h.sites.subsetCode i (s i).sites) := by
    rw [hsame]
    exact u.sites.union (u.sites.union hl hj) hs'
  rw [← hsame]
  exact h.components hb (h.observedSource u hsame hs) (h.observedSource u hsame ht) hd

set_option maxHeartbeats 600000 in
theorem safe (hsame : h.sites = u.sites)
    (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hz : Can x (fun i => u.labels.guessCode i (z i)))
    (hs : Can x (fun i => u.sites.sourceCode u.labels i (s i)))
    (seed : ∀ i, V i)
    (hl : Can x (fun i => pack (u.sites.proposalCode u.labels i) (L i))) :
    Decides x (fun i => (m i).Passes (z i) (s i).boundary
      (skipped (σ i * τ i) (v i) (m i).d (B i)) (seed i) (L i)
      (fun T => h.tests (m := m) i (B i) T (s i))) := by
  have hw := ((u.sites.source_iff u.labels).mp hs).2.2.2.2
  apply u.slitPasses hz hw (h.skippedCan u hsame hb) seed hl
  apply Uniform.of_call
  intro Y y arg T hx ht
  exact (h.pull arg hx).testList (u.pull arg hx)
    (congrArg (fun d => Domain.pull d arg hx) hsame)
    (B := fun j => B (arg j)) (s := T) (s' := fun j => s (arg j))
    (hx.trans (hb.reindex arg)) ht (hx.trans (hs.reindex arg))

end Planar.Stack.FilterAccess
end

-- Planar.MachineFilterPass
section
/-!
# Comparing one proposal against the entire unfiltered list

The witness faces and the guess are held fixed in both directions of
the test, including all challenges issued by the proposed source.
-/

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

open Sweep.Filter Sweep.Local Sweep.Words
variable {I : X → Type} [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {m : ∀ i, Input (I i) (V i)} (u : LocalAccess x m)
    {s : ∀ i, Source (V i) (I i)} {w : ∀ i, Boundary (I i) (V i)}
    {E : ∀ i, Finset (I i)} {z : ∀ i, Guess (I i)} {l : ∀ i, List (Finset (V i))}
variable {s' : ∀ i, Source (V i) (I i)} {L : ∀ i, List (Proposal (V i) (I i))}
    {fac : ∀ i, List (I i)} {n : X → ℕ}

set_option maxHeartbeats 600000 in
abbrev Checks :=
  Uniform₂ x h.faces.subsetCode (u.sites.sourceCode u.labels)
    (fun i B S => [decide (SoundShape (σ i) (τ i) (v i) (m i).d B cutBudget S)])

set_option maxHeartbeats 600000 in
theorem challenges (hsame : h.sites = u.sites) (hc : h.Checks u)
    (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hz : Can x (fun i => u.labels.guessCode i (z i)))
    (hs : Can x (fun i => u.sites.sourceCode u.labels i (s i)))
    (ht : Can x (fun i => u.sites.sourceCode u.labels i (s' i)))
    (seed : ∀ i, V i) :
    Decides x (fun i => Challenges (σ i) (τ i) (v i) (m i) (seed i)
      (h.tests (m := m) i) (B i) (z i) (s i) (s' i)) := by
  have hh := (Uniform₂.call hc id B s' (Can.refl x) hb ht).decides
    (fun _ => decide_eq_true_iff)
  have hr := h.observedSource u hsame hs
  have hr' := h.observedSource u hsame ht
  have hw := ((u.sites.source_iff u.labels).mp ht).2.2.2.2
  have ha := ((u.sites.source_iff u.labels).mp hs).2.2.2.1
  have hm := u.slitRejects hz hw (h.skippedCan u hsame hb) seed ha (h.testList u hsame hb hs ht)
  have hk := h.fewClashes hb hr hr' (k := fun _ => clashBudget) (Can.const x _)
  exact hh.imp ((h.sameBreaks hb hr hr').imp (hm.neg.imp hk))

set_option maxHeartbeats 600000 in
theorem pass (hsame : h.sites = u.sites) (hc : h.Checks u)
    (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hz : Can x (fun i => u.labels.guessCode i (z i)))
    (hs : Can x (fun i => u.sites.sourceCode u.labels i (s i)))
    (seed : ∀ i, V i)
    (hl : Can x (fun i => pack (u.sites.proposalCode u.labels i) (L i))) :
    Decides x (fun i => Pass (σ i) (τ i) (v i) (m i) (seed i)
      (h.tests (m := m) i) (L i) (s i) (B i) (z i)) := by
  have hh := (Uniform₂.call hc id B s (Can.refl x) hb hs).decides
    (fun _ => decide_eq_true_iff)
  let f := u.sites.proposalCode u.labels
  let a := fun e : Entry L => e.arg
  have hx := Can.outer x f L
  have hp := Can.item x f L
  unfold f Domain.proposalCode prodCode at hp
  have ht := (h.pull a hx).challenges (u.pull a hx)
    (congrArg (fun d => Domain.pull d a hx) hsame) (Uniform₂.pull hc a hx)
    (B := fun e => B e.arg) (z := fun e => z e.arg) (s := fun e => s e.arg)
    (s' := fun e => e.val.1) (hb.inEntry f L) (hz.inEntry f L) (hs.inEntry f L)
    hp.fst (fun e => seed e.arg)
  have hr := Decides.forall_mem hl (fun i t => Challenges (σ i) (τ i) (v i)
    (m i) (seed i) (h.tests (m := m) i) (B i) (z i) (s i) t.1) ht
  apply (hh.and ((h.safe u hsame hb hz hs seed hl).and hr)).congr
  exact fun _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.check,h.safe,h.tests⟩⟩

end Planar.Stack.FilterAccess
end

-- Planar.PinTrial
section
/-!
# Inputs for a trial of the connected pin construction
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
    {a b : ∀ i, V i} {s : ∀ i, E i}
variable {D : X → Type} {d : Domain x D} {B : ∀ i, Arcs (E i) (D i)}
    {t : ∀ i, Trial (E i) (V i) (D i)} {p : ∀ i, Arcs.Pick (E i) (D i)}
    {h : X → ℕ} {u : ∀ i, D i}

noncomputable def trialCode (e : Domain x E) (v : Domain x V) (d : Domain x D)
    (i : X) (t : Trial (E i) (V i) (D i)) :=
  pair (e.code i t.start) (pair (unary t.shift) (pair (e.subsetCode i t.cross)
    (pair (d.subsetCode i t.roots) (pack (v.code i) t.marks))))

structure TrialAccess (e : Domain x E) (v : Domain x V) (d : Domain x D)
    (t : ∀ i, Trial (E i) (V i) (D i)) : Prop where
  start : Can x (fun i => e.code i (t i).start)
  shift : Can x (fun i => unary (t i).shift)
  cross : Can x (fun i => e.subsetCode i (t i).cross)
  roots : Can x (fun i => d.subsetCode i (t i).roots)
  marks : Can x (fun i => pack (v.code i) (t i).marks)

namespace TrialAccess
theorem of_code (hc : Can x (fun i => trialCode e v d i (t i))) :
    TrialAccess e v d t := by
  unfold trialCode at hc
  exact ⟨hc.fst,hc.snd.fst,hc.snd.snd.fst,hc.snd.snd.snd.fst,hc.snd.snd.snd.snd⟩

theorem code (c : TrialAccess e v d t) :
    Can x (fun i => trialCode e v d i (t i)) :=
  c.start.pair (c.shift.pair (c.cross.pair (c.roots.pair c.marks)))

theorem pull (c : TrialAccess e v d t) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    TrialAccess (e.pull arg hx) (v.pull arg hx) (d.pull arg hx) (fun j => t (arg j)) :=
  of_code (hx.trans (c.code.reindex arg))

end TrialAccess

structure TrialRun (e : Domain x E) (v : Domain x V) (d : Domain x D)
    (t : ∀ i, Trial (E i) (V i) (D i)) (B : ∀ i, Arcs (E i) (D i)) (h : X → ℕ) : Prop where
  data : TrialAccess e v d t
  radial : ArcAccess e d B
  height : Can x (fun i => unary (h i))
  pos : ∀ i, 0 < h i

namespace TrialRun
theorem pull (g : TrialRun e v d t B h) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    TrialRun (e.pull arg hx) (v.pull arg hx) (d.pull arg hx) (fun j => t (arg j))
      (fun j => B (arg j)) (fun j => h (arg j)) :=
  ⟨g.data.pull arg hx,g.radial.pull arg hx,hx.trans (g.height.reindex arg),fun j => g.pos (arg j)⟩

variable [∀ i, DecidableEq (E i)] [∀ i, Fintype (E i)]

theorem dist (g : TrialRun e v d t B h) (hu : Can x (fun i => d.code i (u i))) :
    Can x (fun i => unary ((t i).dist (B i) (u i))) :=
  g.radial.depth_code e.univSet (d.singleton (a := fun i => (B i).tail (t i).start)
    (g.radial.tail.call id _ (Can.refl _) g.data.start)) hu

theorem band (g : TrialRun e v d t B h) (hu : Can x (fun i => d.code i (u i))) :
    Can x (fun i => unary ((t i).band (B i) (h i) (u i))) :=
  ((g.dist hu).unary_add g.data.shift).unary_div g.height g.pos

end TrialRun
end Planar.Stack
end
