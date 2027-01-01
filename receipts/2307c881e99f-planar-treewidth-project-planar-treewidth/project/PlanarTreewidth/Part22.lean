import PlanarTreewidth.Part21

/-!
# Profiles of a comparison
-/

set_option linter.unusedSectionVars false

-- Planar.FilterAttached
section
/-!
# Every regular future sector reaches an endpoint root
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

def Attached (q : Face w.turn) :=
  q ∉ w.B → ∀ e, w.atFace e = q → w.grid.near e → w.paint.Rooted w.tips (trace e)

theorem entry_back (hd : d ∈ w.r.marks) (h : w.Attached (w.atFace (w.τ d))) :
    w.Attached (w.atFace d) := by
  intro hb e he hn
  have heq : w.grid.corner e = w.grid.corner (w.entry d) := by
    have hh : w.atFace e ∉ w.B := he.symm ▸ hb
    exact cut.single w.hc.left hh (Quotient.exact (he.trans (w.entry_face d).symm))
      (iff_of_true hn (w.entry_near hd))
  apply w.paint.rooted_of (w.paint.trace_trace heq)
  by_cases hb' : w.atFace (w.τ d) ∈ w.B
  · exact w.tips_at hd hb'
  exact w.paint.rooted_of (w.paint.trace_trace (w.entries_both hd hb hb'))
    (h hb' _ (w.entry_face _) (w.entry_near ((w.hc.left.stable _).mpr hd)))

theorem entry_const (d : D) : w.Attached (w.atFace (w.flip d)) = w.Attached (w.atFace d) := by
  by_cases hd : d ∈ w.r.marks
  · rw [flip,Interface.keep_eq _ _ hd]
    apply propext
    refine ⟨w.entry_back hd,fun h => w.entry_back ((w.hc.left.stable d).mpr hd) ?_⟩
    rw [w.hm.inv]
    exact h
  rw [flip,Interface.keep_ne _ _ hd]

abbrev Open := Paths.Hits w.turn w.hc.left.inv w.hc.left.stable w.B

theorem attached (h : w.Open) (hd : d ∈ w.r.marks) : w.Attached (w.atFace d) := by
  obtain ⟨x,hx,hb⟩ := h d hd
  have hh := conn_const (f := fun z => w.Attached (w.atFace z))
    (fun z => congrArg w.Attached (Shape.same_face w.turn z)) w.entry_const d x hx
  rw [hh]
  exact fun hn => (hn hb).elim

theorem tip_root (h : w.Open) (hd : w.P d) : w.paint.Rooted w.tips (trace d) := by
  obtain ⟨e,he,hq⟩ := hd.2.1
  change w.atFace e = w.atFace d at hq
  have hh := w.attached h he
  rw [hq] at hh
  exact hh hd.2.2 d rfl (cut.near hd)

end Scene
end Planar.Sweep.Filter
end

-- Planar.TreeLocalStageParts
section
/-!
# Partitions of a demand on the source
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand
variable {α : Type} [DecidableEq α] {a : Stage α} {E D X : Finset α}

lemma active_far (a : Stage α) : a.c.O ∩ a.A = a.S := by
  ext x
  rw [A,mem_inter,mem_union]
  exact ⟨fun h => h.2.resolve_left (disjoint_left.mp a.c.lo.symm h.1),
    fun h => ⟨a.S_far h,.inr h⟩⟩

lemma h_far (a : Stage α) : a.c.O ∩ a.H = a.S := by
  rw [H,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp a.c.po.symm,empty_union,
    active_far]

lemma active_near (a : Stage α) : a.c.U ∩ a.A = a.c.R := by
  ext x
  rw [mem_inter,Colors.U,mem_union]
  exact ⟨fun h => h.1.resolve_left (disjoint_left.mp a.pa.symm h.2),
    fun h => ⟨.inr h,mem_union_left _ (mem_union_left _ h)⟩⟩

lemma U_in (a : Stage α) : a.c.U ⊆ a.H := by
  intro x hx
  rcases mem_union.mp hx with hp | hr
  · exact mem_union_left _ hp
  · exact mem_union_right _ (mem_union_left _ (mem_union_left _ hr))

lemma H_of_A : a.A ⊆ a.H := subset_union_right

lemma near (hd : D ⊆ a.A) : (E ∩ a.c.U) ∩ D = (E ∩ a.c.R) ∩ D := by
  rw [← a.active_near,inter_assoc E,inter_assoc E,inter_assoc,
    inter_eq_right.mpr hd]

lemma far_part (hd : D ⊆ a.A) : (E ∩ a.c.O) ∩ D = (E ∩ a.S) ∩ D := by
  rw [← a.active_far,inter_assoc E,inter_assoc E,inter_assoc,inter_eq_right.mpr hd]

lemma part_union (hd : D ⊆ a.A) (hj : Disjoint E a.c.J) :
    E ∩ D = (E ∩ a.c.R) ∩ D ∪ (E ∩ a.S) ∩ D := by
  rw [← near hd,← far_part hd,← union_inter_distrib_right,← inter_union_distrib_left,
    inter_eq_left.mpr (a.c.noJ.mpr hj)]

lemma regular_j (ha : a.Changed E) (hh : ¬ a.c.tri E) : Disjoint E a.c.J :=
  not_not.mp fun hj => hh ⟨ha.1,hj,ha.2⟩

lemma changed_x (ha : a.Changed E) : a.AX E = E ∩ a.c.R :=
  by rw [AX,if_neg ha.2,if_neg ha.1]

lemma changed_y (ha : a.Changed E) : a.AY E = E ∩ a.S :=
  by rw [AY,if_neg ha.2,if_neg ha.1]

lemma near_not_all (ha : a.Changed E) : ¬ E ⊆ E ∩ a.c.R :=
  fun h => ha.2 (a.c.ro.mono_left (h.trans inter_subset_right))

lemma far_not_all (ha : a.Changed E) : ¬ E ⊆ E ∩ a.S :=
  fun h => ha.1 (a.c.uo.symm.mono_left ((h.trans inter_subset_right).trans a.S_far))

lemma rs (a : Stage α) : Disjoint a.c.R a.S := a.c.ro.mono_right a.S_far

lemma x_y (a : Stage α) (E : Finset α) : Disjoint (E ∩ a.c.R) (E ∩ a.S) :=
  (a.rs.mono_left inter_subset_right).mono_right inter_subset_right

variable [Fintype α]

lemma far_free (a : Stage α) : a.c.O ⊆ a.c.Pᶜ := fun _ h =>
  mem_compl.mpr (disjoint_left.mp a.c.po.symm h)

lemma active_free (a : Stage α) : a.A ⊆ a.c.Pᶜ := fun _ h =>
  mem_compl.mpr (disjoint_left.mp a.pa.symm h)

lemma near_free (a : Stage α) : a.c.U ∩ a.c.Pᶜ = a.c.R := by
  ext x
  rw [mem_inter,Colors.U,mem_union,mem_compl]
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,disjoint_left.mp a.c.pr.symm h⟩⟩

omit [Fintype α] in
lemma h_out (a : Stage α) (hf : a.full = false) : Disjoint a.c.O a.H :=
  disjoint_iff_inter_eq_empty.mpr (a.h_far.trans (a.held hf))

end Planar.Sweep.Local.Test.Stage
end

-- Planar.FilterSubsets
section
/-!
# Which sites can occur on the two parts of a regular demand
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable {E : Finset α}

lemma subX (a : Local.Test.Stage α) (E : Finset α) : a.AX E ⊆ E ∩ a.c.L := by
  unfold Local.Test.Stage.AX
  split
  · exact Subset.rfl
  split
  · exact empty_subset _
  exact inter_subset_inter Subset.rfl subset_union_left

lemma subY (a : Local.Test.Stage α) (E : Finset α) : a.AY E ⊆ E ∩ a.A := by
  unfold Local.Test.Stage.AY
  split
  · exact empty_subset _
  split
  · exact inter_subset_inter Subset.rfl (union_subset_union subset_union_right Subset.rfl)
  exact inter_subset_inter Subset.rfl subset_union_right

lemma farY (h : x ∈ a.AY E) : ¬ Disjoint E a.c.O := by
  intro hn
  simp [Local.Test.Stage.AY,hn] at h

lemma liveX (h : a.c.omega E) : a.AX E = E ∩ a.c.L := by
  by_cases ho : Disjoint E a.c.O
  · exact if_pos ho
  have hj := h.2.2.resolve_right ho
  rw [Local.Test.Stage.changed_x ⟨a.c.omega_U h,ho⟩,Colors.L,inter_union_distrib_left,
    disjoint_iff_inter_eq_empty.mp hj,union_empty]

lemma liveY (h : a.c.omega E) (ho : ¬ Disjoint E a.c.O) : a.AY E = E ∩ a.S :=
  Local.Test.Stage.changed_y ⟨a.c.omega_U h,ho⟩

lemma properX (ht : ¬ a.c.tri E) (hn : (a.AX E).Nonempty) (hp : ¬ E ⊆ a.AX E) :
    a.c.omega E := by
  obtain ⟨x,hx⟩ := hn
  have hL : ¬ Disjoint E a.c.L := not_disjoint_iff.mpr ⟨x,mem_inter.mp (subX a E hx)⟩
  by_cases ho : Disjoint E a.c.O
  · refine (a.c.omega_without_O ho).mpr ⟨fun h => hp ?_,hL⟩
    rw [Local.Test.Stage.AX,if_pos ho]
    exact fun y hy => mem_inter.mpr ⟨hy,(mem_union.mp (a.c.noO.mpr ho hy)).resolve_left
      (disjoint_left.mp h hy)⟩
  have hu : ¬ Disjoint E a.c.U := by
    intro hu
    simp [Local.Test.Stage.AX,ho,hu] at hx
  exact ⟨fun h => ho (disjoint_union_right.mp h).2,hL,.inl (Local.Test.Stage.regular_j ⟨hu,ho⟩ ht)⟩

lemma freeY (ht : ¬ a.c.tri E) (h : ¬ a.c.omega E) (ho : ¬ Disjoint E a.c.O) :
    a.AY E = E ∩ a.A := by
  by_cases hu : Disjoint E a.c.U
  · have hr : Disjoint E a.c.R := (disjoint_union_right.mp hu).2
    rw [Local.Test.Stage.AY,if_neg ho,if_pos hu,Local.Test.Stage.A,Colors.L,union_assoc,
      inter_union_distrib_left E a.c.R,disjoint_iff_inter_eq_empty.mp hr,empty_union]
  have hj := Local.Test.Stage.regular_j (a := a) ⟨hu,ho⟩ ht
  have hr := not_not.mp (mt (a.c.omega_out ho hj).mpr h)
  rw [Local.Test.Stage.changed_y ⟨hu,ho⟩,Local.Test.Stage.A,inter_union_distrib_left,
    disjoint_iff_inter_eq_empty.mp (show Disjoint E a.c.L from disjoint_union_right.mpr ⟨hr,hj⟩),
    empty_union]

lemma inactive (hc : ¬ a.Changed E) (ha : E ⊆ a.A) : ¬ a.c.omega E := by
  intro h
  have hp := a.pa.symm.mono_left ha
  exact hc ⟨a.c.omega_U h,fun ho => h.1 (disjoint_union_right.mpr ⟨hp,ho⟩)⟩

end Planar.Sweep.Filter
end

-- Planar.FilterClosed
section
/-!
# A set with no internal exit on a binary rim is a union of slots
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face φ)} {q : Face φ}

omit [Fintype D] in
lemma side_const {p : D → Prop} (hq : q = face φ d) (he : face φ e = q)
    (hc : ∀ a, face φ a = q → (p a ↔ p (φ a))) : p d ↔ p e := by
  subst q
  exact Iff.of_eq (orb_const_at p φ (fun x hx =>
    propext (hc x (Quotient.sound hx)).symm) (Quotient.exact he)).symm

lemma relative_side {p g : D → Prop}
    (hd : face φ d = q) (he : face φ e = q) (hp : p d ↔ p e)
    (hc : Interface.changes φ q g ⊆ Interface.changes φ q p)
    (hb : (Interface.changes φ q p).card ≤ 2) : g d ↔ g e := by
  rcases even_changes φ q g with ⟨n,hn⟩
  by_cases h : n = 0
  · have hh : Interface.changes φ q g = ∅ := card_eq_zero.mp (by omega)
    refine side_const hd.symm he ?_
    intro x hx
    by_contra ht
    have : x ∈ Interface.changes φ q g := Interface.mem_changes.mpr ⟨hx,ht⟩
    rw [hh] at this
    exact notMem_empty _ this
  have hh := eq_of_subset_of_card_le hc (by omega)
  have heq : ∀ a, face φ a = q → ((p a ↔ g a) ↔ (p (φ a) ↔ g (φ a))) := by
    intro a ha
    have hh' := Finset.ext_iff.mp hh a
    change Quotient.mk (orb φ) a = q at ha
    rw [Interface.mem_changes,Interface.mem_changes,ha] at hh'
    tauto
  have := side_const hd.symm he (p := fun a => p a ↔ g a) heq
  tauto

namespace Shape.coherent
variable (h : r.coherent φ τ v B k)
include h

theorem constant (hb : q ∉ B) (hd : face φ d = q) (he : face φ e = q)
    (ht : r.future φ v B d ↔ r.future φ v B e)
    (hg : ∀ a, face φ a = q → a ∉ r.marks → (v a ∈ X ↔ v (φ a) ∈ X)) :
    v d ∈ X ↔ v e ∈ X := by
  by_cases hl : r.live φ q
  · rw [r.future_iff hd hl hb,r.future_iff he hl hb] at ht
    refine relative_side (p := fun x => v x ∈ r.L) (g := fun x => v x ∈ X) hd he ht ?_
      (h.switches hl hb).le
    intro a ha
    obtain ⟨ha',hn⟩ := Interface.mem_changes.mp ha
    exact Interface.mem_changes.mpr ⟨ha',(h.on_live ha' hl hb).mp
      (by_contra (fun he => hn (hg a ha' he)))⟩
  exact side_const (p := fun a => v a ∈ X) hd.symm he
    (fun a ha => hg a ha (fun h => hl ⟨a,h,ha⟩))

end Shape.coherent

end Planar.Sweep.Filter
end

-- Planar.FilterSealed
section
/-!
# Identifying a complete slot by its exits
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face φ)} {q : Face φ}

def Sealed (r : Shape α D) (φ : Perm D) (v : D → α)
    (q : Face φ) (X : Finset α) :=
  ∀ d, face φ d = q → d ∉ r.marks → (v d ∈ X ↔ v (φ d) ∈ X)

namespace Shape.coherent
variable (h : r.coherent φ τ v B k) (hb : q ∉ B)
include h hb

theorem fills (hx : X ⊆ rim v q) (hs : Sealed r φ v q X)
    (hy : Y ⊆ rim v q) (hu : (r.slots φ v q).One Y)
    (hn : ¬ Disjoint Y X) : Y ⊆ X := by
  obtain ⟨x,hx',ha⟩ := not_disjoint_iff.mp hn
  obtain ⟨d,hd,rfl⟩ := mem_rim.mp (hx ha)
  intro y hy'
  obtain ⟨e,he,rfl⟩ := mem_rim.mp (hy hy')
  exact (h.constant hb hd he ((r.uniform hb hy).mp hu _ _ hd he hx' hy') hs).mp ha

theorem whole (hx : X ⊆ rim v q) (hs : Sealed r φ v q X)
    (ha : (r.slots φ v q).One X) (hn : X.Nonempty) (hp : ¬ rim v q ⊆ X) :
    (r.slots φ v q).Whole X := by
  obtain ⟨x,hx'⟩ := hn
  obtain ⟨d,hd,rfl⟩ := mem_rim.mp (hx hx')
  have hl : r.live φ q := by
    by_contra ht
    apply hp
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_rim.mp hy
    apply (h.constant hb hd he _ hs).mp hx'
    change face φ d = q at hd
    change face φ e = q at he
    simp [future,hd,he,ht]
  apply slots_whole hl hx (v d)
  intro y hy
  obtain ⟨e,he,rfl⟩ := mem_rim.mp hy
  have heq : (r.future φ v B d ↔ r.future φ v B e) ↔ (v d ∈ r.L ↔ v e ∈ r.L) := by
    rw [r.future_iff hd hl hb,r.future_iff he hl hb]
  exact ⟨fun h' => heq.mp ((r.uniform hb hx).mp ha _ _ hd he hx' h'),
    fun hh => (h.constant hb hd he (heq.mpr hh) hs).mp hx'⟩

end Shape.coherent

end Planar.Sweep.Filter
end

-- Planar.FilterParts
section
/-!
# Connectivity within a part and the internal-slot test
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {f : α → Bool} [Fintype α]

lemma Piece.step (h : Piece σ τ v B r t A C) (hm : RotationMap es σ τ v)
    (hr : d ∉ r.marks) (ht : d ∉ t.marks) (hx : v d ∈ A) (hy : v ((σ * τ) d) ∈ A) :
    v d ∈ C ↔ v ((σ * τ) d) ∈ C := by
  rw [hm.next] at hy ⊢
  refine ⟨fun ha => h.closed_edge (.edge hr ht) ha hy,?_⟩
  intro hb
  by_contra hn
  exact h.closed ⟨(v d,v (τ d)),mem_ties.mpr (.edge hr ht),.inr ⟨hb,mem_sdiff.mpr ⟨hx,hn⟩⟩⟩

namespace Piece
variable (h : Piece σ τ v B r t A C) (hm : RotationMap es σ τ v)
    (hc : Comparable (σ * τ) τ v B k r t) (hb : q ∉ B)
include h hm hc hb

theorem internal (hx : X ⊆ rim v q) (ha : X ⊆ A)
    (hr : (r.slots (σ * τ) v q).One X)
    (he : ∀ d, Paths.face (σ * τ) d = q → d ∉ t.marks →
      (v d ∈ X ∩ C → v ((σ * τ) d) ∈ X) ∧ (v ((σ * τ) d) ∈ X ∩ C → v d ∈ X)) :
    Sealed t (σ * τ) v q (X ∩ C) := by
  intro d hd ht
  have hh : Paths.face (σ * τ) ((σ * τ) d) = q := (Shape.same_face _ _).trans hd
  have hw (hd' : v d ∈ X) (hh' : v ((σ * τ) d) ∈ X) :
      v d ∈ C ↔ v ((σ * τ) d) ∈ C := by
    have hu := (r.uniform hb hx).mp hr _ _ hd hh hd' hh'
    have hm' : d ∉ r.marks :=
      fun h => ((hc.left.masked d (hd.symm ▸ hb)).mp h) hu
    exact h.step hm hm' ht (ha hd') (ha hh')
  obtain ⟨h₁,h₂⟩ := he d hd ht
  exact ⟨fun h => mem_inter.mpr ⟨h₁ h,(hw (mem_inter.mp h).1 (h₁ h)).mp (mem_inter.mp h).2⟩,
    fun h => mem_inter.mpr ⟨h₂ h,(hw (h₂ h) (mem_inter.mp h).1).mpr (mem_inter.mp h).2⟩⟩

theorem fills (hx : X ⊆ rim v q) (ha : X ⊆ A)
    (hr : (r.slots (σ * τ) v q).One X) (hs : Sealed r (σ * τ) v q X)
    (ht : (t.slots (σ * τ) v q).One X) (hn : ¬ Disjoint X C) : X ⊆ C := by
  have hh : Sealed r (σ * τ) v q (X ∩ C) := by
    intro d hd hd'
    have he := hs _ hd hd'
    have hh : Paths.face (σ * τ) ((σ * τ) d) = q := (Shape.same_face _ _).trans hd
    by_cases hz : v d ∈ X
    · have ht' := (t.uniform hb hx).mp ht _ _ hd hh hz (he.mp hz)
      have hd'' : d ∉ t.marks := fun h => ((hc.right.masked d (hd.symm ▸ hb)).mp h) ht'
      rw [mem_inter,mem_inter,he,h.step hm hd' hd'' (ha hz) (ha (he.mp hz))]
    rw [mem_inter,mem_inter,he]
    exact iff_of_false (fun h => hz (he.mpr h.1)) (fun h => hz (he.mpr h.1))
  have hy : ¬ Disjoint X (X ∩ C) := by
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
    exact not_disjoint_iff.mpr ⟨x,hx,mem_inter.mpr ⟨hx,hx'⟩⟩
  exact (hc.left.fills hb (inter_subset_left.trans hx) hh hx hr hy).trans inter_subset_right

end Piece

end Planar.Sweep.Filter
end

-- Planar.FilterPartition
section
/-!
# Identifying the boundary and terminal parts on a regular face
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {f : α → Bool}

variable {E : Finset α} {u : Local.Test.Status}

lemma slotX (h : r = actual a.c τ v) :
    (r.slots (σ * τ) v q).One (a.AX (rim v q)) := by
  subst r
  apply (slots_one ((subX a _).trans inter_subset_left)).mpr
  exact fun _ _ hx _ hy => iff_of_true (mem_inter.mp (subX a _ hx)).2
    (mem_inter.mp (subX a _ hy)).2

variable (hm : RotationMap es σ τ v) (ht : ¬ a.c.tri (rim v q))
include hm ht

lemma groundY (ho : ¬ Disjoint (rim v q) a.c.O) :
    grounds (actual a.c τ v) (σ * τ) v a.A q = a.AY (rim v q) := by
  rw [grounds,regular_mark hm ht]
  by_cases hw : a.c.omega (rim v q)
  · rw [if_pos hw,liveY hw ho]
    ext x
    change x ∈ (rim v q ∩ a.A) \ a.c.L ↔ _
    rw [mem_sdiff,mem_inter,mem_inter,Local.Test.Stage.A,mem_union]
    exact ⟨fun h => ⟨h.1.1,h.1.2.resolve_left h.2⟩,
      fun h => ⟨⟨h.1,.inr h.2⟩,disjoint_left.mp a.ls.symm h.2⟩⟩
  rw [if_neg hw,freeY ht hw ho]

lemma slotY :
    ((actual a.c τ v).slots (σ * τ) v q).One (a.AY (rim v q)) := by
  apply (slots_one ((subY a _).trans inter_subset_left)).mpr
  intro hl x hx y hy
  have ho := farY hx
  rw [liveY ((regular_mark hm ht).mp hl) ho] at hx hy
  exact iff_of_false (disjoint_left.mp a.ls.symm (mem_inter.mp hx).2)
    (disjoint_left.mp a.ls.symm (mem_inter.mp hy).2)

variable (hc : Comparable (σ * τ) τ v B k (actual a.c τ v) t) (hb : q ∉ B)
include hc hb

lemma sealedX : Sealed (actual a.c τ v) (σ * τ) v q (a.AX (rim v q)) := by
  intro d hd hn
  obtain ⟨hd',he'⟩ := rim_pair (v := v) hd
  by_cases hl : a.c.omega (rim v q)
  · rw [liveX hl,mem_inter,mem_inter,and_iff_right hd',and_iff_right he']
    exact not_not.mp (mt (hc.left.on_live hd ((regular_mark hm ht).mpr hl) hb).mpr hn)
  by_cases ht' : (a.AX (rim v q)).Nonempty
  · have hs : rim v q ⊆ a.AX (rim v q) := not_not.mp (mt (properX ht ht') hl)
    exact iff_of_true (hs hd') (hs he')
  simp [not_nonempty_iff_eq_empty.mp ht']

variable [Fintype α] (h : Piece σ τ v B (actual a.c τ v) t a.A C)
include h

theorem boundaryPart :
    (t.slots (σ * τ) v q).Part C (a.AX (rim v q)) := by
  have hx := (subX a (rim v q)).trans inter_subset_left
  have ha : a.AX (rim v q) ⊆ a.A :=
    ((subX a _).trans inter_subset_right).trans subset_union_left
  obtain ⟨f,hf⟩ := hc.labels hm
  exact ⟨h.slot hf hb hx (slotX rfl),
    h.fills hm hc hb hx ha (slotX rfl) (sealedX hm ht hc hb)⟩

theorem terminalPart :
    (t.slots (σ * τ) v q).Part C (a.AY (rim v q)) := by
  obtain ⟨f,hf⟩ := hc.labels hm
  refine ⟨h.slot hf hb ((subY a _).trans inter_subset_left) (slotY hm ht),?_⟩
  intro hu hn
  obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp hn
  rw [← groundY hm ht (farY hx)] at hu hn ⊢
  exact h.face ⟨hb,hu⟩ hn

end Planar.Sweep.Filter
end

-- Planar.FilterWhole
section
/-!
# Recognizing complete rival slots from the test component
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

variable (hm : RotationMap es σ τ v) (ht : ¬ a.c.tri (rim v q))
    (hc : Comparable (σ * τ) τ v B k (actual a.c τ v) t) (hb : q ∉ B)
    (h : Piece σ τ v B (actual a.c τ v) t a.A C)
include hm ht hc hb h

omit ht in
lemma wholePart (hx : X ⊆ rim v q) (ha : X ⊆ a.A)
    (hr : ((actual a.c τ v).slots (σ * τ) v q).One X)
    (hn : ¬ Disjoint X C) (hp : ¬ rim v q ⊆ X ∩ C)
    (he : ∀ d, face (σ * τ) d = q → d ∉ t.marks →
      (v d ∈ X ∩ C → v ((σ * τ) d) ∈ X) ∧ (v ((σ * τ) d) ∈ X ∩ C → v d ∈ X)) :
    (t.slots (σ * τ) v q).Whole (X ∩ C) := by
  obtain ⟨f,hf⟩ := hc.labels hm
  obtain ⟨x,hx',hy'⟩ := not_disjoint_iff.mp hn
  exact hc.right.whole hb (inter_subset_left.trans hx) (h.internal hm hc hb hx ha hr he)
    (h.slot hf hb hx hr) ⟨x,mem_inter.mpr ⟨hx',hy'⟩⟩ hp

lemma wholeActive (hch : ¬ a.Changed (rim v q)) (ha : rim v q ⊆ a.A)
    (hn : ¬ Disjoint (rim v q) C) (hp : ¬ rim v q ⊆ C) :
    (t.slots (σ * τ) v q).Whole (rim v q ∩ C) := by
  have hw := mt (regular_mark hm ht).mp (inactive hch ha)
  apply wholePart hm hc hb h Subset.rfl ha _ hn (fun h => hp (h.trans inter_subset_right))
  · intro d hd _
    exact ⟨fun _ => (rim_pair hd).2,fun _ => (rim_pair hd).1⟩
  exact (slots_one Subset.rfl).mpr (fun hl => (hw hl).elim)

lemma wholeTerminal (hu : ¬ (t.slots (σ * τ) v q).One (a.AY (rim v q)))
    (hn : ¬ Disjoint (a.AY (rim v q)) C)
    (he : ∀ d, face (σ * τ) d = q → d ∉ t.marks →
      (v d ∈ a.AY (rim v q) ∩ C → v ((σ * τ) d) ∈ a.AY (rim v q)) ∧
      (v ((σ * τ) d) ∈ a.AY (rim v q) ∩ C → v d ∈ a.AY (rim v q))) :
    (t.slots (σ * τ) v q).Whole (a.AY (rim v q) ∩ C) := by
  have hy := subY a (rim v q)
  refine wholePart hm hc hb h (hy.trans inter_subset_left) (hy.trans inter_subset_right)
    (slotY hm ht) hn ?_ he
  intro hh
  have he := inter_eq_left.mpr ((hy.trans inter_subset_left).trans
    (hh.trans inter_subset_right))
  exact hu (he ▸ (terminalPart hm ht hc hb h).unique)

open Words

lemma wholeBoundary (hn : ¬ Disjoint (a.AX (rim v q)) C) (hp : ¬ rim v q ⊆ a.AX (rim v q))
    (he : ∀ d, face (σ * τ) d = q → v d ∈ a.c.L → v d ∈ C →
      Covered (σ * τ) τ ((actual a.c τ v).future (σ * τ) v B) (t.future (σ * τ) v B) d) :
    (t.slots (σ * τ) v q).Whole (a.AX (rim v q) ∩ C) := by
  obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp hn
  have hl := properX ht ⟨x,hx⟩ hp
  have hh := subX a (rim v q)
  refine wholePart hm hc hb h (hh.trans inter_subset_left)
    ((hh.trans inter_subset_right).trans subset_union_left) (slotX rfl) hn
    (fun h => hp (h.trans inter_subset_left)) ?_
  intro d hd hnt
  have hd' := (Shape.same_face _ _).trans hd
  have heq := not_not.mp (mt (hc.right.masked d (hd.symm ▸ hb)).mpr hnt)
  rw [liveX hl]
  have aux {x y : D} (h₁ : face (σ * τ) x = q) (h₂ : face (σ * τ) y = q)
      (hs : t.future (σ * τ) v B x → t.future (σ * τ) v B y)
      (hm : v x ∈ (rim v q ∩ a.c.L) ∩ C) : v y ∈ rim v q ∩ a.c.L := by
    obtain ⟨hx,hy⟩ := mem_inter.mp hm
    have hh := he x h₁ (mem_inter.mp hx).2 hy
    exact mem_inter.mpr ⟨mem_rim.mpr ⟨y,h₂,rfl⟩,
      (hh.inside _ (Quotient.exact (h₂.trans h₁.symm)) (hs hh.1)).1⟩
  exact ⟨aux hd hd' heq.mp,aux hd' hd heq.mpr⟩

end Planar.Sweep.Filter
end

-- Planar.FilterPairs
section
/-!
# Two-point demands and their slots
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable {E L U : Finset α} {b : Prop}

lemma hit_pair (h : ¬ Disjoint {x,y} E) : x ∈ E ∨ y ∈ E := by
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp h
  rcases mem_insert.mp hz with rfl|hz
  · exact .inl hz'
  exact .inr ((mem_singleton.mp hz) ▸ hz')

lemma not_tri (c : Colors α) (x y : α) : ¬ c.tri {x,y} := by
  rintro ⟨hu,hj,ho⟩
  have h (x : α) (hx : x ∈ c.U) :=
    And.intro (disjoint_left.mp c.uj hx) (disjoint_left.mp c.uo hx)
  rcases hit_pair hu with hx|hy
  · exact disjoint_left.mp c.jo ((hit_pair hj).resolve_left (h _ hx).1)
      ((hit_pair ho).resolve_left (h _ hx).2)
  exact disjoint_left.mp c.jo ((hit_pair hj).resolve_right (h _ hy).1)
    ((hit_pair ho).resolve_right (h _ hy).2)

lemma pair_step (h : E ⊆ {x,y}) (he : x ∈ E → y ∈ E → (x ∈ L ↔ y ∈ L)) :
    ∀ z ∈ E, ∀ w ∈ E, z ∈ L ↔ w ∈ L := by
  intro z hz w hw
  have hz' : z = x ∨ z = y := by simpa using h hz
  have hw' : w = x ∨ w = y := by simpa using h hw
  rcases hz' with rfl|rfl <;> rcases hw' with rfl|rfl
  · rfl
  · exact he hz hw
  · exact (he hw hz).symm
  · rfl

lemma pair_one (h : E ⊆ {x,y}) (he : b → x ∈ E → y ∈ E → False) :
    (splitSlots {x,y} L b).One E :=
  (slots_one h).mpr fun hb => pair_step h fun hx hy => (he hb hx hy).elim

lemma pair_ne (h : E ⊆ {x,y}) (he : ¬ (splitSlots {x,y} L b).One E) :
    b ∧ x ∈ E ∧ y ∈ E := by
  by_contra hn
  exact he (pair_one h fun hb hx hy => hn ⟨hb,hx,hy⟩)

lemma pair_whole (h : E ⊆ {x,y}) (hn : E.Nonempty) (hp : ¬ ({x,y} : Finset α) ⊆ E)
    (hb : b) (he : ¬ (x ∈ L ↔ y ∈ L)) : (splitSlots {x,y} L b).Whole E := by
  have hh : ∀ z ∈ E, ∀ w ∈ ({x,y} : Finset α), w ∈ E ↔ (z ∈ L ↔ w ∈ L) := by
    intro z hz w hw
    have hz' : z = x ∨ z = y := by simpa using h hz
    have hw' : w = x ∨ w = y := by simpa using hw
    rcases hz' with rfl|rfl <;> rcases hw' with rfl|rfl
    · simp [hz]
    · exact iff_of_false (fun hw => hp (insert_subset hz (singleton_subset_iff.mpr hw))) he
    · exact iff_of_false (fun hw => hp (insert_subset hw (singleton_subset_iff.mpr hz))) (fun h => he h.symm)
    · simp [hz]
  obtain ⟨z,hz⟩ := hn
  exact slots_whole hb h z (hh z hz)

lemma bad_pair (h : E ⊆ {x,y}) (hn : ¬ Disjoint E C)
    (hp : ¬ E ⊆ C) : x ∈ E ∧ y ∈ E := by
  obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp hn
  obtain ⟨w,hw,hw'⟩ := not_subset.mp hp
  have h₁ : u = x ∨ u = y := by simpa using h hu
  have h₂ : w = x ∨ w = y := by simpa using h hw
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> first | exact ⟨hu,hw⟩ | exact ⟨hw,hu⟩ | contradiction

end Planar.Sweep.Filter
end

-- Planar.FilterSide
section
/-!
# Which contacts are needed for the stage comparison
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {f : α → Bool}

variable {E : Finset α} {u : Local.Test.Status}

open Words

def Touch (τ : Perm D) (v : D → α) (x y : α) := ∃ d, v d = x ∧ v (τ d) = y

lemma touch_symm (hi : Function.Involutive τ) (h : Touch τ v x y) : Touch τ v y x := by
  obtain ⟨d,rfl,rfl⟩ := h
  exact ⟨τ d,rfl,congrArg v (hi d)⟩

lemma pair_touch (hi : Function.Involutive τ) (he : E = {v d,v (τ d)})
    (hx : x ∈ E) (hy : y ∈ E) (hne : x ≠ y) : Touch τ v x y := by
  subst E
  have hh : Touch τ v (v d) (v (τ d)) := ⟨d,rfl,rfl⟩
  have hx' : x = v d ∨ x = v (τ d) := by simpa using hx
  have hy' : y = v d ∨ y = v (τ d) := by simpa using hy
  rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl
  · exact (hne rfl).elim
  · exact hh
  · exact touch_symm hi hh
  exact (hne rfl).elim

lemma terminalY (hx : x ∈ a.AY E) : x ∈ a.c.J ∪ a.S := by
  have ho := farY hx
  rw [Local.Test.Stage.AY,if_neg ho] at hx
  split at hx
  · exact (mem_inter.mp hx).2
  exact mem_union_right _ (mem_inter.mp hx).2

lemma changedY (hx : x ∈ a.AY E) (hc : a.Changed E) : x ∈ a.S := by
  rw [Local.Test.Stage.changed_y hc] at hx
  exact (mem_inter.mp hx).2

lemma outsideY (ht : ¬ a.c.tri E) (hx : x ∈ a.AY E) (hy : y ∈ E)
    (hn : y ∉ a.AY E) : y ∈ a.B ∨ y ∈ a.F ∨ a.Changed E ∧ y ∈ a.c.U := by
  apply or_iff_not_imp_left.mpr
  intro hb
  apply or_iff_not_imp_left.mpr
  intro hf
  have ho := farY hx
  rcases (a.c.sides y) with hp|hl|ho'
  · exact ⟨⟨not_disjoint_iff.mpr ⟨y,hy,mem_union_left _ hp⟩,ho⟩,mem_union_left _ hp⟩
  · by_cases hu : Disjoint E a.c.U
    · have hj := (mem_union.mp hl).resolve_left (disjoint_left.mp (disjoint_union_right.mp hu).2 hy)
      rw [Local.Test.Stage.AY,if_neg ho,if_pos hu] at hn
      exact (hn (mem_inter.mpr ⟨hy,mem_union_left _ hj⟩)).elim
    have hj := Local.Test.Stage.regular_j (a := a) ⟨hu,ho⟩ ht
    exact ⟨⟨hu,ho⟩,mem_union_right _ ((mem_union.mp hl).resolve_right (disjoint_left.mp hj hy))⟩
  rw [a.far] at ho'
  have hs := (mem_union.mp ((mem_union.mp ho').resolve_right hf)).resolve_right hb
  rw [Local.Test.Stage.AY,if_neg ho] at hn
  split at hn
  · exact (hn (mem_inter.mpr ⟨hy,mem_union_right _ hs⟩)).elim
  exact (hn (mem_inter.mpr ⟨hy,hs⟩)).elim

end Planar.Sweep.Filter
end

-- Planar.FilterAdjacent
section
/-!
# Two sites of one test component on an ordinary edge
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

variable (hm : RotationMap es σ τ v) (hc : Comparable (σ * τ) τ v B k r t)
    (h : Piece σ τ v B r t A C)
include hm hc h

lemma joined (hd : d ∉ r.marks) (hx : v d ∈ C) (hy : v (τ d) ∈ C) : d ∉ t.marks := by
  by_cases hb : face (σ * τ) d ∈ B
  · intro hn
    have hh := t.mem_exceptional.mpr ⟨hn,hb⟩
    rw [← hc.breaks] at hh
    exact hd (r.mem_exceptional.mp hh).1
  obtain ⟨f,hf⟩ := hc.labels hm
  have he := not_not.mp (mt (hc.left.masked d hb).mpr hd)
  have hy' : v ((σ * τ) d) ∈ C := by rw [hm.next]; exact hy
  exact fun ht => ((hc.right.masked d hb).mp ht)
    (h.one hf hx hy' ((orb _).symm (orb_apply _ _)) he)

omit hc in
lemma adjacent_fill (hd : d ∉ r.marks) (ht : d ∉ t.marks)
    (ha : ({v d,v (τ d)} : Finset α) ⊆ A)
    (hh : ¬ Disjoint {v d,v (τ d)} C) : ({v d,v (τ d)} : Finset α) ⊆ C := by
  have ha' := ha (mem_insert_of_mem (mem_singleton_self _))
  have he := h.step hm hd ht (ha (mem_insert_self ..)) (by rw [hm.next]; exact ha')
  rw [hm.next] at he
  rcases hit_pair hh with hx|hy
  · exact insert_subset hx (singleton_subset_iff.mpr (he.mp hx))
  exact insert_subset (he.mpr hy) (singleton_subset_iff.mpr hy)

lemma adjacent_part (hs : X ⊆ {v d,v (τ d)}) (ha : X ⊆ A)
    (hu : v d ∈ X → v (τ d) ∈ X → d ∉ r.marks) :
    (t.edgeSlots τ v d).Part C X := by
  constructor
  · apply pair_one (inter_subset_left.trans hs)
    intro ht hx hy
    exact joined hm hc h (hu (mem_inter.mp hx).1 (mem_inter.mp hy).1)
      (mem_inter.mp hx).2 (mem_inter.mp hy).2 ht
  intro ho hn
  by_contra hp
  obtain ⟨hx,hy⟩ := bad_pair hs hn hp
  have he := Subset.antisymm hs (insert_subset hx (singleton_subset_iff.mpr hy))
  have ht : d ∉ t.marks := fun ht =>
    hc.right.changes_side ht ((slots_one hs).mp ho ht _ hx _ hy)
  rw [he] at hn ha
  exact hp (hs.trans (adjacent_fill hm h (hu hx hy) ht ha hn))

end Planar.Sweep.Filter
end

-- Planar.FilterAdjacentWhole
section
/-!
# Complete slots and boundary contacts on two-site demands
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

lemma adjacent_active (he : E = {v d,v (τ d)})
    (hch : ¬ a.Changed E) (ha : E ⊆ a.A) (hn : ¬ Disjoint E C) (hp : ¬ E ⊆ C) :
    (t.edgeSlots τ v d).Whole (E ∩ C) := by
  subst E
  have ht := not_not.mp (mt (adjacent_fill hm h (d := d) (inactive hch ha) · ha hn) hp)
  exact pair_whole inter_subset_left (not_disjoint_iff_nonempty_inter.mp hn)
    (fun h => hp (h.trans inter_subset_right)) ht (hc.right.changes_side ht)

lemma adjacent_boundary (he : E = {v d,v (τ d)}) : (t.edgeSlots τ v d).Part C (a.AX E) := by
  subst E
  have hh := subX a {v d,v (τ d)}
  exact adjacent_part hm hc h (hh.trans inter_subset_left)
    ((hh.trans inter_subset_right).trans subset_union_left) (fun hx hy hd =>
    hc.left.changes_side hd (iff_of_true (mem_inter.mp (hh hx)).2 (mem_inter.mp (hh hy)).2))

lemma adjacent_terminal (he : E = {v d,v (τ d)}) : (t.edgeSlots τ v d).Part C (a.AY E) := by
  subst E
  have hh := subY a {v d,v (τ d)}
  apply adjacent_part hm hc h (hh.trans inter_subset_left) (hh.trans inter_subset_right)
  intro hx hy hd
  have he := liveY (a := a) (E := {v d,v (τ d)}) hd (farY hx)
  rw [he] at hx hy
  exact hc.left.changes_side hd (iff_of_false (disjoint_left.mp a.ls.symm (mem_inter.mp hx).2)
    (disjoint_left.mp a.ls.symm (mem_inter.mp hy).2))

lemma adjacent_internal (he : E = {v d,v (τ d)}) (hu : ¬ (t.edgeSlots τ v d).One (a.AY E))
    (hn : ¬ Disjoint (a.AY E) C) : (t.edgeSlots τ v d).Whole (a.AY E ∩ C) := by
  subst E
  have hs := (subY a {v d,v (τ d)}).trans inter_subset_left
  have ht := (pair_ne hs hu).1
  apply pair_whole (inter_subset_left.trans hs) (not_disjoint_iff_nonempty_inter.mp hn)
    _ ht (hc.right.changes_side ht)
  intro hh
  have he := inter_eq_left.mpr (hs.trans (hh.trans inter_subset_right))
  exact hu (he ▸ (adjacent_terminal hm hc h (d := d) rfl).unique)

open Words

omit hm h [Fintype α] in
lemma covered_change (hd : d ∈ (actual a.c τ v).marks)
    (he : Covered (σ * τ) τ ((actual a.c τ v).future (σ * τ) v B)
      (t.future (σ * τ) v B) d) : d ∈ t.marks := by
  have hb := he.outer.2.2
  apply (hc.right.masked d hb).mpr
  intro hh
  exact ((hc.left.masked d hb).mp hd)
    (iff_of_true he.outer (he.inside _ (orb_apply ..) (hh.mp he.1)))

omit h hm [Fintype α] in
lemma adjacent_accounted (he : E = {v d,v (τ d)}) (hn : ¬ Disjoint (a.AX E) C)
    (hp : ¬ E ⊆ a.AX E)
    (ha : ∀ x ∈ (actual a.c τ v).marks, v x ∈ a.c.L → v x ∈ C →
      Covered (σ * τ) τ ((actual a.c τ v).future (σ * τ) v B)
        (t.future (σ * τ) v B) x) :
    (t.edgeSlots τ v d).Whole (a.AX E ∩ C) := by
  subst E
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
  have hh := properX (not_tri a.c _ _) ⟨x,hx⟩ hp
  obtain ⟨hs,hl⟩ := mem_inter.mp (subX a _ hx)
  have ht : d ∈ t.marks := by
    rcases mem_insert.mp hs with rfl|hs
    · exact covered_change hc hh (ha d hh hl hx')
    have hd' := (hc.left.stable d).mpr hh
    rw [mem_singleton.mp hs] at hl hx'
    exact (hc.right.stable d).mp (covered_change hc hd' (ha (τ d) hd' hl hx'))
  exact pair_whole (inter_subset_left.trans ((subX a _).trans inter_subset_left))
    ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩ (fun h => hp (h.trans inter_subset_left))
    ht (hc.right.changes_side ht)

end Planar.Sweep.Filter
end

-- Planar.FilterContacts
section
/-!
# Geometric certificates for the ordinary and exceptional demands
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {f : α → Bool}

variable {E : Finset α} {u : Local.Test.Status}

open Words

structure Contacts (σ τ : Perm D) (v : D → α) (B : Finset (Face (σ * τ)))
    (a : Local.Test.Stage α) (t : Shape α D) (C : Finset α) (u : Local.Test.Status) : Prop where
  paid : ∀ d, v d ∈ C → v d ∈ a.c.L →
    (face (σ * τ) d ∈ B ∨ (actual a.c τ v).live (σ * τ) (face (σ * τ) d)) →
    u.clean → Covered (σ * τ) τ ((actual a.c τ v).future (σ * τ) v B) (t.future (σ * τ) v B) d
  old : ∀ d, v d ∈ C → v d ∈ a.S → face (σ * τ) d ∈ B → u.one
  zero : ∀ {x y}, Touch τ v x y → x ∈ C → x ∈ a.c.J ∪ a.S → y ∈ a.B → u.zero
  one : ∀ {x y}, Touch τ v x y → x ∈ C → x ∈ a.c.J ∪ a.S → y ∈ a.F → u.one
  front : ∀ {x y}, Touch τ v x y → x ∈ C → x ∈ a.S → y ∈ a.c.U → u.one
  face_zero : ∀ q ∉ B, ¬ a.c.tri (rim v q) → (t.slots (σ * τ) v q).One (a.AY (rim v q)) →
    ¬ Disjoint (a.AY (rim v q)) C → ¬ Disjoint (rim v q) a.B → u.zero
  face_one : ∀ q ∉ B, ¬ a.c.tri (rim v q) → (t.slots (σ * τ) v q).One (a.AY (rim v q)) →
    ¬ Disjoint (a.AY (rim v q)) C → ¬ Disjoint (rim v q) a.F ∨ a.Changed (rim v q) → u.one

variable (g : Contacts σ τ v B a t C u)
include g

theorem Contacts.at_break (hb : q ∈ B) (hh : a.c.tri (rim v q) ∨ a.c.omega (rim v q))
    (ha : C ⊆ a.A) : a.Break C (rim v q) u := by
  have hc (hu : u.clean) : Disjoint (rim v q ∩ a.c.L) C := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨hr,hl⟩ := mem_inter.mp hx
    obtain ⟨d,hd,rfl⟩ := mem_rim.mp hr
    change face (σ * τ) d = q at hd
    exact (g.paid d hx' hl (.inl (hd.symm ▸ hb)) hu).outer.2.2 (hd.symm ▸ hb)
  have he (hn : ¬ Disjoint (rim v q ∩ a.S) C) : u.one := by
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
    obtain ⟨hr,hs⟩ := mem_inter.mp hx
    obtain ⟨d,hd,rfl⟩ := mem_rim.mp hr
    change face (σ * τ) d = q at hd
    exact g.old d hx' hs (hd.symm ▸ hb)
  rcases hh with ht|hw
  · have hs (hu : u.clean) (hn : ¬ Disjoint (rim v q) C) : ¬ Disjoint (rim v q ∩ a.S) C := by
      obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
      have hy := (mem_union.mp (ha hx')).resolve_left
        (fun h => disjoint_left.mp (hc hu) (mem_inter.mpr ⟨hx,h⟩) hx')
      exact not_disjoint_iff.mpr ⟨x,mem_inter.mpr ⟨hx,hy⟩,hx'⟩
    have hh (hu : u.clean) (hn : ¬ Disjoint (rim v q) C) (hf : a.full = false) : False := by
      have hx := hs hu hn
      simp [a.held hf] at hx
    exact .tricolor ht (fun hu hn _ => he (hs hu hn)) (fun hu hn hf _ => (hh hu hn hf).elim)
      (fun hu hn hf _ => (hh hu hn hf).elim)
  exact .binary hw he hc

theorem Contacts.no_exit (ht : ¬ a.c.tri E) (hd : Touch τ v x y)
    (hx : x ∈ a.AY E ∩ C) (hy : y ∈ E)
    (hz : Disjoint E a.B ∨ ¬ u.zero)
    (ho : (Disjoint E a.F ∧ ¬ a.Changed E) ∨ ¬ u.one) : y ∈ a.AY E := by
  by_contra hn
  obtain ⟨hx',hc⟩ := mem_inter.mp hx
  rcases outsideY ht hx' hy hn with hb|hf|⟨hc',hu⟩
  · exact (hz.resolve_left (fun h => disjoint_left.mp h hy hb)) (g.zero hd hc (terminalY hx') hb)
  · exact (ho.resolve_left (fun h => disjoint_left.mp h.1 hy hf)) (g.one hd hc (terminalY hx') hf)
  exact (ho.resolve_left (fun h => h.2 hc')) (g.front hd hc (changedY hx' hc') hu)

end Planar.Sweep.Filter
end

-- Planar.FilterBases
section
/-!
# Roots and contacts for a component of the test graph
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

noncomputable def dark := w.breaks ∪ w.tips ∪ w.uppers ∪ w.centers w.es w.a.B

theorem dark_count : w.dark.card ≤
    (∑ q ∈ w.B, (w.a.c.switches w.turn w.v q).card) + w.B.card + w.k +
    (w.k + (components w.es w.high).card) + (components w.es w.a.B).card := by
  have hh : w.uppers.card ≤ w.k + (components w.es w.high).card :=
    (card_union_le ..).trans (Nat.add_le_add w.hub_count (w.centers_count ..))
  have ht := (card_union_le w.breaks w.tips).trans (Nat.add_le_add w.break_count w.tips_count)
  have hu := (card_union_le (w.breaks ∪ w.tips) w.uppers).trans (Nat.add_le_add ht hh)
  exact (card_union_le ..).trans (Nat.add_le_add hu (w.centers_count ..))

theorem dark_hubs : w.hubs ⊆ w.dark :=
  subset_union_left.trans (subset_union_right.trans subset_union_left)

theorem dark_zero (hx : w.v d ∈ w.a.B) : w.paint.Rooted w.dark (root d) :=
  w.paint.rooted_mono (w.zero_root hx) subset_union_right

theorem dark_one (hx : w.High (w.v d)) : w.paint.Rooted w.dark (root d) :=
  w.paint.rooted_mono (w.one_root hx) (subset_union_right.trans subset_union_left)

theorem dark_break (hb : w.atFace d ∈ w.B) : w.paint.Rooted w.dark (trace d) :=
  w.paint.rooted_mono (w.break_root hb) (subset_union_left.trans
    (subset_union_left.trans subset_union_left))

theorem dark_near (h : w.Open) (hn : w.grid.near d) : w.paint.Rooted w.dark (trace d) := by
  by_cases hb : w.atFace d ∈ w.B
  · exact w.dark_break hb
  exact w.paint.rooted_mono (w.tip_root h ((cut.regular hb).mp hn))
    (subset_union_right.trans (subset_union_left.trans subset_union_left))

noncomputable abbrev blocks := components w.edges w.a.A

abbrev TestBlock := ↥w.blocks

noncomputable def start (j : w.TestBlock) := w.home (mem_components.mp j.property).nonempty.choose

noncomputable def whites : Finset (Strip.End D) := univ.image w.start

theorem part (j : w.TestBlock) : w.Block j.val := mem_components.mp j.property

theorem start_mem (j : w.TestBlock) : w.start j ∈ w.whites := mem_image_of_mem _ (mem_univ _)

theorem at_start (j : w.TestBlock) (hd : w.v d ∈ j.val) :
    w.paint.Together (root d) (w.start j) :=
  (w.at_home d).trans (w.linked (w.part j) hd (w.part j).nonempty.choose_spec)

theorem white_root (hd : w.v d ∈ w.a.A) : w.paint.Rooted w.whites (root d) := by
  obtain ⟨C,hC,hx⟩ := Component.covers w.edges hd
  let j : w.TestBlock := ⟨C,mem_components.mpr hC⟩
  exact ⟨_,w.start_mem j,w.at_start j hx⟩

abbrev reaches (j : w.TestBlock) :=
  w.paint.Meets Dye.black w.dark w.whites w.P w.Q (w.start j)

def status (j : w.TestBlock) : Local.Test.Status :=
  ⟨w.reaches j (.terminal false),w.reaches j (.terminal true),¬ w.reaches j .outline⟩

end Scene
end Planar.Sweep.Filter
end

-- Planar.TreeLocalAligned
section
/-!
# Consequences of choosing the first slot negatively
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Full
variable {α : Type} [DecidableEq α] {s : Slots α} {E D M N W X Y : Finset α}
    {a : Atom α} {p : List (Step α)} {t : Bool}

inductive Aligned (E : Finset α) : Slots α → Atom α → Prop
  | plain : Aligned E none (.mixed E)
  | marked {M N : Finset α} {s : Slots α} : Disjoint M N → M ∪ N = E →
      (s = some (M,N) ∨ s = some (N,M)) → Aligned E s (.slots M N)

lemma aligned (h : s.Valid E) (t : Bool) : Aligned E s (slitAtom E false s t) := by
  cases s with
  | none => exact .plain
  | some z =>
    obtain ⟨hd,he,_⟩ := h z.1 z.2 rfl
    cases t
    · exact .marked hd.symm ((union_comm ..).trans he) (.inr rfl)
    · exact .marked hd he (.inl rfl)

def Chooses (a : Atom α) (W : Finset α) :=
  ∀ M N, a = .slots M N → ¬ Disjoint W N

lemma First.chooses (h : First E D s false t p) (hd : ¬ Disjoint E D)
    (hp : ∀ e ∈ p, e.2 ⊆ D) (hs : s.Valid E) :
    Chooses (slitAtom E false s t) (E ∩ D) := by
  intro M N he
  obtain ⟨e,hm,_,hn⟩ := h M N rfl he hd
  have ha := aligned hs t
  rw [he] at ha
  cases ha with
  | marked _ hu _ =>
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hn
    have hu' : x ∈ E := hu ▸ mem_union_right _ hx
    exact not_disjoint_iff.mpr ⟨x,mem_inter.mpr ⟨hu',hp e hm hy⟩,hx⟩

lemma Aligned.hits (h : Aligned E s a) {M N : Finset α} (ha : a = .slots M N) :
    N ⊆ E := by
  subst a
  cases h with
  | marked _ hu _ => exact hu ▸ subset_union_right

lemma First.ordered (h : First E D s false t p) (hd : ¬ Disjoint W D)
    (hp : ∀ e ∈ p, e.2 ⊆ D) (hs : s.Valid E) (hw : W ⊆ E)
    (ho : Ordered p (W ∩ D) (E \ W)) :
    Chooses (slitAtom E false s t) (W ∩ D) := by
  intro M N he
  obtain ⟨e,hm,hu,hn⟩ := h M N rfl he (fun h => hd (h.mono_left hw))
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hn
  have hx' := (aligned hs t).hits he hx
  have hxw : x ∈ W := by
    by_contra ht
    have hc := ho e hm (not_disjoint_iff.mpr ⟨x,mem_sdiff.mpr ⟨hx',ht⟩,hy⟩)
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hd
    exact disjoint_left.mp hu (hw hy) (hc (mem_inter.mpr ⟨hy,hy'⟩))
  exact not_disjoint_iff.mpr ⟨x,mem_inter.mpr ⟨hxw,hp e hm hy⟩,hx⟩

lemma Aligned.whole (h : Aligned E s a) (hc : Chooses a W)
    (hw : s.Whole W) :
    ∃ M, a = .slots M W ∧ Disjoint M W ∧ M ∪ W = E := by
  obtain ⟨A,B,he,hk⟩ := hw
  cases h with
  | plain => contradiction
  | @marked M N s hd hu hs =>
    have hne : W ≠ M := by
      intro hh
      subst W
      exact hc _ _ rfl hd
    have hh : W = N := by
      subst s
      rcases hs with h | h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      · exact hk.resolve_left hne
      · exact hk.resolve_right hne
    subst W
    exact ⟨M,rfl,hd,hu⟩

lemma Aligned.inside (h : Aligned E s a) (hc : Chooses a W)
    (ho : s.One W) {M N : Finset α} (ha : a = .slots M N) : W ⊆ N := by
  subst a
  cases h with
  | marked hd _ hs =>
    have hn : ¬ W ⊆ M := fun hh => hc M N rfl (hd.mono_left hh)
    rcases hs with h | h
    · exact (ho _ _ h).resolve_left hn
    · exact (ho _ _ h).resolve_right hn

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalActivation
section
/-!
# Activation, completion and the two-slot inequality
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Full
variable {α : Type} [DecidableEq α] {s : Slots α} {E D M N W X Y U V : Finset α}
    {a : Atom α}

def finished (W X : Finset α) := bit (W.Nonempty ∧ W ⊆ X)

lemma inter_hit (E : Finset α) (h : Y ⊆ D) : hit (E ∩ D) Y = hit E Y := by
  apply bit_eq.mpr
  apply not_congr
  exact ⟨fun hd => disjoint_left.mpr fun _ he hy => disjoint_left.mp hd
    (mem_inter.mpr ⟨he,h hy⟩) hy,fun hd => hd.mono_left inter_subset_left⟩

lemma between (hy : Y ⊆ D) (hm : M ⊆ E) :
    (Atom.slots M N).charge X Y ≤ hit (E ∩ D) Y := by
  rw [Atom.slots_charge,inter_hit E hy]
  refine (sub_le_self _ (bit_bounds _).1).trans ?_
  exact bit_mono (fun hn hd => hn (hd.mono_left hm))

lemma Aligned.activation (ha : Aligned E s a)
    (h : X ⊆ Y) (hy : Y ⊆ D) (he : ¬ E ⊆ D) :
    a.charge X Y ≤ hit (E ∩ D) Y := by
  cases ha with
  | plain =>
    rw [Atom.charge,fee_eq_hit h (fun hh => he (hh.trans hy)),inter_hit E hy]
  | marked _ hu _ => exact between hy (hu ▸ subset_union_left)

lemma Aligned.no_charge (ha : Aligned E s a)
    (hy : Y ⊆ D) (hc : Chooses a (E ∩ D)) (ho : s.One (E ∩ D)) (hs : s ≠ none) :
    a.charge X Y ≤ 0 := by
  cases ha with
  | plain => contradiction
  | @marked M N s hd hu hh =>
    have hn := (Aligned.marked hd hu hh).inside hc ho rfl
    have hm : Disjoint M Y := by
      apply disjoint_left.mpr
      intro x hx h'
      exact disjoint_left.mp hd hx (hn (mem_inter.mpr ⟨hu ▸ mem_union_left _ hx,hy h'⟩))
    rw [Atom.slots_charge,hit_zero hm]
    exact sub_le_self _ (bit_bounds _).1

lemma Aligned.whole_eq (ha : Aligned E s a)
    (hy : Y ⊆ D) (hc : Chooses a (E ∩ D)) (hw : s.Whole (E ∩ D)) :
    a.charge X Y = - finished (E ∩ D) X := by
  obtain ⟨M,rfl,hd,hu⟩ := ha.whole hc hw
  have hm : Disjoint M Y := by
    apply disjoint_left.mpr
    intro x hx h'
    exact disjoint_left.mp hd hx (mem_inter.mpr ⟨hu ▸ mem_union_left _ hx,hy h'⟩)
  rw [Atom.slots_charge,hit_zero hm,zero_sub]
  rfl

lemma Aligned.no_touch (ha : Aligned E s a)
    (h : X ⊆ Y) (hy : Y ⊆ D) (he : Disjoint E D) :
    a.charge X Y = 0 := by
  cases ha with
  | plain => exact Held.fee_disjoint (he.mono_right (h.trans hy)) (he.mono_right hy)
  | @marked M N s hd hu hh =>
    have hm : Disjoint M Y := (he.mono_left (hu ▸ subset_union_left)).mono_right hy
    have hn : Disjoint N X := (he.mono_left (hu ▸ subset_union_right)).mono_right (h.trans hy)
    have ht : ¬ (N.Nonempty ∧ N ⊆ X) := fun h =>
      (h.1.elim fun _ hx => disjoint_left.mp hn hx (h.2 hx))
    rw [Atom.slots_charge,hit_zero hm,show bit (N.Nonempty ∧ N ⊆ X) = 0 from if_neg ht,sub_zero]

lemma Slots.Part.proper (hp : s.Part D U) (hu : ¬ Disjoint U D) (hn : ¬ U ⊆ D) :
    ¬ s.One U := fun h => hn (hp.connected h hu)

omit [DecidableEq α] in
lemma Slots.marked (h : ¬ s.One U) : s ≠ none := by
  intro he
  subst s
  exact h (fun _ _ h' => by contradiction)

lemma Slots.Part.neg (hp : s.Part D U) (hu : ¬ Disjoint U D) (hn : ¬ U ⊆ D)
    (he : E ∩ D = U ∩ D) (ha : Aligned E s a)
    (hy : Y ⊆ D) (hc : Chooses a (E ∩ D)) : a.charge X Y ≤ 0 :=
  ha.no_charge hy hc (he.symm ▸ hp.unique) (Slots.marked (hp.proper hu hn))

lemma Slots.Valid.full (hs : s.Valid E) (ho : s.One E) : s = none := by
  cases s with
  | none => rfl
  | some z =>
    obtain ⟨hd,he,hp,hn⟩ := hs z.1 z.2 rfl
    rcases ho z.1 z.2 rfl with h | h
    · obtain ⟨x,hx⟩ := hn
      exact (disjoint_left.mp hd (h (he ▸ mem_union_right _ hx)) hx).elim
    · obtain ⟨x,hx⟩ := hp
      exact (disjoint_left.mp hd hx (h (he ▸ mem_union_left _ hx))).elim

lemma Aligned.plain_eq (ha : Aligned E s a) (hs : s = none) :
    a = .mixed E := by
  cases ha with
  | plain => rfl
  | marked _ _ h => simp [hs] at h

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalPairFee
section
/-!
# Comparing a changed demand when the subtracted part is whole
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Full
variable {α : Type} [DecidableEq α] {s : Slots α} {E D M N W X Y U V : Finset α}
    {a : Atom α}

def activated (D V Y : Finset α) := if V ⊆ D then hit (V ∩ D) Y else 0

def pairFee (D U V X Y : Finset α) := activated D V Y - finished (U ∩ D) X

lemma complementary (h : V ⊆ E) (hd : Disjoint U V) (hm : M ∪ (U ∩ D) = E) :
    V ⊆ M := by
  intro x hx
  have he : x ∈ M ∪ (U ∩ D) := hm.symm ▸ h hx
  exact (mem_union.mp he).resolve_right (fun hs => disjoint_left.mp hd (mem_inter.mp hs).1 hx)

lemma Slots.whole_other (hw : s.Whole (U ∩ D)) (hs : s.Valid E) (h : V ⊆ E)
    (hd : Disjoint U V) : s.One V := by
  obtain ⟨M,N,rfl,hu⟩ := hw
  rintro A B h'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h')
  have he := (hs _ _ rfl).2.1
  rcases hu with hu | hu
  · rw [← hu] at he
    exact .inr (complementary h hd ((union_comm ..).trans he))
  · rw [← hu] at he
    exact .inl (complementary h hd he)

lemma hit_cap (hp : s.Part D V) (hs : s.Valid E) (hd : Disjoint U V)
    (hv : V ⊆ E) (he : E ∩ D = U ∩ D ∪ V ∩ D) (hw : s.Whole (U ∩ D))
    (hm : M ∪ (U ∩ D) = E) (hn : Disjoint M (U ∩ D)) (hy : Y ⊆ D) :
    hit M Y ≤ activated D V Y := by
  have hh : M ∩ D ⊆ V ∩ D := by
    intro x hx
    obtain ⟨hm',hd'⟩ := mem_inter.mp hx
    have hu : x ∈ E ∩ D := mem_inter.mpr ⟨hm ▸ mem_union_left _ hm',hd'⟩
    exact (mem_union.mp (he ▸ hu)).resolve_left (disjoint_left.mp hn hm')
  rw [← inter_hit M hy]
  have hk : hit (M ∩ D) Y ≤ hit (V ∩ D) Y :=
    bit_mono (fun h hn => h (hn.mono_left hh))
  unfold activated
  split
  · exact hk
  · rename_i h
    have h' : Disjoint V D := not_not.mp fun hm => h
      (hp.connected (Slots.whole_other hw hs hv hd) hm)
    exact hk.trans_eq (hit_zero ((h'.mono_right hy).mono_left inter_subset_left))

lemma finished_empty (hd : Disjoint U D) (X : Finset α) : finished (U ∩ D) X = 0 := by
  have hh : ¬ (U ∩ D).Nonempty := fun ⟨_,h⟩ =>
    disjoint_left.mp hd (mem_inter.mp h).1 (mem_inter.mp h).2
  simp [finished,bit,hh]

theorem Aligned.pair (ha : Aligned E s a) (hs : s.Valid E) (hp : s.Part D V)
    (hd : Disjoint U V) (hv : V ⊆ E) (ho : ¬ E ⊆ V)
    (he : E ∩ D = U ∩ D ∪ V ∩ D) (hne : ¬ Disjoint E D)
    (hw : ¬ Disjoint U D → s.Whole (U ∩ D))
    (hf : ¬ Disjoint U D → Chooses a (U ∩ D))
    (hc : Chooses a (E ∩ D)) (h : X ⊆ Y) (hy : Y ⊆ D) :
    a.charge X Y ≤ pairFee D U V X Y := by
  by_cases hu : Disjoint U D
  · rw [pairFee,finished_empty hu,sub_zero]
    rw [disjoint_iff_inter_eq_empty.mp hu,empty_union] at he
    have hh : ¬ Disjoint V D := fun hh =>
      hne (disjoint_iff_inter_eq_empty.mpr (he.trans (disjoint_iff_inter_eq_empty.mp hh)))
    unfold activated
    split
    · have hnot : ¬ E ⊆ D := fun hn => ho
        ((inter_eq_left.mpr hn).symm.trans he ▸ inter_subset_left)
      exact (ha.activation h hy hnot).trans_eq (by rw [he])
    · exact hp.neg hh (by assumption) he ha hy hc
  obtain ⟨M,rfl,hm,hn⟩ := ha.whole (hf hu) (hw hu)
  rw [Atom.slots_charge]
  exact sub_le_sub (hit_cap hp hs hd hv he (hw hu) hn hm hy) le_rfl

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalVary
section
/-!
# Varying a set by selected sites

When the varying sites are added to the complement of the old set,
the same two identities apply to the reverse test.
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Full Held
variable {α : Type} [DecidableEq α] {E D H W X Y : Finset α}

lemma miss_finish (W X : Finset α) :
    miss W X - miss W ∅ = -finished W X := by
  by_cases hn : W.Nonempty
  · have hh : ¬ W ⊆ ∅ := by simpa using nonempty_iff_ne_empty.mp hn
    by_cases h : W ⊆ X <;> simp [miss,bit,h,hh,hn,finished]
  · have hh := not_nonempty_iff_eq_empty.mp hn
    simp [hh,miss,bit,finished]

lemma miss_increment (he : E ⊆ H) :
    miss E ((H \ D) ∪ X) - miss E (H \ D) = -finished (E ∩ D) X := by
  have ha : E ⊆ H \ D ∪ D := by
    intro x hx
    by_cases h : x ∈ D
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he hx,h⟩)
  have hd : Disjoint (H \ D) D := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have hh : miss E (H \ D) = miss (E ∩ D) ∅ := by
    simpa only [empty_union] using miss_restored ha hd ∅
  rw [hh,union_comm,miss_restored ha hd,miss_finish]

lemma hit_increment (hy : Y ⊆ D) (hd : D ⊆ H) :
    hit E ((H \ D) ∪ Y) - hit E (H \ D) = activated D (E ∩ H) Y := by
  by_cases hh : E ∩ H ⊆ D
  · have he : Disjoint E (H \ D) := by
      apply disjoint_left.mpr
      intro x hx hm
      obtain ⟨hl,hr⟩ := mem_sdiff.mp hm
      exact hr (hh (mem_inter.mpr ⟨hx,hl⟩))
    rw [hit_zero he,sub_zero,union_comm,hit_add_disjoint he,activated,if_pos hh,
      inter_hit _ hy,inter_hit _ (hy.trans hd)]
  · obtain ⟨x,hx,hx'⟩ := not_subset.mp hh
    obtain ⟨he,hH⟩ := mem_inter.mp hx
    have hu : ¬ Disjoint E (H \ D) :=
      not_disjoint_iff.mpr ⟨x,he,mem_sdiff.mpr ⟨hH,hx'⟩⟩
    rw [hit_one (fun hn => hu (disjoint_union_right.mp hn).1),hit_one hu,activated,if_neg hh]
    exact sub_self _

variable [Fintype α] {P : Finset α}

lemma flipped (P D X : Finset α) :
    ((P ∪ D) \ X)ᶜ = Pᶜ \ D ∪ X := by
  ext x
  simp only [mem_compl,mem_sdiff,mem_union]
  tauto

lemma reverse_hit (hd : D ⊆ Pᶜ) (hy : Y ⊆ D) :
    miss E ((P ∪ D) \ Y) - miss E (P ∪ D) = activated D (E ∩ Pᶜ) Y := by
  have hh : (P ∪ D)ᶜ = Pᶜ \ D := by simpa using flipped P D ∅
  rw [← hit_miss,← hit_miss,flipped,hh,hit_increment hy hd]

lemma reverse_miss (he : E ⊆ Pᶜ) :
    hit E ((P ∪ D) \ X) - hit E (P ∪ D) = -finished (E ∩ D) X := by
  have hh : (P ∪ D)ᶜ = Pᶜ \ D := by simpa using flipped P D ∅
  rw [← miss_hit,← miss_hit,flipped,hh,miss_increment he]

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalChanged
section
/-!
# The two relative charges on a changed demand
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand Full Held
variable {α : Type} [DecidableEq α] {a : Stage α} {E D X Y : Finset α}

lemma unchanged (hu : ¬ a.Changed E) : a.g E X Y = fee E X Y := by
  have hh : Disjoint E a.c.U ∨ Disjoint E a.c.O := by
    by_cases h : Disjoint E a.c.U
    · exact .inl h
    · exact .inr (not_not.mp (fun h' => hu ⟨h,h'⟩))
  cases h : a.full <;> simp [g,proofFee,h,fullFee,heldFee,hh]

lemma tri_charge (ht : a.c.tri E) (ho : ¬ E ⊆ X) :
    a.g E X Y = 1 := by
  have hh : ¬ E ⊆ a.c.U ∪ a.c.O := mt a.c.noJ.mp ht.2.1
  cases h : a.full <;> simp [g,proofFee,h,fullFee,heldFee,ht.1,ht.2.2,hh,miss_one ho]

lemma changed_charge (ha : a.Changed E) (hj : Disjoint E a.c.J)
    (hx : X ⊆ a.H) (hy : Y ⊆ a.H) :
    a.g E X Y = 1 + miss (E ∩ a.c.U) X + hit (E ∩ a.c.O) Y := by
  have hh := a.c.noJ.mpr hj
  cases h : a.full
  · have hd : Disjoint (E ∩ a.c.O) a.H := (a.h_out h).mono_left inter_subset_right
    have hu : ¬ E ∩ a.c.O ⊆ X := by
      obtain ⟨x,he,ho⟩ := not_disjoint_iff.mp ha.2
      have hm := mem_inter.mpr ⟨he,ho⟩
      exact fun he => disjoint_left.mp hd hm (hx (he hm))
    simp [g,proofFee,h,heldFee,ha.1,ha.2,hh,miss_one hu,hit_zero (hd.mono_right hy),add_comm]
  · simp [g,proofFee,h,fullFee,ha.1,ha.2,hh]

lemma p_extend (hd : D ⊆ a.A) : a.c.P ∪ D ⊆ a.H := union_subset_union (Subset.refl _) hd

lemma forward_pair (ha : a.Changed E) (hj : Disjoint E a.c.J)
    (hd : D ⊆ a.A) (hx : X ⊆ D) (hy : Y ⊆ D) :
    a.forwardInc D E X Y = pairFee D (E ∩ a.c.R) (E ∩ a.S) X Y := by
  have hh := hd.trans H_of_A
  rw [forwardInc,changed_charge ha hj (union_subset sdiff_subset (hx.trans hh))
    (union_subset sdiff_subset (hy.trans hh)),
    changed_charge ha hj sdiff_subset sdiff_subset]
  have h₁ := miss_increment (D := D) (X := X) (E := E ∩ a.c.U) (inter_subset_right.trans a.U_in)
  have h₂ := hit_increment (E := E ∩ a.c.O) hy hh
  rw [near hd] at h₁
  rw [inter_assoc,h_far] at h₂
  unfold pairFee
  omega

variable [Fintype α]

lemma reverse_pair (ha : a.Changed E) (hj : Disjoint E a.c.J)
    (hd : D ⊆ a.A) (hy : Y ⊆ D) :
    a.reverseInc D E X Y = pairFee D (E ∩ a.S) (E ∩ a.c.R) X Y := by
  have hh := p_extend hd
  rw [reverseInc,changed_charge ha hj (sdiff_subset.trans hh) (sdiff_subset.trans hh),
    changed_charge ha hj hh hh]
  have h₁ := reverse_miss (E := E ∩ a.c.O) (D := D) (X := X)
    (inter_subset_right.trans a.far_free)
  have h₂ := reverse_hit (E := E ∩ a.c.U) (hd.trans a.active_free) hy
  rw [far_part hd] at h₁
  rw [inter_assoc,near_free] at h₂
  unfold pairFee
  omega

end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalMixed
section
/-!
# Comparing an unchanged demand

Inside the terminal interval the relative mixed charge is a negative
completion test when an old site is fixed. With a fixed future site
it is a positive activation test or zero.
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Full Held
variable {α : Type} [DecidableEq α] {s : Slots α} {E D H X Y : Finset α}
    {a : Atom α}

def mixedInc (D E H X Y : Finset α) :=
  fee E ((H \ D) ∪ X) ((H \ D) ∪ Y) - fee E (H \ D) (H \ D)

lemma all_moved (he : E ⊆ D) :
    mixedInc D E H X Y = fee E X Y := by
  have hd : Disjoint E (H \ D) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (he h)
  rw [mixedInc,union_comm _ X,union_comm _ Y,fee_add_disjoint hd hd,
    fee_disjoint hd hd,sub_zero]

lemma fixed_old (he : E ⊆ H) (ho : ¬ E ⊆ D) (h : X ⊆ Y) :
    mixedInc D E H X Y = -finished (E ∩ D) X := by
  obtain ⟨x,hx,hx'⟩ := not_subset.mp ho
  have hd : ¬ Disjoint E (H \ D) :=
    not_disjoint_iff.mpr ⟨x,hx,mem_sdiff.mpr ⟨he hx,hx'⟩⟩
  rw [mixedInc,fee_eq_miss (union_subset_union_right h) (fun h => hd (disjoint_union_right.mp h).1),
    fee_eq_miss Subset.rfl hd,miss_increment he]

lemma fixed_future (he : ¬ E ⊆ H) (hd : D ⊆ H) (h : X ⊆ Y) (hy : Y ⊆ D) :
    mixedInc D E H X Y = activated D (E ∩ H) Y := by
  have hh : (H \ D) ∪ Y ⊆ H := union_subset sdiff_subset (hy.trans hd)
  rw [mixedInc,fee_eq_hit (union_subset_union_right h) (fun h => he (h.trans hh)),
    fee_eq_hit Subset.rfl (fun h => he (h.trans sdiff_subset)),hit_increment hy hd]

theorem Aligned.mixed (ha : Aligned E s a)
    (hs : s.Valid E) (hd : D ⊆ H) (ht : ¬ Disjoint E D) (hc : Chooses a (E ∩ D))
    (hu : s.One (E ∩ D))
    (hp : ¬ E ⊆ H → s.Part D (E ∩ H))
    (hw : E ⊆ H → ¬ E ⊆ D → s.Whole (E ∩ D))
    (h : X ⊆ Y) (hy : Y ⊆ D) :
    a.charge X Y ≤ mixedInc D E H X Y := by
  by_cases he : E ⊆ D
  · rw [inter_eq_left.mpr he] at hu
    rw [all_moved he,ha.plain_eq (hs.full hu),Atom.charge]
  by_cases hh : E ⊆ H
  · rw [fixed_old hh he h,ha.whole_eq hy hc (hw hh he)]
  rw [fixed_future hh hd h hy]
  have hi : E ∩ D = E ∩ H ∩ D := by rw [inter_assoc,inter_eq_right.mpr hd]
  have hm : ¬ Disjoint (E ∩ H) D := by
    rwa [disjoint_iff_inter_eq_empty,← hi,← disjoint_iff_inter_eq_empty]
  unfold activated
  split
  · rw [← hi]
    exact ha.activation h hy he
  · exact (hp hh).neg hm (by assumption) hi ha hy hc

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalUnchanged
section
/-!
# The boundary and terminal parts on an unchanged demand
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand
variable {α : Type} [DecidableEq α] [Fintype α] {a : Stage α}
    {E D X Y : Finset α} {s : Slots α} {t : Status}

lemma near_part (ho : Disjoint E a.c.O) :
    E ⊆ a.H ∧ a.AX E = E ∩ a.A ∧ a.AX E = E ∩ a.c.Pᶜ := by
  have hh := a.c.noO.mpr ho
  have hx : a.AX E = E ∩ a.c.L := by rw [AX,if_pos ho]
  refine ⟨hh.trans (union_subset_union_right subset_union_left),?_,?_⟩
  · rw [hx,A,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp (ho.mono_right a.S_far),
      union_empty]
  · rw [hx]
    ext x
    rw [mem_inter,mem_inter,mem_compl]
    exact and_congr_right (fun h => ⟨fun h' => disjoint_left.mp a.c.pl.symm h',
      fun h' => (mem_union.mp (hh h)).resolve_left h'⟩)

lemma terminal_part (ho : ¬ Disjoint E a.c.O) (hu : Disjoint E a.c.U) :
    E ⊆ a.c.Pᶜ ∧ a.AY E = E ∩ a.A ∧ a.AY E = E ∩ a.H := by
  obtain ⟨hp,hr⟩ := disjoint_union_right.mp hu
  have hh : a.AY E = E ∩ a.A := by
    rw [AY,if_neg ho,if_pos hu,A,Colors.L,union_assoc,inter_union_distrib_left E a.c.R,
      disjoint_iff_inter_eq_empty.mp hr,empty_union]
  refine ⟨fun _ h => mem_compl.mpr (disjoint_left.mp hp h),hh,?_⟩
  rw [hh,H,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hp,empty_union]

lemma one_side (h : ¬ a.Changed E) :
    Disjoint E a.c.O ∨ (¬ Disjoint E a.c.O ∧ Disjoint E a.c.U) := by
  by_cases ho : Disjoint E a.c.O
  · exact .inl ho
  · exact .inr ⟨ho,not_not.mp fun hu => h ⟨hu,ho⟩⟩

lemma inter_active (hd : D ⊆ a.A) : E ∩ a.A ∩ D = E ∩ D := by
  rw [inter_assoc,inter_eq_right.mpr hd]

lemma touches_active (hd : D ⊆ a.A) (ht : ¬ Disjoint E D) :
    ¬ Disjoint (E ∩ a.A) D := by
  rwa [disjoint_iff_inter_eq_empty,inter_active hd,← disjoint_iff_inter_eq_empty]

namespace Regular
variable (h : a.Regular D E s t)
include h

lemma parts (hu : ¬ a.Changed E) :
    s.Part D (E ∩ a.A) ∧ (¬ E ⊆ a.H → s.Part D (E ∩ a.H)) ∧
      (¬ E ⊆ a.c.Pᶜ → s.Part D (E ∩ a.c.Pᶜ)) := by
  rcases one_side hu with ho | ⟨ho,he⟩
  · obtain ⟨h₁,h₂,h₃⟩ := near_part ho
    exact ⟨h₂ ▸ h.boundary,fun hh => (hh h₁).elim,fun _ => h₃ ▸ h.boundary⟩
  obtain ⟨h₁,h₂,h₃⟩ := terminal_part ho he
  exact ⟨h₂ ▸ h.terminal,fun _ => h₃ ▸ h.terminal,fun hh => (hh h₁).elim⟩

lemma forward_old (hd : D ⊆ a.A) (ht : ¬ Disjoint E D) (hc : t.clean)
    (hu : ¬ a.Changed E) (he : E ⊆ a.H) (hn : ¬ E ⊆ D) :
    s.Whole (E ∩ D) := by
  by_cases ha : E ⊆ a.A
  · exact h.active hu ha ht hn
  rcases one_side hu with ho | ⟨ho,hu'⟩
  · have hh := (near_part ho).2.1
    have hm : ¬ Disjoint (a.AX E) D := by rw [hh]; exact touches_active hd ht
    have h' := h.accounted hc hm (fun h => ha (h.trans (hh.symm ▸ inter_subset_right)))
    rwa [hh,inter_active hd] at h'
  · obtain ⟨_,h₂,h₃⟩ := terminal_part ho hu'
    rw [inter_eq_left.mpr he] at h₃
    exact (ha (by rw [← h₃,h₂]; exact inter_subset_right)).elim

lemma reverse_old (hd : D ⊆ a.A) (ht : ¬ Disjoint E D) (hz : ¬ t.zero) (hi : ¬ t.one)
    (hu : ¬ a.Changed E) (he : E ⊆ a.c.Pᶜ) (hn : ¬ E ⊆ D) :
    s.Whole (E ∩ D) := by
  by_cases ha : E ⊆ a.A
  · exact h.active hu ha ht hn
  rcases one_side hu with ho | ⟨ho,hu'⟩
  · obtain ⟨_,h₂,h₃⟩ := near_part ho
    rw [inter_eq_left.mpr he] at h₃
    exact (ha (by rw [← h₃,h₂]; exact inter_subset_right)).elim
  · have hh := (terminal_part ho hu').2.1
    have hm : ¬ Disjoint (a.AY E) D := by rw [hh]; exact touches_active hd ht
    have hnot : ¬ s.One (a.AY E) := by
      intro h'
      apply ha
      intro x hx
      rcases (a.all x).resolve_left (mem_compl.mp (he hx)) with hx' | hx' | hx'
      · exact hx'
      · exact (hz (h.type_zero h' hm (not_disjoint_iff.mpr ⟨x,hx,hx'⟩))).elim
      · exact (hi (h.type_one h' hm (.inl (not_disjoint_iff.mpr ⟨x,hx,hx'⟩)))).elim
    have h' := h.internal hnot hm (.inr hz) (.inr hi)
    rwa [hh,inter_active hd] at h'

end Regular
end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalFixedSide
section
/-!
# Step inequalities for the unchanged demands
-/

namespace Planar.Sweep.Local.Test.Stage.Regular

open Finset Demand
variable {α : Type} [DecidableEq α] [Fintype α] {a : Stage α}
    {E D X Y : Finset α} {s : Slots α} {t : Status} {b : Atom α}
    (h : a.Regular D E s t) (hd : D ⊆ a.A) (ht : ¬ Disjoint E D) (hs : s.Valid E)
    (hu : ¬ a.Changed E) (ha : Aligned E s b) (hf : Chooses b (E ∩ D))
include h hd ht hs hu ha hf

lemma unchanged_forward (hc : t.clean) (hi : X ⊆ Y) (hy : Y ⊆ D) :
    b.charge X Y ≤ a.forwardInc D E X Y := by
  obtain ⟨hp,hh,_⟩ := h.parts hu
  rw [forwardInc,unchanged hu,unchanged hu]
  exact ha.mixed hs (hd.trans H_of_A) ht hf
    (by simpa only [inter_active hd] using hp.unique)
    hh (h.forward_old hd ht hc hu) hi hy

lemma unchanged_reverse (hz : ¬ t.zero) (ho : ¬ t.one) (hi : X ⊆ Y) (hy : Y ⊆ D) :
    b.charge X Y ≤ a.reverseInc D E X Y := by
  obtain ⟨hp,_,hh⟩ := h.parts hu
  rw [reverseInc,unchanged hu,unchanged hu,
    ← fee_reverse E ((a.c.P ∪ D) \ Y) ((a.c.P ∪ D) \ X),
    ← fee_reverse E (a.c.P ∪ D) (a.c.P ∪ D),
    flipped,flipped,show (a.c.P ∪ D)ᶜ = a.c.Pᶜ \ D from by
      simpa using flipped a.c.P D ∅]
  exact ha.mixed hs (hd.trans a.active_free) ht hf
    (by simpa only [inter_active hd] using hp.unique)
    hh (h.reverse_old hd ht hz ho hu) hi hy

end Planar.Sweep.Local.Test.Stage.Regular
end

-- Planar.TreeLocalChangedSide
section
/-!
# Step inequalities for the changed demands
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand
variable {α : Type} [DecidableEq α] {a : Stage α}
    {E D X Y : Finset α} {s : Slots α} {t : Status} {b : Atom α}
    {p : List (Step α)} {ρ : Bool}

lemma change_order (hd : D ⊆ a.A) (hj : Disjoint E a.c.J)
    (hp : ∀ e ∈ p, e.2 ⊆ D) :
    (Ordered p (a.c.R ∩ D) (a.S ∩ D) →
      Ordered p (E ∩ a.c.R ∩ D) (E \ (E ∩ a.c.R))) ∧
    (Ordered p (a.S ∩ D) (a.c.R ∩ D) →
      Ordered p (E ∩ a.S ∩ D) (E \ (E ∩ a.S))) := by
  have he := part_union hd hj
  constructor
  · intro h e hm hn x hx
    apply h e hm _ (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).2,(mem_inter.mp hx).2⟩)
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hn
    obtain ⟨he',hn⟩ := mem_sdiff.mp hy
    have hu : y ∈ E ∩ D := mem_inter.mpr ⟨he',hp e hm hy'⟩
    have hv := (mem_union.mp (he ▸ hu)).resolve_left (fun h => hn (mem_inter.mp h).1)
    exact not_disjoint_iff.mpr ⟨y,mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp hv).1).2,(mem_inter.mp hv).2⟩,hy'⟩
  · intro h e hm hn x hx
    apply h e hm _ (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).2,(mem_inter.mp hx).2⟩)
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hn
    obtain ⟨he',hn⟩ := mem_sdiff.mp hy
    have hu : y ∈ E ∩ D := mem_inter.mpr ⟨he',hp e hm hy'⟩
    have hv := (mem_union.mp (he ▸ hu)).resolve_right (fun h => hn (mem_inter.mp h).1)
    exact not_disjoint_iff.mpr ⟨y,mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp hv).1).2,(mem_inter.mp hv).2⟩,hy'⟩

namespace Regular
variable (h : a.Regular D E s t) (hd : D ⊆ a.A) (ht : ¬ Disjoint E D) (hs : s.Valid E)
    (hu : a.Changed E)
    (hf : First E D s false ρ p)
    (hp : ∀ e ∈ p, e.2 ⊆ D)
include h hd ht hs hu hf hp

lemma changed_forward (hc : t.clean) (ho : Ordered p (a.c.R ∩ D) (a.S ∩ D))
    (hi : X ⊆ Y) (hy : Y ⊆ D) :
    (slitAtom E false s ρ).charge X Y ≤ a.forwardInc D E X Y := by
  have hj := regular_j hu h.binary
  rw [forward_pair hu hj hd (hi.trans hy) hy]
  have h₁ := h.terminal
  have h₂ := h.accounted hc
  rw [changed_y hu] at h₁
  rw [changed_x hu] at h₂
  exact (aligned hs ρ).pair hs h₁ (a.x_y E) inter_subset_left (far_not_all hu)
    (part_union hd hj) ht (fun h => h₂ h (near_not_all hu))
    (fun h => hf.ordered h hp hs inter_subset_left ((change_order hd hj hp).1 ho))
    (hf.chooses ht hp hs) hi hy

lemma changed_reverse [Fintype α] (hz : ¬ t.zero) (hi' : ¬ t.one)
    (ho : Ordered p (a.S ∩ D) (a.c.R ∩ D))
    (hi : X ⊆ Y) (hy : Y ⊆ D) :
    (slitAtom E false s ρ).charge X Y ≤ a.reverseInc D E X Y := by
  have hj := regular_j hu h.binary
  rw [reverse_pair hu hj hd hy]
  have h₁ := h.boundary
  rw [changed_x hu] at h₁
  have h₂ : ¬ Disjoint (a.AY E) D → s.Whole (a.AY E ∩ D) := by
    intro hm
    exact h.internal (fun ha => hi' (h.type_one ha hm (.inr hu))) hm (.inr hz) (.inr hi')
  rw [changed_y hu] at h₂
  exact (aligned hs ρ).pair hs h₁ (a.x_y E).symm inter_subset_left (near_not_all hu)
    ((part_union hd hj).trans (union_comm ..)) ht h₂
    (fun h => hf.ordered h hp hs inter_subset_left ((change_order hd hj hp).2 ho))
    (hf.chooses ht hp hs) hi hy

end Regular
end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalUntouched
section
/-!
# Demands outside a test component
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand Full Held
variable {α : Type} [DecidableEq α] {a : Stage α}
    {E D X Y W : Finset α} {s : Slots α} {t : Status}

lemma g_add (a : Stage α) (hx : Disjoint E X) (hy : Disjoint E Y)
    (U V : Finset α) : a.g E (U ∪ X) (V ∪ Y) = a.g E U V := by
  have hh : Disjoint (E ∩ a.c.U) X := hx.mono_left inter_subset_left
  have hk : Disjoint (E ∩ a.c.O) X := hx.mono_left inter_subset_left
  have hm : Disjoint (E ∩ a.c.O) Y := hy.mono_left inter_subset_left
  simp only [g,proofFee,fullFee,heldFee,hit_add_disjoint hm,miss_add_disjoint hh,
    miss_add_disjoint hk,miss_add_disjoint hx,fee_add_disjoint hx hy]

lemma g_diff (a : Stage α) (hx : Disjoint E X) (hy : Disjoint E Y)
    (U V : Finset α) : a.g E (U \ X) (V \ Y) = a.g E U V := by
  have hh : Disjoint E (U ∩ X) := hx.mono_right inter_subset_right
  have hk : Disjoint E (V ∩ Y) := hy.mono_right inter_subset_right
  rw [← a.g_add hh hk,sdiff_union_inter,sdiff_union_inter]

lemma forward_none (a : Stage α) (he : Disjoint E D) (hx : X ⊆ D) (hy : Y ⊆ D) :
    a.forwardInc D E X Y = 0 := by
  rw [forwardInc,a.g_add (he.mono_right hx) (he.mono_right hy),sub_self]

lemma reverse_none (a : Stage α) (he : Disjoint E D) (hx : X ⊆ D) (hy : Y ⊆ D) :
    a.reverseInc D E X Y = 0 := by
  rw [reverseInc,a.g_diff (he.mono_right hy) (he.mono_right hx),sub_self]

lemma delete_none (a : Stage α) (he : Disjoint E D) : a.deleteInc D E = 0 := by
  rw [deleteInc,a.g_diff he he,sub_self]

lemma group_none (a : Stage α) (he : Disjoint E D) : a.groupInc D E = 0 := by
  rw [groupInc,fee_add_disjoint he he,sub_self]

lemma tri_on (h : a.c.tri E) (hx : X ⊆ a.H) :
    a.g E X Y = 1 := by
  cases hf : a.full
  · exact tri_charge h (fun he => h.2.2 (((a.h_out hf).symm.mono_left (he.trans hx))))
  · have hh : ¬ E ⊆ a.c.U ∪ a.c.O := mt a.c.noJ.mp h.2.1
    simp [g,proofFee,hf,fullFee,h.1,h.2.2,hh]

lemma free_pair (h : Disjoint X D) : 0 ≤ pairFee D X W Y E := by
  rw [pairFee,finished_empty h,sub_zero,activated]
  split
  · exact (bit_bounds _).1
  · exact le_rfl

end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalBreak
section
/-!
# Forward and reverse charges at the exceptional demands
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand
variable {α : Type} [DecidableEq α] {a : Stage α}
    {E D X Y : Finset α} {s : Slots α} {t : Status}

lemma binary_no_far (ho : Disjoint E a.c.O)
    (hd : D ⊆ a.A) (hl : Disjoint (E ∩ a.c.L) D) :
    Disjoint E D := by
  apply disjoint_left.mpr
  intro x hx hm
  have hh : x ∈ a.c.L := (mem_union.mp (hd hm)).resolve_right
    (fun hs => disjoint_left.mp ho hx (a.S_far hs))
  exact disjoint_left.mp hl (mem_inter.mpr ⟨hx,hh⟩) hm

theorem Break.forward (h : a.Break D E t)
    (hd : D ⊆ a.A) (hc : t.clean) (hi : X ⊆ Y) (hy : Y ⊆ D) :
    0 ≤ a.forwardInc D E X Y := by
  cases h with
  | binary hw _ hb =>
    by_cases ho : Disjoint E a.c.O
    · exact (a.forward_none (binary_no_far ho hd (hb hc)) (hi.trans hy) hy).ge
    · have hh : a.Changed E := ⟨a.c.omega_U hw,ho⟩
      rw [forward_pair hh ((a.c.omega_with_O ho).mp hw).2 hd (hi.trans hy) hy]
      exact free_pair ((hb hc).mono_left (inter_subset_inter_left subset_union_left))
  | tricolor ht _ _ _ =>
    rw [forwardInc,tri_on ht (union_subset sdiff_subset ((hi.trans hy).trans (hd.trans H_of_A))),
      tri_on ht sdiff_subset,sub_self]

theorem Break.reverse [Fintype α] (h : a.Break D E t)
    (hd : D ⊆ a.A) (hn : ¬ t.one) (hi : X ⊆ Y) (hy : Y ⊆ D) :
    0 ≤ a.reverseInc D E X Y := by
  cases h with
  | binary hw ht _ =>
    by_cases ho : Disjoint E a.c.O
    · have hp := ((a.c.omega_without_O ho).mp hw).1
      have hh : ¬ a.Changed E := fun h => h.2 ho
      have he : ¬ E ⊆ a.c.Pᶜ := fun h =>
        hp (disjoint_left.mpr fun _ h' => mem_compl.mp (h h'))
      rw [reverseInc,unchanged hh,unchanged hh,
        ← fee_reverse E ((a.c.P ∪ D) \ Y) ((a.c.P ∪ D) \ X),
        ← fee_reverse E (a.c.P ∪ D) (a.c.P ∪ D),
        flipped,flipped,show (a.c.P ∪ D)ᶜ = a.c.Pᶜ \ D from by
          simpa using flipped a.c.P D ∅]
      rw [← mixedInc,fixed_future he (hd.trans a.active_free) hi hy,activated]
      split
      · exact (bit_bounds _).1
      · exact le_rfl
    · have hh : a.Changed E := ⟨a.c.omega_U hw,ho⟩
      rw [reverse_pair hh ((a.c.omega_with_O ho).mp hw).2 hd hy]
      exact free_pair (not_not.mp (mt ht hn))
  | tricolor ht _ _ _ =>
    have hh := p_extend hd
    rw [reverseInc,tri_on ht (sdiff_subset.trans hh),tri_on ht hh,sub_self]

end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalProfileStep
section
/-!
# Termwise upper bounds for every tested step
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand
variable {α : Type} [DecidableEq α] [Fintype α] {a : Stage α}
    {E D X Y : Finset α} {s : Slots α} {t : Status}
    {p : List (Step α)} {ρ skip : Bool}

omit [Fintype α] in
lemma skipped (E X Y : Finset α) (s : Slots α) (ρ : Bool) :
    (slitAtom E true s ρ).charge X Y = 0 := by
  simp [slitAtom,Atom.slots_charge,Full.hit,bit]

namespace Profile
variable (h : a.Profile D E s skip t) (hd : D ⊆ a.A)
    (hp : ∀ e ∈ p, e.2 ⊆ D) (hf : First E D s skip ρ p)
include h hd hp hf

theorem forward (hc : t.clean) (ho : Ordered p (a.c.R ∩ D) (a.S ∩ D))
    (hi : X ⊆ Y) (hy : Y ⊆ D) :
    (slitAtom E skip s ρ).charge X Y ≤ a.forwardInc D E X Y := by
  cases skip
  · have ha := aligned h.valid ρ
    by_cases ht : Disjoint E D
    · rw [ha.no_touch hi hy ht,a.forward_none ht (hi.trans hy) hy]
    by_cases hu : a.Changed E
    · exact (h.regular rfl).changed_forward hd ht h.valid hu hf hp hc ho hi hy
    · exact (h.regular rfl).unchanged_forward hd ht h.valid hu ha (hf.chooses ht hp h.valid)
        hc hi hy
  · rw [skipped]
    exact (h.at_break rfl).forward hd hc hi hy

theorem reverse (hz : ¬ t.zero) (hn : ¬ t.one)
    (ho : Ordered p (a.S ∩ D) (a.c.R ∩ D)) (hi : X ⊆ Y) (hy : Y ⊆ D) :
    (slitAtom E skip s ρ).charge X Y ≤ a.reverseInc D E X Y := by
  cases skip
  · have ha := aligned h.valid ρ
    by_cases ht : Disjoint E D
    · rw [ha.no_touch hi hy ht,a.reverse_none ht (hi.trans hy) hy]
    by_cases hu : a.Changed E
    · exact (h.regular rfl).changed_reverse hd ht h.valid hu hf hp hz hn ho hi hy
    · exact (h.regular rfl).unchanged_reverse hd ht h.valid hu ha (hf.chooses ht hp h.valid)
        hz hn hi hy
  · rw [skipped]
    exact (h.at_break rfl).reverse hd hn hi hy

end Profile
end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalSavings
section
/-!
# Comparing the final state to deletion and group prices
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand Full Held
variable {α : Type} [DecidableEq α] {a : Stage α} {E D X : Finset α}

lemma finish_forward (hd : D ⊆ a.A) :
    a.forwardInc D E D D = a.g E a.H a.H - a.g E (a.H \ D) (a.H \ D) := by
  rw [forwardInc,sdiff_union_of_subset (hd.trans H_of_A)]

lemma delete_eq (hd : D ⊆ a.A) (hb : Disjoint E a.B) :
    a.forwardInc D E D D = -a.deleteInc D E := by
  have hh : a.Z \ D = a.H \ D ∪ a.B := by
    rw [Z,union_sdiff_distrib,sdiff_eq_self_of_disjoint (a.ab.symm.mono_right hd)]
  rw [finish_forward hd,deleteInc,hh,Z,a.g_add hb hb,a.g_add hb hb,neg_sub]

lemma group_eq [Fintype α] (hd : D ⊆ a.A) (hf : Disjoint E a.F) (hu : ¬ a.Changed E) :
    a.forwardInc D E D D = -a.groupInc D E := by
  have hh : (a.H \ D)ᶜ = a.B ∪ D ∪ a.F := by
    have hc : (a.H \ D)ᶜ = a.Hᶜ ∪ D := by
      ext x
      simp only [mem_compl,mem_sdiff,mem_union]
      tauto
    rw [hc,a.h_compl,union_right_comm]
  rw [finish_forward hd,unchanged hu,unchanged hu,groupInc,neg_sub,
    ← fee_reverse E a.H a.H,← fee_reverse E (a.H \ D) (a.H \ D),
    hh,a.h_compl,fee_add_disjoint hf hf,fee_add_disjoint hf hf]

lemma delete_nonpos (hd : D ⊆ a.A) (ht : ¬ Disjoint E D) (hf : ¬ Disjoint E a.F)
    (hu : ¬ a.Changed E) : a.deleteInc D E ≤ 0 := by
  have hh : Split E a.Z := by
    refine ⟨not_disjoint_iff.mp (fun h => ht (h.mono_right
      ((hd.trans H_of_A).trans subset_union_left))),?_⟩
    obtain ⟨x,hx,he⟩ := not_disjoint_iff.mp hf
    exact ⟨x,hx,disjoint_left.mp a.zf.symm he⟩
  rw [deleteInc,unchanged hu,unchanged hu,sub_nonpos,fee_state,fee_state]
  exact bit_mono (fun _ => hh)

lemma group_nonpos (hd : D ⊆ a.A) (ht : ¬ Disjoint E D) (hb : ¬ Disjoint E a.B) :
    a.groupInc D E ≤ 0 := by
  have hh : Split E a.B := by
    refine ⟨not_disjoint_iff.mp hb,?_⟩
    obtain ⟨x,hx,he⟩ := not_disjoint_iff.mp ht
    exact ⟨x,hx,disjoint_left.mp a.ab (hd he)⟩
  rw [groupInc,sub_nonpos,fee_state,fee_state]
  exact bit_mono (fun _ => hh)

lemma bit_diff {p q : Prop} [Decidable p] [Decidable q] : bit p - bit q ≤ 1 :=
  (sub_le_self _ (bit_bounds q).1).trans (bit_bounds p).2

lemma group_bound (a : Stage α) (D E : Finset α) : a.groupInc D E ≤ 1 := bit_diff

lemma miss_diff (he : Disjoint E D) (X : Finset α) : miss E (X \ D) = miss E X := by
  rw [← miss_add_disjoint (he.mono_right (show X ∩ D ⊆ D from inter_subset_right)),
    sdiff_union_inter]

lemma changed_delete (hd : D ⊆ a.A) (hu : a.Changed E) (hj : Disjoint E a.c.J) :
    a.deleteInc D E ≤ miss (E ∩ a.c.U) (a.Z \ D) - miss (E ∩ a.c.U) a.Z := by
  have hh := a.c.noJ.mpr hj
  cases h : a.full
  · have ho : Disjoint (E ∩ a.c.O) D :=
      ((a.h_out h).mono_left inter_subset_right).mono_right (hd.trans H_of_A)
    simp [deleteInc,g,proofFee,h,heldFee,hu.1,hu.2,hh,miss_diff ho]
  · have hm := hit_mono (E ∩ a.c.O) (show a.Z \ D ⊆ a.Z from sdiff_subset)
    simp only [deleteInc,g,proofFee,h,fullFee,hu.1,hu.2,hh,false_or,↓reduceIte]
    omega

lemma changed_nonpos (hd : D ⊆ a.A) (hu : a.Changed E) (hj : Disjoint E a.c.J)
    (hx : Disjoint (E ∩ a.c.R) D) : a.deleteInc D E ≤ 0 := by
  have hm : Disjoint (E ∩ a.c.U) D := by
    rwa [disjoint_iff_inter_eq_empty,near hd,← disjoint_iff_inter_eq_empty]
  exact (changed_delete hd hu hj).trans (sub_nonpos.mpr (miss_diff hm _).le)

lemma delete_bound (hd : D ⊆ a.A) (hr : ¬ a.c.tri E) : a.deleteInc D E ≤ 1 := by
  by_cases hu : a.Changed E
  · exact (changed_delete hd hu (regular_j hu hr)).trans bit_diff
  · rw [deleteInc,unchanged hu,unchanged hu]
    exact bit_diff

end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalBreakEnd
section
/-!
# Final charges at binary and tricolor breaks
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand Full
variable {α : Type} [DecidableEq α] {a : Stage α} {E D X : Finset α} {t : Status}

lemma binary_terminal (hd : D ⊆ a.A) (ht : ¬ Disjoint E D) (hl : Disjoint (E ∩ a.c.L) D) :
    ¬ Disjoint (E ∩ a.S) D := by
  obtain ⟨x,hx,he⟩ := not_disjoint_iff.mp ht
  have hh : x ∈ a.S := (mem_union.mp (hd he)).resolve_left
    (fun hs => disjoint_left.mp hl (mem_inter.mpr ⟨hx,hs⟩) he)
  exact not_disjoint_iff.mpr ⟨x,mem_inter.mpr ⟨hx,hh⟩,he⟩

lemma tri_constant (h : a.c.tri E) (hf : a.full = false → ¬ Disjoint E a.F) (hx : X ⊆ a.Z) :
    a.g E X X = 1 := by
  cases h' : a.full
  · exact tri_charge h (fun he => hf h' (a.zf.mono_left (he.trans hx)))
  · have hh : ¬ E ⊆ a.c.U ∪ a.c.O := mt a.c.noJ.mp h.2.1
    simp [g,proofFee,h',fullFee,h.1,h.2.2,hh]

namespace Break
variable (h : a.Break D E t) (hd : D ⊆ a.A) (hc : t.clean)
include h hd hc

lemma delete (hz : ¬ t.zero) : a.deleteInc D E ≤ 0 := by
  by_cases ht : Disjoint E D
  · exact (a.delete_none ht).le
  cases h with
  | binary hw _ hb =>
    have ho : ¬ Disjoint E a.c.O := fun hh => ht (binary_no_far hh hd (hb hc))
    have hu : a.Changed E := ⟨a.c.omega_U hw,ho⟩
    exact changed_nonpos hd hu ((a.c.omega_with_O ho).mp hw).2
      ((hb hc).mono_left (inter_subset_inter_left subset_union_left))
  | tricolor he _ h₀ _ =>
    have hm := fun hf => h₀ hc ht hf hz
    rw [deleteInc,tri_constant he hm sdiff_subset,tri_constant he hm Subset.rfl,sub_self]

lemma group (hn : ¬ t.one) : a.groupInc D E ≤ 0 := by
  by_cases ht : Disjoint E D
  · exact (a.group_none ht).le
  cases h with
  | binary _ hs hb => exact (hn (hs (binary_terminal hd ht (hb hc)))).elim
  | tricolor _ hs _ h₁ =>
    have hf : a.full = false := Bool.eq_false_iff.mpr (mt (hs hc ht) hn)
    exact group_nonpos hd ht (h₁ hc ht hf hn)

end Break
end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalReduction
section
/-!
# Terminal parts that can contribute to a positive increase

When the relevant contact is missing, every demand not covered by
the ordinary final-step inequality either supplies an entire negative
slot or touches a nonuniform terminal part alone.
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand
variable {α : Type} [DecidableEq α] {a : Stage α} {E D : Finset α}
    {s : Slots α} {t : Status} {atom : Atom α}

lemma x_active (a : Stage α) (E : Finset α) : a.AX E ⊆ a.A := by
  unfold AX
  split
  · exact inter_subset_right.trans subset_union_left
  split
  · exact empty_subset _
  · exact inter_subset_right.trans (subset_union_left.trans subset_union_left)

lemma y_subset (a : Stage α) (E : Finset α) : a.AY E ⊆ E := by
  unfold AY
  split
  · exact empty_subset _
  split <;> exact inter_subset_left

lemma parts_disjoint (a : Stage α) (E : Finset α) : Disjoint (a.AX E) (a.AY E) := by
  by_cases ho : Disjoint E a.c.O
  · simp [AY,ho]
  by_cases hu : Disjoint E a.c.U
  · simp [AX,ho,hu]
  have hc : a.Changed E := ⟨hu,ho⟩
  rw [changed_x hc,changed_y hc]
  exact a.x_y E

lemma parts_cover [Fintype α] (hd : D ⊆ a.A) (hr : ¬ a.c.tri E) :
    E ∩ D = a.AX E ∩ D ∪ a.AY E ∩ D := by
  by_cases hu : a.Changed E
  · rw [changed_x hu,changed_y hu,part_union hd (regular_j hu hr)]
  rcases one_side hu with ho | ⟨ho,h'⟩
  · rw [(near_part ho).2.1,inter_active hd,AY,if_pos ho,empty_inter,union_empty]
  · rw [(terminal_part ho h').2.1,inter_active hd,AX,if_neg ho,if_pos h',empty_inter,empty_union]

def Missing (a : Stage α) (E : Finset α) (t : Status) :=
  (¬ Disjoint E a.B ∧ ¬ t.zero) ∨ ((¬ Disjoint E a.F ∨ a.Changed E) ∧ ¬ t.one)

lemma Missing.proper (hm : a.Missing E t) : ¬ E ⊆ a.AX E := by
  intro h
  have ha := h.trans (a.x_active E)
  rcases hm with ⟨hb,_⟩ | ⟨hf | hu,_⟩
  · exact hb (a.ab.mono_left ha)
  · exact hf (a.af.mono_left ha)
  · rw [changed_x hu] at h
    exact near_not_all hu h

lemma Missing.nonuniform (hm : a.Missing E t) (h : a.Regular D E s t)
    (hy : ¬ Disjoint (a.AY E) D) : ¬ s.One (a.AY E) := by
  intro ho
  rcases hm with ⟨hb,hz⟩ | ⟨hf,hn⟩
  · exact hz (h.type_zero ho hy hb)
  · exact hn (h.type_one ho hy hf)

lemma Regular.reduction [Fintype α] (h : a.Regular D E s t) (hd : D ⊆ a.A)
    (ht : ¬ Disjoint E D) (hs : s.Valid E) (hc : t.clean) (hm : a.Missing E t) :
    s.Whole (E ∩ D) ∨
      (¬ s.One (a.AY E) ∧ ¬ Disjoint (a.AY E) D ∧ E ∩ D = a.AY E ∩ D ∧
        Disjoint (a.AX E) D) := by
  have he := parts_cover hd h.binary
  by_cases hx : Disjoint (a.AX E) D
  · rw [disjoint_iff_inter_eq_empty.mp hx,empty_union] at he
    have hy : ¬ Disjoint (a.AY E) D := by
      rwa [disjoint_iff_inter_eq_empty,← he,← disjoint_iff_inter_eq_empty]
    exact .inr ⟨hm.nonuniform h hy,hy,he,hx⟩
  have hw := h.accounted hc hx hm.proper
  have hy : Disjoint (a.AY E) D := not_not.mp (fun hh =>
    hm.nonuniform h hh (Slots.whole_other hw hs (a.y_subset E) (a.parts_disjoint E)))
  rw [disjoint_iff_inter_eq_empty.mp hy,union_empty] at he
  exact .inl (he.symm ▸ hw)

lemma whole_end (ha : Aligned E s atom) (hc : Chooses atom (E ∩ D))
    (ht : ¬ Disjoint E D) (hw : s.Whole (E ∩ D)) : atom.charge D D = -1 := by
  have h : (E ∩ D).Nonempty ∧ E ∩ D ⊆ D :=
    ⟨nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr ht),inter_subset_right⟩
  rw [ha.whole_eq Subset.rfl hc hw,finished,bit,if_pos h]

end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalProfileEnd
section
/-!
# Final price inequalities in the forward trial

A missing type-zero contact allows comparison to deleting the entire
component from the final state. A missing type-one contact allows
comparison to adding it to the last group.
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand
variable {α : Type} [DecidableEq α] [Fintype α] {a : Stage α}
    {E D : Finset α} {s : Slots α} {t : Status} {atom : Atom α}
    {p : List (Step α)} {ρ skip : Bool}

namespace Regular
variable (h : a.Regular D E s t) (hd : D ⊆ a.A) (ht : ¬ Disjoint E D) (hs : s.Valid E)
    (ha : Aligned E s atom) (ch : Chooses atom (E ∩ D)) (hc : t.clean)
include h hd ht hs ha ch hc

lemma delete (hz : ¬ t.zero) (hb : ¬ Disjoint E a.B) :
    atom.charge D D ≤ -a.deleteInc D E := by
  have bound : s.Whole (E ∩ D) → atom.charge D D ≤ -a.deleteInc D E := by
    intro hw
    rw [whole_end ha ch ht hw]
    exact neg_le_neg (delete_bound hd h.binary)
  rcases h.reduction hd ht hs hc (.inl ⟨hb,hz⟩) with hw | ⟨hn,hy,he,hx⟩
  · exact bound hw
  have hh : atom.charge D D ≤ 0 :=
    ha.no_charge Subset.rfl ch (he.symm ▸ h.terminal.unique) (Slots.marked hn)
  by_cases hu : a.Changed E
  · rw [changed_x hu] at hx
    exact hh.trans (neg_nonneg.mpr (changed_nonpos hd hu (regular_j hu h.binary) hx))
  by_cases hf : Disjoint E a.F
  · apply bound
    rw [he]
    exact h.internal hn hy (.inr hz) (.inl ⟨hf,hu⟩)
  · exact hh.trans (neg_nonneg.mpr (delete_nonpos hd ht hf hu))

lemma group (hn : ¬ t.one) (hf : ¬ Disjoint E a.F ∨ a.Changed E) :
    atom.charge D D ≤ -a.groupInc D E := by
  have bound : s.Whole (E ∩ D) → atom.charge D D ≤ -a.groupInc D E := by
    intro hw
    rw [whole_end ha ch ht hw]
    exact neg_le_neg (a.group_bound D E)
  rcases h.reduction hd ht hs hc (.inr ⟨hf,hn⟩) with hw | ⟨hh,hy,he,_⟩
  · exact bound hw
  by_cases hb : Disjoint E a.B
  · apply bound
    rw [he]
    exact h.internal hh hy (.inl hb) (.inr hn)
  · have hl : atom.charge D D ≤ 0 :=
      ha.no_charge Subset.rfl ch (he.symm ▸ h.terminal.unique) (Slots.marked hh)
    exact hl.trans (neg_nonneg.mpr (group_nonpos hd ht hb))

end Regular

namespace Profile
variable (h : a.Profile D E s skip t) (hd : D ⊆ a.A)
    (hp : ∀ e ∈ p, e.2 ⊆ D) (hf : First E D s skip ρ p)
    (hc : t.clean) (ho : Ordered p (a.c.R ∩ D) (a.S ∩ D))
include h hd hp hf hc ho

theorem delete (hz : ¬ t.zero) :
    (slitAtom E skip s ρ).charge D D ≤ -a.deleteInc D E := by
  by_cases hb : Disjoint E a.B
  · rw [← delete_eq hd hb]
    exact h.forward hd hp hf hc ho Subset.rfl Subset.rfl
  cases skip
  · have ha := aligned h.valid ρ
    by_cases ht : Disjoint E D
    · rw [ha.no_touch Subset.rfl Subset.rfl ht,a.delete_none ht,neg_zero]
    · exact (h.regular rfl).delete hd ht h.valid ha (hf.chooses ht hp h.valid) hc hz hb
  · rw [skipped]
    exact neg_nonneg.mpr ((h.at_break rfl).delete hd hc hz)

theorem group (hn : ¬ t.one) :
    (slitAtom E skip s ρ).charge D D ≤ -a.groupInc D E := by
  by_cases hg : ¬ Disjoint E a.F ∨ a.Changed E
  · cases skip
    · have ha := aligned h.valid ρ
      by_cases ht : Disjoint E D
      · rw [ha.no_touch Subset.rfl Subset.rfl ht,a.group_none ht,neg_zero]
      · exact (h.regular rfl).group hd ht h.valid ha (hf.chooses ht hp h.valid) hc hn hg
    · rw [skipped]
      exact neg_nonneg.mpr ((h.at_break rfl).group hd hc hn)
  · obtain ⟨hl,hu⟩ := not_or.mp hg
    rw [← group_eq hd (not_not.mp hl) hu]
    exact h.forward hd hp hf hc ho Subset.rfl Subset.rfl

end Profile
end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalProfileWeight
section
/-!
# Weighted comparison of the rival slit prices
-/

namespace Planar.Sweep.Local.Test

open Finset Demand
variable {α ι : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {a : Stage α} {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {b : Boundary ι α} {breaks : Finset ι}
    {ρ : ι → Bool} {v : α} {X Y D : Finset α} {t : Status} {p : List (Step α)}

abbrev Stage.model (a : Stage α) (ds : Charges α) (es : Edges α) (perm : Finset α → Prop) :=
  proofModel a.full ds es perm a.c.U a.c.O

omit [Fintype α] [Fintype ι] in
lemma atom_at (i : ι) :
    (slit d b breaks ρ v).atom i = slitAtom (d i) (decide (i ∈ breaks)) (b i).2 (ρ i) := by
  by_cases hh : i ∈ breaks <;> simp [slit,hh]

namespace Profiles
variable (h : Profiles a d b breaks D t) (hd : D ⊆ a.A) (ex : Expansion ds es d w)
    (hp : ∀ e ∈ p, e.2 ⊆ D) (hf : Oriented d b breaks ρ D p)
include h hd ex hp hf

theorem forward (hc : t.clean) (ho : Ordered p (a.c.R ∩ D) (a.S ∩ D))
    (hi : X ⊆ Y) (hy : Y ⊆ D) :
    ((slit d b breaks ρ v).model w perm).step X Y ≤
      (a.model ds es perm).step ((a.H \ D) ∪ X) ((a.H \ D) ∪ Y) -
        (a.model ds es perm).price (a.H \ D) := by
  simp only [slit_step,atom_at,Model.price,Stage.model,proofModel,ex.eval,← total_sub]
  exact total_mono ex.nonneg (fun i => (h i).forward hd hp (hf i) hc ho hi hy)

theorem reverse (hz : ¬ t.zero) (hn : ¬ t.one)
    (ho : Ordered p (a.S ∩ D) (a.c.R ∩ D)) (hi : X ⊆ Y) (hy : Y ⊆ D) :
    ((slit d b breaks ρ v).model w perm).step X Y ≤
      (a.model ds es perm).step ((a.c.P ∪ D) \ Y) ((a.c.P ∪ D) \ X) -
        (a.model ds es perm).price (a.c.P ∪ D) := by
  simp only [slit_step,atom_at,Model.price,Stage.model,proofModel,ex.eval,← total_sub]
  exact total_mono ex.nonneg (fun i => (h i).reverse hd hp (hf i) hz hn ho hi hy)

theorem delete (hc : t.clean) (ho : Ordered p (a.c.R ∩ D) (a.S ∩ D)) (hz : ¬ t.zero) :
    ((slit d b breaks ρ v).model w perm).price D ≤
      (a.model ds es perm).price a.Z - (a.model ds es perm).price (a.Z \ D) := by
  simp only [Model.price,slit_step,atom_at,Stage.model,proofModel,ex.eval,← total_sub]
  exact total_mono ex.nonneg (fun i => by
    simpa only [Stage.deleteInc,Stage.g,neg_sub] using (h i).delete hd hp (hf i) hc ho hz)

theorem group (hc : t.clean) (ho : Ordered p (a.c.R ∩ D) (a.S ∩ D)) (hn : ¬ t.one) :
    ((slit d b breaks ρ v).model w perm).price D ≤
      (refined ds es perm).price a.B - (refined ds es perm).price (a.B ∪ D) := by
  simp only [Model.price,slit_step,atom_at,Held.refined_eval,ex.eval,← total_sub]
  exact total_mono ex.nonneg (fun i => by
    simpa only [Stage.groupInc,neg_sub] using (h i).group hd hp (hf i) hc ho hn)

end Profiles
end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalTrialBase
section
/-!
# The true order used by the rival tests

Only the ordinary comparison model, the two endpoint minima and the
peak bound enter the price arguments. These data are common to every
component and to both orientations.
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand
variable {α : Type} [DecidableEq α] {a : Stage α} {M : Model α Refined}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {P H D X Y N : Finset α} {r : List (Step α)} {e : Step α}
    {l : List α} {s : Bool} {peak : Refined}

structure Base (a : Stage α) (M : Model α Refined) (peak : Refined)
    (r : List (Step α)) : Prop where
  laws : M.Laws
  passage : M.Passage a.c.P a.H r
  minimum : M.MinOn a.c.P a.Z a.Z
  before : M.MinOn a.c.P a.H a.c.P
  separate : M.Separates a.c.P a.Z
  cap : M.Under (· ≤ peak) r
  order : Ordered r a.c.R a.S

theorem laws [Fintype α] (a : Stage α) (ds : Charges α) (es : Edges α)
    (hp : ∀ ⦃D E⦄, D ⊆ E → perm E → perm D) : (a.model ds es perm).Laws := by
  unfold model
  cases a.full
  · exact Held.model_laws ds es hp _ _
  · exact Full.model_laws ds es hp _ _

theorem base [Fintype α] (a : Stage α)
    (h : Complete a.full ds es perm l s a.c.U a.c.O a.c.P a.Z N e (r ++ [(a.H,a.Z)]))
    (hp : ∀ ⦃D E⦄, D ⊆ E → perm E → perm D)
    (ho : Ordered r a.c.R a.S) :
    a.Base (a.model ds es perm) ((refined ds es perm).key e) r := by
  refine ⟨a.laws ds es hp,?_,h.minimum hp,h.before hp
    (List.mem_append_right _ List.mem_cons_self),
    h.separated.restrict Subset.rfl h.gain.upper,?_,ho⟩
  · obtain ⟨_,hr,ht⟩ := h.departure.passage.split
    cases ht
    exact hr
  · exact fun _ he => h.cap _ (List.mem_append_left _ he)

lemma base_inside (hd : D ⊆ a.A) : a.c.P ⊆ a.H \ D := by
  intro x hx
  exact mem_sdiff.mpr ⟨mem_union_left _ hx,disjoint_left.mp (a.pa.mono_right hd) hx⟩

namespace Base
variable (h : a.Base M peak r) (hd : D ⊆ a.A)
include h hd

theorem positive_start (hn : D.Nonempty) : M.price a.c.P < M.price (a.c.P ∪ D) := by
  obtain ⟨x,hx⟩ := hn
  apply h.before.lt_of_ssuperset (h.separate.restrict Subset.rfl subset_union_left) _
    (p_extend hd)
  exact ⟨subset_union_left,fun hh =>
    disjoint_left.mp a.pa.symm (hd hx) (hh (mem_union_right _ hx))⟩

theorem positive_end (hn : D.Nonempty) : M.price a.Z < M.price (a.Z \ D) := by
  obtain ⟨x,hx⟩ := hn
  have hh : a.c.P ⊆ a.Z \ D := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (base_inside hd hy)
    exact mem_sdiff.mpr ⟨mem_union_left _ h₁,h₂⟩
  apply h.minimum.lt_of_ssubset h.separate hh
  have hm : x ∈ a.Z := mem_union_left _ (H_of_A (hd hx))
  exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hm)).2 hx⟩

theorem join (he : e ∈ r) :
    M.step (e.1 ∪ (a.H \ D)) (e.2 ∪ (a.H \ D)) - M.price (a.H \ D) ≤
      peak - M.price a.c.P := by
  obtain ⟨he₁,he₂,_,_⟩ := h.passage.mem he
  have hm := h.before.le (subset_inter he₁ (base_inside hd))
    (inter_subset_right.trans sdiff_subset)
  rw [le_sub_iff_add_le,sub_add_eq_add_sub,sub_le_iff_le_add]
  exact (add_le_add le_rfl hm).trans ((h.laws.join he₂.1 _).trans (add_le_add (h.cap e he) le_rfl))

theorem meet (he : e ∈ r) :
    M.step (e.1 ∩ (a.c.P ∪ D)) (e.2 ∩ (a.c.P ∪ D)) - M.price (a.c.P ∪ D) ≤
      peak - M.price a.c.P := by
  obtain ⟨_,he₂,he₃,_⟩ := h.passage.mem he
  have hm := h.before.le (subset_union_left.trans subset_union_right)
    (union_subset he₃ (p_extend hd))
  rw [le_sub_iff_add_le,sub_add_eq_add_sub,sub_le_iff_le_add]
  exact (add_le_add le_rfl hm).trans ((h.laws.meet he₂.1 _).trans (add_le_add (h.cap e he) le_rfl))

end Base
end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalTrialProject
section
/-!
# Projections of the active movement list
-/

namespace Planar.Sweep.Local.Test

open Finset Demand
variable {α : Type} [DecidableEq α] [Fintype α] {M : Model α Refined}
    {P H D X R S : Finset α} {r : List (Step α)} {e : Step α}

lemma trial_passage (hp : M.Passage P H r) (hl : M.Laws) (hd : D ⊆ H)
    (hf : Disjoint P D) (rev : Bool) : M.Passage ∅ D (trial D (moves r) rev) := by
  have ha := passage_strip hp Subset.rfl rfl
  rw [sdiff_self,← path_strip hp] at ha
  have hd' : D ⊆ H \ P := fun _ h => mem_sdiff.mpr ⟨hd h,disjoint_left.mp hf.symm h⟩
  cases rev
  · simpa only [trial,Bool.false_eq_true,if_false,bot_eq_empty,empty_inter,
      inter_eq_right.mpr hd'] using ha.meet hl D
  · have hb : M.Passage (H \ P)ᶜ (∅ : Finset α)ᶜ (revPass (path (moves r))) :=
      ha.reverse.transfer (fun _ h => h)
    have h₁ : Disjoint (H \ P)ᶜ D := disjoint_left.mpr
      fun _ hh hm => mem_compl.mp hh (hd' hm)
    simpa only [trial,if_true,disjoint_iff_inter_eq_empty.mp h₁,compl_empty,univ_inter]
      using hb.meet hl D

omit [Fintype α] in
lemma strip_meet (hd : Disjoint P D) (X : Finset α) : (X \ P) ∩ D = X ∩ D := by
  ext x
  simp only [mem_sdiff,mem_inter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,disjoint_left.mp hd.symm h.2⟩,h.2⟩⟩

lemma strip_reverse (hd : Disjoint P D) (X : Finset α) : (X \ P)ᶜ ∩ D = D \ X := by
  ext x
  simp only [mem_sdiff,mem_inter,mem_compl]
  have h := @disjoint_left.mp hd.symm x
  tauto

lemma trial_forward_mem (hp : M.Passage P H r) (hf : Disjoint P D)
    (he : e ∈ trial D (moves r) false) :
    ∃ z ∈ r, e = (z.1 ∩ D,z.2 ∩ D) := by
  simp only [trial,Bool.false_eq_true,if_false,path_strip hp,mem_project,List.mem_map] at he
  obtain ⟨_,⟨z,hz,rfl⟩,_,rfl⟩ := he
  exact ⟨z,hz,Prod.ext (strip_meet hf _) (strip_meet hf _)⟩

lemma trial_reverse_mem (hp : M.Passage P H r) (hf : Disjoint P D)
    (he : e ∈ trial D (moves r) true) :
    ∃ z ∈ r, e = (D \ z.2,D \ z.1) := by
  simp only [trial,if_true,path_strip hp,mem_project,revPass,List.mem_map,List.mem_reverse] at he
  obtain ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,_,rfl⟩ := he
  exact ⟨z,hz,Prod.ext (strip_reverse hf _) (strip_reverse hf _)⟩

lemma Ordered.forward (h : Ordered r R S) (hp : M.Passage P H r) (hf : Disjoint P D) :
    Ordered (trial D (moves r) false) (R ∩ D) (S ∩ D) := by
  intro e he hm
  obtain ⟨z,hz,rfl⟩ := trial_forward_mem hp hf he
  have hh : ¬ Disjoint S z.2 := fun hd =>
    hm ((hd.mono_left inter_subset_left).mono_right inter_subset_left)
  exact inter_subset_inter_right (h z hz hh)

lemma Ordered.reverse (h : Ordered r R S) (hp : M.Passage P H r) (hf : Disjoint P D) :
    Ordered (trial D (moves r) true) (S ∩ D) (R ∩ D) := by
  intro e he hm
  obtain ⟨z,hz,rfl⟩ := trial_reverse_mem hp hf he
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hm
  have hh : Disjoint S z.2 := not_not.mp fun hd =>
    (mem_sdiff.mp hx').2 (h z hz hd (mem_inter.mp hx).1)
  exact fun _ hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).2,disjoint_left.mp hh (mem_inter.mp hy).1⟩

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalTrialLift
section
/-!
# Lifting a projected step back to the true comparison order
-/

namespace Planar.Sweep.Local.Test.Stage

open Finset Demand
variable {α : Type} [DecidableEq α] {a : Stage α} {M : Model α Refined}
    {P H D X Y N : Finset α} {r : List (Step α)} {e : Step α} {peak : Refined}

lemma lift_join (hx : X ⊆ H) (D : Finset α) :
    H \ D ∪ (X ∩ D) = X ∪ (H \ D) := by
  ext x
  simp only [mem_sdiff,mem_union,mem_inter]
  have := @hx x
  tauto

lemma lift_meet (hx : P ⊆ X) (D : Finset α) :
    (P ∪ D) \ (D \ X) = X ∩ (P ∪ D) := by
  ext x
  simp only [mem_sdiff,mem_union,mem_inter]
  have := @hx x
  tauto

lemma lower_end (hd : D ⊆ a.A) : (a.c.P ∪ D) \ D = a.c.P := by
  rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (a.pa.mono_right hd),
    sdiff_self,bot_eq_empty,union_empty]

namespace Base
variable [Fintype α] (h : a.Base M peak r) (hd : D ⊆ a.A)
include h hd

theorem projected (rev : Bool) : M.Passage ∅ D (trial D (moves r) rev) :=
  trial_passage h.passage h.laws (hd.trans H_of_A) (a.pa.mono_right hd) rev

theorem upper (rev : Bool) : ∀ e ∈ trial D (moves r) rev, e.2 ⊆ D :=
  fun _ he => ((h.projected hd rev).mem he).2.2.1

theorem forward (he : e ∈ trial D (moves r) false) :
    M.step ((a.H \ D) ∪ e.1) ((a.H \ D) ∪ e.2) - M.price (a.H \ D) ≤
      peak - M.price a.c.P := by
  obtain ⟨z,hz,rfl⟩ := trial_forward_mem h.passage (a.pa.mono_right hd) he
  obtain ⟨_,hi,hh,_⟩ := h.passage.mem hz
  simp only [lift_join (hi.1.trans hh),lift_join hh]
  exact h.join hd hz

theorem reverse (he : e ∈ trial D (moves r) true) :
    M.step ((a.c.P ∪ D) \ e.2) ((a.c.P ∪ D) \ e.1) - M.price (a.c.P ∪ D) ≤
      peak - M.price a.c.P := by
  obtain ⟨z,hz,rfl⟩ := trial_reverse_mem h.passage (a.pa.mono_right hd) he
  obtain ⟨hl,hi,_,_⟩ := h.passage.mem hz
  simp only [lift_meet hl,lift_meet (hl.trans hi.1)]
  exact h.meet hd hz

end Base
end Planar.Sweep.Local.Test.Stage
end

-- Planar.TreeLocalTrialGain
section
/-!
# Gains forced by missing contacts

For a component disconnected from both terminals the reverse trial saves
strictly. A clean component missing one type instead uses the forward
trial, with the last group comparison needed only for a missing type one.
-/

namespace Planar.Sweep.Local.Test

open Finset Demand
variable {α ι : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {a : Stage α} {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {b : Boundary ι α} {breaks : Finset ι}
    {ρ : ι → Bool} {v : α} {D : Finset α} {t : Status} {r : List (Step α)}
    {peak : Refined}

namespace Profiles
variable (h : Profiles a d b breaks D t) (hd : D ⊆ a.A) (ex : Expansion ds es d w)
    (hb : a.Base (a.model ds es perm) peak r)
include h

omit [Fintype α] [Fintype ι] in
lemma within : Within d b := by
  intro i H K he
  have hh := ((h i).valid _ _ he).2.1
  exact ⟨hh ▸ subset_union_left,hh ▸ subset_union_right⟩

include hd hb

omit [Fintype ι] in
theorem oriented (rev : Bool) :
    let p := trial D (moves r) rev
    Oriented d b breaks (orient d b p) D p :=
  Test.oriented (hb.projected hd rev) (fun i => (h i).valid) _

include ex

theorem reverse_gain (v : α) (he : D.Nonempty)
    (hf : Oriented d b breaks ρ D (trial D (moves r) true))
    (hz : ¬ t.zero) (hn : ¬ t.one) :
    let M := (slit d b breaks ρ v).model w perm
    M.Under (· ≤ peak - (a.model ds es perm).price a.c.P) (trial D (moves r) true) ∧
      M.price D < 0 := by
  intro M
  have ho := hb.order.reverse hb.passage (a.pa.mono_right hd)
  constructor
  · intro e hm
    obtain ⟨_,hi,hy,_⟩ := (hb.projected hd true).mem hm
    exact (h.reverse (v := v) (perm := perm) hd ex (hb.upper hd true) hf hz hn ho
      hi.1 hy).trans (hb.reverse hd hm)
  · have hh := h.reverse (v := v) (perm := perm) hd ex (hb.upper hd true) hf hz hn ho
      (Subset.refl D) (Subset.refl D)
    rw [Stage.lower_end hd] at hh
    exact hh.trans_lt (sub_neg.mpr (hb.positive_start hd he))

theorem forward_gain (v : α) (he : D.Nonempty)
    (hf : Oriented d b breaks ρ D (trial D (moves r) false))
    (hc : t.clean) (hm : ¬ t.zero ∨
      (¬ t.one ∧ (refined ds es perm).price a.B < (refined ds es perm).price (a.B ∪ D))) :
    let M := (slit d b breaks ρ v).model w perm
    M.Under (· ≤ peak - (a.model ds es perm).price a.c.P) (trial D (moves r) false) ∧
      M.price D < 0 := by
  intro M
  have ho := hb.order.forward hb.passage (a.pa.mono_right hd)
  constructor
  · intro e hm'
    obtain ⟨_,hi,hy,_⟩ := (hb.projected hd false).mem hm'
    exact (h.forward (v := v) (perm := perm) hd ex (hb.upper hd false) hf hc ho
      hi.1 hy).trans (hb.forward hd hm')
  · rcases hm with hz | ⟨hn,hg⟩
    · exact (h.delete (v := v) (perm := perm) hd ex (hb.upper hd false) hf hc ho hz).trans_lt
        (sub_neg.mpr (hb.positive_end hd he))
    · exact (h.group (v := v) (perm := perm) hd ex (hb.upper hd false) hf hc ho hn).trans_lt
        (sub_neg.mpr hg)

end Profiles
end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalTrialGood
section
/-!
# The contact conclusion for one component

The pivot support must be avoided. The addition hypothesis is used
only in the case of a clean component with no type-one contact.
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Incidence
variable {α ι : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {a : Stage α} {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {b : Boundary ι α} {breaks : Finset ι}
    {v : α} {D : Finset α} {t : Status} {r : List (Step α)}
    {peak : Refined} {z : Guess ι} {ord fac : List ι} {n : ℕ}

def Status.Good (t : Status) :=
  (t.zero ∧ t.one) ∨ ((t.zero ∨ t.one) ∧ ¬ t.clean)

lemma Status.good_of (h : ¬ t.zero → ¬ t.one → False)
    (hc : t.clean → (¬ t.zero ∨ ¬ t.one) → False) : t.Good := by
  unfold Good
  tauto

theorem Profiles.good (h : Profiles a d b breaks D t) (hd : D ⊆ a.A) (he : D.Nonempty)
    (ex : Expansion ds es d w) (hb : a.Base (a.model ds es perm) peak r)
    (hw : w = weights ord fac n) (hg : z.Exact ord fac n (peak - (a.model ds es perm).price a.c.P))
    (hp : Disjoint (d z.mark) D)
    (ha : (refined ds es perm).price a.B < (refined ds es perm).price (a.B ∪ D))
    (hs : ∀ rev, let p := trial D (moves r) rev
       ¬ SlitGain d w perm ord z b breaks (orient d b p) v D p) :
    t.Good := by
  subst w
  have no (rev : Bool) :
      let p := trial D (moves r) rev
      let M := (slit d b breaks (orient d b p) v).model (weights ord fac n) perm
      M.Under (· ≤ peak - (a.model ds es perm).price a.c.P) p ∧ M.price D < 0 → False := by
    intro p M hh
    have hm : M.Passage ∅ D p := (hb.projected hd rev).transfer (fun _ h => h)
    exact hs rev ((hg.gain_iff h.within hp hm).mpr hh)
  apply Status.good_of
  · intro hz hn
    exact no true (h.reverse_gain hd ex hb v he (h.oriented hd hb true) hz hn)
  · intro hc hm
    exact no false (h.forward_gain hd ex hb v he (h.oriented hd hb false) hc
      (hm.imp_right (fun hn => ⟨hn,ha⟩)))

end Planar.Sweep.Local.Test
end
