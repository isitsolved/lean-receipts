import PlanarTreewidth.Part11

/-!
# Faces and contact bounds
-/

set_option linter.unusedSectionVars false

-- Planar.SweepStellationGraph
section
/-!
# Plane networks on sites and face centers

Inserting all centers permits simultaneous use of ordinary edges and
centers of faces. A network may use a center only if the other networks
avoid that center, as expressed by disjointness of the vertex subsets.
-/

namespace Planar.Sweep.Stellation

open Equiv Rotation

variable {V D : Type} (ρ τ : Perm D) (G : SimpleGraph V) (v : D → V)

def OnFace (x : V) (q : Face ρ τ) : Prop :=
  ∃ d, v d = x ∧ Quotient.mk _ d = q

def graph : SimpleGraph (V ⊕ Face ρ τ) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr q => OnFace ρ τ v x q
    | .inr q, .inl x => OnFace ρ τ v x q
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

variable {ρ τ G v} [Fintype D]

theorem drawing (hp : Presentation G ρ τ v) :
    Presentation (graph ρ τ G v) (around ρ τ) (turn τ) (vertex ρ τ v) := by
  refine ⟨flat _ _ hp.flat,turn_inv hp.inv,vertex_onto _ _ hp.onto,
    orb_vertex _ _ hp.vertices,?_⟩
  rintro (x|q) (y|r) h
  · obtain ⟨d,hx,hy⟩ := hp.edges x y h
    exact ⟨old d,congrArg Sum.inl hx,congrArg Sum.inl hy⟩
  · obtain ⟨d,hx,hr⟩ := h
    exact ⟨spoke d,congrArg Sum.inl hx,congrArg Sum.inr hr⟩
  · obtain ⟨d,hy,hq⟩ := h
    exact ⟨ray d,congrArg Sum.inr hq,congrArg Sum.inl hy⟩
  · exact False.elim h

end Planar.Sweep.Stellation
end

-- Planar.SweepRimPartial
section
/-!
# Retaining selected spokes of a stellation

Every ordinary dart remains. The two slots of an omitted spoke are
fixed by the edge involution. Hence an old face splits only between
retained spokes, and each resulting face has a well-defined old face.
-/

namespace Planar.Sweep.Stellation

open Equiv Rotation Interface

variable {V D : Type} {σ τ : Perm D}

def retained (p : D → Prop) : Set (Slot D) :=
  {z | z.2 = none ∨ p z.1}

theorem stable (τ : Perm D) (p : D → Prop) : Stable (turn τ) (retained p) := by
  rintro ⟨d,_|(_|_)⟩
  · exact iff_of_true (.inl rfl) (.inl rfl)
  · change (some true = none ∨ p d) ↔ (some false = none ∨ p d)
    simp
  · change (some false = none ∨ p d) ↔ (some true = none ∨ p d)
    simp

noncomputable def partialTurn (hi : Function.Involutive τ) (p : D → Prop) :=
  keep (turn_inv hi) (stable τ p)

variable (hi : Function.Involutive τ) {p : D → Prop} {d : D}

theorem partial_inv (p : D → Prop) : Function.Involutive (partialTurn hi p) :=
  keep_inv _ _

theorem partial_flat [Fintype D] (hf : Flat σ τ) (p : D → Prop) :
    Flat (around σ τ) (partialTurn hi p) :=
  keep_flat (flat σ τ hf) _ _

@[simp] theorem partial_old (p : D → Prop) (d : D) :
    partialTurn hi p (old d) = old (τ d) :=
  keep_eq (turn_inv hi) (stable τ p) (.inl rfl)

theorem partial_spoke (h : p d) : partialTurn hi p (spoke d) = ray d :=
  keep_eq (turn_inv hi) (stable τ p) (.inr h)

theorem partial_ray (h : p d) : partialTurn hi p (ray d) = spoke d :=
  keep_eq (turn_inv hi) (stable τ p) (.inr h)

theorem partial_spoke_fixed (h : ¬ p d) : partialTurn hi p (spoke d) = spoke d :=
  keep_ne (turn_inv hi) (stable τ p) (by simp [retained,spoke,h])

theorem partial_ray_fixed (h : ¬ p d) : partialTurn hi p (ray d) = ray d :=
  keep_ne (turn_inv hi) (stable τ p) (by simp [retained,ray,h])

noncomputable abbrev walk (σ : Perm D) (hi : Function.Involutive τ) (p : D → Prop) :=
  around σ τ * partialTurn hi p

theorem walk_old (σ : Perm D) (p : D → Prop) (d : D) :
    walk σ hi p (old d) = spoke ((σ * τ) d) := by
  rw [walk,Perm.mul_apply,partial_old]
  rfl

theorem walk_spoke (σ : Perm D) (h : p d) :
    walk σ hi p (spoke d) = ray ((σ * τ)⁻¹ d) := by
  rw [walk,Perm.mul_apply,partial_spoke hi h]
  rfl

theorem walk_ray (σ : Perm D) (h : p d) : walk σ hi p (ray d) = old d := by
  rw [walk,Perm.mul_apply,partial_ray hi h]
  rfl

theorem walk_spoke_fixed (σ : Perm D) (h : ¬ p d) : walk σ hi p (spoke d) = old d := by
  rw [walk,Perm.mul_apply,partial_spoke_fixed hi h]
  rfl

theorem walk_ray_fixed (σ : Perm D) (h : ¬ p d) :
    walk σ hi p (ray d) = ray ((σ * τ)⁻¹ d) := by
  rw [walk,Perm.mul_apply,partial_ray_fixed hi h]
  rfl

end Planar.Sweep.Stellation
end

-- Planar.SweepRimProjection
section
/-!
# Sectors and their original faces

Every new face projects to a unique old face. A missing spoke leaves
the sector of the preceding ordinary dart equal to the sector of the
following one. A sector different from some other sector of its old
face must have at least two retained boundary spokes.
-/

namespace Planar.Sweep.Stellation

open Finset Demand Equiv Rotation Interface

variable {V D : Type} {σ τ : Perm D} (hi : Function.Involutive τ) {p : D → Prop}

noncomputable abbrev Sector (σ : Perm D) (hi : Function.Involutive τ) (p : D → Prop) :=
  Quotient (orb (walk σ hi p))

noncomputable abbrev sector (σ : Perm D) (hi : Function.Involutive τ) (p : D → Prop) (d : D) :
    Sector σ hi p := Quotient.mk _ (old d)

theorem projects (p : D → Prop) (a b : Slot D)
    (h : orb (walk σ hi p) a b) : orb (σ * τ) a.1 b.1 := by
  apply Quotient.exact
  refine orb_const (f := fun z : Slot D => Quotient.mk (orb (σ * τ)) z.1) ?_ a b h
  rintro ⟨d,_|(_|_)⟩
  · rw [show (d,none) = old d from rfl,walk_old]
    exact Quotient.sound (orb_apply _ _)
  · change Quotient.mk _ (walk σ hi p (spoke d)).1 = Quotient.mk _ d
    by_cases h : p d
    · rw [walk_spoke hi σ h]
      exact Quotient.sound (orb_back (σ * τ) _ _ (orb_apply _ d))
    · rw [walk_spoke_fixed hi σ h]
  · change Quotient.mk _ (walk σ hi p (ray d)).1 = Quotient.mk _ d
    by_cases h : p d
    · rw [walk_ray hi σ h]
    · rw [walk_ray_fixed hi σ h]
      exact Quotient.sound (orb_back (σ * τ) _ _ (orb_apply _ d))

noncomputable def original : Sector σ hi p → Face σ τ :=
  Quotient.lift (fun z : Slot D => Quotient.mk _ z.1)
    (fun a b h => Quotient.sound (projects hi p a b h))

theorem same_sector {d : D} (h : ¬ p ((σ * τ) d)) :
    sector σ hi p ((σ * τ) d) = sector σ hi p d := by
  have ha := orb_apply (walk σ hi p) (old d)
  rw [walk_old] at ha
  have hb := orb_apply (walk σ hi p) (spoke ((σ * τ) d))
  rw [walk_spoke_fixed hi σ h] at hb
  exact Quotient.sound ((orb _).trans hb ha)

variable [Fintype D]

theorem sector_boundary {q : Face σ τ} {r : Sector σ hi p} {d e : D}
    (hd : Quotient.mk _ d = q) (he : Quotient.mk _ e = q)
    (ha : sector σ hi p d = r) (hb : sector σ hi p e ≠ r) :
    ∃ a b, a ≠ b ∧ a ∈ Interface.changes (σ * τ) q (fun x => sector σ hi p x = r) ∧
      b ∈ Interface.changes (σ * τ) q (fun x => sector σ hi p x = r) := by
  classical
  let B := univ.filter (fun x => sector σ hi p x = r)
  have hc : Split (rim id q) B := by
    refine ⟨⟨d,mem_rim.mpr ⟨d,hd,rfl⟩,mem_filter.mpr ⟨mem_univ _,ha⟩⟩,
      e,mem_rim.mpr ⟨e,he,rfl⟩,fun h => hb (mem_filter.mp h).2⟩
  have hh := rim_changes hc
  simp only [id_eq,B,mem_filter,mem_univ,true_and] at hh
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp hh
  exact ⟨a,b,hne,ha,hb⟩

end Planar.Sweep.Stellation
end

-- Planar.SweepRimSector
section
/-!
# Access to a center corner after reserving a terminal

If at most one retained spoke on an old face goes outside J, every
sector of that face containing an ordinary dart still has access to
a J site whenever the old face met J. The new star in the sector can
therefore witness a contact without using the reserved center.
-/

namespace Planar.Sweep.Stellation

open Finset Equiv Rotation Interface

variable {V D : Type} {σ τ : Perm D} (hi : Function.Involutive τ) {p : D → Prop}
  {q : Face σ τ} {r : Sector σ hi p} {v : D → V} {d : D}

theorem sector_step :
    Quotient.mk (orb (walk σ hi p)) (spoke ((σ * τ) d)) = sector σ hi p d := by
  have ha := orb_apply (walk σ hi p) (old d)
  rw [walk_old] at ha
  exact Quotient.sound ha

variable [Fintype D]

theorem boundary_end
    (hd : d ∈ Interface.changes (σ * τ) q (fun x => sector σ hi p x = r)) :
    p ((σ * τ) d) ∧ Quotient.mk _ ((σ * τ) d) = q ∧
      (∃ z, Quotient.mk _ z = r ∧ vertex σ τ v z = Sum.inl (v ((σ * τ) d))) := by
  obtain ⟨hq,he⟩ := mem_changes.mp hd
  refine ⟨Classical.byContradiction (fun h => he (by rw [same_sector hi h])),
    (Quotient.sound (orb_apply _ _)).trans hq,?_⟩
  by_cases h : sector σ hi p d = r
  · exact ⟨_,(sector_step hi).trans h,rfl⟩
  have hn : sector σ hi p ((σ * τ) d) = r :=
    Classical.byContradiction fun h' => he (iff_of_false h h')
  exact ⟨old _,hn,rfl⟩

theorem sector_access [DecidableEq V] {J : Finset V}
    (hd : Quotient.mk _ d = q) (hj : ¬ Disjoint (rim v q) J)
    (hu : ∀ a b, Quotient.mk _ a = q → Quotient.mk _ b = q →
      p a → p b → v a ∉ J → v b ∉ J → a = b) :
    ∃ z, Quotient.mk _ z = sector σ hi p d ∧
      ∃ x ∈ J, vertex σ τ v z = Sum.inl x := by
  by_contra hn
  obtain ⟨x,hx,hJ⟩ := not_disjoint_iff.mp hj
  obtain ⟨e,he,rfl⟩ := mem_rim.mp hx
  have hh : sector σ hi p e ≠ sector σ hi p d := fun h =>
    hn ⟨old e,h,_,hJ,rfl⟩
  obtain ⟨a,b,hne,ha,hb⟩ := sector_boundary hi hd he rfl hh
  obtain ⟨h₁,ha',z,hza,hz⟩ := boundary_end (v := v) hi ha
  obtain ⟨h₂,hb',w,hwb,hw⟩ := boundary_end (v := v) hi hb
  exact hne ((σ * τ).injective (hu _ _ ha' hb' h₁ h₂
    (fun h => hn ⟨z,hza,_,h,hz⟩) (fun h => hn ⟨w,hwb,_,h,hw⟩)))

theorem uncut_sector (hq : Quotient.mk _ d = q) {e : D} (he : Quotient.mk _ e = q)
    (hp : ∀ a, Quotient.mk _ a = q → ¬ p a) :
    sector σ hi p e = sector σ hi p d := by
  by_contra hn
  obtain ⟨_,_,_,ha,_⟩ := sector_boundary hi hq he rfl hn
  obtain ⟨hh,hq',_⟩ := boundary_end (v := id) hi ha
  exact hp _ hq' hh

end Planar.Sweep.Stellation
end

-- Planar.SweepRimSectorColor
section
/-!
# Counting the ordinary changes in a sector

Give every center the same bit. If the kept spokes are monochromatic,
all dual incidences in a sector come from old ordinary darts.
-/

namespace Planar.Sweep.Stellation

open Finset Demand Equiv Rotation Interface

variable {V D : Type} {σ τ : Perm D} (hi : Function.Involutive τ)
  {v : D → V} {p : D → Prop} {W : Finset V} {b : Prop}

def shade (σ τ : Perm D) (v : D → V) (W : Finset V) (b : Prop) : Slot D → Prop :=
  Sum.elim (fun x => x ∈ W) (fun _ => b) ∘ vertex σ τ v

theorem shade_vertex (hv : ∀ a c, orb σ a c ↔ v a = v c) (W : Finset V) (b : Prop)
    (z : Slot D) : shade σ τ v W b (around σ τ z) ↔ shade σ τ v W b z := by
  unfold shade
  simp only [Function.comp_apply,(orb_vertex σ τ hv _ _).mp (orb_apply _ z)]

noncomputable abbrev sectorDual (σ : Perm D) (hi : Function.Involutive τ)
    (p : D → Prop) (v : D → V) (W : Finset V) (b : Prop) :=
  dual (partial_inv hi p) (shade σ τ v W b)

variable [Fintype D]

theorem moved_sector (hp : ∀ d, p d → (v d ∈ W ↔ b)) (σ : Perm D) (z : Slot D) :
    z ∈ moved (sectorDual σ hi p v W b) ↔
      z.2 = none ∧ ¬ (v z.1 ∈ W ↔ v (τ z.1) ∈ W) := by
  rw [sectorDual,moved_dual,ne_eq,eq_iff_iff]
  rcases z with ⟨d,_|(_|_)⟩
  · rw [show (d,none) = old d from rfl,partial_old]
    exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
  · change ¬ (v d ∈ W ↔ shade σ τ v W b (partialTurn hi p (spoke d))) ↔
      some false = none ∧ _
    by_cases h : p d
    · rw [partial_spoke hi h]
      exact iff_of_false (fun h' => h' (hp d h)) (by simp)
    · rw [partial_spoke_fixed hi h]
      exact iff_of_false (fun h' => h' Iff.rfl) (by simp)
  · change ¬ (b ↔ shade σ τ v W b (partialTurn hi p (ray d))) ↔
      some true = none ∧ _
    by_cases h : p d
    · rw [partial_ray hi h]
      exact iff_of_false (fun h' => h' (hp d h).symm) (by simp)
    · rw [partial_ray_fixed hi h]
      exact iff_of_false (fun h' => h' Iff.rfl) (by simp)

noncomputable def sectorChanges (v : D → V) (W : Finset V) (r : Sector σ hi p) :
    Finset D := by
  classical
  exact univ.filter (fun d => sector σ hi p d = r ∧ ¬ (v d ∈ W ↔ v (τ d) ∈ W))

theorem mem_sectorChanges {r : Sector σ hi p} {d : D} :
    d ∈ sectorChanges hi v W r ↔ sector σ hi p d = r ∧ ¬ (v d ∈ W ↔ v (τ d) ∈ W) := by
  classical
  simp [sectorChanges]

theorem sector_degree (hp : ∀ d, p d → (v d ∈ W ↔ b)) (r : Sector σ hi p) :
    degree (walk σ hi p) (sectorDual σ hi p v W b) r = (sectorChanges hi v W r).card := by
  classical
  have he : corners (walk σ hi p) (sectorDual σ hi p v W b) r =
      (sectorChanges hi v W r).image old := by
    ext z
    rw [mem_corners,moved_sector hi hp,mem_image]
    constructor
    · rintro ⟨⟨hz,he⟩,hr⟩
      rcases z with ⟨d,o⟩
      change o = none at hz
      subst o
      exact ⟨d,(mem_sectorChanges hi).mpr ⟨hr,he⟩,rfl⟩
    · rintro ⟨d,hd,rfl⟩
      obtain ⟨hr,he⟩ := (mem_sectorChanges hi).mp hd
      exact ⟨⟨rfl,he⟩,hr⟩
  rw [degree,he,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

end Planar.Sweep.Stellation
end

-- Planar.SweepRimLabels
section
/-!
# Bounding the rank by chosen labels

It suffices to assign each end of a crossing edge a label in its
monochromatic component. An unlabelled component was already a
component before restriction, so it cancels from the rank. This
also takes care of isolated centers with no retained spokes.
-/

namespace Planar.Sweep.Interface

open Finset Equiv Rotation

variable {D I : Type} {σ τ : Perm D} (hi : Function.Involutive τ) (c : D → Prop)
  {f : I → D}

theorem unlabelled (hs : ∀ d ∈ crossing τ c, ∃ i, conn σ (primal hi c) d (f i))
    {a b : D} (ha : ¬ ∃ i, conn σ (primal hi c) a (f i))
    (h : conn σ τ a b) : conn σ (primal hi c) a b := by
  let R := conn σ (primal hi c)
  let p := fun d => R a d
  have he (d : D) (hd : p d) : p (τ d) := by
    have hn : d ∈ (crossing τ c)ᶜ := by
      intro hh
      obtain ⟨i,hi⟩ := hs d hh
      exact ha ⟨i,R.trans hd hi⟩
    have ht := edge_in_conn σ (primal hi c) d
    rw [primal,keep_eq _ _ hn] at ht
    exact R.trans hd (R.symm ht)
  have hv (d : D) : p (σ d) = p d := by
    have h := vert_in_conn σ (primal hi c) d
    exact propext ⟨fun h' => R.trans h' h,fun h' => R.trans h' (R.symm h)⟩
  have hh (d : D) : p (τ d) = p d :=
    propext ⟨fun h => hi d ▸ he _ h,he d⟩
  exact (conn_const hv hh _ _ h).mp (R.refl a)

variable [Fintype I] [Fintype D]

theorem labelled_rank (hs : ∀ d ∈ crossing τ c, ∃ i, conn σ (primal hi c) d (f i)) :
    comps σ (primal hi c) - comps σ τ ≤ Fintype.card I := by
  classical
  let R := conn σ (primal hi c)
  let g : I ⊕ Quotient (conn σ τ) → Quotient R :=
    Sum.elim (fun i => Quotient.mk _ (f i)) (fun q => Quotient.mk _ q.out)
  have hg : Function.Surjective g := by
    intro q
    induction q using Quotient.inductionOn with
    | _ d =>
      by_cases h : ∃ i, R d (f i)
      · obtain ⟨i,hi⟩ := h
        exact ⟨.inl i,Quotient.sound (R.symm hi)⟩
      · let r := Quotient.mk (conn σ τ) d
        have hr : conn σ τ r.out d := Quotient.exact (Quotient.out_eq r)
        exact ⟨.inr r,Quotient.sound (R.symm (unlabelled hi c hs h ((conn σ τ).symm hr)))⟩
  have hh := Fintype.card_le_of_surjective _ hg
  rw [Fintype.card_sum,← Nat.card_eq_fintype_card (α := Quotient R),
    ← Nat.card_eq_fintype_card (α := Quotient (conn σ τ))] at hh
  exact Nat.sub_le_iff_le_add.mpr hh

theorem labelled_bound (hf : Flat σ τ) (hv : ∀ d, c (σ d) ↔ c d)
    (hs : ∀ d ∈ crossing τ c, ∃ i, conn σ (primal hi c) d (f i)) :
    branchDegree (σ * τ) (dual hi c) ≤ 4 * Fintype.card I :=
  (binary hf hi c hv).2.trans (Nat.mul_le_mul_left _ (labelled_rank hi c hs))

end Planar.Sweep.Interface
end

-- Planar.SweepRimTags
section
/-!
# Monochromatic component labels at the ordinary sites

The site label is the connected component in the monochromatic
restriction of the partially stellated drawing. A retained center
joins all its incident selected sites. Ordinary edges of either
color join their endpoints whenever both have the same color.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation Interface

variable {V D I : Type} [DecidableEq V] {es : Edges V}
  {X Y K : Finset V} {x y : V} {f : V → I}

theorem Spans.constant (hc : Spans es X) (hx : x ∈ X) (hy : y ∈ X)
    (he : ∀ e ∈ es, e.1 ∈ X → e.2 ∈ X → f e.1 = f e.2) : f x = f y := by
  classical
  by_contra hn
  let B := X.filter (fun a => f a = f x)
  have hh : Split X B :=
    ⟨⟨x,hx,mem_filter.mpr ⟨hx,rfl⟩⟩,y,hy,fun h => hn (mem_filter.mp h).2.symm⟩
  obtain ⟨e,he',hh',hs⟩ := hc.split_edge hh
  have ha := hh' (mem_insert_self ..)
  have hb := hh' (mem_insert_of_mem (mem_singleton_self _))
  exact (split_pair ..).mp hs (by simp [B,ha,hb,he e he' ha hb])

namespace Stellation

variable [Fintype D] {σ τ : Perm D} {v : D → V} (h : RotationMap es σ τ v)
  (p : D → Prop) (W : Finset V) (b : Prop)

noncomputable abbrev colorConn :=
  conn (around σ τ) (primal (partial_inv h.inv p) (shade σ τ v W b))

noncomputable def tag (x : V) : Quotient (colorConn h p W b) :=
  Quotient.mk _ (old (h.onto x).choose)

omit [DecidableEq V] in
theorem old_tag (d : D) : Quotient.mk (colorConn h p W b) (old d) = tag h p W b (v d) := by
  apply Quotient.sound
  apply orb_in_conn
  apply (orb_vertex σ τ h.vertices ..).mpr
  exact congrArg Sum.inl (h.onto (v d)).choose_spec.symm

omit [DecidableEq V] in
theorem same_tag (e : V × V) (he : e ∈ es)
    (hh : e.1 ∈ W ↔ e.2 ∈ W) : tag h p W b e.1 = tag h p W b e.2 := by
  by_cases hn : e.1 = e.2
  · rw [hn]
  obtain ⟨d,hx,hy⟩ := h.edges e.1 e.2 ⟨hn,.inl he⟩
  have hm : old d ∈ (crossing (partialTurn h.inv p) (shade σ τ v W b))ᶜ := by
    intro ht
    apply ht
    rw [partial_old]
    change (v d ∈ W) = (v (τ d) ∈ W)
    rw [hx,hy]
    exact propext hh
  rw [← hx,← hy,← old_tag,← old_tag]
  apply Quotient.sound
  have ha := edge_in_conn (around σ τ) (primal (partial_inv h.inv p) (shade σ τ v W b)) (old d)
  rw [primal,keep_eq _ _ hm,partial_old] at ha
  exact (colorConn h p W b).symm ha

omit [DecidableEq V] in
theorem spoke_tag {d : D} (hd : p d) (hb : v d ∈ W ↔ b) :
    tag h p W b (v d) = Quotient.mk _ (ray d) := by
  rw [← old_tag]
  have hm : spoke d ∈ (crossing (partialTurn h.inv p) (shade σ τ v W b))ᶜ := by
    intro ht
    apply ht
    rw [partial_spoke _ hd]
    exact propext hb
  have ha := edge_in_conn (around σ τ) (primal (partial_inv h.inv p) (shade σ τ v W b)) (spoke d)
  rw [primal,keep_eq _ _ hm,partial_spoke _ hd] at ha
  apply Quotient.sound
  exact (colorConn h p W b).trans (vert_in_conn _ _ (spoke d))
    ((colorConn h p W b).symm ha)

end Stellation

end Planar.Sweep
end

-- Planar.FilterTies
section
/-!
# Components used in a comparison of proposals

We join a uniform terminal part on every regular face, including
uncharged faces. A regular face missed by the true contour has just
one available sector. It may join all its active sites if uniform.
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

noncomputable def grounds (r : Shape α D) (φ : Perm D) (v : D → α)
    (A : Finset α) (q : Face φ) :=
  if r.live φ q then (rim v q ∩ A) \ r.L else rim v q ∩ A

lemma grounds_iff (hb : q ∉ B) (hd : face (σ * τ) d = q) :
    v d ∈ grounds r (σ * τ) v A q ↔ v d ∈ A ∧ ¬ r.future (σ * τ) v B d := by
  have hh : v d ∈ rim v q := mem_rim.mpr ⟨d,hd,rfl⟩
  by_cases hl : r.live (σ * τ) q
  · simp [grounds,hl,hh,r.future_iff hd hl hb]
  simp [grounds,Shape.future,hd,hl,hh]

lemma grounds_rim : grounds r (σ * τ) v A q ⊆ rim v q := by
  unfold grounds
  split
  · exact sdiff_subset.trans inter_subset_left
  exact inter_subset_left

lemma grounds_active : grounds r (σ * τ) v A q ⊆ A := by
  unfold grounds
  split
  · exact sdiff_subset.trans inter_subset_right
  exact inter_subset_right

def Joinable (σ τ : Perm D) (v : D → α) (B : Finset (Face (σ * τ)))
    (r t : Shape α D) (A : Finset α) (q : Face (σ * τ)) :=
  q ∉ B ∧ (t.slots (σ * τ) v q).One (grounds r (σ * τ) v A q)

inductive Tie (σ τ : Perm D) (v : D → α) (B : Finset (Face (σ * τ)))
    (r t : Shape α D) (A : Finset α) : α → α → Prop where
  | edge {d : D} : d ∉ r.marks → d ∉ t.marks →
      Tie σ τ v B r t A (v d) (v (τ d))
  | face {q : Face (σ * τ)} {x y : α} : Joinable σ τ v B r t A q →
      x ∈ grounds r (σ * τ) v A q → y ∈ grounds r (σ * τ) v A q → Tie σ τ v B r t A x y

variable [Fintype α]

noncomputable def ties (σ τ : Perm D) (v : D → α) (B : Finset (Face (σ * τ)))
    (r t : Shape α D) (A : Finset α) : Edges α :=
  (univ.filter (fun p : α × α => Tie σ τ v B r t A p.1 p.2)).toList

lemma mem_ties {e : α × α} :
    e ∈ ties σ τ v B r t A ↔ Tie σ τ v B r t A e.1 e.2 := by simp [ties]

abbrev Piece (σ τ : Perm D) (v : D → α) (B : Finset (Face (σ * τ)))
    (r t : Shape α D) (A C : Finset α) :=
  Component (ties σ τ v B r t A) C A

lemma Piece.closed_edge (h : Piece σ τ v B r t A C) (ht : Tie σ τ v B r t A x y)
    (hx : x ∈ C) (hy : y ∈ A) : y ∈ C := by
  by_contra hn
  exact h.closed ⟨(x,y),mem_ties.mpr ht,.inl ⟨hx,mem_sdiff.mpr ⟨hy,hn⟩⟩⟩

lemma Piece.face (h : Piece σ τ v B r t A C) (hs : Joinable σ τ v B r t A q)
    (hh : ¬ Disjoint (grounds r (σ * τ) v A q) C) :
    grounds r (σ * τ) v A q ⊆ C := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hh
  exact fun _ hy => h.closed_edge (.face hs hx hy) hx' (grounds_active hy)

end Planar.Sweep.Filter
end

-- Planar.MachineFilterFaces
section
/-!
# Lives, slots and eligible sites at the corners of a face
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

open Sweep.Filter Sweep.Interface

theorem marked (hr : Can x (fun i => h.shapeCode i (r i))) (ha : Can x (fun i => h.darts.code i (a i))) :
    Decides x (fun i => a i ∈ (r i).marks) :=
  h.darts.ask (fun i => (· ∈ (r i).marks)) (h.shape_iff.mp hr).2 id a (Can.refl x) ha

theorem live (hr : Can x (fun i => h.shapeCode i (r i))) (hq : Can x (fun i => h.faces.code i (q i))) :
    Decides x (fun i => (r i).live (σ i * τ i) (q i)) := by
  let F := h.darts
  have he := h.faces.eq Sigma.fst (a := fun u : Σ i, D i => face (σ u.1 * τ u.1) u.2)
    (b := fun u => q u.1) h.faceOf (F.lift hq)
  exact F.ex (fun i a => a ∈ (r i).marks ∧ face (σ i * τ i) a = q i)
    ((h.shape_iff.mp hr).2.and he)

theorem future (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ha : Can x (fun i => h.darts.code i (a i))) :
    Decides x (fun i => (r i).future (σ i * τ i) (v i) (B i) (a i)) := by
  have hq := h.faceOf.call id a (Can.refl x) ha
  have hl := h.sites.member (S := fun i => (r i).L) (a := fun i => v i (a i))
    (h.shape_iff.mp hr).1 (h.site.call id a (Can.refl x) ha)
  exact hl.and ((h.live hr hq).and (h.faces.member hb hq).neg)

theorem rimCode (hq : Can x (fun i => h.faces.code i (q i))) :
    Can x (fun i => h.sites.subsetCode i (rim (v i) (q i))) := by
  apply (h.darts.imageSet h.sites (f := v) (U := fun i => corners i (q i)) h.site hq).congr
  intro i
  apply congrArg (h.sites.subsetCode i)
  ext w
  simp only [Finset.mem_image,mem_corners,mem_rim]

theorem ground (hr : Can x (fun i => h.shapeCode i (r i)))
    (hs : Can x (fun i => h.sites.subsetCode i (A i))) (hq : Can x (fun i => h.faces.code i (q i))) :
    Can x (fun i => h.sites.subsetCode i (grounds (r i) (σ i * τ i) (v i) (A i) (q i))) := by
  have ha := h.sites.inter (h.rimCode hq) hs
  have hl := h.sites.diff ha (h.shape_iff.mp hr).1
  apply ((h.live hr hq).ite hl ha).congr
  intro i
  simp only [grounds,apply_ite (h.sites.subsetCode i)]

theorem one (hr : Can x (fun i => h.shapeCode i (r i)))
    (hs : Can x (fun i => h.sites.subsetCode i (A i))) (hq : Can x (fun i => h.faces.code i (q i))) :
    Decides x (fun i => ((r i).slots (σ i * τ i) (v i) (q i)).One (A i)) := by
  have hu := h.rimCode hq
  have hl := (h.shape_iff.mp hr).1
  have ha := h.sites.subset hs (h.sites.diff hu hl)
  have hc := h.sites.subset hs (h.sites.inter hu hl)
  apply ((h.live hr hq).imp (ha.or hc)).congr
  intro i
  by_cases hh : (r i).live (σ i * τ i) (q i) <;>
    simp [Shape.slots,splitSlots,Local.Test.Slots.One,hh]

theorem joinable (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i)))
    (hs : Can x (fun i => h.sites.subsetCode i (A i))) (hq : Can x (fun i => h.faces.code i (q i))) :
    Decides x (fun i => Joinable (σ i) (τ i) (v i) (B i) (r i) (t i) (A i) (q i)) :=
  (h.faces.member hb hq).neg.and (h.one ht (h.ground hr hs hq) hq)

end Planar.Stack.FilterAccess
end

-- Planar.FilterWords
section
/-!
# Choosing a branching initialSegment for each distinct word
-/

namespace Planar.Sweep.Words
open Finset
open scoped Classical

variable {α : Type*} {A : Finset (List α)} {p q r u v w : List α} {a b x y : α} {m n : ℕ}

lemma cons_prefix (a : α) (h : u <+: v) : a :: u <+: a :: v := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨w,rfl⟩

theorem divergence (h : ¬ u <+: v) (h' : ¬ v <+: u) :
    ∃ p a b, a ≠ b ∧ p ++ [a] <+: u ∧ p ++ [b] <+: v := by
  induction u generalizing v with
  | nil => exact (h (List.nil_prefix)).elim
  | cons a u ih =>
    cases v with
    | nil => exact (h' (List.nil_prefix)).elim
    | cons b v =>
      by_cases he : a = b
      · subst b
        obtain ⟨p,x,y,hn,h₁,h₂⟩ := ih (v := v) (fun hh => h (cons_prefix a hh))
          (fun hh => h' (cons_prefix a hh))
        exact ⟨a :: p,x,y,hn,cons_prefix a h₁,cons_prefix a h₂⟩
      exact ⟨[],a,b,he,⟨u,rfl⟩,⟨v,rfl⟩⟩

theorem divergence_after (hu : w <+: u) (hv : w <+: v)
    (h : ¬ u <+: v) (h' : ¬ v <+: u) :
    ∃ p a b, w <+: p ∧ a ≠ b ∧ p ++ [a] <+: u ∧ p ++ [b] <+: v := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨v,rfl⟩ := hv
  rw [List.prefix_append_right_inj] at h h'
  obtain ⟨p,x,y,hn,h₁,h₂⟩ := divergence h h'
  refine ⟨w ++ p,x,y,List.prefix_append _ _,hn,?_,?_⟩
  · rwa [List.append_assoc,List.prefix_append_right_inj]
  rwa [List.append_assoc,List.prefix_append_right_inj]

def Antichain (A : Finset (List α)) :=
  ∀ ⦃u v⦄, u ∈ A → v ∈ A → u <+: v → u = v

def Splits (A R : Finset (List α)) :=
  ∀ ⦃p a b u v⦄, u ∈ A → v ∈ A → a ≠ b → p ++ [a] <+: u → p ++ [b] <+: v →
    p ++ [a] ∈ R ∨ p ++ [b] ∈ R

theorem prefix_bound {R : Finset (List α)}
    (ha : Antichain A) (hr : Splits A R) (hn : [] ∈ R) : A.card ≤ R.card := by
  have hh (u : A) : ∃ w ∈ R, w <+: u.val ∧ ∀ v ∈ R, v <+: u.val → v.length ≤ w.length := by
    let B := R.filter (· <+: u.val)
    have hne : B.Nonempty := ⟨[],mem_filter.mpr ⟨hn,List.nil_prefix⟩⟩
    obtain ⟨w,hw,hmax⟩ := B.exists_max_image List.length hne
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
    exact ⟨w,h₁,h₂,fun v hv hl => hmax v (mem_filter.mpr ⟨hv,hl⟩)⟩
  choose f hf hg hu using hh
  let g : A → R := fun u => ⟨f u,hf u⟩
  have hi : Function.Injective g := by
    intro u v he
    apply Subtype.ext
    by_contra hn
    have he' : f u = f v := congrArg Subtype.val he
    obtain ⟨p,a,b,hp,hn',hx,hy⟩ := divergence_after (hg u) (he'.symm ▸ hg v)
      (fun h => hn (ha u.property v.property h)) (fun h => hn (ha v.property u.property h).symm)
    have hl := hp.length_le
    rcases hr u.property v.property hn' hx hy with hh | hh
    · have h₁ := hu u _ hh hx
      simp only [List.length_append,List.length_singleton] at h₁
      omega
    have h₂ := hu v _ hh hy
    simp only [List.length_append,List.length_singleton,← he'] at h₂
    omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hi

end Planar.Sweep.Words
end

-- Planar.FilterBranches
section
/-!
# Recording turns with a later alternative at the same initialSegment
-/

namespace Planar.Sweep.Words
open Finset
open scoped Classical

variable {α : Type*} {A : Finset (List α)} {p q r u v w : List α} {a b x y : α} {m n : ℕ}

def Appears (A : Finset (List α)) (p : List α) := ∃ w ∈ A, p <+: w

abbrev Later (α : Type*) := List α → α → α → Prop
abbrev Clash (α : Type*) := List α → α → List α → α → Prop

inductive Events (R : Clash α) : ℕ → List α → List α → Prop
| zero (u v : List α) : Events R 0 u v
| next {m : ℕ} {u v p q : List α} {x y : α} :
    Events R m p q → R p x q y → p ++ [x] <+: u → q ++ [y] <+: v → Events R (m+1) u v

structure Regular (A : Finset (List α)) (f : Later α) (R : Clash α) : Prop where
  unique : ∀ ⦃p q x⦄, Appears A (p ++ [x]) → Appears A (q ++ [x]) → p <+: q → p = q
  order : ∀ ⦃p x y⦄, Appears A (p ++ [x]) → Appears A (p ++ [y]) → x ≠ y →
    f p x y ∨ f p y x
  separate : ∀ ⦃p q x a b⦄, p ≠ q → Appears A (p ++ [x]) → Appears A (q ++ [x]) →
    Appears A (p ++ [a]) → Appears A (q ++ [b]) → f p x a → f q x b →
    R p a q x ∨ R p x q b

variable {f : Later α} {R : Clash α} {B : Finset (List α)}

noncomputable def branches (A : Finset (List α)) (f : Later α) (x : α) : Finset (List α) :=
  (A.biUnion fun w => (range (w.length+1)).image (fun n => w.take n)).filter fun p =>
    Appears A (p ++ [x]) ∧ ∃ a, Appears A (p ++ [a]) ∧ f p x a

lemma mem_branches : p ∈ branches A f x ↔ Appears A (p ++ [x]) ∧
    ∃ a, Appears A (p ++ [a]) ∧ f p x a := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨w,hw,hp⟩ := h.1
  have ht := (List.prefix_append p [x]).trans hp
  exact mem_biUnion.mpr ⟨w,hw,mem_image.mpr
    ⟨p.length,mem_range.mpr (Nat.lt_succ_of_le ht.length_le),(List.prefix_iff_eq_take.mp ht).symm⟩⟩

lemma Appears.earlier (h : Appears A (p ++ [x])) : Appears A p := by
  obtain ⟨w,hw,hp⟩ := h
  exact ⟨w,hw,(List.prefix_append ..).trans hp⟩

lemma Regular.shorter (h : Regular A f R) (hs : ∀ p ∈ B, Appears A p) :
    Regular B f R := by
  have he {p} (hp : Appears B p) : Appears A p := by
    obtain ⟨w,hw,hh⟩ := hp
    obtain ⟨v,hv,hh'⟩ := hs w hw
    exact ⟨v,hv,hh.trans hh'⟩
  exact ⟨fun _ _ _ hp hq => h.unique (he hp) (he hq),
    fun _ _ _ hp hq => h.order (he hp) (he hq),
    fun _ _ _ _ _ hn hp hq hx hy => h.separate hn (he hp) (he hq) (he hx) (he hy)⟩

lemma Regular.branch (h : Regular A f R) (x : α) :
    Regular (branches A f x) f R ∧ Antichain (branches A f x) :=
  ⟨h.shorter (fun _ hp => (mem_branches.mp hp).1.earlier),
    fun _ _ hp hq => h.unique (mem_branches.mp hp).1 (mem_branches.mp hq).1⟩

def Limited (A : Finset (List α)) (R : Clash α) (m : ℕ) :=
  ∀ ⦃u v⦄, u ∈ A → v ∈ A → u ≠ v → ¬ Events R m u v

lemma Regular.lower (h : Regular A f R) (hc : Limited A R (m+1))
    (x : α) : Limited (branches A f x) R m := by
  intro p q hp hq hn he
  obtain ⟨hel,a,ha',hf⟩ := mem_branches.mp hp
  obtain ⟨her,b,hb',hg⟩ := mem_branches.mp hq
  have hi {a b : α} (hu : Appears A (p ++ [a])) (hv : Appears A (q ++ [b]))
      (hw : R p a q b) : False := by
    obtain ⟨u,hu,h₁⟩ := hu
    obtain ⟨v,hv,h₂⟩ := hv
    apply hc hu hv _ (.next he hw h₁ h₂)
    rintro rfl
    rcases List.prefix_or_prefix_of_prefix ((List.prefix_append p [a]).trans h₁)
        ((List.prefix_append q [b]).trans h₂) with hh|hh
    · exact hn (h.unique hel her hh)
    exact hn (h.unique her hel hh).symm
  exact (h.separate hn hel her ha' hb' hf hg).elim (hi ha' her) (hi hel hb')

end Planar.Sweep.Words
end

-- Planar.FilterCount
section
/-!
# A polynomial bound for a family of distinct words
-/

namespace Planar.Sweep.Words
open Finset
open scoped Classical

variable {α : Type*} {A : Finset (List α)} {p q r u v w : List α} {a b x y : α} {m n : ℕ}
variable {f : Later α} {R : Clash α} [Fintype α]

theorem Regular.count (h : Regular A f R) (ha : Antichain A) (hc : Limited A R m) :
    A.card ≤ (Fintype.card α + 1)^m := by
  induction m generalizing A with
  | zero =>
    rw [pow_zero]
    exact card_le_one.mpr (fun x hx y hy => by_contra fun hn => hc hx hy hn (.zero _ _))
  | succ m ih =>
    let B : α → Finset (List α) := fun x => (branches A f x).image (fun p => p ++ [x])
    let C := (univ : Finset α).biUnion B
    have hu (x) : (B x).card ≤ (Fintype.card α + 1)^m :=
      card_image_le.trans (ih (h.branch x).1 (h.branch x).2 (h.lower hc x))
    have hb : C.card ≤ Fintype.card α * (Fintype.card α + 1)^m := by
      simpa only [card_univ] using card_biUnion_le_card_mul univ B _ (fun x _ => hu x)
    have hw : Splits A (insert [] C) := by
      intro p a b u v hu hv hn hp hq
      have ha' : Appears A (p ++ [a]) := ⟨_,hu,hp⟩
      have hb' : Appears A (p ++ [b]) := ⟨_,hv,hq⟩
      rcases h.order ha' hb' hn with hg|hg
      · exact .inl (mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr
          ⟨p,mem_branches.mpr ⟨ha',b,hb',hg⟩,rfl⟩⟩))
      exact .inr (mem_insert_of_mem (mem_biUnion.mpr ⟨b,mem_univ _,mem_image.mpr
        ⟨p,mem_branches.mpr ⟨hb',a,ha',hg⟩,rfl⟩⟩))
    have hl := (prefix_bound ha hw (mem_insert_self ..)).trans (card_insert_le _ _)
    have hm : 0 < (Fintype.card α + 1)^m := Nat.pow_pos (Nat.succ_pos _)
    rw [pow_succ',Nat.add_mul,Nat.one_mul]
    omega

end Planar.Sweep.Words
end

-- Planar.FilterArcs
section
/-!
# Inclusion of two intervals of a cyclic order
-/

namespace Planar.Sweep.Words
open Finset Equiv Rotation
open scoped Classical

variable {D : Type} [DecidableEq D] {φ τ : Perm D} {a b d e x y z : D}
  {p q r u v w : List D} {A : Finset (List D)} {m n : ℕ}

def Arc (φ : Perm D) (x y : D) : Prop := x ≠ y ∧ orb φ x y

theorem Arc.symm (h : Arc φ x y) : Arc φ y x := ⟨h.1.symm,(orb _).symm h.2⟩

theorem Arc.same (h : Arc φ x y) (ha : Sector φ x y a) : orb φ a x :=
  (orb _).trans (sub_orb h.2 _ _ ha) ((orb _).symm h.2)

variable [Finite D]

theorem Arc.earlier (h : Arc φ x y) (hb : Arc φ x b) (ha : Sector φ x y b)
    (hz : Sector φ x b z) : Sector φ x y z := by
  have hc := (orb_iff_nat φ y x).mp h.symm.2
  have he := (orb_iff_nat φ b x).mp hb.symm.2
  have hn : z ≠ x := fun h' => separated hb.1 hb.2 (h' ▸ hz)
  obtain ⟨i,hi,hi'⟩ := (sector_iff_rank h.1 hb.1.symm hc).mp ha
  obtain ⟨j,hj,hj'⟩ := (sector_iff_rank hb.1 hn he).mp hz
  exact (sector_iff_rank h.1 hn hc).mpr ⟨j,hj.trans ((Nat.find_min' he hi').trans hi),hj'⟩

theorem Arc.later (h : Arc φ x y) (hb : Arc φ b y) (ha : Sector φ x y b)
    (hz : Sector φ b y z) : Sector φ x y z := by
  have hu := (orb _).trans hb.2 h.symm.2
  have hw := (orb _).trans (hb.same hz) hu
  have hk : Sector φ y b x := by
    have hg : x ≠ b := fun he => separated h.1 h.2 (he.symm ▸ ha)
    exact (sector_exchange h.1.symm hb.1.symm hg h.2 hb.2).mpr
      ((sector_flip h.1 h.2 hu).mp ha)
  apply (sector_flip h.1 h.2 hw).mpr
  exact fun hs => (sector_flip hb.1 hb.2 (hb.same hz)).mp hz
    (hb.symm.earlier h.symm hk hs)

theorem Arc.compare (h : Arc φ x y) (h' : Arc φ x z) (hne : y ≠ z) :
    Sector φ x y z ∨ Sector φ x z y :=
  or_iff_not_imp_right.mpr (sector_exchange h'.1 h.1 hne.symm h'.symm.2 h.symm.2).mpr

theorem Arc.compare_end (h : Arc φ x y) (h' : Arc φ z y) (hne : x ≠ z) :
    Sector φ x y z ∨ Sector φ z y x := by
  have ho := (orb _).trans h'.2 h.symm.2
  have ho' := (orb _).symm ho
  rw [sector_flip h.1 h.2 ho,sector_flip h'.1 h'.2 ho',
    sector_exchange h'.1.symm h.1.symm hne.symm h'.2 h.2]
  tauto

end Planar.Sweep.Words
end

-- Planar.FilterVisit
section
/-!
# Internal visits and runs of nested intervals

P is the future part of a regular visited face and empty on other faces.
Travel is opposite to the face rotation. In the rotation order the
future part begins after the exit x and ends at the reversal of a.
-/

namespace Planar.Sweep.Words
open Finset Equiv Rotation
open scoped Classical

variable {D : Type} [DecidableEq D] {φ τ : Perm D} {a b d e x y z : D}
  {p q r u v w : List D} {A : Finset (List D)} {m n : ℕ}

variable {P Q : D → Prop}

structure Visit (φ τ : Perm D) (P : D → Prop) (a x : D) : Prop where
  same : orb φ x (τ a)
  left : ¬ P x
  first : P (φ x)
  last : P (τ a)
  right : ¬ P (φ (τ a))
  single : ∀ z, orb φ z x → z ≠ x → z ≠ τ a → (P z ↔ P (φ z))

omit [DecidableEq D] in
lemma Visit.arc (h : Visit φ τ P a x) : Arc φ x (τ a) :=
  ⟨fun he => h.left (he.symm ▸ h.last),h.same⟩

lemma Visit.sector (h : Visit φ τ P a x) (hz : orb φ z x) :
    P z ↔ Sector φ x (τ a) z := by
  let r := φ * swap x (τ a)
  have hc : ∀ c u, orb φ c x → orb r u c → P u = P c := by
    intro c u he hu
    refine orb_const_at P r ?_ hu
    intro b hb
    have hh := (orb φ).trans (sub_orb h.same _ _ hb) he
    rw [show r b = φ (swap x (τ a) b) from rfl]
    by_cases h₁ : b = x
    · subst b
      rw [swap_apply_left]
      exact propext (iff_of_false h.right h.left)
    by_cases h₂ : b = τ a
    · subst b
      rw [swap_apply_right]
      exact propext (iff_of_true h.first h.last)
    rw [swap_apply_of_ne_of_ne h₁ h₂]
    exact propext (h.single _ hh h₁ h₂).symm
  constructor
  · intro hn
    exact (either_sector h.same hz).resolve_left
      (fun hh => h.left ((hc x z ((orb _).refl _) hh).mp hn))
  exact fun hs => (hc (τ a) z h.arc.symm.2 hs).mpr h.last

def Inside (φ : Perm D) (P Q : D → Prop) (x : D) :=
  ∀ z, orb φ z x → Q z → P z

structure Overlap (φ τ : Perm D) (P Q : D → Prop) (a x b y : D) : Prop where
  outer : Visit φ τ P a x
  inner : Visit φ τ Q b y
  shared : orb φ x y
  inside : Inside φ P Q x

inductive Narrow (φ τ : Perm D) (P Q : D → Prop) : D → Prop where
  | start {a x b y : D} :
    Overlap φ τ P Q a x b y → a ≠ b → Narrow φ τ P Q y
  | follow {a x y : D} :
    Overlap φ τ P Q a x a y → Narrow φ τ P Q a → Narrow φ τ P Q y

def Witness (φ τ : Perm D) (P Q : D → Prop) (y : D) : Prop :=
  Narrow φ τ P Q y ∧ P y

end Planar.Sweep.Words
end

-- Planar.MachineFilterVisit
section
/-!
# Detecting visits and contained intervals by bounded quantification
-/

namespace Planar.Sweep.Words
open Equiv Rotation
variable {D : Type} {φ τ : Perm D} {a x b y : D}
    {P Q : D → Prop}

theorem visit_iff : Visit φ τ P a x ↔
    orb φ x (τ a) ∧ ¬ P x ∧ P (φ x) ∧ P (τ a) ∧ ¬ P (φ (τ a)) ∧
      ∀ z, orb φ z x → z ≠ x → z ≠ τ a → (P z ↔ P (φ z)) :=
  ⟨fun h => ⟨h.same,h.left,h.first,h.last,h.right,h.single⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩⟩

theorem overlap_iff : Overlap φ τ P Q a x b y ↔
    Visit φ τ P a x ∧ Visit φ τ Q b y ∧ orb φ x y ∧ Inside φ P Q x :=
  ⟨fun h => ⟨h.outer,h.inner,h.shared,h.inside⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

end Planar.Sweep.Words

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

open Sweep.Filter Sweep.Words
variable {c z : ∀ i, D i}

theorem visit (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i)))
    (ha : Can x (fun i => h.darts.code i (a i))) (hb' : Can x (fun i => h.darts.code i (b i))) :
    Decides x (fun i => Sweep.Words.Visit (σ i * τ i) (τ i)
      ((r i).future (σ i * τ i) (v i) (B i)) (a i) (b i)) := by
  let e := h.darts
  let F := fun i => (r i).future (σ i * τ i) (v i) (B i)
  have hc := h.turn.call id a (Can.refl x) ha
  have h₁ := h.orbit hb' hc
  have h₂ := (h.future hb hr hb').neg
  have h₃ := h.future hb hr (h.next.call id b (Can.refl x) hb')
  have h₄ := h.future hb hr hc
  have h₅ := (h.future hb hr (h.next.call id (fun i => τ i (a i)) (Can.refl x) hc)).neg
  let g := h.pull Sigma.fst e.outer
  have h₆ : Decides x (fun i =>
      ∀ z, orb (σ i * τ i) z (b i) → z ≠ b i → z ≠ τ i (a i) → (F i z ↔ F i ((σ i * τ i) z))) := by
    apply e.all (fun i z =>
      orb (σ i * τ i) z (b i) → z ≠ b i → z ≠ τ i (a i) → (F i z ↔ F i ((σ i * τ i) z)))
    have he := g.orbit (a := Sigma.snd) (b := fun u => b u.1) e.var (e.lift hb')
    have hj := g.darts.eq id (a := Sigma.snd) (b := fun u => b u.1) e.var (e.lift hb')
    have hk := g.darts.eq id (a := Sigma.snd) (b := fun u => τ u.1 (a u.1)) e.var (e.lift hc)
    have hu := g.future (r := fun u => r u.1) (B := fun u => B u.1)
      (a := Sigma.snd) (e.lift hb) (e.lift hr) e.var
    have hv := g.future (r := fun u => r u.1) (B := fun u => B u.1)
      (a := fun u => (σ u.1 * τ u.1) u.2) (e.lift hb) (e.lift hr) h.next
    exact he.imp (hj.neg.imp (hk.neg.imp (hu.iff hv)))
  exact (h₁.and (h₂.and (h₃.and (h₄.and (h₅.and h₆))))).congr (fun _ => visit_iff.symm)

theorem inside (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i)))
    (ha : Can x (fun i => h.darts.code i (a i))) :
    Decides x (fun i => Inside (σ i * τ i)
      ((r i).future (σ i * τ i) (v i) (B i)) ((t i).future (σ i * τ i) (v i) (B i)) (a i)) := by
  let e := h.darts
  let g := h.pull Sigma.fst e.outer
  have he := g.orbit (a := Sigma.snd) (b := fun u => a u.1) e.var (e.lift ha)
  have hu := g.future (r := fun u => r u.1) (B := fun u => B u.1)
    (a := Sigma.snd) (e.lift hb) (e.lift hr) e.var
  have hv := g.future (r := fun u => t u.1) (B := fun u => B u.1)
    (a := Sigma.snd) (e.lift hb) (e.lift ht) e.var
  exact e.all (fun i z => orb (σ i * τ i) z (a i) → (t i).future (σ i * τ i) (v i) (B i) z →
    (r i).future (σ i * τ i) (v i) (B i) z) (he.imp (hv.imp hu))

theorem overlap (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i)))
    (ha : Can x (fun i => h.darts.code i (a i))) (hb' : Can x (fun i => h.darts.code i (b i)))
    (hc : Can x (fun i => h.darts.code i (c i))) (hd : Can x (fun i => h.darts.code i (d i))) :
    Decides x (fun i => Overlap (σ i * τ i) (τ i)
      ((r i).future (σ i * τ i) (v i) (B i)) ((t i).future (σ i * τ i) (v i) (B i))
      (a i) (b i) (c i) (d i)) :=
  ((h.visit hb hr ha hb').and ((h.visit hb ht hc hd).and
    ((h.orbit hb' hd).and (h.inside hb hr ht hb')))).congr (fun _ => overlap_iff.symm)

end Planar.Stack.FilterAccess
end

-- Planar.FilterAhead
section
/-!
# Which of two predecessors goes farther

A letter is an oriented crossing from old to future. On a common
exit x we compare the lengths of the two future intervals after x.
If they coincide, repeat at the preceding common letter.
-/

namespace Planar.Sweep.Words
open Finset Equiv Rotation
open scoped Classical

variable {D : Type} [DecidableEq D] {φ τ : Perm D} {a b d e x y z : D}
  {p q r u v w : List D} {A : Finset (List D)} {m n : ℕ}

inductive Ahead (φ τ : Perm D) : List D → List D → D → Prop where
  | start {p q : List D} {a b x : D} : a ≠ b → Sector φ x (τ a) (τ b) →
      Ahead φ τ (p ++ [a]) (q ++ [b]) x
  | step {p q : List D} {a x : D} : Ahead φ τ p q a →
      Ahead φ τ (p ++ [a]) (q ++ [a]) x

def farther (φ τ : Perm D) (p : List D) (x y : D) : Prop :=
  ∃ q a, p = q ++ [a] ∧ Arc φ x (τ a) ∧ Sector φ x (τ a) y ∧ y ≠ τ a

def mismatch (φ τ : Perm D) (p : List D) (x : D) (q : List D) (y : D) : Prop :=
  Ahead φ τ p q x ∧ farther φ τ q x y

def conflict (φ τ : Perm D) (p : List D) (x : D) (q : List D) (y : D) : Prop :=
  mismatch φ τ p x q y ∨ mismatch φ τ q y p x

structure Aligned (A : Finset (List D)) (φ τ : Perm D) : Prop where
  simple : ∀ w ∈ A, w.Nodup
  first : ∀ ⦃x y⦄, Appears A [x] → Appears A [y] → x = y
  last : ∀ ⦃p x q y⦄, p ++ [x] ∈ A → q ++ [y] ∈ A → x = y
  unique : ∀ ⦃p q x⦄, Appears A (p ++ [x]) → Appears A (q ++ [x]) → p <+: q → p = q
  turn : ∀ ⦃p a x⦄, Appears A ((p ++ [a]) ++ [x]) → Arc φ x (τ a)

theorem Aligned.fresh (h : Aligned A φ τ) (hp : Appears A (p ++ [x])) :
    x ∉ p := by
  obtain ⟨w,hw,hp⟩ := hp
  have hn := (h.simple w hw).sublist hp.sublist
  exact fun ha => (List.nodup_append.mp hn).2.2 x ha x (List.mem_singleton_self _) rfl

theorem Aligned.beginning (h : Aligned A φ τ)
    (hp : Appears A (p ++ [x])) (hq : Appears A [x]) : p = [] := by
  cases p with
  | nil => rfl
  | cons a p =>
    obtain ⟨w,hw,hh⟩ := hp
    have ha : Appears A [a] := ⟨_,hw,(show [a] <+: a :: p ++ [x] from ⟨p ++ [x],rfl⟩).trans hh⟩
    exact (h.fresh (p := a :: p) (x := x) ⟨_,hw,hh⟩ (List.mem_cons.mpr (.inl (h.first hq ha)))).elim

end Planar.Sweep.Words
end

-- Planar.FilterAheadOrder
section
/-!
# The branch comparison for oriented words
-/

namespace Planar.Sweep.Words
open Finset Equiv Rotation
open scoped Classical

variable {D : Type} [DecidableEq D] {φ τ : Perm D} {a b d e x y z : D}
  {p q r u v w : List D} {A : Finset (List D)} {m n : ℕ}

variable [Finite D]

theorem Aligned.predecessors (h : Aligned A φ τ)
    (hp : Appears A (p ++ [x])) (hq : Appears A (q ++ [x])) (hn : p ≠ q) :
    Ahead φ τ p q x ∨ Ahead φ τ q p x := by
  induction p using List.reverseRecOn generalizing q x with
  | nil => exact (hn (h.beginning hq hp).symm).elim
  | append_singleton p a ih =>
    induction q using List.reverseRecOn with
    | nil => exact (hn (h.beginning hp hq)).elim
    | append_singleton q b =>
      by_cases he : a = b
      · subst b
        exact (ih hp.earlier hq.earlier (fun he => hn (he ▸ rfl))).imp Ahead.step Ahead.step
      exact ((h.turn hp).compare (h.turn hq) (τ.injective.ne he)).imp
        (Ahead.start he) (Ahead.start (Ne.symm he))

theorem Aligned.regular (h : Aligned A φ τ) :
    Regular A (farther φ τ) (conflict φ τ) := by
  refine ⟨h.unique,?_,?_⟩
  · intro p x y hx hy hn
    induction p using List.reverseRecOn with
    | nil => exact (hn (h.first hx hy)).elim
    | append_singleton p a =>
      exact ((h.turn hx).compare_end (h.turn hy) hn).imp
        (fun ha => ⟨p,a,rfl,h.turn hx,ha,(h.turn hy).1⟩)
        (fun ha => ⟨p,a,rfl,h.turn hy,ha,(h.turn hx).1⟩)
  intro p q x a b hn hp hq _ _ ha hb
  exact (h.predecessors hp hq hn).elim
    (fun hh => .inr (.inl ⟨hh,hb⟩)) (fun hh => .inl (.inr ⟨hh,ha⟩))

omit [Finite D] [DecidableEq D] in
theorem Aligned.antichain (h : Aligned A φ τ) (h₀ : [] ∉ A) : Antichain A := by
  intro u v hu hv hp
  induction u using List.reverseRecOn with
  | nil => exact (h₀ hu).elim
  | append_singleton p x =>
    induction v using List.reverseRecOn with
    | nil => exact (h₀ hv).elim
    | append_singleton q y =>
      have he := h.last hu hv
      subst y
      have hpu : Appears A (p ++ [x]) := ⟨_,hu,List.prefix_refl _⟩
      have hpv : Appears A (q ++ [x]) := ⟨_,hv,List.prefix_refl _⟩
      rcases List.prefix_or_prefix_of_prefix ((List.prefix_append p [x]).trans hp)
          (List.prefix_append q [x]) with he|he
      · rw [h.unique hpu hpv he]
      rw [h.unique hpv hpu he]

end Planar.Sweep.Words
end

-- Planar.FilterNarrow
section
/-!
# From a comparison of prefixes to a nested interval on the rival path
-/

namespace Planar.Sweep.Words
open Finset Equiv Rotation
open scoped Classical

variable {D : Type} [DecidableEq D] {φ τ : Perm D} {a b d e x y z : D}
  {p q r u v w : List D} {A : Finset (List D)} {m n : ℕ}

variable {P Q : D → Prop}
variable [Finite D]

omit [Finite D] in
lemma farther.last (h : farther φ τ (q ++ [b]) x y) :
    Arc φ x (τ b) ∧ Sector φ x (τ b) y := by
  obtain ⟨p,a,he,ha,hs,_⟩ := h
  have hh : b = a := by simpa using congrArg List.getLast? he
  subst a
  exact ⟨ha,hs⟩

theorem overlap (ho : Visit φ τ P a x) (hi : Visit φ τ Q b y)
    (ht : Sector φ x (τ a) (τ b)) (hf : x = y ∨ farther φ τ (q ++ [b]) x y) :
    Overlap φ τ P Q a x b y ∧ (farther φ τ (q ++ [b]) x y → P y) := by
  have ha : Arc φ x (τ b) := hf.elim (fun h => h.symm ▸ hi.arc) (fun h => h.last.1)
  have he := (orb _).trans ha.2 hi.arc.symm.2
  refine ⟨⟨ho,hi,he,?_⟩,fun h => (ho.sector ((orb _).symm he)).mpr
    (ho.arc.earlier ha ht h.last.2)⟩
  intro z hz hq
  have hk := (hi.sector ((orb _).trans hz he)).mp hq
  apply (ho.sector hz).mpr
  apply ho.arc.earlier ha ht
  rcases hf with rfl | hf
  · exact hk
  exact ha.later hi.arc hf.last.2 hk

def Travel (φ τ : Perm D) (P : D → Prop) (u : List D) :=
  ∀ ⦃p a x⦄, (p ++ [a]) ++ [x] <+: u → Visit φ τ P a x

omit [DecidableEq D] [Finite D] in
theorem Travel.initialSegment (h : Travel φ τ P u) (hh : w <+: u) : Travel φ τ P w :=
  fun _ _ _ hp => h (hp.trans hh)

theorem Ahead.narrow (h : Ahead φ τ p q x) (hu : Travel φ τ P (p ++ [x]))
    (hv : Travel φ τ Q (q ++ [y])) (hf : x = y ∨ farther φ τ q x y) :
    Narrow φ τ P Q y ∧ (farther φ τ q x y → P y) := by
  induction h generalizing y with
  | @start p q a b x hn ht =>
    obtain ⟨hh,hp⟩ := overlap (hu (List.prefix_refl _)) (hv (List.prefix_refl _)) ht hf
    exact ⟨.start hh hn,hp⟩
  | @step p q a x _ ih =>
    have ho := hu (List.prefix_refl _)
    have hi := hv (List.prefix_refl _)
    obtain ⟨hh,hp⟩ := overlap ho hi ((orb _).refl _) hf
    have hh' := ih (hu.initialSegment (List.prefix_append _ _)) (hv.initialSegment (List.prefix_append _ _))
      (.inl rfl)
    exact ⟨.follow hh hh'.1,hp⟩

theorem mismatch.witness (h : mismatch φ τ p x q y) (hu : Travel φ τ P (p ++ [x]))
    (hv : Travel φ τ Q (q ++ [y])) : Witness φ τ P Q y := by
  obtain ⟨hs,hp⟩ := h.1.narrow hu hv (.inr h.2)
  exact ⟨hs,hp h.2⟩

end Planar.Sweep.Words
end

-- Planar.FilterClashes
section
/-!
# Counting disagreements at distinct exits
-/

namespace Planar.Sweep.Words
open Finset Equiv Rotation
open scoped Classical

variable {D : Type} [DecidableEq D] {φ τ : Perm D} {a b d e x y z : D}
  {p q r u v w : List D} {A : Finset (List D)} {m n : ℕ}

variable {P Q : D → Prop}
variable [Fintype D]

noncomputable def clashes (φ τ : Perm D) (P Q : D → Prop) : Finset D :=
  univ.filter (Witness φ τ P Q)

lemma mem_clashes : x ∈ clashes φ τ P Q ↔ Witness φ τ P Q x := by
  simp [clashes]

omit [Fintype D] in
lemma card_part {C : Finset D} (h : p ++ [x] <+: u) :
    (C ∩ p.toFinset).card ≤ (C ∩ u.toFinset).card := by
  exact card_le_card (inter_subset_inter Subset.rfl (fun a ha =>
    List.mem_toFinset.mpr (h.subset (List.mem_append_left _ (List.mem_toFinset.mp ha)))))

omit [Fintype D] in
lemma card_step {C : Finset D} (h : p ++ [x] <+: u) (hu : u.Nodup) (hx : x ∈ C) :
    (C ∩ p.toFinset).card < (C ∩ u.toFinset).card := by
  have hn := hu.sublist h.sublist
  have h₁ : x ∉ p := fun ha => (List.nodup_append.mp hn).2.2 x ha x (List.mem_singleton_self _) rfl
  have hh : insert x (C ∩ p.toFinset) ⊆ C ∩ u.toFinset := by
    refine insert_subset (mem_inter.mpr ⟨hx,List.mem_toFinset.mpr
      (h.subset (List.mem_append_right _ (List.mem_singleton_self _)))⟩) ?_
    exact inter_subset_inter Subset.rfl fun _ ha =>
      List.mem_toFinset.mpr (h.subset (List.mem_append_left _ (List.mem_toFinset.mp ha)))
  have ht := card_le_card hh
  rw [card_insert_of_notMem (by simp [h₁])] at ht
  exact ht

theorem Events.bound (h : Events (conflict φ τ) n u v)
    (hu : Travel φ τ P u) (hv : Travel φ τ Q v) (hs : u.Nodup) (ht : v.Nodup) :
    n ≤ (clashes φ τ Q P ∩ u.toFinset).card + (clashes φ τ P Q ∩ v.toFinset).card := by
  induction h with
  | zero => exact Nat.zero_le _
  | @next n u v p q x y _ hh h₁ h₂ ih =>
    have hp := (List.prefix_append p [x]).trans h₁
    have hq := (List.prefix_append q [y]).trans h₂
    have hk := ih (hu.initialSegment hp) (hv.initialSegment hq) (hs.sublist hp.sublist) (ht.sublist hq.sublist)
    rcases hh with hh | hh
    · have ha := card_part (C := clashes φ τ Q P) h₁
      have hb := card_step h₂ ht (mem_clashes.mpr
        (hh.witness (hu.initialSegment h₁) (hv.initialSegment h₂)))
      omega
    · have ha := card_part (C := clashes φ τ P Q) h₂
      have hb := card_step h₁ hs (mem_clashes.mpr
        (hh.witness (hv.initialSegment h₂) (hu.initialSegment h₁)))
      omega

theorem Aligned.bound (h : Aligned A φ τ) (h₀ : [] ∉ A)
    (h₁ : ∀ u ∈ A, ∃ P, Travel φ τ P u ∧
      ∀ v ∈ A, ∃ Q, Travel φ τ Q v ∧ (clashes φ τ P Q).card ≤ n ∧
        (clashes φ τ Q P).card ≤ n) :
    A.card ≤ (Fintype.card D + 1)^(2*n+1) := by
  apply h.regular.count (h.antichain h₀)
  intro u v hu hv _ he
  obtain ⟨P,hp,hh⟩ := h₁ _ hu
  obtain ⟨Q,hq,hc,hd⟩ := hh _ hv
  have hk := (he.bound hp hq (h.simple _ hu) (h.simple _ hv)).trans
    (Nat.add_le_add ((card_le_card inter_subset_left).trans hd)
      ((card_le_card inter_subset_left).trans hc))
  omega

end Planar.Sweep.Words
end

-- Planar.MachineFilterNarrow
section
/-!
# Computing chains of nested visits by table saturation
-/

namespace Planar.Sweep.Words
open Equiv Rotation Stack
variable {D : Type} {φ τ : Perm D} {a x b y : D}
    {P Q : D → Prop}

def narrowStep (φ τ : Perm D) (P Q R : D → Prop) (y : D) : Prop :=
  (∃ z : D × D × D, Overlap φ τ P Q z.1 z.2.1 z.2.2 y ∧ z.1 ≠ z.2.2) ∨
    ∃ z : D × D, Overlap φ τ P Q z.1 z.2 z.1 y ∧ R z.1

theorem narrow_mono (φ τ : Perm D) (P Q : D → Prop) : Monotone (narrowStep φ τ P Q) := by
  intro R S h y hy
  exact hy.imp_right (fun ⟨z,hz,hz'⟩ => ⟨z,hz,h _ hz'⟩)

theorem narrow_sat (φ τ : Perm D) (P Q : D → Prop) :
    Sat (narrowStep φ τ P Q) = Narrow φ τ P Q := by
  funext y
  apply propext
  constructor
  · intro h
    apply h (Narrow φ τ P Q)
    rintro a (⟨z,hz,hn⟩|⟨z,hz,hr⟩)
    · exact .start hz hn
    · exact .follow hz hr
  · intro h R hr
    induction h with
    | @start a x b y hh hn => exact hr y (.inl ⟨(a,x,b),hh,hn⟩)
    | @follow a x y hh _ ih => exact hr y (.inr ⟨(a,x),hh,ih⟩)

end Planar.Sweep.Words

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

open Sweep.Filter Sweep.Words
variable {c z : ∀ i, D i}

theorem narrowStep (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i)))
    (ha : Can x (fun i => h.darts.code i (a i)))
    {R : ∀ i, D i → Prop} (hu : Can x (fun i => h.darts.table i (R i))) :
    Decides x (fun i => Words.narrowStep (σ i * τ i) (τ i)
      ((r i).future (σ i * τ i) (v i) (B i)) ((t i).future (σ i * τ i) (v i) (B i))
      (R i) (a i)) := by
  let f := h.darts
  let F := fun i => (r i).future (σ i * τ i) (v i) (B i)
  let H := fun i => (t i).future (σ i * τ i) (v i) (B i)
  refine Decides.or ?_ ?_
  · let e := f.product (f.product f)
    let g := h.pull Sigma.fst e.outer
    have hz : Can e.bind (fun u =>
        pair (f.code u.1 u.2.1) (pair (f.code u.1 u.2.2.1) (f.code u.1 u.2.2.2))) := e.var
    have he := g.overlap (B := fun u => B u.1) (r := fun u => r u.1) (t := fun u => t u.1)
      (a := fun u => u.2.1) (b := fun u => u.2.2.1) (c := fun u => u.2.2.2) (d := fun u => a u.1)
      (e.lift hb) (e.lift hr) (e.lift ht) hz.fst hz.snd.fst hz.snd.snd (e.lift ha)
    have hn := g.darts.eq id (a := fun u : Σ i, D i × D i × D i => u.2.1)
      (b := fun u => u.2.2.2) hz.fst hz.snd.snd
    exact e.ex (fun i z => Overlap (σ i * τ i) (τ i) (F i) (H i) z.1 z.2.1 z.2.2 (a i)
      ∧ z.1 ≠ z.2.2) (he.and hn.neg)
  · let e := f.product f
    let g := h.pull Sigma.fst e.outer
    have hz : Can e.bind (fun u => pair (f.code u.1 u.2.1) (f.code u.1 u.2.2)) := e.var
    have he := g.overlap (B := fun u => B u.1) (r := fun u => r u.1) (t := fun u => t u.1)
      (a := fun u => u.2.1) (b := fun u => u.2.2) (c := fun u => u.2.1) (d := fun u => a u.1)
      (e.lift hb) (e.lift hr) (e.lift ht) hz.fst hz.snd hz.fst (e.lift ha)
    have hn := f.lookup (arg := Sigma.fst) (p := fun u : Σ i, D i × D i => R u.1)
      (a := fun u => u.2.1) (e.lift hu) hz.fst
    exact e.ex (fun i z => Overlap (σ i * τ i) (τ i) (F i) (H i) z.1 z.2 z.1 (a i) ∧ R i z.1)
      (he.and hn)

end Planar.Stack.FilterAccess
end

-- Planar.MachineFilterClashes
section
/-!
# Counting distinct exits of chains of nested visits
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

open Sweep.Filter Sweep.Words
variable {c z : ∀ i, D i}

theorem narrow (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i))) :
    Can x (fun i => h.darts.table i (Narrow (σ i * τ i) (τ i)
      ((r i).future (σ i * τ i) (v i) (B i)) ((t i).future (σ i * τ i) (v i) (B i)))) := by
  let f := h.darts
  let R := fun i => Words.narrowStep (σ i * τ i) (τ i)
      ((r i).future (σ i * τ i) (v i) (B i)) ((t i).future (σ i * τ i) (v i) (B i))
  let g := h.pull Update.arg f.updateOuter
  have hh := g.narrowStep (B := fun u => B u.arg) (r := fun u => r u.arg) (t := fun u => t u.arg)
    (a := Update.cell) (R := Update.old)
    (f.updateOuter.trans (hb.reindex Update.arg))
    (f.updateOuter.trans (hr.reindex Update.arg))
    (f.updateOuter.trans (ht.reindex Update.arg)) f.updateCell f.updateOld
  apply (f.saturate R (fun i => narrow_mono ..) hh).congr
  intro i
  exact congrArg (f.table i) (narrow_sat ..)

theorem clashSet (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i))) :
    Can x (fun i => h.darts.subsetCode i (clashes (σ i * τ i) (τ i)
      ((r i).future (σ i * τ i) (v i) (B i)) ((t i).future (σ i * τ i) (v i) (B i)))) := by
  let e := h.darts
  let g := h.pull Sigma.fst e.outer
  have hf := g.future (r := fun u => r u.1) (B := fun u => B u.1)
    (a := Sigma.snd) (e.lift hb) (e.lift hr) e.var
  have hn := (e.table_iff (fun i => Narrow (σ i * τ i) (τ i)
      ((r i).future (σ i * τ i) (v i) (B i)) ((t i).future (σ i * τ i) (v i) (B i)))).mp (h.narrow hb hr ht)
  exact e.collectSet _ ((hn.and hf).congr (fun _ => mem_clashes.symm))

theorem clashes (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i))) :
    Can x (fun i => unary (Words.clashes (σ i * τ i) (τ i)
      ((r i).future (σ i * τ i) (v i) (B i)) ((t i).future (σ i * τ i) (v i) (B i))).card) :=
  h.darts.card (h.clashSet hb hr ht)

end Planar.Stack.FilterAccess
end

-- Planar.MachineShore
section
/-!
# Components and ordinary-edge reachability

A component is calculated from any one of its sites. The proof uses
the cut characterization of connectedness, so it applies to either
orientation of the listed edges and to lists containing repetitions.
-/

namespace Planar.Stack.Shore
open Planar.Demand Planar.Sweep Finset Relation
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V}
    {D S : Finset V} {a b : V}

def link (es : Edges V) (S : Finset V) (a b : V) :=
  a ∈ S ∧ b ∈ S ∧ ((a,b) ∈ es ∨ (b,a) ∈ es)

noncomputable def region (es : Edges V) (S : Finset V) (a : V) :=
  univ.filter (ReflTransGen (link es S) a)

omit [DecidableEq V] in
theorem mem_region : b ∈ region es S a ↔ ReflTransGen (link es S) a b := by
  simp [region]

omit [DecidableEq V] in
theorem reached (es : Edges V) (S : Finset V) (a : V) : a ∈ region es S a :=
  mem_region.mpr .refl

omit [DecidableEq V] in
theorem subset (es : Edges V) (ha : a ∈ S) : region es S a ⊆ S := by
  intro b hb
  have ht := mem_region.mp hb
  cases ht with
  | refl => exact ha
  | tail _ hl => exact hl.2.1

theorem closed (es : Edges V) (ha : a ∈ S) :
    ¬ Links es (region es S a) (S \ region es S a) := by
  rintro ⟨⟨b,c⟩,he,h|h⟩
  · obtain ⟨hr,hs⟩ := h
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hs
    exact hn (mem_region.mpr ((mem_region.mp hr).tail ⟨subset es ha hr,hc,.inl he⟩))
  · obtain ⟨hr,hs⟩ := h
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hs
    exact hn (mem_region.mpr ((mem_region.mp hr).tail ⟨subset es ha hr,hb,.inr he⟩))

theorem eq (h : Component es D S) (ha : a ∈ D) : region es S a = D := by
  refine Subset.antisymm ?_ (h.connected.trapped h.subset (closed es (h.subset ha))
    ⟨a,ha,reached es S a⟩)
  intro b hb
  have ht := mem_region.mp hb
  clear hb
  induction ht with
  | refl => exact ha
  | @tail b c _ hl ih =>
    by_contra hn
    obtain ⟨_,hc,he|he⟩ := hl
    · exact h.closed ⟨(b,c),he,.inl ⟨ih,mem_sdiff.mpr ⟨hc,hn⟩⟩⟩
    · exact h.closed ⟨(c,b),he,.inr ⟨ih,mem_sdiff.mpr ⟨hc,hn⟩⟩⟩

theorem component (es : Edges V) (ha : a ∈ S) : Component es (region es S a) S := by
  obtain ⟨E,he,h⟩ := (spans_singleton es a).component (singleton_nonempty a)
    (singleton_subset_iff.mpr ha)
  rw [eq he (h (mem_singleton_self _))]
  exact he

theorem spans_iff (es : Edges V) (S : Finset V) :
    Spans es S ↔ ∀ a ∈ S, region es S a = S := by
  constructor
  · intro h a ha
    exact Subset.antisymm (subset es ha)
      (h.trapped Subset.rfl (closed es ha) ⟨a,ha,reached ..⟩)
  · intro h
    by_cases hn : S.Nonempty
    · obtain ⟨a,ha⟩ := hn
      have hc := (component es ha).connected
      rw [h a ha] at hc
      exact hc
    · exact fun _ ht h' => (hn (h'.mono ht.1)).elim

end Planar.Stack.Shore
end

-- Planar.MachineShoreAccess
section
/-!
# Access to components

Computing components needs just an adjacency test. In particular a
semantically defined edge list may have no computable order.
-/

namespace Planar.Stack.Domain
open Planar.Demand Planar.Sweep
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    {d : Domain x V} {es : ∀ i, Edges (V i)} {S T : ∀ i, Finset (V i)}
    {a b : ∀ i, V i}

def Adjacency (d : Domain x V) (es : ∀ i, Edges (V i)) :=
  Decides (d.product d).bind (fun u => u.2 ∈ es u.1)

theorem adjacency (d : Domain x V) (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i))) :
    d.Adjacency es := by
  let e := d.product d
  exact Decides.mem (repr := fun u : Σ i, V i × V i => Cut.Hyper.edgeCode d u.1)
    (l := fun u => es u.1) (a := fun u => u.2) (fun u => e.inj u.1) e.var (e.lift he)

namespace Adjacency

theorem call (h : d.Adjacency es) (arg : Y → X) (v w : ∀ j, V (arg j))
    (hx : Can y (fun j => x (arg j))) (hv : Can y (fun j => d.code (arg j) (v j)))
    (hw : Can y (fun j => d.code (arg j) (w j))) :
    Decides y (fun j => (v j,w j) ∈ es (arg j)) :=
  (d.product d).ask (fun i z => z ∈ es i) h arg (fun j => (v j,w j)) hx (hv.pair hw)

theorem pull (h : d.Adjacency es) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    (d.pull arg hx).Adjacency (fun j => es (arg j)) := by
  let e := (d.product d).pull arg hx
  have hc : Can e.bind (fun u => pair (d.code (arg u.1) u.2.1) (d.code (arg u.1) u.2.2)) := e.var
  exact h.call (fun u : Σ j, V (arg j) × V (arg j) => arg u.1) (fun u => u.2.1) (fun u => u.2.2) (e.lift hx) hc.fst hc.snd

theorem link (h : d.Adjacency es) (hs : Can x (fun i => d.subsetCode i (S i))) :
    Decides (d.product d).bind (fun u => Shore.link (es u.1) (S u.1) u.2.1 u.2.2) := by
  let e := d.product d
  have hc : Can e.bind (fun u => pair (d.code u.1 u.2.1) (d.code u.1 u.2.2)) := e.var
  have ha := d.memberOf Sigma.fst (a := fun u : Σ i, V i × V i => u.2.1)
    (S := fun u => S u.1) (e.lift hs) hc.fst
  have hb := d.memberOf Sigma.fst (a := fun u : Σ i, V i × V i => u.2.2)
    (S := fun u => S u.1) (e.lift hs) hc.snd
  have hr := h.call Sigma.fst (fun u : Σ i, V i × V i => u.2.2) (fun u => u.2.1)
    e.outer hc.snd hc.fst
  exact ha.and (hb.and (Decides.or h hr))

variable [∀ i, Fintype (V i)]

theorem region (h : d.Adjacency es) (hs : Can x (fun i => d.subsetCode i (S i)))
    (ha : Can x (fun i => d.code i (a i))) :
    Can x (fun i => d.subsetCode i (Shore.region (es i) (S i) (a i))) := by
  apply (d.reach (fun i => Shore.link (es i) (S i)) a ha (h.link hs)).congr
  intro i
  exact congrArg (d.table i) (funext fun _ => propext Shore.mem_region.symm)

variable [∀ i, DecidableEq (V i)]

theorem spans (h : d.Adjacency es) (hs : Can x (fun i => d.subsetCode i (S i))) :
    Decides x (fun i => Spans (es i) (S i)) := by
  let e := d.pull Sigma.fst d.outer
  have hr := (h.pull Sigma.fst d.outer).region
    (S := fun u : Σ i, V i => S u.1) (a := Sigma.snd) (d.lift hs) d.var
  have ht := e.eqSet (S := fun u : Σ i, V i => Shore.region (es u.1) (S u.1) u.2)
    (T := fun u => S u.1) hr (d.lift hs)
  exact (d.all (fun i a => a ∈ S i → Shore.region (es i) (S i) a = S i)
    ((d.has hs).imp ht)).congr (fun _ => (Shore.spans_iff ..).symm)

end Adjacency
end Planar.Stack.Domain
end

-- Planar.MachineShoreList
section
/-!
# Listing the components of a moving group

The list order comes solely from the machine domain. Each component
occurs once, even when it contains many possible starting sites.
-/

namespace Planar.Stack.Domain
open Planar.Demand Planar.Sweep
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    {d : Domain x V} {es : ∀ i, Edges (V i)} {S T : ∀ i, Finset (V i)}
    {a b : ∀ i, V i}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

noncomputable def regions (d : Domain x V) (i : X) (es : Edges (V i)) (S : Finset (V i)) :=
  ((d.selected i (· ∈ S)).map (Shore.region es S)).dedup

theorem mem_regions (d : Domain x V) (i : X) (es : Edges (V i)) (S D : Finset (V i)) :
    D ∈ d.regions i es S ↔ Component es D S := by
  rw [regions,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨a,h,rfl⟩
    exact Shore.component _ ((d.mem_selected ..).mp h)
  · intro h
    obtain ⟨a,ha⟩ := h.nonempty
    exact ⟨a,(d.mem_selected ..).mpr (h.subset ha),Shore.eq h ha⟩

theorem Adjacency.list (h : d.Adjacency es) (hs : Can x (fun i => d.subsetCode i (S i))) :
    Can x (fun i => pack (d.subsetCode i) (d.regions i (es i) (S i))) := by
  let l := fun i => d.selected i (· ∈ S i)
  have hl : Can x (fun i => pack (d.code i) (l i)) := hs
  have he := h.pull (fun u : Entry l => u.arg) (Can.outer x d.code l)
  have hr := he.region (S := fun u : Entry l => S u.arg) (a := Entry.val)
    (hs.inEntry d.code l) (Can.item x d.code l)
  exact (hl.mapList d.subsetCode (fun i => Shore.region (es i) (S i)) hr).dedup d.subsetCode_injective

theorem Adjacency.forallComponent (h : d.Adjacency es)
    (hs : Can x (fun i => d.subsetCode i (S i))) (p : ∀ i, Finset (V i) → Prop)
    (test : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (D : ∀ j, Finset (V (arg j))),
      Can y (fun j => x (arg j)) → Can y (fun j => d.subsetCode (arg j) (D j)) →
      (∀ j, Component (es (arg j)) (D j) (S (arg j))) → Decides y (fun j => p (arg j) (D j))) :
    Decides x (fun i => ∀ ⦃D⦄, Component (es i) D (S i) → p i D) := by
  let l := fun i => d.regions i (es i) (S i)
  have ht := test (fun u : Entry l => u.arg) Entry.val (Can.outer x d.subsetCode l)
    (Can.item x d.subsetCode l) (fun u => (d.mem_regions ..).mp u.mem)
  exact (Decides.forall_mem (h.list hs) p ht).congr (fun i => by simp [mem_regions])

end Planar.Stack.Domain
end

-- Planar.MachineRounds
section
/-!
# Relational rounds with a time-dependent invariant

Both the state and the set of allowable next states may change in every
round. Only the states themselves have to fit a common polynomial. A single
step machine, called on the previous state and the counter, may use larger
polynomial scratch space.
-/

namespace Planar.Stack
open scoped Classical
open Planar.Stack.Bound
variable {X : Type} {x : X → Word} {A : X → Type}

theorem Produces.rounds (f : ∀ i, A i → Word) (k : X → ℕ)
    (ok : ∀ i, ℕ → A i → Prop)
    (hk : Can x (fun i => unary (k i)))
    (init : Produces x f (fun i => ok i 0))
    (space : ∃ p : Bound, ∀ i t, t ≤ k i → ∀ a, ok i t a → (f i a).length ≤ p (x i).length)
    (step : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (t : Y → ℕ) (a : ∀ j, A (arg j)),
      Can y (fun j => x (arg j)) → Can y (fun j => unary (t j)) →
      Can y (fun j => f (arg j) (a j)) → (∀ j, t j < k (arg j)) →
      (∀ j, ok (arg j) (t j) (a j)) →
      Produces y (fun j => f (arg j)) (fun j => ok (arg j) (t j + 1))) :
    Produces x f (fun i => ok i (k i)) := by
  obtain ⟨start,hs,h₀⟩ := init
  let T := {u : Σ i, ℕ × A i // u.2.1 < k u.1 ∧ ok u.1 u.2.1 u.2.2}
  let source := fun u : T => pair (x u.val.1) (pair (unary u.val.2.1) (f u.val.1 u.val.2.2))
  have hc := Can.refl source
  unfold source at hc
  obtain ⟨b,hb,hb'⟩ := step (fun u : T => u.val.1) (fun u => u.val.2.1)
    (fun u => u.val.2.2) hc.fst hc.snd.fst hc.snd.snd
    (fun u => u.property.1) (fun u => u.property.2)
  let run (i : X) : ℕ → A i := Nat.rec (start i) (fun t a =>
    if h : t < k i ∧ ok i t a then b ⟨⟨i,t,a⟩,h⟩ else start i)
  have adv (i t) (h : t < k i ∧ ok i t (run i t)) :
      run i (t+1) = b ⟨⟨i,t,run i t⟩,h⟩ := dif_pos h
  have inv (i t) (ht : t ≤ k i) : ok i t (run i t) := by
    induction t with
    | zero => exact h₀ i
    | succ t ih =>
      rw [adv i t ⟨ht,ih (Nat.le_of_succ_le ht)⟩]
      exact hb' ⟨⟨i,t,run i t⟩,ht,ih (Nat.le_of_succ_le ht)⟩
  let s := fun i t => pair (x i) (pair (unary t) (f i (run i t)))
  have final : Can x (fun i => s i (k i)) := by
    refine Can.repeatN k s hk ((Can.refl x).pair ((Can.const x (unary 0)).pair hs)) ?_ ?_
    · apply ((hc.fst.pair ((hc.snd.fst.cons true).pair hb)).reindex
        (fun u : Tick k => (⟨⟨u.arg,u.time,run u.arg u.time⟩,
          u.valid,inv _ _ u.valid.le⟩ : T))).congr
      intro u
      simp only [s,adv _ _ ⟨u.valid,inv _ _ u.valid.le⟩]
      rfl
    · obtain ⟨p,hp⟩ := space
      obtain ⟨q,hq⟩ := hk.unary_bound
      refine ⟨2 * size + 2 * q + p + 2,?_⟩
      intro i t ht
      simp only [s,length_pair,length_unary,eval_add,eval_num,eval_mul,eval_size]
      have := hp i t ht _ (inv i t ht)
      have := hq i
      omega
  unfold s at final
  exact ⟨fun i => run i (k i),final.snd.snd,fun i => inv i _ le_rfl⟩

end Planar.Stack
end

-- Planar.MachineGainRounds
section
/-!
# The polynomial crossing table

The table is a list of movement lists. The count of rounds need only
dominate the ranks in the crossing induction. The bound on the number
of rows applies to retained orders, independently of temporary offers.
-/

namespace Planar.Stack.Domain
open Planar.Stack.Bound
variable {X : Type} {x : X → Word} {A : X → Type} (d : Domain x A)

noncomputable def orderCode (i : X) := pack (d.subsetCode i)
noncomputable def prefixCode (i : X) := pack (d.orderCode i)

variable [∀ i, Fintype (A i)]

theorem order_space :
    ∃ p : Bound, ∀ i (l : List (Finset (A i))), l.length ≤ Fintype.card (A i) →
      (d.orderCode i l).length ≤ p (x i).length := by
  obtain ⟨b,hb⟩ := d.listed.length
  obtain ⟨n,hn⟩ := d.count.unary_bound
  refine ⟨n * (2 * b + 1),?_⟩
  intro i l hl
  have ht := Pack.upper (d.subsetCode i) l (b (x i).length)
    (fun Y _ => (d.table_le i _).trans (hb i))
  exact ht.trans (Nat.mul_le_mul_right _ (hl.trans (hn i)))

def sweepRounds (A : Type) [Fintype A] := (Fintype.card A)^2 / 4 + 1

include d in
theorem sweepCount : Can x (fun i => unary (sweepRounds (A i))) := by
  simpa only [sweepRounds,pow_two] using ((d.count.unary_mul d.count).divide 4 (by decide)).plus 1

theorem crossingRounds (ok : ∀ i, ℕ → List (List (Finset (A i))) → Prop)
    (init : ∀ i, ok i 0 [])
    (rows : ∃ q : Bound, ∀ i t, t ≤ sweepRounds (A i) → ∀ B, ok i t B → B.length ≤ q (x i).length)
    (width : ∀ i t, t ≤ sweepRounds (A i) → ∀ B, ok i t B → ∀ l ∈ B,
      l.length ≤ Fintype.card (A i))
    (step : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (t : Y → ℕ)
      (B : ∀ j, List (List (Finset (A (arg j))))),
      Can y (fun j => x (arg j)) → Can y (fun j => d.prefixCode (arg j) (B j)) →
      (∀ j, t j < sweepRounds (A (arg j))) → (∀ j, ok (arg j) (t j) (B j)) →
      Produces y (fun j => d.prefixCode (arg j)) (fun j => ok (arg j) (t j + 1))) :
    Produces x d.prefixCode (fun i => ok i (sweepRounds (A i))) := by
  refine Produces.rounds _ _ ok d.sweepCount ⟨fun _ => [],Can.const x [],init⟩ ?_ ?_
  · obtain ⟨p,hp⟩ := d.order_space
    obtain ⟨q,hq⟩ := rows
    refine ⟨q * (2 * p + 1),?_⟩
    intro i t ht B hb
    have hl := Pack.upper (d.orderCode i) B (p (x i).length)
      (fun l h => hp _ _ (width i t ht B hb l h))
    exact hl.trans (Nat.mul_le_mul_right _ (hq i t ht B hb))
  · intro Y y arg t B hx _ hb
    exact step arg t B hx hb

end Planar.Stack.Domain
end

-- Planar.MachineFilterTies
section
/-!
# Comparing two shapes by the components of their tie graph
-/

namespace Planar.Sweep.Filter
open Equiv Paths
variable {D V : Type} [DecidableEq V] [Fintype D]
    {σ τ : Perm D} {v : D → V} {B : Finset (Face (σ * τ))}
    {r t : Shape V D} {A : Finset V} {x y : V}

theorem tie_iff : Tie σ τ v B r t A x y ↔
    (∃ d, d ∉ r.marks ∧ d ∉ t.marks ∧ v d = x ∧ v (τ d) = y) ∨
    (∃ q, Joinable σ τ v B r t A q ∧
      x ∈ grounds r (σ * τ) v A q ∧ y ∈ grounds r (σ * τ) v A q) := by
  constructor
  · intro h
    cases h with
    | edge hr ht => exact .inl ⟨_,hr,ht,rfl,rfl⟩
    | face hq hx hy => exact .inr ⟨_,hq,hx,hy⟩
  rintro (⟨d,hr,ht,rfl,rfl⟩|⟨q,hq,hx,hy⟩)
  · exact .edge hr ht
  · exact .face hq hx hy

end Planar.Sweep.Filter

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

open Sweep.Filter Sweep.Interface
variable {u w : ∀ i, V i}

theorem ordinaryTie (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i)))
    (hu : Can x (fun i => h.sites.code i (u i))) (hw : Can x (fun i => h.sites.code i (w i))) :
    Decides x (fun i => ∃ a, a ∉ (r i).marks ∧ a ∉ (t i).marks ∧
      v i a = u i ∧ v i (τ i a) = w i) := by
  let e := h.darts
  have hc := h.site.call Sigma.fst (fun a : Σ i, D i => τ a.1 a.2) e.outer h.turn
  have h₁ := h.sites.eq Sigma.fst (a := fun a : Σ i, D i => v a.1 a.2)
    (b := fun a => u a.1) h.site (e.lift hu)
  have h₂ := h.sites.eq Sigma.fst (a := fun a : Σ i, D i => v a.1 (τ a.1 a.2))
    (b := fun a => w a.1) hc (e.lift hw)
  exact e.ex (fun i a => a ∉ (r i).marks ∧ a ∉ (t i).marks ∧
      v i a = u i ∧ v i (τ i a) = w i)
    ((h.shape_iff.mp hr).2.neg.and ((h.shape_iff.mp ht).2.neg.and (h₁.and h₂)))

theorem faceTie (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i)))
    (hs : Can x (fun i => h.sites.subsetCode i (A i)))
    (hu : Can x (fun i => h.sites.code i (u i))) (hw : Can x (fun i => h.sites.code i (w i))) :
    Decides x (fun i => ∃ q, Joinable (σ i) (τ i) (v i) (B i) (r i) (t i) (A i) q ∧
      u i ∈ grounds (r i) (σ i * τ i) (v i) (A i) q ∧
      w i ∈ grounds (r i) (σ i * τ i) (v i) (A i) q) := by
  let e := h.faces
  let g := h.pull Sigma.fst e.outer
  let P := fun i q => grounds (r i) (σ i * τ i) (v i) (A i) q
  have hh := g.joinable (B := fun a => B a.1) (r := fun a => r a.1) (t := fun a => t a.1)
    (A := fun a => A a.1) (q := Sigma.snd) (e.lift hb) (e.lift hr) (e.lift ht) (e.lift hs) e.var
  have hg := g.ground (r := fun a => r a.1) (A := fun a => A a.1)
    (q := Sigma.snd) (e.lift hr) (e.lift hs) e.var
  have h₁ := g.sites.member (a := fun a : Σ i, Face (σ i * τ i) => u a.1) hg (e.lift hu)
  have h₂ := g.sites.member (a := fun a : Σ i, Face (σ i * τ i) => w a.1) hg (e.lift hw)
  exact e.ex (fun i q => Joinable (σ i) (τ i) (v i) (B i) (r i) (t i) (A i) q ∧
    u i ∈ P i q ∧ w i ∈ P i q) (hh.and (h₁.and h₂))

theorem adjacency (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i)))
    (hs : Can x (fun i => h.sites.subsetCode i (A i))) :
    h.sites.Adjacency (fun i => ties (σ i) (τ i) (v i) (B i) (r i) (t i) (A i)) := by
  let e := h.sites.product h.sites
  let g := h.pull Sigma.fst e.outer
  have hw : Can e.bind (fun a =>
      pair (h.sites.code a.1 a.2.1) (h.sites.code a.1 a.2.2)) := e.var
  have h₁ := g.ordinaryTie (r := fun a => r a.1) (t := fun a => t a.1)
    (u := fun a => a.2.1) (w := fun a => a.2.2) (e.lift hr) (e.lift ht) hw.fst hw.snd
  have h₂ := g.faceTie (B := fun a => B a.1) (r := fun a => r a.1) (t := fun a => t a.1)
    (A := fun a => A a.1) (u := fun a => a.2.1) (w := fun a => a.2.2)
    (e.lift hb) (e.lift hr) (e.lift ht) (e.lift hs) hw.fst hw.snd
  exact (h₁.or h₂).congr (fun _ => (mem_ties.trans tie_iff).symm)

theorem components (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i)))
    (hs : Can x (fun i => h.sites.subsetCode i (A i))) :
    Can x (fun i => h.sites.orderCode i (h.sites.regions i
      (ties (σ i) (τ i) (v i) (B i) (r i) (t i) (A i)) (A i))) :=
  (h.adjacency hb hr ht hs).list hs

end Planar.Stack.FilterAccess
end

-- Planar.MachineFilterCompare
section
/-!
# Comparing exceptional darts and bounding the oriented clash count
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

open Sweep.Filter Sweep.Interface

theorem exceptional (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) :
    Can x (fun i => h.darts.subsetCode i ((r i).exceptional (σ i * τ i) (B i))) := by
  have he := h.faces.memberOf Sigma.fst (a := fun u : Σ i, D i => face (σ u.1 * τ u.1) u.2)
    (S := fun u => B u.1) (h.darts.lift hb) h.faceOf
  exact h.darts.collectSet _ (((h.shape_iff.mp hr).2.and he).congr
    (fun u => ((r u.1).mem_exceptional).symm))

theorem sameBreaks (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i))) :
    Decides x (fun i => (r i).exceptional (σ i * τ i) (B i) =
      (t i).exceptional (σ i * τ i) (B i)) :=
  h.darts.eqSet (h.exceptional hb hr) (h.exceptional hb ht)

theorem fewClashes (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hr : Can x (fun i => h.shapeCode i (r i))) (ht : Can x (fun i => h.shapeCode i (t i)))
    {k : X → ℕ} (hk : Can x (fun i => unary (k i))) :
    Decides x (fun i => (Words.clashes (σ i * τ i) (τ i)
      ((r i).future (σ i * τ i) (v i) (B i)) ((t i).future (σ i * τ i) (v i) (B i))).card ≤ k i) :=
  ((h.clashes hb hr ht).unary_le hk).decides (by intro i; simp)

end Planar.Stack.FilterAccess
end

-- Planar.MachineArray
section
/-!
# Arrays of arbitrary words

Keys may have variable length. The encoding includes each key exactly
once and pairs it with its value.
-/

namespace Planar.Stack.Domain

variable {X Y : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    (d : Domain x V) {f : ∀ i, V i → Word}

def arrayCode (i : X) (v : V i → Word) :=
  pack (fun a => pair (d.code i a) (v a)) (d.rows i)

theorem tabulate (h : Uniform x d.code f) :
    Can x (fun i => d.arrayCode i (f i)) := by
  let a := fun i v => pair (d.code i v) (f i v)
  have he := (d.var.pair (h.call Sigma.fst Sigma.snd d.outer d.var)).reindex
    (fun u : Entry d.rows => (⟨u.arg,u.val⟩ : Σ i, V i))
  exact (d.listed.mapList (B := V) a (fun _ => id) he).congr (by intro i; rw [List.map_id]; rfl)

theorem access (h : Can x (fun i => d.arrayCode i (f i))) {v : ∀ i, V i}
    (hv : Can x (fun i => d.code i (v i))) :
    Can x (fun i => f i (v i)) := by
  let a := fun i u => pair (d.code i u) (f i u)
  have hc := Can.item x a d.rows
  unfold a at hc
  have he := d.eq (fun e : Entry d.rows => e.arg) (a := fun e => e.val)
    (b := fun e => v e.arg) hc.fst (hv.inEntry a d.rows)
  unfold arrayCode at h
  obtain ⟨z,ok,hz⟩ := h.chooseEntry (fun i u => u = v i) he (fun i => ⟨_,d.covers _ _,rfl⟩)
  exact hz.snd.congr (by intro i; rw [(ok i).2])

theorem uniformArray (h : Can x (fun i => d.arrayCode i (f i))) :
    Uniform x d.code f :=
  (d.pull Sigma.fst d.outer).access (f := fun u => f u.1) (d.lift h) d.var

theorem array_iff : Can x (fun i => d.arrayCode i (f i)) ↔ Uniform x d.code f :=
  ⟨d.uniformArray,d.tabulate⟩

theorem array_bound (i : X) (g : V i → Word) {p q : ℕ}
    (hp : (pack (d.code i) (d.rows i)).length ≤ p)
    (hq : ∀ v, (g v).length ≤ q) :
    (d.arrayCode i g).length ≤ p * (2 * (2 * p + q + 1) + 1) := by
  have hl := (Pack.length_le _ _).trans hp
  have hc : ∀ v ∈ d.rows i, (pair (d.code i v) (g v)).length ≤ 2 * p + q + 1 := by
    intro v hv
    rw [length_pair]
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _
      ((Pack.member _ hv).trans hp)) (hq _))
  exact (Pack.upper _ _ _ hc).trans (Nat.mul_le_mul_right _ hl)

end Planar.Stack.Domain
end

-- Planar.MachineConsume
section
/-!
# Sequential witness construction over a list

A body processes the next item and returns a bounded witness for the
remaining suffix. The invariant is an arbitrary relation between that
suffix and the witness. The list is consumed once, from left to right.
-/

namespace Planar.Stack
variable {α β X : Type} {x : X → Word} {A B : X → Type}
    {f : ∀ i, A i → Word} {g : ∀ i, B i → Word} {l : ∀ i, List (A i)}

theorem Can.nilList (h : Can x (fun i => pack (f i) (l i))) :
    Decides x (fun i => l i = []) :=
  (h.test (fun b => !b.isSome)).decides (by intro i; simp [Pack.nonempty])

structure Remainder (l : List α) (inv : List α → β → Prop) where
  rest : List α
  sub : List.Sublist rest l
  value : β
  valid : inv rest value

namespace Produces
open Planar.Stack.Bound
variable {inv : ∀ i, List (A i) → B i → Prop}

private def word (f : ∀ i, A i → Word) (g : ∀ i, B i → Word)
    (i : X) (s : Remainder (l i) (inv i)) := pair (pack (f i) s.rest) (g i s.value)

theorem consume (inv : ∀ i, List (A i) → B i → Prop)
    (hl : Can x (fun i => pack (f i) (l i)))
    (init : Produces x g (fun i => inv i (l i)))
    (space : ∃ q : Bound, ∀ i b, (g i b).length ≤ q (x i).length)
    (step : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
      (u : ∀ j, A (arg j)) (r : ∀ j, List (A (arg j))) (b : ∀ j, B (arg j)),
      Can y (fun j => x (arg j)) → Can y (fun j => f (arg j) (u j)) →
      Can y (fun j => pack (f (arg j)) (r j)) → Can y (fun j => g (arg j) (b j)) →
      (∀ j, List.Sublist (u j :: r j) (l (arg j))) →
      (∀ j, inv (arg j) (u j :: r j) (b j)) →
      Produces y (fun j => g (arg j)) (fun j => inv (arg j) (r j))) :
    Produces x g (fun i => inv i []) := by
  obtain ⟨b,hb,ok⟩ := init
  let start := fun i => (⟨l i,List.Sublist.refl _,b i,ok i⟩ : Remainder (l i) (inv i))
  have h : Produces x (word (l := l) (inv := inv) f g)
      (fun _ s => s.rest.length = 0) := by
    refine descend (word (l := l) (inv := inv) f g) (fun i => (l i).length) (fun _ s => s.rest.length) start
      hl.listLength (hl.pair hb) (fun _ => le_rfl) ?_ ?_
    · obtain ⟨p,hp⟩ := hl.length
      obtain ⟨q,hq⟩ := space
      refine ⟨2 * p + q + 1,?_⟩
      intro i s
      simp only [word,length_pair,eval_add,eval_num,eval_mul]
      exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _
        ((Pack.sublist _ s.sub).trans (hp i))) (hq i _))
    · intro Y y arg s hx hs
      unfold word at hs
      apply branch hs.fst.nilList
      · exact ⟨fun i => s i,hs.reindex Subtype.val,fun i => by simp [i.property]⟩
      · let J := {i : Y // (s i).rest ≠ []}
        let a := fun j : J => arg j.val
        let z := fun j : J => s j.val
        let u := fun j : J => (z j).rest.head j.property
        let r := fun j : J => (z j).rest.tail
        have eq (j : J) : u j :: r j = (z j).rest := List.cons_head_tail j.property
        have sub (j : J) : List.Sublist (u j :: r j) (l (a j)) :=
          (eq j).symm ▸ (z j).sub
        have hv : Can (fun j : J => y j.val)
            (fun j => pair (f (a j) (u j)) (pack (f (a j)) (r j))) := by
          apply (hs.fst.reindex (fun j : J => j.val)).congr
          intro j
          exact congrArg (pack (f (a j))) (eq j).symm
        obtain ⟨c,hc,pc⟩ := step a u r (fun j => (z j).value)
          (hx.reindex Subtype.val) hv.fst hv.snd (hs.snd.reindex Subtype.val) sub
          (fun j => (eq j).symm ▸ (z j).valid)
        let t := fun j : J => (⟨r j,(List.tail_sublist _).trans (z j).sub,c j,pc j⟩ :
          Remainder (l (a j)) (inv (a j)))
        exact ⟨t,hv.snd.pair hc,fun j => by
          change (r j).length ≤ (z j).rest.length - 1
          rw [← eq,List.length_cons,Nat.add_sub_cancel]⟩
  obtain ⟨s,hs,valid⟩ := h
  unfold word at hs
  exact ⟨fun i => (s i).value,hs.snd,fun i => by
    change inv i [] (s i).value
    rw [← List.eq_nil_of_length_eq_zero (valid i)]
    exact (s i).valid⟩

end Produces
end Planar.Stack
end

-- Planar.TreeCompress
section
/-!
# A linear node bound with all anchor bags preserved

Complete each old bag to a clique. Apply the bounded component recurrence
to the resulting graph and use the Helly property to recover a containing
bag for every old bag. This gives the `n+1` node bound for a partial
decomposition, counting one implicit leaf per unresolved component.
-/

open SimpleGraph

namespace Planar.Tree

variable {V : Type*} {G H : SimpleGraph V} {U : Finset V} {K : ℕ}

namespace Piece

/-- Drop edges of a piece without changing any bags or nodes. -/
def ofLE (D : Piece H U) (h : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → H.Adj x y) :
    Piece G U where
  ι := D.ι
  tree := D.tree
  isTree := D.isTree
  bag := D.bag
  inside := D.inside
  vertex_mem := D.vertex_mem
  edge_mem := fun x hx y hy hxy => D.edge_mem x hx y hy (h x hx y hy hxy)
  connected := D.connected

/-- Connect every pair in a common bag, leaving outside vertices isolated. -/
def filled (D : Piece G U) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ i, x ∈ D.bag i ∧ y ∈ D.bag i
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨i, hx, hy⟩ := h.2
    exact ⟨i, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def fill (D : Piece G U) : Piece D.filled U where
  ι := D.ι
  tree := D.tree
  isTree := D.isTree
  bag := D.bag
  inside := D.inside
  vertex_mem := D.vertex_mem
  edge_mem := fun _ _ _ _ h => h.2
  connected := D.connected

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma bounded_of_external_empty (D : Piece G U) (hk : ∀ i, (D.bag i).card ≤ K)
    (hn : external G U = ∅) : Rooted G K U ∅ (U.card + 1) := by
  obtain ⟨r⟩ := D.nonempty
  have hr : Rooted G K U ∅ (Nat.card D.ι) := ⟨D, r, Finset.empty_subset _, hk, le_rfl⟩
  have h0 : external G U ⊆ ∅ := by rw [hn]
  have hc : ∀ C, Component G U C → Entry G K C := by
    intro C hC
    have he := hC.external_mono.trans h0
    exact ⟨_, hr.restrict (Finset.union_subset hC.subset (he.trans (Finset.empty_subset _)))
      he Finset.subset_union_right⟩
  have hroot := assemble (Finset.disjoint_empty_right _) (by simp : (∅ : Finset V).card ≤ K)
    h0 (fun C hC => (hc C hC).bounded hC.connected)
  simpa using hroot

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem compress (D : Piece G U) (hk : ∀ i, (D.bag i).card ≤ K) :
    ∃ E : Piece G U, (∀ i, (E.bag i).card ≤ K) ∧ Nat.card E.ι ≤ U.card + 1 ∧
      ∀ i, ∃ j, D.bag i ⊆ E.bag j := by
  classical
  have hn : external D.filled U = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨hyU, _, _, _, i, _, hyi⟩ := mem_external.mp hy
    exact hyU (D.inside i hyi)
  obtain ⟨E, _, _, hk', hc⟩ := D.fill.bounded_of_external_empty hk hn
  have hle : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → D.filled.Adj x y :=
    fun x hx y hy hxy => ⟨hxy.ne, D.edge_mem x hx y hy hxy⟩
  refine ⟨E.ofLE hle, hk', hc, fun i => ?_⟩
  exact E.clique_bag (D.inside i) (fun _ hx _ hy hne => ⟨hne, i, hx, hy⟩)

end Piece

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem Patch.bounded (P : Patch G K U) :
    ∃ Q : Patch G K U, Nat.card Q.D.ι + (components G (Finset.univ \ U)).card ≤
      Fintype.card V + 1 := by
  obtain ⟨E, hk, hc, hbag⟩ := P.D.compress P.small
  have hanchor : ∀ C, Flap G U C → ∃ j, external G C ⊆ E.bag j := by
    intro C hC
    obtain ⟨i, hi⟩ := P.anchors C hC
    obtain ⟨j, hj⟩ := hbag i
    exact ⟨j, hi.trans hj⟩
  refine ⟨Patch.ofAnchors E hk hanchor, ?_⟩
  have hcomp := card_components_le G (Finset.univ \ U)
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  rw [Finset.card_univ] at hcard
  change Nat.card E.ι + _ ≤ _
  omega

theorem Solution.bounded {ok : Finset V → Prop} (h : Solution G K ok) :
    ∃ (U : Finset V) (P : Patch G K U),
      Nat.card P.D.ι + (components G (Finset.univ \ U)).card ≤ Fintype.card V + 1 ∧
      ∀ F, Flap G U F → ok F := by
  obtain ⟨U, ⟨P⟩, hp⟩ := h
  obtain ⟨Q, hq⟩ := P.bounded
  exact ⟨U, Q, hq, hp⟩

end Planar.Tree
end

-- Planar.TreeDiagram
section
/-!
# Compressing an explicit list of bags using only the listed trials

The auxiliary graph joins two distinct vertices precisely when some input
bag contains both. The old tree certifies that a greedy step is always
possible. Any eligible listed bag works, after restriction to the current
component and its external neighborhood. The proof uses the Strategy
interface's predicate on children, so no search over subsets is needed.
-/

namespace Planar.Stack.Diagram

open Planar.Tree SimpleGraph
open scoped Classical

variable {V : Type} {G H : SimpleGraph V} {U W C B : Finset V} {K : ℕ}
    {L F : Diagram V} {D : Piece G U} {f : D.ι → Word}

/-- The auxiliary graph, keeping all vertices outside the piece isolated. -/
def filled (L : Diagram V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ a ∈ L.nodes, x ∈ a.2 ∧ y ∈ a.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨a, ha, hx, hy⟩ := h.2
    exact ⟨a, ha, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma filled_adj (L : Diagram V) (x y : V) :
    L.filled.Adj x y ↔ x ≠ y ∧ ∃ a ∈ L.nodes, x ∈ a.2 ∧ y ∈ a.2 := Iff.rfl

lemma Presents.mem (h : L.Presents D f) (i : D.ι) :
    (f i, D.bag i) ∈ L.nodes :=
  (h.nodes _ _).mpr ⟨i, rfl, rfl⟩

lemma Presents.filled_eq (h : L.Presents D f) : L.filled = D.filled := by
  ext x y
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨⟨a, B⟩, ha, hx, hy⟩
    obtain ⟨i, _, rfl⟩ := (h.nodes a B).mp ha
    exact ⟨i, hx, hy⟩
  · rintro ⟨i, hx, hy⟩
    exact ⟨_, h.mem i, hx, hy⟩

lemma Valid.fill (h : L.Valid G U K) : L.Valid L.filled U K := by
  obtain ⟨D, f, hp, hk⟩ := h
  rw [hp.filled_eq]
  exact ⟨D.fill, f, ⟨hp.inj, hp.nodes, hp.links⟩, hk⟩

lemma Valid.node_inside (h : L.Valid G U K) {a : Word × Finset V} (ha : a ∈ L.nodes) :
    a.2 ⊆ U := by
  obtain ⟨D, f, hp, _⟩ := h
  obtain ⟨i, _, hi⟩ := (hp.nodes _ _).mp ha
  exact hi ▸ D.inside i

lemma Valid.filled_inside (h : L.Valid G U K) {x y : V} (he : L.filled.Adj x y) :
    x ∈ U ∧ y ∈ U := by
  obtain ⟨_, a, ha, hx, hy⟩ := he
  exact ⟨h.node_inside ha hx, h.node_inside ha hy⟩

lemma Valid.le_filled (h : L.Valid G U K) (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ U)
    (he : G.Adj x y) : L.filled.Adj x y := by
  obtain ⟨D, f, hp, _⟩ := h
  obtain ⟨i, hi, hj⟩ := D.edge_mem x hx y hy he
  exact ⟨he.ne, _, hp.mem i, hi, hj⟩

lemma Valid.mono (h : L.Valid H U K) (he : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → H.Adj x y) :
    L.Valid G U K := by
  obtain ⟨D, f, hp, hk⟩ := h
  exact ⟨D.ofLE he, f, ⟨hp.inj, hp.nodes, hp.links⟩, hk⟩

variable [DecidableEq V]

/-- Restrict every bag, keeping the node names and links untouched. -/
def restrict (L : Diagram V) (U : Finset V) : Diagram V where
  nodes := L.nodes.map fun a => (a.1, a.2 ∩ U)
  links := L.links

@[simp] lemma mem_restrict {s : Word} :
    (s, B) ∈ (L.restrict U).nodes ↔ ∃ A, (s, A) ∈ L.nodes ∧ A ∩ U = B := by
  simp [restrict]

lemma Presents.restrict (h : L.Presents D f) (hw : W ⊆ U) :
    (L.restrict W).Presents (D.restrict hw) f := by
  refine ⟨h.inj, ?_, h.links⟩
  intro s B
  rw [mem_restrict]
  constructor
  · rintro ⟨A, ha, rfl⟩
    obtain ⟨i, rfl, rfl⟩ := (h.nodes _ _).mp ha
    exact ⟨i, rfl, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨_, h.mem i, rfl⟩

lemma Valid.restrict (h : L.Valid G U K) (hw : W ⊆ U) :
    (L.restrict W).Valid G W K := by
  obtain ⟨D, f, hp, hk⟩ := h
  exact ⟨_, _, hp.restrict hw, fun i =>
    (Finset.card_le_card Finset.inter_subset_left).trans (hk i)⟩

omit [DecidableEq V] in
lemma Valid.empty_of_zero (h : L.Valid G U 0) : U = ∅ := by
  obtain ⟨D, _, _, hk⟩ := h
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨i, hi⟩ := D.vertex_mem x hx
  exact (not_lt.mpr (hk i)) (Finset.card_pos.mpr ⟨x, hi⟩)

variable [Fintype V]

/-- A valid next step is among the restrictions of old bags. -/
theorem oldTrial_exists (h : L.Valid G U K) (hs : C ⊆ U)
    (hc : (L.filled.induce (C : Set V)).Connected)
    (he : ∃ a ∈ L.nodes, external L.filled C ⊆ a.2) :
    ∃ a ∈ L.nodes, Trial L.filled K C (a.2 ∩ (C ∪ external L.filled C)) := by
  obtain ⟨D, f, hp, hk⟩ := h.fill
  obtain ⟨⟨a, B⟩, ha, hb⟩ := he
  obtain ⟨i, _, rfl⟩ := (hp.nodes a B).mp ha
  obtain ⟨j, hj, x, hx, hx'⟩ := D.exists_meeting_bag hs hc i hb
    (fun _ hv => (mem_external.mp hv).2)
  exact ⟨_, hp.mem j, Finset.subset_inter hj Finset.subset_union_right,
    Finset.inter_subset_right, ⟨x, hx, Finset.mem_inter.mpr ⟨hx', Finset.mem_union_left _ hx⟩⟩,
    (Finset.card_le_card Finset.inter_subset_left).trans (hk j)⟩

/-- Child feasibility holds for every valid restricted trial. In particular
the algorithm can take the first successful one in the list. -/
lemma oldTrial_child {a : Word × Finset V} (ha : a ∈ L.nodes) (hs : C ⊆ U)
    (ht : Trial L.filled K C (a.2 ∩ (C ∪ external L.filled C)))
    (Y : Finset V) (hy : Component L.filled (C \ (a.2 ∩ (C ∪ external L.filled C))) Y) :
    Y ⊆ U ∧ ∃ b ∈ L.nodes, external L.filled Y ⊆ b.2 :=
  ⟨(hy.subset.trans Finset.sdiff_subset).trans hs, a, ha,
    (ht.child_boundary hy).trans Finset.inter_subset_left⟩

/-- In a decomposition of the filled graph, every old bag is contained
in some new bag, hence the same is true after restriction. Capacity one
is enough for the isolated vertices outside the piece even at `K=0`. -/
theorem restrict_valid (h : L.Valid G U K) (hf : F.Valid L.filled Finset.univ (max 1 K)) :
    (F.restrict U).Valid G U K ∧
      ∀ a ∈ L.nodes, ∃ b ∈ (F.restrict U).nodes, a.2 ⊆ b.2 := by
  have hr := hf.restrict (Finset.subset_univ U)
  have hk : (F.restrict U).Valid L.filled U K := by
    by_cases hz : K = 0
    · subst K
      obtain ⟨D, f, hp, _⟩ := hr
      refine ⟨D, f, hp, fun i => ?_⟩
      exact (Finset.card_le_card (D.inside i)).trans (by rw [h.empty_of_zero]; simp)
    · rw [max_eq_right (by omega : 1 ≤ K)] at hr
      exact hr
  refine ⟨hk.mono h.le_filled, ?_⟩
  obtain ⟨D, f, hp, _⟩ := hk
  intro a ha
  obtain ⟨i, hi⟩ := D.clique_bag (h.node_inside ha)
    (fun _ hx _ hy hne => ⟨hne, a, ha, hx, hy⟩)
  exact ⟨_, hp.mem i, hi⟩

end Planar.Stack.Diagram
end

-- Planar.MachineCompress
section
/-!
# Feasible steps for compressing a named tree

The filled graph is on all ambient vertices. Vertices outside the piece
are isolated. We allow capacity one temporarily and remove these vertices
at the end. A trial is chosen from the restricted old bags and the whole
current component. The extra candidate handles the isolated vertices.
-/

namespace Planar.Stack.Diagram
open Planar.Tree SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U C B : Finset V} {K p : ℕ} {L : Diagram V}

omit [Fintype V] in
theorem Sized.restrict (h : L.Sized p) (W : Finset V) :
    (L.restrict W).Sized p := by
  refine ⟨?_, h.links, ?_, h.endpoints⟩
  · simpa only [Diagram.restrict, List.length_map] using h.nodes
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact h.nodeName b hb

def Covered (L : Diagram V) (C : Finset V) :=
  ∃ a ∈ L.nodes, external L.filled C ⊆ a.2

noncomputable def candidates (L : Diagram V) (C : Finset V) :=
  C :: L.nodes.map (fun a => a.2 ∩ (C ∪ external L.filled C))

theorem Valid.roots (h : L.Valid G U K) (C : Finset V)
    (hc : Component L.filled Finset.univ C) : L.Covered C := by
  obtain ⟨D, f, hp, _⟩ := h
  obtain ⟨i⟩ := D.nonempty
  exact ⟨_, hp.mem i, by rw [hc.external_eq_empty]; exact Finset.empty_subset _⟩

theorem Valid.trial (h : L.Valid G U K)
    (hc : (L.filled.induce (C : Set V)).Connected) (he : L.Covered C) :
    ∃ B ∈ L.candidates C, Trial L.filled (max 1 K) C B := by
  by_cases hs : C ⊆ U
  · obtain ⟨a, ha, ht⟩ := oldTrial_exists h hs hc he
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩),
      ht.boundary, ht.inside, ht.meets, ht.small.trans (le_max_right _ _)⟩
  obtain ⟨v, hv, hnv⟩ := Finset.not_subset.mp hs
  have iso : Component L.filled Finset.univ {v} := by
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · rw [Finset.coe_singleton]
      exact { preconnected := Preconnected.of_subsingleton, nonempty := ⟨⟨v,rfl⟩⟩ }
    · intro a ha b _ hab
      rw [Finset.mem_singleton] at ha
      subst a
      exact (hnv (h.filled_inside hab).1).elim
  have hsub := iso.contains (Finset.subset_univ C) hc hv (Finset.mem_singleton_self v)
  have heq : C = {v} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hv)
  refine ⟨C, List.mem_cons_self, ?_, Finset.subset_union_left, ⟨v, hv, hv⟩, ?_⟩
  · rw [heq, iso.external_eq_empty]
    exact Finset.empty_subset _
  · rw [heq, Finset.card_singleton]
    exact le_max_left _ _

theorem children (hb : B ∈ L.candidates C) (ht : Trial L.filled K C B)
    (Y : Finset V) (hy : Component L.filled (C \ B) Y) : L.Covered Y := by
  rcases List.mem_cons.mp hb with rfl | hb
  · obtain ⟨v,hv⟩ := hy.nonempty
    have := hy.subset hv
    simp at this
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨a, ha, (ht.child_boundary hy).trans Finset.inter_subset_left⟩

end Planar.Stack.Diagram
end

-- Planar.MachineTreeMap
section
/-!
# Changing the bags of a fixed tree

A polynomial-time map on the bags applies to the whole decomposition by
one scan. Node names and all edges remain unchanged. The ambient vertex
type may also change, for instance when inserting a deleted vertex.
-/

namespace Planar.Stack
variable {V W X : Type} {x : X → Word} {m n : X → ℕ}

namespace Diagram

def alter (L : Diagram V) (f : Finset V → Finset W) : Diagram W :=
  ⟨L.nodes.map (fun a => (a.1, f a.2)), L.links⟩

theorem Sized.alter {L : Diagram V} {p : ℕ} (h : L.Sized p) (f : Finset V → Finset W) :
    (L.alter f).Sized p := by
  refine ⟨?_, h.links, ?_, h.endpoints⟩
  · simpa only [Diagram.alter, List.length_map] using h.nodes
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact h.nodeName _ hb

end Diagram

namespace Can
open Diagram
variable {L : ∀ i, Diagram (Fin (m i))}

theorem alterTree (h : Can x (fun i => (L i).code))
    (f : ∀ i, Finset (Fin (m i)) → Finset (Fin (n i)))
    (body : Can (entryWord x (fun i => @nodeCode (m i)) (fun i => (L i).nodes))
      (fun e => setCode (f e.arg e.val.2))) :
    Can x (fun i => ((L i).alter (f i)).code) := by
  have ht := item x (fun i => @nodeCode (m i)) (fun i => (L i).nodes)
  unfold nodeCode at ht
  have hn := h.treeNodes.mapList (B := fun i => Word × Finset (Fin (n i)))
    (fun _ => nodeCode) (fun i a => (a.1, f i a.2)) (ht.fst.pair body)
  exact hn.pair h.treeLinks

theorem mapTree (h : Can x (fun i => (L i).code))
    {e : ∀ i, Fin (m i) ↪ Fin (n i)} (he : Relabel x (fun i => e i))
    (hm : Can x (fun i => unary (m i))) (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => ((L i).alter (fun B => B.map (e i))).code) := by
  let l := fun i => (L i).nodes
  let f := fun i => @nodeCode (m i)
  apply h.alterTree (n := n) (fun i B => B.map (e i))
  have ht := item x f l
  unfold f nodeCode at ht
  exact (he.pull Entry.arg (outer x f l)).map (e := fun u : Entry l => e u.arg)
    (hn.inEntry f l) (hm.inEntry f l) ht.snd

theorem intersectTree (h : Can x (fun i => (L i).code))
    {S : ∀ i, Finset (Fin (m i))} (hs : Can x (fun i => setCode (S i)))
    (hm : Can x (fun i => unary (m i))) :
    Can x (fun i => ((L i).alter (fun B => B ∩ S i)).code) := by
  let l := fun i => (L i).nodes
  let f := fun i => @nodeCode (m i)
  apply h.alterTree (n := m) (fun i B => B ∩ S i)
  have ht := item x f l
  unfold f nodeCode at ht
  exact (hm.inEntry f l).inter ht.snd (hs.inEntry f l)

theorem insertTree (h : Can x (fun i => (L i).code))
    {a : ∀ i, Fin (m i)} (ha : Can x (fun i => vertexCode (a i)))
    (hm : Can x (fun i => unary (m i))) :
    Can x (fun i => ((L i).alter (fun B => Insert.insert (a i) B)).code) := by
  let l := fun i => (L i).nodes
  let f := fun i => @nodeCode (m i)
  apply h.alterTree (n := m) (fun i B => Insert.insert (a i) B)
  have ht := item x f l
  unfold f nodeCode at ht
  exact (hm.inEntry f l).insert (ha.inEntry f l) ht.snd

end Can
end Planar.Stack
end

-- Planar.MachineCompressProgram
section
/-!
# Polynomial compression of explicit pieces

Given any explicit tree decomposition of a piece, the output tree has at
most one more node than the ambient graph order. Every input bag is
contained in an output bag, which retains all previously available anchors.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n K : X → ℕ}
    {L : ∀ i, Diagram (Fin (n i))} {U C : ∀ i, Finset (Fin (n i))}
    {G : ∀ i, SimpleGraph (Fin (n i))}

namespace Can
open Diagram

theorem filled (h : Can x (fun i => (L i).code)) (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => encode (L i).filled) := by
  apply buildGraph _ hn
  have he := varE x n
  apply (he.fst.eqV he.snd).neg.and
  let l := fun u : EdgeCtx n => (L u.1).nodes
  let f := fun u : EdgeCtx n => @nodeCode (n u.1)
  apply Decides.exists_mem ((h.liftE n).treeNodes)
    (fun u a => u.2.1 ∈ a.2 ∧ u.2.2 ∈ a.2)
  have ht := item (bindE x n) f l
  unfold f nodeCode at ht
  exact (ht.snd.memSet (he.fst.inEntry f l)).and (ht.snd.memSet (he.snd.inEntry f l))

theorem candidates (h : Can x (fun i => (L i).code)) (hn : Can x (fun i => unary (n i)))
    (hc : Can x (fun i => setCode (C i))) :
    Can x (fun i => pack setCode ((L i).candidates (C i))) := by
  have he := external (fun i => (L i).filled) (h.filled hn) hc
  let l := fun i => (L i).nodes
  let f := fun i => @nodeCode (n i)
  have ht := item x f l
  unfold f nodeCode at ht
  have hm := h.treeNodes.mapList (B := fun i => Finset (Fin (n i))) (fun _ => setCode)
    (fun i a => a.2 ∩ (C i ∪ Tree.external (L i).filled (C i)))
    ((hn.inEntry f l).inter ht.snd ((hn.union hc he).inEntry f l))
  exact hc.pair hm

theorem maxOne (hk : Can x (fun i => unary (K i))) :
    Can x (fun i => unary (max 1 (K i))) := by
  have h₁ := const x (unary 1)
  apply ((h₁.unary_le (a := fun _ => 1) hk).ite hk h₁).congr
  intro i
  by_cases h : 1 ≤ K i
  · simp [h]
  · simp [h, max_eq_left (le_of_not_ge h)]

end Can

namespace Diagram

theorem compressionStrategy (h : ∀ i, (L i).Valid (G i) (U i) (K i))
    (hl : Can x (fun i => (L i).code)) (hn : Can x (fun i => unary (n i)))
    (hk : Can x (fun i => unary (K i))) :
    Strategy x (fun i => (L i).filled) (fun i => max 1 (K i)) (fun i => (L i).Covered) := by
  refine ⟨hl.filled hn, fun i => (h i).roots, ?_⟩
  intro Y y arg C hx hc ok
  let m := fun j => n (arg j)
  let l := fun j => (L (arg j)).candidates (C j)
  let f := fun j => @setCode (m j)
  let g := fun j => (L (arg j)).filled
  let k := fun j => max 1 (K (arg j))
  let p := fun j => Trial (g j) (k j) (C j)
  have h₀ := hx.trans (hl.reindex arg)
  have h₁ := hx.trans (hn.reindex arg)
  have h₂ := hx.trans (hk.maxOne.reindex arg)
  have choices : Can y (fun j => pack (f j) (l j)) := h₀.candidates h₁ hc
  have test : Decides (entryWord y f l) (fun u => p u.arg u.val) := by
    exact Can.trial (n := fun u : Entry l => m u.arg) (fun u => g u.arg)
      ((h₀.filled h₁).inEntry f l) (k := fun u => k u.arg) (h₂.inEntry f l)
      (C := fun u => C u.arg) (hc.inEntry f l) (B := Entry.val) (Can.item y f l)
  obtain ⟨B,hb,can⟩ := choices.chooseEntry p test
    (fun j => (h (arg j)).trial (ok j).1 (ok j).2)
  exact ⟨B, can, fun j => ⟨(hb j).2, children (hb j).1 (hb j).2⟩⟩

theorem compress (h : ∀ i, (L i).Valid (G i) (U i) (K i))
    (hl : Can x (fun i => (L i).code)) (hn : Can x (fun i => unary (n i)))
    (hk : Can x (fun i => unary (K i))) (hu : Can x (fun i => setCode (U i))) :
    ∃ F : ∀ i, Diagram (Fin (n i)), Can x (fun i => (F i).code) ∧
      ∀ i, (F i).Valid (G i) (U i) (K i) ∧ (F i).Sized (n i + 1) ∧
        ∀ a ∈ (L i).nodes, ∃ b ∈ (F i).nodes, a.2 ⊆ b.2 := by
  obtain ⟨T, ht, ok⟩ := (compressionStrategy h hl hn hk).extract
  refine ⟨fun i => (T i).restrict (U i), ht.intersectTree hu hn, ?_⟩
  intro i
  obtain ⟨valid, anchors⟩ := restrict_valid (h i) (ok i).1
  exact ⟨valid, (ok i).2.restrict _, anchors⟩

end Diagram
end Planar.Stack
end

-- Planar.MachineFragment
section
/-!
# Bounded records for partial solutions

Each record contains the covered set and an anchored diagram with at most
n+1 named nodes. Compression retains a superset of every previous bag
and therefore preserves all possible anchor requirements.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {m k : ℕ} {g : SimpleGraph (Fin m)}

structure Fragment (G : SimpleGraph (Fin m)) (K : ℕ) where
  covered : Finset (Fin m)
  tree : Diagram (Fin m)
  valid : tree.Anchored G covered K
  size : tree.Sized (m+1)

namespace Fragment

noncomputable def code (a : Fragment g k) := pair (setCode a.covered) a.tree.code

open Planar.Stack.Bound in
def limit : Bound := 2 * (Bound.size * (2 * Bound.size + 1)) +
  Diagram.sizeBound Bound.size (Bound.size + 1) + 1

theorem code_le (a : Fragment g k) : a.code.length ≤ limit m := by
  rw [code,length_pair]
  exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left 2 (setCode_length_bound _))
    (a.size.code_le))

def star (g : SimpleGraph (Fin m)) (U : Finset (Fin m)) (h : U.card ≤ k) : Fragment g k :=
  ⟨U,Diagram.single U,Diagram.anchored_single g h,
    (Diagram.single_sized U).mono (Nat.succ_le_succ (Nat.zero_le _))⟩

def Allows (a : Fragment g k) (p : Finset (Fin m) → Prop) : Prop :=
  ∀ C, Flap g a.covered C → p C

variable {X : Type} {x : X → Word} {n K : X → ℕ}
    {L : ∀ i, Diagram (Fin (n i))} {U : ∀ i, Finset (Fin (n i))}
    {G : ∀ i, SimpleGraph (Fin (n i))} {a : ∀ i, Fragment (G i) (K i)}

theorem compressed (valid : ∀ i, (L i).Anchored (G i) (U i) (K i))
    (hl : Can x (fun i => (L i).code)) (hn : Can x (fun i => unary (n i)))
    (hk : Can x (fun i => unary (K i))) (hu : Can x (fun i => setCode (U i))) :
    ∃ a : ∀ i, Fragment (G i) (K i), Can x (fun i => (a i).code) ∧
      ∀ i, (a i).covered = U i := by
  obtain ⟨M,hm,ok⟩ := Diagram.compress (fun i => (valid i).valid) hl hn hk hu
  have ha (i : X) : (M i).Anchored (G i) (U i) (K i) := by
    refine ⟨(ok i).1,fun C hc => ?_⟩
    obtain ⟨a,ma,sa⟩ := (valid i).anchors C hc
    obtain ⟨b,mb,sb⟩ := (ok i).2.2 a ma
    exact ⟨b,mb,sa.trans sb⟩
  exact ⟨fun i => ⟨U i,M i,ha i,(ok i).2.1⟩,hu.pair hm,fun _ => rfl⟩

theorem start (G : ∀ i, SimpleGraph (Fin (n i))) (h : ∀ i, (U i).card ≤ K i)
    (hu : Can x (fun i => setCode (U i))) :
    Can x (fun i => (star (G i) (U i) (h i)).code) :=
  hu.pair hu.treeSingle

theorem set (h : Can x (fun i => (a i).code)) :
    Can x (fun i => setCode (a i).covered) := by
  unfold code at h
  exact h.fst

theorem diagram (h : Can x (fun i => (a i).code)) :
    Can x (fun i => (a i).tree.code) := by
  unfold code at h
  exact h.snd

end Fragment
end Planar.Stack
end
