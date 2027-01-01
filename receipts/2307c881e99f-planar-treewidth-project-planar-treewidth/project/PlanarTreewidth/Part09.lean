import PlanarTreewidth.Part08

/-!
# Rotations and packets
-/

set_option linter.unusedSectionVars false

-- Planar.RotationChange
section
/-!
# Changing the dart type

A simultaneous relabelling of both permutations preserves the Euler
equality. Thus the representation on a chosen system of slots may be
transported back to the finite type of actual graph darts.
-/

namespace Planar.Rotation
open Equiv

variable {D E : Type} {σ α : Perm D} {ρ β : Perm E}

theorem orb_map {f : D → E} (h : ∀ a, f (σ a) = ρ (f a)) :
    ∀ a b, orb σ a b → orb ρ (f a) (f b) :=
  orb_le (t := Setoid.comap f (orb ρ)) (g := σ)
    (fun z => show orb ρ (f (σ z)) (f z) by rw [h]; exact orb_apply _ _)

theorem conn_map {f : D → E} (h : ∀ a, f (σ a) = ρ (f a))
    (e : ∀ a, f (α a) = β (f a)) :
    ∀ a b, conn σ α a b → conn ρ β (f a) (f b) := by
  refine closure_orbit_le (t := Setoid.comap f (conn ρ β)) ?_
  rintro g (rfl|rfl) z
  · change conn ρ β (f (g z)) (f z)
    rw [h]
    exact vert_in_conn ρ β _
  · change conn ρ β (f (g z)) (f z)
    rw [e]
    exact edge_in_conn ρ β _

theorem rev_map {f : D ≃ E} (h : ∀ a, f (σ a) = ρ (f a)) :
    ∀ b, f.symm (ρ b) = σ (f.symm b) := by
  intro b
  apply f.injective
  simp only [h,apply_symm_apply]

theorem orb_map_iff {f : D ≃ E} (h : ∀ a, f (σ a) = ρ (f a)) (a b : D) :
    orb σ a b ↔ orb ρ (f a) (f b) := by
  refine ⟨orb_map h a b,fun hab => ?_⟩
  simpa only [symm_apply_apply] using orb_map (rev_map h) _ _ hab

theorem conn_map_iff {f : D ≃ E} (h : ∀ a, f (σ a) = ρ (f a))
    (e : ∀ a, f (α a) = β (f a)) (a b : D) :
    conn σ α a b ↔ conn ρ β (f a) (f b) := by
  refine ⟨conn_map h e a b,fun hab => ?_⟩
  simpa only [symm_apply_apply] using conn_map (rev_map h) (rev_map e) _ _ hab

theorem cyc_congr {f : D ≃ E} (h : ∀ a, f (σ a) = ρ (f a)) : cyc σ = cyc ρ :=
  Nat.card_congr (Quotient.congr f (orb_map_iff h))

theorem Flat.pull [Fintype D] [Fintype E] {f : D ≃ E} (hf : Flat ρ β)
    (h : ∀ a, f (σ a) = ρ (f a)) (e : ∀ a, f (α a) = β (f a)) :
    Flat σ α := by
  have hc : comps σ α = comps ρ β :=
    Nat.card_congr (Quotient.congr f (conn_map_iff h e))
  have he : ∀ a, f ((σ * α) a) = (ρ * β) (f a) := by
    intro a
    rw [Perm.mul_apply,h,e,Perm.mul_apply]
  unfold Flat
  rw [cyc_congr h,cyc_congr e,cyc_congr he,hc,Fintype.card_congr f]
  exact hf

/-- Keep exactly the pairs chosen by the injection and remove all unused
slots. On the retained darts the vertex equivalence relation is inherited. -/
theorem Flat.induce [Fintype D] [Fintype E] {f : D → E}
    (hf : Flat ρ β) (hi : Function.Involutive β)
    (hj : Function.Injective f) (he : ∀ a, f (α a) = β (f a)) :
    ∃ σ : Perm D, Flat σ α ∧ ∀ a b, orb σ a b ↔ orb ρ (f a) (f b) := by
  classical
  let s := Set.range f
  have hs : ∀ a ∈ s, β a ∈ s := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,he a⟩
  obtain ⟨β',hf',_,hβ,hbo⟩ := hf.delete_outside hi s hs
  obtain ⟨ρ',ht,hρ,hro⟩ := hf'.detach_outside s
  let u := ρ'.subtypePerm (p := fun a => a ∈ s) (Restrict.closed hro)
  let v := β'.subtypePerm (p := fun a => a ∈ s) (Restrict.closed hbo)
  have hu (a : s) : (u a).val = ρ' a.val := rfl
  have hv (a : s) : (v a).val = β' a.val := rfl
  have hp : Flat u v := by
    convert Restrict.flat ht hu hro hv hbo using 1
  let g : D ≃ s := Equiv.ofInjective f hj
  let σ := g.symm.permCongr u
  have hσ (a : D) : g (σ a) = u (g a) := by simp [σ, permCongr_apply]
  have hα (a : D) : g (α a) = v (g a) := by
    apply Subtype.ext
    rw [hv,hβ _ (g a).property]
    exact he a
  refine ⟨σ,hp.pull hσ hα,fun a b => ?_⟩
  exact (orb_map_iff hσ a b).trans
    ((Restrict.orb_iff hu hro (g a) (g b)).trans (hρ _ (g a).property _ (g b).property))

end Planar.Rotation
end

-- Planar.Embedding
section
/-!
# From a topological drawing to a combinatorial plane embedding

The result uses exactly the oriented edges of the graph. The permutations
fix the vertex incidence and the inverse-edge convention of the earlier
PlanarTw2 combinatorial maps. Isolated vertices require no darts.
-/

namespace Planar.Rotation
open Equiv

variable {V D : Type} {G : SimpleGraph V}

def reverse (G : SimpleGraph V) : Perm G.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_symm
  right_inv := SimpleGraph.Dart.symm_symm

/-- A rotation at every nonisolated vertex, with genus zero in each component. -/
structure Plane [Fintype G.Dart] (σ : Perm G.Dart) : Prop where
  flat : Flat σ (reverse G)
  order : ∀ a b, orb σ a b ↔ a.toProd.1 = b.toProd.1

theorem Realizes.choose_darts [Fintype D] [LinearOrder V]
    {ρ β : Perm D} {b : V → D} (h : Realizes G ρ β b) :
    ∃ f : G.Dart → D, Function.Injective f ∧ (∀ a, f (reverse G a) = β (f a)) ∧
      ∀ a c, orb ρ (f a) (f c) ↔ a.toProd.1 = c.toProd.1 := by
  classical
  choose pick ha hb using fun d : G.Dart => h.edges _ _ d.adj
  let f (a : G.Dart) := if a.toProd.1 < a.toProd.2 then pick a else β (pick a.symm)
  have he (a : G.Dart) : f a.symm = β (f a) := by
    change (if a.toProd.2 < a.toProd.1 then pick a.symm else β (pick a.symm.symm)) = _
    rw [SimpleGraph.Dart.symm_symm]
    rcases lt_or_gt_of_ne a.adj.ne with hlt | hgt
    · simp [f,hlt,not_lt_of_ge hlt.le]
    · simp [f,hgt,not_lt_of_ge hgt.le,h.inv (pick a.symm)]
  have hs (a : G.Dart) : orb ρ (f a) (b a.toProd.1) := by
    dsimp [f]
    split
    · exact ha a
    · exact hb a.symm
  have hh (a c : G.Dart) : orb ρ (f a) (f c) ↔ a.toProd.1 = c.toProd.1 := by
    constructor
    · intro hor
      exact h.sep _ _ ((orb ρ).trans ((orb ρ).symm (hs a)) ((orb ρ).trans hor (hs c)))
    · intro hac
      exact (orb ρ).trans (hs a) ((orb ρ).symm (by rw [hac]; exact hs c))
  refine ⟨f,?_,he,hh⟩
  intro a c hac
  have he' : f a.symm = f c.symm := by rw [he,he,hac]
  exact SimpleGraph.Dart.ext _ _ (Prod.ext
    ((hh a c).mp (hac ▸ (orb ρ).refl (f a)))
    ((hh a.symm c.symm).mp (he' ▸ (orb ρ).refl (f a.symm))))

theorem Realizes.plane [Fintype D] [LinearOrder V] [Fintype G.Dart]
    {ρ β : Perm D} {b : V → D} (h : Realizes G ρ β b) :
    ∃ σ : Perm G.Dart, Plane σ := by
  obtain ⟨_,hj,he,ho⟩ := h.choose_darts
  obtain ⟨σ,hf,hs⟩ := h.flat.induce h.inv hj he
  exact ⟨σ,hf,fun a b => (hs a b).trans (ho a b)⟩

/-- In particular, the drawing promise in the statement of b2-tcs-0771
implies the existence of an ordinary plane embedding. -/
theorem plane_of_drawing {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart]
    (hp : OMA.S_b2_tcs_0771.IsPlanar G) : ∃ σ : Perm G.Dart, Plane σ := by
  obtain ⟨D,_,_,_,_,h⟩ := plane_slots hp
  exact h.plane

end Planar.Rotation
end

-- Planar.DemandGraph
section
/-!
# Ordinary graph connectivity in signed sweep arguments

Orient ordinary edges arbitrarily in the list. Repetitions are harmless.
Induced connectivity of a charged set gives exactly the no-split
hypothesis used by the movement arguments.
-/

namespace Planar.Demand

open Finset Sweep

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {es : Edges V}
  {B C : Finset V}

def Enumerates (G : SimpleGraph V) (es : Edges V) : Prop :=
  ∀ a b, G.Adj a b ↔ (a,b) ∈ es ∨ (b,a) ∈ es

theorem reach_iff {A : Type*} {H : SimpleGraph A} (p : A → Prop)
    (h : ∀ a b, H.Adj a b → (p a ↔ p b)) {x y : A} (hu : H.Reachable x y) :
    p x ↔ p y := by
  obtain ⟨w⟩ := hu
  induction w with
  | nil => exact Iff.rfl
  | cons he _ ih => exact (h _ _ he).trans ih

omit [DecidableEq V] in
theorem Enumerates.connects (he : Enumerates G es) :
    Connects es ↔ G.Preconnected := by
  constructor
  · intro h a b
    have hg (e : V × V) (hm : e ∈ es) :
        G.Reachable a e.1 ↔ G.Reachable a e.2 := by
      have ha := (he _ _).mpr (Or.inl hm)
      exact ⟨fun h' => h'.trans ha.reachable,fun h' => h'.trans ha.symm.reachable⟩
    exact (h _ hg a b).mp (.refl a)
  · intro h p hp a b
    apply reach_iff p _ (h a b)
    intro x y hxy
    rcases (he _ _).mp hxy with hh|hh
    · exact hp _ hh
    · exact (hp _ hh).symm

theorem Enumerates.spans (he : Enumerates G es) :
    Spans es B ↔ (G.induce (B : Set V)).Preconnected := by
  classical
  constructor
  · intro h a b
    let H := G.induce (B : Set V)
    let C := B.filter fun x => ∃ hx : x ∈ B, H.Reachable a ⟨x,hx⟩
    have hm (x : V) (hx : x ∈ B) :
        x ∈ C ↔ H.Reachable a ⟨x,hx⟩ := by
      exact ⟨fun hh => ((mem_filter.mp hh).2).elim (fun _ hw => hw),
        fun hw => mem_filter.mpr ⟨hx,hx,hw⟩⟩
    by_contra hn
    have hcb : C ⊂ B := ⟨filter_subset _ _,fun h' => hn ((hm b b.property).mp (h' b.property))⟩
    obtain ⟨⟨x,y⟩,hxy,hsub,hs⟩ := h C hcb ⟨a,(hm a a.property).mpr (.refl _)⟩
    have hx : x ∈ B := hsub (by simp)
    have hy : y ∈ B := hsub (by simp)
    have hadj : H.Adj ⟨x,hx⟩ ⟨y,hy⟩ := (he x y).mpr (Or.inl hxy)
    apply (split_pair _ _ C).mp hs
    rw [hm x hx,hm y hy]
    exact ⟨fun h' => h'.trans hadj.reachable,fun h' => h'.trans hadj.symm.reachable⟩
  · intro h C hcb hc
    obtain ⟨a,ha⟩ := hc
    obtain ⟨b,hb,hb'⟩ := exists_of_ssubset hcb
    by_contra hn
    have heq (x y : (B : Set V)) (hxy : (G.induce (B : Set V)).Adj x y) :
        x.val ∈ C ↔ y.val ∈ C := by
      have hx : x.val ∈ B := x.property
      have hy : y.val ∈ B := y.property
      by_contra h'
      apply hn
      rcases (he x y).mp hxy with hh|hh
      · exact ⟨(x,y),hh,by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,hy],(split_pair _ _ C).mpr h'⟩
      · exact ⟨(y,x),hh,by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,hy],(split_pair _ _ C).mpr (fun h'' => h' h''.symm)⟩
    exact hb' ((reach_iff (fun x : (B : Set V) => x.val ∈ C) heq
      (h ⟨a,hcb.1 ha⟩ ⟨b,hb⟩)).mp ha)

end Planar.Demand
end

-- Planar.SweepRimGraph
section
/-!
# Rims of the original graph

For a plane rotation of the challenge graph, the sites are its sorted
undirected edges. A dart of the graph contributes one ordinary edge
from its own site to the next site at its vertex. The charged supports
are exactly the stars used to construct the candidate decomposition.
-/

namespace Planar.Sweep

open Finset Demand OMA.S_b2_tcs_0771

namespace Rims

variable {α V D : Type*} [DecidableEq α] [DecidableEq V] [Fintype D]
  (r : Rims α D V)

omit [DecidableEq α] [DecidableEq V] in
theorem site_agree {p : α → Prop} (hp : ∀ e ∈ r.edges, p e.1 ↔ p e.2)
    {a b : D} (h : r.vertex a = r.vertex b) : p (r.site a) ↔ p (r.site b) :=
  r.cyclic (fun d => p (r.site d)) (fun d => (hp _ (r.edge_mem d)).symm) a b h

theorem connects {G : SimpleGraph V} (hc : G.Preconnected)
    (hs : Function.Surjective r.site)
    (hj : ∀ ⦃v w⦄, G.Adj v w → ∃ x, x ∈ r.star v ∧ x ∈ r.star w) :
    Connects r.edges := by
  intro p hp a b
  obtain ⟨i,rfl⟩ := hs a
  obtain ⟨j,rfl⟩ := hs b
  let q := fun v => ∃ d, r.vertex d = v ∧ p (r.site d)
  have he (d : D) : q (r.vertex d) ↔ p (r.site d) := by
    constructor
    · rintro ⟨e,he,hp'⟩
      exact (r.site_agree hp he).mp hp'
    · exact fun h => ⟨d,rfl,h⟩
  rw [← he i, ← he j]
  apply reach_iff q _ (hc _ _)
  intro x y hxy
  obtain ⟨a,ha,hb⟩ := hj hxy
  obtain ⟨d,hd,hd'⟩ := r.mem_star.mp ha
  obtain ⟨e,he',he''⟩ := r.mem_star.mp hb
  rw [← hd, ← he', he d, he e, hd',he'']

end Rims

namespace Medial

variable {n : ℕ} {G : SimpleGraph (Fin n)}

def site (d : G.Dart) : Edge G :=
  if h : d.toProd.1 < d.toProd.2 then ⟨d.toProd,h,d.adj⟩
  else ⟨d.toProd.swap,lt_of_le_of_ne (le_of_not_gt h) d.adj.ne.symm,d.adj.symm⟩

def dart (e : Edge G) : G.Dart := ⟨e.val,e.property.2⟩

@[simp] theorem site_dart (e : Edge G) : site (dart e) = e := by
  simp [site,dart,e.property.1]

@[simp] theorem site_symm (d : G.Dart) : site d.symm = site d := by
  rcases lt_or_gt_of_ne d.adj.ne with h | h
  · simp [site,SimpleGraph.Dart.symm,h,h.not_gt]
  · simp [site,SimpleGraph.Dart.symm,h,h.not_gt]

theorem site_end (d : G.Dart) :
    d.toProd.1 = (site d).val.1 ∨ d.toProd.1 = (site d).val.2 := by
  unfold site
  split
  · exact .inl rfl
  · exact .inr rfl

variable [Fintype G.Dart] {σ : Equiv.Perm G.Dart}

def rims (h : Rotation.Plane σ) : Rims (Edge G) G.Dart (Fin n) where
  rotate := σ
  site := site
  vertex := fun d => d.toProd.1
  preserves d := (h.order ..).mp (Rotation.orb_apply σ d)
  cyclic p hp a b h' := Iff.of_eq
    (Rotation.orb_const (f := p) (fun d => propext (hp d)) a b ((h.order ..).mpr h'))

theorem star_iff (h : Rotation.Plane σ) (v : Fin n) (e : Edge G) :
    e ∈ (rims h).star v ↔ v = e.val.1 ∨ v = e.val.2 := by
  rw [(rims h).mem_star]
  constructor
  · rintro ⟨d,rfl,rfl⟩
    exact site_end d
  · rintro (he | he)
    · exact ⟨dart e,he.symm,site_dart e⟩
    · exact ⟨(dart e).symm,he.symm,(site_symm _).trans (site_dart e)⟩

theorem connected (h : Rotation.Plane σ) (hc : G.Preconnected) :
    Connects (rims h).edges := by
  apply (rims h).connects hc (fun e => ⟨dart e,site_dart e⟩)
  intro x y hxy
  obtain ⟨e,hx,hy⟩ := Tree.Incidence.edge_of_adj hxy
  exact ⟨e,(star_iff h x e).mpr hx,(star_iff h y e).mpr hy⟩

variable [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem star_count (h : Rotation.Plane σ) : (rims h).stars.length = n := by
  rw [(rims h).stars_length,Fintype.card_fin]

theorem star_eq (h : Rotation.Plane σ) (hn : ∀ x, ∃ y, G.Adj x y) (v : Fin n) :
    (rims h).star v = (Tree.Incidence.ofEdges G hn).star v := by
  ext e
  rw [star_iff]
  simp [Tree.Incidence.ofEdges]

theorem face_cost (h : Rotation.Plane σ) (hn : ∀ x, ∃ y, G.Adj x y)
    (X Y : Finset (Edge G)) :
    cost (faces (rims h).stars) X Y =
      (((Tree.Incidence.ofEdges G hn).boundary X ∪
        (Tree.Incidence.ofEdges G hn).boundary Y).card : ℤ) := by
  let I := Tree.Incidence.ofEdges G hn
  have he : I.boundary X ∪ I.boundary Y = univ.filter (fun v => Pays (I.star v) X Y) := by
    apply Finset.ext
    intro v
    rw [Finset.mem_union, I.mem_boundary, I.mem_boundary, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _,h⟩,fun h => h.2⟩
  rw [(rims h).face_sum,he]
  simp_rw [star_eq h hn]
  change ∑ v, fee (I.star v) X Y = _
  simp [fee,bit]

end Medial

end Planar.Sweep
end

-- Planar.SweepRimOrder
section
/-!
# The integral order of a mask

The order equals half the ordinary cut size. The parity proof does
not need an assumption about the number of darts at a site. The more
specific two-dart condition gives order at most two on singletons.
-/

namespace Planar.Sweep.Rims

open Finset Demand

variable {α D V : Type*} [DecidableEq α] [Fintype D]
  (r : Rims α D V) {X Y : Finset α}

noncomputable def order (X : Finset α) : ℕ := (cutSize r.edges X).toNat / 2

theorem twice_order (X : Finset α) : cutSize r.edges X = 2 * (r.order X : ℤ) := by
  obtain ⟨n,hn⟩ := r.even_cut X
  have hh := cutSize_nonneg r.edges X
  unfold order
  omega

@[simp] theorem order_empty : r.order ∅ = 0 := by
  have h := r.twice_order ∅
  rw [cutSize_empty] at h
  omega

@[simp] theorem order_compl [Fintype α] (X : Finset α) :
    r.order Xᶜ = r.order X := by
  rw [order,order,cutSize_compl]

theorem submodular (X Y : Finset α) :
    r.order (X ∩ Y) + r.order (X ∪ Y) ≤ r.order X + r.order Y := by
  have h : cutSize r.edges (X ∩ Y) + cutSize r.edges (X ∪ Y) ≤
      cutSize r.edges X + cutSize r.edges Y :=
    cost_pair (ordinary r.edges 1) (fun D => fee_meet D Subset.rfl Y)
  simp only [r.twice_order] at h
  omega

theorem order_union (hd : Disjoint X Y) :
    (r.order (X ∪ Y) : ℤ) = r.order X + (r.order Y : ℤ) - crossSize r.edges X Y := by
  have h := cutSize_union r.edges hd
  simp only [r.twice_order] at h
  omega

theorem fork (h : X ⊆ Y) :
    cost (ordinary r.edges 1) X Y =
      (r.order X : ℤ) + r.order (Y \ X) + r.order Y := by
  have hh := ordinary_fork r.edges h
  simp only [r.twice_order] at hh
  omega

theorem order_of_component (h : Component r.edges X Y) : r.order X ≤ r.order Y := by
  have hh := h.cut_le
  simp only [r.twice_order] at hh
  omega

theorem end_count (x : α) :
    ∑ d, bit (r.site (r.rotate d) = x) = ∑ d, bit (r.site d = x) :=
  Fintype.sum_equiv r.rotate _ _ (fun _ => rfl)

theorem singleton_le (x : α) :
    (r.order {x} : ℤ) ≤ ∑ d, bit (r.site d = x) := by
  have hh : ∑ d, edgeFee {x} {x} (r.edge d) ≤ ∑ d,
      (bit (r.site d = x) + bit (r.site (r.rotate d) = x)) := by
    apply sum_le_sum
    intro d _
    by_cases h : r.site d = x <;> by_cases h' : r.site (r.rotate d) = x <;>
      simp [edgeFee,edge,split_pair,bit,h,h']
    split <;> decide
  rw [sum_add_distrib,r.end_count,← r.cut_sum,r.twice_order] at hh
  omega

theorem singleton_eq (x : α) (h : ∀ d, r.site d ≠ r.site (r.rotate d)) :
    (r.order {x} : ℤ) = ∑ d, bit (r.site d = x) := by
  have hh : ∑ d, edgeFee {x} {x} (r.edge d) = ∑ d,
      (bit (r.site d = x) + bit (r.site (r.rotate d) = x)) := by
    apply sum_congr rfl
    intro d _
    by_cases hx : r.site d = x
    · have hy : r.site (r.rotate d) ≠ x := fun hy => h d (hx.trans hy.symm)
      simp [edgeFee,edge,split_pair,bit,hx,hy]
    · simp [edgeFee,edge,split_pair,bit,hx]
  rw [sum_add_distrib,r.end_count,← r.cut_sum,r.twice_order] at hh
  omega

variable [Fintype V] [DecidableEq V]

theorem faces_le_order (X : Finset α) : cost (faces r.stars) X X ≤ (r.order X : ℤ) := by
  have h : 2 * cost (faces r.stars) X X ≤ cutSize r.edges X := r.rim_bound Subset.rfl
  rw [r.twice_order] at h
  omega

theorem order_iff_low {u : ℕ} {t : ℕ} (ht : u < t) (X : Finset α) :
    cost (weighted r.edges r.stars t) X X ≤ threshold t u ↔ r.order X ≤ u := by
  rw [r.low (show (u : ℤ) < (t : ℤ) by omega) X,r.twice_order]
  omega

end Planar.Sweep.Rims
end

-- Planar.RotationSparse
section
/-!
# Counting faces of length at least four

For a plane rotation system of a simple graph with minimum degree at
least two, there are no faces of length one or two. If the graph has
no triangle then every face uses at least four distinct darts.
-/

namespace Planar.Rotation
open Equiv

variable {V D : Type} {G : SimpleGraph V} {σ : Perm G.Dart}

/-- A uniform supply of distinct elements in each orbit bounds its count. -/
theorem cyc_mul_le [Fintype D] (π : Perm D) {k : ℕ} (p : D → Fin k → D)
    (h : ∀ a i, orb π (p a i) a) (hi : ∀ a, Function.Injective (p a)) :
    cyc π * k ≤ Fintype.card D := by
  classical
  let f (z : Quotient (orb π) × Fin k) := p (Quotient.out z.1) z.2
  have he (q : Quotient (orb π)) (i : Fin k) : Quotient.mk (orb π) (f (q,i)) = q :=
    (Quotient.sound (h q.out i)).trans (Quotient.out_eq _)
  have hj : Function.Injective f := by
    rintro ⟨q,i⟩ ⟨r,j⟩ hij
    have hq : q = r := (he q i).symm.trans
      ((congrArg (Quotient.mk (orb π)) hij).trans (he r j))
    subst r
    exact Prod.ext rfl (hi q.out hij)
  have hc := Nat.card_le_card_of_injective f hj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := D)] at hc
  exact hc

theorem reverse_ne (a : G.Dart) : reverse G a ≠ a := by
  intro h
  exact a.adj.ne (congrArg (fun z : G.Dart => z.toProd.1) h).symm

theorem reverse_count [Fintype G.Dart] :
    cyc (reverse G) * 2 ≤ Fintype.card G.Dart := by
  apply cyc_mul_le _ (fun a i => if i = 0 then a else reverse G a)
  · intro a i
    split
    · exact (orb _).refl _
    · exact orb_apply _ _
  · intro a i j hij
    dsimp only at hij
    split at hij <;> split at hij <;> first | omega | exact (reverse_ne a hij).elim |
      exact (reverse_ne a hij.symm).elim

def HasOther (G : SimpleGraph V) : Prop :=
  ∀ a : G.Dart, ∃ y, G.Adj a.toProd.1 y ∧ a.toProd.2 ≠ y

def NoTriangle (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a

def faceStep (σ : Perm G.Dart) := σ * reverse G

variable [Fintype G.Dart]

theorem Plane.turn_ne (h : Plane σ) (hm : HasOther G) (a : G.Dart) :
    σ a ≠ a := by
  obtain ⟨y,hy,hne⟩ := hm a
  let b : G.Dart := ⟨(a.toProd.1,y),hy⟩
  have hab : b ≠ a := fun e => hne (congrArg (fun z : G.Dart => z.toProd.2) e).symm
  exact fun h' => not_orb_fixed h' hab ((h.order a b).mpr rfl)

theorem Plane.advance (h : Plane σ) (a : G.Dart) :
    (faceStep σ a).toProd.1 = a.toProd.2 :=
  (h.order _ _).mp (orb_apply σ (reverse G a))

theorem Plane.no_loop (h : Plane σ) (a : G.Dart) : faceStep σ a ≠ a := by
  intro he
  have ht := h.advance a
  rw [he] at ht
  exact a.adj.ne ht

theorem Plane.no_digon (h : Plane σ) (hm : HasOther G) (a : G.Dart) :
    faceStep σ (faceStep σ a) ≠ a := by
  intro he
  have ht := h.advance (faceStep σ a)
  rw [he] at ht
  exact h.turn_ne hm (reverse G a) (SimpleGraph.Dart.ext _ _ (Prod.ext (h.advance a) ht.symm))

theorem Plane.no_trigon (h : Plane σ) (hg : NoTriangle G) (a : G.Dart) :
    faceStep σ (faceStep σ (faceStep σ a)) ≠ a := by
  intro he
  have ha := a.adj
  have hb := (faceStep σ a).adj
  have hc := (faceStep σ (faceStep σ a)).adj
  rw [← h.advance a] at ha
  rw [← h.advance (faceStep σ a)] at hb
  rw [← h.advance (faceStep σ (faceStep σ a)), he] at hc
  exact hg _ _ _ ha hb hc

theorem no_equal_powers (π : Perm D) (a : D) (k : ℕ)
    (h : ∀ n : ℕ, 0 < n → n < k → (π ^ n) a ≠ a) :
    Function.Injective (fun i : Fin k => (π ^ i.val) a) := by
  have hn (i j : Fin k) (hij : i < j) : (π ^ i.val) a ≠ (π ^ j.val) a := by
    intro he
    have hh : j.val = i.val + (j.val-i.val) := by omega
    rw [hh,pow_add,Perm.mul_apply] at he
    exact h (j.val-i.val) (by omega) (by omega) ((π ^ i.val).injective he.symm)
  intro i j he
  exact le_antisymm (le_of_not_gt (fun h => hn _ _ h he.symm))
    (le_of_not_gt (fun h => hn _ _ h he))

theorem Plane.face_count (h : Plane σ) (hm : HasOther G) (hg : NoTriangle G) :
    cyc (faceStep σ) * 4 ≤ Fintype.card G.Dart := by
  apply cyc_mul_le _ (fun a i => (faceStep σ ^ i.val) a)
  · intro a i
    exact (orbitRel_zpowers_iff _ _ _).mpr ⟨i.val,by simp⟩
  · intro a
    refine no_equal_powers _ _ _ ?_
    intro n hn hk
    have hor : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hor with rfl|rfl|rfl
    · simpa only [pow_one] using h.no_loop a
    · simpa only [pow_two, Perm.mul_apply] using h.no_digon hm a
    · simpa only [pow_succ', pow_zero, Perm.one_apply, Perm.mul_apply] using h.no_trigon hg a

theorem Plane.vertex_count [Fintype V] (h : Plane σ) : cyc σ ≤ Fintype.card V := by
  let v : Quotient (orb σ) → V := Quotient.lift (fun a : G.Dart => a.toProd.1)
    (fun _ _ => (h.order _ _).mp)
  have hi : Function.Injective v := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact fun he => Quotient.sound ((h.order a b).mpr he)
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective v hi

theorem Plane.triangle_free [Fintype V] [Nonempty G.Dart] (h : Plane σ)
    (hm : HasOther G) (hg : NoTriangle G) :
    Fintype.card G.Dart + 8 ≤ 4 * Fintype.card V := by
  have hv := h.vertex_count
  have he := reverse_count (G := G)
  have hf := h.face_count hm hg
  have : Nonempty (Quotient (conn σ (reverse G))) :=
    ⟨Quotient.mk _ (Classical.choice (inferInstance : Nonempty G.Dart))⟩
  have hc : 0 < comps σ (reverse G) := Nat.card_pos
  have ht := h.flat
  unfold Flat at ht
  unfold faceStep at hf
  omega

end Planar.Rotation
end

-- Planar.TreeLayout
section
/-!
# Candidate bags supplied by a carving

A rooted binary tree of sites supplies one endpoint bag at each leaf
and a mixed-star bag at each fork. A cut order dominating the vertex
boundary and bounded by `K` gives bags of size at most `3K/2` at forks.
The bramble criterion proves that it suffices to attain the candidate
goal for precisely these bags.
-/

open SimpleGraph

namespace Planar.Tree

variable {V α : Type*} {G : SimpleGraph V}

/-- A trivalent tree rooted by subdividing an edge. -/
inductive Layout (α : Type*) where
  | leaf (e : α)
  | fork (left right : Layout α)

namespace Layout

variable [DecidableEq α] {T : Layout α}

def sites : Layout α → Finset α
  | .leaf e => {e}
  | .fork L R => L.sites ∪ R.sites

lemma sites_nonempty (T : Layout α) : T.sites.Nonempty := by
  induction T with
  | leaf => simp [sites]
  | fork _ _ ih _ => exact ih.mono Finset.subset_union_left

/-- Upper bound on every shore, with disjointness of sibling shores. -/
inductive Bounded (ord : Finset α → ℕ) (K : ℕ) : Layout α → Prop
  | leaf {e : α} : ord {e} ≤ K → Bounded ord K (.leaf e)
  | fork {L R : Layout α} :
      Bounded ord K L → Bounded ord K R → Disjoint L.sites R.sites →
      ord (L.sites ∪ R.sites) ≤ K → Bounded ord K (.fork L R)

lemma Bounded.order {ord : Finset α → ℕ} {K : ℕ} (h : T.Bounded ord K) :
    ord T.sites ≤ K := by
  cases h with
  | leaf h => exact h
  | fork _ _ _ h => exact h

variable [Fintype V] [DecidableEq V]

def bags (I : Incidence G α) : Layout α → List (Finset V)
  | .leaf e => [I.support {e}]
  | .fork L R => (I.boundary L.sites ∪ I.boundary R.sites) :: (bags I L ++ bags I R)

lemma Bounded.bags_length {ord : Finset α → ℕ} {K : ℕ} (h : T.Bounded ord K)
    (I : Incidence G α) : (T.bags I).length + 1 = 2 * T.sites.card := by
  induction h with
  | leaf => simp [sites, bags]
  | fork _ _ hd _ ih₁ ih₂ =>
    rw [bags, List.length_cons, List.length_append, sites, Finset.card_union_of_disjoint hd]
    omega

end Layout

namespace Incidence

variable [Fintype V] [DecidableEq V] [DecidableEq α] (I : Incidence G α) {X Y : Finset α}

lemma boundary_fork_subset (hd : Disjoint X Y) :
    I.boundary X ⊆ (I.boundary X ∩ I.boundary Y) ∪ I.boundary (X ∪ Y) := by
  intro v hv
  by_cases hy : v ∈ I.boundary Y
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hy⟩)
  · obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := I.mem_boundary.mp hv
    have hay := Finset.disjoint_left.mp hd hax
    have hby : b ∉ Y := fun h =>
      hy (I.mem_boundary.mpr ⟨⟨b, hb, h⟩, a, ha, hay⟩)
    exact Finset.mem_union_right _ (I.mem_boundary.mpr
      ⟨⟨a, ha, Finset.mem_union_left _ hax⟩, b, hb,
        fun h => (Finset.mem_union.mp h).elim hbx hby⟩)

lemma twice_fork_le (hd : Disjoint X Y) :
    2 * (I.boundary X ∪ I.boundary Y).card ≤
      (I.boundary X).card + (I.boundary Y).card + (I.boundary (X ∪ Y)).card := by
  have hr := I.boundary_fork_subset hd.symm
  rw [Finset.inter_comm, Finset.union_comm Y X] at hr
  have hs := Finset.union_subset (I.boundary_fork_subset hd) hr
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have he := Finset.card_union_add_card_inter (I.boundary X) (I.boundary Y)
  omega

end Incidence

namespace Layout

variable [Fintype V] [DecidableEq V] [DecidableEq α] {I : Incidence G α}
    {T : Layout α} {ord : Finset α → ℕ} {K : ℕ}

theorem Bounded.bag_bound (h : T.Bounded ord K)
    (hord : ∀ X, (I.boundary X).card ≤ ord X)
    (hleaf : ∀ e, 2 * (I.support {e}).card ≤ 3 * K) :
    ∀ B ∈ T.bags I, 2 * B.card ≤ 3 * K := by
  induction h with
  | leaf => simpa [bags] using hleaf _
  | @fork L R hl hr hd hu ihl ihr =>
    intro B hb
    rw [bags, List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | hb | hb
    · have h₁ := (hord _).trans hl.order
      have h₂ := (hord _).trans hr.order
      have h₃ := (hord _).trans hu
      have hf := I.twice_fork_le hd
      omega
    · exact ihl B hb
    · exact ihr B hb

variable [Fintype α]

/-- A bramble missing a bag at every node of the subtree has a member
entirely in the interior of its complement. -/
lemma missed_bags (b : Bramble G) (T : Layout α)
    (h : ∀ B ∈ T.bags I, ¬b.Hits B) :
    ∃ C ∈ b.members, C ⊆ I.interior T.sitesᶜ := by
  classical
  have avoid {W : Finset V} (hn : ¬b.Hits W) :
      ∃ F ∈ b.members, Disjoint F W := by
    unfold Bramble.Hits at hn
    push Not at hn
    obtain ⟨F, hf, hd⟩ := hn
    exact ⟨F, hf, Finset.disjoint_left.mpr fun _ hv => hd _ hv⟩
  induction T with
  | leaf e =>
    obtain ⟨F, hf, hd⟩ := avoid (h (I.support {e}) (by simp [bags]))
    refine ⟨F, hf, fun v hv => I.mem_interior.mpr (fun x hx => Finset.mem_compl.mpr ?_)⟩
    exact fun he => Finset.disjoint_left.mp hd hv (I.mem_support.mpr ⟨x, hx, he⟩)
  | fork L R ihl ihr =>
    obtain ⟨A, ha, has⟩ := ihl (fun _ hb => h _ (by simp [bags, hb]))
    obtain ⟨B, hb, hbs⟩ := ihr (fun _ hc => h _ (by simp [bags, hc]))
    obtain ⟨F, hf, hd⟩ := avoid (h (I.boundary L.sites ∪ I.boundary R.sites) (by simp [bags]))
    refine ⟨F, hf, fun v hv => I.mem_interior.mpr (fun x hx => Finset.mem_compl.mpr ?_)⟩
    intro he
    rcases Finset.mem_union.mp he with hl | hr
    · have hs := I.interior_of_connected (b.connected F hf)
        (hd.mono_right Finset.subset_union_left) hv hx hl
      exact b.touches A ha F hf ((I.apart disjoint_compl_left).mono has hs)
    · have hs := I.interior_of_connected (b.connected F hf)
        (hd.mono_right Finset.subset_union_right) hv hx hr
      exact b.touches B hb F hf ((I.apart disjoint_compl_left).mono hbs hs)

theorem hit_bag (b : Bramble G) (I : Incidence G α) (hT : T.sites = Finset.univ) :
    ∃ B ∈ T.bags I, b.Hits B := by
  by_contra hn
  push Not at hn
  obtain ⟨C, hc, hs⟩ := missed_bags b T hn
  obtain ⟨⟨v, hv⟩⟩ := (b.connected C hc).nonempty
  rw [hT, Finset.compl_univ, I.interior_empty] at hs
  exact Finset.notMem_empty v (hs hv)

theorem small_iff_candidates [DecidableRel G.Adj] (I : Incidence G α)
    (hT : T.sites = Finset.univ) :
    Small G K ↔ ∀ B ∈ T.bags I, Candidate G K B := by
  constructor
  · exact fun h _ _ => Candidate.of_small h _
  · intro h
    by_contra hn
    obtain ⟨b, hb⟩ := exists_obstruction hn
    obtain ⟨B, hm, hh⟩ := hit_bag b I hT
    exact (h B hm).misses_obstruction hb hh

end Layout

end Planar.Tree
end

-- Planar.SweepMedial
section
/-!
# Medial orders on the target edge labels

There are exactly two darts per site. The permutation argument gives
singleton order at most two, with equality if every vertex incident to
an edge has another incident edge. The order dominates the vertex
boundary in the tree certificate, including graphs with parallel medial
edges.
-/

namespace Planar.Sweep.Medial

open Finset Demand OMA.S_b2_tcs_0771

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem dart_of_site (d : G.Dart) : d = dart (site d) ∨ d = (dart (site d)).symm := by
  unfold site
  split
  · exact .inl rfl
  · exact .inr rfl

theorem site_iff (d : G.Dart) (e : Edge G) : site d = e ↔ d = dart e ∨ d = (dart e).symm := by
  constructor
  · rintro rfl
    exact dart_of_site d
  · rintro (rfl | rfl) <;> simp

theorem site_unique {d d' : G.Dart} (he : site d = site d') (hv : d.toProd.1 = d'.toProd.1) :
    d = d' := by
  have hh : d = d' ∨ d = d'.symm := by
    rcases (site_iff d _).mp he with h | h <;> rcases dart_of_site d' with h' | h'
    · exact .inl (h.trans h'.symm)
    · exact .inr (h.trans (by rw [h',SimpleGraph.Dart.symm_symm,site_symm,site_dart]))
    · exact .inr (h.trans (congrArg SimpleGraph.Dart.symm h'.symm))
    · exact .inl (h.trans h'.symm)
  rcases hh with hh | hh
  · exact hh
  · subst d
    exact (d'.adj.ne hv.symm).elim

variable [Fintype G.Dart] {σ : Equiv.Perm G.Dart}

theorem site_count (e : Edge G) : (∑ d : G.Dart, bit (site d = e)) = 2 := by
  have h : univ.filter (fun d : G.Dart => site d = e) = {dart e, (dart e).symm} := by
    ext d
    simp [site_iff]
  have hne : dart e ≠ (dart e).symm := fun h =>
    (dart e).adj.ne (congrArg (fun d : G.Dart => d.toProd.1) h)
  simp [bit,h,hne]

theorem singleton_le (h : Rotation.Plane σ) (e : Edge G) :
    (rims h).order {e} ≤ 2 := by
  have hh := (rims h).singleton_le e
  have he : (∑ d, bit ((rims h).site d = e)) = 2 := site_count e
  omega

theorem singleton_eq (h : Rotation.Plane σ) (hm : Rotation.HasOther G) (e : Edge G) :
    (rims h).order {e} = 2 := by
  have hn : ∀ d, (rims h).site d ≠ (rims h).site ((rims h).rotate d) :=
    fun d he => h.turn_ne hm d (site_unique he.symm ((rims h).preserves d))
  have hh := (rims h).singleton_eq e hn
  have he : (∑ d, bit ((rims h).site d = e)) = 2 := site_count e
  omega

variable [DecidableRel G.Adj]

theorem boundary_le (h : Rotation.Plane σ) (hn : ∀ x, ∃ y, G.Adj x y)
    (X : Finset (Edge G)) :
    ((Tree.Incidence.ofEdges G hn).boundary X).card ≤ (rims h).order X := by
  have hh := (rims h).faces_le_order X
  rw [face_cost h hn,union_idempotent] at hh
  omega

omit [Fintype G.Dart] in
theorem support_site (hn : ∀ x, ∃ y, G.Adj x y) (e : Edge G) :
    (Tree.Incidence.ofEdges G hn).support {e} = {e.val.1,e.val.2} := by
  ext v
  simp [Tree.Incidence.support,Tree.Incidence.ofEdges]

theorem bag_bound (h : Rotation.Plane σ) (hn : ∀ x, ∃ y, G.Adj x y)
    {T : Tree.Layout (Edge G)} {K : ℕ} (hK : 2 ≤ K)
    (ht : T.Bounded (rims h).order K) :
    ∀ B ∈ T.bags (Tree.Incidence.ofEdges G hn), 2 * B.card ≤ 3 * K := by
  apply ht.bag_bound (boundary_le h hn)
  intro e
  rw [support_site,card_pair e.property.1.ne]
  omega

theorem affordability (h : Rotation.Plane σ) (hn : ∀ x, ∃ y, G.Adj x y)
    (p : Finset (Edge G) → Prop) (K : ℕ) {X Y : Finset (Edge G)} (hxy : X ⊆ Y) :
    let r := rims h
    let I := Tree.Incidence.ofEdges G hn
    (refined (weighted r.edges r.stars (weight K n)) r.edges p).step X Y <
        cap (threshold (weight K n) ((K : ℤ) + 1)) ↔
      (I.boundary X ∪ I.boundary Y).card ≤ K ∧
        r.order X + r.order (Y \ X) + r.order Y ≤ 2 * (K + 1) := by
  have hh := (rims h).affordable p K hxy
  rw [Fintype.card_fin,face_cost h hn,(rims h).fork hxy] at hh
  dsimp only
  rw [hh]
  omega

end Planar.Sweep.Medial
end

-- Planar.SweepAttach
section
/-!
# Attaching a disjoint small set to a connected base

For the version of the attachment lemma used by group packing, the
parts outside the base already form independent components. Among those
meeting the base, one can always be joined while keeping the result low.
The two disjoint forks at that component have additive increments.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c Λ : ℤ} {K : ℕ}
  {X Y S O D A B C W U V E H P Q L N : Finset α}

theorem Spans.union_link (ha : Spans es A) (hb : Spans es B)
    (hd : Disjoint A B) (he : Links es A B) : Spans es (A ∪ B) := by
  obtain ⟨e,he,hsub,⟨a,ha',ha''⟩,b,hb',hb''⟩ := he.witness hd
  have hh : ¬ Disjoint A {e.1,e.2} := fun h => disjoint_left.mp h ha'' ha'
  have h' := ha.union_overlap (Spans.edge he) hh
  have hh' : ¬ Disjoint (A ∪ {e.1,e.2}) B := fun h =>
    disjoint_left.mp h (mem_union_right _ hb') ((mem_union.mp (hsub hb')).resolve_left hb'')
  have heq : A ∪ {e.1,e.2} ∪ B = A ∪ B :=
    Subset.antisymm (union_subset (union_subset subset_union_left hsub) subset_union_right)
      (union_subset_union subset_union_left Subset.rfl)
  rw [← heq]
  exact h'.union_overlap hb hh'

theorem Links.component (h : Links es B X) : ∃ D, Component es D X ∧ Links es B D := by
  obtain ⟨e,he,hh | hh⟩ := h
  · obtain ⟨D,hd,hsub⟩ := (spans_singleton es e.2).component
      (singleton_nonempty _) (singleton_subset_iff.mpr hh.2)
    exact ⟨D,hd,e,he,.inl ⟨hh.1,hsub (mem_singleton_self _)⟩⟩
  · obtain ⟨D,hd,hsub⟩ := (spans_singleton es e.1).component
      (singleton_nonempty _) (singleton_subset_iff.mpr hh.2)
    exact ⟨D,hd,e,he,.inr ⟨hh.1,hsub (mem_singleton_self _)⟩⟩

theorem Component.in_remainder (h : Component es D X) (he : Component es E (X \ D)) :
    Component es E X := by
  apply he.extend
  exact fun hh => h.closed (hh.symm.mono Subset.rfl he.subset)

theorem Component.increments (h : Component es D X) (hd : Disjoint B X) :
    cutSize es (B ∪ X) + cutSize es B =
      cutSize es (B ∪ D) + cutSize es (B ∪ (X \ D)) := by
  have hd' : Disjoint D (X \ D) :=
    disjoint_left.mpr fun _ ha hh => (mem_sdiff.mp hh).2 ha
  have he := crossSize_union es (hd.mono_right h.subset) (hd.mono_right sdiff_subset) hd'
  rw [union_sdiff_of_subset h.subset] at he
  have h₁ := cutSize_union es hd
  have h₂ := cutSize_union es (hd.mono_right h.subset)
  have h₃ := cutSize_union es (hd.mono_right (show X \ D ⊆ X from sdiff_subset))
  have h₄ := h.cut_add
  omega

theorem low_attachment {X : Finset α} (hd : Disjoint B X) (he : Links es B X)
    (hb : cutSize es B ≤ Λ) (hx : cutSize es (B ∪ X) ≤ Λ) :
    ∃ D, Component es D X ∧ Links es B D ∧ cutSize es (B ∪ D) ≤ Λ := by
  obtain ⟨D,hD,hlink⟩ := he.component
  by_cases hh : cutSize es (B ∪ D) ≤ Λ
  · exact ⟨D,hD,hlink,hh⟩
  have hi := hD.increments hd
  have hlt : cutSize es (B ∪ (X \ D)) < cutSize es B := by omega
  have hdis : Disjoint B (X \ D) := hd.mono_right sdiff_subset
  have he' : Links es B (X \ D) := by
    by_contra hn
    rw [cutSize_separate hdis hn] at hlt
    have := cutSize_nonneg es (X \ D)
    omega
  obtain ⟨E,hE,hE',hE''⟩ := low_attachment hdis he' hb (hlt.le.trans hb)
  exact ⟨E,hD.in_remainder hE,hE',hE''⟩
termination_by X.card
decreasing_by exact card_lt_card (Finset.sdiff_ssubset hD.subset hD.nonempty)

theorem AllDirect.separate (ha : AllDirect es ds masks c A) (hb : AllDirect es ds masks c B)
    (he : ¬ Links es A B) : AllDirect es ds masks c (A ∪ B) := by
  intro D hd
  by_cases hh : Disjoint D A
  · have hsub : D ⊆ B := fun _ h => (mem_union.mp (hd.subset h)).resolve_left
      (fun hh' => disjoint_left.mp hh h hh')
    exact hb (hd.restrict hsub subset_union_right)
  · obtain ⟨a,ha',ha''⟩ := not_disjoint_iff.mp hh
    have hs : (A ∪ B) \ A ⊆ B := fun _ h => (mem_union.mp (mem_sdiff.mp h).1).resolve_left
      (mem_sdiff.mp h).2
    have hsub := hd.connected.trapped hd.subset
      (fun he' => he (he'.mono Subset.rfl hs)) ⟨a,ha',ha''⟩
    exact ha (hd.restrict hsub subset_union_left)

/-- The disjoint joining rule from §5. Its numerical hypothesis is
written with the actual number of mixed ordinary edges. -/
def Joining (es : Edges α) (ds : Charges α) (masks : Finset α → Prop)
    (c : ℤ) (K : ℕ) :=
  ∀ ⦃B D⦄, Spans es B → Spans es D → Direct ds masks c B → Direct ds masks c D →
    Disjoint B D → Links es B D → cost ds (B ∪ D) (B ∪ D) ≤ c →
      cost (ordinary es 1) B (B ∪ D) ≤ 2 * (K : ℤ) + 1 → Direct ds masks c (B ∪ D)

theorem Joining.attach {B X : Finset α} (hj : Joining es ds masks c K)
    (ho : OrderRule es ds c Λ) (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3)
    (hn : B.Nonempty) (hs : Spans es B) (hB : Direct ds masks c B)
    (hd : Disjoint B X) (hl : cutSize es X ≤ Λ)
    (ha : AllDirect es ds masks c X) (hu : cost ds (B ∪ X) (B ∪ X) ≤ c) :
    AllDirect es ds masks c (B ∪ X) := by
  by_cases he : Links es B X
  · have hb := (ho B).mp hB.1
    obtain ⟨D,hD,he',hh⟩ := low_attachment hd he hb ((ho _).mp hu)
    have hdis := hd.mono_right hD.subset
    have hj' := hj hs hD.connected hB (ha hD) hdis he' ((ho _).mpr hh)
      (ordinary_fork_bound hK hdis hb (hD.cut_le.trans hl) hh)
    have hd' : Disjoint (B ∪ D) (X \ D) := disjoint_union_left.mpr
      ⟨hd.mono_right sdiff_subset,disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h⟩
    have hl' : cutSize es (X \ D) ≤ Λ := by
      have := hD.cut_add
      have := cutSize_nonneg es D
      omega
    have heq : B ∪ D ∪ (X \ D) = B ∪ X := by rw [union_assoc,union_sdiff_of_subset hD.subset]
    have hcost : cost ds (B ∪ D ∪ (X \ D)) (B ∪ D ∪ (X \ D)) ≤ c := by rwa [heq]
    rw [← heq]
    exact hj.attach ho hK (hn.mono subset_union_left) (hs.union_link hD.connected hdis he')
      hj' hd' hl' (fun _ h => ha (hD.in_remainder h)) hcost
  · have hb : AllDirect es ds masks c B := by
      intro D hh
      have hB' : Component es B B := ⟨hn,Subset.rfl,hs,by
        intro he'
        obtain ⟨a,ha⟩ := he'.symm.nonempty_left
        exact (mem_sdiff.mp ha).2 (mem_sdiff.mp ha).1⟩
      obtain ⟨a,ha⟩ := hh.nonempty
      rw [hh.same hB' (fun h => disjoint_left.mp h ha (hh.subset ha))]
      exact hB
    exact hb.separate ha he
termination_by X.card
decreasing_by exact card_lt_card (Finset.sdiff_ssubset hD.subset hD.nonempty)

theorem Joining.attachment (hj : Joining es ds masks c K)
    (ho : OrderRule es ds c Λ) (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3) :
    Attachment es ds masks c Λ :=
  fun _ _ => hj.attach ho hK

end Planar.Sweep
end

-- Planar.TreeMedial
section
/-!
# Realizing the abstract medial graph by a rotation

The ordinary edge list retains multiplicities for pricing. Its underlying
simple graph is used for connected components. The same edge list also
witnesses the additive increment formula used when joining direct masks.
-/

open SimpleGraph

namespace Planar.Tree.Medial

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y : Finset α} {es : Demand.Edges α}

structure Realizes (M : Medial I) (es : Demand.Edges α) : Prop where
  edges : Demand.Enumerates M.graph es
  size : ∀ X, Sweep.cutSize es X = 2 * (M.order X : ℤ)

namespace Realizes

lemma touch (h : M.Realizes es) : M.Touch X Y ↔ Sweep.Links es X Y := by
  constructor
  · rintro ⟨x, hx, y, hy, he⟩
    rcases (h.edges x y).mp he with he | he
    · exact ⟨_, he, .inl ⟨hx, hy⟩⟩
    · exact ⟨_, he, .inr ⟨hx, hy⟩⟩
  · rintro ⟨e, he, he' | he'⟩
    · exact ⟨_, he'.1, _, he'.2, (h.edges _ _).mpr (.inl he)⟩
    · exact ⟨_, he'.1, _, he'.2, (h.edges _ _).mpr (.inr he)⟩

lemma connected (h : M.Realizes es) :
    (M.graph.induce (X : Set α)).Connected ↔ X.Nonempty ∧ Sweep.Spans es X := by
  rw [h.edges.spans]
  constructor
  · exact fun hc => ⟨(induce_connected_iff_walks.mp hc).1, hc.preconnected⟩
  · rintro ⟨⟨x, hx⟩, hc⟩
    exact { preconnected := hc, nonempty := ⟨⟨x, hx⟩⟩ }

lemma component (h : M.Realizes es) :
    Component M.graph X Y ↔ Sweep.Component es Y X := by
  constructor
  · intro hc
    refine ⟨hc.nonempty, hc.subset, (h.connected.mp hc.connected).2, ?_⟩
    intro ht
    obtain ⟨x, hx, y, hy, he⟩ := h.touch.mpr ht
    exact hc.apart_rest.noEdge x hx y hy he
  · intro hc
    refine ⟨hc.subset, h.connected.mpr ⟨hc.nonempty, hc.connected⟩, ?_⟩
    intro x hx y hy he
    by_contra hn
    exact hc.closed (h.touch.mp ⟨x, hx, y, Finset.mem_sdiff.mpr ⟨hy, hn⟩, he⟩)

lemma add (h : M.Realizes es) (ha : Apart M.graph X Y) :
    M.order (X ∪ Y) = M.order X + M.order Y := by
  have hn : ¬Sweep.Links es X Y := by
    intro ht
    obtain ⟨x, hx, y, hy, he⟩ := h.touch.mpr ht
    exact ha.noEdge x hx y hy he
  have he := Sweep.cutSize_separate ha.disjoint hn
  simp only [h.size] at he
  omega

lemma ordinary [Nonempty α] (h : M.Realizes es) (hc : Demand.Connects es) : M.Ordinary := by
  refine ⟨⟨⟨h.edges.connects.mp hc⟩, fun _ _ => h.add⟩, ?_⟩
  intro X Y D hd hdis
  have he := (h.component.mp hd).increments hdis
  simp only [h.size] at he
  omega

lemma mixed (h : M.Realizes es) (hd : Disjoint X Y) :
    Demand.cost (Sweep.ordinary es 1) X (X ∪ Y) =
      (M.order X : ℤ) + M.order Y + M.order (X ∪ Y) := by
  have he := Sweep.ordinary_fork_add es hd
  simp only [h.size] at he
  omega

end Realizes

/-- The order ignores no multiplicities. Only the adjacency relation
of the simple graph suppresses self-loops and repeated edges. -/
noncomputable def fromRims {D : Type*} [Fintype D] (I : Incidence G α)
    (r : Sweep.Rims α D V) (hb : ∀ X, (I.boundary X).card ≤ r.order X) :
    Medial I where
  graph := {
    Adj := fun x y => x ≠ y ∧ ((x,y) ∈ r.edges ∨ (y,x) ∈ r.edges)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  order := r.order
  empty := r.order_empty
  compl := r.order_compl
  submod := r.submodular
  boundary_le := hb

lemma realizes_fromRims {D : Type*} [Fintype D] (I : Incidence G α)
    (r : Sweep.Rims α D V) (hb : ∀ X, (I.boundary X).card ≤ r.order X)
    (hn : ∀ d, r.site d ≠ r.site (r.rotate d)) :
    (fromRims I r hb).Realizes r.edges := by
  refine ⟨?_, r.twice_order⟩
  have hne (e : α × α) (he : e ∈ r.edges) : e.1 ≠ e.2 := by
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp he
    exact hn d
  intro x y
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with h | h
  · exact hne _ h
  · exact (hne _ h).symm

section Plane

open OMA.S_b2_tcs_0771

variable {n : ℕ} {H : SimpleGraph (Fin n)} [Fintype H.Dart] [DecidableRel H.Adj]
    {σ : Equiv.Perm H.Dart}

noncomputable def ofPlane (h : Rotation.Plane σ) (hn : ∀ x, ∃ y, H.Adj x y) :
    Medial (Incidence.ofEdges H hn) :=
  fromRims _ (Sweep.Medial.rims h) (Sweep.Medial.boundary_le h hn)

theorem realizes_ofPlane (h : Rotation.Plane σ) (hn : ∀ x, ∃ y, H.Adj x y)
    (ho : Rotation.HasOther H) :
    (ofPlane h hn).Realizes (Sweep.Medial.rims h).edges := by
  apply realizes_fromRims
  intro d he
  exact h.turn_ne ho d (Sweep.Medial.site_unique he.symm ((Sweep.Medial.rims h).preserves d))

theorem ordinary_ofPlane (h : Rotation.Plane σ) (hn : ∀ x, ∃ y, H.Adj x y)
    (ho : Rotation.HasOther H) (hc : H.Connected) :
    (ofPlane h hn).Ordinary := by
  obtain ⟨x⟩ := hc.nonempty
  obtain ⟨y, he⟩ := hn x
  obtain ⟨e, _, _⟩ := Incidence.edge_of_adj he
  let _ : Nonempty (Edge H) := ⟨e⟩
  exact (realizes_ofPlane h hn ho).ordinary (Sweep.Medial.connected h hc.preconnected)

theorem singleton_le_ofPlane (h : Rotation.Plane σ) (hn : ∀ x, ∃ y, H.Adj x y)
    (e : Edge H) : (ofPlane h hn).order {e} ≤ 2 :=
  Sweep.Medial.singleton_le h e

end Plane
end Planar.Tree.Medial
end

-- Planar.PacketCut
section
/-!
# A binary split argument for passages inside the free region

We use a coarser choice of constants than in the numerical analysis.
An edge of a binary tree on the packets separates at most b ordinary
edges internal to the free region. This remains true on every subset.
Moving one of the two parts first increases the maximum doubled gap
order by at most b. The choice of which part goes first is local.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}

theorem difference (M : Medial I) (X Y : Finset α) :
    M.order (X \ Y) ≤ M.order X + M.order Y := by
  have he : X \ Y = (Xᶜ ∪ Y)ᶜ := by
    ext x
    simp
  rw [he,M.compl]
  simpa only [M.compl] using M.order_union_le Xᶜ Y

theorem union_price (h : M.Realizes es) (hd : Disjoint X Y) :
    (M.order (X ∪ Y) : ℤ) + crossSize es X Y = M.order X + (M.order Y : ℤ) := by
  have he := cutSize_union es hd
  simp only [h.size] at he
  omega

theorem alternatives (h : M.Realizes es) (hd : Disjoint X Y)
    (hp : Disjoint P (X ∪ Y)) :
    M.order (P ∪ X) + M.order (P ∪ Y) + M.order (X ∪ Y) =
      M.order P + M.order (P ∪ (X ∪ Y)) + M.order X + M.order Y := by
  obtain ⟨hl,hr⟩ := Finset.disjoint_union_right.mp hp
  have e := union_price h hp
  rw [crossSize_union es hl hr hd] at e
  have e₁ := union_price h hl
  have e₂ := union_price h hr
  omega

def Thin (M : Medial I) (b : ℕ) (T S : Finset α) : Prop :=
  M.order (T ∩ S) + M.order (T \ S) ≤ M.order T + b

theorem Thin.restrict (h : Thin M b T S) (hf : F ⊆ T) : Thin M b F S := by
  have h₁ := M.submod F (T ∩ S)
  have he : F ∩ (T ∩ S) = F ∩ S := by
    rw [← inter_assoc,inter_eq_left.mpr hf]
  rw [he] at h₁
  have h₂ := M.submod (F ∪ (T ∩ S)) (T \ S)
  have he₁ : (F ∪ (T ∩ S)) ∩ (T \ S) = F \ S := by
    ext x
    have hh : x ∈ F → x ∈ T := fun h => hf h
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have he₂ : F ∪ (T ∩ S) ∪ (T \ S) = T := by
    ext x
    have hh : x ∈ F → x ∈ T := fun h => hf h
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  rw [he₁,he₂] at h₂
  unfold Thin at *
  omega

omit [Fintype α] in
theorem split (F S : Finset α) : (F ∩ S) ∪ (F \ S) = F := by
  ext a
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

omit [Fintype α] in
theorem apart (F S : Finset α) : Disjoint (F ∩ S) (F \ S) :=
  Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2

theorem cheaper (h : M.Realizes es) (hp : Disjoint P F) (ht : Thin M b F S) :
    2 * M.order (P ∪ (F ∩ S)) ≤ M.order P + M.order (P ∪ F) + b ∨
    2 * M.order (P ∪ (F \ S)) ≤ M.order P + M.order (P ∪ F) + b := by
  have he := alternatives h (apart F S) (P := P) (by rwa [split])
  rw [split] at he
  unfold Thin at ht
  omega

variable [DecidableEq V]

theorem affordable (hd : Disjoint P F)
    (h : M.order P + M.order F + M.order (P ∪ F) ≤ 2*K+1) :
    M.Affordable K P (P ∪ F) := by
  have h₀ : (P ∪ F) \ P = F := by
    ext x
    have hh : x ∈ P → x ∉ F := fun h => Finset.disjoint_left.mp hd h
    simp only [mem_sdiff,mem_union]
    tauto
  have h₁ : Disjoint P (P ∪ F)ᶜ := Finset.disjoint_left.mpr fun _ hp hc =>
    mem_compl.mp hc (mem_union_left _ hp)
  have he : P ∪ (P ∪ F)ᶜ = Fᶜ := exterior_identity hd
  have hh := I.twice_fork_le h₁
  rw [he,I.boundary_compl,I.boundary_compl] at hh
  have hb₁ := M.boundary_le P
  have hb₂ := M.boundary_le F
  have hb₃ := M.boundary_le (P ∪ F)
  unfold Medial.Affordable
  rw [h₀]
  omega

end Planar.Tree.Medial.Packet
end

-- Planar.PacketBalance
section
/-!
# Balancing mass plus order on a tree of packets

We descend to the lowest node containing more than two thirds
of the load. A child gives a balanced split, unless the node
itself is a single packet.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

def load (M : Medial I) (R : I.Representatives) (W : Finset V) (F : Finset α) :=
  M.order F + R.mass W F

omit [Fintype V] [Fintype α] in
theorem mass_union (R : I.Representatives) (W : Finset V) (hd : Disjoint X Y) :
    R.mass W (X ∪ Y) = R.mass W X + R.mass W Y := by
  have he : (X ∪ Y) \ Y = X := by
    ext x
    have hh : x ∈ X → x ∉ Y := fun h => Finset.disjoint_left.mp hd h
    simp only [mem_sdiff,mem_union]
    tauto
  have hh := R.mass_add_sdiff W (show Y ⊆ X ∪ Y from subset_union_right)
  rw [he] at hh
  exact hh.symm

theorem load_parts (R : I.Representatives) (W : Finset V) (h : Thin M b F S) :
    load M R W (F ∩ S) + load M R W (F \ S) ≤ load M R W F + b := by
  have hh := mass_union R W (apart F S)
  rw [split] at hh
  unfold Thin at h
  unfold load
  omega

theorem load_join (M : Medial I) (R : I.Representatives) (W : Finset V)
    (F : Finset α) (hd : Disjoint X Y) :
    load M R W (F ∩ (X ∪ Y)) ≤ load M R W (F ∩ X) + load M R W (F ∩ Y) := by
  have hh : Disjoint (F ∩ X) (F ∩ Y) :=
    Finset.disjoint_left.mpr fun _ h h' =>
      Finset.disjoint_left.mp hd (mem_inter.mp h).2 (mem_inter.mp h').2
  unfold load
  rw [inter_union_distrib_left,mass_union R W hh]
  have := M.order_union_le (F ∩ X) (F ∩ Y)
  omega

/-- All the specified packets are wholly on one side of the cut. -/
def Whole (atom : Finset α → Prop) (S : Finset α) : Prop :=
  ∀ Q, atom Q → Q ⊆ S ∨ Disjoint Q S

structure Good (M : Medial I) (atom : Finset α → Prop) (b : ℕ) (T S : Finset α) : Prop where
  thin : Thin M b T S
  whole : Whole atom S

inductive Hierarchy (M : Medial I) (atom : Finset α → Prop) (b : ℕ) (T : Finset α) :
    Finset α → Prop where
  | leaf {S : Finset α} (ha : atom S) (hg : Good M atom b T S) : Hierarchy M atom b T S
  | join {X Y : Finset α} (left : Hierarchy M atom b T X) (right : Hierarchy M atom b T Y)
      (hd : Disjoint X Y) (hg : Good M atom b T (X ∪ Y)) : Hierarchy M atom b T (X ∪ Y)

theorem Hierarchy.good (h : Hierarchy M atom b T S) : Good M atom b T S := by
  cases h <;> assumption

theorem Hierarchy.descend (h : Hierarchy M atom b T S)
    (hl : 2 * load M R W F < 3 * load M R W (F ∩ S)) :
    ∃ Z, Good M atom b T Z ∧ load M R W F ≤ 3 * load M R W (F ∩ Z) ∧
      (3 * load M R W (F ∩ Z) ≤ 2 * load M R W F ∨ atom Z) := by
  induction h with
  | leaf ha hg => exact ⟨_,hg,by omega,.inr ha⟩
  | @join X Y h₁ h₂ hd hg ih₁ ih₂ =>
    by_cases hl₁ : 2 * load M R W F < 3 * load M R W (F ∩ X)
    · exact ih₁ hl₁
    by_cases hl₂ : 2 * load M R W F < 3 * load M R W (F ∩ Y)
    · exact ih₂ hl₂
    have hh := load_join M R W F hd
    by_cases hx : load M R W F ≤ 3 * load M R W (F ∩ X)
    · exact ⟨X,h₁.good,hx,.inl (le_of_not_gt hl₁)⟩
    exact ⟨Y,h₂.good,by omega,.inl (le_of_not_gt hl₂)⟩

theorem Hierarchy.balance (h : Hierarchy M atom b T T) (hs : F ⊆ T)
    (hl : 33 * b < load M R W F) :
    ∃ Z, Whole atom Z ∧ Thin M b F Z ∧
      (load M R W (F ∩ Z) + 10*b ≤ load M R W F ∨ atom Z) ∧
      load M R W (F \ Z) + 10*b ≤ load M R W F := by
  have hh : 2 * load M R W F < 3 * load M R W (F ∩ T) := by
    rw [inter_eq_left.mpr hs]
    omega
  obtain ⟨Z,hz,hm,hu⟩ := h.descend hh
  have ht := hz.thin.restrict hs
  have hw := load_parts R W ht
  exact ⟨Z,hz.whole,ht,hu.imp_left (fun _ => by omega),by omega⟩

end Planar.Tree.Medial.Packet
end

-- Planar.PacketStep
section
/-!
# Cheap one-step passages

A light part is its own cover. A heavy part inside one packet instead
uses the part of the minimizing mask in that packet. The new estimate
uses only submodularity, symmetry of the order and the three-way
boundary inequality.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

structure Region (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (T : Finset α) (atom : Finset α → Prop) (b : ℕ) : Prop where
  tree : Hierarchy M atom b T T
  pos : 0 < b
  width : 300 * b ≤ K
  size : W.card ≤ K+1
  atoms : ∀ Q, atom Q → Q ⊆ T ∧ M.order Q ≤ b ∧ 2 * R.mass W Q ≤ W.card

/-- F is the residual movement. An atom that it meets must be
finished at the endpoint of this movement. -/
structure Task (atom : Finset α → Prop) (T U P F : Finset α) : Prop where
  sub : F ⊆ T ∩ U
  free : Disjoint P F
  finishes : ∀ Q, atom Q → ¬ Disjoint F Q → U ∩ Q ⊆ P ∪ F

omit [Fintype α] in
theorem Task.of_split {P' : Finset α} (h : Task atom T U P F)
    (hp : P ⊆ P') (hs : X ⊆ F) (hd : Disjoint P' X)
    (hc : ∀ Q, atom Q → ¬ Disjoint X Q → F ∩ Q ⊆ X) :
    Task atom T U P' X := by
  refine ⟨hs.trans h.sub,hd,?_⟩
  intro Q hQ hn t ht
  have hh := h.finishes Q hQ (fun h => hn (Disjoint.mono_left hs h)) ht
  rcases mem_union.mp hh with h'|h'
  · exact mem_union_left _ (hp h')
  · exact mem_union_right _ (hc Q hQ hn (mem_inter.mpr ⟨h',(mem_inter.mp ht).2⟩))

omit [Fintype α] in
theorem Task.inter {P' : Finset α} (h : Task atom T U P F) (hw : Whole atom S)
    (hp : P ⊆ P') (hd : Disjoint P' (F ∩ S)) :
    Task atom T U P' (F ∩ S) := by
  refine h.of_split hp inter_subset_left hd ?_
  intro Q hQ hn
  rcases hw Q hQ with hs|hs
  · exact inter_subset_inter (Finset.Subset.refl _) hs
  · exact (hn (Disjoint.mono_left inter_subset_right hs.symm)).elim

omit [Fintype α] in
theorem Task.diff {P' : Finset α} (h : Task atom T U P F) (hw : Whole atom S)
    (hp : P ⊆ P') (hd : Disjoint P' (F \ S)) :
    Task atom T U P' (F \ S) := by
  refine h.of_split hp sdiff_subset hd ?_
  intro Q hQ hn
  rcases hw Q hQ with hs|hs
  · exact (hn (Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (hs h'))).elim
  · intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1,disjoint_left.mp hs (mem_inter.mp hx).2⟩

variable [DecidableEq V]

abbrev Walk (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (T U P F : Finset α) :=
  (M.progressModel K (fun D => M.Low K D ∧ M.order D + R.mass W D ≤ K)
    (T ∩ U)).Reaches id P (P ∪ F)

theorem one (h : Task atom T U P F) (hf : F ⊆ A) (hs : A ⊆ T ∩ U)
    (hl : M.Low K A) (hm : M.order A + R.mass W A ≤ K)
    (hb : M.order P + M.order F + M.order (P ∪ F) ≤ 2*K+1) :
    Walk M R K W T U P F := by
  apply Sweep.Model.Reaches.one Finset.subset_union_left
  intro _
  refine ⟨⟨A,?_,hs,hl,hm⟩,affordable h.free hb⟩
  intro x hx
  exact hf ((mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2)

theorem Region.light (r : Region M R K W T atom b) (h : Task atom T U P F)
    (hl : load M R W F ≤ 33*b) (hp : 2*M.order P + 33*b ≤ 2*K+1)
    (he : 2*M.order (P ∪ F) + 33*b ≤ 2*K+1) : Walk M R K W T U P F := by
  have hw := r.width
  unfold load at hl
  exact one h (Finset.Subset.refl _) h.sub (by unfold Medial.Low lowLimit; omega)
    (by omega) (by omega)

theorem Region.packet (r : Region M R K W T atom b) (h : Task atom T U P F)
    (hm : ∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z)
    (hq : atom Q) (hf : F ⊆ Q) (hp : 2*M.order P + 2*b ≤ 2*K+1) :
    Walk M R K W T U P F := by
  by_cases hn : Disjoint F Q
  · have hh : P ∪ F = P := union_eq_left.mpr fun x hx => (disjoint_left.mp hn hx (hf hx)).elim
    unfold Walk
    rw [hh]
    exact .refl _
  obtain ⟨hs,ho,hw⟩ := r.atoms Q hq
  have h₀ : F ⊆ U ∩ Q := subset_inter (h.sub.trans inter_subset_right) hf
  have h₁ : U ∩ Q ⊆ T ∩ U := subset_inter (inter_subset_right.trans hs) inter_subset_left
  have h₂ : M.order (U ∩ Q) ≤ b := by
    have := minimum_addition hm Q hs
    have := M.submod U Q
    omega
  have h₃ := R.mass_mono W (show U ∩ Q ⊆ Q from inter_subset_right)
  have he : P ∪ (U ∩ Q) = P ∪ F :=
    Subset.antisymm (union_subset subset_union_left (h.finishes Q hq hn))
      (union_subset_union (Finset.Subset.refl _) h₀)
  have h₄ : (U ∩ Q) \ (P ∩ (U ∩ Q)) = F := by
    ext x
    have hx : x ∈ F → x ∈ U ∩ Q := fun e => h₀ e
    have hy : x ∈ U ∩ Q → x ∈ P ∨ x ∈ F := fun e => mem_union.mp (h.finishes Q hq hn e)
    have hz : x ∈ F → x ∉ P := fun e => disjoint_left.mp h.free.symm e
    simp only [mem_sdiff,mem_inter] at *
    tauto
  have hd := difference M (U ∩ Q) (P ∩ (U ∩ Q))
  rw [h₄] at hd
  have hc := M.submod P (U ∩ Q)
  rw [he] at hc
  have := r.size
  have := r.pos
  have := r.width
  exact one h h₀ h₁ (by unfold Medial.Low lowLimit; omega) (by omega) (by omega)

end Planar.Tree.Medial.Packet
end

-- Planar.PacketPass
section
/-!
# The packet passage theorem

At doubled gap order at most 2K+1-d we have a reserve d.
The invariant load + 330b ≤ 10d survives a split that uses b of
this reserve. It leaves 33b for finishing any light leaf.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

variable [DecidableEq V]

theorem Walk.join (hx : Walk M R K W T U P X)
    (hy : Walk M R K W T U (P ∪ X) Y) (he : X ∪ Y = F) :
    Walk M R K W T U P F := by
  unfold Walk at *
  rw [← he,← union_assoc]
  exact hx.trans hy

theorem Region.pass (r : Region M R K W T atom b) (h : M.Realizes es)
    (hm : ∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z)
    (d : ℕ) (ht : Task atom T U P F)
    (hp : 2*M.order P + d ≤ 2*K+1)
    (he : 2*M.order (P ∪ F) + d ≤ 2*K+1)
    (hl : load M R W F + 330*b ≤ 10*d) :
    Walk M R K W T U P F := by
  induction d using Nat.strong_induction_on generalizing P F with
  | h d ih =>
    by_cases hw : load M R W F ≤ 33*b
    · exact r.light ht hw (by omega) (by omega)
    have hpos := r.pos
    have hs := ht.sub.trans inter_subset_left
    obtain ⟨S,hs',hs'',h₁,h₂⟩ := r.tree.balance hs (lt_of_not_ge hw)
    have l := apart F S
    have e := split F S
    have hb (P' : Finset α) (hp' : P ⊆ P') (hd : Disjoint P' (F ∩ S))
        (ha : 2*M.order P' + (d-b) ≤ 2*K+1)
        (hz : 2*M.order (P' ∪ (F ∩ S)) + (d-b) ≤ 2*K+1) :
        Walk M R K W T U P' (F ∩ S) := by
      have hh := ht.inter hs' hp' hd
      rcases h₁ with h₁|h₁
      · exact ih (d-b) (by omega) hh ha hz (by omega)
      exact r.packet hh hm h₁ inter_subset_right (by omega)
    have hc (P' : Finset α) (hp' : P ⊆ P') (hd : Disjoint P' (F \ S))
        (ha : 2*M.order P' + (d-b) ≤ 2*K+1)
        (hz : 2*M.order (P' ∪ (F \ S)) + (d-b) ≤ 2*K+1) :
        Walk M R K W T U P' (F \ S) :=
      ih (d-b) (by omega) (ht.diff hs' hp' hd) ha hz (by omega)
    have d₁ : Disjoint P (F ∩ S) := Disjoint.mono_right inter_subset_left ht.free
    have d₂ : Disjoint P (F \ S) := Disjoint.mono_right sdiff_subset ht.free
    rcases cheaper h ht.free hs'' with h₀|h₀
    · exact (hb P (Finset.Subset.refl _) d₁ (by omega) (by omega)).join
        (hc (P ∪ (F ∩ S)) subset_union_left (Finset.disjoint_union_left.mpr ⟨d₂,l⟩)
          (by omega) (by rw [union_assoc,e]; omega)) e
    · have e' := (union_comm _ _).trans e
      exact (hc P (Finset.Subset.refl _) d₂ (by omega) (by omega)).join
        (hb (P ∪ (F \ S)) subset_union_left (Finset.disjoint_union_left.mpr ⟨d₁,l.symm⟩)
          (by omega) (by rw [union_assoc,e']; omega)) e'

theorem Region.passages (r : Region M R K W T atom b) (h : M.Realizes es) :
    M.PacketPassages R K W T := by
  intro P U hp hu ht hm
  let F := U \ P
  have he : P ∪ F = P ∪ U := by
    ext x
    simp only [F,mem_union,mem_sdiff]
    tauto
  have hh : Task atom T U P F := by
    refine ⟨subset_inter ht sdiff_subset,
      Finset.disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hy).2 hx),?_⟩
    intro Q _ _
    rw [he]
    exact inter_subset_left.trans subset_union_right
  have hf : M.order F ≤ M.order (P ∪ U) + M.order P := by
    have eq : F = (P ∪ U) \ P := by
      ext x
      simp only [F,mem_sdiff,mem_union]
      tauto
    rw [eq]
    exact difference _ _ _
  have := R.mass_le W F
  have := r.size
  have := r.width
  have := r.pos
  unfold Low lowLimit at hp hu
  rw [← he]
  exact r.pass h hm (2*K+1 - 2*lowLimit K) hh
    (by unfold lowLimit; omega) (by rw [he]; unfold lowLimit; omega)
    (by unfold load lowLimit; omega)

end Planar.Tree.Medial.Packet
end

-- Planar.TreeCoarea
section
/-!
# Testing all cuts by a bounded walk table

One direction uses the cut as a circulation and decomposes this
circulation into walks. In the other direction the walk gives an
integer potential. A layer of that potential is an ordinary cut.
Peeling layers preserves the sum of absolute differences exactly.
-/

namespace Planar.Tree.Radial.Arcs

variable {E X Y : Type*} [Fintype E] {A : Arcs E X} {B : Arcs E Y}
    {w : E → ℤ} {m k : ℕ}

def bit [DecidableEq X] (U : Finset X) (x : X) : ℤ := if x ∈ U then 1 else 0

def cut [DecidableEq X] (A : Arcs E X) (U : Finset X) : E → ℤ := A.gradient (bit U)

variable [Fintype X] [DecidableEq X]

def above (p : X → ℤ) (a : ℤ) := Finset.univ.filter (fun x => a < p x)

lemma peel (A : Arcs E X) (p : X → ℤ) (a : ℤ) :
    size (A.gradient p) =
      size (A.cut (above p a)) + size (A.gradient (p - bit (above p a))) := by
  rw [size, size, size, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [gradient, cut, Pi.sub_apply, bit, above, Finset.mem_filter,
    Finset.mem_univ, true_and]
  split <;> split <;> omega

omit [Fintype X] in
lemma pair_peel (A : Arcs E X) (w : E → ℤ) (p : X → ℤ) (U : Finset X) :
    pair (A.gradient p) w = pair (A.cut U) w + pair (A.gradient (p - bit U)) w := by
  rw [pair, pair, pair, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← add_mul]
  simp only [gradient, cut, Pi.sub_apply]
  congr 1
  omega

lemma layer_pos {p : X → ℤ} (h : ¬∀ e, A.gradient p e = 0) :
    ∃ a, 0 < size (A.cut (above p a)) := by
  obtain ⟨e, he⟩ := not_forall.mp h
  let a := min (p (A.tail e)) (p (A.head e))
  have hp : 0 < (A.cut (above p a) e).natAbs := by
    simp only [cut, gradient, bit, above, Finset.mem_filter, Finset.mem_univ, true_and,
      a] at he ⊢
    split <;> split <;> omega
  exact ⟨a, hp.trans_le (Finset.single_le_sum (f := fun e => (A.cut (above p a) e).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))⟩

def CutGood (A : Arcs E X) (w : E → ℤ) (m k : ℕ) :=
  ∀ U, size (A.cut U) ≤ k → Near m (size (A.cut U)) (pair (A.cut U) w)

theorem CutGood.gradient (h : A.CutGood w m k) (p : X → ℤ)
    (hp : size (A.gradient p) ≤ k) :
    Near m (size (A.gradient p)) (pair (A.gradient p) w) := by
  induction hn : size (A.gradient p) using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : ∀ e, A.gradient p e = 0
    · rw [show pair (A.gradient p) w = 0 by simp [pair, hz]]
      exact Near.zero _ _
    obtain ⟨a, ha⟩ := layer_pos hz
    have hs := A.peel p a
    have hl := h (above p a) (by omega)
    have hr := ih (size (A.gradient (p - bit (above p a)))) (by omega)
      (p - bit (above p a)) (by omega) rfl
    rw [← hn, hs, pair_peel A w p (above p a)]
    exact hl.add hr

theorem Dual.good_iff [Fintype Y] [Nonempty X] [Nonempty Y] (h : A.Dual B) :
    B.Good w m k ↔ A.CutGood w m k := by
  classical
  constructor
  · intro hg U hu
    exact hg.closed (h.closed (bit U)) hu
  · intro hg x l a hl hw
    obtain ⟨c, hc, hs, rfl⟩ := hw.flow
    obtain ⟨p, rfl⟩ := h.potential hc.closed
    exact (hg.gradient p (hs.trans hl)).mono hs

theorem Dual.test_iff [Fintype Y] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (h : A.Dual B) (hm : 0 < m) :
    B.test w m k = true ↔ A.CutGood w m k :=
  (Arcs.test_iff hm).trans h.good_iff

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialStroke
section
/-!
# Trails over the binary field

A set of edges joins its two ends modulo two when the sum of any
potential differences on its edges is the difference at the ends
modulo two. This ignores orientations and allows closed components.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

def Stroke (A : Arcs E X) (S : Finset E) (x y : X) :=
  ∀ p : X → ℤ, (∑ e ∈ S, A.gradient p e) % 2 = (p x - p y) % 2

def LoopSet (A : Arcs E X) (S : Finset E) :=
  ∀ p : X → ℤ, (∑ e ∈ S, A.gradient p e) % 2 = 0

lemma LoopSet.stroke (h : A.LoopSet S) (x : X) : A.Stroke S x x := by
  intro p
  rw [h, sub_self]
  rfl

lemma Stroke.loopSet (h : A.Stroke S x x) : A.LoopSet S := by
  intro p
  rw [h, sub_self]
  rfl

lemma Stroke.symm (h : A.Stroke S x y) : A.Stroke S y x := by
  intro p
  rw [h]
  omega

lemma LoopSet.empty (A : Arcs E X) : A.LoopSet ∅ := by
  intro p
  simp

lemma Stroke.single (A : Arcs E X) (e : E) : A.Stroke {e} (A.tail e) (A.head e) := by
  intro p
  simp [gradient]

lemma Stroke.ends (h : A.Stroke S x y) (hne : x ≠ y) :
    ∃ d : E × Bool, d.1 ∈ S ∧ A.src d = x := by
  classical
  by_contra ht
  let p : X → ℤ := fun t => if t = x then 1 else 0
  have hh : ∑ e ∈ S, A.gradient p e = 0 := by
    refine sum_eq_zero fun e he => ?_
    have hl : A.tail e ≠ x := fun he' => ht ⟨(e,true),he,he'⟩
    have hr : A.head e ≠ x := fun he' => ht ⟨(e,false),he,he'⟩
    simp [gradient,p,hl,hr]
  have := h p
  simp [hh,p,hne.symm] at this

lemma Stroke.empty_eq (h : A.Stroke ∅ x y) : x = y := by
  by_contra he
  obtain ⟨d,hd,_⟩ := h.ends he
  exact notMem_empty d.1 hd

variable [DecidableEq E]

lemma Stroke.peel {d : E × Bool} (h : A.Stroke S (A.src d) y) (hd : d.1 ∈ S) :
    A.Stroke (S.erase d.1) (A.tgt d) y := by
  intro p
  have hh := h p
  rw [← add_sum_erase _ _ hd] at hh
  rcases d with ⟨e,_|_⟩ <;> simp [gradient,src,tgt] at hh ⊢ <;> omega

/-- Toggling membership in a second edge set. -/
def toggle (S T : Finset E) := (S \ T) ∪ (T \ S)

lemma mem_toggle : e ∈ toggle S T ↔ ¬ (e ∈ S ↔ e ∈ T) := by
  simp only [toggle,mem_union,mem_sdiff]
  tauto

lemma toggle_eq_empty : toggle S T = ∅ ↔ S = T := by
  simp only [Finset.ext_iff,mem_toggle,notMem_empty,iff_false,not_not]

lemma toggle_sub : toggle S T ⊆ S ∪ T :=
  union_subset_union sdiff_subset sdiff_subset

lemma toggle_sum (w : E → ℤ) (S T : Finset E) :
    (∑ e ∈ toggle S T, w e) % 2 = ((∑ e ∈ S, w e) + ∑ e ∈ T, w e) % 2 := by
  have hd : Disjoint (S \ T) (T \ S) := disjoint_left.mpr
    fun _ he hf => (mem_sdiff.mp he).2 (mem_sdiff.mp hf).1
  have hl := sum_sdiff (f := w) (inter_subset_left (s₁ := S) (s₂ := T))
  have hr := sum_sdiff (f := w) (inter_subset_right (s₁ := S) (s₂ := T))
  rw [show S \ (S ∩ T) = S \ T by ext; simp] at hl
  rw [show T \ (S ∩ T) = T \ S by ext; simp] at hr
  rw [toggle,sum_union hd]
  omega

lemma Stroke.join (h : A.Stroke S x y) (g : A.Stroke T y z) :
    A.Stroke (toggle S T) x z := by
  intro p
  rw [toggle_sum]
  have := h p
  have := g p
  omega

lemma LoopSet.join (h : A.LoopSet S) (g : A.LoopSet T) :
    A.LoopSet (toggle S T) := by
  intro p
  rw [toggle_sum]
  have := h p
  have := g p
  omega

variable [Fintype E]

lemma Stroke.lift (h : A.Stroke S x y) :
    ∃ c : E → ℤ, A.Flow c x y ∧ ∀ e, (c e).natAbs = if e ∈ S then 1 else 0 := by
  induction S using Finset.strongInductionOn generalizing x y with
  | _ S ih =>
    by_cases hz : S = ∅
    · subst S
      rw [h.empty_eq]
      exact ⟨0,fun p => by simp [pair], fun e => by simp⟩
    obtain ⟨d,z,hd,h',hp⟩ : ∃ (d : E × Bool) (z : X), d.1 ∈ S ∧ A.Stroke S (A.src d) z ∧
        ∀ p : X → ℤ, p (A.src d) - p z = p x - p y := by
      by_cases he : x = y
      · subst y
        obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr hz
        exact ⟨(e,true),_,he,h.loopSet.stroke _,fun _ => by simp⟩
      obtain ⟨d,hd,hx⟩ := h.ends he
      subst x
      exact ⟨d,y,hd,h,fun _ => rfl⟩
    obtain ⟨c,hc,hn⟩ := ih _ (Finset.erase_ssubset hd) (h'.peel hd)
    refine ⟨c + unit d, ?_, ?_⟩
    · intro p
      rw [pair_add_unit,hc,cost_gradient,← hp]
      omega
    intro e
    by_cases he : e = d.1
    · subst e
      have hh := hn d.1
      simp only [notMem_erase, if_false,Int.natAbs_eq_zero] at hh
      simp [unit,hh,hd]
      split <;> decide
    simp [unit,he,hn]

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialLink
section
/-!
# Connectivity and forests with arbitrary edge indices

Invariant predicates describe the components. A stroke has its ends
in a single component and conversely. A forest is a set of edges
containing no nonempty even subset.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

def Linked (A : Arcs E X) (F : Finset E) (x y : X) :=
  ∀ P : X → Prop, (∀ e ∈ F, P (A.tail e) ↔ P (A.head e)) → (P x ↔ P y)

def EdgeForest (A : Arcs E X) (F : Finset E) :=
  ∀ S ⊆ F, A.LoopSet S → S = ∅

lemma Linked.refl (A : Arcs E X) (F : Finset E) (x : X) :
    A.Linked F x x := fun _ _ => .rfl

lemma Linked.symm (h : A.Linked F x y) : A.Linked F y x := fun _ g => (h _ g).symm

lemma Linked.trans (h : A.Linked F x y) (g : A.Linked F y z) : A.Linked F x z :=
  fun _ f => (h _ f).trans (g _ f)

lemma Linked.edge (A : Arcs E X) (he : e ∈ F) : A.Linked F (A.tail e) (A.head e) :=
  fun _ g => g e he

lemma Linked.mono (h : A.Linked F x y) (hF : F ⊆ H) : A.Linked H x y :=
  fun _ g => h _ fun _ he => g _ (hF he)

lemma Linked.factor (h : A.Linked F x y) (hF : ∀ e ∈ F, A.Linked H (A.tail e) (A.head e)) :
    A.Linked H x y := fun _ g => h _ fun _ he => hF _ he _ g

lemma Linked.move (h : A.Linked F x y) : A.Linked F z x ↔ A.Linked F z y :=
  ⟨fun g => g.trans h,fun g => g.trans h.symm⟩

lemma Stroke.linked (h : A.Stroke S x y) : A.Linked S x y := by
  classical
  intro P hp
  let p : X → ℤ := fun t => if P t then 1 else 0
  have hh : ∑ e ∈ S, A.gradient p e = 0 := by
    refine sum_eq_zero fun e he => ?_
    simp [gradient,p,hp e he]
  have := h p
  by_cases hx : P x <;> by_cases hy : P y <;> simp [hh,p,hx,hy] at this ⊢

lemma Connected.linked [Fintype E] (h : A.Connected) (x y : X) :
    A.Linked univ x y := by
  classical
  intro P hp
  have := h (fun t => if P t then 1 else 0)
    (fun e => if_congr (hp e (mem_univ _)) rfl rfl) x y
  by_cases hx : P x <;> by_cases hy : P y <;> simp [hx,hy] at this ⊢

lemma EdgeForest.sub (h : A.EdgeForest F) (hs : S ⊆ F) : A.EdgeForest S :=
  fun _ ht => h _ (ht.trans hs)

lemma EdgeForest.empty (A : Arcs E X) : A.EdgeForest ∅ :=
  fun _ hs _ => subset_empty.mp hs

variable [DecidableEq E]

lemma Linked.stroke (h : A.Linked F x y) : ∃ S ⊆ F, A.Stroke S x y := by
  let P (t : X) := ∃ S ⊆ F, A.Stroke S x t
  have move {a b : X} {e : E} (he : e ∈ F) (hs : A.Stroke {e} a b) :
      P a → P b := by
    rintro ⟨S,hS,hT⟩
    exact ⟨_,toggle_sub.trans (union_subset hS (singleton_subset_iff.mpr he)),hT.join hs⟩
  apply (h P (fun e he =>
    ⟨move he (Stroke.single _ _),move he (Stroke.single _ _).symm⟩)).mp
  exact ⟨∅,empty_subset _,(LoopSet.empty _).stroke _⟩

lemma EdgeForest.unique (h : A.EdgeForest F) (hs : S ⊆ F) (ht : T ⊆ F)
    (hS : A.Stroke S x y) (hT : A.Stroke T x y) : S = T :=
  toggle_eq_empty.mp (h _ (toggle_sub.trans (union_subset hs ht)) (hS.join hT.symm).loopSet)

lemma forest_insert (he : e ∉ F) (h : A.EdgeForest F) :
    A.EdgeForest (insert e F) ↔ ¬A.Linked F (A.tail e) (A.head e) := by
  constructor
  · intro h' hl
    obtain ⟨S,hS,hs⟩ := hl.stroke
    have hh := h'.unique (hS.trans (subset_insert _ _))
      (singleton_subset_iff.mpr (mem_insert_self _ _)) hs (Stroke.single _ e)
    rw [hh] at hS
    exact he (singleton_subset_iff.mp hS)
  intro h' S hs ht
  by_cases hi : e ∈ S
  · have hh := (ht.stroke (A.tail e)).peel (d := (e,true)) hi
    have hl := hh.linked.symm
    exact (h' (hl.mono (by
      intro f hf
      obtain ⟨hf,hf'⟩ := mem_erase.mp hf
      exact (mem_insert.mp (hs hf')).resolve_left hf))).elim
  exact h S (fun f hf => (mem_insert.mp (hs hf)).resolve_left (fun h => hi (h ▸ hf))) ht

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialBorder
section
/-!
# Even edge sets and cuts

Write border for the unoriented edge support of a cut. In a dual
pair every border is even on the opposite side. Conversely, lift
the even set to a signed circulation and reduce an integer potential
modulo two.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X]
def border (A : Arcs E X) (U : Finset X) : Finset E :=
  univ.filter (fun e => ¬(A.tail e ∈ U ↔ A.head e ∈ U))

lemma mem_border : e ∈ A.border U ↔ ¬ (A.tail e ∈ U ↔ A.head e ∈ U) := by
  simp [border]

lemma out_border : e ∉ A.border U ↔ (A.tail e ∈ U ↔ A.head e ∈ U) := by
  simp [mem_border]

variable [DecidableEq E]

lemma cut_abs (A : Arcs E X) (U : Finset X) (e : E) :
    (A.cut U e).natAbs = if e ∈ A.border U then 1 else 0 := by
  by_cases ht : A.tail e ∈ U <;> by_cases hh : A.head e ∈ U <;>
    simp [cut,gradient,bit,mem_border,ht,hh]

lemma card_border (A : Arcs E X) (U : Finset X) :
    (A.border U).card = size (A.cut U) := by
  simp [size,cut_abs]

omit [DecidableEq E] in
lemma not_sep (h : A.border U = ∅) (g : A.Connected) :
    ∀ x y, x ∈ U ↔ y ∈ U := by
  intro x y
  have hh := g (bit U) (fun e => if_congr (out_border.mp (by rw [h]; simp : e ∉ A.border U))
    rfl rfl) x y
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [bit,hx,hy] at hh ⊢

lemma border_toggle (A : Arcs E X) (U V : Finset X) :
    A.border (toggle U V) = toggle (A.border U) (A.border V) := by
  ext e
  simp only [mem_toggle,mem_border]
  tauto

lemma border_union_sub (A : Arcs E X) (U V : Finset X) :
    A.border (U ∪ V) ⊆ A.border U ∪ A.border V := by
  intro e he
  simp only [mem_union,mem_border] at he ⊢
  tauto

lemma border_disj (h : Disjoint U V) (A : Arcs E X) :
    A.border (U ∪ V) = toggle (A.border U) (A.border V) := by
  have he : U ∪ V = toggle U V := by
    ext x
    have : x ∈ U → x ∉ V := fun hx => disjoint_left.mp h hx
    simp only [mem_union,mem_toggle]
    tauto
  rw [he,border_toggle]

omit [Fintype E] in
lemma mod_sum (s : Finset E) (c w : E → ℤ)
    (h : ∀ i, c i % 2 = w i % 2) :
    (∑ e ∈ s, c e) % 2 = (∑ e ∈ s, w e) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [sum_insert he,sum_insert he]
    have := h e
    omega

variable [Fintype X] [Fintype Y]

omit [DecidableEq E] in
lemma border_compl (A : Arcs E X) (U : Finset X) : A.border Uᶜ = A.border U := by
  ext e
  simp [mem_border]
  tauto

lemma Dual.even (h : A.Dual B) (U : Finset X) : B.LoopSet (A.border U) := by
  intro p
  have ho : pair (A.cut U) (B.gradient p) = 0 := h.closed _ p
  suffices (∑ e ∈ A.border U, B.gradient p e) % 2 = pair (A.cut U) (B.gradient p) % 2 by
    rw [this,ho]
    rfl
  let w (e : E) := if e ∈ A.border U then B.gradient p e else 0
  have hh : ∑ e, w e = ∑ e ∈ A.border U, B.gradient p e := by
    simp [w]
  rw [← hh]
  unfold pair
  refine mod_sum _ w _ (fun e => ?_)
  by_cases ht : A.tail e ∈ U <;> by_cases hh : A.head e ∈ U <;>
    simp [w,cut,gradient,bit,mem_border,ht,hh]
  omega

lemma Dual.border (h : A.Dual B) [Nonempty X] [Nonempty Y] (hs : B.LoopSet S) :
    ∃ U, A.border U = S := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨c,hc,hn⟩ := (hs.stroke y).lift
  obtain ⟨p,hp⟩ := h.potential hc.closed
  subst c
  refine ⟨univ.filter (fun x => p x % 2 = 1),?_⟩
  ext e
  have hh := hn e
  simp only [mem_border,mem_filter,mem_univ,true_and]
  unfold gradient at hh
  by_cases he : e ∈ S <;> simp [he] at hh ⊢ <;> omega

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialComponent
section
/-!
# Components after omitting selected edges

An isolated site is a component of size one. This convention applies
also when every edge is retained on the opposite side.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype X]
open scoped Classical in
noncomputable def piece (A : Arcs E X) (F : Finset E) (x : X) :=
  univ.filter (A.Linked F x)

lemma mem_piece : y ∈ A.piece F x ↔ A.Linked F x y := by
  classical
  simp [piece]

lemma mem_own (A : Arcs E X) (F : Finset E) (x : X) : x ∈ A.piece F x :=
  mem_piece.mpr (Linked.refl _ _ _)

lemma piece_eq (h : y ∈ A.piece F x) : A.piece F y = A.piece F x := by
  ext z
  have hh := mem_piece.mp h
  rw [mem_piece,mem_piece]
  exact ⟨hh.trans,hh.symm.trans⟩

lemma piece_eq_of_mem (h : z ∈ A.piece F x) (g : z ∈ A.piece F y) :
    A.piece F x = A.piece F y := (piece_eq h).symm.trans (piece_eq g)

lemma piece_eq_or_disjoint (A : Arcs E X) (F : Finset E) (x y : X) :
    A.piece F x = A.piece F y ∨ Disjoint (A.piece F x) (A.piece F y) := by
  by_cases he : A.piece F x = A.piece F y
  · exact .inl he
  exact .inr (disjoint_left.mpr fun _ h g => he (piece_eq_of_mem h g))

lemma piece_mono (h : F ⊆ H) (A : Arcs E X) (x : X) : A.piece F x ⊆ A.piece H x :=
  fun _ hy => mem_piece.mpr ((mem_piece.mp hy).mono h)

lemma piece_inside (h : ∀ e ∈ F, A.tail e ∈ U ↔ A.head e ∈ U) (hx : x ∈ U) :
    A.piece F x ⊆ U :=
  fun _ hy => ((mem_piece.mp hy) (· ∈ U) h).mp hx

lemma piece_step (A : Arcs E X) (x : X) (he : e ∈ F) :
    A.tail e ∈ A.piece F x ↔ A.head e ∈ A.piece F x :=
  mem_piece.trans ((Linked.edge A he).move.trans mem_piece.symm)

lemma in_piece (h : ∀ e ∈ F, A.tail e ∈ U ↔ A.head e ∈ U)
    (hx : x ∈ U) (hy : y ∈ A.piece F x) : y ∈ U := piece_inside h hx hy

variable [Fintype E] [DecidableEq X]

lemma border_piece (A : Arcs E X) (F : Finset E) (x : X) :
    Disjoint (A.border (A.piece F x)) F :=
  disjoint_left.mpr fun _ he hf => mem_border.mp he (piece_step A x hf)

lemma piece_of_border (h : Disjoint (A.border U) F) (hx : x ∈ U) : A.piece F x ⊆ U :=
  piece_inside (fun _ he => out_border.mp (disjoint_right.mp h he)) hx

lemma piece_whole (h : Disjoint (A.border U) F) (A' : X) :
    A.piece F A' ⊆ U ∨ Disjoint (A.piece F A') U := by
  by_cases hx : A' ∈ U
  · exact .inl (piece_of_border h hx)
  refine .inr (disjoint_left.mpr fun y hy hu => hx ?_)
  exact piece_of_border h hu (mem_piece.mpr (mem_piece.mp hy).symm)

omit [Fintype X] in
lemma border_empty (A : Arcs E X) : A.border ∅ = ∅ := by
  ext
  simp [mem_border]

lemma border_univ (A : Arcs E X) : A.border univ = ∅ := by
  ext
  simp [mem_border]

variable [DecidableEq E]

lemma piece_all (A : Arcs E X) (F : Finset E)
    (h : ∀ U, A.border U ⊆ F → A.border U = ∅) (g : A.Connected) :
    ∀ x y, A.Linked Fᶜ x y := by
  intro x y
  have hh : A.border (A.piece Fᶜ x) ⊆ F := by
    intro e he
    by_contra hn
    exact disjoint_left.mp (border_piece _ _ _) he (mem_compl.mpr hn)
  exact mem_piece.mp ((not_sep (h _ hh) g x y).mp (mem_own _ _ _))

variable [Fintype Y]

/-- Every forest leaves a connected dual complement. -/
lemma Dual.across (h : A.Dual B) (hf : B.EdgeForest F) :
    ∀ x y, A.Linked Fᶜ x y :=
  piece_all A F (fun U hu => hf _ hu (h.even U)) h.left

lemma Dual.shore [Nonempty X] [Nonempty Y] (h : A.Dual B)
    (he : e ∉ F) (hl : B.Linked F (B.tail e) (B.head e)) :
    ∃ U, A.border U \ F = {e} := by
  obtain ⟨S,hS,hs⟩ := hl.stroke
  obtain ⟨U,hu⟩ := h.border (hs.join (Stroke.single _ e).symm).loopSet
  refine ⟨U,?_⟩
  rw [hu]
  ext f
  simp only [mem_sdiff,mem_toggle,mem_singleton]
  by_cases hh : f = e
  · subst f
    have := mt (@hS e) he
    tauto
  have hi : f ∈ S → f ∈ F := fun hf => hS hf
  tauto

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialGrow
section
/-!
# Extending a shallow forest

At each merge one of the original roots becomes redundant. This bounds
the number of new edges by the number of roots, even if the collection
of roots contains two in the same component.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

def Touch (A : Arcs E X) (x : X) (e : E) := A.tail e = x ∨ A.head e = x

def Active (A : Arcs E X) (H : Finset E) (x : X) := ∃ e ∈ H, A.Touch x e

lemma Active.tail (A : Arcs E X) (he : e ∈ H) : A.Active H (A.tail e) :=
  ⟨e,he,.inl rfl⟩

lemma Active.head (A : Arcs E X) (he : e ∈ H) : A.Active H (A.head e) :=
  ⟨e,he,.inr rfl⟩

def Supported (A : Arcs E X) (H F : Finset E) (U : Finset X) :=
  ∀ x, A.Active H x → ∃ z ∈ U, A.Linked F x z

def Spans (A : Arcs E X) (F H : Finset E) :=
  ∀ e ∈ H, A.Linked F (A.tail e) (A.head e)

lemma EdgeForest.grow [DecidableEq X] [DecidableEq E] (hf : A.EdgeForest F)
    (hs : F ⊆ H) (hu : A.Supported H F U) :
    ∃ T, F ⊆ T ∧ T ⊆ H ∧ A.EdgeForest T ∧ A.Spans T H ∧ T.card ≤ F.card + U.card := by
  induction U using Finset.strongInductionOn generalizing F with
  | _ U ih =>
    classical
    by_cases h : A.Spans F H
    · exact ⟨F,Finset.Subset.refl _,hs,hf,h,Nat.le_add_right _ _⟩
    unfold Spans at h
    push Not at h
    obtain ⟨e,he,hn⟩ := h
    obtain ⟨x,hx,h₁⟩ := hu _ (Active.tail _ he)
    obtain ⟨y,hy,h₂⟩ := hu _ (Active.head _ he)
    have hne : y ≠ x := by
      intro hyx
      subst y
      exact hn (h₁.trans h₂.symm)
    have hout : e ∉ F := fun hef => hn (Linked.edge _ hef)
    have hsub : F ⊆ insert e F := subset_insert _ _
    have hg : A.Linked (insert e F) x y :=
      (h₁.symm.mono hsub).trans ((Linked.edge A (mem_insert_self _ _)).trans (h₂.mono hsub))
    have hs' : A.Supported H (insert e F) (U.erase x) := by
      intro z hz
      obtain ⟨w,hw,hl⟩ := hu z hz
      by_cases hwx : w = x
      · subst w
        exact ⟨y,mem_erase.mpr ⟨hne,hy⟩,(hl.mono hsub).trans hg⟩
      exact ⟨w,mem_erase.mpr ⟨hwx,hw⟩,hl.mono hsub⟩
    obtain ⟨T,ht,ht',htf,hts,hc⟩ := ih _ (erase_ssubset hx)
      ((forest_insert hout hf).mpr hn) (insert_subset he hs) hs'
    refine ⟨T,hsub.trans ht,ht',htf,hts,?_⟩
    rw [card_insert_of_notMem hout,card_erase_of_mem hx] at hc
    have := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
    omega

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialWall
section
/-!
# Shores of individual bridges

A wall is a cut crossed by exactly one of the live edges. In a
connected graph its two sides are connected, and any connected set
meeting both sides contains both ends of that edge.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
def Zone (A : Arcs E X) (F : Finset E) (U : Finset X) :=
  ∀ P : X → Prop, (∀ e ∈ F, A.tail e ∈ U → A.head e ∈ U →
    (P (A.tail e) ↔ P (A.head e))) → ∀ x ∈ U, ∀ y ∈ U, P x ↔ P y

def One (A : Arcs E X) (F : Finset E) := ∀ x y, A.Linked F x y

structure Wall (A : Arcs E X) (F : Finset E) (e : E) (U : Finset X) : Prop where
  live : e ∈ F
  crosses : ∀ f ∈ F, f ∈ A.border U ↔ f = e

structure Skeleton (A : Arcs E X) (F O : Finset E) : Prop where
  sub : O ⊆ F
  one : A.One F
  wall : ∀ e ∈ F, e ∉ O → ∃ U, A.Wall F e U

omit [Fintype E] [DecidableEq X] in
lemma Zone.mono (h : A.Zone F U) (hs : F ⊆ H) : A.Zone H U :=
  fun _ hp => h _ (fun _ he => hp _ (hs he))

omit [Fintype E] in
lemma Zone.change (h : A.Zone F U) (hx : x ∈ U) (hy : y ∈ U) (hV : x ∈ V) (hn : y ∉ V) :
    ∃ e ∈ F, A.tail e ∈ U ∧ A.head e ∈ U ∧ ¬(A.tail e ∈ V ↔ A.head e ∈ V) := by
  by_contra ht
  exact hn ((h (· ∈ V) (fun e he hu hv => by
    by_contra hz
    exact ht ⟨e,he,hu,hv,hz⟩) x hx y hy).mp hV)

lemma Zone.cross (h : A.Zone F U) (hx : x ∈ U) (hy : y ∈ U)
    (hV : x ∈ V) (hn : y ∉ V) (hw : A.Wall F e V) :
    A.tail e ∈ U ∧ A.head e ∈ U := by
  obtain ⟨f,hf,ha,hb,hc⟩ := h.change hx hy hV hn
  rw [← (hw.crosses f hf).mp (mem_border.mpr hc)]
  exact ⟨ha,hb⟩

lemma Wall.edge (h : A.Wall F e U) : e ∈ A.border U :=
  (h.crosses e h.live).mpr rfl

lemma Wall.ends (h : A.Wall F e U) :
    (A.tail e ∈ U ∧ A.head e ∉ U) ∨ (A.head e ∈ U ∧ A.tail e ∉ U) := by
  have := mem_border.mp h.edge
  tauto

lemma Wall.away (h : A.Wall F e U) (hf : f ∈ F) (hn : f ≠ e) :
    A.tail f ∈ U ↔ A.head f ∈ U := out_border.mp (mt (h.crosses f hf).mp hn)

lemma Wall.zone (h : A.Wall F e U) (ho : A.One F) : A.Zone F U := by
  intro P hp x hx y hy
  let Q (z : X) := if z ∈ U then P z else if A.tail e ∈ U then P (A.tail e) else P (A.head e)
  have he (f : E) (hf : f ∈ F) : Q (A.tail f) ↔ Q (A.head f) := by
    by_cases hn : f = e
    · subst f
      rcases h.ends with ⟨ht,hh⟩|⟨hh,ht⟩ <;> simp [Q,ht,hh]
    have hi := h.away hf hn
    by_cases ht : A.tail f ∈ U
    · simpa [Q,ht,hi.mp ht] using hp f hf ht (hi.mp ht)
    simp [Q,ht,mt hi.mpr ht]
  simpa [Q,hx,hy] using ho x y Q he

variable [Fintype X]

lemma Wall.compl (h : A.Wall F e U) : A.Wall F e Uᶜ := by
  refine ⟨h.live,?_⟩
  rw [border_compl]
  exact h.crosses

omit [Fintype E] [DecidableEq X] in
lemma zone_piece (A : Arcs E X) (F : Finset E) (x : X) : A.Zone F (A.piece F x) := by
  intro P hp y hy z hz
  let Q t := t ∈ A.piece F x ∧ P t
  have he (f : E) (hf : f ∈ F) : Q (A.tail f) ↔ Q (A.head f) := by
    have hh := piece_step A x hf
    exact ⟨fun h => ⟨hh.mp h.1,(hp f hf h.1 (hh.mp h.1)).mp h.2⟩,
      fun h => ⟨hh.mpr h.1,(hp f hf (hh.mpr h.1) h.1).mpr h.2⟩⟩
  have hl := (mem_piece.mp hy).symm.trans (mem_piece.mp hz)
  simpa [Q,hy,hz] using hl Q he

variable [DecidableEq E] [Fintype Y]

lemma Dual.skeleton [Nonempty X] [Nonempty Y] (h : A.Dual B) (hf : B.EdgeForest F)
    (hs : F ⊆ H) (ht : B.Spans F H) : A.Skeleton Fᶜ Hᶜ := by
  refine ⟨compl_subset_compl.mpr hs,h.across hf,?_⟩
  intro e he hm
  obtain ⟨U,hu⟩ := h.shore (mem_compl.mp he) (ht e (by simpa using hm))
  refine ⟨U,he,?_⟩
  intro f hF
  have hh : f ∈ A.border U \ F ↔ f ∈ ({e} : Finset E) := by rw [hu]
  simpa [mem_compl.mp hF] using hh

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialExit
section
/-!
# Branches outside a connected set

For a connected union of whole vertices of a tree, each incident
edge points to a different component of the complement. All statements
use the original site type and the two sets of live and contracted
edges.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
structure Exit (A : Arcs E X) (F : Finset E) (U : Finset X) (e : E) (V : Finset X) : Prop where
  cut : e ∈ A.border U
  wall : A.Wall F e V
  out : Disjoint U V

structure Block (A : Arcs E X) (F O : Finset E) (U : Finset X) : Prop where
  nonempty : U.Nonempty
  zone : A.Zone F U
  whole : Disjoint (A.border U) O

lemma Exit.ends (h : A.Exit F U e V) :
    (A.tail e ∈ U ∧ A.head e ∈ V) ∨ (A.head e ∈ U ∧ A.tail e ∈ V) := by
  have hh := mem_border.mp h.cut
  have ht : A.tail e ∈ U → A.tail e ∉ V := fun ht => disjoint_left.mp h.out ht
  have ha : A.head e ∈ U → A.head e ∉ V := fun ha => disjoint_left.mp h.out ha
  have := h.wall.ends
  tauto

lemma Exit.disjoint (h : A.Exit F U e V) (g : A.Exit F U f W)
    (ho : A.One F) (hn : e ≠ f) : Disjoint V W := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  have hi : ∃ y ∈ V, y ∉ W := by
    have hh := g.wall.away h.wall.live hn
    rcases h.ends with ⟨ht,hh'⟩|⟨hh',ht⟩
    · exact ⟨_,hh',fun hw => disjoint_left.mp g.out ht (hh.mpr hw)⟩
    exact ⟨_,ht,fun hw => disjoint_left.mp g.out hh' (hh.mp hw)⟩
  obtain ⟨y,hy,hy'⟩ := hi
  have hz := (h.wall.zone ho).cross hx hy hx' hy' g.wall
  rcases g.ends with ⟨ht,_⟩|⟨hh,_⟩
  · exact disjoint_left.mp h.out ht hz.1
  exact disjoint_left.mp h.out hh hz.2

lemma Wall.unique (h : A.Wall F e U) (g : A.Wall F e V)
    (ho : A.One F) (hx : x ∈ U ↔ x ∈ V) : U = V := by
  ext y
  refine (ho x y (fun t => t ∈ U ↔ t ∈ V) ?_).mp hx
  intro f hf
  have hh := (h.crosses f hf).trans (g.crosses f hf).symm
  rw [mem_border,mem_border] at hh
  tauto

lemma Exit.unique (h : A.Exit F U e V) (g : A.Exit F U e W) (ho : A.One F) :
    V = W := by
  have : U.Nonempty := by
    rcases h.ends with ⟨ht,_⟩|⟨ht,_⟩ <;> exact ⟨_,ht⟩
  obtain ⟨x,hx⟩ := this
  exact h.wall.unique g.wall ho (x := x)
    (iff_of_false (disjoint_left.mp h.out hx) (disjoint_left.mp g.out hx))

variable [Fintype X]

lemma Block.exit (h : A.Block F O U) (g : A.Skeleton F O) (he : e ∈ F)
    (hc : e ∈ A.border U) : ∃ V, A.Exit F U e V := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨V,hv⟩ := g.wall e he (disjoint_left.mp h.whole hc)
  have hh : ∃ W, A.Wall F e W ∧ x ∉ W := by
    by_cases hn : x ∈ V
    · exact ⟨_,hv.compl,by simpa using hn⟩
    exact ⟨_,hv,hn⟩
  obtain ⟨W,hw,hn⟩ := hh
  refine ⟨W,hc,hw,disjoint_left.mpr fun y hy hy' => ?_⟩
  have := h.zone.cross hy hx hy' hn hw
  exact mem_border.mp hc (iff_of_true this.1 this.2)

lemma Block.cover (h : A.Block F O U) (g : A.Skeleton F O) (hy : y ∉ U) :
    ∃ e V, A.Exit F U e V ∧ y ∈ V := by
  let P (x : X) := x ∈ U ∨ ∃ e V, A.Exit F U e V ∧ x ∈ V
  have hi (e : E) (he : e ∈ F) : P (A.tail e) ↔ P (A.head e) := by
    by_cases hc : e ∈ A.border U
    · obtain ⟨V,hv⟩ := h.exit g he hc
      rcases hv.ends with ⟨ht,hh⟩|⟨hh,ht⟩
      · exact iff_of_true (.inl ht) (.inr ⟨e,V,hv,hh⟩)
      exact iff_of_true (.inr ⟨e,V,hv,ht⟩) (.inl hh)
    refine or_congr (out_border.mp hc) ?_
    apply exists_congr
    intro f
    apply exists_congr
    intro V
    apply and_congr_right
    intro hv
    exact hv.wall.away he (fun he' => hc (he' ▸ hv.cut))
  obtain ⟨x,hx⟩ := h.nonempty
  exact ((g.one x y P hi).mp (.inl hx)).resolve_left hy

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialCenter
section
/-!
# Weighted centers and medians

Any pairwise intersecting family of individual bridge shores has
a common vertex. Add one such vertex for the heavy shores. For a
triple of sites, take one for the shores containing a majority.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X]
def Shore (A : Arcs E X) (F : Finset E) (U : Finset X) := ∃ e, A.Wall F e U

omit [Fintype X] in
lemma One.helly [Nonempty X] (h : A.One F) (C : Finset (Finset X))
    (hw : ∀ U ∈ C, A.Shore F U)
    (hi : ∀ U ∈ C, ∀ V ∈ C, ∃ x ∈ U, x ∈ V) :
    ∃ x, ∀ U ∈ C, x ∈ U := by
  induction C using Finset.induction_on with
  | empty => exact ⟨Classical.choice ‹Nonempty X›,by simp⟩
  | @insert U C _ ih =>
    obtain ⟨x,hx⟩ := ih (fun _ hu => hw _ (mem_insert.mpr (.inr hu)))
      (fun _ hu _ hv => hi _ (mem_insert.mpr (.inr hu)) _ (mem_insert.mpr (.inr hv)))
    by_cases hxu : x ∈ U
    · exact ⟨x,by simpa using And.intro hxu hx⟩
    obtain ⟨e,he⟩ := hw U (mem_insert_self _ _)
    have hh : ∀ V ∈ C, A.tail e ∈ V ∧ A.head e ∈ V := by
      intro V hv
      have hv' : V ∈ insert U C := mem_insert.mpr (.inr hv)
      obtain ⟨f,hf⟩ := hw V hv'
      obtain ⟨y,hy,hy'⟩ := hi U (mem_insert_self _ _) V hv'
      exact (hf.zone h).cross hy' (hx V hv) hy hxu he
    rcases he.ends with ht|ht
    · exact ⟨A.tail e,by simpa using And.intro ht.1 (show ∀ V ∈ C, A.tail e ∈ V from
        fun V hv => (hh V hv).1)⟩
    exact ⟨A.head e,by simpa using And.intro ht.1 (show ∀ V ∈ C, A.head e ∈ V from
      fun V hv => (hh V hv).2)⟩

lemma One.hit [Nonempty X] (h : A.One F) (P : Finset X → Prop)
    (hi : ∀ U V, P U → P V → ∃ x ∈ U, x ∈ V) :
    ∃ x, ∀ U, A.Shore F U → P U → x ∈ U := by
  classical
  let C := (univ : Finset X).powerset.filter fun U => A.Shore F U ∧ P U
  have hc (U : Finset X) : U ∈ C ↔ A.Shore F U ∧ P U := by simp [C]
  obtain ⟨x,hx⟩ := h.helly C (fun _ hu => ((hc _).mp hu).1)
    (fun U hu V hv => hi U V ((hc _).mp hu).2 ((hc _).mp hv).2)
  exact ⟨x,fun U hu hp => hx U ((hc U).mpr ⟨hu,hp⟩)⟩

def Major (x y z : X) (U : Finset X) :=
  x ∈ U ∧ y ∈ U ∨ x ∈ U ∧ z ∈ U ∨ y ∈ U ∧ z ∈ U

lemma One.median (h : A.One F) (x y z : X) :
    ∃ w, ∀ U, A.Shore F U → Major x y z U → w ∈ U := by
  let _ : Nonempty X := ⟨x⟩
  apply h.hit
  rintro U V (hx|hx|hx) (hy|hy|hy) <;>
    first | exact ⟨x,by tauto,by tauto⟩ | exact ⟨y,by tauto,by tauto⟩ |
      exact ⟨z,by tauto,by tauto⟩

lemma One.center [Nonempty X] (h : A.One F) {D : Type*} (d : D → X) (W : Finset D) :
    ∃ x, ∀ U, A.Shore F U → x ∉ U → 2 * (W.filter (fun t => d t ∈ U)).card ≤ W.card := by
  classical
  let P (U : Finset X) := W.card < 2 * (W.filter (fun t => d t ∈ U)).card
  have hi (U V : Finset X) (hu : P U) (hv : P V) : ∃ x ∈ U, x ∈ V := by
    by_contra ht
    have hd : Disjoint (W.filter fun t => d t ∈ U) (W.filter fun t => d t ∈ V) :=
      disjoint_left.mpr fun t ht₁ ht₂ => ht ⟨d t,(mem_filter.mp ht₁).2,(mem_filter.mp ht₂).2⟩
    have hh := card_le_card (union_subset (filter_subset _ W) (filter_subset _ W) :
        (W.filter fun t => d t ∈ U) ∪ (W.filter fun t => d t ∈ V) ⊆ W)
    rw [card_union_of_disjoint hd] at hh
    unfold P at hu hv
    omega
  obtain ⟨x,hx⟩ := h.hit P hi
  exact ⟨x,fun U hu hn => le_of_not_gt (fun hp => hn (hx U hu hp))⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialMedians
section
/-!
# Marking medians to leave at most two exits

Mark all medians of triples from an initial set. An exterior branch
containing a median contains an original mark. Marks in three distinct
branches would put their median back internalEdges the unmarked component.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z : Finset X}
structure Filled (A : Arcs E X) (F : Finset E) (P Z : Finset X) : Prop where
  keeps : P ⊆ Z
  old : ∀ U, A.Shore F U → ∀ w ∈ Z, w ∈ U → ∃ x ∈ P, x ∈ U
  median : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∃ w ∈ Z, ∀ U, A.Shore F U → Major x y z U → w ∈ U

lemma One.fill (h : A.One F) (P : Finset X) :
    ∃ Z, A.Filled F P Z ∧ Z.card ≤ P.card + P.card * (P.card * P.card) := by
  choose m hm using h.median
  let f (t : X × X × X) := m t.1 t.2.1 t.2.2
  let S := P ×ˢ (P ×ˢ P)
  let Z := P ∪ S.image f
  refine ⟨Z,⟨subset_union_left,?_,?_⟩,?_⟩
  · intro U hu w hw hw'
    rcases mem_union.mp hw with hh|hh
    · exact ⟨w,hh,hw'⟩
    obtain ⟨⟨x,y,z⟩,hs,rfl⟩ := mem_image.mp hh
    simp only [S,mem_product] at hs
    by_cases hx : x ∈ U
    · exact ⟨x,hs.1,hx⟩
    by_cases hy : y ∈ U
    · exact ⟨y,hs.2.1,hy⟩
    obtain ⟨e,he⟩ := hu
    exact (mem_compl.mp (hm x y z Uᶜ ⟨e,he.compl⟩
      (.inl ⟨mem_compl.mpr hx,mem_compl.mpr hy⟩)) hw').elim
  · intro x hx y hy z hz
    refine ⟨m x y z,mem_union_right _ (mem_image.mpr ⟨(x,y,z),?_,rfl⟩),hm x y z⟩
    simp [S,hx,hy,hz]
  have hi := card_image_le (s := S) (f := f)
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  simpa [S,card_product] using hi

/- Each marked exterior branch contains an original mark. -/
omit [Fintype X] in
lemma Filled.branch (h : A.Filled F P Z) (he : A.Exit F U e V)
    (hz : ∀ e V, A.Exit F U e V → ∃ z ∈ Z, z ∈ V) :
    ∃ x ∈ P, x ∈ V := by
  obtain ⟨z,hz,hv⟩ := hz e V he
  exact h.old V ⟨e,he.wall⟩ z hz hv

lemma Block.two [DecidableEq E] (h : A.Block F O U) (g : A.Skeleton F O)
    (hp : A.Filled F P Z) (hd : Disjoint U Z)
    (hz : ∀ e V, A.Exit F U e V → ∃ z ∈ Z, z ∈ V) :
    (A.border U ∩ F).card ≤ 2 := by
  by_contra ht
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp (lt_of_not_ge ht)
  obtain ⟨V₁,h₁⟩ := h.exit g (mem_inter.mp ha).2 (mem_inter.mp ha).1
  obtain ⟨V₂,h₂⟩ := h.exit g (mem_inter.mp hb).2 (mem_inter.mp hb).1
  obtain ⟨V₃,h₃⟩ := h.exit g (mem_inter.mp hc).2 (mem_inter.mp hc).1
  obtain ⟨x,hx,hx'⟩ := hp.branch h₁ hz
  obtain ⟨y,hy,hy'⟩ := hp.branch h₂ hz
  obtain ⟨z,hz,hz'⟩ := hp.branch h₃ hz
  obtain ⟨w,hw,hm⟩ := hp.median x hx y hy z hz
  obtain ⟨e,V,hv,hw'⟩ := h.cover g (disjoint_right.mp hd hw)
  have he {f : E} {W : Finset X} {t : X} (hf : A.Exit F U f W) (ht : t ∈ W)
      (hn : f ≠ e) : t ∈ Vᶜ := mem_compl.mpr (disjoint_left.mp (hf.disjoint hv g.one hn) ht)
  apply mem_compl.mp (hm Vᶜ ⟨_,hv.wall.compl⟩ _) hw'
  by_cases ha' : a = e
  · subst e
    exact .inr (.inr ⟨he h₂ hy' hab.symm,he h₃ hz' hac.symm⟩)
  by_cases hb' : b = e
  · subst e
    exact .inr (.inl ⟨he h₁ hx' hab,he h₃ hz' hbc.symm⟩)
  exact .inl ⟨he h₁ hx' ha',he h₂ hy' hb'⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialResidue
section
/-!
# Packets after removing the marked classes

We use live edges with both endpoints unpinned and take their
components. A pin is the entire class of a marked site.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq X] {L O J : Finset E} {f : E}
variable {P Z Q R : Finset X}
def Unpinned (A : Arcs E X) (O : Finset E) (Z U : Finset X) :=
  ∀ x, x ∉ U ↔ ∃ z ∈ Z, A.Linked O x z

def internalEdges (A : Arcs E X) (F : Finset E) (U : Finset X) :=
  F.filter fun e => A.tail e ∈ U ∧ A.head e ∈ U

lemma mem_inside : e ∈ A.internalEdges F U ↔ e ∈ F ∧ A.tail e ∈ U ∧ A.head e ∈ U :=
  mem_filter

variable [Fintype X]

def Residue (A : Arcs E X) (F : Finset E) (U Q : Finset X) :=
  ∃ x ∈ U, Q = A.piece (A.internalEdges F U) x

lemma Residue.atSite (A : Arcs E X) (F : Finset E) (hx : x ∈ U) :
    A.Residue F U (A.piece (A.internalEdges F U) x) := ⟨x,hx,rfl⟩

lemma Residue.eq (h : A.Residue F U Q) (hx : x ∈ Q) :
    A.piece (A.internalEdges F U) x = Q := by
  obtain ⟨y,_,rfl⟩ := h
  exact piece_eq hx

lemma Residue.sub (h : A.Residue F U Q) : Q ⊆ U := by
  obtain ⟨x,hx,rfl⟩ := h
  exact piece_inside (fun _ he => iff_of_true (mem_inside.mp he).2.1 (mem_inside.mp he).2.2) hx

lemma Residue.ne (h : A.Residue F U Q) : Q.Nonempty := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x,mem_own _ _ _⟩

lemma Residue.zone (h : A.Residue F U Q) : A.Zone F Q := by
  obtain ⟨x,_,rfl⟩ := h
  exact (zone_piece _ _ _).mono (filter_subset _ _)
lemma Residue.move (h : A.Residue F U Q) (hf : e ∈ F) (ht : A.tail e ∈ U)
    (hh : A.head e ∈ U) : A.tail e ∈ Q ↔ A.head e ∈ Q := by
  obtain ⟨x,_,rfl⟩ := h
  exact piece_step _ _ (mem_inside.mpr ⟨hf,ht,hh⟩)

omit [Fintype X] [DecidableEq X] in
lemma Unpinned.disj (h : A.Unpinned O Z U) : Disjoint U Z :=
  disjoint_left.mpr fun x hx hz => (h x).mpr ⟨x,hz,Linked.refl _ _ _⟩ hx

omit [Fintype X] [DecidableEq X] in
lemma Unpinned.move (h : A.Unpinned O Z U) (hl : A.Linked O x y) :
    x ∈ U ↔ y ∈ U := by
  apply not_iff_not.mp
  rw [h,h]
  exact ⟨fun ⟨z,hz,hx⟩ => ⟨z,hz,hl.symm.trans hx⟩,fun ⟨z,hz,hy⟩ => ⟨z,hz,hl.trans hy⟩⟩

variable [Fintype E]

lemma Residue.block (h : A.Residue F U Q) (g : A.Skeleton F O)
    (hu : A.Unpinned O Z U) : A.Block F O Q := by
  refine ⟨h.ne,h.zone,disjoint_left.mpr fun e hc he => ?_⟩
  have hh := hu.move (Linked.edge A he)
  apply mem_border.mp hc
  by_cases ht : A.tail e ∈ U
  · exact h.move (g.sub he) ht (hh.mp ht)
  exact iff_of_false (fun hx => ht (h.sub hx)) (fun hx => ht (hh.mpr (h.sub hx)))

lemma Residue.hit (h : A.Residue F U Q) (g : A.Skeleton F O)
    (hu : A.Unpinned O Z U) (he : A.Exit F Q e V) : ∃ z ∈ Z, z ∈ V := by
  have hn : ∃ x ∈ V, x ∉ U := by
    have hc := mem_border.mp he.cut
    rcases he.ends with ⟨ht,hh⟩|⟨hh,ht⟩
    · exact ⟨_,hh,fun hf => hc (h.move he.wall.live (h.sub ht) hf)⟩
    exact ⟨_,ht,fun hf => hc (h.move he.wall.live hf (h.sub hh))⟩
  obtain ⟨x,hx,hx'⟩ := hn
  obtain ⟨z,hz,hz'⟩ := (hu x).mp hx'
  refine ⟨z,hz,(hz' (· ∈ V) ?_).mp hx⟩
  intro f hf
  exact he.wall.away (g.sub hf) (fun hf' =>
    disjoint_left.mp (h.block g hu).whole he.cut (hf' ▸ hf))

lemma Residue.two [DecidableEq E] (h : A.Residue F U Q) (g : A.Skeleton F O)
    (hu : A.Unpinned O Z U) (hp : A.Filled F P Z) : (A.border Q ∩ F).card ≤ 2 :=
  (h.block g hu).two g hp (Disjoint.mono_left h.sub hu.disj) (fun _ _ => h.hit g hu)

lemma Residue.mass (h : A.Residue F U Q) (g : A.Skeleton F O)
    (hu : A.Unpinned O Z U) {D : Type*} (d : D → X) (W : Finset D) (hx : x ∈ Z)
    (hb : ∀ V, A.Shore F V → x ∉ V → 2 * (W.filter (fun t => d t ∈ V)).card ≤ W.card) :
    2 * (W.filter (fun t => d t ∈ Q)).card ≤ W.card := by
  have hn : x ∉ Q := fun hq => disjoint_left.mp hu.disj (h.sub hq) hx
  obtain ⟨e,V,hv,hx'⟩ := (h.block g hu).cover g hn
  have hh := hb Vᶜ ⟨_,hv.wall.compl⟩ (by simpa using hx')
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hh
  intro t ht
  obtain ⟨ht,hq⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,mem_compl.mpr (disjoint_left.mp hv.out hq)⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialTax
section
/-!
# Counting medial edges inside a mask

Cutting T into two pieces counts each edge leaving T once and
each edge between the pieces twice.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq X] [DecidableEq E] [Fintype E] {Q R : Finset X}
def tax (A : Arcs E X) (U V : Finset X) : ℕ :=
  (A.border V ∩ A.internalEdges univ U).card

lemma tax_le (A : Arcs E X) (U V : Finset X) : A.tax U V ≤ (A.border V).card :=
  card_le_card inter_subset_left

lemma mem_paid : e ∈ A.border V ∩ A.internalEdges univ U ↔
    ¬(A.tail e ∈ V ↔ A.head e ∈ V) ∧ A.tail e ∈ U ∧ A.head e ∈ U := by
  simp [mem_inside,mem_border]

omit [Fintype E] in
lemma card_toggle (S T : Finset E) :
    (toggle S T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have hh : Disjoint (toggle S T) (S ∩ T) := disjoint_left.mpr
    fun _ hx hy => mem_toggle.mp hx (iff_of_true (mem_inter.mp hy).1 (mem_inter.mp hy).2)
  have he : toggle S T ∪ (S ∩ T) = S ∪ T := by
    ext x
    simp only [mem_toggle,mem_inter,mem_union]
    tauto
  have hc := card_union_of_disjoint hh
  rw [he] at hc
  have := card_union_add_card_inter S T
  omega

lemma tax_eq (A : Arcs E X) (U V : Finset X) :
    (A.border (U ∩ V)).card + (A.border (U \ V)).card =
      (A.border U).card + 2 * A.tax U V := by
  have hh : Disjoint (U ∩ V) (U \ V) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have he : (U ∩ V) ∪ (U \ V) = U := by ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto
  have hi : A.border (U ∩ V) ∩ A.border (U \ V) = A.border V ∩ A.internalEdges univ U := by
    ext e
    rw [mem_paid]
    simp only [mem_inter,mem_border,mem_sdiff]
    tauto
  rw [← card_toggle,← border_disj hh,he,hi,tax]

def Isolated (A : Arcs E X) (U V : Finset X) :=
  ∀ e, A.tail e ∈ U → A.head e ∈ U → (A.tail e ∈ V ↔ A.head e ∈ V)

lemma Isolated.localize (h : A.Isolated U V) (hs : V ⊆ U) (W : Finset X) :
    A.tax U (W ∩ V) = A.tax V W := by
  unfold tax
  congr 1
  ext e
  rw [mem_paid,mem_paid,mem_inter,mem_inter]
  have ht : A.tail e ∈ V → A.tail e ∈ U := fun ht => hs ht
  have hh : A.head e ∈ V → A.head e ∈ U := fun hh => hs hh
  have hi := h e
  tauto

lemma Isolated.zero (h : A.Isolated U V) : A.tax U V = 0 := by
  have hh : A.border V ∩ A.internalEdges univ U = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨hb,ht,hh⟩ := mem_paid.mp he
    exact hb (h e ht hh)
  rw [tax,hh,card_empty]

omit [Fintype E] [DecidableEq E] in
lemma Isolated.union (h : A.Isolated U V) (g : A.Isolated U W) : A.Isolated U (V ∪ W) := by
  intro e he hf
  rw [mem_union,mem_union,h e he hf,g e he hf]

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialGround
section
/-!
# A forest with multiple roots at potential zero

A relative cycle is tested only against potentials zero at every
root. Thus two short paths from the ends of any edge to possibly
different roots close the edge. A forest with at most one root per
tree has no nonempty relative cycles.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E]
def Relative (A : Arcs E X) (U : Finset X) (S : Finset E) :=
  ∀ p : X → ℤ, (∀ x ∈ U, p x = 0) → (∑ e ∈ S, A.gradient p e) % 2 = 0

def Rooted (A : Arcs E X) (U : Finset X) (F : Finset E) :=
  ∀ S ⊆ F, A.Relative U S → S = ∅

omit [DecidableEq E] in
lemma LoopSet.relative (h : A.LoopSet S) (U : Finset X) : A.Relative U S :=
  fun p _ => h p

omit [DecidableEq E] in
lemma Stroke.relative (h : A.Stroke S x y) (hx : x ∈ U) (hy : y ∈ U) : A.Relative U S := by
  intro p hp
  rw [h,hp _ hx,hp _ hy]
  rfl

omit [DecidableEq E] in
lemma Rooted.forest (h : A.Rooted U F) : A.EdgeForest F :=
  fun _ hs hh => h _ hs (hh.relative U)

omit [DecidableEq E] in
lemma Rooted.sub (h : A.Rooted U F) (ht : T ⊆ F) : A.Rooted U T :=
  fun _ hs => h _ (hs.trans ht)

lemma Relative.join (h : A.Relative U S) (g : A.Relative U T) :
    A.Relative U (toggle S T) := by
  intro p hp
  rw [toggle_sum]
  have := h p hp
  have := g p hp
  omega

lemma xor_cost (S T : Finset E) : (toggle S T).card ≤ S.card + T.card :=
  (card_le_card toggle_sub).trans (card_union_le _ _)

lemma xor_recover (S T : Finset E) : S ⊆ toggle S T ∪ T := by
  intro e he
  rw [mem_union,mem_toggle]
  tauto

lemma xor_split (S T : Finset E) : S.card ≤ (toggle S T).card + T.card :=
  (card_le_card (xor_recover _ _)).trans (card_union_le _ _)

lemma Rooted.charge (hr : A.Rooted U F) (h : A.Relative U S) {b : ℕ}
    (hc : ∀ e ∈ S \ F, ∃ T, A.Relative U T ∧ T \ F = {e} ∧ T.card ≤ b) :
    S.card ≤ (S \ F).card * b := by
  generalize hs : S \ F = H at hc ⊢
  induction H using Finset.strongInductionOn generalizing S with
  | _ H ih =>
    by_cases hz : H = ∅
    · rw [hz] at hs
      have hh : S ⊆ F := by
        intro e he
        by_contra ht
        have hg : e ∈ S \ F := mem_sdiff.mpr ⟨he,ht⟩
        rw [hs] at hg
        exact notMem_empty _ hg
      rw [hr _ hh h,card_empty]
      exact Nat.zero_le _
    obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hz
    obtain ⟨T,ht,ht',htc⟩ := hc e he
    have hh : toggle S T \ F = H.erase e := by
      ext f
      have h₁ : f ∈ S \ F ↔ f ∈ H := by rw [hs]
      have h₂ : f ∈ T \ F ↔ f ∈ ({e} : Finset E) := by rw [ht']
      simp only [mem_sdiff,mem_singleton] at h₁ h₂
      rw [mem_sdiff,mem_erase,mem_toggle]
      by_cases hn : f = e
      · subst f
        tauto
      tauto
    have hi := ih _ (erase_ssubset he) (h.join ht) hh
      (fun f hf => hc f (mem_of_mem_erase hf))
    have hk : H.card = (H.erase e).card + 1 := (card_erase_add_one he).symm
    rw [hk,Nat.add_mul,one_mul]
    exact (xor_split S T).trans (Nat.add_le_add hi htc)

def Near (A : Arcs E X) (F : Finset E) (U : Finset X) (r : ℕ) (x : X) :=
  ∃ y ∈ U, ∃ T ⊆ F, A.Stroke T x y ∧ T.card ≤ r

lemma Rooted.length {r : ℕ} (hr : A.Rooted U F) (h : A.LoopSet S)
    (hc : ∀ e ∈ S \ F, A.Near F U r (A.tail e) ∧ A.Near F U r (A.head e)) :
    S.card ≤ (S \ F).card * (2*r+1) := by
  apply hr.charge (h.relative _)
  intro e he
  obtain ⟨⟨x,hx,L,hL,hl,hrl⟩,⟨y,hy,R,hR,hr,hrr⟩⟩ := hc e he
  refine ⟨_,((hl.symm.join (Stroke.single _ e)).join hr).relative hx hy,?_,?_⟩
  · ext f
    have h₁ : f ∈ L → f ∈ F := fun hf => hL hf
    have h₂ : f ∈ R → f ∈ F := fun hf => hR hf
    have h₃ : f = e → f ∉ F := fun hf => hf.symm ▸ (mem_sdiff.mp he).2
    simp only [mem_sdiff,mem_toggle,mem_singleton]
    tauto
  have hc' := xor_cost L {e}
  rw [card_singleton] at hc'
  exact (xor_cost _ R).trans (by omega)

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialHeight
section
/-!
# Choosing one parent toward a set of roots

Give each nonroot one edge going to a smaller level. A nonempty
relative cycle would have to end at the highest chosen child.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable {d : X → ℕ} {c : E → X}
structure Descent (A : Arcs E X) (F : Finset E) (U : Finset X)
    (d : X → ℕ) (c : E → X) : Prop where
  down : ∀ e ∈ F, (A.tail e = c e ∧ d (A.head e) < d (c e)) ∨
    (A.head e = c e ∧ d (A.tail e) < d (c e))
  inj : ∀ e ∈ F, ∀ f ∈ F, c e = c f → e = f
  not_root : ∀ e ∈ F, c e ∉ U

lemma Descent.rooted (h : A.Descent F U d c) : A.Rooted U F := by
  classical
  intro S hs ht
  by_contra hn
  obtain ⟨e,he,hmax⟩ := S.exists_max_image (fun f => d (c f)) (nonempty_iff_ne_empty.mpr hn)
  let p : X → ℤ := fun t => if t = c e then 1 else 0
  have hh := ht p (fun x hx => if_neg (fun hx' : x = c e => h.not_root e (hs he) (hx' ▸ hx)))
  have hz (f : E) (hf : f ∈ S) (hne : f ≠ e) : A.gradient p f = 0 := by
    have hu := hmax f hf
    have hv : c f ≠ c e := fun hc => hne (h.inj _ (hs hf) _ (hs he) hc)
    rcases h.down f (hs hf) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · have h₃ : A.head f ≠ c e := fun heq => by rw [heq] at h₂; omega
      simp [gradient,p,h₁,h₃,hv]
    have h₃ : A.tail f ≠ c e := fun heq => by rw [heq] at h₂; omega
    simp [gradient,p,h₁,h₃,hv]
  rw [sum_eq_single e hz (fun hn => (hn he).elim)] at hh
  rcases h.down e (hs he) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have h₃ : A.head e ≠ c e := fun heq => by rw [heq] at h₂; omega
    simp [gradient,p,h₁,h₃] at hh
  have h₃ : A.tail e ≠ c e := fun heq => by rw [heq] at h₂; omega
  simp [gradient,p,h₁,h₃] at hh

def top (A : Arcs E X) (d : X → ℕ) (e : E) :=
  if d (A.tail e) < d (A.head e) then A.head e else A.tail e

def Step (A : Arcs E X) (e : E) (x y : X) :=
  A.tail e = x ∧ A.head e = y ∨ A.tail e = y ∧ A.head e = x

lemma Step.stroke (h : A.Step e x y) : A.Stroke {e} x y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Stroke.single _ _
  exact (Stroke.single _ _).symm

lemma Step.top (h : A.Step e x y) (hd : d y < d x) : A.top d e = x := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [Arcs.top,not_lt.mpr hd.le]
  simp [Arcs.top,hd]

variable [DecidableEq E] [DecidableEq X] {p : X → E}

def parents (p : X → E) (V U : Finset X) := (V \ U).image p

structure Routing (A : Arcs E X) (H : Finset E) (V U : Finset X) (d : X → ℕ)
    (p : X → E) : Prop where
  live : ∀ x ∈ V, x ∉ U → p x ∈ H
  step : ∀ x ∈ V, x ∉ U → ∃ y ∈ V, d y < d x ∧ A.Step (p x) x y

lemma Routing.sub (h : A.Routing H V U d p) : parents p V U ⊆ H := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact h.live _ (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2

lemma Routing.descent (h : A.Routing H V U d p) :
    A.Descent (parents p V U) U d (A.top d) := by
  have hh (e : E) (he : e ∈ parents p V U) : ∃ x ∈ V \ U, e = p x ∧ A.top d e = x := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,_,hd,hs⟩ := h.step _ (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    exact ⟨x,hx,rfl,hs.top hd⟩
  constructor
  · intro e he
    obtain ⟨x,hx,rfl,ht⟩ := hh _ he
    obtain ⟨y,_,hd,hs⟩ := h.step _ (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    rw [ht]
    rcases hs with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact .inl ⟨ha,hb.symm ▸ hd⟩
    exact .inr ⟨hb,ha.symm ▸ hd⟩
  · intro e he f hf ht
    obtain ⟨x,_,rfl,hx⟩ := hh _ he
    obtain ⟨y,_,rfl,hy⟩ := hh _ hf
    exact congrArg p (hx.symm.trans (ht.trans hy))
  intro e he
  obtain ⟨x,hx,_,ht⟩ := hh _ he
  rw [ht]
  exact (mem_sdiff.mp hx).2

lemma Routing.path (h : A.Routing H V U d p) (hx : x ∈ V) :
    A.Near (parents p V U) U (d x) x := by
  generalize he : d x = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hz : x ∈ U
    · exact ⟨x,hz,∅,empty_subset _,(LoopSet.empty _).stroke x,by simp⟩
    obtain ⟨y,hy,hd,hs⟩ := h.step _ hx hz
    obtain ⟨z,hz',T,ht,ht',hc⟩ := ih (d y) (hd.trans_eq he) hy rfl
    have hh : p x ∈ parents p V U := mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,hz⟩,rfl⟩
    refine ⟨z,hz',_,toggle_sub.trans (union_subset (singleton_subset_iff.mpr hh) ht),
      hs.stroke.join ht',?_⟩
    refine (xor_cost _ _).trans ?_
    rw [card_singleton]
    omega

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialPick
section
/-!
# Splitting a set of branches by peeling an open trail

For a fixed class C, the region being split is disjoint from C.
Its live boundary is given by the live members of a subset of the
boundary of C. On peeling such a member the corresponding entire
branch is removed.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z Q R : Finset X} [DecidableEq E]
omit [Fintype X] in
lemma border_sdiff (A : Arcs E X) (h : V ⊆ U) :
    A.border (U \ V) = toggle (A.border U) (A.border V) := by
  have he : U \ V = toggle U V := by
    ext x
    have hh : x ∈ V → x ∈ U := fun hx => h hx
    simp only [mem_sdiff,mem_toggle]
    tauto
  rw [he,border_toggle]

omit [DecidableEq E] in
lemma Skeleton.vertex (h : A.Skeleton F O) (x : X) :
    A.Block F O (A.piece O x) :=
  ⟨⟨x,mem_own _ _ _⟩,(zone_piece _ _ _).mono h.sub,border_piece _ _ _⟩

omit [Fintype X] [DecidableEq X] [Fintype E] in
lemma Stroke.remove (h : A.Stroke S x y) (hn : S.Nonempty) :
    ∃ e ∈ S, ∃ a b, A.Stroke (S.erase e) a b := by
  by_cases hh : x = y
  · subst y
    obtain ⟨e,he⟩ := hn
    exact ⟨e,he,_,_,(h.loopSet.stroke (A.tail e)).peel (d := (e,true)) he⟩
  obtain ⟨d,hd,hx⟩ := h.ends hh
  subst x
  exact ⟨d.1,hd,_,_,h.peel hd⟩

structure Fan (A : Arcs E X) (F : Finset E) (Q U : Finset X) (S : Finset E) : Prop where
  disj : Disjoint Q U
  sub : S ⊆ A.border Q
  agrees : ∀ f ∈ F, f ∈ A.border U ↔ f ∈ S

omit [Fintype X] [DecidableEq E] in
lemma Fan.branch (h : A.Fan F Q U S) (ho : A.One F)
    (hv : A.Exit F Q e V) (he : e ∈ S) : V ⊆ U := by
  have hc := mem_border.mp ((h.agrees e hv.wall.live).mpr he)
  have hn : ∃ x ∈ V, x ∈ U := by
    rcases hv.ends with ⟨ht,hh⟩|⟨hh,ht⟩
    · have := disjoint_left.mp h.disj ht
      exact ⟨_,hh,by tauto⟩
    have := disjoint_left.mp h.disj hh
    exact ⟨_,ht,by tauto⟩
  obtain ⟨x,hx,hx'⟩ := hn
  intro y hy
  refine ((hv.wall.zone ho) (· ∈ U) ?_ x hx y hy).mp hx'
  intro f hf ht hh
  apply out_border.mp
  intro hb
  have hc' := h.sub ((h.agrees f hf).mp hb)
  exact mem_border.mp hc' (iff_of_false (disjoint_right.mp hv.out ht)
    (disjoint_right.mp hv.out hh))

omit [Fintype X] in
lemma Fan.drop (h : A.Fan F Q U S) (ho : A.One F)
    (hv : A.Exit F Q e V) (he : e ∈ S) : A.Fan F Q (U \ V) (S.erase e) := by
  refine ⟨Disjoint.mono_right sdiff_subset h.disj,(erase_subset _ _).trans h.sub,?_⟩
  intro f hf
  rw [border_sdiff _ (h.branch ho hv he),mem_toggle,h.agrees f hf,hv.wall.crosses f hf,mem_erase]
  by_cases hn : f = e
  · subst f
    tauto
  tauto

omit [Fintype X] in
lemma Fan.skip (h : A.Fan F Q U S) (hn : e ∉ F) : A.Fan F Q U (S.erase e) := by
  refine ⟨h.disj,(erase_subset _ _).trans h.sub,?_⟩
  intro f hf
  have hh : f ≠ e := fun hp => hn (hp ▸ hf)
  simp [hh,h.agrees f hf]

omit [Fintype X] [DecidableEq E] in
lemma Fan.empty (h : A.Fan F Q U ∅) (ho : A.One F) (hn : Q.Nonempty) : U = ∅ := by
  obtain ⟨x,hx⟩ := hn
  apply eq_empty_of_forall_notMem
  intro y hy
  refine disjoint_left.mp h.disj hx ((ho y x (· ∈ U) ?_).mp hy)
  intro f hf
  exact out_border.mp (fun hc => notMem_empty f ((h.agrees f hf).mp hc))

omit [Fintype X] in
lemma Wall.fan (h : A.Wall F e U) (hq : Q ⊆ U) (he : e ∈ A.border Q) :
    A.Fan F Q (U \ Q) ((A.border Q).erase e) := by
  refine ⟨disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx),erase_subset _ _,?_⟩
  intro f hf
  rw [border_sdiff _ hq,mem_toggle,h.crosses f hf,mem_erase]
  by_cases hn : f = e
  · subst f
    tauto
  tauto

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialAssemble
section
/-!
# A binary hierarchy from a tree of contracted classes

A partial group of children at a junction is represented by a trail
on the boundary of the class. Its discrepancy with the desired cut
is supported on the opposite forest. This handles arbitrarily many
children in a single recursion.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z Q R : Finset X} [DecidableEq E]
variable {done : Finset X → Prop}
def Narrow (A : Arcs E X) (B : Arcs E Y) (F O : Finset E) (U : Finset X) :=
  ∃ x S a b, S ⊆ A.border (A.piece O x) ∧ B.Stroke S a b ∧
    ∀ f ∈ F, f ∈ A.border U ↔ f ∈ S

structure Assembly (A : Arcs E X) (B : Arcs E Y) (F O : Finset E)
    (done : Finset X → Prop) : Prop where
  tree : A.Skeleton F O
  empty : done ∅
  leaf : ∀ x, done (A.piece O x)
  split : ∀ U V, done U → done V → Disjoint U V → A.Narrow B F O (U ∪ V) → done (U ∪ V)

omit [DecidableEq E] in
lemma Assembly.glue (h : A.Assembly B F O done) (hu : done U) (hv : done V)
    (hd : Disjoint U V) (he : U ∪ V = W) (hn : A.Narrow B F O W) : done W := by
  subst W
  exact h.split _ _ hu hv hd hn

lemma Assembly.fan (h : A.Assembly B F O done) (x : X)
    (hf : A.Fan F (A.piece O x) U S) {a b : Y} (ht : B.Stroke S a b)
    (ih : ∀ V, (∃ e, A.Wall F e V ∧ e ∉ O) → V ⊆ U → done V) : done U := by
  induction S using Finset.strongInductionOn generalizing a b U with
  | _ S recu =>
    by_cases hz : S = ∅
    · subst S
      rw [hf.empty h.tree.one (h.tree.vertex x).nonempty]
      exact h.empty
    obtain ⟨e,he,u,v,huv⟩ := ht.remove (nonempty_iff_ne_empty.mpr hz)
    by_cases hl : e ∈ F
    · obtain ⟨V,hv⟩ := (h.tree.vertex x).exit h.tree hl (hf.sub he)
      have hs := hf.branch h.tree.one hv he
      have hh := recu _ (erase_ssubset he) (hf.drop h.tree.one hv he) huv
        (fun W hw hs => ih W hw (hs.trans sdiff_subset))
      have he' : V ∪ (U \ V) = U := by
        ext t
        have h₀ : t ∈ V → t ∈ U := fun ht => hs ht
        simp only [mem_union,mem_sdiff]
        tauto
      exact h.glue (ih V ⟨e,hv.wall,disjoint_left.mp (border_piece A O x) hv.cut⟩ hs) hh
        (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
        he' ⟨x,S,a,b,hf.sub,ht,hf.agrees⟩
    exact recu _ (erase_ssubset he) (hf.skip hl) huv ih

omit [DecidableEq E] in
lemma Wall.root (h : A.Wall F e U) (g : A.Skeleton F O) (ho : e ∉ O) :
    ∃ x, A.piece O x ⊆ U ∧ e ∈ A.border (A.piece O x) := by
  have hh : ∀ f ∈ O, A.tail f ∈ U ↔ A.head f ∈ U := by
    intro f hf
    exact h.away (g.sub hf) (fun hn => ho (hn ▸ hf))
  rcases h.ends with ⟨ht,hl⟩|⟨hl,ht⟩
  · have hs := piece_inside hh ht
    exact ⟨_,hs,mem_border.mpr fun he => hl (hs (he.mp (mem_own _ _ _)))⟩
  have hs := piece_inside hh hl
  exact ⟨_,hs,mem_border.mpr fun he => ht (hs (he.mpr (mem_own _ _ _)))⟩

omit [Fintype X] in
lemma union_drop (hs : V ⊆ U) : V ∪ (U \ V) = U := by
  ext t
  have : t ∈ V → t ∈ U := fun ht => hs ht
  simp only [mem_union,mem_sdiff]
  tauto

variable [Fintype Y]

lemma Assembly.side (h : A.Assembly B F O done) (g : A.Dual B)
    (hu : ∃ e, A.Wall F e U ∧ e ∉ O) : done U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨e,he,ho⟩ := hu
    obtain ⟨x,hx,hx'⟩ := he.root h.tree ho
    have hc := (g.even (A.piece O x)).stroke (B.tail e)
    have hv : done (U \ A.piece O x) := by
      refine h.fan x (he.fan hx hx') (hc.peel (d := (e,true)) hx') ?_
      intro V hV hs
      apply ih V _ hV
      refine ⟨hs.trans sdiff_subset,fun hh => ?_⟩
      exact (mem_sdiff.mp (hs (hh (hx (mem_own _ _ _))))).2 (mem_own _ _ _)
    refine h.glue (h.leaf x) hv
      (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
      (union_drop hx) ⟨x,{e},_,_,singleton_subset_iff.mpr hx',Stroke.single B e,?_⟩
    intro f hf
    rw [he.crosses f hf,mem_singleton]

theorem Assembly.all [Nonempty X] [Nonempty Y] (h : A.Assembly B F O done)
    (g : A.Dual B) : done univ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨a⟩ := ‹Nonempty Y›
  let Q := A.piece O x
  have hd : Disjoint Q (univ \ Q) := disjoint_left.mpr fun _ ht hh => (mem_sdiff.mp hh).2 ht
  have hf : A.Fan F Q (univ \ Q) (A.border Q) := by
    refine ⟨hd,Finset.Subset.refl _,fun f hf => ?_⟩
    rw [show univ \ Q = Qᶜ by ext; simp,border_compl]
  have hv := h.fan x hf ((g.even Q).stroke a) (fun V hV _ => h.side g hV)
  exact h.glue (h.leaf x) hv hd (union_drop (subset_univ Q))
    ⟨x,∅,a,a,empty_subset _,(LoopSet.empty _).stroke a,fun _ _ => by rw [border_univ]⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialPrice
section
/-!
# Counting only the charged edges of a path

An auxiliary connecting tree may be large. We count the edges
of a specified set only. The cost of the discrepancy in the fan
construction is at most twice the cost of a path to the common root.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] {C D I J L : Finset E} {r b : ℕ}
def Cheap (A : Arcs E X) (F C : Finset E) (r : ℕ) (z x : X) :=
  ∃ S ⊆ F, A.Stroke S x z ∧ (S ∩ C).card ≤ r

lemma xor_inter (S T C : Finset E) :
    (toggle S T ∩ C).card ≤ (S ∩ C).card + (T ∩ C).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro e he
  obtain ⟨he,hc⟩ := mem_inter.mp he
  rcases mem_union.mp (toggle_sub he) with h|h
  · exact mem_union_left _ (mem_inter.mpr ⟨h,hc⟩)
  exact mem_union_right _ (mem_inter.mpr ⟨h,hc⟩)

lemma Cheap.linked (h : A.Cheap F C r z x) : A.Linked F x z :=
  let ⟨_,hs,ht,_⟩ := h
  ht.linked.mono hs

lemma Cheap.extend (h : A.Cheap F C r z x) (g : A.Stroke S y x)
    (hs : S ⊆ F) (hc : (S ∩ C).card ≤ b) :
    A.Cheap F C (b+r) z y := by
  obtain ⟨T,ht,hh,htc⟩ := h
  exact ⟨_,toggle_sub.trans (union_subset hs ht),g.join hh,
    (xor_inter _ _ _).trans (Nat.add_le_add hc htc)⟩

lemma EdgeForest.charged (h : A.EdgeForest F) (hS : S ⊆ F) (hs : A.Stroke S x y)
    (hc : ∀ t, A.Active F t → A.Cheap F C r z t) : (S ∩ C).card ≤ 2*r := by
  by_cases hn : x = y
  · subst y
    rw [h _ hS hs.loopSet]
    simp
  have act {a b : X} (h : A.Stroke S a b) (h' : a ≠ b) : A.Active F a := by
    obtain ⟨⟨e,d⟩,he,hx⟩ := h.ends h'
    refine ⟨e,hS he,?_⟩
    cases d
    · exact .inr hx
    exact .inl hx
  obtain ⟨S₁,h₁,h₁',h₁c⟩ := hc x (act hs hn)
  obtain ⟨S₂,h₂,h₂',h₂c⟩ := hc y (act hs.symm (Ne.symm hn))
  have he := h.unique hS (toggle_sub.trans (union_subset h₁ h₂)) hs (h₁'.join h₂'.symm)
  rw [he,two_mul]
  exact (xor_inter _ _ _).trans (Nat.add_le_add h₁c h₂c)

variable [Fintype X] [DecidableEq X] [Fintype E] {O : Finset E}

omit [DecidableEq E] in
lemma Narrow.closed (h : A.Narrow B F O U) (hs : O ⊆ F) :
    Disjoint (A.border U) O := by
  obtain ⟨x,S,_,_,ht,_,ha⟩ := h
  exact disjoint_left.mpr fun e he ho =>
    disjoint_left.mp (border_piece A O x) (ht ((ha e (hs ho)).mp he)) ho

lemma Narrow.bound [Fintype Y] (h : A.Narrow B Fᶜ O U) (hd : A.Dual B)
    (hf : B.EdgeForest F) {w : Y} (hc : ∀ t, B.Active F t → B.Cheap F C r w t)
    (hv : ∀ x, (A.border (A.piece O x) ∩ C).card ≤ b) :
    (A.border U ∩ C).card ≤ 2*r+b := by
  obtain ⟨x,S,u,v,ht,hs,ha⟩ := h
  have hh : toggle (A.border U) S ⊆ F := by
    intro e he
    by_contra hn
    exact mem_toggle.mp he (ha e (mem_compl.mpr hn))
  have hl := hf.charged hh (((hd.even U).stroke u).join hs) hc
  have hr := (card_le_card (inter_subset_inter ht (Finset.Subset.refl C))).trans (hv x)
  have he : toggle (toggle (A.border U) S) S = A.border U := by
    ext
    simp only [mem_toggle]
    tauto
  have hp := xor_inter (toggle (A.border U) S) S C
  rw [he] at hp
  exact hp.trans (Nat.add_le_add hl hr)

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialGraft
section
/-!
# Connecting the roots of one band

Adjoin a tree of earlier levels. It may touch the shallow forest
only at roots. Extending a potential by zero downstairs proves that
the union is a forest.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable {C D I J L : Finset E} {r b : ℕ}

def EndsIn (A : Arcs E X) (F : Finset E) (V : Finset X) :=
  ∀ e ∈ F, A.tail e ∈ V ∧ A.head e ∈ V

lemma EndsIn.sub (h : A.EndsIn F V) (hs : S ⊆ F) : A.EndsIn S V :=
  fun _ he => h _ (hs he)

lemma EndsIn.active (h : A.EndsIn F V) (hg : A.Active F x) : x ∈ V := by
  obtain ⟨e,he,rfl|rfl⟩ := hg
  · exact (h _ he).1
  exact (h _ he).2

variable [DecidableEq E] [DecidableEq X]

lemma Rooted.graft (h : A.Rooted U F) (hl : A.EdgeForest L)
    (hf : A.EndsIn F V) (hg : A.EndsIn L W) (hi : V ∩ W ⊆ U) : A.EdgeForest (F ∪ L) := by
  intro S hs ht
  have hh : A.Relative U (S ∩ F) := by
    intro p hp
    let q (x : X) := if x ∈ V then p x else 0
    have hz (x : X) (hx : x ∈ W) : q x = 0 := by
      by_cases hv : x ∈ V
      · simp [q,hv,hp _ (hi (mem_inter.mpr ⟨hv,hx⟩))]
      simp [q,hv]
    have he : ∑ e ∈ S, A.gradient q e = ∑ e ∈ S ∩ F, A.gradient p e := by
      rw [show S ∩ F = S.filter (· ∈ F) by ext; simp,sum_filter]
      refine sum_congr rfl fun e he => ?_
      by_cases hn : e ∈ F
      · simp [gradient,q,(hf _ hn).1,(hf _ hn).2,hn]
      obtain ⟨h₁,h₂⟩ := hg e ((mem_union.mp (hs he)).resolve_left hn)
      simp [hn,gradient,hz _ h₁,hz _ h₂]
    rw [← he]
    exact ht q
  have hz := h _ inter_subset_right hh
  refine hl _ (fun e he => ?_) ht
  rcases mem_union.mp (hs he) with h'|h'
  · have hh := mem_inter.mpr ⟨he,h'⟩
    rw [hz] at hh
    exact (notMem_empty e hh).elim
  exact h'
structure BandTree (A : Arcs E X) (F L C : Finset E) (V U W : Finset X)
    (r : ℕ) (z : X) : Prop where
  high : A.Rooted U F
  low : A.EdgeForest L
  upper : A.EndsIn F V
  lower : A.EndsIn L W
  meet : V ∩ W ⊆ U
  roots : U ⊆ W
  near : ∀ x ∈ V, A.Near F U r x
  link : ∀ x ∈ W, A.Linked L x z
  free : Disjoint L C

lemma BandTree.tree (h : A.BandTree F L C V U W r z) : A.EdgeForest (F ∪ L) :=
  h.high.graft h.low h.upper h.lower h.meet

lemma BandTree.down (h : A.BandTree F L C V U W r z) (hx : x ∈ W) :
    A.Cheap (F ∪ L) C 0 z x := by
  obtain ⟨S,hs,hh⟩ := (h.link x hx).stroke
  refine ⟨S,hs.trans subset_union_right,hh,?_⟩
  rw [disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hs h.free),card_empty]

lemma BandTree.up (h : A.BandTree F L C V U W r z) (hx : x ∈ V) :
    A.Cheap (F ∪ L) C r z x := by
  obtain ⟨y,hy,S,hs,ht,hc⟩ := h.near x hx
  have hh : (S ∩ C).card ≤ r := (card_le_card inter_subset_left).trans hc
  exact (h.down (h.roots hy)).extend ht (hs.trans subset_union_left) hh

lemma BandTree.active (h : A.BandTree F L C V U W r z) (t : X) (ht : A.Active (F ∪ L) t) :
    A.Cheap (F ∪ L) C r z t := by
  obtain ⟨e,he,hx⟩ := ht
  rcases mem_union.mp he with he|he
  · exact h.up (h.upper.active ⟨e,he,hx⟩)
  obtain ⟨S,hs,hS,hc⟩ := h.down (h.lower.active ⟨e,he,hx⟩)
  exact ⟨S,hs,hS,hc.trans (Nat.zero_le _)⟩

lemma BandTree.spans (h : A.BandTree F L C V U W r z) (hd : A.EndsIn D V) :
    A.Spans (F ∪ L) ((F ∪ L) ∪ D) := by
  intro e he
  rcases mem_union.mp he with hs|hs
  · exact Linked.edge _ hs
  exact (h.up (hd _ hs).1).linked.trans (h.up (hd _ hs).2).linked.symm

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialPanel
section
/-!
# A band of packets

Within the band the junction classes meeting the free sites are
exactly the packets. Junctions missing the free sites contribute no
charged edges. The assembly lemma therefore makes all its joins at
cost at most 2r plus the largest packet perimeter.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z Q R : Finset X} [DecidableEq E]
variable {m r : ℕ} {a : Y}
def Atom (A : Arcs E X) (J : Finset E) (U Q : Finset X) :=
  Q = ∅ ∨ A.Residue J U Q

omit [Fintype E] [DecidableEq E] in
lemma Residue.same (h : A.Residue J U Q) (g : A.Residue J U R)
    (hx : x ∈ Q) (hy : x ∈ R) : Q = R :=
  (h.eq hx).symm.trans (g.eq hy)

omit [Fintype E] [DecidableEq E] in
lemma Atom.whole (h : A.Atom J U Q) (g : A.Atom J U R) :
    R ⊆ Q ∨ Disjoint R Q := by
  rcases h with rfl|h
  · exact .inr (by simp)
  rcases g with rfl|g
  · exact .inl (empty_subset _)
  by_cases he : R = Q
  · exact .inl (by rw [he])
  exact .inr (disjoint_left.mpr fun _ hr hq => he (g.same h hr hq))

structure Panel (A : Arcs E X) (B : Arcs E Y) (J : Finset E) (U V : Finset X)
    (r : ℕ) (F H : Finset E) (a : Y) : Prop where
  sub : V ⊆ U
  isolated : A.Isolated U V
  tree : B.EdgeForest F
  part : F ⊆ H
  spans : B.Spans F H
  cheap : ∀ t, B.Active F t → B.Cheap F (A.internalEdges univ V) r a t
  packet : ∀ x ∈ V, A.Residue J U (A.piece Hᶜ x) ∧ A.piece Hᶜ x ⊆ V

lemma Panel.classify (h : A.Panel B J U V r F H a) (x : X) :
    A.Residue J U (A.piece Hᶜ x) ∧ A.piece Hᶜ x ⊆ V ∨ Disjoint (A.piece Hᶜ x) V := by
  by_cases hd : Disjoint (A.piece Hᶜ x) V
  · exact .inr hd
  obtain ⟨y,hy,hv⟩ := not_disjoint_iff.mp hd
  rw [← piece_eq hy]
  exact .inl (h.packet y hv)

lemma Panel.leaf (h : A.Panel B J U V r F H a) (x : X) :
    A.Atom J U (A.piece Hᶜ x ∩ V) := by
  rcases h.classify x with ⟨hr,hs⟩|hd
  · rw [inter_eq_left.mpr hs]
    exact .inr hr
  exact .inl (disjoint_iff_inter_eq_empty.mp hd)

lemma Panel.local_cost (h : A.Panel B J U V r F H a)
    (hm : ∀ Q, A.Residue J U Q → (A.border Q).card ≤ m) (x : X) :
    A.tax V (A.piece Hᶜ x) ≤ m := by
  rcases h.classify x with ⟨hr,_⟩|hd
  · exact (tax_le _ _ _).trans (hm _ hr)
  have hi : A.Isolated V (A.piece Hᶜ x) := fun _ ht hh =>
    iff_of_false (disjoint_right.mp hd ht) (disjoint_right.mp hd hh)
  rw [hi.zero]
  exact Nat.zero_le _

variable [Fintype Y] [Nonempty X] [Nonempty Y]

theorem Panel.assemble (h : A.Panel B J U V r F H a) (g : A.Dual B)
    (hm : ∀ Q, A.Residue J U Q → (A.border Q).card ≤ m)
    (done : Finset X → Prop)
    (leaf : ∀ Q, A.Atom J U Q → done Q)
    (split : ∀ P Q, done P → done Q → Disjoint P Q →
      A.tax U (P ∪ Q) ≤ 2*r+m → done (P ∪ Q)) :
    done V := by
  let works (W : Finset X) := done (W ∩ V)
  have he : A.Assembly B Fᶜ Hᶜ works := by
    refine ⟨g.skeleton h.tree h.part h.spans,?_,fun x => leaf _ (h.leaf x),?_⟩
    · simpa [works] using leaf ∅ (.inl rfl)
    intro P Q hp hq hd hn
    have hc : A.tax V (P ∪ Q) ≤ 2*r+m := hn.bound g h.tree h.cheap (h.local_cost hm)
    rw [← h.isolated.localize h.sub] at hc
    unfold works
    rw [union_inter_distrib_right] at hc ⊢
    exact split _ _ hp hq (Disjoint.mono inter_subset_left inter_subset_left hd) hc
  simpa [works] using he.all g

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialStrips
section
/-!
# Combining the bands

If adjacent free sites have the same label, unions of whole label
classes cost zero in the passage hierarchy.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z Q R : Finset X} [DecidableEq E]
variable {m r : ℕ} {a : Y}
variable {l : X → ℕ} {j : ℕ}
def strip (U : Finset X) (l : X → ℕ) (j : ℕ) := U.filter fun x => l x = j

omit [DecidableEq X] [Fintype X] in
lemma mem_strip : x ∈ strip U l j ↔ x ∈ U ∧ l x = j := mem_filter

omit [DecidableEq X] [Fintype X] in
lemma strip_sub (U : Finset X) (l : X → ℕ) (j : ℕ) : strip U l j ⊆ U :=
  filter_subset _ _

omit [Fintype X] in
lemma combine (A : Arcs E X) (U : Finset X) (l : X → ℕ)
    (hi : ∀ j, A.Isolated U (strip U l j))
    (done : Finset X → Prop)
    (he : done ∅) (h : ∀ j, done (strip U l j))
    (split : ∀ P Q, done P → done Q → Disjoint P Q →
      A.tax U (P ∪ Q) = 0 → done (P ∪ Q)) :
    done U := by
  let group (I : Finset ℕ) := U.filter fun x => l x ∈ I
  have hh (I : Finset ℕ) : done (group I) ∧ A.Isolated U (group I) := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [show group ∅ = ∅ by simp [group]]
      exact ⟨he,fun _ _ _ => by simp⟩
    | @insert j I hn ih =>
      have hd : Disjoint (strip U l j) (group I) := by
        refine disjoint_left.mpr fun x hx hx' => hn ?_
        rw [← (mem_strip.mp hx).2]
        exact (mem_filter.mp hx').2
      have hg := (hi j).union ih.2
      have eq : group (insert j I) = strip U l j ∪ group I := by
        ext x
        simp only [group,mem_filter,mem_strip,mem_union,mem_insert]
        tauto
      rw [eq]
      exact ⟨split _ _ (h j) ih.1 hd hg.zero,hg⟩
  have ha : group (U.image l) = U := by
    refine filter_eq_self.mpr ?_
    intro x hx
    exact mem_image_of_mem l hx
  exact ha ▸ (hh (U.image l)).1

structure Panels (A : Arcs E X) (B : Arcs E Y) (J : Finset E) (U : Finset X)
    (l : X → ℕ) (r m : ℕ) : Prop where
  small : ∀ Q, A.Residue J U Q → (A.border Q).card ≤ m
  bands : ∀ j, ∃ F H a, A.Panel B J U (strip U l j) r F H a

theorem Panels.assemble [Fintype Y] [Nonempty X] [Nonempty Y]
    (h : A.Panels B J U l r m) (g : A.Dual B)
    (done : Finset X → Prop)
    (leaf : ∀ Q, A.Atom J U Q → done Q)
    (split : ∀ P Q, done P → done Q → Disjoint P Q →
      A.tax U (P ∪ Q) ≤ 2*r+m → done (P ∪ Q)) :
    done U := by
  refine combine A U l ?_ done (leaf _ (.inl rfl)) ?_
    (fun P Q hp hq hd ht => split P Q hp hq hd (by rw [ht]; exact Nat.zero_le _))
  · intro j
    obtain ⟨_,_,_,hp⟩ := h.bands j
    exact hp.isolated
  intro j
  obtain ⟨_,_,_,hp⟩ := h.bands j
  exact hp.assemble g h.small done leaf split

end Planar.Tree.Radial.Arcs
end

-- Planar.PacketPanels
section
/-!
# From a family of bands to the packet passage theorem

The induced order is half the cardinality of an ordinary medial cut.
At the joins we pay just the edges whose two ends are both free.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

open Radial

variable {E D : Type*} [Fintype E] [DecidableEq E] {L : Arcs E α} {N : Arcs E D}
    {J : Finset E} {r m : ℕ} {l : α → ℕ}

omit [Fintype α] in
theorem Whole.union (h : Whole atom X) (g : Whole atom Y) : Whole atom (X ∪ Y) := by
  intro Q hQ
  rcases h Q hQ with h₁|h₁
  · exact .inl (h₁.trans subset_union_left)
  rcases g Q hQ with h₂|h₂
  · exact .inl (h₂.trans subset_union_right)
  exact .inr (Finset.disjoint_union_right.mpr ⟨h₁,h₂⟩)

theorem thin_of_tax (hc : ∀ X, (L.border X).card = 2*M.order X)
    (ht : L.tax T S ≤ b) : Thin M b T S := by
  have hh := L.tax_eq T S
  simp only [hc] at hh
  unfold Thin
  omega

variable [Fintype D] [Nonempty α] [Nonempty D]

theorem of_panels (h : L.Panels N J T l r m) (g : L.Dual N)
    (hc : ∀ X, (L.border X).card = 2*M.order X)
    (hb : 2*r+m ≤ b) :
    Hierarchy M (L.Atom J T) b T T := by
  refine h.assemble g (Hierarchy M (L.Atom J T) b T) ?_ ?_
  · intro Q hQ
    refine .leaf hQ ⟨thin_of_tax hc ((L.tax_le T Q).trans ?_),fun _ => hQ.whole⟩
    rcases hQ with rfl|hQ
    · rw [L.border_empty,card_empty]
      exact Nat.zero_le _
    exact (h.small _ hQ).trans (by omega)
  intro P Q hp hq hd ht
  exact .join hp hq hd ⟨thin_of_tax hc (ht.trans hb),hp.good.whole.union hq.good.whole⟩

theorem region_of_panels (h : L.Panels N J T l r m) (g : L.Dual N)
    (hc : ∀ X, (L.border X).card = 2*M.order X)
    (hb : 2*r+m ≤ b) (hpos : 0 < b) (hw : 300*b ≤ K) (hs : W.card ≤ K+1)
    (hm : ∀ Q, L.Residue J T Q → 2 * R.mass W Q ≤ W.card) :
    Region M R K W T (L.Atom J T) b := by
  refine ⟨of_panels h g hc hb,hpos,hw,hs,?_⟩
  intro Q hQ
  rcases hQ with rfl|hQ
  · have hh := hc ∅
    rw [L.border_empty,card_empty] at hh
    exact ⟨empty_subset _,by omega,by simp⟩
  have hh := h.small Q hQ
  rw [hc] at hh
  exact ⟨hQ.sub,by omega,hm Q hQ⟩

end Planar.Tree.Medial.Packet
end

-- Planar.RadialDist
section
/-!
# Bounded distances

The parity formulation of a path is equivalent to the usual
one-step recurrence. Lengths are bounded by the number of edge
indices, with equality allowed.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] {n m r h : ℕ} {k d : X → ℕ}
def Close (A : Arcs E X) (F : Finset E) (r : ℕ) (x y : X) :=
  ∃ S ⊆ F, A.Stroke S x y ∧ S.card ≤ r

omit [DecidableEq E] in
lemma Close.refl (A : Arcs E X) (F : Finset E) (r : ℕ) (x : X) : A.Close F r x x :=
  ⟨∅,empty_subset _,(LoopSet.empty _).stroke _,by simp⟩

omit [DecidableEq E] in
lemma Close.symm (h : A.Close F r x y) : A.Close F r y x :=
  let ⟨_,hs,ht,hc⟩ := h
  ⟨_,hs,ht.symm,hc⟩

omit [DecidableEq E] in
lemma Close.mono (h : A.Close F r x y) (hf : F ⊆ H) (hr : r ≤ n) : A.Close H n x y :=
  let ⟨_,hs,ht,hc⟩ := h
  ⟨_,hs.trans hf,ht,hc.trans hr⟩

omit [DecidableEq E] in
lemma Close.inc (h : A.Close F r x y) (hr : r ≤ n) : A.Close F n x y :=
  h.mono (Finset.Subset.refl _) hr

omit [DecidableEq E] in
lemma Close.zero (h : A.Close F 0 x y) : x = y := by
  obtain ⟨S,_,hh,hz⟩ := h
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)] at hh
  exact hh.empty_eq

omit [DecidableEq E] in
lemma Step.symm (h : A.Step e x y) : A.Step e y x := Or.symm h

omit [DecidableEq E] in
lemma Step.close (h : A.Step e x y) (he : e ∈ F) : A.Close F 1 x y :=
  ⟨_,singleton_subset_iff.mpr he,h.stroke,(card_singleton _).le⟩

lemma Close.join (h : A.Close F n x y) (g : A.Close F m y z) : A.Close F (n+m) x z := by
  obtain ⟨S,hs,hh,hc⟩ := h
  obtain ⟨T,ht,hg,hd⟩ := g
  exact ⟨_,toggle_sub.trans (union_subset hs ht),hh.join hg,
    (xor_cost S T).trans (Nat.add_le_add hc hd)⟩

lemma Close.step (h : A.Close F r x y) (hne : x ≠ y) :
    ∃ e ∈ F, ∃ z, A.Step e x z ∧ ∃ n < r, A.Close F n z y := by
  obtain ⟨S,hs,hh,hc⟩ := h
  obtain ⟨d,hd,hx⟩ := hh.ends hne
  subst x
  have he : A.Step d.1 (A.src d) (A.tgt d) := by
    rcases d with ⟨e,_|_⟩
    · exact .inr ⟨rfl,rfl⟩
    exact .inl ⟨rfl,rfl⟩
  refine ⟨_,hs hd,_,he,(S.erase d.1).card,?_,_,(erase_subset _ _).trans hs,hh.peel hd,le_rfl⟩
  exact lt_of_lt_of_le (card_lt_card (erase_ssubset hd)) hc

omit [DecidableEq E] in
lemma near_iff_close : A.Near F U r x ↔ ∃ y ∈ U, A.Close F r x y := Iff.rfl

omit [DecidableEq E] in
lemma Near.inc (h : A.Near F U r x) (hr : r ≤ n) : A.Near F U n x :=
  let ⟨y,hy,hh⟩ := near_iff_close.mp h
  near_iff_close.mpr ⟨y,hy,hh.inc hr⟩

omit [DecidableEq E] in
lemma Near.sub (h : A.Near F U r x) (hu : U ⊆ V) : A.Near F V r x :=
  let ⟨y,hy,hh⟩ := near_iff_close.mp h
  near_iff_close.mpr ⟨y,hu hy,hh⟩

omit [DecidableEq E] in
lemma Near.self (A : Arcs E X) (F : Finset E) (r : ℕ) (hx : x ∈ U) :
    A.Near F U r x := near_iff_close.mpr ⟨x,hx,Close.refl _ _ _ _⟩

lemma Close.near (h : A.Close F n x y) (g : A.Near F U m y) : A.Near F U (n+m) x := by
  obtain ⟨z,hz,hh⟩ := near_iff_close.mp g
  exact near_iff_close.mpr ⟨z,hz,h.join hh⟩

lemma Near.step (h : A.Near F U r x) (hn : x ∉ U) :
    ∃ e ∈ F, ∃ y, A.Step e x y ∧ ∃ n < r, A.Near F U n y := by
  obtain ⟨y,hy,hh⟩ := near_iff_close.mp h
  obtain ⟨e,he,z,hz,n,hn',hg⟩ := hh.step (fun hx => hn (hx.symm ▸ hy))
  exact ⟨e,he,z,hz,n,hn',near_iff_close.mpr ⟨_,hy,hg⟩⟩

end Planar.Tree.Radial.Arcs
end
