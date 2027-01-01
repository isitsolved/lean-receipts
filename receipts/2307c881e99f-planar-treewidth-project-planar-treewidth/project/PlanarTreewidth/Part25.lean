import PlanarTreewidth.Part24

/-!
# Plane instances and centroids
-/

set_option linter.unusedSectionVars false

-- Planar.EmbedOrder
section
/-!
# Recovering a plane rotation from the graph alone

First compute the truth table of cyclic comparisons by ordinary
reachability. This determines all successors at every vertex. The
original drawing occurs only in a proof of the promise.
-/

namespace Planar.Stack.Embedding
open scoped Classical
open Drawing Rotation Rotation.Turn Finset OMA.S_b2_tcs_0771 Equiv

variable {X : Type} {x : X → Word} {n : X → ℕ}

theorem order_table (G : ∀ i, SimpleGraph (Fin (n i)))
    (hg : Can x (fun i => encode (G i))) (hn : ∀ i, 4 ≤ n i)
    (h : ∀ i, Resilient (G i)) (hp : ∀ i, Gridded (G i)) :
    ∃ σ : ∀ i, Perm (G i).Dart, (∀ i, Plane (σ i)) ∧
      Can x (fun i => (domain (Can.graphParts G hg).fst).table i (Pos (σ i))) := by
  have hc (i : X) : 4 ≤ Fintype.card (Fin (n i)) := by rw [Fintype.card_fin]; exact hn i
  have hr (i : X) := rich (h i) (hc i)
  obtain ⟨u,hu,hu'⟩ := pick_turn G hg hr hn
  obtain ⟨f,hf,hf'⟩ := compute_transfer G hg h hp hr hu' hu
  have he (i : X) : ∃ π : Perm (G i).Dart, Plane π ∧ Pos π (u i) := by
    obtain ⟨π,hπ⟩ := (hp i).plane
    exact orient hπ (hu i)
  choose σ hσ ho using he
  refine ⟨σ,hσ,?_⟩
  apply (compute_closure G hg hu' (f := f) hf').congr
  intro i
  have hh : Related (G i) (f i) (u i) = Pos (σ i) := by
    funext y
    exact propext ((hf i _ (hσ i)).reachable_iff (hσ i) (hr i)
      (connected (h i) (hc i)) (ho i) y)
  rw [hh]

theorem order_test (G : ∀ i, SimpleGraph (Fin (n i)))
    (hg : Can x (fun i => encode (G i))) (hn : ∀ i, 4 ≤ n i)
    (h : ∀ i, Resilient (G i)) (hp : ∀ i, Gridded (G i)) :
    ∃ σ : ∀ i, Perm (G i).Dart, (∀ i, Plane (σ i)) ∧
      Decides (turnWord x n) (fun u => Pos (σ u.1) u.2) := by
  obtain ⟨σ,hσ,ht⟩ := order_table G hg hn h hp
  let d := domain (Can.graphParts G hg).fst
  exact ⟨σ,hσ,d.lookup (arg := fun u : TurnCtx n => u.1) (p := fun u => Pos (σ u.1))
    (a := Sigma.snd) (d.lift ht) d.var⟩

theorem next_test (G : ∀ i, SimpleGraph (Fin (n i))) (σ : ∀ i, Perm (G i).Dart)
    (hg : Can x (fun i => encode (G i))) (hσ : ∀ i, Plane (σ i)) (hr : ∀ i, Rich (G i))
    (ht : Decides (turnWord x n) (fun u => Pos (σ u.1) u.2))
    {v a p : ∀ i, Fin (n i)}
    (hv : Can x (fun i => vertexCode (v i))) (ha : Can x (fun i => vertexCode (a i)))
    (hb : Can x (fun i => vertexCode (p i))) :
    Decides x (fun i => Next (σ i) (v i) (a i) (p i)) := by
  have hn := (Can.graphParts G hg).fst
  let d := Domain.fin hn
  let j (e : VertexCtx n) : TurnCtx n := ⟨e.1,v e.1,a e.1,p e.1,e.2⟩
  have hu : Can d.bind (fun e => turnCode (j e).2) :=
    (d.lift hv).pair ((d.lift ha).pair ((d.lift hb).pair d.var))
  have hs := (ht.reindex j).after (d.outer.pair hu)
  have he := test_valid (n := fun e : VertexCtx n => n e.1) (fun e => G e.1)
    (d.lift hg) (u := fun e => (j e).2) hu
  have hall := d.all (fun i q => Valid (G i) (v i,a i,p i,q) → Pos (σ i) (v i,a i,p i,q))
    (he.imp hs)
  exact ((Can.adj G hg hv ha).and ((Can.adj G hg hv hb).and
    ((ha.eqV hb).neg.and hall))).congr (fun i => (next_iff (hσ i) (hr i)).symm)

end Planar.Stack.Embedding
end

-- Planar.ComputeEmbedding
section
/-!
# A uniform embedding algorithm on the triconnected pieces

The output record is the list of triples (v, a, p) in lexicographic
order for which the dart from v to p follows the dart from v to a.
The input to the machine consists of the graph bits only.
-/

namespace Planar.Stack.Embedding
open scoped Classical
open Drawing Rotation Rotation.Turn Finset OMA.S_b2_tcs_0771 Equiv

def tripleCode {m : ℕ} (u : Fin m × Fin m × Fin m) :=
  pair (vertexCode u.1) (edgeCode u.2)

noncomputable def rotationCode {m : ℕ} {G : SimpleGraph (Fin m)} (σ : Perm G.Dart) : Word :=
  let l := List.finRange m
  pack tripleCode ((l ×ˢ (l ×ˢ l)).filter fun u => decide (Next σ u.1 u.2.1 u.2.2))

variable {X : Type} {x : X → Word} {n : X → ℕ}

theorem compute (G : ∀ i, SimpleGraph (Fin (n i)))
    (hg : Can x (fun i => encode (G i))) (hn : ∀ i, 4 ≤ n i)
    (h : ∀ i, Resilient (G i)) (hp : ∀ i, Gridded (G i)) :
    ∃ σ : ∀ i, Perm (G i).Dart, (∀ i, Plane (σ i)) ∧ Can x (fun i => rotationCode (σ i)) := by
  obtain ⟨σ,hσ,ht⟩ := order_test G hg hn h hp
  have hr (i : X) := rich (h i) (by rw [Fintype.card_fin]; exact hn i)
  let d := Domain.fin (Can.graphParts G hg).fst
  let e := d.product (d.product d)
  let C := Σ i, Fin (n i) × Fin (n i) × Fin (n i)
  let m := fun a : C => n a.1
  let H := fun a : C => G a.1
  let π := fun a : C => σ a.1
  have hc : Can e.bind (fun a => tripleCode a.2) := e.var
  have hs : Decides (turnWord e.bind m) (fun u => Pos (π u.1) u.2) := by
    let j (u : TurnCtx m) : TurnCtx n := ⟨u.1.1,u.2⟩
    let d' := domain (n := m) (e.lift (Can.graphParts G hg).fst)
    exact (ht.reindex j).after ((d'.lift e.outer).pair d'.var)
  have he := next_test (n := m) H π (e.lift hg) (fun a => hσ a.1) (fun a => hr a.1) hs
    (v := fun a => a.2.1) (a := fun a => a.2.2.1) (p := fun a => a.2.2.2)
    hc.fst hc.snd.fst hc.snd.snd
  exact ⟨σ,hσ,e.collect (fun i a => Next (σ i) a.1 a.2.1 a.2.2) he⟩

theorem next_of_code {G : ∀ i, SimpleGraph (Fin (n i))} (σ : ∀ i, Perm (G i).Dart)
    (hn : Can x (fun i => unary (n i))) (h : Can x (fun i => rotationCode (σ i)))
    {v a p : ∀ i, Fin (n i)}
    (hv : Can x (fun i => vertexCode (v i))) (ha : Can x (fun i => vertexCode (a i)))
    (hp : Can x (fun i => vertexCode (p i))) :
    Decides x (fun i => Next (σ i) (v i) (a i) (p i)) := by
  let d := Domain.fin hn
  let e := d.product (d.product d)
  exact e.lookup (arg := id) (p := fun i a => Next (σ i) a.1 a.2.1 a.2.2)
    (a := fun i => (v i,a i,p i)) h (hv.pair (ha.pair hp))

theorem from_drawing (G : ∀ i, SimpleGraph (Fin (n i))) (hn : ∀ i, 4 ≤ n i)
    (h : ∀ i, Resilient (G i)) (hp : ∀ i, IsPlanar (G i)) :
    ∃ σ : ∀ i, Perm (G i).Dart, (∀ i, Plane (σ i)) ∧
      Can (fun i => encode (G i)) (fun i => rotationCode (σ i)) :=
  compute G (Can.refl _) hn h (fun i => gridded_of_drawing (hp i))

end Planar.Stack.Embedding
end

-- Planar.PlaneDomains
section
/-!
# Listing the two kinds of labels supplied by the input

An unoriented site has its smaller endpoint first. The list of
darts contains both orientations, with no arbitrary numbering.
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}

namespace PlaneAccess
open Sweep.Medial
open scoped Classical

def pairs (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i))) :=
  let v := Domain.fin (Can.order G hg)
  v.product v

theorem endpoints (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i))) :
    Decides (pairs G hg).bind (fun j => (G j.1).Adj j.2.1 j.2.2) := by
  let d := pairs G hg
  have hc : Can d.bind (fun j => pair (vertexCode j.2.1) (vertexCode j.2.2)) := d.var
  exact Can.adj (fun j : Σ i, Fin (n i) × Fin (n i) => G j.1) (d.lift hg) hc.fst hc.snd

theorem increasing (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i))) :
    Decides (pairs G hg).bind (fun j => j.2.1 < j.2.2) := by
  let d := pairs G hg
  have hc : Can d.bind (fun j => pair (unary j.2.1.val) (unary j.2.2.val)) := d.var
  exact hc.fst.testLt hc.snd

noncomputable def darts (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i))) :
    Domain x (fun i => (G i).Dart) :=
  (pairs G hg).ofInjection (fun _ a => a.toProd) (fun _ _ _ => SimpleGraph.Dart.ext _ _)
    ((endpoints hg).congr (by
      intro j
      constructor
      · exact fun h => ⟨⟨j.2,h⟩,rfl⟩
      rintro ⟨a,ha⟩
      rw [← ha]
      exact a.adj))

noncomputable def sites (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i))) :
    Domain x (fun i => Edge (G i)) :=
  (pairs G hg).ofInjection (fun _ a => a.val) (fun _ => Subtype.val_injective)
    (((increasing hg).and (endpoints hg)).congr (by
      intro j
      constructor
      · exact fun h => ⟨⟨j.2,h⟩,rfl⟩
      rintro ⟨a,ha⟩
      rw [← ha]
      exact a.property))

def dartCode {m : ℕ} {H : SimpleGraph (Fin m)} (d : H.Dart) := edgeCode d.toProd
def siteCode {m : ℕ} {H : SimpleGraph (Fin m)} (e : Edge H) := edgeCode e.val

theorem reverse (ha : Can x (fun i => dartCode (a i))) :
    Can x (fun i => dartCode (a i).symm) := by
  change Can x (fun i => pair (vertexCode (a i).toProd.1) (vertexCode (a i).toProd.2)) at ha
  exact ha.snd.pair ha.fst

theorem site_of (ha : Can x (fun i => dartCode (a i))) :
    Can x (fun i => siteCode (site (a i))) := by
  have hb := reverse ha
  have hc : Can x (fun i => pair (unary (a i).toProd.1.val) (unary (a i).toProd.2.val)) := ha
  apply ((hc.fst.testLt hc.snd).ite ha hb).congr
  intro i
  unfold site
  split <;> first | rfl | split <;> first | rfl | contradiction

end PlaneAccess
end Planar.Stack
end

-- Planar.PlaneNext
section
/-!
# Following the rotation from the encoded table of triples
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}
namespace PlaneAccess
open Rotation Sweep.Medial
open scoped Classical
variable (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i)))
    [∀ i, Fintype (G i).Dart]
    (hσ : ∀ i, Plane (σ i)) (hs : Can x (fun i => Embedding.rotationCode (σ i)))

include hg hσ hs in
theorem turn (ha : Can x (fun i => dartCode (a i))) :
    Can x (fun i => dartCode (σ i (a i))) := by
  have hn := Can.order G hg
  let d := Domain.fin hn
  change Can x (fun i => pair (vertexCode (a i).toProd.1) (vertexCode (a i).toProd.2)) at ha
  have ht := Embedding.next_of_code (n := fun j : VertexCtx n => n j.1)
    (fun j => σ j.1) (d.lift hn) (d.lift hs)
    (v := fun j => (a j.1).toProd.1) (a := fun j => (a j.1).toProd.2) (p := Sigma.snd)
    (d.lift ha.fst) (d.lift ha.snd) d.var
  obtain ⟨p,hp,hc⟩ := d.pick (fun i => Turn.Next (σ i) (a i).toProd.1 (a i).toProd.2)
    ht (fun i => Turn.next_exists (hσ i) (a i).adj)
  apply (ha.fst.pair hc).congr
  intro i
  obtain ⟨h₁,h₂,he⟩ := hp i
  change σ i (a i) = _ at he
  rw [he]
  rfl

include hσ hs in
theorem rotation : Uniform x (darts G hg).code (fun i a => dartCode (σ i a)) := by
  apply Uniform.of_call
  intro Y y arg u hx hv
  exact turn (G := fun j => G (arg j)) (a := u) (σ := fun j => σ (arg j))
    (hx.trans (hg.reindex arg)) (fun j => hσ (arg j)) (hx.trans (hs.reindex arg)) hv

include hσ hs in
theorem ordinary_arcs : ArcAccess (darts G hg) (sites G hg) (fun i => ordinary (σ i)) := by
  have ht := rotation hg hσ hs
  constructor
  · exact site_of (G := fun j : Σ i, (G i).Dart => G j.1) (a := Sigma.snd) (darts G hg).var
  exact site_of (G := fun j : Σ i, (G i).Dart => G j.1) (a := fun j : Σ i, (G i).Dart => σ j.1 j.2) ht

include hσ hs in
theorem face : Uniform x (darts G hg).code (fun i a => dartCode (faceStep (σ i) a)) := by
  let d := darts G hg
  have hu := PlaneAccess.reverse (G := fun j : Σ i, (G i).Dart => G j.1) (a := Sigma.snd) d.var
  have ha := (rotation hg hσ hs).call Sigma.fst
    (fun j : Σ i, (G i).Dart => SimpleGraph.Dart.symm j.2) d.outer hu
  exact ha

end PlaneAccess
end Planar.Stack
end

-- Planar.PlaneRadial
section
/-!
# Access to the endpoints of every radial edge
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}
namespace PlaneAccess
open Rotation Sweep.Medial
open scoped Classical
variable (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i)))
    [∀ i, Fintype (G i).Dart]
    (hσ : ∀ i, Plane (σ i)) (hs : Can x (fun i => Embedding.rotationCode (σ i)))

noncomputable def vertices (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i)))
    (hσ : ∀ i, Plane (σ i)) (hs : Can x (fun i => Embedding.rotationCode (σ i))) :
    Domain x (fun i => Vertex (σ i)) :=
  (Domain.fin (Can.order G hg)).sum
    (labels (darts G hg) (fun i => faceStep (σ i)) (face hg hσ hs))

theorem radial_arcs : ArcAccess (darts G hg) (vertices hg hσ hs) (fun i => radial (σ i)) := by
  let d := darts G hg
  have hc : Can d.bind (fun j => pair (vertexCode j.2.toProd.1) (vertexCode j.2.toProd.2)) := d.var
  have hu := PlaneAccess.reverse (G := fun j : Σ i, (G i).Dart => G j.1) (a := Sigma.snd) d.var
  have hd := group_uniform (ρ := fun i => faceStep (σ i)) d (face hg hσ hs)
  have he := hd.call Sigma.fst (fun j : Σ i, (G i).Dart => SimpleGraph.Dart.symm j.2) d.outer hu
  exact ⟨hc.fst.cons true,he.cons false⟩

end PlaneAccess
end Planar.Stack
end

-- Planar.PlaneIncidence
section
/-!
# Effective incidence and a fixed representative for every vertex
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}

open scoped Classical
namespace PlaneAccess

variable (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i)))
    (hn : ∀ i w, ∃ z, (G i).Adj w z)

theorem star (hv : Can x (fun i => vertexCode (v i))) :
    Can x (fun i => (sites G hg).subsetCode i ((Incidence.ofEdges (G i) (hn i)).star (v i))) := by
  let d := sites G hg
  have hc : Can d.bind (fun j => pair (vertexCode j.2.val.1) (vertexCode j.2.val.2)) := d.var
  have ha := (d.lift hv).eqV hc.fst
  have hb := (d.lift hv).eqV hc.snd
  exact d.collectSet _ ((ha.or hb).congr (by intro j; simp [Incidence.ofEdges]))

noncomputable def incidence (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i)))
    (hk : Can x (fun i => unary (K i)))
    (hw : Can x (fun i => setCode (W i))) :
    IncidenceAccess x (fun i => Incidence.ofEdges (G i) (hn i)) K W where
  sites := sites G hg
  graph := hg
  capacity := hk
  candidate := hw
  star := by
    apply Uniform.of_call
    intro Y y arg u hx hv
    exact star (G := fun j => G (arg j)) (v := u)
      (hx.trans (hg.reindex arg)) (fun j => hn (arg j)) hv

end PlaneAccess

namespace IncidenceAccess
variable {V : X → Type} {I : ∀ i, Incidence (G i) (V i)} (c : IncidenceAccess x I K W)

theorem choose_representatives :
    ∃ R : ∀ i, (I i).Representatives,
      Uniform x (fun i => @vertexCode (n i)) (fun i v => c.sites.code i ((R i).site v)) := by
  suffices ∃ f : ∀ i, Fin (n i) → V i,
      Uniform x (fun i => @vertexCode (n i)) (fun i v => c.sites.code i (f i v)) ∧
        ∀ i v, f i v ∈ (I i).star v by
    obtain ⟨f,hf,ho⟩ := this
    exact ⟨fun i => ⟨f i,ho i⟩,hf⟩
  apply Uniform.build
  intro Y y arg v hx hv
  let d := c.sites.pull arg hx
  have hh := c.star.call arg v hx hv
  obtain ⟨f,ho,hf⟩ := d.pick (fun j w => w ∈ (I (arg j)).star (v j))
    (d.has (S := fun j => (I (arg j)).star (v j)) hh)
    (fun j => (I (arg j)).nonempty (v j))
  exact ⟨f,hf,ho⟩

end IncidenceAccess
end Planar.Stack
end

-- Planar.PlaneEdges
section
/-!
# Listing the medial multigraph with its multiplicities

The order of darts in the machine domain may differ from the order
chosen by the abstract finite type. Only their multiplicities matter.
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}

namespace PlaneAccess
open Rotation Sweep.Medial

theorem cut_perm {V : Type} [DecidableEq V] {es fs : Demand.Edges V}
    (h : es.Perm fs) (U : Finset V) : Sweep.cutSize es U = Sweep.cutSize fs U := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [Sweep.cutSize_cons,ih]
  | swap a b l => simp only [Sweep.cutSize_cons,add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem real_perm {V Z : Type} [Fintype V] [Fintype Z] [DecidableEq V]
    {H : SimpleGraph Z} {I : Incidence H V} {M : Medial I} {es fs : Demand.Edges V}
    (r : M.Realizes es) (h : fs.Perm es) : M.Realizes fs := by
  refine ⟨?_,fun U => (cut_perm h U).trans (r.size U)⟩
  intro u v
  exact (r.edges u v).trans (or_congr h.mem_iff.symm h.mem_iff.symm)

theorem rows_perm {E : X → Type} [∀ i, Fintype (E i)] (e : Domain x E) (i : X) :
    (e.rows i).Perm Finset.univ.toList := by
  apply (List.perm_ext_iff_of_nodup (e.nodup i) (Finset.nodup_toList _)).mpr
  intro a
  simp [e.covers]

theorem edge_list {E V : X → Type} {e : Domain x E} {v : Domain x V}
    {A : ∀ i, Arcs (E i) (V i)} (g : ArcAccess e v A) :
    Can x (fun i => pack (Cut.Hyper.edgeCode v i)
      ((e.rows i).map fun a => ((A i).tail a,(A i).head a))) := by
  have ha : Uniform x e.code (fun i a => pair (v.code i ((A i).tail a))
      (v.code i ((A i).head a))) := Can.pair g.tail g.head
  exact ha.map (b := Cut.Hyper.edgeCode v) (f := fun i a => ((A i).tail a,(A i).head a)) e.listed

end PlaneAccess
end Planar.Stack
end

-- Planar.PinEnum
section
/-!
# Enumerating every bounded tuple of samples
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

theorem Domain.shortNonempty (v : Domain x V) (k : ℕ) :
    ∃ L : ∀ i, List (List (V i)), Can x (fun i => pack (pack (v.code i)) (L i)) ∧
      ∀ i l, l ∈ L i ↔ l ≠ [] ∧ l.length ≤ k := by
  obtain ⟨L,hL,hk⟩ := v.shortLists k
  let c := fun i => pack (v.code i)
  have hu : Can (entryWord x c L) (fun u => pack (v.code u.arg) u.val) := Can.item x c L
  have ht := Can.testLt (a := fun _ => 0) (Can.const _ _) hu.listLength
  refine ⟨fun i => (L i).filter (fun l => decide (0 < l.length)),
    hL.filterList _ ht.decide,?_⟩
  intro i l
  simp [hk,List.length_pos_iff,and_comm]

def packTrial {E V D : Type} (a : E × ℕ × Finset E × Finset D × List V) : Trial E V D :=
  ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩

theorem mem_packed {E V D : Type} {L : List (E × ℕ × Finset E × Finset D × List V)}
    {t : Trial E V D} :
    t ∈ L.map packTrial ↔ (t.start,t.shift,t.cross,t.roots,t.marks) ∈ L := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a,b,c,d,e⟩,h,rfl⟩
    exact h
  exact fun h => ⟨_,h,rfl⟩

variable [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (D i)]

theorem trial_list (e : Domain x E) (v : Domain x V) (d : Domain x D)
    (hh : Can x (fun i => unary (h i))) (c : ℕ) :
    ∃ L : ∀ i, List (Trial (E i) (V i) (D i)),
      Can x (fun i => pack (trialCode e v d i) (L i)) ∧
        ∀ i t, t ∈ L i ↔ t.Bounded (h i) c := by
  obtain ⟨S,hS,hs⟩ := e.shortSets c
  obtain ⟨R,hR,hr⟩ := d.shortSets (3*c+1)
  obtain ⟨M,hM,hm⟩ := v.shortNonempty (guessBound (3*c+1) c)
  let A := fun i => e.rows i ×ˢ (List.range (h i) ×ˢ (S i ×ˢ (R i ×ˢ M i)))
  let f := fun i => prodCode (e.code i) (prodCode unary (prodCode (e.subsetCode i)
    (prodCode (d.subsetCode i) (pack (v.code i)))))
  have hp := e.listed.product (hh.range.product (hS.product (hR.product hM)))
  refine ⟨fun i => (A i).map packTrial,?_,?_⟩
  · exact hp.mapList (trialCode e v d) (fun _ => packTrial) (Can.item x f A)
  intro i t
  rw [mem_packed]
  simp only [A,List.mem_product,e.covers,true_and,List.mem_range,hs,hr,hm]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.shift,h.cross,h.roots,h.nonempty,h.marks⟩⟩

theorem all_trials (e : Domain x E) (v : Domain x V) (d : Domain x D)
    (hh : Can x (fun i => unary (h i))) :
    ∃ L : ∀ i, List (Trial (E i) (V i) (D i)),
      Can x (fun i => pack (trialCode e v d i) (L i)) ∧
        ∀ i, Tree.Medial.Packet.Complete (L i) (h i) :=
  trial_list e v d hh Tree.Medial.Packet.samples
end Planar.Stack
end

-- Planar.PinBand
section
/-!
# Computing the retained radial graph and the shallow forest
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
variable [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]

theorem Can.natSame {m : X → ℕ} (a : Can x (fun i => unary (n i)))
    (b : Can x (fun i => unary (m i))) : Decides x (fun i => n i = m i) :=
  ((a.testLe b).and (b.testLe a)).congr (by intro i; exact le_antisymm_iff.symm)

namespace TrialRun

omit [∀ i, DecidableEq (D i)] [∀ i, Fintype (D i)] in
theorem edges (g : TrialRun e v d t B h) :
    Can x (fun i => e.subsetCode i ((t i).edges (B i) (h i))) := by
  let f := g.pull Sigma.fst e.outer
  have ht := f.band (u := fun j : Σ i, E i => (B j.1).tail j.2)
    (g.radial.tail.call Sigma.fst Sigma.snd e.outer e.var)
  have hh := f.band (u := fun j : Σ i, E i => (B j.1).head j.2)
    (g.radial.head.call Sigma.fst Sigma.snd e.outer e.var)
  exact e.collectSet _ ((ht.natSame hh).congr (fun _ => mem_flat.symm))

omit [∀ i, DecidableEq (D i)] in
theorem nodes (g : TrialRun e v d t B h) :
    Can x (fun i => d.subsetCode i ((t i).nodes (B i) (h i))) :=
  g.radial.wave g.edges g.data.roots (g.height.scale 3)

theorem retained (g : TrialRun e v d t B h) :
    Can x (fun i => e.subsetCode i ((t i).retained (B i) (h i))) :=
  e.union g.data.cross (g.radial.internal_code g.edges g.nodes)

theorem forest (g : TrialRun e v d t B h) (a : ParentAccess e d p) :
    Can x (fun i => e.subsetCode i ((t i).forest (B i) (p i) (h i))) :=
  a.forest g.edges g.data.roots g.nodes

theorem admissible (g : TrialRun e v d t B h) :
    Decides x (fun i => (B i).Admissible ((t i).dist (B i)) (h i) (t i).shift
      (t i).roots (t i).cross (3*h i)) := by
  let f := g.pull Sigma.fst d.outer
  have hd := f.dist (u := Sigma.snd) d.var
  have hb := f.band (u := Sigma.snd) d.var
  have eq := hd.natSame ((hb.unary_mul f.height).unary_sub f.data.shift)
  have hg := d.all (fun i a => a ∈ (t i).roots → (t i).dist (B i) a =
    floorLevel (h i) (t i).shift ((t i).band (B i) (h i) a)) ((d.has g.data.roots).imp eq)
  exact hg.and ((g.radial.ends_in g.data.cross g.nodes).and (g.radial.clumped g.retained))

end TrialRun
end Planar.Stack
end

-- Planar.PinLists
section
/-!
# Extracting the pin list and its complementary mask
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
variable [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

namespace TrialRun
theorem pins (g : TrialRun e v d t B h) (o : ArcAccess e v A) :
    Can x (fun i => pack (v.subsetCode i) ((t i).pins (B i) (A i) (h i))) := by
  have hc := e.compl g.retained
  refine Uniform.map (f := fun i => (A i).piece ((t i).retained (B i) (h i))ᶜ)
    (b := v.subsetCode) ?_ g.data.marks
  apply Uniform.of_call
  intro Y y arg u hx hv
  exact (o.pull arg hx).piece_code (F := fun j => ((t (arg j)).retained (B (arg j)) (h (arg j)))ᶜ)
    (a := u) (hx.trans (hc.reindex arg)) hv

theorem free (g : TrialRun e v d t B h) (o : ArcAccess e v A) :
    Can x (fun i => v.subsetCode i ((t i).free (B i) (A i) (h i))) := by
  apply (v.compl (v.joinMasks (g.pins o))).congr
  intro i
  rw [← Tree.Medial.Packet.free_eq]
  rfl

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem aligned (g : TrialRun e v d t B h) (o : ArcAccess e v A)
    (hu : Can x (fun i => v.subsetCode i (U i))) :
    Decides x (fun i => (A i).Aligned (B i) ((t i).band (B i) (h i))
      ((t i).retained (B i) (h i)) (U i)) := by
  obtain ⟨hl,hr⟩ := o.ends_test hu
  have ha := (e.has g.edges).congr (fun _ => mem_flat)
  exact e.all _ ((e.has g.retained).imp ((hl.or hr).imp ha))

end TrialRun
end Planar.Stack
end

-- Planar.PinResidue
section
/-!
# Testing perimeter and representative mass on all packets
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
    {a b : ∀ i, V i} {s : ∀ i, E i}

variable {G : X → Type} {z : Domain x G} {r : ∀ i, G i → V i} {W : ∀ i, Finset (G i)}

theorem Domain.inverseMask (z : Domain x G) (v : Domain x V)
    (hr : Uniform x z.code (fun i w => v.code i (r i w)))
    (hw : Can x (fun i => z.subsetCode i (W i))) (hu : Can x (fun i => v.subsetCode i (U i)))
    [∀ i, DecidableEq (V i)] :
    Can x (fun i => z.subsetCode i ((W i).filter fun w => r i w ∈ U i)) := by
  have hm := v.memberOf Sigma.fst (a := fun j => r j.1 j.2) (S := fun j => U j.1)
    (z.lift hu) (hr.call Sigma.fst Sigma.snd z.outer z.var)
  exact z.collectSet _ (((z.has hw).and hm).congr (by intro j; rw [Finset.mem_filter]))

namespace ArcAccess
variable [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (E i)] [∀ i, Fintype (V i)]
    {C : ∀ i, Finset (V i) → Prop}

omit [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] in
theorem residue_all (A : ∀ i, Arcs (E i) (V i)) (v : Domain x V) (F : ∀ i, Finset (E i))
    (hu : Can x (fun i => v.subsetCode i (U i)))
    (ht : Decides v.bind (fun j => C j.1 ((A j.1).piece
      ((A j.1).internalEdges (F j.1) (U j.1)) j.2))) :
    Decides x (fun i => ∀ Q, (A i).Residue (F i) (U i) Q → C i Q) := by
  apply (v.all (fun i a => a ∈ U i → C i ((A i).piece ((A i).internalEdges (F i) (U i)) a)) ((v.has hu).imp ht)).congr
  intro i
  constructor
  · rintro h _ ⟨y,hy,rfl⟩
    exact h _ hy
  exact fun h y hy => h _ (Residue.atSite _ _ hy)

theorem residue_code (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i))) :
    Can v.bind (fun j => v.subsetCode j.1 ((A j.1).piece
      ((A j.1).internalEdges (F j.1)ᶜ (U j.1)) j.2)) :=
  (g.pull Sigma.fst v.outer).piece_code (v.lift (g.internal_code (e.compl hf) hu)) v.var

theorem exit_test (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i))) :
    Decides x (fun i => ∀ Q, (A i).Residue (F i)ᶜ (U i) Q → ((A i).border Q \ F i).card ≤ 2) := by
  have hb := (g.pull Sigma.fst v.outer).border_code (g.residue_code hf hu)
  let d := e.pull Sigma.fst v.outer
  have hc := d.card (d.diff hb (v.lift hf))
  exact residue_all A v _ hu (hc.testLe (b := fun _ => 2) (Can.const _ _))

theorem light_test (g : ArcAccess e v A) (z : Domain x G)
    (hr : Uniform x z.code (fun i w => v.code i (r i w)))
    (hw : Can x (fun i => z.subsetCode i (W i)))
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i))) :
    Decides x (fun i => (A i).Light (F i)ᶜ (U i) (r i) (W i)) := by
  let d := z.pull Sigma.fst v.outer
  have hm := d.inverseMask (v.pull Sigma.fst v.outer) (r := fun j : Σ i, V i => r j.1)
    (hr.pull Sigma.fst v.outer) (v.lift hw) (g.residue_code hf hu)
  apply residue_all A v _ hu
  exact ((d.card hm).scale 2).testLe (v.lift (z.card hw))

end ArcAccess
end Planar.Stack
end

-- Planar.PinValid
section
/-!
# The complete test for a sampled partition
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
variable [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

namespace TrialRun
theorem pass (g : TrialRun e v d t B h) (o : ArcAccess e v A) (a : ParentAccess e d p) :
    Decides x (fun i => (A i).PassTest (B i) ((t i).retained (B i) (h i))
      ((t i).forest (B i) (p i) (h i)) ((t i).band (B i) (h i)) (t i).start
      ((t i).free (B i) (A i) (h i))) := by
  have hc := g.free o
  have hr := v.member (a := fun i => (A i).tail (t i).start)
    hc (o.tail.call id _ (Can.refl _) g.data.start)
  apply (hr.neg.and ((g.aligned o hc).and (o.exit_test (g.forest a) hc))).congr
  intro i
  exact ⟨fun ⟨h₁,h₂,h₃⟩ => ⟨h₁,h₂,h₃⟩,fun h => ⟨h.root,h.align,h.exits⟩⟩

theorem valid {G : X → Type} {r : ∀ i, G i → V i} {W : ∀ i, Finset (G i)}
    (g : TrialRun e v d t B h) (o : ArcAccess e v A) (a : ParentAccess e d p) (z : Domain x G)
    (hr : Uniform x z.code (fun i w => v.code i (r i w)))
    (hw : Can x (fun i => z.subsetCode i (W i))) :
    Decides x (fun i => (t i).Valid (B i) (A i) (p i) (h i) (r i) (W i)) :=
  g.admissible.and ((g.pass o a).and
    (o.light_test z (r := r) hr hw (g.forest a) (g.free o)))

end TrialRun
end Planar.Stack
end

-- Planar.PinCollect
section
/-!
# Listing and bounding the accepted pin rows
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
variable [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

open Planar.Tree Planar.Tree.Medial
variable {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {R : ∀ i, (I i).Representatives} {W : ∀ i, Finset (Fin (n i))}
    {K : X → ℕ} {M : ∀ i, Medial (I i)}
    {L : ∀ i, List (Trial (E i) (V i) (D i))}

namespace MedialAccess
variable (a : MedialAccess x M R K W)

theorem filter_trials (o : ArcAccess e a.inc.sites A) (g : ArcAccess e d B)
    (u : ParentAccess e d p) (hh : Can x (fun i => unary (h i))) (hp : ∀ i, 0 < h i)
    (hl : Can x (fun i => pack (trialCode e a.inc.sites d i) (L i))) :
    Can x (fun i => pack (pack (a.inc.sites.subsetCode i))
      (Packet.collect (B i) (A i) (p i) (h i) (R i) (W i) (L i))) := by
  classical
  let c := trialCode e a.inc.sites d
  let f := fun j : Entry L => j.arg
  have hx := Can.outer x c L
  let a' := a.pull f hx
  have ht : TrialAccess (e.pull f hx) a'.inc.sites (d.pull f hx) (fun j => j.val) :=
    TrialAccess.of_code (Can.item x c L)
  have run : TrialRun (e.pull f hx) a'.inc.sites (d.pull f hx) (fun j => j.val)
      (fun j => B (f j)) (fun j => h (f j)) :=
    ⟨ht,g.pull f hx,hx.trans (hh.reindex f),fun j => hp (f j)⟩
  have test := run.valid (o.pull f hx) (u.pull f hx) (Domain.fin a'.inc.order)
    (r := fun j => (R (f j)).site) (W := fun j => W (f j)) a'.representatives a'.inc.candidate
  have hf := hl.filterList (fun i t => decide (t.Valid (B i) (A i) (p i) (h i) (R i).site (W i)))
    test.decide
  have hm : Uniform x c (fun i t => pack (a.inc.sites.subsetCode i) (t.pins (B i) (A i) (h i))) := by
    apply Uniform.of_call
    intro Y y arg t hx ht
    have r : TrialRun (e.pull arg hx) (a.inc.sites.pull arg hx) (d.pull arg hx) t
        (fun j => B (arg j)) (fun j => h (arg j)) :=
      ⟨TrialAccess.of_code ht,g.pull arg hx,hx.trans (hh.reindex arg),fun j => hp (arg j)⟩
    exact r.pins (o.pull arg hx)
  have hL := hm.map (b := fun i => pack (a.inc.sites.subsetCode i))
    (f := fun i t => t.pins (B i) (A i) (h i)) hf
  exact (a.inc.sites.univSet.pair (Can.const x [])).pair hL

end MedialAccess

theorem power_small {α : X → Type} (x : X → Word) {l : ∀ i, List (List (α i))}
    (k : ℕ) (hl : ∀ i, ∀ t ∈ l i, t.length ≤ k) :
    ∃ q : Bound, ∀ i, ∀ t ∈ l i, 2 ^ t.length ≤ q (x i).length :=
  ⟨.const (2 ^ k), fun i t h =>
    Nat.pow_le_pow_right (by decide : 0 < 2) (hl i t h)⟩

theorem collected_small (x : X → Word) (A : ∀ i, Arcs (E i) (V i))
    (B : ∀ i, Arcs (E i) (D i)) (p : ∀ i, Arcs.Pick (E i) (D i))
    (R : ∀ i, (I i).Representatives) (W : ∀ i, Finset (Fin (n i)))
    (hl : ∀ i, Packet.Complete (L i) (h i)) :
    ∃ q : Bound, ∀ i, ∀ l ∈ Packet.collect (B i) (A i) (p i) (h i) (R i) (W i) (L i),
      2 ^ l.length ≤ q (x i).length :=
  power_small x (Packet.pinCount+1) (fun i _ h => Packet.collected_length (hl i) h)
end Planar.Stack
end

-- Planar.PinProgram
section
/-!
# Effective connected pin systems

The parent selector is fixed before trials are listed. Keeping its code
and the trials lets subsequent routines recover a matching witness for
each row, even when several different trials yield the same list.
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
variable [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

open Planar.Tree Planar.Tree.Medial
variable {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {R : ∀ i, (I i).Representatives} {W : ∀ i, Finset (Fin (n i))}
    {K : X → ℕ} {M : ∀ i, Medial (I i)}
    {L : ∀ i, List (Trial (E i) (V i) (D i))}

structure PinSystem (a : MedialAccess x M R K W) (e : Domain x E) (d : Domain x D)
    (A : ∀ i, Arcs (E i) (V i)) (B : ∀ i, Arcs (E i) (D i)) where
  ordinary : ArcAccess e a.inc.sites A
  radial : ArcAccess e d B
  dual : ∀ i, (A i).Dual (B i)
  localArcs : ∀ i, (A i).Local (B i)
  displays : ∀ i, (A i).Displays (M i).graph
  order : ∀ i S, ((A i).border S).card = 2 * (M i).order S
  capacity : ∀ i, 6000 ≤ K i
  size : ∀ i, (W i).card ≤ K i+1
  parent : ∀ i, Arcs.Pick (E i) (D i)
  access : ParentAccess e d parent
  picks : ∀ i, (B i).Picks (parent i)
  trials : ∀ i, List (Trial (E i) (V i) (D i))
  listed : Can x (fun i => pack (trialCode e a.inc.sites d i) (trials i))
  complete : ∀ i, Packet.Complete (trials i) (Packet.height (K i))

namespace PinSystem
variable {a : MedialAccess x M R K W} (s : PinSystem a e d A B)

theorem build [∀ i, Nonempty (E i)] (a : MedialAccess x M R K W)
    (o : ArcAccess e a.inc.sites A) (g : ArcAccess e d B)
    (hd : ∀ i, (A i).Dual (B i)) (hl : ∀ i, (A i).Local (B i))
    (hg : ∀ i, (A i).Displays (M i).graph)
    (hc : ∀ i S, ((A i).border S).card = 2 * (M i).order S)
    (hk : ∀ i, 6000 ≤ K i) (hw : ∀ i, (W i).card ≤ K i+1) :
    Nonempty (PinSystem a e d A B) := by
  obtain ⟨p,hp,hq⟩ := g.select_parent
  obtain ⟨L,hL,hb⟩ := all_trials e a.inc.sites d (a.inc.capacity.divide 6000 (by decide))
  exact ⟨⟨o,g,hd,hl,hg,hc,hk,hw,p,hp,hq,L,hL,hb⟩⟩

noncomputable def rows (i : X) :=
  Packet.collect (B i) (A i) (s.parent i) (Packet.height (K i)) (R i) (W i) (s.trials i)

theorem compute :
    Can x (fun i => pack (pack (a.inc.sites.subsetCode i)) (s.rows i)) :=
  a.filter_trials s.ordinary s.radial s.access
    (a.inc.capacity.divide 6000 (by decide)) (fun i => Packet.height_pos (s.capacity i)) s.listed

theorem small :
    ∃ q : Bound, ∀ i, ∀ l ∈ s.rows i, 2 ^ l.length ≤ q (x i).length :=
  collected_small x A B s.parent R W s.complete

theorem partitions [∀ i, Nonempty (E i)] [∀ i, Nonempty (D i)] [∀ i, Nonempty (V i)] (i : X) :
    (M i).Partitions (R i) (K i) (W i) (s.rows i) :=
  Packet.partitions (s.dual i) (s.localArcs i) (s.displays i) (s.picks i)
    (a.real i) (s.order i) (s.capacity i) (s.size i) (s.complete i)

end PinSystem
end Planar.Stack
end

-- Planar.PlaneMedial
section
/-!
# All geometric data for the polynomial-time decision procedure
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}
namespace PlaneAccess
open Rotation Sweep.Medial
open scoped Classical
variable [∀ i, Fintype (G i).Dart]

noncomputable def medial (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i)))
    (hn : ∀ i w, ∃ z, (G i).Adj w z) (ho : ∀ i, HasOther (G i))
    (hσ : ∀ i, Plane (σ i)) (hs : Can x (fun i => Embedding.rotationCode (σ i)))
    (hk : Can x (fun i => unary (K i))) (hw : Can x (fun i => setCode (W i)))
    (R : ∀ i, (Incidence.ofEdges (G i) (hn i)).Representatives)
    (hr : Uniform x (fun i => @vertexCode (n i)) (fun i v => (sites G hg).code i ((R i).site v))) :
    MedialAccess x (fun i => ofPlane (hσ i) (hn i)) R K W where
  inc := incidence hn hg hk hw
  edges := fun i => ((darts G hg).rows i).map (rims (hσ i)).edge
  listed := edge_list (ordinary_arcs hg hσ hs)
  real := fun i => real_perm (realizes_ofPlane (hσ i) (hn i) (ho i))
    ((rows_perm (darts G hg) i).map _)
  representatives := hr

theorem pin_system [∀ i, Nonempty (G i).Dart]
    (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i)))
    (hn : ∀ i w, ∃ z, (G i).Adj w z) (ho : ∀ i, HasOther (G i))
    (hσ : ∀ i, Plane (σ i)) (hs : Can x (fun i => Embedding.rotationCode (σ i)))
    (hk : Can x (fun i => unary (K i))) (hw : Can x (fun i => setCode (W i)))
    (R : ∀ i, (Incidence.ofEdges (G i) (hn i)).Representatives)
    (hr : Uniform x (fun i => @vertexCode (n i)) (fun i v => (sites G hg).code i ((R i).site v)))
    (hc : ∀ i, (G i).Preconnected) (hb : ∀ i, 6000 ≤ K i)
    (hz : ∀ i, (W i).card ≤ K i + 1) :
    Nonempty (PinSystem (medial hg hn ho hσ hs hk hw R hr)
      (darts G hg) (vertices hg hσ hs) (fun i => ordinary (σ i)) (fun i => radial (σ i))) := by
  refine PinSystem.build _ (ordinary_arcs hg hσ hs) (radial_arcs hg hσ hs)
    (fun i => dual (hσ i) (hc i) (hn i)) (fun i => local_radial (hσ i))
    (fun i => Packet.displays_of_plane (hσ i) (hn i) (ho i)) ?_ hb hz
  intro i S
  rw [Arcs.card_border]
  exact Radial.order (hσ i) S

end PlaneAccess
end Planar.Stack
end

-- Planar.PlanePrice
section
/-!
# Weighted prices for the actual machine enumeration

The edge and star orders are immaterial. We can therefore use the
machine orders in the lists passed to the interval optimizers.
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}

namespace PlaneAccess
open Rotation Sweep.Medial

theorem cost_perm {V : Type} [DecidableEq V] {ds fs : Demand.Charges V}
    (h : ds.Perm fs) (X Y : Finset V) : Demand.cost ds X Y = Demand.cost fs X Y :=
  (h.map _).sum_eq

theorem pricing_perm {V Z : Type} [Fintype V] [Fintype Z] [DecidableEq V] [DecidableEq Z]
    {H : SimpleGraph Z} {I : Incidence H V} {M : Medial I} {es fs : Demand.Edges V}
    {ds ps : Demand.Charges V} {c q : ℤ} {k : ℕ}
    (h : M.Pricing k es ds c q) (r : M.Realizes fs) (hp : ps.Perm ds) :
    M.Pricing k fs ps c q := by
  refine ⟨r,?_,?_,?_,?_⟩
  · intro X
    rw [cost_perm hp,h.low]
  · intro X Y hxy
    rw [cost_perm hp,h.movement X Y hxy]
  · intro d hd
    exact r.edges.spans.mpr (h.edges.spans.mp (h.spans d (hp.mem_iff.mp hd)))
  intro X Y ht
  rw [cost_perm hp,cost_perm hp] at ht
  have hh := h.priority ht
  rw [h.size,h.size] at hh
  rwa [r.size,r.size]

open scoped Classical

variable [∀ i, Fintype (G i).Dart]
    (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i)))
    (hn : ∀ i w, ∃ z, (G i).Adj w z) (ho : ∀ i, HasOther (G i))
    (hσ : ∀ i, Plane (σ i)) (hs : Can x (fun i => Embedding.rotationCode (σ i)))
    (hk : Can x (fun i => unary (K i))) (hw : Can x (fun i => setCode (W i)))
    (R : ∀ i, (Incidence.ofEdges (G i) (hn i)).Representatives)
    (hr : Uniform x (fun i => @vertexCode (n i)) (fun i v => (sites G hg).code i ((R i).site v)))

theorem stars_perm (i : X) :
    ((List.finRange (n i)).map (Incidence.ofEdges (G i) (hn i)).star).Perm
      (rims (hσ i)).stars := by
  have he : (Incidence.ofEdges (G i) (hn i)).star = (rims (hσ i)).star :=
    funext fun v => (star_eq (hσ i) (hn i) v).symm
  rw [he]
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
  intro v
  simp

theorem price (i : X) :
    let a := medial hg hn ho hσ hs hk hw R hr
    let t := Sweep.weight (K i) (n i)
    let L := (List.finRange (n i)).map (Incidence.ofEdges (G i) (hn i)).star
    (ofPlane (hσ i) (hn i)).Pricing (K i) (a.edges i) (Sweep.weighted (a.edges i) L t)
      (Sweep.threshold t (lowLimit (K i))) (Sweep.threshold t ((K i : ℤ) + 1)) := by
  apply pricing_perm (pricing_ofPlane (hσ i) (hn i) (ho i) (K i))
    ((medial hg hn ho hσ hs hk hw R hr).real i)
  apply List.Perm.append
  · exact (((rows_perm (darts G hg) i).map (rims (hσ i)).edge).map _)
  exact (stars_perm hn hσ i).map _

end PlaneAccess
end Planar.Stack
end

-- Planar.TreeContact
section
/-!
# A bag separating boundary contacts

Each site has a chosen node of a tree decomposition containing its
incident vertices. The union of the paths between the marked nodes
is a connected subtree. Its gate from a root containing the boundary
still contains the whole boundary, and separates two marked sites.
-/

namespace Planar.Tree

open SimpleGraph

variable {α β : Type*} {T : SimpleGraph β}

lemma contact_gate (ht : T.IsTree) (r : β) (loc : α → β) (P : α → Prop)
    (x : α) (hy : ∃ y, P y ∧ y ≠ x) :
    ∃ t y, P y ∧ y ≠ x ∧ (∀ p : T.Walk (loc x) (loc y), t ∈ p.support) ∧
      ∀ z, P z → ∀ p : T.Walk r (loc z), t ∈ p.support := by
  let path (z : α) := approach T (loc x) {loc z}
  let H := {i | ∃ z, P z ∧ z ≠ x ∧ i ∈ path z}
  have base : loc x ∈ H := by
    obtain ⟨y,hp,hn⟩ := hy
    exact ⟨y,hp,hn,root_mem_approach⟩
  have markers (z : α) (hz : P z) : loc z ∈ H := by
    by_cases hn : z = x
    · exact hn.symm ▸ base
    refine ⟨z,hz,hn,?_⟩
    rintro _ rfl p
    exact p.end_mem_support
  have conn : (T.induce H).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨loc x,base⟩,?_⟩
    rintro ⟨i,hi⟩
    obtain ⟨z,hz,hn,hp⟩ := hi
    have hc : (T.induce (path z)).Connected :=
      connected_approach (s := {loc z}) ht
        { preconnected := Preconnected.of_subsingleton, nonempty := ⟨⟨_,rfl⟩⟩ } _
    have hs : path z ⊆ H := fun _ h => ⟨z,hz,hn,h⟩
    exact (hc.preconnected ⟨_,root_mem_approach⟩ ⟨i,hp⟩).map (T.induceHomOfLE hs).toHom
  obtain ⟨t,⟨y,hp,hn,hh⟩,hg⟩ := ht.exists_gate conn r
  exact ⟨t,y,hp,hn,hh _ rfl,fun z hz => hg _ (markers z hz)⟩

namespace Incidence

variable {V : Type*} {G : SimpleGraph V} {I : Incidence G α} {D : G.TreeDecomposition}

structure Locations (I : Incidence G α) (D : G.TreeDecomposition) where
  node : α → D.ι
  covers : ∀ v e, e ∈ I.star v → v ∈ D.bag (node e)

namespace Locations

variable (L : I.Locations D)

def side (x : α) (t : D.ι) (e : α) : Prop :=
  e = x ∨ ∃ p : D.tree.Walk (L.node x) (L.node e), t ∉ p.support

lemma transfer {x e f : α} {v : V} {t : D.ι} (ht : v ∉ D.bag t)
    (he : e ∈ I.star v) (hf : f ∈ I.star v) (hs : L.side x t e) : L.side x t f := by
  obtain ⟨p,hp⟩ := (induce_connected_iff_walks.mp (D.connected v)).2
    _ (L.covers v e he) _ (L.covers v f hf)
  have hn : t ∉ p.support := fun hm => ht (hp t hm)
  rcases hs with rfl | ⟨q,hq⟩
  · exact .inr ⟨p,hn⟩
  · exact .inr ⟨q.append p,fun h => ((Walk.mem_support_append_iff q p).mp h).elim hq hn⟩

variable [Fintype V] [DecidableEq α]

include L in
/-- Divide a mask into two nonempty classes of sites. Each meets the
specified contacts, and every newly split star has its vertex at
the chosen node. -/
theorem split {S : Finset α} (P : α → Prop) (hs : ∀ e, P e → e ∈ S)
    (hv : ∀ v ∈ I.boundary S, ∃ e, P e ∧ e ∈ I.star v)
    (hm : ∃ x, P x ∧ ∃ y, P y ∧ y ≠ x) (r : D.ι) (hr : I.boundary S ⊆ D.bag r) :
    ∃ (t : D.ι) (X : Finset α), X ⊆ S ∧ I.boundary S ⊆ D.bag t ∧
      I.boundary X ⊆ D.bag t ∧ (∃ x ∈ X, P x) ∧ (∃ y ∈ S \ X, P y) := by
  classical
  obtain ⟨x,hx,hy⟩ := hm
  obtain ⟨t,y,hp,hne,hb,hg⟩ := contact_gate D.isTree r L.node P x hy
  let X := S.filter (L.side x t)
  have ht : I.boundary S ⊆ D.bag t := by
    intro v hv'
    obtain ⟨e,he,hm⟩ := hv _ hv'
    obtain ⟨p,hp'⟩ := (induce_connected_iff_walks.mp (D.connected v)).2
      _ (hr hv') _ (L.covers v e hm)
    exact hp' t (hg _ he p)
  refine ⟨t,X,Finset.filter_subset _ _,ht,?_,⟨x,Finset.mem_filter.mpr
    ⟨hs x hx,.inl rfl⟩,hx⟩,y,Finset.mem_sdiff.mpr ⟨hs y hp,?_⟩,hp⟩
  · intro v hm'
    obtain ⟨⟨e,he,hX⟩,f,hf,hY⟩ := I.mem_boundary.mp hm'
    by_contra hn
    obtain ⟨heS,heX⟩ := Finset.mem_filter.mp hX
    have hfS : f ∈ S := by
      by_contra hnf
      exact hn (ht (I.mem_boundary.mpr ⟨⟨e,he,heS⟩,f,hf,hnf⟩))
    exact hY (Finset.mem_filter.mpr ⟨hfS,L.transfer hn he hf heX⟩)
  · intro hy
    rcases (Finset.mem_filter.mp hy).2 with ho | ⟨p,hp⟩
    · exact hne ho
    · exact hp (hb p)

end Locations

open OMA.S_b2_tcs_0771 in
lemma locations_ofEdges {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hn : ∀ v, ∃ w, H.Adj v w) (D : H.TreeDecomposition) :
    Nonempty ((Incidence.ofEdges H hn).Locations D) := by
  choose i hi using fun e : Edge H => D.edge_mem e.property.2
  refine ⟨i,?_⟩
  intro v e he
  simp only [ofEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with rfl | rfl
  · exact (hi e).1
  · exact (hi e).2

end Incidence
end Planar.Tree
end

-- Planar.TreeFlowDegree
section
/-!
# Local degree on a rigid circulation

At a vertex where all edges point outwards, deleting those edges
disconnects the vertex. Each remaining component reached by a used
edge must be reached by another used edge, by conservation. Connecting
the two endpoints inside that component builds a circulation using only
these two edges at the vertex. Rigidity excludes any additional edge.
-/

namespace Planar.Tree.Radial.Arcs

variable {E X : Type*} [Fintype E] {B : Arcs E X} {a b c : E → ℤ}
    {x y z : X} {e : E}

lemma Joined.equal (h : B.Joined c x y) (p : X → ℤ)
    (hp : ∀ i, c i ≠ 0 → p (B.tail i) = p (B.head i)) : p x = p y := by
  obtain ⟨f,hf,hs⟩ := h
  apply sub_eq_zero.mp
  rw [← hf]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : c i = 0
  · rw [hs i hi, zero_mul]
  · rw [gradient, hp i hi, sub_self, mul_zero]

variable [DecidableEq X]

def outgoing (B : Arcs E X) (x : X) (c : E → ℤ) :=
  Finset.univ.filter (fun i => B.tail i = x ∧ c i ≠ 0)

def omitTail (B : Arcs E X) (x : X) (c : E → ℤ) (i : E) :=
  if B.tail i = x then 0 else c i

@[simp] lemma mem_outgoing : e ∈ B.outgoing x c ↔ B.tail e = x ∧ c e ≠ 0 := by
  simp [outgoing]

lemma separated_tail (hn : ∀ i, B.head i ≠ x) (e : E) :
    ¬B.Joined (B.omitTail x c) (B.head e) x := by
  intro h
  let p : X → ℤ := fun y => if y = x then 1 else 0
  have he (i) (hi : B.omitTail x c i ≠ 0) : p (B.tail i) = p (B.head i) := by
    have ht : B.tail i ≠ x := fun ht => hi (by simp [omitTail,ht])
    simp [p, ht, hn]
  have hh := h.equal p he
  simp [p, hn] at hh

lemma Closed.partner (h : B.Closed c) (hn : ∀ i, B.head i ≠ x)
    (he : e ∈ B.outgoing x c) :
    ∃ i ∈ B.outgoing x c, i ≠ e ∧ B.Joined (B.omitTail x c) (B.head e) (B.head i) := by
  classical
  by_contra ht
  let d := B.omitTail x c
  let p (z : X) : ℤ := if B.Joined d (B.head e) z then 1 else 0
  have hp : p x = 0 := by
    simp [p,d,separated_tail hn]
  have hi (i : E) (_ : i ∈ Finset.univ) (hne : i ≠ e) :
      c i * B.gradient p i = 0 := by
    by_cases hz : c i = 0
    · simp [hz]
    by_cases hs : B.tail i = x
    · have hnot : ¬B.Joined d (B.head e) (B.head i) :=
        fun hj => ht ⟨i,mem_outgoing.mpr ⟨hs,hz⟩,hne,hj⟩
      have hh : p (B.head i) = 0 := by simp [p,hnot]
      rw [gradient,hs,hp,hh,sub_self,mul_zero]
    · have hdi : d i ≠ 0 := by simp [d,omitTail,hs,hz]
      have hj := Joined.edge B hdi
      have hh : B.Joined d (B.head e) (B.tail i) ↔ B.Joined d (B.head e) (B.head i) :=
        ⟨fun h => h.trans hj,fun h => h.trans hj.symm⟩
      simp [gradient,p,hh]
  obtain ⟨hex,hne⟩ := mem_outgoing.mp he
  have hh := h p
  have ht' : p (B.head e) = 1 := by simp [p,Joined.refl]
  rw [pair, Finset.sum_eq_single e hi (by simp), gradient, hex, hp, ht'] at hh
  simp [hne] at hh

lemma Rigid.degree (h : B.Rigid c) (hc : B.Closed c) (hn : ∀ i, B.head i ≠ x) :
    (B.outgoing x c).card ≤ 2 := by
  classical
  by_cases hx : (B.outgoing x c).Nonempty
  · obtain ⟨e,he⟩ := hx
    obtain ⟨i,hi,hne,f,hf,hs⟩ := hc.partner hn he
    obtain ⟨het,hec⟩ := mem_outgoing.mp he
    obtain ⟨hit,hic⟩ := mem_outgoing.mp hi
    have hu : B.Flow (unit (e,true) + f) x (B.head i) := by
      intro p
      rw [pair_add,pair_unit,cost_gradient,hf]
      change (p (B.tail e) - p (B.head e)) + _ = _
      rw [het]
      omega
    have hv : B.Flow (unit (i,true)) x (B.head i) := by
      intro p
      rw [pair_unit,cost_gradient,←hit]
      rfl
    have hf' (j) (hj : B.tail j = x) : f j = 0 := hs j (by simp [omitTail,hj])
    have hh : Within (unit (e,true) + f - unit (i,true)) c := by
      intro j hj
      have hje : j ≠ e := fun he => hec (he ▸ hj)
      have hji : j ≠ i := fun hi => hic (hi ▸ hj)
      have hfj := hs j (by simp [omitTail,hj])
      simp [unit,hje,hji,hfj]
    obtain ⟨k,hk⟩ := h _ (hu.sub_closed hv) hh
    have hk' : k ≠ 0 := by
      intro hz
      have hh := hk e
      simp [unit,hf' e het,hne.symm,hz] at hh
    have hsub : B.outgoing x c ⊆ {e,i} := by
      intro j hj
      obtain ⟨ht,hc⟩ := mem_outgoing.mp hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra ht'
      obtain ⟨hje,hji⟩ := not_or.mp ht'
      have hzero : k * c j = 0 := by
        rw [← hk]
        simp [unit,hf' j ht,hje,hji]
      exact (mul_ne_zero hk' hc) hzero
    exact (Finset.card_le_card hsub).trans (Finset.card_pair hne.symm).le
  · simp [Finset.not_nonempty_iff_eq_empty.mp hx]

lemma Flow.degree_one (h : B.Flow a y z) (hn : ∀ i, B.head i ≠ x)
    (hx : (B.outgoing x a).card = 1) : x = y ∨ x = z := by
  classical
  by_contra ht
  obtain ⟨hy,hz⟩ := not_or.mp ht
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hx
  obtain ⟨he₁,he₂⟩ := mem_outgoing.mp
    (show e ∈ B.outgoing x a by rw [he]; simp)
  let p : X → ℤ := fun u => if u = x then 1 else 0
  have hh (i : E) (_ : i ∈ Finset.univ) (hi : i ≠ e) :
      a i * B.gradient p i = 0 := by
    by_cases h : a i = 0
    · simp [h]
    have hn' : B.tail i ≠ x := by
      intro ht
      have hh := mem_outgoing.mpr ⟨ht,h⟩
      rw [he,Finset.mem_singleton] at hh
      contradiction
    simp [gradient,p,hn',hn]
  have hp := h p
  rw [pair, Finset.sum_eq_single e hh (by simp)] at hp
  simp [gradient,p,he₁,hn,Ne.symm hy,Ne.symm hz,he₂] at hp

end Planar.Tree.Radial.Arcs
end

-- Planar.TreeForkGeometry
section
/-!
# Connected triangles give three radial paths

A dual circulation on mixed edges has a primal potential constant on
each of the three connected regions. Its values on the three interfaces
satisfy the coefficient identity in the common-terminals lemma. This
proves the three-path assertion without classifying embedded curves.
-/

namespace Planar.Tree.Radial.Contacts

open Arcs SimpleGraph

variable {V E α ρ : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype α] [DecidableEq α] {A : Arcs E α} {B : Arcs E ρ}
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {X Y : Finset α} (h : Contacts M A)

include h

lemma touches_exterior (hd : Disjoint X Y) (ht : M.Touch X (X ∪ Y)ᶜ) :
    ∃ e, A.cut X e ≠ 0 ∧ A.cut Y e = 0 := by
  obtain ⟨e,he⟩ := h.touch ht
  refine ⟨e, ?_⟩
  simp only [Finset.mem_compl, Finset.mem_union, not_or] at he
  rcases he with ⟨hx,hn,hy⟩ | ⟨⟨hn,hy⟩,hx⟩ <;>
    simp [cut_zero_iff, hx, hn, hy, Finset.disjoint_left.mp hd hx]

lemma touches_inside (hd : Disjoint X Y) (ht : M.Touch X Y) :
    ∃ e, A.cut X e ≠ 0 ∧ A.cut Y e ≠ 0 := by
  obtain ⟨e,he⟩ := h.touch ht
  refine ⟨e, ?_⟩
  rcases he with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;>
    simp [cut_zero_iff, hx, hy, Finset.disjoint_left.mp hd hx,
      Finset.disjoint_left.mp hd.symm hy]

lemma hits (ht : M.Triangle K X Y) :
    (∃ i, A.leftFlow X Y i ≠ 0) ∧ (∃ j, A.rightFlow X Y j ≠ 0) ∧
      (∃ l, A.middleFlow X Y l ≠ 0) := by
  obtain ⟨i,hi,hi'⟩ := h.touches_exterior ht.disjoint ht.xo
  obtain ⟨j,hj,hj'⟩ := h.touches_exterior ht.disjoint.symm
    (by rw [Finset.union_comm]; exact ht.yo)
  obtain ⟨l,hl,hl'⟩ := h.touches_inside ht.disjoint ht.xy
  exact ⟨⟨i,by simp [leftFlow,hi,hi']⟩, ⟨j,by simp [rightFlow,hj,hj']⟩,
    ⟨l,by simp [middleFlow,hl,hl']⟩⟩

lemma three_values (ht : M.Triangle K X Y) (p : α → ℤ)
    (hp : ∀ e, A.cut X e = 0 → A.cut Y e = 0 → A.gradient p e = 0) :
    ∃ r s t : ℤ, ∀ v, p v = r * bit X v + s * bit Y v + t := by
  obtain ⟨x,hx⟩ := (induce_connected_iff_walks.mp ht.left).1
  obtain ⟨y,hy⟩ := (induce_connected_iff_walks.mp ht.right).1
  obtain ⟨z,hz⟩ := (induce_connected_iff_walks.mp ht.outside).1
  have ha := Finset.disjoint_left.mp ht.disjoint
  have hb := Finset.disjoint_left.mp ht.disjoint.symm
  have hc : ∀ e, A.inside X e → p (A.tail e) = p (A.head e) := by
    rintro e ⟨u,v⟩
    exact sub_eq_zero.mp (hp e (by simp [cut_zero_iff,u,v]) (by simp [cut_zero_iff,ha u,ha v]))
  have hd : ∀ e, A.inside Y e → p (A.tail e) = p (A.head e) := by
    rintro e ⟨u,v⟩
    exact sub_eq_zero.mp (hp e (by simp [cut_zero_iff,hb u,hb v]) (by simp [cut_zero_iff,u,v]))
  have ho : ∀ e, A.inside (X ∪ Y)ᶜ e → p (A.tail e) = p (A.head e) := by
    intro e he
    simp only [inside, Finset.mem_compl, Finset.mem_union, not_or] at he
    exact sub_eq_zero.mp (hp e (by simp [cut_zero_iff,he.1.1,he.2.1])
      (by simp [cut_zero_iff,he.1.2,he.2.2]))
  refine ⟨p x - p z,p y - p z,p z,fun v => ?_⟩
  by_cases hu : v ∈ X
  · have hh := h.constant p ht.left hc v hu x hx
    simp [bit,hu,ha hu,hh]
  by_cases hv : v ∈ Y
  · have hh := h.constant p ht.right hd v hv y hy
    simp [bit,hu,hv,hh]
  have hw : v ∈ (X ∪ Y)ᶜ := by simp [hu,hv]
  simpa [bit,hu,hv] using h.constant p ht.outside ho v hw z hz

variable [Fintype ρ] [Nonempty ρ]

theorem triple (hd : A.Dual B) (ht : M.Triangle K X Y) :
    B.Triple (A.leftFlow X Y) (A.rightFlow X Y) (A.middleFlow X Y) := by
  refine ⟨A.separate _ _, h.hits ht, ?_, ?_⟩
  · intro p
    have hx : B.Closed (A.leftFlow X Y - A.middleFlow X Y) := by
      rw [left_sub_middle]
      exact hd.closed (bit X)
    have hu : B.Closed (A.leftFlow X Y - A.rightFlow X Y) := by
      rw [left_sub_right A ht.disjoint]
      exact hd.closed (bit (X ∪ Y))
    have he := sub_eq_zero.mp ((pair_sub ..).symm.trans (hu p))
    have hf := sub_eq_zero.mp ((pair_sub ..).symm.trans (hx p))
    exact ⟨he, he.symm.trans hf⟩
  · intro f hf hs
    obtain ⟨x,hx⟩ := (induce_connected_iff_walks.mp ht.left).1
    let _ : Nonempty α := ⟨x⟩
    obtain ⟨p,rfl⟩ := hd.potential hf
    have hp (e) (hx : A.cut X e = 0) (hy : A.cut Y e = 0) : A.gradient p e = 0 :=
      hs e (by simp [leftFlow,hx]) (by simp [rightFlow,hy]) (by simp [middleFlow,hy])
    obtain ⟨r,s,t,hp'⟩ := h.three_values ht p hp
    refine ⟨r,-s,s-r,by omega,fun e => ?_⟩
    have he : A.gradient p e = r * A.cut X e + s * A.cut Y e := by
      simp only [gradient, cut, hp']
      ring
    rw [he, ← left_sub_middle A X Y, ← neg_neg (A.cut Y),
      ← right_sub_middle A ht.disjoint]
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring

end Planar.Tree.Radial.Contacts
end

-- Planar.TreeForkPlane
section
/-!
# Counting mixed stars at a labelled fork

An ordinary edge is charged once when any one of the three support
bits changes. For each mixed original star choose a changed bit.
That bit changes at least twice around the star, and each ordinary
edge belongs to a single original star.
-/

namespace Planar.Tree.Radial

open Equiv Rotation OMA.S_b2_tcs_0771 Sweep.Medial

variable {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart] [DecidableRel G.Adj]
    {σ : Perm G.Dart}

omit [DecidableRel G.Adj] in
lemma fee_eq (h : Plane σ) (U : Finset (Edge G)) (d : G.Dart) :
    Demand.edgeFee U U ((rims h).edge d) =
      if (ordinary σ).cut U d ≠ 0 then 1 else 0 := by
  change Demand.edgeFee U U (site d, site (σ d)) = _
  simp [Demand.edgeFee, Demand.bit, Demand.split_pair, Arcs.cut_zero_iff, ordinary]

lemma mixed_bound (h : Plane σ) (hn : ∀ x, ∃ y, G.Adj x y)
    (X Y Z : Finset (Edge G)) :
    let I := Incidence.ofEdges G hn
    2 * (I.boundary X ∪ I.boundary Y ∪ I.boundary Z).card ≤ (ordinary σ).mixed X Y Z := by
  let I := Incidence.ofEdges G hn
  let A := ordinary σ
  let r := rims h
  let changed (d : G.Dart) := A.cut X d ≠ 0 ∨ A.cut Y d ≠ 0 ∨ A.cut Z d ≠ 0
  let charge (d : G.Dart) : ℤ := if changed d then 1 else 0
  let S := I.boundary X ∪ I.boundary Y ∪ I.boundary Z
  have two (v : Fin n) (U : Finset (Edge G)) (hu : v ∈ I.boundary U)
      (hs : ∀ d, A.cut U d ≠ 0 → changed d) :
      2 ≤ ∑ d ∈ r.darts v, charge d := by
    have hh : Demand.Split (r.star v) U := by
      rw [star_eq h hn]
      exact I.mem_boundary.mp hu
    refine (r.two_edges hh).trans (Finset.sum_le_sum (fun d _ => ?_))
    rw [fee_eq h]
    by_cases hd : A.cut U d ≠ 0
    · simp [charge, hs d hd, show (ordinary σ).cut U d ≠ 0 from hd]
    · have he : (ordinary σ).cut U d = 0 := not_ne_iff.mp hd
      simp only [charge, he, ne_eq, not_true_eq_false, ↓reduceIte]
      split <;> decide
  have hs (v : Fin n) : (if v ∈ S then (2 : ℤ) else 0) ≤ ∑ d ∈ r.darts v, charge d := by
    split
    · rename_i hv
      simp only [S, Finset.mem_union] at hv
      rcases hv with (hx | hy) | hz
      · exact two v X hx (fun _ => Or.inl)
      · exact two v Y hy (fun _ he => .inr (.inl he))
      · exact two v Z hz (fun _ he => .inr (.inr he))
    · exact Finset.sum_nonneg (fun _ _ => by unfold charge; split <;> decide)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hs v)
  have hv : ∑ v, ∑ d ∈ r.darts v, charge d = ∑ d, charge d :=
    Finset.sum_fiberwise Finset.univ r.vertex charge
  have hc : ∑ d, charge d = (A.mixed X Y Z : ℤ) := by
    simp [charge, changed, Arcs.mixed]
  rw [hv,hc] at he
  have ht : ∑ v, (if v ∈ S then (2 : ℤ) else 0) = S.card * (2 : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  rw [ht] at he
  change 2 * S.card ≤ A.mixed X Y Z
  omega

lemma contacts (h : Plane σ) (hn : ∀ x, ∃ y, G.Adj x y) (ho : HasOther G) :
    Contacts (Medial.ofPlane h hn) (ordinary σ) := by
  refine ⟨?_,order h,mixed_bound h hn⟩
  intro x y
  rw [(Medial.realizes_ofPlane h hn ho).edges]
  simp only [Sweep.Rims.edges, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    Sweep.Rims.edge, Prod.mk.injEq, ← exists_or]
  rfl

end Planar.Tree.Radial
end

-- Planar.TreeFlowPrice
section
/-!
# An upper bound for the cost of a trivalent split

A binary interface is rigid, so it has at most two edges at an original
vertex. For a three-way split, six binary incidences at a vertex would
give one edge of each of the three interfaces there. This can only occur
at a common terminal. At most two original vertices pay that surcharge.
-/

namespace Planar.Tree.Radial

namespace Arcs

variable {E X : Type*} [Fintype E] [DecidableEq X] {B : Arcs E X} {a b c : E → ℤ}
    {x y z : X}

@[simp] lemma outgoing_neg (B : Arcs E X) (x : X) (a : E → ℤ) :
    B.outgoing x (-a) = B.outgoing x a := by
  ext i
  simp

lemma Separate.outgoing_sub (h : Separate a b c) (B : Arcs E X) (x : X) :
    (B.outgoing x (a - b)).card = (B.outgoing x a).card + (B.outgoing x b).card := by
  classical
  have he : B.outgoing x (a - b) = B.outgoing x a ∪ B.outgoing x b := by
    ext i
    have hh := h i
    simp only [mem_outgoing, Pi.sub_apply, Finset.mem_union, ← and_or_left]
    exact and_congr_right (fun _ => by omega)
  rw [he]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    (mem_outgoing.mp hj).2 (h.left (mem_outgoing.mp hi).2).1

lemma Triple.degree_right (h : B.Triple a b c) (hn : ∀ i, B.head i ≠ z) :
    (B.outgoing z b).card + (B.outgoing z c).card ≤ 2 := by
  rw [← h.separate.rotate.outgoing_sub B z]
  apply h.rigid_right.degree _ hn
  intro p
  rw [pair_sub, (h.divergence p).2, sub_self]

lemma Triple.degree (h : B.Triple a b c) (hf : B.Flow a x y) (hn : ∀ i, B.head i ≠ z) :
    (B.outgoing z (a - c)).card + (B.outgoing z (b - c)).card +
      (B.outgoing z (a - b)).card ≤ 4 + if z = x ∨ z = y then 2 else 0 := by
  have ha := h.degree_right hn
  have hb := h.rotate.degree_right hn
  have hc := h.rotate.rotate.degree_right hn
  rw [← neg_sub c, outgoing_neg, h.separate.rotate.rotate.outgoing_sub,
    h.separate.rotate.outgoing_sub, h.separate.outgoing_sub]
  split
  · omega
  · rename_i hn'
    have hi : (B.outgoing z a).card ≠ 1 := fun hh => hn' (hf.degree_one hn hh)
    omega

end Arcs

open Equiv Rotation OMA.S_b2_tcs_0771 Sweep.Medial

variable {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart] [DecidableRel G.Adj]
    {σ : Perm G.Dart} {K : ℕ} {X Y : Finset (Edge G)}

def count (σ : Perm G.Dart) (U : Finset (Edge G)) (v : Fin n) :=
  ((radial σ).outgoing (.inl v) ((ordinary σ).cut U)).card

omit [DecidableRel G.Adj] in
lemma sum_count (h : Plane σ) (U : Finset (Edge G)) :
    ∑ v, count σ U v = 2 * (rims h).order U := by
  let c := (ordinary σ).cut U
  let s := Finset.univ.filter fun d => c d ≠ 0
  have he (v : Fin n) : count σ U v = (s.filter fun d => d.toProd.1 = v).card := by
    unfold count
    congr 1
    ext d
    simp [s,c,Arcs.outgoing,radial,and_comm]
  have hs : s.card = Arcs.size c := by
    have hh (e) : (c e).natAbs = if c e ≠ 0 then 1 else 0 := by
      simp only [c, Arcs.cut, Arcs.gradient, Arcs.bit]
      split <;> split <;> decide
    simp only [Arcs.size, hh]
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  simp_rw [he]
  rw [← order h, ← hs]
  exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm

lemma count_zero (h : Plane σ) (hn : ∀ x, ∃ y, G.Adj x y)
    (U : Finset (Edge G)) (v : Fin n) (hv : v ∉ (Incidence.ofEdges G hn).boundary U) :
    count σ U v = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro d hd
  obtain ⟨he,hc⟩ := Arcs.mem_outgoing.mp hd
  have he' : d.toProd.1 = v := Sum.inl.inj he
  subst v
  apply hc
  rw [Arcs.cut_zero_iff]
  rw [Incidence.mem_boundary, ← star_eq h hn] at hv
  exact ⟨fun hl => by_contra (fun hr => hv ⟨⟨_,(rims h).here d,hl⟩,
      _,(rims h).next_here d,hr⟩),
    fun hr => by_contra (fun hl => hv ⟨⟨_,(rims h).next_here d,hr⟩,_,(rims h).here d,hl⟩)⟩

omit [DecidableRel G.Adj] in
lemma sum_bonus (x y : Vertex σ) :
    (∑ v : Fin n, if (.inl v : Vertex σ) = x ∨ (.inl v : Vertex σ) = y
      then 2 else 0 : ℕ) ≤ 4 := by
  let T := Finset.univ.filter (fun v : Fin n =>
    (.inl v : Vertex σ) = x ∨ (.inl v : Vertex σ) = y)
  have he : T.image (@Sum.inl (Fin n) (Cycles.Label (faceStep σ))) ⊆ {x,y} := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hv).2
  have hh := Finset.card_le_card he
  rw [Finset.card_image_of_injective _ Sum.inl_injective] at hh
  have hl := Finset.card_insert_le x ({y} : Finset (Vertex σ))
  rw [Finset.card_singleton] at hl
  rw [← Finset.sum_filter, Finset.sum_const_nat (m := 2) (fun _ _ => rfl)]
  change T.card * 2 ≤ 4
  omega

end Planar.Tree.Radial

namespace Planar.Tree.Medial

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {X Y : Finset α}

/-- A geometric split, before imposing size or price restrictions. -/
structure Tripod (M : Medial I) (X Y : Finset α) : Prop where
  disjoint : Disjoint X Y
  left : (M.graph.induce (X : Set α)).Connected
  right : (M.graph.induce (Y : Set α)).Connected
  outside : (M.graph.induce ((X ∪ Y)ᶜ : Finset α)).Connected
  xy : M.Touch X Y
  xo : M.Touch X (X ∪ Y)ᶜ
  yo : M.Touch Y (X ∪ Y)ᶜ

lemma Tripod.triangle (h : M.Tripod X Y) : ∃ k, M.Triangle k X Y := by
  refine ⟨2 * (M.order X + M.order Y + M.order (X ∪ Y)),h.disjoint,h.left,h.right,
    h.outside,h.xy,h.xo,h.yo,?_,by omega⟩
  unfold Low lowLimit
  omega

end Planar.Tree.Medial

namespace Planar.Tree.Radial

open Equiv Rotation OMA.S_b2_tcs_0771 Sweep.Medial

variable {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart] [DecidableRel G.Adj]
    {σ : Perm G.Dart} {K : ℕ} {X Y : Finset (Edge G)}

theorem orders_le (h : Plane σ) (hc : G.Connected) (ho : HasOther G)
    (hn : ∀ x, ∃ y, G.Adj x y) (ht : (Medial.ofPlane h hn).Tripod X Y) :
    let I := Incidence.ofEdges G hn
    let m := (rims h).order
    m X + m Y + m (X ∪ Y) ≤ 2 * (I.boundary X ∪ I.boundary Y ∪ I.boundary (X ∪ Y)).card + 2 := by
  let I := Incidence.ofEdges G hn
  let S := I.boundary X ∪ I.boundary Y ∪ I.boundary (X ∪ Y)
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨u,he⟩ := hn v
  let _ : Nonempty G.Dart := ⟨⟨(v,u),he⟩⟩
  let _ : Nonempty (Vertex σ) := ⟨.inl v⟩
  obtain ⟨k,hh⟩ := ht.triangle
  have hr := (contacts h hn ho).triple (dual h hc.preconnected hn) hh
  obtain ⟨x,y,_,hf,_,_⟩ := hr.flows
  have hs (z : Fin n) : count σ X z + count σ Y z + count σ (X ∪ Y) z ≤
      (if z ∈ S then 4 else 0) +
        (if (.inl z : Vertex σ) = x ∨ (.inl z : Vertex σ) = y then 2 else 0) := by
    by_cases hz : z ∈ S
    · have hnot (d) : (radial σ).head d ≠ .inl z := fun he => by cases he
      have hh' := hr.degree hf hnot
      rw [Arcs.left_sub_middle, Arcs.right_sub_middle _ ht.disjoint,
        Arcs.left_sub_right _ ht.disjoint, Arcs.outgoing_neg] at hh'
      rw [if_pos hz]
      exact hh'
    · have hz' := hz
      simp only [S, Finset.mem_union, not_or] at hz'
      rw [count_zero h hn X z hz'.1.1, count_zero h hn Y z hz'.1.2,
        count_zero h hn (X ∪ Y) z hz'.2]
      exact Nat.zero_le _
  have hh' := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hs z)
  simp only [Finset.sum_add_distrib, sum_count h] at hh'
  have hg : (∑ z, if z ∈ S then 4 else 0 : ℕ) = S.card * 4 := by
    rw [← Finset.sum_filter]
    simp
  rw [hg] at hh'
  have hb := sum_bonus x y
  change _ ≤ 2 * S.card + 2
  omega

end Planar.Tree.Radial
end

-- Planar.TreeDiskSplit
section
/-!
# Splitting a disk at a common bag

The stars of the original vertices are connected in the medial graph.
Taking a component of a mask therefore introduces no new boundary vertices.
After splitting the contacts at a bag, take a component on one side and
an exterior component containing a chosen contact on the other. The
resulting shores and the exterior are connected and pairwise adjacent.
-/

open SimpleGraph

namespace Planar.Tree

variable {α : Type*} {H : SimpleGraph α}

lemma crossing {U : Set α} (hu : (H.induce U).Connected) (X : Finset α)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (hix : x ∈ X) (hny : y ∉ X) :
    ∃ a ∈ U, a ∈ X ∧ ∃ b ∈ U, b ∉ X ∧ H.Adj a b := by
  by_contra hn
  refine hny (connected_propagate hu (fun a => a ∈ X) ?_ hx hix y hy)
  intro a ha b hb he h
  by_contra h'
  exact hn ⟨a,ha,h,b,hb,h',he⟩

namespace Component

variable [DecidableEq α] {S C Y : Finset α}

lemma relative_exterior [Fintype α] (hy : Component H (S \ C) Y)
    (hc : (H.induce (C : Set α)).Connected) (hs : (H.induce (S : Set α)).Connected)
    (hcs : C ⊆ S) : (H.induce (↑(S \ Y) : Set α)).Connected := by
  classical
  have hh : C ⊆ S \ Y := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hcs hx, fun hm => (Finset.mem_sdiff.mp (hy.subset hm)).2 hx⟩
  obtain ⟨x,hx⟩ : C.Nonempty := (induce_connected_iff_walks.mp hc).1
  let R := componentFrom H (S \ Y) x
  have hr : Component H (S \ Y) R := componentFrom_spec H (hh hx)
  have hxr : x ∈ R := mem_componentFrom H (hh hx)
  have hcr := hr.contains hh hc hx hxr
  have hprop (z : α) (hz : z ∈ S) : z ∈ Y ∨ z ∈ R := by
    refine connected_propagate hs (fun a => a ∈ Y ∨ a ∈ R) ?_ (hcs hx) (.inr hxr) z hz
    intro a _ b hb he hm
    rcases hm with hm | hm
    · by_cases h : b ∈ C
      · exact .inr (hcr h)
      exact .inl (hy.closed _ hm _ (Finset.mem_sdiff.mpr ⟨hb,h⟩) he)
    · by_cases h : b ∈ Y
      · exact .inl h
      exact .inr (hr.closed _ hm _ (Finset.mem_sdiff.mpr ⟨hb,h⟩) he)
  have eq : R = S \ Y := by
    refine Finset.Subset.antisymm hr.subset ?_
    intro z hz
    obtain ⟨hz',hn⟩ := Finset.mem_sdiff.mp hz
    exact (hprop z hz').resolve_left hn
  rw [← eq]
  exact hr.connected

end Component

namespace Medial

variable {V : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S : Finset α}

/-- Local connectivity facts for the incidence graph. -/
structure Locality (M : Medial I) : Prop where
  stars : ∀ v, (M.graph.induce (I.star v : Set α)).Connected
  without : ∀ x, (M.graph.induce {z | z ≠ x}).Connected

def Contact (M : Medial I) (S : Finset α) (x : α) : Prop :=
  x ∈ S ∧ ∃ z ∉ S, M.graph.Adj x z

lemma Locality.contacts (h : M.Locality) (hs : M.Disk S) (hm : 1 < S.card) :
    ∃ x, M.Contact S x ∧ ∃ y, M.Contact S y ∧ y ≠ x := by
  obtain ⟨z,hz⟩ := hs.compl.nonempty
  have hn := Finset.mem_compl.mp hz
  have aux (a : α) (ha : a ∈ S) : ∃ x, M.Contact S x ∧ x ≠ a := by
    obtain ⟨x,hx,hxa⟩ : ∃ x ∈ S, x ≠ a := by
      by_contra! h'
      have hs' : S ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (h' x hx)
      have := Finset.card_le_card hs'
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨b,hb,hbs,c,_,hcs,he⟩ :=
      crossing (h.without a) S hxa (show z ≠ a from fun he => hn (he.symm ▸ ha)) hx hn
    exact ⟨b,⟨hbs,c,hcs,he⟩,hb⟩
  obtain ⟨a,ha⟩ := hs.nonempty
  obtain ⟨x,hx,_⟩ := aux a ha
  exact ⟨x,hx,aux x hx.1⟩

lemma Locality.contact_star (h : M.Locality) (v : V) (hv : v ∈ I.boundary S) :
    ∃ x, M.Contact S x ∧ x ∈ I.star v := by
  obtain ⟨⟨a,ha,has⟩,b,hb,hbs⟩ := I.mem_boundary.mp hv
  obtain ⟨x,hx,hxs,y,_,hys,he⟩ := crossing (h.stars v) S ha hb has hbs
  exact ⟨x,⟨hxs,y,hys,he⟩,hx⟩

lemma Locality.boundary (h : M.Locality) (hc : Component M.graph S X) :
    I.boundary X ⊆ I.boundary S := by
  intro v hv
  obtain ⟨⟨a,ha,hax⟩,b,hb,hbx⟩ := I.mem_boundary.mp hv
  by_contra hn
  have hh := I.interior_of_support (I.mem_support.mpr ⟨a,ha,hc.subset hax⟩) hn
  exact hbx (hc.contains (I.mem_interior.mp hh) (h.stars v) ha hax hb)

lemma Tripod.disks (h : M.Tripod X Y) : M.Disk X ∧ M.Disk Y := by
  have hh (e : α) : ¬(e ∈ X ∧ e ∈ Y) :=
    fun he => Finset.disjoint_left.mp h.disjoint he.1 he.2
  have hl : Xᶜ = Y ∪ (X ∪ Y)ᶜ := by
    ext e
    simp only [Finset.mem_compl, Finset.mem_union]
    exact (by have := hh e; tauto)
  have hr : Yᶜ = X ∪ (X ∪ Y)ᶜ := by
    ext e
    simp only [Finset.mem_compl, Finset.mem_union]
    exact (by have := hh e; tauto)
  exact ⟨⟨h.left,by rw [hl]; exact h.yo.connected h.right h.outside⟩,
    ⟨h.right,by rw [hr]; exact h.xo.connected h.left h.outside⟩⟩

lemma Locality.split {D : G.TreeDecomposition} (h : M.Locality)
    (L : I.Locations D) (hs : M.Disk S) (hm : 1 < S.card)
    (r : D.ι) (hr : I.boundary S ⊆ D.bag r) :
    ∃ (t : D.ι) (A B : Finset α), A ∪ B = S ∧ M.Tripod A B ∧
      I.boundary A ⊆ D.bag t ∧ I.boundary B ⊆ D.bag t ∧ I.boundary S ⊆ D.bag t := by
  classical
  obtain ⟨t,X,hxs,hst,hxt,⟨x,hx,hxc⟩,y,hy,hyc⟩ :=
    L.split (M.Contact S) (fun _ hx => hx.1) h.contact_star (h.contacts hs hm) r hr
  let C := componentFrom M.graph X x
  have hc : Component M.graph X C := componentFrom_spec M.graph hx
  have hxc' : x ∈ C := mem_componentFrom M.graph hx
  have hcs := hc.subset.trans hxs
  have hy' : y ∈ S \ C :=
    Finset.mem_sdiff.mpr ⟨hyc.1,fun hy' => (Finset.mem_sdiff.mp hy).2 (hc.subset hy')⟩
  let B := componentFrom M.graph (S \ C) y
  have hb : Component M.graph (S \ C) B := componentFrom_spec M.graph hy'
  have hyb : y ∈ B := mem_componentFrom M.graph hy'
  have hbs : B ⊆ S := hb.subset.trans Finset.sdiff_subset
  let A := S \ B
  have hxa : x ∈ A :=
    Finset.mem_sdiff.mpr ⟨hxc.1,fun h => (Finset.mem_sdiff.mp (hb.subset h)).2 hxc'⟩
  have eq : A ∪ B = S := by rw [Finset.union_comm]; exact Finset.union_sdiff_of_subset hbs
  have hbt : I.boundary B ⊆ D.bag t := (h.boundary hb).trans
    ((I.boundary_sdiff _ _).trans (Finset.union_subset ((h.boundary hc).trans hxt) hst))
  refine ⟨t,A,B,eq,?_,(I.boundary_sdiff _ _).trans (Finset.union_subset hbt hst),hbt,hst⟩
  refine ⟨Finset.disjoint_sdiff.symm,hb.relative_exterior hc.connected hs.1 hcs,
    hb.connected,by rw [eq]; exact hs.2,?_,?_,?_⟩
  · obtain ⟨a,ha,hab,b,hb,hbb,he⟩ :=
      crossing hs.1 B hyc.1 hxc.1 hyb (Finset.mem_sdiff.mp hxa).2
    exact ⟨b,Finset.mem_sdiff.mpr ⟨hb,hbb⟩,a,hab,he.symm⟩
  · obtain ⟨z,hz,he⟩ := hxc.2
    rw [eq]
    exact ⟨x,hxa,z,Finset.mem_compl.mpr hz,he⟩
  · obtain ⟨z,hz,he⟩ := hyc.2
    rw [eq]
    exact ⟨y,hyb,z,Finset.mem_compl.mpr hz,he⟩

end Medial
end Planar.Tree
end

-- Planar.TreeDiskTree
section
/-!
# A disk tree from an arbitrary decomposition

The only order hypotheses concern singleton sites and a split into
three pairwise touching connected shores. The remaining construction
uses the decomposition bags and the incidence stars alone.
-/

open SimpleGraph

namespace Planar.Tree.Medial

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [DecidableEq V]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {X Y : Finset α} {D : G.TreeDecomposition}

structure Geometry (M : Medial I) : Prop extends M.Locality where
  tips : ∀ e, M.order {e} ≤ 2
  total : ∀ X Y, M.Tripod X Y → M.order X + M.order Y + M.order (X ∪ Y) ≤
    2 * (I.boundary X ∪ I.boundary Y ∪ I.boundary (X ∪ Y)).card + 2

/-- A rooted branch with no mass restriction. -/
inductive Branch (M : Medial I) (K : ℕ) : Finset α → Prop
  | leaf {e : α} : M.Disk {e} → M.order {e} ≤ pinLimit K → Branch M K {e}
  | fork {A B : Finset α} : Branch M K A → Branch M K B → M.Disk (A ∪ B) →
      M.Fork K A B (A ∪ B)ᶜ → Branch M K (A ∪ B)

lemma Geometry.fork (g : M.Geometry) (h : M.Tripod X Y)
    {B : Finset V} (hb : B.card ≤ K) (hx : I.boundary X ⊆ B)
    (hy : I.boundary Y ⊆ B) (hu : I.boundary (X ∪ Y) ⊆ B) :
    M.Fork K X Y (X ∪ Y)ᶜ := by
  have hh := (Finset.card_le_card (Finset.union_subset (Finset.union_subset hx hy) hu)).trans hb
  refine ⟨h.disjoint,?_,?_,?_,by rw [I.boundary_compl]; exact hh,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hv hc =>
      Finset.mem_compl.mp hc (Finset.mem_union_right _ hv)
  · exact Finset.disjoint_left.mpr fun _ hc hv =>
      Finset.mem_compl.mp hc (Finset.mem_union_left _ hv)
  · exact sup_compl_eq_top
  · rw [M.compl]
    have := g.total _ _ h
    omega

omit [DecidableEq V] in
lemma Tripod.smaller (h : M.Tripod X Y) :
    X.card < (X ∪ Y).card ∧ Y.card < (X ∪ Y).card := by
  obtain ⟨x,hx⟩ := h.disks.1.nonempty
  obtain ⟨y,hy⟩ := h.disks.2.nonempty
  constructor
  · exact Finset.card_lt_card ⟨Finset.subset_union_left,fun hs =>
      Finset.disjoint_left.mp h.disjoint (hs (Finset.mem_union_right _ hy)) hy⟩
  · exact Finset.card_lt_card ⟨Finset.subset_union_right,fun hs =>
      Finset.disjoint_left.mp h.disjoint hx (hs (Finset.mem_union_left _ hx))⟩

lemma Geometry.branch (g : M.Geometry) (hk : 2 ≤ pinLimit K)
    (L : I.Locations D) (hw : ∀ i, (D.bag i).card ≤ K)
    {S : Finset α} (hs : M.Disk S) (r : D.ι) (hr : I.boundary S ⊆ D.bag r) :
    M.Branch K S := by
  by_cases hm : 1 < S.card
  · obtain ⟨t,A,B,he,hf,ha,hb,hu⟩ := g.split L hs hm r hr
    have hla : A.card < S.card := he ▸ hf.smaller.1
    have hlb : B.card < S.card := he ▸ hf.smaller.2
    have hA := g.branch hk L hw hf.disks.1 t ha
    have hB := g.branch hk L hw hf.disks.2 t hb
    rw [← he] at hs hu ⊢
    exact .fork hA hB hs (g.fork hf (hw t) ha hb hu)
  · have := Finset.card_pos.mpr hs.nonempty
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    rw [he] at hs ⊢
    exact .leaf hs ((g.tips e).trans hk)
termination_by S.card

omit [DecidableEq V] in
lemma Locality.singleton (h : M.Locality) (e : α) : M.Disk {e} := by
  constructor
  · rw [Finset.coe_singleton]
    exact { preconnected := Preconnected.of_subsingleton, nonempty := ⟨⟨e,rfl⟩⟩ }
  · have eq : (↑(({e} : Finset α)ᶜ) : Set α) = {z | z ≠ e} := by ext; simp
    rw [eq]
    exact h.without e

lemma Geometry.initial (g : M.Geometry) (hk : 2 ≤ pinLimit K)
    (L : I.Locations D) (hw : ∀ i, (D.bag i).card ≤ K) (e : α) :
    M.Branch K ({e} : Finset α)ᶜ := by
  refine g.branch hk L hw (g.singleton e).compl (L.node e) ?_
  rw [I.boundary_compl]
  intro v hv
  obtain ⟨⟨x,hx,he⟩,_⟩ := I.mem_boundary.mp hv
  exact L.covers _ _ (Finset.mem_singleton.mp he ▸ hx)

end Planar.Tree.Medial
end

-- Planar.TreeCentroid
section
/-!
# Centering an existence tree

Starting with a leaf, descend into a branch carrying more than half
of the mass. Its complement always has an outward orientation.
The descent terminates because no leaf is heavy.
-/

open SimpleGraph

namespace Planar.Tree.Medial

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [DecidableEq V]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {R : I.Representatives}
    {K : ℕ} {W : Finset V} {X A B C : Finset α}

lemma Branch.disk (h : M.Branch K X) : M.Disk X := by
  cases h with
  | leaf hd _ => exact hd
  | fork _ _ hd _ => exact hd

lemma Branch.outward (h : M.Branch K X) (hm : 2 * R.mass W X ≤ W.card) :
    M.Outward R K W X := by
  induction h with
  | leaf hd hp => exact .leaf hd hm hp
  | @fork A B ha hb hd hf ia ib =>
    have h₁ : R.mass W A ≤ R.mass W (A ∪ B) := R.mass_mono W Finset.subset_union_left
    have h₂ : R.mass W B ≤ R.mass W (A ∪ B) := R.mass_mono W Finset.subset_union_right
    exact .fork (ia (by omega)) (ib (by omega)) hd hm hf

lemma Fork.opposite (hf : M.Fork K A B C) (ha : M.Disk A)
    (hb : M.Branch K B) (hc : M.Outward R K W C) (hm : W.card < 2 * R.mass W A) :
    M.Outward R K W Aᶜ := by
  have he := hf.rotate.complement
  have hu : 2 * R.mass W (B ∪ C) ≤ W.card := by
    rw [← he]
    have := R.mass_add_compl W A
    omega
  have hb' : R.mass W B ≤ R.mass W (B ∪ C) := R.mass_mono W Finset.subset_union_left
  have hd : M.Disk (B ∪ C) := he ▸ ha.compl
  rw [he]
  refine .fork (hb.outward (by omega)) hc hd hu ?_
  have eq : (B ∪ C)ᶜ = A := by rw [← he, compl_compl]
  rw [eq]
  exact hf.rotate

lemma Branch.center (h : M.Branch K X) (hl : ∀ e, 2 * R.mass W {e} < W.card)
    (hm : W.card < 2 * R.mass W X) (hc : M.Outward R K W Xᶜ) :
    M.ExistenceTree R K W := by
  induction h with
  | @leaf e _ _ => exact False.elim ((hl e).not_ge hm.le)
  | @fork A B ha hb _ hf ia ib =>
    by_cases hA : 2 * R.mass W A ≤ W.card
    · by_cases hB : 2 * R.mass W B ≤ W.card
      · exact ⟨A,B,_,hf,ha.outward hA,hb.outward hB,hc⟩
      exact ib (by omega) (hf.swap.opposite hb.disk ha hc (by omega))
    exact ia (by omega) (hf.opposite ha.disk hb hc (by omega))

theorem Geometry.existence (h : M.Geometry) (hk : 2 ≤ pinLimit K)
    (hl : ∀ e, 2 * R.mass W {e} < W.card) (e : α)
    {D : G.TreeDecomposition} (L : I.Locations D) (hw : ∀ i, (D.bag i).card ≤ K) :
    M.ExistenceTree R K W := by
  apply (h.initial hk L hw e).center hl
  · have := R.mass_add_compl W {e}
    have := hl e
    omega
  · rw [compl_compl]
    exact .leaf (h.singleton e) (hl e).le ((h.tips e).trans hk)

end Planar.Tree.Medial
end

-- Planar.TreePunctured
section
/-!
# Connectivity after deleting a medial site

At each endpoint of an edge, at most one position of the vertex
rotation is removed. Every remaining incident edge lies on the same
rotation arc. For global connectivity it suffices to orient each
surviving edge away from a vertex different from the first endpoint
of the removed edge, then use connectivity after deleting that endpoint.
-/

namespace Planar.Tree.Medial

open Equiv Rotation OMA.S_b2_tcs_0771 Sweep.Medial

section Orbit

variable {D : Type} [Finite D] {σ : Perm D}

lemma arc_away {p : D → Prop} {d a : D} (ha : orb σ a d) (hne : a ≠ d)
    (h : ∀ i, orb σ i d → i ≠ d → σ i ≠ d → (p (σ i) ↔ p i)) :
    p a ↔ p (σ d) := by
  obtain ⟨k,hk⟩ := (orb_iff_nat ..).mp ha
  clear ha
  subst a
  induction k with
  | zero => exact (hne rfl).elim
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply] at hne ⊢
    by_cases he : (σ ^ k) d = d
    · rw [he]
    exact (h _ ((orb_iff_nat ..).mpr ⟨k,rfl⟩) he hne).trans (ih he)

end Orbit

variable {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart] {σ : Perm G.Dart}
    {x : Edge G} {p : Edge G → Prop}

lemma star_away (h : Plane σ)
    (he : ∀ d, site d ≠ x → site (σ d) ≠ x → (p (site (σ d)) ↔ p (site d)))
    {a b : G.Dart} (ha : site a ≠ x) (hb : site b ≠ x)
    (hab : a.toProd.1 = b.toProd.1) : p (site a) ↔ p (site b) := by
  by_cases hm : ∃ d : G.Dart, d.toProd.1 = a.toProd.1 ∧ site d = x
  · obtain ⟨d,hd,hx⟩ := hm
    have step (i : G.Dart) (hi : orb σ i d) (hn : i ≠ d) (hn' : σ i ≠ d) :
        p (site (σ i)) ↔ p (site i) := by
      refine he i (fun hh => hn (site_unique (hh.trans hx.symm) ((h.order ..).mp hi))) ?_
      exact fun hh => hn' (site_unique (hh.trans hx.symm)
        ((h.order ..).mp ((orb σ).trans (orb_apply σ i) hi)))
    have hh (j : G.Dart) (hj : site j ≠ x) (heq : j.toProd.1 = d.toProd.1) :
        p (site j) ↔ p (site (σ d)) :=
      arc_away (p := fun i => p (site i)) ((h.order ..).mpr heq)
        (fun hh => hj (hh.symm ▸ hx)) step
    exact (hh a ha hd.symm).trans (hh b hb (hd.trans hab).symm).symm
  have hn (i : G.Dart) (hi : orb σ i b) : site i ≠ x :=
    fun hx => hm ⟨i,((h.order ..).mp hi).trans hab.symm,hx⟩
  apply Iff.of_eq
  refine orb_const_at (fun i => p (site i)) σ ?_ ((h.order ..).mpr hab)
  intro i hi
  exact propext (he i (hn _ hi) (hn _ ((orb σ).trans (orb_apply σ i) hi)))

omit [Fintype G.Dart] in
lemma orient_away (x e : Edge G) : ∃ d, site d = e ∧ d.toProd.1 ≠ x.val.1 := by
  by_cases hv : e.val.1 = x.val.1
  · refine ⟨(dart e).symm, by simp, ?_⟩
    change e.val.2 ≠ x.val.1
    rw [← hv]
    exact e.property.1.ne.symm
  exact ⟨dart e, site_dart e, hv⟩

lemma away_agree (h : Plane σ)
    (hc : (G.induce {v | v ≠ x.val.1}).Preconnected)
    (he : ∀ d, site d ≠ x → site (σ d) ≠ x → (p (site (σ d)) ↔ p (site d)))
    {a b : Edge G} (ha : a ≠ x) (hb : b ≠ x) : p a ↔ p b := by
  let q (v : Fin n) := ∃ i : G.Dart, i.toProd.1 = v ∧ site i ≠ x ∧ p (site i)
  have hh (i : G.Dart) (hi : site i ≠ x) : q i.toProd.1 ↔ p (site i) := by
    constructor
    · rintro ⟨j,hj,hjx,hp⟩
      exact (star_away h he hjx hi hj).mp hp
    · exact fun hp => ⟨i,rfl,hi,hp⟩
  obtain ⟨i,hi,hix⟩ := orient_away x a
  obtain ⟨j,hj,hjx⟩ := orient_away x b
  rw [← hi,← hj,← hh i (hi ▸ ha),← hh j (hj ▸ hb)]
  let U := {v | v ≠ x.val.1}
  refine Demand.reach_iff (fun z : U => q z.val) ?_ (hc ⟨_,hix⟩ ⟨_,hjx⟩)
  intro v w hvw
  let d : G.Dart := ⟨(v.val,w.val),hvw⟩
  have hd : site d ≠ x := by
    intro he'
    rcases (site_iff d x).mp he' with he' | he'
    · exact v.property (congrArg (fun d : G.Dart => d.toProd.1) he')
    · exact w.property (congrArg (fun d : G.Dart => d.toProd.2) he')
  change q d.toProd.1 ↔ q d.symm.toProd.1
  rw [hh d hd,hh d.symm (by simpa using hd),site_symm]

variable [DecidableRel G.Adj]

def Punctured (x : Edge G) : Finset (Edge G) := ({x} : Finset (Edge G))ᶜ

omit [Fintype G.Dart] in
@[simp] lemma mem_punctured {a : Edge G} : a ∈ Punctured x ↔ a ≠ x := by
  simp [Punctured]

omit [Fintype G.Dart] in
lemma punctured_nonempty (ho : HasOther G) (x : Edge G) : (Punctured x).Nonempty := by
  obtain ⟨y,hy,hn⟩ := ho (dart x)
  let d : G.Dart := ⟨(x.val.1,y),hy⟩
  refine ⟨site d,mem_punctured.mpr ?_⟩
  intro he
  have he' : d = dart x := site_unique (he.trans (site_dart x).symm) rfl
  exact hn (congrArg (fun d : G.Dart => d.toProd.2) he'.symm)

lemma punctured_spans (h : Plane σ) (x : Edge G)
    (hc : (G.induce {v | v ≠ x.val.1}).Preconnected) :
    Sweep.Spans (rims h).edges (Punctured x) := by
  intro C hC hne
  by_contra hn
  obtain ⟨a,ha⟩ := hne
  obtain ⟨b,hb,hb'⟩ := Finset.exists_of_ssubset hC
  refine hb' ((away_agree (p := fun e => e ∈ C) h hc ?_ (mem_punctured.mp (hC.1 ha))
    (mem_punctured.mp hb)).mp ha)
  intro d hd hd'
  by_contra hh
  refine hn ⟨_,(rims h).edge_mem d,?_,?_⟩
  · change ({site d,site (σ d)} : Finset (Edge G)) ⊆ Punctured x
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hd,hd']
  · exact (Demand.split_pair _ _ C).mpr (fun hu => hh hu.symm)

/-- No cut vertex in the original graph ensures every punctured
medial graph is connected. -/
theorem geometry_ofPlane (h : Plane σ) (hn : ∀ x, ∃ y, G.Adj x y)
    (ho : HasOther G) (hc : G.Connected)
    (hb : ∀ u, (G.induce {v | v ≠ u}).Preconnected) : (ofPlane h hn).Geometry := by
  have hr := realizes_ofPlane h hn ho
  refine ⟨⟨?_,?_⟩,singleton_le_ofPlane h hn,fun X Y ht => Radial.orders_le h hc ho hn ht⟩
  · intro v
    refine hr.connected.mpr ⟨(Incidence.ofEdges G hn).nonempty v,?_⟩
    rw [← star_eq h hn v]
    exact (rims h).star_spans v
  · intro x
    have eq : (Punctured x : Set (Edge G)) = {z | z ≠ x} := by ext; simp
    rw [← eq]
    exact hr.connected.mpr ⟨punctured_nonempty ho x,punctured_spans h x (hb _)⟩

end Planar.Tree.Medial
end

-- Planar.TreeDriver
section
/-!
# The candidate driver

The executable loop inspects each stored name at most once per scan.
The matching terminal, when one exists, is marked directly. Every search
uses the current marks for all its gains and minimum-cut projections.
-/

open SimpleGraph

namespace Planar.Tree

structure Driver (N α : Type*) where
  names : List N
  fallback : N
  bar : N → N
  rep : N → Finset α
  test : Finset N → N → Bool
  eligible : N → Bool
  walker : Finset N → Walker α

namespace Driver

variable {V α N : Type*} [Fintype α] [DecidableEq α] [Fintype N] [DecidableEq N]

def succeeds (d : Driver N α) (S : Finset N) (n : N) : Bool :=
  decide (n ∉ S) && d.eligible n && (d.walker S).verify (d.rep n)ᶜ

def find (d : Driver N α) (S : Finset N) : Option N :=
  d.names.find? (d.succeeds S)

def scan (d : Driver N α) : Scan N α where
  bar := d.bar
  close := Marking.close d.test
  query S := (d.find S).map d.rep
  choose S _ := (d.find S).getD d.fallback

def run (d : Driver N α) : ℕ → Finset N → Bool
  | 0, _ => false
  | t + 1, S =>
    let T := Marking.close d.test S
    if d.scan.clash T then true
    else match d.find T with
      | none => false
      | some n => d.run t (insert n T)

def accept (d : Driver N α) : Bool := d.run (Fintype.card N + 1) ∅

theorem execute_eq_scan (d : Driver N α) (t : ℕ) (S : Finset N) :
    d.run t S = d.scan.run t S := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih =>
    rw [run, Scan.run]
    dsimp only [scan]
    cases he : d.find (Marking.close d.test S) with
    | none => rfl
    | some n =>
      simp only [Option.map_some, Option.getD_some, ih]
      rfl

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {I : Incidence G α}
    {M : Medial I} {K : ℕ} {es : Demand.Edges α} {ds : Demand.Charges α}
    {c q : ℤ} {R : I.Representatives} {W : Finset V}
    {A : M.Names R K W N} {P : A.Pins} {S : Finset N} {n : N} {Z : Finset α}
    {d : Driver N α}

structure Valid (d : Driver N α) (P : A.Pins)
    (es : Demand.Edges α) (ds : Demand.Charges α) (c q : ℤ) : Prop where
  names : ∀ n, n ∈ d.names
  bar : d.bar = A.bar
  rep : d.rep = A.rep
  test : Medial.Names.Tests P d.test
  eligible : ∀ n, d.eligible n = true ↔ A.upper n ≠ Finset.univ ∧ M.Disk (A.rep n)
  walker : ∀ S, A.Context S → (d.walker S).Valid M es ds (A.masks S) c q

omit [Fintype N] in
lemma Valid.succeeds_iff (hd : d.Valid P es ds c q) (hp : M.Pricing K es ds c q)
    (ctx : A.Context S) :
    d.succeeds S n = true ↔ A.Terminal S n ∧ M.Built K (A.Direct S) (A.rep n) := by
  simp only [succeeds, Bool.and_eq_true, decide_eq_true_eq, hd.eligible, hd.rep]
  constructor
  · rintro ⟨⟨hn, hu, hdisc⟩, hw⟩
    refine ⟨⟨hn, hu, hdisc⟩, (Medial.Names.built_iff_marked hp).mpr ?_⟩
    exact Medial.Completion.possible_iff.mp
      (((hd.walker S ctx).verify_iff hp ctx.coherent hdisc.2).mp hw)
  · rintro ⟨ht, hb⟩
    refine ⟨⟨ht.unmarked, ht.forbidden, ht.disk⟩,
      ((hd.walker S ctx).verify_iff hp ctx.coherent ht.disk.2).mpr ?_⟩
    exact Medial.Completion.possible_iff.mpr ((Medial.Names.built_iff_marked hp).mp hb)

lemma Valid.absent (hd : d.Valid P es ds c q) (hp : M.Pricing K es ds c q)
    (ctx : A.Context S) (ha : A.Prepared ds) (h : d.scan.query S = none) :
    ¬∃ Z, M.Progress K (A.Direct S) Z := by
  intro he
  obtain ⟨n, ht, hb⟩ := (Medial.Names.progress_iff_terminal hp ctx ha).mp he
  have hn := (hd.succeeds_iff hp ctx).mpr ⟨ht, hb⟩
  have hx : d.names.find? (d.succeeds S) = none := by simpa [scan, find] using h
  have hh := List.find?_eq_none.mp hx n (hd.names n)
  simp [hn] at hh

lemma Valid.present (hd : d.Valid P es ds c q) (hp : M.Pricing K es ds c q)
    (ctx : A.Context S) (h : d.scan.query S = some Z) :
    M.Progress K (A.Direct S) Z ∧ A.Extension S Z (d.scan.choose S Z) := by
  change (d.find S).map d.rep = some Z at h
  cases hfind : d.find S with
  | none => simp [hfind] at h
  | some m =>
    have heq : A.rep m = Z := by simpa [hfind, hd.rep] using h
    have hu : d.succeeds S m = true := List.find?_some hfind
    obtain ⟨ht, hb⟩ := (hd.succeeds_iff hp ctx).mp hu
    subst Z
    have hchoose : d.scan.choose S (A.rep m) = m := by simp [scan, hfind]
    rw [hchoose]
    exact ⟨ht.progress ctx.ready hb, ht.extension ctx.ready⟩

variable [DecidableRel G.Adj]

theorem Valid.scan_valid (hd : d.Valid P es ds c q) (hp : M.Pricing K es ds c q)
    (ha : A.Prepared ds) (hm : M.Ordinary) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W) : d.scan.Valid A A.Closed := by
  apply hd.test.valid hm.toCoherent _ hd.bar rfl
  · intro S hs hn hq
    exact hd.absent hp ⟨hm, hk, hb, hs, hn⟩ ha hq
  · intro S Z hs hn hq
    exact (hd.present hp ⟨hm, hk, hb, hs, hn⟩ hq).1
  · intro S Z hs hn hq _
    exact (hd.present hp ⟨hm, hk, hb, hs, hn⟩ hq).2

/-- Acceptance supplies a local decomposition certificate. When the input
graph is small, existence of a disk tree forces acceptance. -/
theorem Valid.checks (hd : d.Valid P es ds c q) (hp : M.Pricing K es ds c q)
    (ha : A.Prepared ds) (hm : M.Ordinary) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W) (he : Small G K → M.ExistenceTree R K W) :
    Checks G K W d.accept := by
  rw [accept, execute_eq_scan]
  exact checks_of_scan (hd.scan_valid hp ha hm hk hb) hm.toCoherent hk hb he

end Driver
end Planar.Tree
end

-- Planar.TreeOuter
section
/-!
# Outer reduction at capacity K

A bag of size at most `K` passes immediately. Among bags of size
`K+1`, a balance violation also passes immediately. All remaining
bags use the representative driver. The coarse decomposition itself
can be furnished by a successful recursive call on one fewer vertex.

The assumptions in `Implementation` identify the unspecialized pieces
of the construction. In particular it uses an actual gain routine and
its correctness statement, and it asks for the geometric existence
tree only on yes instances.
-/

open SimpleGraph

namespace Planar.Tree.Outer

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Incidence G α} {M : Medial I}
    {R : I.Representatives} {K : ℕ} {W : Finset V}
    {es : Demand.Edges α} {ds : Demand.Charges α} {c q : ℤ}

def checkBag (K : ℕ) (balanced solve : Finset V → Bool) (W : Finset V) : Bool :=
  if W.card ≤ K then true else if balanced W then solve W else true

def check (K : ℕ) (balanced solve : Finset V → Bool) (bags : List (Finset V)) : Bool :=
  bags.all (checkBag K balanced solve)

/-- Different candidates may have different sets and numbers of names. -/
structure Realization (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (es : Demand.Edges α) (ds : Demand.Charges α) (c q : ℤ) (b : Bool) where
  N : Type
  [finite : Fintype N]
  [decEq : DecidableEq N]
  names : M.Names R K W N
  pins : names.Pins
  prepared : names.Prepared ds
  driver : Driver N α
  valid : driver.Valid pins es ds c q
  result : driver.accept = b

/-- Sufficient graph, geometric and algorithmic assumptions for the
coarse-decomposition decision at a large threshold. -/
structure Implementation (M : Medial I) (R : I.Representatives) (K : ℕ)
    (es : Demand.Edges α) (ds : Demand.Charges α) (c q : ℤ)
    (balanced solve : Finset V → Bool) : Prop where
  large : 2040 ≤ K
  ordinary : M.Ordinary
  pricing : M.Pricing K es ds c q
  balance : ∀ W, W.card = K + 1 → (balanced W = true ↔ R.Balanced M.order (K / 2) W)
  tree : ∀ W, W.card = K + 1 → R.Balanced M.order (K / 2) W →
    Small G K → M.ExistenceTree R K W
  algorithm : ∀ W, W.card = K + 1 → R.Balanced M.order (K / 2) W →
    Nonempty (Realization M R K W es ds c q (solve W))

variable {balanced solve : Finset V → Bool} {bags : List (Finset V)}

theorem Implementation.bag (h : Implementation M R K es ds c q balanced solve)
    (hw : W.card ≤ K + 1) : Checks G K W (checkBag K balanced solve W) := by
  by_cases hs : W.card ≤ K
  · exact ⟨fun _ => .of_card_le hs, fun _ => by simp [checkBag, hs]⟩
  have he : W.card = K + 1 := by omega
  by_cases hb : balanced W = true
  · have hb' := (h.balance W he).mp hb
    obtain ⟨D⟩ := h.algorithm W he hb'
    let _ := D.finite
    let _ := D.decEq
    rw [checkBag, if_neg hs, if_pos hb, ← D.result]
    exact D.valid.checks h.pricing D.prepared h.ordinary h.large (balanced_pin hw hb')
      (h.tree W he hb')
  · have hu := mt (h.balance W he).mpr hb
    exact ⟨fun _ => candidate_of_unbalanced hw hu, fun _ => by simp [checkBag, hs, hb]⟩

/-- There may be duplicate bags in the supplied list. Its order is irrelevant. -/
theorem Implementation.correct (h : Implementation M R K es ds c q balanced solve)
    (D : G.TreeDecomposition) (hc : ∀ i, D.bag i ∈ bags)
    (hs : ∀ B ∈ bags, B.card ≤ K + 1) :
    check K balanced solve bags = true ↔ Small G K := by
  rw [check, List.all_eq_true]
  constructor
  · intro ht
    exact (small_iff_candidates D).mpr (fun i => (h.bag (hs _ (hc i))).1 (ht _ (hc i)))
  · intro hg B hb
    exact (h.bag (hs B hb)).2 hg

section Iteration

variable {n : ℕ} {H : SimpleGraph (Fin (n + 1))} [DecidableRel H.Adj]
    {J : Incidence H α} {M' : Medial J} {R' : J.Representatives}
    {balance' solve' : Finset (Fin (n + 1)) → Bool}
    {v : Fin (n + 1)} {smallBags : List (Finset (Fin n))}

def liftBag (v : Fin (n + 1)) (B : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert v (B.map v.succAboveEmb)

def compress (K : ℕ) (balanced solve : Finset (Fin (n + 1)) → Bool)
    (v : Fin (n + 1)) (bags : List (Finset (Fin n))) : Bool :=
  check K balanced solve (bags.map (liftBag v))

@[simp] lemma liftBag_card (v : Fin (n + 1)) (B : Finset (Fin n)) :
    (liftBag v B).card = B.card + 1 := by
  have hn : v ∉ B.map v.succAboveEmb := by
    intro hv
    obtain ⟨x, _, he⟩ := Finset.mem_map.mp hv
    exact Fin.succAbove_ne v x he
  rw [liftBag, Finset.card_insert_of_notMem hn, Finset.card_map]

theorem Implementation.compress (h : Implementation M' R' K es ds c q balance' solve')
    (D : (eraseVertex H v).TreeDecomposition) (hc : ∀ i, D.bag i ∈ smallBags)
    (hs : ∀ B ∈ smallBags, B.card ≤ K) :
    Outer.compress K balance' solve' v smallBags = true ↔ Small H K := by
  apply h.correct (insertVertex v D)
  · intro i
    exact List.mem_map.mpr ⟨D.bag i, hc i, rfl⟩
  · intro U hu
    obtain ⟨B, hb, rfl⟩ := List.mem_map.mp hu
    rw [liftBag_card]
    exact Nat.add_le_add_right (hs B hb) _

/-- An empty optional result means the smaller instance failed. -/
def recurse (K : ℕ) (balanced solve : Finset (Fin (n + 1)) → Bool)
    (v : Fin (n + 1)) : Option (List (Finset (Fin n))) → Bool
  | none => false
  | some bags => compress K balanced solve v bags

def CorrectSubproblem (H : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) (K : ℕ) :
    Option (List (Finset (Fin n))) → Prop
  | none => ¬Small (eraseVertex H v) K
  | some bags => (∃ D : (eraseVertex H v).TreeDecomposition, ∀ i, D.bag i ∈ bags) ∧
      ∀ B ∈ bags, B.card ≤ K

theorem Implementation.recurse (h : Implementation M' R' K es ds c q balance' solve')
    {r : Option (List (Finset (Fin n)))} (hr : CorrectSubproblem H v K r) :
    Outer.recurse K balance' solve' v r = true ↔ Small H K := by
  cases r with
  | none =>
    have hn : ¬Small H K := fun hh => hr (hh.erase v)
    simp [Outer.recurse, hn]
  | some bags =>
    obtain ⟨⟨D, hc⟩, hs⟩ := hr
    exact h.compress D hc hs

end Iteration
end Planar.Tree.Outer
end

-- Planar.TreeStrokeScan
section
/-!
# Scanning triples of compatible walk entries

The left, right and middle tables use different exclusions. The four
choices of labels at the reference site are encoded by values in
{0,1} for the first form and {0,-1} for the second form.
-/

namespace Planar.Tree.Radial.Stroke

open Arcs

variable {E α ρ : Type*} [Fintype E] [DecidableEq α] {A : Arcs E α} {B : Arcs E ρ}
    {K : ℕ} {P Q T : List (Finset α)} {s : Finset α → α}
    {w : α → E → ℤ} {a b c : E → ℤ} {x y : ρ} {r t : ℤ}

def consistent (s : Finset α → α) (P Q T : List (Finset α))
    (X Y Z : Finset α) (r t : ℤ) : Bool :=
  equation s P X Z r 0 && equation s Q Y Z t 0 && equation s T X Y (r - t) 1

structure Budget (K l m n : ℕ) : Prop where
  left : l + n ≤ 2 * lowLimit K
  right : m + n ≤ 2 * lowLimit K
  union : l + m ≤ 2 * lowLimit K
  total : l + m + n ≤ 2 * K + 1

instance (K l m n : ℕ) : Decidable (Budget K l m n) :=
  decidable_of_iff (l + n ≤ 2 * lowLimit K ∧ m + n ≤ 2 * lowLimit K ∧
    l + m ≤ 2 * lowLimit K ∧ l + m + n ≤ 2 * K + 1)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
      fun h => ⟨h.left,h.right,h.union,h.total⟩⟩

lemma Budget.mono {l m n l' m' n'} (h : Budget K l m n)
    (hl : l' ≤ l) (hm : m' ≤ m) (hn : n' ≤ n) : Budget K l' m' n' := by
  obtain ⟨_,_,_,_⟩ := h
  constructor <;> omega

structure Witness (A : Arcs E α) (B : Arcs E ρ) (K : ℕ) (s : Finset α → α)
    (w : α → E → ℤ) (P Q T : List (Finset α))
    (x y : ρ) (a b c : E → ℤ) (r t : ℤ) : Prop where
  distinct : x ≠ y
  first : B.Flow a x y
  second : B.Flow b x y
  third : B.Flow c x y
  avoids₁ : Allows (both A P T) a
  avoids₂ : Allows (both A Q T) b
  avoids₃ : Allows (both A P Q) c
  lengths : Budget K (size a) (size b) (size c)
  equations : let sig := signature (samples s P Q T) w
              consistent s P Q T (sig a) (sig b) (sig c) r t = true

variable [DecidableEq ρ]

def pass (K : ℕ) (s : Finset α → α) (P Q T : List (Finset α)) :
    Record ρ α → Record ρ α → Record ρ α → Bool
  | (l,x,y,X), (m,u,v,Y), (n,i,j,Z) =>
    decide (x = u ∧ x = i ∧ y = v ∧ y = j ∧ x ≠ y ∧ Budget K l m n) &&
      [0,1].any fun r => [0,-1].any fun t => consistent s P Q T X Y Z r t

variable [Fintype ρ]

def scan (A : Arcs E α) (B : Arcs E ρ) (K : ℕ) (s : Finset α → α)
    (w : α → E → ℤ) (P Q T : List (Finset α)) : Bool :=
  let U := samples s P Q T
  let bound := 2 * K + 1
  let left := table B U w (both A P T) bound
  let right := table B U w (both A Q T) bound
  let middle := table B U w (both A P Q) bound
  decide (∃ i ∈ left, ∃ j ∈ right, ∃ k ∈ middle, pass K s P Q T i j k = true)

theorem scan_sound (h : scan A B K s w P Q T = true) :
    ∃ x y a b c r t, Witness A B K s w P Q T x y a b c r t := by
  simp only [scan, decide_eq_true_eq] at h
  obtain ⟨⟨l,x,y,X⟩,hl,⟨m,u,v,Y⟩,hm,⟨n,i,j,Z⟩,hn,hp⟩ := h
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hp
  obtain ⟨⟨rfl,rfl,rfl,rfl,hd,hk⟩,r,_,t,_,he⟩ := hp
  obtain ⟨a,ha,h₁,h₁',rfl⟩ := layer_sound (mem_table.mp hl).2
  obtain ⟨b,hb,h₂,h₂',rfl⟩ := layer_sound (mem_table.mp hm).2
  obtain ⟨c,hc,h₃,h₃',rfl⟩ := layer_sound (mem_table.mp hn).2
  exact ⟨x,y,a,b,c,r,t,hd,ha,hb,hc,h₁,h₂,h₃,hk.mono h₁' h₂' h₃',he⟩

theorem Witness.complete (h : Witness A B K s w P Q T x y a b c r t)
    (fa : B.Forest a) (fb : B.Forest b) (fc : B.Forest c)
    (hr : r = 0 ∨ r = 1) (ht : t = 0 ∨ t = -1) :
    scan A B K s w P Q T = true := by
  let U := samples s P Q T
  have hh := h.lengths.total
  have ha := layer_complete h.first h.avoids₁ fa U w
  have hb := layer_complete h.second h.avoids₂ fb U w
  have hc := layer_complete h.third h.avoids₃ fc U w
  simp only [scan, decide_eq_true_eq]
  refine ⟨_,mem_table.mpr ⟨by omega,ha⟩,_,mem_table.mpr ⟨by omega,hb⟩,
    _,mem_table.mpr ⟨by omega,hc⟩,?_⟩
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  exact ⟨⟨trivial,trivial,trivial,trivial,h.distinct,h.lengths⟩,
    r,by simp [hr],t,by simp [ht],h.equations⟩

end Planar.Tree.Radial.Stroke
end

-- Planar.TreeStrokeCorrect
section
/-!
# Correctness of the three-walk test

Any accepted triple yields three low supports satisfying the pin and
mixed-star bounds. Conversely a connected triangle has three acyclic
flows that pass the test. The accepting supports need not be disjoint.
-/

namespace Planar.Tree.Radial.Stroke

open Arcs SimpleGraph Medial

variable {V E α ρ : Type*} [Fintype E] [DecidableEq α] {A : Arcs E α} {B : Arcs E ρ}
    {K : ℕ} {P Q T : List (Finset α)} {s : Finset α → α}
    {w : α → E → ℤ} {a b c : E → ℤ} {x y : ρ} {r t : ℤ}
    {p q : α → ℤ} {root : α}

lemma tests_iff (hw : Ground A w root)
    (hp : A.gradient p = a - c) (hq : A.gradient q = b - c)
    (hr : p root = r) (ht : q root = t) :
    let sig := signature (samples s P Q T) w
    consistent s P Q T (sig a) (sig b) (sig c) r t = true ↔
      (∀ U ∈ P, p (s U) % 2 = 0) ∧ (∀ U ∈ Q, q (s U) % 2 = 0) ∧
        ∀ U ∈ T, (p - q) (s U) % 2 = 1 := by
  have h₁ (U) (hu : U ∈ P) : s U ∈ samples s P Q T :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (by simp [hu]))
  have h₂ (U) (hu : U ∈ Q) : s U ∈ samples s P Q T :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (by simp [hu]))
  have h₃ (U) (hu : U ∈ T) : s U ∈ samples s P Q T :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (by simp [hu]))
  have hd : (p - q) root = r - t := by rw [Pi.sub_apply,hr,ht]
  simp only [consistent, Bool.and_eq_true, hw.equation hp hr h₁, hw.equation hq ht h₂,
    hw.equation (sub_potential hp hq) hd h₃, and_assoc]

variable [Fintype V] [DecidableEq V] [Fintype α] [Fintype ρ] {G : SimpleGraph V}
    {I : Incidence G α} {M : Medial I} {X Y : Finset α}

def Supports (M : Medial I) (K : ℕ) (P Q T : List (Finset α)) : Prop :=
  ∃ X Y Z, M.Low K X ∧ M.Low K Y ∧ M.Low K Z ∧
    X ⊆ (joinMasks P)ᶜ ∧ Y ⊆ (joinMasks Q)ᶜ ∧ joinMasks T ⊆ Z ∧
    Z ⊆ X ∪ Y ∧ (I.boundary X ∪ I.boundary Y ∪ I.boundary Z).card ≤ K

theorem Witness.supports (h : Witness A B K s w P Q T x y a b c r t)
    (hd : A.Dual B) (hc : Contacts M A) (hw : Ground A w root)
    (hP : Pins M s P) (hQ : Pins M s Q) (hT : Pins M s T) : Supports M K P Q T := by
  obtain ⟨p,hp,hr⟩ := potential hd h.first h.third root r
  obtain ⟨q,hq,ht⟩ := potential hd h.second h.third root t
  obtain ⟨hx,hy,hz⟩ := (tests_iff hw hp hq hr ht (P := P) (Q := Q) (T := T)
    (s := s)).mp h.equations
  obtain ⟨ha,ha'⟩ := allows_both.mp h.avoids₁
  obtain ⟨hb,hb'⟩ := allows_both.mp h.avoids₂
  obtain ⟨hc₁,hc₂⟩ := allows_both.mp h.avoids₃
  have hu := sub_potential hp hq
  refine ⟨oddSites p,oddSites q,oddSites (p - q),low_oddSites hc hp h.lengths.left,
    low_oddSites hc hq h.lengths.right,low_oddSites hc hu h.lengths.union,?_,?_,?_,
    oddSites_sub p q,stars_oddSites hc hp hq h.lengths.total⟩
  · intro v hv
    apply Finset.mem_compl.mpr
    intro hm
    have hh := hP.propagate hc ha hc₁ hp hx v hm
    rw [mem_oddSites] at hv
    omega
  · intro v hv
    apply Finset.mem_compl.mpr
    intro hm
    have hh := hQ.propagate hc hb hc₂ hq hy v hm
    rw [mem_oddSites] at hv
    omega
  · intro v hv
    exact mem_oddSites.mpr (hT.propagate hc ha' hb' hu hz v hv)

omit [Fintype ρ] in
lemma budget (hc : Contacts M A) (hx : M.Low K X) (hy : M.Low K Y)
    (ht : M.Triangle K X Y) :
    Budget K (size (A.leftFlow X Y)) (size (A.rightFlow X Y)) (size (A.middleFlow X Y)) := by
  obtain ⟨hl,hr,hu⟩ := A.size_pairs ht.disjoint
  rw [hc.order] at hl hr hu
  have hh := ht.mixed
  have hz := ht.low
  unfold Medial.Low at hx hy hz
  constructor <;> omega

variable [DecidableEq ρ] [Nonempty ρ]

theorem complete (hd : A.Dual B) (hc : Contacts M A) (hw : Ground A w root)
    (hP : Pins M s P) (hQ : Pins M s Q) (hT : Pins M s T)
    (hx : M.Low K X) (hy : M.Low K Y) (ht : M.Triangle K X Y)
    (hu : X ⊆ (joinMasks P)ᶜ) (hv : Y ⊆ (joinMasks Q)ᶜ) (hz : joinMasks T ⊆ X ∪ Y) :
    scan A B K s w P Q T = true := by
  let a := A.leftFlow X Y
  let b := A.rightFlow X Y
  let c := A.middleFlow X Y
  let p := bit X
  let q := -bit Y
  have hh : B.Triple a b c := hc.triple hd ht
  obtain ⟨i,j,hne,fa,fb,fc⟩ := hh.flows
  have hp : A.gradient p = a - c := (A.left_sub_middle X Y).symm
  have hq : A.gradient q = b - c := by
    change A.gradient (-bit Y) = A.rightFlow X Y - A.middleFlow X Y
    rw [A.right_sub_middle ht.disjoint]
    funext e
    simp only [gradient, cut, Pi.neg_apply]
    omega
  have px (v) (hm : v ∈ joinMasks P) : p v = 0 := by
    have hh : v ∉ X := fun he => Finset.mem_compl.mp (hu he) hm
    simp [p,bit,hh]
  have qy (v) (hm : v ∈ joinMasks Q) : q v = 0 := by
    have hh : v ∉ Y := fun he => Finset.mem_compl.mp (hv he) hm
    simp [q,bit,hh]
  have pz (v) (hm : v ∈ joinMasks T) : (p - q) v = 1 := by
    rcases Finset.mem_union.mp (hz hm) with h | h
    · simp [p,q,bit,h,Finset.disjoint_left.mp ht.disjoint h]
    · simp [p,q,bit,h,Finset.disjoint_left.mp ht.disjoint.symm h]
  have hsep : Separate a c b := by
    intro e
    have hs := hh.separate e
    tauto
  obtain ⟨ap,cp⟩ := avoid_of_constant hp hsep px
  obtain ⟨bq,cq⟩ := avoid_of_constant hq hh.separate.rotate qy
  obtain ⟨az,bz⟩ := avoid_of_constant (sub_potential hp hq) hh.separate pz
  have hc' : Witness A B K s w P Q T i j a b c (p root) (q root) := by
    refine ⟨hne,fa,fb,fc,allows_both.mpr ⟨ap,az⟩,allows_both.mpr ⟨bq,bz⟩,
      allows_both.mpr ⟨cp,cq⟩,budget hc hx hy ht,?_⟩
    refine (tests_iff hw hp hq rfl rfl).mpr ⟨?_,?_,?_⟩
    · exact hP.sample_values (fun v hm => by rw [px v hm]; decide)
    · exact hQ.sample_values (fun v hm => by rw [qy v hm]; decide)
    · exact hT.sample_values (fun v hm => by rw [pz v hm]; decide)
  refine hc'.complete hh.forest hh.rotate.forest hh.rotate.rotate.forest ?_ ?_
  · by_cases h : root ∈ X <;> simp [p,bit,h]
  · by_cases h : root ∈ Y <;> simp [q,bit,h]

end Planar.Tree.Radial.Stroke
end

-- Planar.TreeForkTest
section
/-!
# The fork test in the marking loop

Use the zero pins of the two source names and of the complementary
target. The last of these lists covers exactly the target's lower mask.
The test scans marked pairs and tabulates three families of parity
walks on the radial graph.
-/

namespace Planar.Tree.Radial.Stroke

open Arcs SimpleGraph Medial

variable {V E α ρ N : Type*} [Fintype E] [DecidableEq α] {A : Arcs E α} {B : Arcs E ρ}
    {K : ℕ} {s : Finset α → α} {w : α → E → ℤ} {root : α}

def pick (X : List α) (root : α) (U : Finset α) :=
  (X.find? fun i => decide (i ∈ U)).getD root

lemma pick_mem {X : List α} (hl : ∀ i, i ∈ X) (U : Finset α) (hu : U.Nonempty) :
    pick X root U ∈ U := by
  unfold pick
  cases h : X.find? (fun i => decide (i ∈ U)) with
  | none =>
    obtain ⟨i,hi⟩ := hu
    have hh := List.find?_eq_none.mp h i (hl i)
    simp [hi] at hh
  | some i =>
    have hh := List.find?_some h
    exact of_decide_eq_true hh

variable [Fintype ρ] [DecidableEq ρ]

def fork (A : Arcs E α) (B : Arcs E ρ) (K : ℕ) (s : Finset α → α)
    (w : α → E → ℤ) (zero : N → List (Finset α)) (bar : N → N)
    (S : Finset N) (n : N) : Bool :=
  decide (∃ i ∈ S, ∃ j ∈ S, scan A B K s w (zero i) (zero j) (zero (bar n)) = true)

variable [Fintype V] [DecidableEq V] [Fintype α] {G : SimpleGraph V}
    {I : Incidence G α} {M : Medial I} {R : I.Representatives} {W : Finset V}
    {D : M.Names R K W N}

theorem fork_test [Nonempty ρ] (hd : A.Dual B) (hc : Contacts M A)
    (hw : Ground A w root) (hs : ∀ U, U.Nonempty → s U ∈ U) (P : D.Pins) :
    D.ForkTest (fork A B K s w P.zero D.bar) := by
  have hp (n : N) : Pins M s (P.zero n) :=
    ⟨P.connected n, fun U hu => hs U (induce_connected_iff_walks.mp (P.connected n U hu)).1⟩
  have hl (n : N) : joinMasks (P.zero (D.bar n)) = D.lower n := by
    rw [P.cover, D.upper_bar, compl_compl]
  constructor
  · intro S n h
    obtain ⟨i,hi,j,hj,hscan⟩ := of_decide_eq_true h
    obtain ⟨x,y,a,b,c,r,t,hh⟩ := scan_sound hscan
    obtain ⟨X,Y,Z,hx,hy,hz,hu,hv,ht,he,hk⟩ :=
      hh.supports hd hc hw (hp _) (hp _) (hp _)
    rw [P.cover, compl_compl] at hu hv
    rw [hl] at ht
    exact ⟨X,Y,Z,⟨hx,i,hi,hu⟩,⟨hy,j,hj,hv⟩,hz,ht,he,hk⟩
  · rintro S n X Y ⟨hx,i,hi,hu⟩ ⟨hy,j,hj,hv⟩ ht hz
    refine decide_eq_true ⟨i,hi,j,hj,complete hd hc hw (hp _) (hp _) (hp _) hx hy ht ?_ ?_ ?_⟩
    · rwa [P.cover, compl_compl]
    · rwa [P.cover, compl_compl]
    · rwa [hl]

end Planar.Tree.Radial.Stroke

namespace Planar.Tree.Radial

open OMA.S_b2_tcs_0771 Equiv Rotation Sweep.Medial

variable {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart] [DecidableRel G.Adj]
    {σ : Perm G.Dart} {K : ℕ} {N : Type*}

def planeFork (σ : Perm G.Dart) (L : List G.Dart) (root : Edge G) (K : ℕ)
    (zero : N → List (Finset (Edge G))) (bar : N → N) : Finset N → N → Bool :=
  Stroke.fork (ordinary σ) (radial σ) K (Stroke.pick (L.map site) root)
    (Stroke.paths (ordinary σ) L root) zero bar

theorem plane_fork_test (h : Plane σ) (hc : G.Preconnected) (hn : ∀ x, ∃ y, G.Adj x y)
    (ho : HasOther G) {R : (Incidence.ofEdges G hn).Representatives}
    {W : Finset (Fin n)} {D : (Medial.ofPlane h hn).Names R K W N}
    {L : List G.Dart} (he : ∀ d, d ∈ L) (root : Edge G) (P : D.Pins) :
    D.ForkTest (planeFork σ L root K P.zero D.bar) := by
  let _ : Nonempty G.Dart := ⟨dart root⟩
  let _ : Nonempty (Vertex σ) := ⟨.inl root.val.1⟩
  have hs (x : Edge G) : x ∈ L.map site :=
    List.mem_map.mpr ⟨dart x,he _,site_dart _⟩
  exact Stroke.fork_test (dual h hc hn) (contacts h hn ho)
    (Stroke.paths_ground (ordinary_connected h hc) he) (Stroke.pick_mem hs) P

end Planar.Tree.Radial
end

-- Planar.TreeAssembly
section
/-!
# Assembling the candidate test

All iterations operate on the enumerated rows of the supplied catalog.
The externally supplied decision procedures are the two kinds of cut,
the initialization cut and the marked gain routine with its projection.
-/

open SimpleGraph

namespace Planar.Tree

namespace Radial.Arcs

variable {V E α : Type*} [Fintype E] [DecidableEq α]

def graph (A : Arcs E α) : SimpleGraph α where
  Adj x y := x ≠ y ∧
    ∃ e, (A.tail e = x ∧ A.head e = y) ∨ (A.tail e = y ∧ A.head e = x)
  symm := ⟨fun _ _ ⟨hn,e,he⟩ => ⟨hn.symm,e,he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (A : Arcs E α) : DecidableRel A.graph.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧
    ∃ e, (A.tail e = x ∧ A.head e = y) ∨ (A.tail e = y ∧ A.head e = x)))

variable [Fintype V] [DecidableEq V] [Fintype α] {G : SimpleGraph V}
    {I : Incidence G α} {M : Medial I} {A : Arcs E α}

lemma graph_eq (h : Contacts M A) : A.graph = M.graph := by
  ext x y
  exact ⟨fun he => (h.adjacency x y).mpr he.2,
    fun he => ⟨he.ne,(h.adjacency x y).mp he⟩⟩

end Radial.Arcs

namespace Medial.Catalog

variable {V : Type*} {α : Type} [Fintype α] [DecidableEq α] {K : ℕ} {D : Catalog α}

/-- Swapping bits is total even if the supplied cuts fail their
specification. The exceptional case is ruled out on valid inputs. -/
def complement (n : D.Name K) : D.Name K :=
  if h : n.row.flip ∈ D.rows K then ⟨n.row.flip,h⟩ else n

def zeroPins (n : D.Name K) := n.row.flip.ones

def driver (H : SimpleGraph α) [DecidableRel H.Adj] (n₀ : D.Name K)
    (start : Finset α → ℕ) (fork : Finset (D.Name K) → D.Name K → Bool)
    (walk : Finset (Finset α) → Walker α) : Driver (D.Name K) α where
  names := D.enum K
  fallback := n₀
  bar := complement
  rep n := D.rep n.row
  test := CoverTest.trial D.cost K (D.enum K) complement (fun n => n.row.upper)
    zeroPins (fun n => start n.row.lower) fork
  eligible := eligible H
  walker S := walk (S.image (fun n => n.row.upper))

def solve (D : Catalog α) (H : SimpleGraph α) [DecidableRel H.Adj] (K : ℕ)
    (start : Finset α → ℕ) (fork : Finset (D.Name K) → D.Name K → Bool)
    (walk : Finset (Finset α) → Walker α) : Bool :=
  match D.enum K with
  | [] => false
  | n :: _ => (driver H n start fork walk).accept

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {I : Incidence G α}
    {M : Medial I} {R : I.Representatives} {W : Finset V}
    {es : Demand.Edges α} {ds : Demand.Charges α} {c q : ℤ}
    {start : Finset α → ℕ} {fork : Finset (D.Name K) → D.Name K → Bool}
    {walk : Finset (Finset α) → Walker α}

/-- Minimum of the weighted initialization objective over all
supersets of the prescribed lower mask. -/
structure InitialCost (M : Medial I) (R : I.Representatives) (W : Finset V)
    (start : Finset α → ℕ) : Prop where
  bound : ∀ X Z, X ⊆ Z → start X ≤ 5 * M.order Z + 4 * R.mass W Z
  witness : ∀ X, ∃ Z, X ⊆ Z ∧ 5 * M.order Z + 4 * R.mass W Z ≤ start X

namespace Spec

variable (h : D.Spec M R K W ds)
include h

lemma complement_eq : (complement : D.Name K → D.Name K) = h.names.bar := by
  funext n
  have hh : n.row.flip ∈ D.rows K := (h.bar n).mem
  rw [complement, dif_pos hh]
  rfl

lemma starts (hs : InitialCost M R W start) :
    h.names.Starts (fun n => start n.row.lower) :=
  ⟨fun _ _ => hs.bound _ _,fun _ => hs.witness _⟩

lemma masks (S : Finset (D.Name K)) :
    h.names.masks S = (fun U => U ∈ S.image (fun n => n.row.upper)) := by
  funext U
  exact propext Finset.mem_image.symm

def Walks (h : D.Spec M R K W ds) (walk : Finset (Finset α) → Walker α)
    (es : Demand.Edges α) (c q : ℤ) : Prop :=
  ∀ S, h.names.Context S →
    (walk (S.image (fun n => n.row.upper))).Valid M es ds (h.names.masks S) c q

theorem valid_driver {H : SimpleGraph α} [DecidableRel H.Adj] (he : H = M.graph)
    (hs : InitialCost M R W start) (hf : h.names.ForkTest fork)
    (hw : h.Walks walk es c q) (n : D.Name K) :
    (driver H n start fork walk).Valid h.pins es ds c q := by
  subst H
  refine ⟨mem_enum,h.complement_eq,rfl,?_,eligible_iff,hw⟩
  simp only [driver, h.complement_eq]
  exact Names.tests_of_minima h.pins mem_enum h.cuts (h.starts hs) hf

theorem realization {H : SimpleGraph α} [DecidableRel H.Adj] (he : H = M.graph)
    (hs : InitialCost M R W start) (hf : h.names.ForkTest fork)
    (hw : h.Walks walk es c q) :
    Nonempty (Outer.Realization M R K W es ds c q (D.solve H K start fork walk)) := by
  rw [solve]
  cases hx : D.enum K with
  | nil =>
    have hh := mem_enum (h.zero _ h.first_parts)
    simp [hx] at hh
  | cons n rest =>
    exact ⟨{
      N := D.Name K
      names := h.names
      pins := h.pins
      prepared := h.prepared
      driver := driver H n start fork walk
      valid := h.valid_driver he hs hf hw n
      result := rfl
    }⟩

end Spec
end Medial.Catalog
end Planar.Tree
end

-- Planar.TreeAlgorithm
section
/-!
# The outer decision procedure for a fixed plane graph

The balance check and the fork search both use the same radial graph.
The caller supplies a list of the darts, a root site, the connected
partitions, cut solvers and a routine for searching for gains with
a fixed set of marked upper masks.
-/

namespace Planar.Tree

open SimpleGraph OMA.S_b2_tcs_0771 Equiv Rotation

structure Routines (V α : Type) where
  partitions : Finset V → List (List (Finset α))
  cut : Finset α → Finset α → ℕ
  price : Finset α → Finset α → Finset α
  initial : Finset V → Finset α → ℕ
  walker : Finset V → Finset (Finset α) → Walker α

namespace Routines

open Medial

variable {V α : Type} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {R : I.Representatives}
    {K : ℕ} {W : Finset V} {es : Demand.Edges α} {ds : Demand.Charges α}
    {c q : ℤ} {D : Routines V α}

def catalog (D : Routines V α) (W : Finset V) : Catalog α :=
  ⟨D.partitions W,D.cut,D.price⟩

def Tight (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V) : Prop :=
  W.card = K + 1 ∧ R.Balanced M.order (K / 2) W

structure Valid (D : Routines V α) (M : Medial I) (R : I.Representatives) (K : ℕ)
    (es : Demand.Edges α) (ds : Demand.Charges α) (c q : ℤ) : Prop where
  parts : ∀ W, Tight M R K W → M.Partitions R K W (D.partitions W)
  order : CoverTest.Cuts M.order (lowLimit K) D.cut
  minimum : ∀ X Y, X ⊆ Y → (Sweep.raw ds).MinOn X Y (D.price X Y)
  starts : ∀ W, Tight M R K W → Catalog.InitialCost M R W (D.initial W)
  walks : ∀ W, Tight M R K W →
    ∀ h : (D.catalog W).Spec M R K W ds, h.Walks (D.walker W) es c q

theorem Valid.spec (h : D.Valid M R K es ds c q) (hp : M.Pricing K es ds c q)
    (ht : Tight M R K W) : (D.catalog W).Spec M R K W ds :=
  ⟨h.parts _ ht,h.order,h.minimum,fun _ _ => hp.priority_order⟩

end Routines

namespace Outer

open Medial Routines Radial

variable {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart] [DecidableRel G.Adj]
    {σ : Perm G.Dart} {K : ℕ} {hn : ∀ x, ∃ y, G.Adj x y}
    {L : List G.Dart} {root : Edge G} {R : (Incidence.ofEdges G hn).Representatives}
    {D : Routines (Fin n) (Edge G)}

def planeSolve (σ : Perm G.Dart) (L : List G.Dart) (root : Edge G)
    (D : Routines (Fin n) (Edge G)) (K : ℕ) (W : Finset (Fin n)) : Bool :=
  (D.catalog W).solve (ordinary σ).graph K (D.initial W)
    (planeFork σ L root K Catalog.zeroPins Catalog.complement) (D.walker W)

def planeCheck (σ : Perm G.Dart) (L : List G.Dart) (root : Edge G)
    (R : (Incidence.ofEdges G hn).Representatives) (D : Routines (Fin n) (Edge G))
    (K : ℕ) (bags : List (Finset (Fin n))) : Bool :=
  check K (balance (ordinary σ) (radial σ) L root R K) (planeSolve σ L root D K) bags

/-- All charges and thresholds are fixed by the input rotation. -/
def PlaneValid (h : Plane σ) (R : (Incidence.ofEdges G hn).Representatives)
    (K : ℕ) (D : Routines (Fin n) (Edge G)) : Prop :=
  let r := Sweep.Medial.rims h
  let t := Sweep.weight K n
  D.Valid (ofPlane h hn) R K r.edges (Sweep.weighted r.edges r.stars t)
    (Sweep.threshold t (lowLimit K)) (Sweep.threshold t ((K : ℤ) + 1))

def HasTrees (M : Medial (Incidence.ofEdges G hn)) (R : (Incidence.ofEdges G hn).Representatives)
    (K : ℕ) : Prop :=
  ∀ W, Tight M R K W → Small G K → M.ExistenceTree R K W

theorem implementation (h : Plane σ) (hc : G.Connected) (ho : HasOther G) (hk : 2040 ≤ K)
    (he : ∀ d, d ∈ L) (root : Edge G) (hd : PlaneValid h R K D)
    (ht : HasTrees (ofPlane h hn) R K) :
    let r := Sweep.Medial.rims h
    let t := Sweep.weight K n
    Implementation (ofPlane h hn) R K r.edges (Sweep.weighted r.edges r.stars t)
      (Sweep.threshold t (lowLimit K)) (Sweep.threshold t ((K : ℤ) + 1))
      (balance (ordinary σ) (radial σ) L root R K) (planeSolve σ L root D K) := by
  have hp := pricing_ofPlane h hn ho K
  refine ⟨hk,ordinary_ofPlane h hn ho hc,hp,?_,fun W hw hb => ht W ⟨hw,hb⟩,?_⟩
  · intro W hw
    exact plane_balance_iff h hc.preconnected hn R he root K W (by omega)
  intro W hw hb
  have hx : Tight (ofPlane h hn) R K W := ⟨hw,hb⟩
  unfold PlaneValid at hd
  dsimp only at hd
  have hh := hd.spec hp hx
  have hf := plane_fork_test h hc.preconnected hn ho he root hh.pins
  rw [← hh.complement_eq] at hf
  exact hh.realization (Arcs.graph_eq (contacts h hn ho)) (hd.starts W hx)
    hf (hd.walks W hx hh)

theorem planeCheck_iff (h : Plane σ) (hc : G.Connected) (ho : HasOther G) (hk : 2040 ≤ K)
    (he : ∀ d, d ∈ L) (root : Edge G) (hd : PlaneValid h R K D)
    (ht : HasTrees (ofPlane h hn) R K)
    {bags : List (Finset (Fin n))} (T : G.TreeDecomposition)
    (hb : ∀ i, T.bag i ∈ bags) (hs : ∀ B ∈ bags, B.card ≤ K+1) :
    planeCheck σ L root R D K bags = true ↔ Small G K :=
  (implementation h hc ho hk he root hd ht).correct T hb hs

end Outer
end Planar.Tree
end

-- Planar.TreeBiconnected
section
/-!
# Discharging the existence-tree condition of the outer test

For the rotation of a graph with no cut vertex the existence tree is
obtained directly from a yes certificate. On the resilient instances
used in the recursive solver, the large size and connectivity premises
provide all additional graph hypotheses.
-/

namespace Planar.Tree.Outer

open SimpleGraph OMA.S_b2_tcs_0771 Equiv Rotation Medial Routines Drawing

variable {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart] [DecidableRel G.Adj]
    {σ : Perm G.Dart} {K : ℕ} {hn : ∀ x, ∃ y, G.Adj x y}
    {L : List G.Dart} {R : (Incidence.ofEdges G hn).Representatives}
    {D : Routines (Fin n) (Edge G)} {W : Finset (Fin n)}

theorem trees_ofPlane (h : Plane σ) (hc : G.Connected) (ho : HasOther G)
    (hb : ∀ u, (G.induce {v | v ≠ u}).Preconnected) (hk : 2040 ≤ K) :
    HasTrees (ofPlane h hn) R K := by
  rintro W ⟨hw,_⟩ ⟨T,ht⟩
  obtain ⟨L⟩ := Incidence.locations_ofEdges hn T
  obtain ⟨v⟩ := hc.nonempty
  have g := geometry_ofPlane h hn ho hc hb
  refine g.existence ?_ ?_ (R.site v) L ht
  · unfold pinLimit lowLimit
    omega
  · intro e
    have := R.edge_mass_le_two W e
    omega

omit [Fintype G.Dart] [DecidableRel G.Adj] in
lemma graph_of_resilient (h : Resilient G) (hn : 4 ≤ n) :
    G.Connected ∧ HasOther G ∧ (∀ u, (G.induce {v | v ≠ u}).Preconnected) := by
  have hcard : 4 ≤ Fintype.card (Fin n) := by simpa
  refine ⟨{ preconnected := Turn.connected h hcard, nonempty := ⟨⟨0,by omega⟩⟩ },?_,?_⟩
  · intro d
    obtain ⟨y,hy,hy',_⟩ := Turn.rich h hcard d.toProd.1 d.toProd.2 d.toProd.2
    exact ⟨y,hy,hy'.symm⟩
  · intro u
    have eq : Drawing.Except u u = {v | v ≠ u} := by ext; simp [Drawing.Except]
    rw [← eq]
    exact joined_iff.mp (h u u)

theorem trees_of_resilient (h : Plane σ) (hg : Resilient G) (hn' : 4 ≤ n) (hk : 2040 ≤ K) :
    HasTrees (ofPlane h hn) R K := by
  obtain ⟨hc,ho,hb⟩ := graph_of_resilient hg hn'
  exact trees_ofPlane h hc ho hb hk

theorem planeSolve_checks (h : Plane σ) (hg : Resilient G) (hk : 2040 ≤ K)
    (he : ∀ d, d ∈ L) (root : Edge G) (hd : PlaneValid h R K D)
    (hw : Tight (ofPlane h hn) R K W) :
    Checks G K W (planeSolve σ L root D K W) := by
  have hn' : 4 ≤ n := by
    have hcard := Finset.card_le_univ W
    rw [Fintype.card_fin,hw.1] at hcard
    omega
  obtain ⟨hc,ho,hb⟩ := graph_of_resilient hg hn'
  have hu := implementation h hc ho hk he root hd (trees_ofPlane h hc ho hb hk)
  obtain ⟨d⟩ := hu.algorithm W hw.1 hw.2
  let _ := d.finite
  let _ := d.decEq
  rw [← d.result]
  exact d.valid.checks hu.pricing d.prepared hu.ordinary hk
    (balanced_pin hw.1.le hw.2) (hu.tree W hw.1 hw.2)

theorem planeCheck_resilient (h : Plane σ) (hg : Resilient G) (hn' : 4 ≤ n) (hk : 2040 ≤ K)
    (he : ∀ d, d ∈ L) (root : Edge G) (hd : PlaneValid h R K D)
    {bags : List (Finset (Fin n))} (T : G.TreeDecomposition)
    (hb : ∀ i, T.bag i ∈ bags) (hs : ∀ B ∈ bags, B.card ≤ K+1) :
    planeCheck σ L root R D K bags = true ↔ Small G K := by
  obtain ⟨hc,ho,hz⟩ := graph_of_resilient hg hn'
  exact planeCheck_iff h hc ho hk he root hd (trees_ofPlane h hc ho hz hk) T hb hs

end Planar.Tree.Outer
end

-- Planar.TreeResiduePath
section
/-!
# Detecting an unbalanced radial walk

The machine keeps the current vertex and a residue modulo the total
candidate mass. A failing row supplies a closed signed flow, with the
same residue, of size at most the length used for the row.
-/

namespace Planar.Tree.Radial.Arcs

open Stack.PathTable

variable {E V : Type} {B : Arcs E V} {w : E → ℤ}
    {x y : V} {m k : ℕ} {a : ℤ}

def residueStep (w : E → ℤ) (m : ℕ) (u : Fin m) (d : E × Bool) (v : Fin m) :=
  cost w d + u.val ≡ v.val [ZMOD (m : ℤ)]

lemma exists_residue (a : ℤ) (hm : 0 < m) : ∃ t : Fin m, a ≡ t.val [ZMOD (m : ℤ)] := by
  have hp : (0 : ℤ) < m := by omega
  have hn := Int.emod_nonneg a hp.ne'
  have hl := Int.emod_lt_of_pos a hp
  refine ⟨⟨(a % m).toNat,by omega⟩,?_⟩
  simp only [Int.toNat_of_nonneg hn]
  exact (Int.mod_modEq _ _).symm

lemma Walk.route (h : B.Walk w x y k a) (hm : 0 < m) :
    ∃ z : Fin m, a ≡ z.val [ZMOD (m : ℤ)] ∧
      B.Route (residueStep w m) (y,⟨0,hm⟩) (x,z) k := by
  induction h with
  | nil => exact ⟨⟨0,hm⟩,.rfl,.nil⟩
  | @cons d y l a h ih =>
    obtain ⟨u,hu,hr⟩ := ih
    obtain ⟨z,hz⟩ := exists_residue (cost w d + a) hm
    exact ⟨z,hz,hr.step (((Int.ModEq.refl _).add hu.symm).trans hz)⟩

abbrev Checkpoint (V : Type) (m k : ℕ) := Fin (k+1) × V × Fin m

def Fails (B : Arcs E V) (w : E → ℤ) {m k : ℕ} (hm : 0 < m)
    (u : Checkpoint V m k) :=
  ¬ Planar.Tree.Radial.Near m u.1.val u.2.2.val ∧
    B.Route (residueStep w m) (u.2.1,⟨0,hm⟩) (u.2.1,u.2.2) u.1.val

lemma exists_fails (h : ¬B.Good w m k) (hm : 0 < m) :
    ∃ u : Checkpoint V m k, B.Fails w hm u := by
  unfold Good at h
  push Not at h
  obtain ⟨x,l,a,hl,hw,hb⟩ := h
  obtain ⟨z,hz,hr⟩ := hw.route hm
  exact ⟨(⟨l,by omega⟩,x,z),fun hn => hb (hn.congr hz.symm),hr⟩

variable [Fintype E] [DecidableEq E]

lemma residue_trace {hm : 0 < m} {u : Checkpoint V m k}
    (h : B.Fails w hm u) {l : List (E × Bool)} (hl : l.length = u.1.val)
    (ht : Trace (B.transition (residueStep w m)) (u.2.1,⟨0,hm⟩) l (u.2.1,u.2.2)) :
    B.Closed (traceFlow l) ∧ size (traceFlow l) ≤ k ∧
      ¬Planar.Tree.Radial.Near m (size (traceFlow l)) (pair (traceFlow l) w) := by
  have hs := size_traceFlow l
  have he : pair (traceFlow l) w ≡ u.2.2.val [ZMOD (m : ℤ)] := by
    refine invariant ht (fun _ z c => pair c w ≡ z.val [ZMOD (m : ℤ)]) (by simp [pair]) ?_
    intro c v z d hc hd
    rw [pair_add_unit,add_comm]
    exact ((Int.ModEq.refl _).add hc).trans hd
  refine ⟨(flow_of_trace ht).closed,by omega,fun hn => h.1 ?_⟩
  exact (hn.mono (by omega : size (traceFlow l) ≤ u.1.val)).congr he

omit [DecidableEq E] [Fintype E] in
lemma residue_sound {z : Fin m} (hm : 0 < m)
    (h : B.Route (residueStep w m) (y,⟨0,hm⟩) (x,z) k) :
    ∃ a : ℤ, B.Walk w x y k a ∧ a ≡ z.val [ZMOD (m : ℤ)] := by
  induction k generalizing x z with
  | zero =>
    have hh : (x,z) = (y,(⟨0,hm⟩ : Fin m)) := h
    cases hh
    exact ⟨0,.nil _,.rfl⟩
  | succ k ih =>
    obtain ⟨⟨⟨v,q⟩,d⟩,hr,ht,hs,hq⟩ := exact_succ.mp h
    change v = B.tgt d at ht
    change x = B.src d at hs
    subst v x
    obtain ⟨a,hw,ha⟩ := ih hr
    exact ⟨_,.cons d hw,((Int.ModEq.refl _).add ha).trans hq⟩

omit [DecidableEq E] [Fintype E] in
lemma fails_not_good {hm : 0 < m} {u : Checkpoint V m k} (h : B.Fails w hm u) :
    ¬B.Good w m k := by
  intro hg
  obtain ⟨a,hw,ha⟩ := residue_sound hm h.2
  exact h.1 ((hg _ _ _ (by omega) hw).congr ha)

end Planar.Tree.Radial.Arcs
end

-- Planar.TreeResidueCan
section
/-!
# Polynomial table for closed walks with a bad residue

The index domain consists of a length, a vertex and a residue. A
failed test returns an explicit signed flow represented by an ordered
list of oriented darts.
-/

namespace Planar.Stack
open Tree.Radial

variable {X : Type} {x : X → Word} {E V : X → Type}
    {B : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {w : ∀ i, E i → ℤ} {m k : X → ℕ}

namespace Can

theorem nearFin {a : ∀ i, Fin (m i)} (hm : Can x (fun i => unary (m i)))
    (hk : Can x (fun i => unary (k i))) (ha : Can x (fun i => vertexCode (a i))) :
    Decides x (fun i => Planar.Tree.Radial.Near (m i) (k i) (a i).val) := by
  apply (((ha.scale 2).testLe hk).or (((hm.unary_sub ha).scale 2).testLe hk)).congr
  intro i
  rw [near_iff (by omega) (by omega)]
  omega

theorem near {a : X → ℤ} (hm : Can x (fun i => unary (m i)))
    (hk : Can x (fun i => unary (k i))) (ha : Can x (fun i => zcode (a i)))
    (hp : ∀ i, 0 < m i) : Decides x (fun i => Planar.Tree.Radial.Near (m i) (k i) (a i)) := by
  let d := Domain.fin hm
  obtain ⟨z,hz,hc⟩ := d.pick (fun i t => a i ≡ t.val [ZMOD (m i : ℤ)])
    ((d.lift ha).zmod (b := fun t => t.2.val) (d.var.znat) (d.lift hm)
      (fun t => hp t.1)) (fun i => Arcs.exists_residue _ (hp i))
  exact (nearFin (a := z) hm hk hc).congr
    (fun i => ⟨fun h => h.congr (hz i).symm,fun h => h.congr (hz i)⟩)

end Can

namespace ArcAccess

theorem residueLabels (hw : Uniform x e.code (fun i d => zcode (w i d)))
    (hm : Can x (fun i => unary (m i))) (hp : ∀ i, 0 < m i) :
    LabelTest e (Domain.fin hm) (fun i => Arcs.residueStep (w i) (m i)) := by
  intro Y y arg u d t hx hu hd ht
  change Can y (fun j => pair (e.code (arg j) (d j).1) [(d j).2]) at hd
  have he := hw.call arg (fun j => (d j).1) hx hd.fst
  have hc : Can y (fun j => zcode (Arcs.cost (w (arg j)) (d j))) := by
    apply (hd.snd.ite he he.zneg).congr
    intro j
    simp only [Arcs.cost]
    split <;> rfl
  change Can y (fun j => unary (u j).val) at hu
  change Can y (fun j => unary (t j).val) at ht
  exact (hc.zadd hu.znat).zmod ht.znat (hx.trans (hm.reindex arg)) (fun j => hp _)

def checkpoints (v : Domain x V) (hm : Can x (fun i => unary (m i)))
    (hk : Can x (fun i => unary (k i))) : Domain x (fun i => Arcs.Checkpoint (V i) (m i) (k i)) :=
  (Domain.fin (hk.plus 1)).product (v.product (Domain.fin hm))

variable {z : ∀ i, Arcs.Checkpoint (V i) (m i) (k i)}

theorem fails (h : ArcAccess e v B) (hw : Uniform x e.code (fun i d => zcode (w i d)))
    (hm : Can x (fun i => unary (m i))) (hk : Can x (fun i => unary (k i)))
    (hp : ∀ i, 0 < m i)
    (hz : Can x (fun i => (checkpoints v hm hk).code i (z i))) :
    Decides x (fun i => (B i).Fails (w i) (hp i) (z i)) := by
  change Can x (fun i => pair (unary (z i).1.val)
    (pair (v.code i (z i).2.1) (vertexCode (z i).2.2))) at hz
  have ht := Can.nearFin (a := fun i => (z i).2.2) hm hz.fst hz.snd.snd
  refine ht.neg.and (h.decide (u := Domain.fin hm)
    (r := fun i => Arcs.residueStep (w i) (m i))
    (residueLabels hw hm hp) (a := fun i => ((z i).2.1,⟨0,hp i⟩))
    (b := fun i => (z i).2) (k := fun i => (z i).1.val) ?_ hz.snd hz.fst)
  exact hz.snd.fst.pair (Can.const _ [])

theorem eachFailure (h : ArcAccess e v B) (hw : Uniform x e.code (fun i d => zcode (w i d)))
    (hm : Can x (fun i => unary (m i))) (hk : Can x (fun i => unary (k i)))
    (hp : ∀ i, 0 < m i) :
    Decides (checkpoints v hm hk).bind (fun t => (B t.1).Fails (w t.1) (hp t.1) t.2) := by
  let d := checkpoints v hm hk
  let arg := fun t : Σ i, Arcs.Checkpoint (V i) (m i) (k i) => t.1
  refine (h.pull arg d.outer).fails (z := Sigma.snd) (w := fun t => w (arg t))
    (hw.pull arg d.outer) (d.lift hm) (d.lift hk) (fun t => hp _) d.var

theorem good (h : ArcAccess e v B) (hw : Uniform x e.code (fun i d => zcode (w i d)))
    (hm : Can x (fun i => unary (m i))) (hk : Can x (fun i => unary (k i)))
    (hp : ∀ i, 0 < m i) :
    Decides x (fun i => (B i).Good (w i) (m i) (k i)) := by
  have ht := (checkpoints v hm hk).ex (fun i => (B i).Fails (w i) (hp i))
    (h.eachFailure hw hm hk hp)
  apply ht.neg.congr
  intro i
  constructor
  · intro hn
    by_contra hb
    exact hn (Arcs.exists_fails hb (hp i))
  · rintro hg ⟨_,hf⟩
    exact Arcs.fails_not_good hf hg

theorem badFlow [∀ i, DecidableEq (E i)] [∀ i, Fintype (E i)]
    (h : ArcAccess e v B) (hw : Uniform x e.code (fun i d => zcode (w i d)))
    (hm : Can x (fun i => unary (m i))) (hk : Can x (fun i => unary (k i)))
    (hp : ∀ i, 0 < m i) (hn : ∀ i, ¬(B i).Good (w i) (m i) (k i)) :
    Produces x (fun i => pack (e.directions.code i))
      (fun i l => let c := Arcs.traceFlow l
        (B i).Closed c ∧ Arcs.size c ≤ k i ∧
        ¬Planar.Tree.Radial.Near (m i) (Arcs.size c) (Arcs.pair c (w i))) := by
  obtain ⟨t,ht,hz⟩ := (checkpoints v hm hk).pick (fun i => (B i).Fails (w i) (hp i))
    (h.eachFailure hw hm hk hp) (fun i => Arcs.exists_fails (hn i) (hp i))
  change Can x (fun i => pair (unary (t i).1.val)
    (pair (v.code i (t i).2.1) (vertexCode (t i).2.2))) at hz
  have hh := h.extract (u := Domain.fin hm) (r := fun i => Arcs.residueStep (w i) (m i))
    (residueLabels hw hm hp) (a := fun i => ((t i).2.1,⟨0,hp i⟩))
    (b := fun i => (t i).2) (k := fun i => (t i).1.val)
    (hz.snd.fst.pair (Can.const _ [])) hz.snd hz.fst (fun i => (ht i).2)
  exact hh.mono (fun i l h => Arcs.residue_trace (ht i) h.1 h.2)

end ArcAccess
end Planar.Stack
end

-- Planar.TreeBadLevel
section
/-!
# Finding a violating cut among the potential levels

Every level after peeling a single unit layer is also a level of the
original potential. Hence the projected flow only needs to be tested
at the finitely many values attained at sites.
-/

namespace Planar.Tree.Radial.Arcs

variable {E X Y : Type} [Fintype E] [Fintype X] [DecidableEq X]
    {A : Arcs E X} {B : Arcs E Y} {p : X → ℤ} {w c : E → ℤ} {m k : ℕ}

def BadCut (A : Arcs E X) (w : E → ℤ) (m k : ℕ) (U : Finset X) :=
  size (A.cut U) ≤ k ∧ ¬Planar.Tree.Radial.Near m (size (A.cut U)) (pair (A.cut U) w)

lemma above_peel (p : X → ℤ) (a b : ℤ) :
    above (p - bit (above p a)) b = above p (if b < a then b else b + 1) := by
  ext x
  simp only [above, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, bit]
  split <;> split <;> omega

lemma above_bad (hp : size (A.gradient p) ≤ k)
    (hn : ¬Planar.Tree.Radial.Near m (size (A.gradient p)) (pair (A.gradient p) w)) :
    ∃ a : ℤ, A.BadCut w m k (above p a) := by
  induction ht : size (A.gradient p) using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : ∀ e, A.gradient p e = 0
    · rw [show pair (A.gradient p) w = 0 by simp [pair,hz]] at hn
      exact False.elim (hn (Planar.Tree.Radial.Near.zero _ _))
    obtain ⟨a,ha⟩ := layer_pos hz
    have hs := A.peel p a
    by_cases hh : Planar.Tree.Radial.Near m (size (A.cut (above p a))) (pair (A.cut (above p a)) w)
    · have hr : ¬Planar.Tree.Radial.Near m (size (A.gradient (p - bit (above p a))))
          (pair (A.gradient (p - bit (above p a))) w) := by
        intro he
        apply hn
        rw [hs,pair_peel A w p (above p a)]
        exact hh.add he
      obtain ⟨b,hb⟩ := ih (size (A.gradient (p - bit (above p a)))) (by omega)
        (p := p - bit (above p a)) (by omega) hr rfl
      rw [above_peel] at hb
      exact ⟨_,hb⟩
    exact ⟨a,by omega,hh⟩

lemma level_bad (hp : size (A.gradient p) ≤ k)
    (hn : ¬Planar.Tree.Radial.Near m (size (A.gradient p)) (pair (A.gradient p) w)) :
    ∃ x, A.BadCut w m k (above p (p x)) := by
  obtain ⟨a,ha⟩ := above_bad hp hn
  let U := Finset.univ.filter (fun x => p x ≤ a)
  have hu : U.Nonempty := by
    by_contra hn
    have hh (x : X) : a < p x := lt_of_not_ge (fun hx =>
      hn ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩)
    have hz : pair (A.cut (above p a)) w = 0 := by
      simp [pair,cut,gradient,bit,above,hh]
    exact ha.2 (by rw [hz]; exact Planar.Tree.Radial.Near.zero _ _)
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image U p hu
  have he : above p (p x) = above p a := by
    ext y
    simp only [above,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => lt_of_not_ge (fun hy =>
      h.not_ge (hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩))),
      fun h => ((Finset.mem_filter.mp hx).2).trans_lt h⟩
  exact ⟨x,he.symm ▸ ha⟩

omit [DecidableEq X] in
/-- A potential of a closed flow can be read directly by pairing with
the computed routes. -/
lemma ground_gradient [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → E → ℤ} {root : X} (hd : A.Dual B) (hf : Stroke.Ground A f root)
    (hc : B.Closed c) :
    A.gradient (fun i => pair c (f i)) = c := by
  obtain ⟨p,hp⟩ := hd.potential hc
  rw [← hp]
  funext e
  simp only [gradient,show ∀ x, pair (A.gradient p) (f x) = p x - p root from fun x => hf x p]
  omega

end Planar.Tree.Radial.Arcs

namespace Planar.Tree.Radial

open Arcs SimpleGraph

variable {E X Y V : Type} [Fintype E] [Fintype X] [DecidableEq X] [Fintype V]
    {A : Arcs E X} {B : Arcs E Y} {f : X → E → ℤ} {root : X}
    {G : SimpleGraph V} {I : Incidence G X} {R : I.Representatives}
    {W : Finset V} {U : Finset X} {K : ℕ} {ord : Finset X → ℕ}

def totalWeight (f : X → E → ℤ) (R : I.Representatives) (W : Finset V) (e : E) :=
  ∑ v ∈ W, f (R.site v) e

omit [Fintype X] [Fintype V] in
lemma total_residue (hf : Stroke.Ground A f root) :
    Arcs.pair (A.cut U) (totalWeight f R W) ≡ R.mass W U [ZMOD (W.card : ℤ)] := by
  have he : Arcs.pair (A.cut U) (totalWeight f R W) =
      ∑ v ∈ W, (bit U (R.site v) - bit U root) := by
    simp only [Arcs.pair,totalWeight,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => hf _ (bit U)
  rw [he,Finset.sum_sub_distrib,mass_sum,Finset.sum_const,nsmul_eq_mul]
  exact Int.modEq_iff_add_fac.mpr ⟨_,(sub_add_cancel _ _).symm⟩

omit [Fintype V] in
lemma bad_iff_violation (hf : Stroke.Ground A f root)
    (ho : ∀ U, size (A.cut U) = 2 * ord U) :
    A.BadCut (totalWeight f R W) W.card K U ↔ R.Violation ord (K / 2) W U := by
  have hr := total_residue (R := R) (W := W) (U := U) hf
  unfold BadCut
  rw [ho]
  have he : Planar.Tree.Radial.Near W.card (2 * ord U) (Arcs.pair (A.cut U) (totalWeight f R W)) ↔
      Planar.Tree.Radial.Near W.card (2 * ord U) (R.mass W U) :=
    ⟨fun h => h.congr hr,fun h => h.congr hr.symm⟩
  rw [he,near_mass (R.mass_add_compl W U)]
  constructor
  · intro h
    constructor <;> omega
  · rintro ⟨_,_,_⟩
    omega

omit [Fintype V] in
lemma total_good_iff [Fintype Y] [Nonempty X] [Nonempty Y]
    (hd : A.Dual B) (hf : Stroke.Ground A f root)
    (ho : ∀ U, size (A.cut U) = 2 * ord U) :
    B.Good (totalWeight f R W) W.card K ↔ R.Balanced ord (K / 2) W := by
  rw [hd.good_iff]
  constructor
  · intro h U hu
    by_contra hn
    have hh : R.Violation ord (K / 2) W U := ⟨hu,by omega,by omega⟩
    obtain ⟨ht,hv⟩ := (bad_iff_violation hf ho).mpr hh
    exact hv (h _ ht)
  · intro h U hu
    by_contra hn
    have hv := (bad_iff_violation (R := R) (W := W) (K := K) (U := U) hf ho).mp ⟨hu,hn⟩
    exact (h _ hv.low).elim hv.left.not_ge hv.right.not_ge

end Planar.Tree.Radial
end
