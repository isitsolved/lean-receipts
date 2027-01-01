import PlanarTreewidth.Part26

/-!
# Preparing the plane case
-/

set_option linter.unusedSectionVars false

-- Planar.MachineRow
section
/-!
# Retained assignment records

The code stores the ordered part list and the ordered sublist of its
one pins. For retained rows this determines the bit set exactly, even
when a part occurs more than once.
-/

namespace Planar.Stack.Rows
open Planar.Tree.Medial

variable {X : Type} {x : X → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] (d : Domain x V)
    {r : ∀ i, Row (V i)} {p q : ∀ i, List (Finset (V i))}

noncomputable def code (i : X) (r : Row (V i)) : Word :=
  pair (pack (d.subsetCode i) r.parts) (pack (d.subsetCode i) r.ones)

theorem injective (i : X) {r s : Row (V i)}
    (hr : r.bits ⊆ r.parts.toFinset) (hs : s.bits ⊆ s.parts.toFinset)
    (h : code d i r = code d i s) : r = s := by
  obtain ⟨hp,ho⟩ := pair_injective h
  have he := Pack.injective (d.subsetCode_injective i) hp
  have he' := Pack.injective (d.subsetCode_injective i) ho
  have eq (a : Row (V i)) (ha : a.bits ⊆ a.parts.toFinset) : a.ones.toFinset = a.bits := by
    ext Y
    rw [List.mem_toFinset,Row.mem_ones]
    exact ⟨And.right,fun hy => ⟨List.mem_toFinset.mp (ha hy),hy⟩⟩
  have bits : r.bits = s.bits := by rw [← eq _ hr,← eq _ hs,he']
  cases r
  cases s
  exact congrArg₂ Row.mk he bits

theorem make (hp : Can x (fun i => pack (d.subsetCode i) (p i)))
    (hq : Can x (fun i => pack (d.subsetCode i) (q i))) :
    Can x (fun i => code d i ⟨p i,(q i).toFinset⟩) := by
  have h := Can.inList d.subsetCode_injective hq p
  exact hp.pair (hp.filterList (fun i X => decide (X ∈ (q i).toFinset))
    (h.bit (by intro i; simp)))

theorem parts (hr : Can x (fun i => code d i (r i))) :
    Can x (fun i => pack (d.subsetCode i) (r i).parts) := by
  unfold code at hr
  exact hr.fst

theorem ones (hr : Can x (fun i => code d i (r i))) :
    Can x (fun i => pack (d.subsetCode i) (r i).ones) := by
  unfold code at hr
  exact hr.snd

theorem flip (hr : Can x (fun i => code d i (r i))) :
    Can x (fun i => code d i (r i).flip) := by
  have hp := parts d hr
  have h := Can.inList d.subsetCode_injective (ones d hr) (fun i => (r i).parts)
  refine hp.pair (hp.filterList (fun i X => decide (X ∈ (r i).flip.bits)) (h.neg.bit ?_))
  intro e
  have he : e.val ∈ (r e.arg).parts := e.mem
  simp [Row.flip,Row.mem_ones,he]

theorem first (hr : Can x (fun i => code d i (r i))) (ne : ∀ i, (r i).parts ≠ []) :
    Can x (fun i => [(r i).first]) := by
  have hh := (parts d hr).firstD (fun _ => ∅) ne
  have h := Decides.mem d.subsetCode_injective hh (ones d hr)
  apply h.bit
  intro i
  have he : (r i).parts.headD ∅ ∈ (r i).parts := by
    have := ne i
    cases hp : (r i).parts with
    | nil => contradiction
    | cons => simp
  simp only [Row.first,decide_eq_true_eq,Row.mem_ones,he,true_and]

theorem lower (hr : Can x (fun i => code d i (r i))) :
    Can x (fun i => d.subsetCode i (r i).lower) :=
  d.joinMasks (ones d hr)

theorem upper [∀ i, Fintype (V i)] (hr : Can x (fun i => code d i (r i))) :
    Can x (fun i => d.subsetCode i (r i).upper) :=
  d.compl (lower d (flip d hr))

end Planar.Stack.Rows
end

-- Planar.MachineRowList
section
/-!
# Enumerating complementary assignments and filtering by the cut oracle
-/

namespace Planar.Stack.Rows
open Planar.Tree.Medial

variable {X : Type} {x : X → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] (d : Domain x V)
    {p : ∀ i, List (Finset (V i))} {l : ∀ i, List (List (Finset (V i)))}
    {cost : ∀ i, Finset (V i) → Finset (V i) → ℕ} {u : X → ℕ}

theorem one (hp : Can x (fun i => pack (d.subsetCode i) (p i)))
    (small : ∃ q : Bound, ∀ i, 2 ^ (p i).length ≤ q (x i).length) :
    Can x (fun i => pack (code d i)
      ((p i).sublists.map (fun q => (⟨p i,q.toFinset⟩ : Row (V i))))) := by
  let f := fun i => pack (d.subsetCode i)
  let r := fun i => (p i).sublists
  let e := d.pull (fun u : Entry r => u.arg) (Can.outer x f r)
  apply (hp.sublistsOrder small).mapList (code d) (fun i q => ⟨p i,q.toFinset⟩)
  exact make e (p := fun u => p u.arg) (q := fun u => u.val)
    (hp.inEntry f r) (Can.item x f r)

theorem assignments (hl : Can x (fun i => pack (pack (d.subsetCode i)) (l i)))
    (small : ∃ q : Bound, ∀ i, ∀ p ∈ l i, 2 ^ p.length ≤ q (x i).length) :
    Can x (fun i => pack (code d i) (Row.assignments (l i))) := by
  let f := fun i => pack (d.subsetCode i)
  have ho := Can.outer x f l
  let e := d.pull (fun u : Entry l => u.arg) ho
  obtain ⟨q,hq⟩ := small
  obtain ⟨b,hb⟩ := ho.length
  apply hl.flatMapList (code d) (fun _ p => p.sublists.map fun q => ⟨p,q.toFinset⟩)
  exact one e (p := fun u => u.val) (Can.item x f l)
    ⟨q.comp b,fun u => (hq u.arg u.val u.mem).trans
      ((q.mono (hb u)).trans_eq (Bound.eval_comp q b _).symm)⟩

theorem retained [∀ i, Fintype (V i)]
    (hl : Can x (fun i => pack (pack (d.subsetCode i)) (l i)))
    (small : ∃ q : Bound, ∀ i, ∀ p ∈ l i, 2 ^ p.length ≤ q (x i).length)
    (hc : Uniform₂ x d.subsetCode d.subsetCode (fun i L U => unary (cost i L U)))
    (hu : Can x (fun i => unary (u i))) :
    Can x (fun i => pack (code d i) (Row.retained (l i) (cost i) (u i))) := by
  let r := fun i => Row.assignments (l i)
  let arg := fun v : Entry r => v.arg
  have ho := Can.outer x (code d) r
  let e := d.pull arg ho
  have hv := Can.item x (code d) r
  have ht := hc.call arg (fun v => v.val.lower) (fun v => v.val.upper) ho
    (lower e (r := fun v => v.val) hv) (upper e (r := fun v => v.val) hv)
  exact (assignments d hl small).filterList (fun i v => decide (cost i v.lower v.upper ≤ u i))
    (ht.unary_le (hu.inEntry _ _))

end Planar.Stack.Rows
end

-- Planar.MachineCatalog
section
/-!
# Effective catalogs

Every retained row gets a unique name. Opposite orientations use the
same underlying minimum, with a final complement if the first bit is
zero. This preserves the definitional choices used by the search.
-/

namespace Planar.Stack
open Planar.Tree Planar.Tree.Medial

variable {X : Type} {x : X → Word} {K : X → ℕ} {V : X → Type}
    {d : Domain x V} {D : ∀ i, Catalog (V i)}

structure CatalogAccess (d : Domain x V) (K : X → ℕ) (D : ∀ i, Catalog (V i)) : Prop where
  capacity : Can x (fun i => unary (K i))
  parts : Can x (fun i => pack (pack (d.subsetCode i)) (D i).parts)
  small : ∃ q : Bound, ∀ i, ∀ p ∈ (D i).parts, 2 ^ p.length ≤ q (x i).length
  price : Uniform₂ x d.subsetCode d.subsetCode (fun i L U => unary ((D i).cost L U))
  pick : Uniform₂ x d.subsetCode d.subsetCode
    (fun i L U => d.subsetCode i ((D i).minimize L U))

namespace CatalogAccess
variable [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (a : CatalogAccess d K D)

include a in
theorem rows : Can x (fun i => pack (Rows.code d i) ((D i).rows (K i))) :=
  Rows.retained d a.parts a.small a.price a.capacity.low

noncomputable def code (d : Domain x V) (i : X) (v : (D i).Name (K i)) :=
  Rows.code d i v.row

theorem injective (d : Domain x V) (i : X) : Function.Injective (code d (K := K) (D := D) i) := by
  intro v w h
  have good (t : (D i).Name (K i)) : t.row.bits ⊆ t.row.parts.toFinset :=
    (Row.mem_assignments.mp (List.mem_filter.mp t.mem).1).2
  exact Catalog.Name.ext (Rows.injective d i (good v) (good w) h)

noncomputable def names (a : CatalogAccess d K D) :
    Domain x (fun i => (D i).Name (K i)) := by
  let l := fun i => ((D i).rows (K i)).map (Rows.code d i)
  have hc : Can x (fun i => pack id (l i)) := a.rows.congr (by
    intro i
    unfold l
    rw [Pack.map]
    rfl)
  refine Domain.ofNames (code d) (injective d) l hc ?_
  intro i w
  constructor
  · intro hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    exact ⟨⟨r,hr⟩,rfl⟩
  · rintro ⟨v,rfl⟩
    exact List.mem_map.mpr ⟨v.row,v.mem,rfl⟩

theorem representative (ne : ∀ i, ∀ p ∈ (D i).parts, p ≠ []) :
    Uniform x a.names.code (fun i v => d.subsetCode i ((D i).rep v.row)) := by
  apply Uniform.of_call
  intro Y y arg v hx hv
  let e := d.pull arg hx
  let r := fun j => (v j).row
  have hr : Can y (fun j => Rows.code e j (r j)) := hv
  have hf := Rows.flip e hr
  have h₁ := a.pick.call arg (fun j => (r j).lower) (fun j => (r j).upper)
    hx (Rows.lower e hr) (Rows.upper e hr)
  have h₂ := a.pick.call arg (fun j => (r j).flip.lower) (fun j => (r j).flip.upper)
    hx (Rows.lower e hf) (Rows.upper e hf)
  have hn (j : Y) : (r j).parts ≠ [] :=
    ne (arg j) _ (Row.mem_assignments.mp (List.mem_filter.mp (v j).mem).1).1
  apply ((Rows.first e hr hn).ite h₁ (e.compl
    (S := fun j => (D (arg j)).minimize (r j).flip.lower (r j).flip.upper) h₂)).congr
  intro j
  simp only [Catalog.rep,r]
  split <;> rfl

end CatalogAccess
end Planar.Stack
end

-- Planar.MachineCatalogSpec
section
/-!
# From a polynomial list of partitions to prepared, effective names
-/

namespace Planar.Stack.CatalogAccess
open Planar.Tree Planar.Tree.Medial

variable {X : Type} {x : X → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))} {ds : ∀ i, Demand.Charges (V i)}
    {es : ∀ i, Demand.Edges (V i)} {d : Domain x V} {D : ∀ i, Catalog (V i)}

noncomputable def toNames (a : CatalogAccess d K D)
    (h : ∀ i, (D i).Spec (M i) (R i) (K i) (W i) (ds i)) :
    NameAccess x (fun i => (h i).names) (fun i => (h i).pins) where
  sites := d
  names := a.names
  capacity := a.capacity
  lower := by
    apply Uniform.of_call
    intro Y y arg v hx hv
    exact Rows.lower (d.pull arg hx) (r := fun j => (v j).row) hv
  upper := by
    apply Uniform.of_call
    intro Y y arg v hx hv
    exact Rows.upper (d.pull arg hx) (r := fun j => (v j).row) hv
  rep := a.representative (fun i => (h i).parts.nonempty)
  bar := by
    apply Uniform.of_call
    intro Y y arg v hx hv
    exact Rows.flip (d.pull arg hx) (r := fun j => (v j).row) hv
  zero := by
    apply Uniform.of_call
    intro Y y arg v hx hv
    let e := d.pull arg hx
    exact Rows.ones e (Rows.flip e (r := fun j => (v j).row) hv)
  small := by
    obtain ⟨q,hq⟩ := a.small
    refine ⟨q,fun i v => ?_⟩
    have hl : ((h i).pins.zero v).length ≤ v.row.parts.length :=
      List.length_filter_le _ _
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans
      (hq i v.row.parts ((h i).valid v).1)

theorem prepare (d : Domain x V) {l : ∀ i, List (List (Finset (V i)))}
    (hk : Can x (fun i => unary (K i)))
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (real : ∀ i, (M i).Realizes (es i))
    (hd : Can x (fun i => pack (Cut.Hyper.demandCode d i) (ds i)))
    (priority : ∀ i S T, Demand.cost (ds i) S S ≤ Demand.cost (ds i) T T →
      (M i).order S ≤ (M i).order T)
    (hl : Can x (fun i => pack (pack (d.subsetCode i)) (l i)))
    (small : ∃ q : Bound, ∀ i, ∀ p ∈ l i, 2 ^ p.length ≤ q (x i).length)
    (parts : ∀ i, (M i).Partitions (R i) (K i) (W i) (l i)) :
    ∃ D : ∀ i, Catalog (V i), CatalogAccess d K D ∧
      (∀ i, (D i).parts = l i) ∧ ∀ i, (D i).Spec (M i) (R i) (K i) (W i) (ds i) := by
  obtain ⟨_,c,_,hc,ok⟩ := Cut.Hyper.cuts d he (ord := fun i => (M i).order)
    (fun i => (real i).size) hk.low
  obtain ⟨m,hm,valid⟩ := Cut.Hyper.rawFamily d hd
  exact ⟨fun i => ⟨l i,c i,m i⟩,⟨hk,hl,small,hc,hm⟩,fun _ => rfl,
    fun i => ⟨parts i,(ok i).1,valid i,priority i⟩⟩

end Planar.Stack.CatalogAccess
end

-- Planar.PinCatalog
section
/-!
# Preparing all names and their passage interface

The first field of a name contains its full pin list. Its complement
is exactly the free mask of the row and can therefore be passed to
the packet algorithm with a witness of membership.
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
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

namespace PinSystem
variable {a : MedialAccess x M R K W} (s : PinSystem a e d A B)

variable {ds : ∀ i, Demand.Charges (V i)} {c q : X → ℤ}
    {C : ∀ i, Catalog (V i)}

def Walks : Prop :=
  ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (r : ∀ j, List (Finset (V (arg j))))
      (hx : Can y (fun j => x (arg j))),
    Can y (fun j => pack (a.inc.sites.subsetCode (arg j)) (r j)) →
    (∀ j, r j ∈ s.rows (arg j)) →
    PacketSteps (a.pull arg hx) (fun j => Row.free (r j))

theorem bridges (hw : s.Walks) (z : CatalogAccess a.inc.sites K C)
    (parts : ∀ i, (C i).parts = s.rows i)
    (h : ∀ i, (C i).Spec (M i) (R i) (K i) (W i) (ds i)) :
    (z.toNames h).Bridges := by
  apply NameAccess.Bridges.ofPackets _ a rfl
  intro Y y arg v hx hv
  change Can y (fun j => Rows.code a.inc.sites (arg j) (v j).row) at hv
  unfold Rows.code at hv
  have hr (j : Y) : (v j).row.parts ∈ s.rows (arg j) := by
    rw [← parts]
    exact ((h (arg j)).valid (v j)).1
  change PacketSteps _ (fun j => (v j).row.upper \ (v j).row.lower)
  simp only [Row.diff]
  exact hw arg (fun j => (v j).row.parts) hx hv.fst hr

theorem prepare [∀ i, Nonempty (E i)] [∀ i, Nonempty (D i)] [∀ i, Nonempty (V i)]
    (hp : ∀ i, (M i).Pricing (K i) (a.edges i) (ds i) (c i) (q i))
    (hd : Can x (fun i => pack (Cut.Hyper.demandCode a.inc.sites i) (ds i))) :
    ∃ C : ∀ i, Catalog (V i), CatalogAccess a.inc.sites K C ∧
      (∀ i, (C i).parts = s.rows i) ∧ ∀ i, (C i).Spec (M i) (R i) (K i) (W i) (ds i) :=
  CatalogAccess.prepare a.inc.sites a.inc.capacity a.listed a.real hd
    (fun i _ _ => (hp i).priority_order) s.compute s.small s.partitions

end PinSystem
end Planar.Stack
end

-- Planar.PlaneReady
section
/-!
# Inputs to the two remaining passage routines

For each tight plane case, the ordinary and radial lists are available,
as are the weighted charges, their two thresholds and the prepared
catalog. Both remaining routines must output witnesses.
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}
open Rotation Drawing PlaneAccess
open scoped Classical

namespace PlaneCase
variable (p : PlaneCase x G K W)

open MedialAccess

theorem pricing (i : X) :
    (p.model i).Pricing (K i) (p.data.edges i) (p.data.charges i)
      (lowPrice K n i) (stepPrice K n i) :=
  PlaneAccess.price p.graph p.neighbor p.other p.plane p.table p.bound p.set p.rep p.access i

abbrev System :=
  PinSystem p.data (darts G p.graph) (vertices p.graph p.plane p.table)
    (fun i => ordinary (p.rotation i)) (fun i => radial (p.rotation i))

def StepSolver : Prop :=
  ∀ {X : Type} {x : X → Word} {n K : X → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))} (p : PlaneCase x G K W) (s : p.System), s.Walks

def GainSolver : Prop :=
  ∀ {X : Type} {x : X → Word} {n K : X → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))} (p : PlaneCase x G K W)
    (_balanced : ∀ i, p.good i) {N : X → Type}
    {A : ∀ i, (p.model i).Names (p.rep i) (K i) (W i) (N i)}
    {P : ∀ i, (A i).Pins} (a : NameAccess x A P),
    a.sites = p.data.inc.sites → (∀ i, (A i).Prepared (p.data.charges i)) →
      a.Gains p.data.edges p.data.charges (lowPrice K n) (stepPrice K n)

theorem catalog (s : p.System) :
    ∃ C : ∀ i, Catalog (Edge (G i)), CatalogAccess p.data.inc.sites K C ∧
      (∀ i, (C i).parts = s.rows i) ∧
      ∀ i, (C i).Spec (p.model i) (p.rep i) (K i) (W i) (p.data.charges i) := by
  let _ := p.darts_nonempty
  let _ := p.vertices_nonempty
  let _ := p.sites_nonempty
  exact s.prepare p.pricing p.data.charges_code

end PlaneCase
end Planar.Stack
end

-- Planar.MachinePlaneIndex
section
/-!
# Incidence indexing for the actual plane case
-/

namespace Planar.Stack.PlaneCase
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open PlaneAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (p : PlaneCase x G K W)

open Planar.Sweep.Incidence.Indexed

abbrev DemandIndex (i : X) := (G i).Dart ⊕ Fin (n i)

noncomputable def supports (i : X) : DemandIndex (G := G) i → Finset (Edge (G i)) :=
  support (Sweep.Medial.rims (p.plane i)).edge (Incidence.ofEdges (G i) (p.neighbor i)).star

noncomputable def ordinals (i : X) : List (DemandIndex (G := G) i) :=
  ord ((darts G p.graph).rows i)

def originals (i : X) : List (DemandIndex (G := G) i) := fac (List.finRange (n i))

noncomputable def costs (i : X) : DemandIndex (G := G) i → Demand.Refined :=
  Sweep.Incidence.weights (p.ordinals i) (originals (G := G) i) (scaleAt K n i)

theorem expansion (i : X) :
    Sweep.Local.Expansion (p.data.charges i) (p.data.edges i) (p.supports i) (p.costs i) :=
  Sweep.Incidence.Indexed.expansion (Sweep.Medial.rims (p.plane i)).edge
    (Incidence.ofEdges (G i) (p.neighbor i)).star ((darts G p.graph).rows i)
    (List.finRange (n i)) (scaleAt K n i)

noncomputable def box : BoxInput x p.supports p.ordinals (originals (G := G)) (scaleAt K n) := by
  let _ := p.sites_nonempty
  have ha := ordinary_arcs p.graph p.plane p.table
  let d := darts G p.graph
  have he : Uniform x d.code (fun i a => Cut.Hyper.edgeCode (sites G p.graph) i
      ((Sweep.Medial.rims (p.plane i)).edge a)) :=
    Can.pair ha.tail ha.head
  exact BoxInput.indexed (sites G p.graph) d (Domain.fin p.data.inc.order)
    (edge := fun i => (Sweep.Medial.rims (p.plane i)).edge)
    (star := fun i => (Incidence.ofEdges (G i) (p.neighbor i)).star)
    he p.data.inc.star p.data.scale (fun _ => Nat.succ_pos _)
    (fun i => (p.pricing i).edges.connects.mpr (p.standard i).connected.preconnected)

end Planar.Stack.PlaneCase
end

-- Planar.MachineSurveyVector
section
/-!
# Constructing incidence values from the ordinary flow and face integrals
-/

namespace Planar.Stack.Integrate
open Tree.Radial Sweep.Incidence Sweep.Incidence.Indexed
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V E F R : X → Type}
    [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (R i)]
    {A : ∀ i, Arcs (E i) (V i)} {B : ∀ i, Arcs (E i) (R i)}
    {star : ∀ i, F i → Finset (V i)} {rim : ∀ i, F i → Finset (E i)}
    {a b : ∀ i, R i} {c : ∀ i, E i → ℤ}
    {δ : ∀ i, F i → E i → ℤ} {f : ∀ i, F i → V i → ℤ}

namespace Survey
variable (s : Survey x A B star rim)

theorem vectorAt (hc : Uniform x s.darts.code (fun i e => zcode (c i e)))
    (hf : Uniform x s.charges.code (fun i j => s.sites.potentialCode i (f i j))) :
    Uniform x s.indices.code (fun i j => s.sites.potentialCode i (vector (A i) (c i) (f i) j)) := by
  apply s.darts.sumCases s.charges (fun i j => s.sites.potentialCode i (vector (A i) (c i) (f i) j))
  · let e := s.darts
    let d := s.sites.pull Sigma.fst e.outer
    have hl := s.primal.tail.call Sigma.fst Sigma.snd e.outer e.var
    have hh := hc.call Sigma.fst Sigma.snd e.outer e.var
    have hm := d.eq Sigma.fst (a := Sigma.snd)
      (b := fun u => (A u.1.1).tail u.1.2) d.var (d.lift hl)
    apply d.storePotential (z := fun u => vector (A u.1) (c u.1) (f u.1) (.inl u.2))
    apply (hm.ite (d.lift hh) (Can.const _ (zcode 0))).congr
    intro u
    by_cases h : u.2 = (A u.1.1).tail u.1.2 <;> simp [h,vector]
  · exact hf

theorem canVector (hc : Uniform x s.darts.code (fun i e => zcode (c i e)))
    (hf : Uniform x s.charges.code (fun i j => s.sites.potentialCode i (f i j))) :
    Can x (fun i => s.sites.matrixCode s.indices i (vector (A i) (c i) (f i))) := by
  apply s.sites.matrix s.indices
  apply Uniform₂.of_call
  intro Y y arg j a hx hj ha
  have ht := (s.vectorAt hc hf).call arg j hx hj
  let d := s.sites.pull arg hx
  exact (d.potentialAt (z := fun i => vector (A (arg i)) (c (arg i)) (f (arg i)) (j i))
    ht).call id a (Can.refl _) ha

omit [∀ i, DecidableEq (V i)] in
theorem size (hc : Uniform x s.darts.code (fun i e => zcode (c i e))) :
    Can x (fun i => unary (limit (c i) (V i))) :=
  s.sites.count.unary_mul ((Domain.flowSize (e := s.darts) (w := c) hc).plus 1)

end Survey
end Planar.Stack.Integrate
end

-- Planar.MachineSurveyList
section
/-!
# Listing representatives by three offset guesses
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
variable (s : Survey x A B star rim)
    {P Q : ∀ i, Finset (V i)} {T U : ∀ i, Finset (E i)}
    {r : ∀ i, V i} {u w : ∀ i, V i → ℤ}
    {v : ∀ i, E i ⊕ F i → V i → ℤ}

def matrixCode := s.sites.matrixCode s.indices

omit [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (R i)] in
theorem trials {M : X → ℕ} (hm : Can x (fun i => unary (M i)))
    (hp : Can x (fun i => s.sites.subsetCode i (P i)))
    (hq : Can x (fun i => s.sites.subsetCode i (Q i)))
    (hr : Can x (fun i => s.sites.code i (r i)))
    (hu : Can x (fun i => s.sites.potentialCode i (u i)))
    (hw : Can x (fun i => s.sites.potentialCode i (w i)))
    (hv : Can x (fun i => s.matrixCode i (v i))) :
    Produces x (fun i => pack (s.matrixCode i)) (fun i l => ∀ m, valid (M i) m →
      v i - lift (offset (P i) (Q i) (r i) (u i) (w i) m) ∈ l) := by
  let d := choices hm
  let y := fun i m => v i - lift (offset (P i) (Q i) (r i) (u i) (w i) (guess (m : Choice (M i))))
  let j := fun z : Σ i, Choice (M i) => z.1
  let e := s.sites.pull j d.outer
  have hh := canGuess (d.lift hm) (t := Sigma.snd) d.var
  have ho := canOffset e (P := fun z => P z.1) (Q := fun z => Q z.1)
    (a := fun z => r z.1) (u := fun z => u z.1) (v := fun z => w z.1)
    (k := fun z => guess z.2) (d.lift hp) (d.lift hq) (d.lift hr) (d.lift hu) (d.lift hw) hh
  have hy : Uniform x d.code (fun i m => s.matrixCode i (y i m)) :=
    e.correctMatrix (s.indices.pull j d.outer) (v := fun z => v z.1) (d.lift hv) ho
  refine ⟨_,hy.map (b := s.matrixCode) (f := y) d.listed,?_⟩
  intro i m hm
  obtain ⟨t,rfl⟩ := guess_exists hm
  exact List.mem_map.mpr ⟨t,d.covers _ _,rfl⟩

theorem list (ha : Can x (fun i => s.radial.code i (a i)))
    (hb : Can x (fun i => s.radial.code i (b i)))
    (hd : Uniform₂ x s.charges.code s.darts.code (fun i j e => zcode (δ i j e)))
    (hp : Can x (fun i => s.sites.subsetCode i (P i)))
    (hq : Can x (fun i => s.sites.subsetCode i (Q i)))
    (ht : Can x (fun i => s.darts.subsetCode i (T i)))
    (hu : Can x (fun i => s.darts.subsetCode i (U i)))
    (hr : Can x (fun i => s.sites.code i (r i)))
    (np : ∀ i, (P i).Nonempty) (nq : ∀ i, (Q i).Nonempty)
    (pt : ∀ i, Part (A i) (P i) (T i)) (qu : ∀ i, Part (A i) (Q i) (U i)) :
    Produces x (fun i => pack (s.matrixCode i)) (fun i l => ∀ v,
      Measured (A i) (B i) (rim i) (T i) (U i) (a i) (b i) (δ i) v →
      ∃ z ∈ l, Representative (support (ends (A i)) (star i)) (P i ∪ Q i ∪ {r i}) z v) := by
  obtain ⟨c,hc,flow⟩ := s.route ha hb
  obtain ⟨f,hf,faces⟩ := s.integrate hc hd
  obtain ⟨h,hh,first⟩ := recover s.primal hp ht hc np pt
  obtain ⟨k,hk,second⟩ := recover s.primal hq hu hc nq qu
  have hm := ((s.size hc).unary_add hh.unary_length).unary_add hk.unary_length
  obtain ⟨l,hl,all⟩ := s.trials hm hp hq hr hh hk (s.canVector hc hf)
  refine ⟨l,hl,fun i v hv => ?_⟩
  obtain ⟨m,hm,ok⟩ := hv.recover (s.pairing i) (flow i) (faces i)
    (np i) (nq i) (first i) (second i) (s.sites.potentialAbs i (h i))
    (s.sites.potentialAbs i (k i)) (r i)
  exact ⟨_,all i m hm,ok⟩

end Survey
end Planar.Stack.Integrate
end

-- Planar.MachineMatrixList
section
/-!
# Minimizing every candidate representative

The same minimization machine runs on every supplied matrix. Its
correctness is needed only for a representative that actually occurs.
-/

namespace Planar.Stack
open Planar.Sweep.Incidence
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V A : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)]
    {D : ∀ i, A i → Finset (V i)} {ord fac : ∀ i, List (A i)} {t : X → ℕ}
    {v : ∀ i, A i → V i → ℤ} {P : ∀ i, Finset (V i)} {z : ∀ i, V i → ℤ}

namespace BoxInput
variable (b : BoxInput x D ord fac t)

def matrixCode := b.sites.matrixCode b.labels

theorem solve (hp : Can x (fun i => b.sites.subsetCode i (P i))) (hn : ∀ i, (P i).Nonempty)
    (hv : Can x (fun i => b.matrixCode i (v i))) :
    Produces x b.matrixCode (fun i w => ∀ u, Representative (D i) (P i) (v i) u →
      Sweep.Incidence.Answer (D i) (Sweep.Incidence.weights (ord i) (fac i) (t i)) (P i) u w) := by
  obtain ⟨z,hz,ok⟩ := b.minimize (v := v) (b.sites.matrixAt b.labels hv) hp hn
  exact ⟨_,b.sites.shiftMatrix b.labels hv hz,fun i _ h => h.answer (ok i)⟩

theorem solveList {l : ∀ i, List (A i → V i → ℤ)}
    (hp : Can x (fun i => b.sites.subsetCode i (P i))) (hn : ∀ i, (P i).Nonempty)
    (hl : Can x (fun i => pack (b.matrixCode i) (l i))) :
    Produces x (fun i => pack (b.matrixCode i)) (fun i r => ∀ u,
      (∃ v ∈ l i, Representative (D i) (P i) v u) →
      ∃ w ∈ r, Sweep.Incidence.Answer (D i) (Sweep.Incidence.weights (ord i) (fac i) (t i)) (P i) u w) := by
  let rel := fun i v w => ∀ u, Representative (D i) (P i) v u →
    Sweep.Incidence.Answer (D i) (Sweep.Incidence.weights (ord i) (fac i) (t i)) (P i) u w
  have hc := Uniform.build b.matrixCode b.matrixCode rel (x := x)
    (fun arg v hx hv => (b.pull arg hx).solve (P := fun j => P (arg j)) (v := v)
      (hx.trans (hp.reindex arg)) (fun j => hn (arg j)) hv)
  obtain ⟨f,hf,ok⟩ := hc
  refine ⟨_,hf.map (b := b.matrixCode) (f := f) hl,?_⟩
  rintro i u ⟨v,hv,he⟩
  exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,ok i v u he⟩

end BoxInput
end Planar.Stack
end

-- Planar.MachineSurveyAnswer
section
/-!
# Listing the minimizing differences for all true measurements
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
variable (s : Survey x A B star rim)
    {P Q : ∀ i, Finset (V i)} {T U : ∀ i, Finset (E i)}
    {r : ∀ i, V i} {u w : ∀ i, V i → ℤ}
    {v : ∀ i, E i ⊕ F i → V i → ℤ}

variable [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {ord fac : ∀ i, List (E i ⊕ F i)} {t : X → ℕ}

theorem answers
    (box : BoxInput x (fun i => support (ends (A i)) (star i)) ord fac t)
    (sites : box.sites = s.sites) (labels : box.labels = s.indices)
    (ha : Can x (fun i => s.radial.code i (a i)))
    (hb : Can x (fun i => s.radial.code i (b i)))
    (hd : Uniform₂ x s.charges.code s.darts.code (fun i j e => zcode (δ i j e)))
    (hp : Can x (fun i => s.sites.subsetCode i (P i)))
    (hq : Can x (fun i => s.sites.subsetCode i (Q i)))
    (ht : Can x (fun i => s.darts.subsetCode i (T i)))
    (hu : Can x (fun i => s.darts.subsetCode i (U i)))
    (hr : Can x (fun i => s.sites.code i (r i)))
    (np : ∀ i, (P i).Nonempty) (nq : ∀ i, (Q i).Nonempty)
    (pt : ∀ i, Part (A i) (P i) (T i)) (qu : ∀ i, Part (A i) (Q i) (U i)) :
    Produces x (fun i => pack (s.matrixCode i)) (fun i l => ∀ v,
      Measured (A i) (B i) (rim i) (T i) (U i) (a i) (b i) (δ i) v →
      ∃ z ∈ l, Sweep.Incidence.Answer (support (ends (A i)) (star i))
        (weights (ord i) (fac i) (t i)) (P i ∪ Q i ∪ {r i}) v z) := by
  obtain ⟨l,hl,h⟩ := s.list ha hb hd hp hq ht hu hr np nq pt qu
  have he : box.matrixCode = s.matrixCode := by
    unfold BoxInput.matrixCode matrixCode
    rw [sites,labels]
  have hx : Can x (fun i => box.sites.subsetCode i (P i ∪ Q i ∪ {r i})) := by
    rw [sites]
    exact s.sites.union (s.sites.union hp hq) (s.sites.singleton hr)
  have hy : Can x (fun i => pack (box.matrixCode i) (l i)) := by rwa [he]
  obtain ⟨w,hw,ok⟩ := box.solveList hx (fun i => ⟨r i,by simp⟩) hy
  rw [he] at hw
  exact ⟨w,hw,fun i v hv => ok i v (h i v hv)⟩

end Survey
end Planar.Stack.Integrate
end

-- Planar.MachinePlaneSurvey
section
/-!
# Access to the embedded primal and dual systems and all face rims
-/

namespace Planar.Stack.PlaneCase
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open PlaneAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (p : PlaneCase x G K W)
open Tree.Radial Integrate

noncomputable def charged (i : X) (v : Fin (n i)) :=
  (Sweep.Medial.rims (p.plane i)).darts v

noncomputable def survey : Survey x (fun i => ordinary (p.rotation i))
    (fun i => radial (p.rotation i)) (fun i => (Incidence.ofEdges (G i) (p.neighbor i)).star)
    p.charged where
  sites := sites G p.graph
  darts := darts G p.graph
  charges := Domain.fin p.data.inc.order
  radial := vertices p.graph p.plane p.table
  primal := ordinary_arcs p.graph p.plane p.table
  dual := radial_arcs p.graph p.plane p.table
  stars := p.data.inc.star
  rims := by
    let d := darts G p.graph
    let e := Domain.fin p.data.inc.order
    let z := d.pull Sigma.fst e.outer
    have h : Can z.bind (fun a =>
        pair (vertexCode a.2.toProd.1) (vertexCode a.2.toProd.2)) := z.var
    have ht := e.eq (fun a : Σ j : Σ i, Fin (n i), (G j.1).Dart => a.1.1)
      (a := fun a => a.2.toProd.1) (b := fun a => a.1.2) h.fst (z.lift e.var)
    apply z.collectSet (fun u => p.charged u.1 u.2)
    exact ht.congr (fun u => ((Sweep.Medial.rims (p.plane u.1.1)).mem_darts (v := u.1.2) (d := u.2)).symm)
  pairing := p.aligned
  ne := by
    intro i v
    rw [← Sweep.Medial.star_eq (p.plane i) (p.neighbor i) v]
    obtain ⟨w,hw⟩ := p.neighbor i v
    let d : (G i).Dart := ⟨(v,w),hw⟩
    exact ⟨_,(Sweep.Medial.rims (p.plane i)).here d⟩
  part := by
    intro i v
    rw [← Sweep.Medial.star_eq (p.plane i) (p.neighbor i) v]
    exact starPart (Sweep.Medial.rims (p.plane i)) v

theorem box_sites : p.box.sites = p.survey.sites := rfl
theorem box_labels : p.box.labels = p.survey.indices := rfl

end Planar.Stack.PlaneCase
end

-- Planar.MachineCrossing
section
/-!
# Compiling the crossing-table induction

Rows encode just ordered lists of movements. The machine is allowed to
return any polynomial list satisfying the next-round coverage relation,
and terminal reading may include any number of false proposals.
-/

namespace Planar.Stack
open Planar.Sweep
variable {X Y K : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [LinearOrder K]
    {d : Domain x V} {M : ∀ i, Model (V i) K} {cap : X → K → Prop}
    {L N : ∀ i, Finset (V i)} {p : ∀ i, List (Step (V i))}
    {l : ∀ i, List (Finset (V i))} {B : ∀ i, List (List (Finset (V i)))}
    [∀ i, Fintype (V i)]

structure Crossing (d : Domain x V) (M : ∀ i, Model (V i) K) (cap : X → K → Prop)
    (L N : ∀ i, Finset (V i)) where
  requests : ∀ i, Table.Requests (V i)
  start : ∀ i, List (Step (V i)) → Prop
  limit : X → ℕ
  rows : ∃ q : Bound, ∀ i, limit i ≤ q (x i).length
  adm : ∀ i, Table.Admissible (requests i)
  root : ∀ i, (M i).Gain (cap i) (L i) (N i) → ∃ T p m b,
    (M i).Passage (L i) T p ∧ T ⊆ N i ∧ (M i).Under (cap i) p ∧
    (M i).price T < (M i).price (L i) ∧ start i p ∧ requests i m b p
  update : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (B : ∀ j, Table.Entries (V (arg j))),
    Can y (fun j => x (arg j)) → Can y (fun j => d.prefixCode (arg j) (B j)) →
    (∀ j, Table.Sized (limit (arg j)) (B j)) →
    Produces y (fun j => d.prefixCode (arg j))
      (fun j => Table.Round (limit (arg j)) (requests (arg j)) (B j))
  read : ∀ (B : ∀ i, Table.Entries (V i)), Can x (fun i => d.prefixCode i (B i)) →
    (∀ i, Table.Sized (limit i) (B i)) →
    Produces x d.prefixCode (fun i => Table.Read (start i) (B i))

namespace Crossing
variable (h : Crossing d M cap L N)

theorem iterate : Produces x d.prefixCode
    (fun i => Table.ok (h.limit i) (h.requests i) (Table.rounds (V i))) := by
  apply d.crossingRounds (fun i => Table.ok (h.limit i) (h.requests i))
    (fun i => Table.init _ (h.adm i))
  · obtain ⟨q,hq⟩ := h.rows
    exact ⟨q,fun i _ _ _ hb => hb.rows.trans (hq i)⟩
  · exact fun _ _ _ _ hb => hb.width
  · intro Y y arg t B hx hb _ ok
    exact (h.update arg B hx hb (fun j => (ok j).toSized)).mono
      (fun j _ r => Table.step (ok j) r)

include h in
theorem output : Produces x d.prefixCode
    (fun i => Table.Output (M i) (cap i) (L i) (N i)) := by
  obtain ⟨B,hb,ok⟩ := h.iterate
  exact (h.read B hb (fun i => (ok i).toSized)).mono
    (fun i _ hr => Table.output (h.adm i) (ok i) hr (h.root i))

end Crossing

namespace SweepTest
omit [∀ i, Fintype (V i)]
variable (h : SweepTest d M cap)
include h

theorem decideOutput (hl : Can x (fun i => d.subsetCode i (L i)))
    (hn : Can x (fun i => d.subsetCode i (N i)))
    (out : Produces x d.prefixCode (fun i => Table.Output (M i) (cap i) (L i) (N i))) :
    Decides x (fun i => (M i).Gain (cap i) (L i) (N i)) := by
  obtain ⟨C,hc,ho⟩ := out
  exact h.gain hl hn hc ho

theorem traceOutput (hl : Can x (fun i => d.subsetCode i (L i)))
    (hn : Can x (fun i => d.subsetCode i (N i)))
    (out : Produces x d.prefixCode (fun i => Table.Output (M i) (cap i) (L i) (N i)))
    (yes : ∀ i, (M i).Gain (cap i) (L i) (N i)) :
    Produces x d.traceCode (fun i r => r.1 ⊆ N i ∧ (M i).Passage (L i) r.1 r.2 ∧
      (M i).Under (cap i) r.2 ∧ (M i).price r.1 < (M i).price (L i)) := by
  obtain ⟨C,hc,ho⟩ := out
  exact h.trace hl hn hc ho yes

end SweepTest
end Planar.Stack
end

-- Planar.MachinePermission
section
/-!
# Permissions for an arbitrary marked sweep

For every component and every marked upper mask, intersect the mask
with the free domain. If the result contains the component, a single
interval minimum decides the existence of an allowed cover. Neither
the possible covers nor all subsets of a mask are enumerated.
-/

namespace Planar.Stack
open Planar.Demand Planar.Sweep
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {es : ∀ i, Edges (V i)} {ds : ∀ i, Charges (V i)}
    {masks : ∀ i, Finset (V i) → Prop} {c q : X → ℤ}
    {L N A B D S T : ∀ i, Finset (V i)}

structure MarkedInput (x : X → Word) {V : X → Type}
    (es : ∀ i, Edges (V i)) (ds : ∀ i, Charges (V i))
    (masks : ∀ i, Finset (V i) → Prop) (c : X → ℤ) where
  sites : Domain x V
  edges : Can x (fun i => pack (Cut.Hyper.edgeCode sites i) (es i))
  charges : Can x (fun i => pack (Cut.Hyper.demandCode sites i) (ds i))
  low : Can x (fun i => wide (c i))
  upper : ∀ i, List (Finset (V i))
  listed : Can x (fun i => pack (sites.subsetCode i) (upper i))
  contains : ∀ i U, U ∈ upper i ↔ masks i U

namespace MarkedInput
variable (m : MarkedInput x es ds masks c)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    MarkedInput y (fun j => es (arg j)) (fun j => ds (arg j))
      (fun j => masks (arg j)) (c ∘ arg) where
  sites := m.sites.pull arg hx
  edges := hx.trans (m.edges.reindex arg)
  charges := hx.trans (m.charges.reindex arg)
  low := hx.trans (m.low.reindex arg)
  upper := fun j => m.upper (arg j)
  listed := hx.trans (m.listed.reindex arg)
  contains := fun j => m.contains (arg j)

omit [∀ i, Fintype (V i)] in
theorem direct (hb : Can x (fun i => m.sites.subsetCode i (B i))) :
    Decides x (fun i => Direct (ds i) (masks i) (c i) (B i)) := by
  let d := m.sites
  let e := d.pull (fun u : Entry m.upper => u.arg) (Can.outer x d.subsetCode m.upper)
  have hc := (Cut.Hyper.wideCost d m.charges hb hb).wideLe m.low
  have ht := e.subset (S := fun u : Entry m.upper => B u.arg) (T := Entry.val)
    (hb.inEntry d.subsetCode m.upper) (Can.item x d.subsetCode m.upper)
  have hu := Decides.exists_mem m.listed (fun i U => B i ⊆ U) ht
  exact (hc.and hu).congr (fun _ => by simp [Direct,m.contains])

theorem interval (hd : Can x (fun i => m.sites.subsetCode i (D i)))
    (ha : Can x (fun i => m.sites.subsetCode i (A i))) :
    Decides x (fun i => ∃ U, D i ⊆ U ∧ U ⊆ A i ∧ cost (ds i) U U ≤ c i) := by
  obtain ⟨U,hu,h⟩ := Cut.Hyper.rawMinimum m.sites hd ha m.charges
  have hc := (Cut.Hyper.wideCost m.sites m.charges hu hu).wideLe m.low
  apply ((m.sites.subset hd ha).and hc).congr
  intro i
  constructor
  · rintro ⟨hs,hc⟩
    exact ⟨U i,(h i hs).lower,(h i hs).upper,hc⟩
  · rintro ⟨Z,hz,ha,hc⟩
    have hs := hz.trans ha
    exact ⟨hs,((h i hs).le hz ha).trans hc⟩

theorem available (hd : Can x (fun i => m.sites.subsetCode i (D i)))
    (ha : Can x (fun i => m.sites.subsetCode i (A i))) :
    Decides x (fun i => ∃ U, D i ⊆ U ∧ U ⊆ A i ∧ Direct (ds i) (masks i) (c i) U) := by
  let d := m.sites
  let e := m.pull (fun u : Entry m.upper => u.arg) (Can.outer x d.subsetCode m.upper)
  have hi := e.sites.inter (S := fun u : Entry m.upper => A u.arg) (T := Entry.val)
    (ha.inEntry d.subsetCode m.upper) (Can.item x d.subsetCode m.upper)
  have hc := e.interval (D := fun u : Entry m.upper => D u.arg)
    (A := fun u : Entry m.upper => A u.arg ∩ u.val) (hd.inEntry d.subsetCode m.upper) hi
  apply (Decides.exists_mem m.listed (fun i Z =>
    ∃ U, D i ⊆ U ∧ U ⊆ A i ∩ Z ∧ cost (ds i) U U ≤ c i) hc).congr
  intro i
  constructor
  · rintro ⟨Z,hz,U,hd,hu,hc⟩
    exact ⟨U,hd,hu.trans Finset.inter_subset_left,hc,Z,(m.contains _ _).mp hz,
      hu.trans Finset.inter_subset_right⟩
  · rintro ⟨U,hd,hu,hc,Z,hz,h⟩
    exact ⟨Z,(m.contains _ _).mpr hz,U,hd,Finset.subset_inter hu h,hc⟩

theorem permitted (ha : Can x (fun i => m.sites.subsetCode i (A i)))
    (hb : Can x (fun i => m.sites.subsetCode i (B i))) :
    Decides x (fun i => Permitted (es i) (ds i) (masks i) (c i) (A i) (B i)) := by
  apply (m.sites.adjacency m.edges).forallComponent hb (fun i D =>
    ∃ U, D ⊆ U ∧ U ⊆ A i ∧ Direct (ds i) (masks i) (c i) U)
  intro Y y arg D hx hd _
  exact (m.pull arg hx).available (D := D) (A := fun j => A (arg j))
    hd (hx.trans (ha.reindex arg))

end MarkedInput
end Planar.Stack
end

-- Planar.MachineMarkedSweep
section
/-!
# Effective checks for the original and the signed marked models
-/

namespace Planar.Stack.MarkedInput
open Planar.Demand Planar.Sweep
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {es : ∀ i, Edges (V i)} {ds : ∀ i, Charges (V i)}
    {masks : ∀ i, Finset (V i) → Prop} {c q : X → ℤ}
    {L N A B D S T : ∀ i, Finset (V i)}
    {β : X → Refined} {s : X → Bool} {l : ∀ i, List (V i)}
    (m : MarkedInput x es ds masks c)

omit [∀ i, Fintype (V i)] in
theorem refined (hs : Can x (fun i => m.sites.subsetCode i (S i)))
    (ht : Can x (fun i => m.sites.subsetCode i (T i))) (A : ∀ i, Finset (V i)) :
    Can x (fun i => refCode ((marked (es i) (ds i) (masks i) (c i) (A i)).step (S i) (T i))) :=
  Cut.Hyper.refinedStep m.sites m.charges m.edges hs ht _

omit [∀ i, Fintype (V i)] in
theorem signed (hl : Can x (fun i => pack (m.sites.code i) (l i)))
    (hb : Can x (fun i => [s i]))
    (hs : Can x (fun i => m.sites.subsetCode i (S i)))
    (ht : Can x (fun i => m.sites.subsetCode i (T i))) (A : ∀ i, Finset (V i)) :
    Can x (fun i => signCode
      ((chronology (es i) (ds i) (masks i) (c i) (A i) (l i) (s i)).step (S i) (T i))) :=
  Cut.Hyper.signedStep m.sites m.charges m.edges hl hb hs ht _

theorem check (ha : Can x (fun i => m.sites.subsetCode i (A i)))
    (hb : Can x (fun i => refCode (β i))) :
    SweepTest m.sites (fun i => marked (es i) (ds i) (masks i) (c i) (A i))
      (fun i k => k < β i) where
  permit := by
    intro Y y arg D hx hd
    exact (m.pull arg hx).permitted (A := fun j => A (arg j)) (B := D)
      (hx.trans (ha.reindex arg)) hd
  afford := by
    intro Y y arg S T hx hs ht
    have hc := (m.pull arg hx).refined (S := S) (T := T) hs ht (fun j => A (arg j))
    exact hc.refLt (hx.trans (hb.reindex arg))
  cheaper := by
    intro Y y arg S T hx hs ht
    have hs' := (m.pull arg hx).refined (S := S) (T := S) hs hs (fun j => A (arg j))
    have ht' := (m.pull arg hx).refined (S := T) (T := T) ht ht (fun j => A (arg j))
    exact hs'.refLt ht'

theorem checkCap (ha : Can x (fun i => m.sites.subsetCode i (A i)))
    (hq : Can x (fun i => wide (q i))) :
    SweepTest m.sites (fun i => marked (es i) (ds i) (masks i) (c i) (A i))
      (fun i k => k < cap (q i)) :=
  m.check ha (β := fun i => cap (q i)) (hq.pair (Can.const x (wide 0)))

theorem signedCheck (ha : Can x (fun i => m.sites.subsetCode i (A i)))
    (hb : Can x (fun i => refCode (β i)))
    (hl : Can x (fun i => pack (m.sites.code i) (l i))) (hs : Can x (fun i => [s i])) :
    SweepTest m.sites (fun i => chronology (es i) (ds i) (masks i) (c i) (A i) (l i) (s i))
      (fun i k => unsigned k < β i) where
  permit := (m.check ha hb).permit
  afford := (m.check ha hb).afford
  cheaper := by
    intro Y y arg S T hx hu hv
    let a := m.pull arg hx
    have hc := hx.trans (hl.reindex arg)
    have hd := hx.trans (hs.reindex arg)
    have hu' := a.signed (S := S) (T := S) hc hd hu hu (fun j => A (arg j))
    have hv' := a.signed (S := T) (T := T) hc hd hv hv (fun j => A (arg j))
    exact hu'.signLt hv'

end Planar.Stack.MarkedInput
end

-- Planar.MachineGainBridge
section
/-!
# From a complete list of departures to the gain routine

The list generator can use the geometric promises on the original
instance. The final checker uses just the marked masks and the original
prices. It handles all extra proposals irrespective of how they arose.
-/

namespace Planar.Stack
open Planar.Tree Planar.Tree.Medial

theorem Can.wideZ {X : Type} {x : X → Word} {z : X → ℤ}
    (h : Can x (fun i => zcode (z i))) : Can x (fun i => wide (z i)) :=
  h.zparts.1.digits.pair h.zparts.2.digits

namespace NameAccess
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {es : ∀ i, Demand.Edges (V i)} {ds : ∀ i, Demand.Charges (V i)} {c q : X → ℤ}
    (a : NameAccess x A P)

noncomputable def markedInput {S : ∀ i, Finset (N i)}
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode a.sites i) (es i)))
    (hd : Can x (fun i => pack (Cut.Hyper.demandCode a.sites i) (ds i)))
    (hc : Can x (fun i => wide (c i)))
    (hs : Can x (fun i => a.names.subsetCode i (S i))) :
    MarkedInput x es ds (fun i => (A i).masks (S i)) c where
  sites := a.sites
  edges := he
  charges := hd
  low := hc
  upper := fun i => (a.names.selected i (· ∈ S i)).map (A i).upper
  listed := a.upper.map (b := a.sites.subsetCode) (f := fun i => (A i).upper)
    (l := fun i => a.names.selected i (· ∈ S i)) hs
  contains := by
    intro i U
    simp [Names.masks]

def Departures (a : NameAccess x A P) (es : ∀ i, Demand.Edges (V i))
    (ds : ∀ i, Demand.Charges (V i)) (c q : X → ℤ) : Prop :=
  ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (S : ∀ j, Finset (N (arg j))) (U : ∀ j, Finset (V (arg j))),
    Can y (fun j => x (arg j)) → Can y (fun j => a.names.subsetCode (arg j) (S j)) →
    Can y (fun j => a.sites.subsetCode (arg j) (U j)) →
    (∀ j, (A (arg j)).Context (S j)) →
    (∀ j, ((M (arg j)).graph.induce (U j : Set (V (arg j)))).Connected) →
    (∀ j, U j ≠ Finset.univ) →
    Produces y (fun j => a.sites.prefixCode (arg j)) (fun j =>
      Sweep.Table.Output
        (Completion.model (es (arg j)) (ds (arg j)) ((A (arg j)).masks (S j)) (c (arg j)) (U j))
        (· < Demand.cap (q (arg j))) (U j) Finset.univ)

theorem gains
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode a.sites i) (es i)))
    (hd : Can x (fun i => pack (Cut.Hyper.demandCode a.sites i) (ds i)))
    (hc : Can x (fun i => wide (c i))) (hq : Can x (fun i => wide (q i)))
    (driver : a.Departures es ds c q) :
    a.Gains es ds c q where
  test := by
    intro Y y arg S U hx hs hu ctx conn proper
    let m := (a.pull arg hx).markedInput (S := S) (es := fun j => es (arg j))
      (ds := fun j => ds (arg j)) (c := c ∘ arg) (hx.trans (he.reindex arg))
      (hx.trans (hd.reindex arg)) (hx.trans (hc.reindex arg)) hs
    have ch := m.checkCap (A := fun j => (U j)ᶜ) (m.sites.compl (S := U) hu)
      (hx.trans (hq.reindex arg))
    exact ch.decideOutput (L := U) hu m.sites.univSet (driver arg S U hx hs hu ctx conn proper)
  trace := by
    intro Y y arg S U hx hs hu ctx conn proper yes
    let m := (a.pull arg hx).markedInput (S := S) (es := fun j => es (arg j))
      (ds := fun j => ds (arg j)) (c := c ∘ arg) (hx.trans (he.reindex arg))
      (hx.trans (hd.reindex arg)) (hx.trans (hc.reindex arg)) hs
    have ch := m.checkCap (A := fun j => (U j)ᶜ) (m.sites.compl (S := U) hu)
      (hx.trans (hq.reindex arg))
    exact (ch.traceOutput (L := U) hu m.sites.univSet (driver arg S U hx hs hu ctx conn proper)
      yes).mono (fun _ _ h => h.2)

end NameAccess
end Planar.Stack
end

-- Planar.MachineGainInitial
section
/-!
# Initial tests for a marked gain

If the initial state reaches the exclusive cap, the list may be empty.
Otherwise a direct component of the complementary shore gives a verified
one-move gain. The crossing search is invoked only when these tests fail.
-/

namespace Planar.Stack
open Planar.Demand Planar.Sweep Finset

namespace Movement
variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
    {masks : Finset V → Prop} {c : ℤ} {L D : Finset V} {β : Refined}

theorem one_move (h : Component es D Lᶜ) (hc : Connects es)
    (hd : ∀ d ∈ ds, Spans es d.1) (hn : L.Nonempty) (hp : Direct ds masks c D)
    (hb : (marked es ds masks c Lᶜ).price L < β) :
    let M := marked es ds masks c Lᶜ
    M.Passage L (L ∪ D) [(L,L ∪ D)] ∧ M.Under (· < β) [(L,L ∪ D)] ∧
      M.price (L ∪ D) < M.price L ∧ Table.movements [(L,L ∪ D)] = [D] := by
  obtain ⟨a,ha⟩ := hn
  have hdis : Disjoint D L := h.exterior_disjoint
  have hx : L ⊂ L ∪ D := by
    obtain ⟨v,hv⟩ := h.nonempty
    exact ⟨subset_union_left,fun hh => disjoint_left.mp hdis hv (hh (mem_union_right _ hv))⟩
  have he := h.initial_price (p := Permitted es ds masks c Lᶜ) hd
  have eq : (L ∪ D) \ L = D := by rw [union_sdiff_left,sdiff_eq_self_of_disjoint hdis]
  refine ⟨.single hx ?_,?_,?_,?_⟩
  · rw [eq]
    exact (h.permitted_iff hd).mpr hp
  · intro e hm
    rw [List.mem_singleton.mp hm]
    exact he.trans_lt hb
  · exact lt_of_le_of_ne ((refined_ends ds es _ hx.1).2.trans_eq he)
      (refined_separates ds _ hc ⟨a,.inl ha⟩ Subset.rfl hx Subset.rfl).symm
  · simp [Table.movements,eq]

end Movement

namespace MarkedInput
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {es : ∀ i, Edges (V i)} {ds : ∀ i, Charges (V i)}
    {masks : ∀ i, Finset (V i) → Prop} {c q : X → ℤ}
    {L N A B D S T : ∀ i, Finset (V i)}
    {β : X → Refined} (m : MarkedInput x es ds masks c)

def Blocked {V : Type} [DecidableEq V] [Fintype V] (es : Edges V) (ds : Charges V)
    (masks : Finset V → Prop) (c : ℤ) (L : Finset V) :=
  ∀ ⦃D⦄, Component es D Lᶜ → ¬ Direct ds masks c D

theorem blocked (hl : Can x (fun i => m.sites.subsetCode i (L i))) :
    Decides x (fun i => Blocked (es i) (ds i) (masks i) (c i) (L i)) := by
  apply (m.sites.adjacency m.edges).forallComponent (m.sites.compl hl)
    (fun i D => ¬ Direct (ds i) (masks i) (c i) D)
  intro Y y arg D hx hd _
  exact ((m.pull arg hx).direct (B := D) hd).neg

theorem listed_initial (hl : Can x (fun i => m.sites.subsetCode i (L i)))
    (hc : ∀ i, Connects (es i)) (hd : ∀ i d, d ∈ ds i → Spans (es i) d.1)
    (hn : ∀ i, (L i).Nonempty)
    (cheap : ∀ i, (marked (es i) (ds i) (masks i) (c i) (L i)ᶜ).price (L i) < β i)
    (open_ : ∀ i, ¬ Blocked (es i) (ds i) (masks i) (c i) (L i)) :
    Produces x m.sites.prefixCode (fun i => Table.Output
      (marked (es i) (ds i) (masks i) (c i) (L i)ᶜ) (· < β i) (L i) univ) := by
  classical
  let d := m.sites
  let l := fun i => d.regions i (es i) (L i)ᶜ
  have hr := (d.adjacency m.edges).list (d.compl hl)
  have he := hr.mapList d.orderCode (fun _ D => [D])
    ((Can.item x d.subsetCode l).pair (Can.const _ []))
  refine ⟨fun i => (l i).map (fun D => [D]),he,?_⟩
  intro i _
  have hx := open_ i
  unfold Blocked at hx
  push Not at hx
  obtain ⟨D,h,hp⟩ := hx
  obtain ⟨ht,hu,hv,eq⟩ := Movement.one_move h (hc i) (hd i) (hn i) hp (cheap i)
  exact ⟨_,_,ht,subset_univ _,hu,hv,List.mem_map.mpr ⟨D,(d.mem_regions ..).mpr h,eq.symm⟩⟩

theorem initial (hl : Can x (fun i => m.sites.subsetCode i (L i)))
    (hb : Can x (fun i => refCode (β i)))
    (hc : ∀ i, Connects (es i)) (hd : ∀ i d, d ∈ ds i → Spans (es i) d.1)
    (hn : ∀ i, (L i).Nonempty)
    (hard : ∀ {Y : Type} {y : Y → Word} (arg : Y → X), Can y (fun j => x (arg j)) →
      (∀ j, (marked (es (arg j)) (ds (arg j)) (masks (arg j)) (c (arg j))
        (L (arg j))ᶜ).price (L (arg j)) < β (arg j)) →
      (∀ j, Blocked (es (arg j)) (ds (arg j)) (masks (arg j)) (c (arg j)) (L (arg j))) →
      Produces y (fun j => m.sites.prefixCode (arg j)) (fun j =>
        Table.Output (marked (es (arg j)) (ds (arg j)) (masks (arg j)) (c (arg j))
          (L (arg j))ᶜ) (· < β (arg j)) (L (arg j)) univ)) :
    Produces x m.sites.prefixCode (fun i => Table.Output
      (marked (es i) (ds i) (masks i) (c i) (L i)ᶜ) (· < β i) (L i) univ) := by
  let cheap := fun i => (marked (es i) (ds i) (masks i) (c i) (L i)ᶜ).price (L i) < β i
  have ht : Decides x cheap := (m.refined hl hl (fun i => (L i)ᶜ)).refLt hb
  apply Produces.branch ht
  · have hd' := (m.blocked hl).reindex (fun i : {i // cheap i} => i.val)
    apply Produces.branch hd'
    · exact hard (fun j : {i : {i // cheap i} // Blocked (es i) (ds i) (masks i) (c i) (L i)} => j.val.val) (Can.refl _) (fun j => j.val.property) (fun j => j.property)
    · let Z := {j : {i // cheap i} // ¬ Blocked (es j) (ds j) (masks j) (c j) (L j)}
      let arg := fun j : Z => j.val.val
      exact (m.pull arg (Can.refl _)).listed_initial (L := fun j => L (arg j))
        (β := fun j => β (arg j)) (hl.reindex arg) (fun j => hc (arg j)) (fun j => hd (arg j))
        (fun j => hn (arg j)) (fun j => j.val.property) (fun j => j.property)
  · refine ⟨fun _ => [],Can.const _ [],?_⟩
    intro j hg
    exact (fixed_expensive (le_of_not_gt j.property) univ hg).elim

end MarkedInput
end Planar.Stack
end

-- Planar.MachinePlaneCall
section
/-!
# Plane gain calls

Before constructing any list of contacts, two machine tests reduce the
problem to a cheap connected proper shore, with no direct component of
its complement. All graph choices stay fixed under restriction of the
input family.
-/

namespace Planar.Stack
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}

structure PlaneCall (x : X → Word) {n : X → ℕ} (G : ∀ i, SimpleGraph (Fin (n i)))
    (K : X → ℕ) (W : ∀ i, Finset (Fin (n i))) where
  plane : PlaneCase x G K W
  balanced : ∀ i, plane.good i
  N : X → Type
  A : ∀ i, (plane.model i).Names (plane.rep i) (K i) (W i) (N i)
  P : ∀ i, (A i).Pins
  a : NameAccess x A P
  sites : a.sites = plane.data.inc.sites
  prepared : ∀ i, (A i).Prepared (plane.data.charges i)
  marks : ∀ i, Finset (N i)
  listed : Can x (fun i => a.names.subsetCode i (marks i))
  ctx : ∀ i, (A i).Context (marks i)
  shore : ∀ i, Finset (Edge (G i))
  lower : Can x (fun i => a.sites.subsetCode i (shore i))
  conn : ∀ i, ((plane.model i).graph.induce (shore i : Set (Edge (G i)))).Connected
  proper : ∀ i, shore i ≠ Finset.univ

namespace PlaneCall
variable (u : PlaneCall x G K W)

noncomputable def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    PlaneCall y (fun j => G (arg j)) (fun j => K (arg j)) (fun j => W (arg j)) where
  plane := u.plane.pull arg hx
  balanced := fun j => u.balanced (arg j)
  N := fun j => u.N (arg j)
  A := fun j => u.A (arg j)
  P := fun j => u.P (arg j)
  a := u.a.pull arg hx
  sites := congrArg (fun d => Domain.pull d arg hx) u.sites
  prepared := fun j => u.prepared (arg j)
  marks := fun j => u.marks (arg j)
  listed := hx.trans (u.listed.reindex arg)
  ctx := fun j => u.ctx (arg j)
  shore := fun j => u.shore (arg j)
  lower := hx.trans (u.lower.reindex arg)
  conn := fun j => u.conn (arg j)
  proper := fun j => u.proper (arg j)

def masks (i : X) := (u.A i).masks (u.marks i)

noncomputable def input :
    MarkedInput x u.plane.data.edges u.plane.data.charges u.masks (lowPrice K n) :=
  u.a.markedInput (S := u.marks)
    (by rw [u.sites]; exact u.plane.data.listed)
    (by rw [u.sites]; exact u.plane.data.charges_code)
    u.plane.data.lowThreshold.wideZ u.listed

noncomputable def model (i : X) :=
  Completion.model (u.plane.data.edges i) (u.plane.data.charges i) (u.masks i)
    (lowPrice K n i) (u.shore i)

def cap (i : X) := Demand.cap (stepPrice K n i)

def Cheap := ∀ i, (u.model i).price (u.shore i) < cap (K := K) (n := n) i

def Blocked := ∀ i, MarkedInput.Blocked (u.plane.data.edges i) (u.plane.data.charges i)
    (u.masks i) (lowPrice K n i) (u.shore i)

def Output := Produces x u.a.sites.prefixCode (fun i =>
  Sweep.Table.Output (u.model i) (· < cap (K := K) (n := n) i) (u.shore i) Finset.univ)

def Driver : Prop :=
  ∀ {X : Type} {x : X → Word} {n K : X → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))} (u : PlaneCall x G K W), u.Cheap → u.Blocked → u.Output

theorem solve (driver : Driver) : u.Output := by
  have hc (i) := (u.plane.pricing i).edges.connects.mpr (u.ctx i).coherent.connected.preconnected
  have hn (i) := ((u.plane.pricing i).connected.mp (u.conn i)).1
  have hq : Can x (fun i => refCode (cap (K := K) (n := n) i)) :=
    u.plane.data.stepThreshold.wideZ.pair (Can.const x (wide 0))
  apply u.input.initial (L := u.shore) u.lower hq hc (fun i => (u.plane.pricing i).spans) hn
  intro Y y arg hx cheap blocked
  exact driver (u.pull arg hx) cheap blocked

theorem gainSolver (driver : Driver) : PlaneCase.GainSolver := by
  intro X x n K G W p balanced N A P a h prepared
  apply a.gains (by rw [h]; exact p.data.listed) (by rw [h]; exact p.data.charges_code)
    p.data.lowThreshold.wideZ p.data.stepThreshold.wideZ
  intro Y y arg S U hx hs hu ctx conn proper
  let v : PlaneCall y (fun j => G (arg j)) (fun j => K (arg j)) (fun j => W (arg j)) :=
    ⟨p.pull arg hx,fun j => balanced (arg j),fun j => N (arg j),
      fun j => A (arg j),fun j => P (arg j),a.pull arg hx,
      congrArg (fun d => Domain.pull d arg hx) h,
      fun j => prepared (arg j),S,hs,ctx,U,hu,conn,proper⟩
  exact v.solve driver

end PlaneCall
end Planar.Stack
end

-- Planar.MachineCallReady
section
/-!
# Root hypotheses for the actual plane instance
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)

noncomputable def stars (i : X) :=
  starList (fun i => Incidence.ofEdges (G i) (u.plane.neighbor i)) i

theorem stars_length (i : X) : (u.stars i).length = n i := by
  simp [stars,starList]

theorem stars_span (i : X) : ∀ F ∈ u.stars i, Sweep.Spans (u.plane.data.edges i) F := by
  intro F hf
  apply (u.plane.pricing i).spans (F,1)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨F,hf,rfl⟩)

theorem rim (i : X) : Sweep.RimBound (u.plane.data.edges i) (u.stars i) := by
  let r := Sweep.Medial.rims (u.plane.plane i)
  have he : (u.plane.data.edges i).Perm r.edges :=
    (PlaneAccess.rows_perm (PlaneAccess.darts G u.plane.graph) i).map _
  have hs : (u.stars i).Perm r.stars := PlaneAccess.stars_perm u.plane.neighbor u.plane.plane i
  intro X Y h
  have hf : (Sweep.faces (u.stars i)).Perm (Sweep.faces r.stars) := hs.map _
  have ho : (Sweep.ordinary (u.plane.data.edges i) 1).Perm (Sweep.ordinary r.edges 1) := he.map _
  rw [PlaneAccess.cost_perm hf,PlaneAccess.cost_perm ho]
  exact r.rim_bound h

theorem connected (i : X) : Demand.Connects (u.plane.data.edges i) :=
  (u.plane.pricing i).edges.connects.mpr (u.ctx i).coherent.connected.preconnected

theorem spans (i : X) :
    (u.shore i).Nonempty ∧ Sweep.Spans (u.plane.data.edges i) (u.shore i) :=
  (u.plane.pricing i).connected.mp (u.conn i)

theorem marking (i : X) :
    Sweep.Marking (u.plane.data.edges i) (u.plane.data.charges i)
      (u.masks i) (lowPrice K n i) (u.a.sites.rows i) :=
  ⟨u.connected i,(u.plane.pricing i).spans,u.a.sites.covers i,(u.ctx i).filling (u.plane.pricing i)⟩

theorem smallFree (i : X) :
    Sweep.SmallFree (u.plane.data.edges i) (u.plane.data.charges i) (u.masks i)
      (lowPrice K n i) (K i) := by
  let R := u.plane.rep i
  apply Sweep.smallFree_of_init (R.weights (W i)) (K i)
  · rw [R.sweep_mass,R.mass_univ,u.plane.size]
    have := u.plane.high i
    omega
  · intro D hn hs hh
    apply (u.ctx i).initial_direct (u.plane.pricing i) (Y := D) _ hh
    refine ⟨hn,Finset.Subset.refl _,hs,?_⟩
    intro he
    obtain ⟨a,ha⟩ := he.symm.nonempty_left
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp ha).1

theorem direct_singleton (i : X) (v : Edge (G i)) :
    Sweep.Direct (u.plane.data.charges i) (u.masks i) (lowPrice K n i) {v} := by
  have hp := u.plane.pricing i
  have ho : (u.plane.model i).order {v} ≤ 2 :=
    singleton_le_ofPlane (u.plane.plane i) (u.plane.neighbor i) v
  have hm := (u.plane.rep i).edge_mass_le_two (W i) v
  have hs := u.plane.high i
  apply (u.ctx i).initial_direct hp (Y := {v})
  · refine ⟨Finset.singleton_nonempty _,Finset.Subset.refl _,Sweep.spans_singleton _ v,?_⟩
    intro he
    obtain ⟨a,ha⟩ := he.symm.nonempty_left
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp ha).1
  · rw [hp.size,(u.plane.rep i).sweep_mass]
    omega

theorem ready (hc : u.Cheap) (hb : u.Blocked) (i : X) :
    Sweep.Ready (u.plane.data.edges i) (u.plane.data.charges i) (u.masks i)
      (lowPrice K n i) (u.stars i) (K i) (u.shore i) (u.shore i) Finset.univ
      (cap (K := K) (n := n) i) := by
  have h₀ : Demand.cost (u.plane.data.charges i) (u.shore i) (u.shore i) < stepPrice K n i :=
    (Demand.refined_step_lt _ (u.plane.data.edges i)
      (Sweep.Permitted (u.plane.data.edges i) (u.plane.data.charges i) (u.masks i)
        (lowPrice K n i) (u.shore i)ᶜ) _ _ _).mp (hc i)
  have he := Sweep.ready_root (P := u.shore i) (u.rim i) (K i) (u.masks i)
    (lowPrice K n i) (u.stars_span i)
  rw [u.stars_length i] at he
  exact he h₀ (hb i)

end Planar.Stack.PlaneCall
end

-- Planar.MachinePartCode
section
/-!
# Restriction to eligible arcs internal to a protected component
-/

namespace Planar.Stack.Integrate
open Tree.Radial
variable {X : Type} {x : X → Word} {V E : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {d : Domain x V} {e : Domain x E}
    {S : ∀ i, Finset (V i)} {T : ∀ i, Finset (E i)} [∀ i, DecidableEq (V i)]

theorem canRestrict (a : ArcAccess e d A)
    (hs : Can x (fun i => d.subsetCode i (S i))) (ht : Can x (fun i => e.subsetCode i (T i))) :
    Can x (fun i => e.subsetCode i (restrict (A i) (S i) (T i))) := by
  let v := d.pull Sigma.fst e.outer
  have hh := a.head.call Sigma.fst Sigma.snd e.outer e.var
  have hl := a.tail.call Sigma.fst Sigma.snd e.outer e.var
  have ht' := v.member (S := fun u : Σ i, E i => S u.1) (a := fun u : Σ i, E i => (A u.1).tail u.2) (e.lift hs) hl
  have hh' := v.member (S := fun u : Σ i, E i => S u.1) (a := fun u : Σ i, E i => (A u.1).head u.2) (e.lift hs) hh
  exact e.collectSet _ (((e.has ht).and (ht'.and hh')).congr
    (by intro u; simp only [restrict,Finset.mem_filter]))

end Planar.Stack.Integrate
end

-- Planar.RadialBall
section
/-!
# A short forest in the radial ball
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}
variable [DecidableEq E] [Fintype E] [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {D : Finset Y} {a b c r : Y} {k : ℕ} {q : X}
    {f : E} {Q : Finset X}

noncomputable def ballSites (B : Arcs E Y) (r : Y) (k : ℕ) :=
  univ.filter (fun y => B.depth univ {r} y ≤ k)

noncomputable def closeEdges (B : Arcs E Y) (r : Y) (k : ℕ) :=
  B.internalEdges univ (B.ballSites r k)

structure ShortTree (B : Arcs E Y) (D : Finset Y) (H F : Finset E) (r : Y) (k : ℕ) : Prop where
  live : ∀ e, e ∈ H ↔ B.tail e ∈ D ∧ B.head e ∈ D
  sub : F ⊆ H
  tree : B.EdgeForest F
  path : ∀ a ∈ D, ∃ S ⊆ F, B.Stroke S a r ∧ S.card ≤ k

namespace ShortTree

omit [DecidableEq E] [Fintype E] [DecidableEq Y] [Fintype Y] in
lemma spans (g : B.ShortTree D H F r k) : B.Spans F H := by
  intro e he
  obtain ⟨hl,hh⟩ := (g.live _).mp he
  obtain ⟨_,hs,hs',_⟩ := g.path _ hl
  obtain ⟨_,ht,ht',_⟩ := g.path _ hh
  exact (hs'.linked.mono hs).trans (ht'.linked.mono ht).symm

end ShortTree

theorem Connected.shortTree [Nonempty E] (g : B.Connected) (r : Y) (k : ℕ) :
    ∃ F, B.ShortTree (B.ballSites r k) (B.closeEdges r k) F r k := by
  obtain ⟨p,hp⟩ := g.road r
  let d := B.depth univ {r}
  let D := B.ballSites r k
  have hh (a) : a ∈ D ↔ d a ≤ k := by simp [D,d,ballSites]
  have hr : B.Routing univ D {r} d p := by
    refine ⟨fun _ _ _ => mem_univ _,?_⟩
    intro a ha hn
    obtain ⟨y,hy,hd⟩ := hp.prev a (by simpa using hn)
    change d y + 1 = d a at hd
    have := (hh _).mp ha
    exact ⟨y,(hh _).mpr (by omega),by omega,hy⟩
  refine ⟨parents p D {r},fun _ => by simp [closeEdges,mem_inside],?_,hr.descent.rooted.forest,?_⟩
  · intro e he
    exact mem_inside.mpr ⟨mem_univ _,hr.internal e he⟩
  intro a ha
  obtain ⟨z,hz,S,hs,hb,hl⟩ := hr.path ha
  rw [mem_singleton.mp hz] at hb
  exact ⟨_,hs,hb,hl.trans ((hh _).mp ha)⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.PinGuard
section
/-!
# Computing the omitted spokes
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
    {a b : ∀ i, V i} {s : ∀ i, E i}
variable [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (E i)] [∀ i, Fintype (V i)]

theorem ArcAccess.far_code (g : ArcAccess e v A)
    (ha : Can x (fun i => v.code i (a i))) (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => e.subsetCode i ((A i).closeEdges (a i) (n i))ᶜ) := by
  have hb : Can x (fun i => v.subsetCode i ((A i).ballSites (a i) (n i))) := by
    refine v.collectSet _ ?_
    have ht := (g.pull Sigma.fst v.outer).depth_code (v.lift e.univSet)
      (v.lift (v.singleton ha)) v.var
    exact (ht.testLe (v.lift hn)).congr (by intro j; simp [ballSites])
  exact e.compl (g.internal_code e.univSet hb)

end Planar.Stack
end

-- Planar.RadialTracks
section
/-!
# Closing an open segment inside the radial ball
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}
variable [DecidableEq E] [Fintype E] [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {D : Finset Y} {a b c r : Y} {k : ℕ} {q : X}
    {f : E} {Q : Finset X}

def Strand (B : Arcs E Y) (D : Finset Y) (S : Finset E) :=
  B.LoopSet S ∨ ∃ a ∈ D, ∃ b ∈ D, B.Stroke S a b

def Tracks (A : Arcs E X) (F S : Finset E) (U : Finset X) :=
  ∀ e ∉ F, e ∈ A.border U ↔ e ∈ S

omit [Fintype E] [DecidableEq Y] [Fintype Y] in
lemma Strand.close (hs : B.Strand D S) (g : B.ShortTree D H F r k) :
    ∃ T ⊆ F, T.card ≤ 2*k ∧ B.LoopSet (toggle S T) := by
  rcases hs with h|⟨a,ha,b,hb,h⟩
  · exact ⟨∅,empty_subset _,by simp,h.join (LoopSet.empty _)⟩
  obtain ⟨T,ht,ht',htc⟩ := g.path _ hb
  obtain ⟨L,hl,hl',hlc⟩ := g.path _ ha
  exact ⟨_,toggle_sub.trans (union_subset ht hl),(xor_cost _ _).trans (by omega),
    (h.join (ht'.join hl'.symm)).loopSet⟩

omit [Fintype X] in
lemma Tracks.combine (h : A.Tracks F S U) (t : A.Tracks F T V) :
    A.Tracks F (toggle S T) (toggle U V) := by
  intro e he
  rw [border_toggle,mem_toggle,mem_toggle,h _ he,t _ he]

omit [DecidableEq Y] in
theorem Dual.length_of_tracks (hd : A.Dual B) (g : B.ShortTree D H F r k)
    (hs : B.Strand D S) (ht : A.Tracks F S U) :
    (A.border U).card ≤ S.card + 2*k := by
  obtain ⟨L,hl,hk,hb⟩ := hs.close g
  have he : A.border U = toggle S L := by
    apply toggle_eq_empty.mp
    apply g.tree _ _ ((hd.even U).join hb)
    intro e he
    by_contra hn
    have hh := ht e hn
    have : e ∉ L := fun e => hn (hl e)
    simp only [mem_toggle] at he
    tauto
  rw [he]
  exact (xor_cost _ _).trans (Nat.add_le_add_left hk _)

omit [DecidableEq Y] in
theorem Dual.close_strand [Nonempty Y] (hd : A.Dual B) (g : B.ShortTree D H F r k)
    (hs : B.Strand D S) (q : X) :
    ∃ U, q ∉ U ∧ A.Tracks F S U := by
  let _ : Nonempty X := ⟨q⟩
  obtain ⟨L,hl,_,hb⟩ := hs.close g
  obtain ⟨U,hu⟩ := hd.border hb
  have hh : A.Tracks F S U := by
    intro e he
    have : e ∉ L := fun h => he (hl h)
    simp [hu,mem_toggle,this]
  by_cases h : q ∈ U
  · exact ⟨Uᶜ,by simp [h],fun e he => by rw [border_compl]; exact hh _ he⟩
  exact ⟨U,h,hh⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialStart
section
/-!
# Choosing a first oriented spoke of a strand
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}
variable [DecidableEq E] [Fintype E] [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {D : Finset Y} {a b c r : Y} {k : ℕ} {q : X}
    {f : E} {Q : Finset X}

variable {d : E × Bool}

omit [Fintype E] [Fintype Y] [DecidableEq E] [DecidableEq Y] in
lemma orientedStep (B : Arcs E Y) (d : E × Bool) : B.Step d.1 (B.src d) (B.tgt d) := by
  rcases d with ⟨i,_|_⟩
  · exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨rfl,rfl⟩

def StartAt (B : Arcs E Y) (D : Finset Y) (S : Finset E) (d : E × Bool) (b : Y) :=
  d.1 ∈ S ∧ B.Stroke S (B.src d) b ∧
  ((B.src d ∈ D ∧ b ∈ D) ∨ (B.src d = b ∧ ∀ z ∈ D, ¬ B.Active S z))

omit [Fintype E] [Fintype Y] [DecidableEq E] [DecidableEq Y] in
lemma LoopSet.starting (h : B.LoopSet S) (hn : S.Nonempty) (D : Finset Y) :
    ∃ d b, B.StartAt D S d b := by
  by_cases ha : ∃ z ∈ D, B.Active S z
  · obtain ⟨z,hz,e,he,ht|ht⟩ := ha
    · subst z
      exact ⟨(e,true),_,he,h.stroke _,.inl ⟨hz,hz⟩⟩
    · subst z
      exact ⟨(e,false),_,he,h.stroke _,.inl ⟨hz,hz⟩⟩
  obtain ⟨e,he⟩ := hn
  exact ⟨(e,true),_,he,h.stroke _,.inr ⟨rfl,fun _ hz h => ha ⟨_,hz,h⟩⟩⟩

omit [Fintype E] [Fintype Y] [DecidableEq E] [DecidableEq Y] in
lemma Strand.starting (h : B.Strand D S) (hn : S.Nonempty) :
    ∃ d b, B.StartAt D S d b := by
  rcases h with h|⟨a,ha,b,hb,h⟩
  · exact h.starting hn D
  by_cases he : a = b
  · subst b
    exact h.loopSet.starting hn D
  obtain ⟨d,hd,hs⟩ := h.ends he
  subst a
  exact ⟨d,_,hd,h,.inl ⟨ha,hb⟩⟩

omit [Fintype E] [Fintype Y] [DecidableEq Y] in
lemma StartAt.split (h : B.StartAt D S d b)
    (ht : B.Stroke T (B.src d) c)
    (hc : c = b ∨ c ∈ D ∧ B.Active S c) :
    B.Strand D T ∧ B.Strand D (toggle S T) := by
  have hh := ht.symm.join h.2.1
  rw [show toggle T S = toggle S T by unfold toggle; rw [union_comm]] at hh
  rcases h.2.2 with ⟨ha,hb⟩|⟨he,hz⟩
  · have hm : c ∈ D := hc.elim (fun h => h.symm ▸ hb) And.left
    exact ⟨.inr ⟨_,ha,_,hm,ht⟩,.inr ⟨_,hm,_,hb,hh⟩⟩
  have heq := hc.resolve_right (fun h => hz c h.1 h.2)
  subst c
  rw [he] at ht
  exact ⟨.inl ht.loopSet,.inl hh.loopSet⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialFollow
section
/-!
# Following omitted spokes up to a first return

Every radial vertex outside the ball has all incident spokes
omitted. A branch of the complementary tree cannot change there.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}
variable [DecidableEq E] [Fintype E] [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {D : Finset Y} {a b c r : Y} {k : ℕ} {q : X}
    {f : E} {Q : Finset X}

omit [Fintype Y] [DecidableEq Y] in
lemma Exit.inside (h : A.Exit Fᶜ (A.piece Hᶜ q) f W)
    (g : B.ShortTree D H F r k) : A.border W ⊆ H := by
  intro e he
  by_contra hn
  have hh : e ∈ Fᶜ := mem_compl.mpr (fun hm => hn (g.sub hm))
  exact disjoint_left.mp (border_piece A Hᶜ q) (by rw [(h.wall.crosses e hh).mp he]; exact h.cut) (mem_compl.mpr hn)

omit [Fintype E] [Fintype X] [Fintype Y] [DecidableEq E] in
lemma ShortTree.outside (g : B.ShortTree D H F r k)
    (ha : a ∉ D) (he : B.Incident a e) : e ∉ H := by
  intro h
  rcases incident_iff.mp he with he|he <;> subst a
  · exact ha ((g.live _).mp h).1
  exact ha ((g.live _).mp h).2

omit [Fintype X] [Fintype Y] in
lemma Local.follow (hl : A.Local B) (g : B.ShortTree D H F r k) (hw : A.border W ⊆ H)
    (hs : B.Stroke S a b) (ha : A.sees B W a) :
    ∃ c, (c = b ∨ c ∈ D ∧ (c = a ∨ B.Active S c)) ∧ ∃ T ⊆ S, B.Stroke T a c ∧
      ∀ e ∈ T, A.tail e ∈ W := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases h : a = b
    · exact ⟨a,.inl h,∅,empty_subset _,(LoopSet.empty _).stroke _,by simp⟩
    by_cases ht : a ∈ D
    · exact ⟨a,.inr ⟨ht,.inl rfl⟩,∅,empty_subset _,(LoopSet.empty _).stroke _,by simp⟩
    obtain ⟨d,hd,he⟩ := hs.ends h
    subst a
    have h₁ : B.Incident (B.src d) d.1 := by
      rcases d with ⟨i,_|_⟩
      · exact .head _ _
      · exact .tail _ _
    have h₂ : B.Incident (B.tgt d) d.1 := by
      rcases d with ⟨i,_|_⟩
      · exact .tail _ _
      · exact .head _ _
    have hh := (hl.uniform (fun f hf hc => g.outside ht hf (hw hc)) h₁).mp ha
    obtain ⟨c,hc,T,hT,hb,hW⟩ := ih _ (erase_ssubset hd) (hs.peel hd) ⟨_,h₂,.inl hh⟩
    have hm : B.Step d.1 (B.src d) (B.tgt d) := by
      rcases d with ⟨i,_|_⟩
      · exact .inr ⟨rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
    refine ⟨c,?_,_,toggle_sub.trans (union_subset (singleton_subset_iff.mpr hd)
      (hT.trans (erase_subset _ _))),hm.stroke.join hb,?_⟩
    · rcases hc with rfl|⟨hc,rfl|⟨e,he,h⟩⟩
      · exact .inl rfl
      · exact .inr ⟨hc,.inr (hm.active hd).2⟩
      exact .inr ⟨hc,.inr ⟨_,mem_of_mem_erase he,h⟩⟩
    · intro e he
      rcases mem_union.mp (toggle_sub he) with h|h
      · rw [mem_singleton.mp h]
        exact hh
      exact hW e h

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialStrand
section
/-!
# Splitting the original cut into short steps

At every step, a single spoke of the ball is removed or an excursion
through just one branch is removed. The remainder is again a strand.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}
variable [DecidableEq E] [Fintype E] [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {D : Finset Y} {a b c r : Y} {k : ℕ} {q : X}
    {f : E} {Q : Finset X}

def Clean (A : Arcs E X) (H : Finset E) (q : X) (S : Finset E) :=
  ∀ e ∈ S, e ∉ H → A.tail e ∉ A.piece Hᶜ q

def Segment (A : Arcs E X) (F H : Finset E) (q : X) (T : Finset E) :=
  (∃ e ∈ H, T = {e}) ∨ ∃ f W, A.Exit Fᶜ (A.piece Hᶜ q) f W ∧ ∀ e ∈ T, A.tail e ∈ W

omit [Fintype X] [Fintype E] [DecidableEq X] in
lemma toggle_smaller (ht : T ⊆ S) (hn : T.Nonempty) : toggle S T ⊂ S := by
  obtain ⟨e,he⟩ := hn
  constructor
  · intro f hf
    rcases mem_union.mp (toggle_sub hf) with h|h
    · exact h
    exact ht h
  · intro h
    exact mem_toggle.mp (h (ht he)) (iff_of_true (ht he) he)

omit [Fintype Y] in
lemma Strand.peel (hs : B.Strand D S) (hn : S.Nonempty)
    (g : B.ShortTree D H F r k) (hl : A.Local B)
    (ht : A.Skeleton Fᶜ Hᶜ) (hc : A.Clean H q S) :
    ∃ T ⊆ S, toggle S T ⊂ S ∧ B.Strand D T ∧ B.Strand D (toggle S T) ∧
      A.Segment F H q T := by
  obtain ⟨d,b,h⟩ := hs.starting hn
  have hd := h.1
  have hh := orientedStep B d
  by_cases he : d.1 ∈ H
  · have hm : B.tgt d ∈ D := by
      have := (g.live _).mp he
      rcases d with ⟨i,_|_⟩
      · exact this.1
      · exact this.2
    have hz := h.split hh.stroke (.inr ⟨hm,(hh.active hd).2⟩)
    have ht := singleton_subset_iff.mpr hd
    exact ⟨_,ht,toggle_smaller ht (singleton_nonempty _),hz.1,hz.2,.inl ⟨_,he,rfl⟩⟩
  obtain ⟨f,W,hw,ha⟩ := (ht.vertex q).cover ht (hc _ hd he)
  have he' : B.Incident (B.tgt d) d.1 := by
    rcases d with ⟨i,_|_⟩
    · exact .tail _ _
    · exact .head _ _
  obtain ⟨c,hc,L,hL,hb,ho⟩ := hl.follow g (hw.inside g) (h.2.1.peel hd) ⟨_,he',.inl ha⟩
  have hx : c = b ∨ c ∈ D ∧ B.Active S c := by
    rcases hc with h|⟨hc,rfl|⟨e,he,h⟩⟩
    · exact .inl h
    · exact .inr ⟨hc,(hh.active hd).2⟩
    exact .inr ⟨hc,e,mem_of_mem_erase he,h⟩
  have ht := toggle_sub.trans (union_subset (singleton_subset_iff.mpr hd)
    (hL.trans (erase_subset _ _)))
  have hz : (toggle {d.1} L).Nonempty :=
    ⟨d.1,mem_toggle.mpr fun h => notMem_erase _ _ (hL (h.mp (mem_singleton_self _)))⟩
  have hw' := h.split (hh.stroke.join hb) hx
  refine ⟨_,ht,toggle_smaller ht hz,hw'.1,hw'.2,.inr ⟨_,_,hw,?_⟩⟩
  intro e he
  rcases mem_union.mp (toggle_sub he) with h|h
  · rw [mem_singleton.mp h]
    exact ha
  exact ho e h

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialGuardLight
section
/-!
# Every segment of a guard cut has bounded mass
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}
variable [DecidableEq E] [Fintype E] [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {D : Finset Y} {a b c r : Y} {k : ℕ} {q : X}
    {f : E} {Q : Finset X}
variable {Z : Type*} [Fintype Z] {G : SimpleGraph Z} {I : Incidence G X}
    {M : Medial I} {R : I.Representatives} {J : Finset Z} {K : ℕ}

structure Guard (A : Arcs E X) (B : Arcs E Y) (D : Finset Y) (H F : Finset E)
    (r : Y) (k : ℕ) (q : X) (M : Medial I) (R : I.Representatives) (J : Finset Z) : Prop where
  tree : B.ShortTree D H F r k
  dual : A.Dual B
  localArcs : A.Local B
  skeleton : A.Skeleton Fᶜ Hᶜ
  order : ∀ U, (A.border U).card = 2 * M.order U
  balanced : ∀ U, R.mass J U ≤ M.order U ∨ R.mass J Uᶜ ≤ M.order U
  big : 5 * k < J.card
  center : ∀ U, A.Shore Fᶜ U → q ∉ U → 2 * R.mass J U ≤ J.card

namespace Guard
variable (g : A.Guard B D H F r k q M R J)
include g

theorem none_live (ht : A.Tracks F ∅ U) (hq : q ∉ U) : U = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  exact hq ((g.skeleton.one x q (· ∈ U) (fun e he =>
    out_border.mp (fun h => notMem_empty _ ((ht _ (mem_compl.mp he)).mp h)))).mp hx)

theorem one_live (he : e ∈ H) (ht : A.Tracks F {e} U) (hq : q ∉ U) :
    R.mass J U ≤ k := by
  by_cases hn : e ∈ F
  · have hh : A.Tracks F ∅ U := by
      intro f hf
      rw [ht _ hf]
      simp [show f ≠ e from fun h => hf (h.symm ▸ hn)]
    rw [g.none_live hh hq,R.mass_empty]
    exact Nat.zero_le _
  have hw : A.Wall Fᶜ e U :=
    ⟨mem_compl.mpr hn,fun f hf => (ht f (mem_compl.mp hf)).trans mem_singleton⟩
  have ha := (g.tree.live _).mp he
  have hs : B.Strand D {e} := .inr ⟨_,ha.1,_,ha.2,Stroke.single _ _⟩
  have hh := g.dual.length_of_tracks g.tree hs ht
  rw [card_singleton,g.order] at hh
  have := g.center U ⟨_,hw⟩ hq
  have := R.mass_add_compl J U
  have := g.balanced U
  omega

theorem branch (h : A.Exit Fᶜ (A.piece Hᶜ q) f W)
    (ht : A.Tracks F T U) (hq : q ∉ U) (hw : ∀ e ∈ T, A.tail e ∈ W) :
    R.mass J U ≤ k := by
  have hm : q ∉ W := disjoint_left.mp h.out (mem_own _ _ _)
  have he : f ∈ H := h.inside g.tree h.wall.edge
  have hh : A.Tracks F {f} W :=
    fun e he => (h.wall.crosses _ (mem_compl.mpr he)).trans mem_singleton.symm
  apply le_trans _ (g.one_live he hh hm)
  apply R.mass_mono
  intro x hx
  by_contra hn
  have hz := h.wall.compl.zone g.skeleton.one
  obtain ⟨e,he,ha,_,hb⟩ := hz.change (mem_compl.mpr hn) (mem_compl.mpr hm) hx hq
  exact mem_compl.mp ha (hw e ((ht e (mem_compl.mp he)).mp (mem_border.mpr hb)))

theorem segment (h : A.Segment F H q T) (ht : A.Tracks F T U) (hq : q ∉ U) :
    R.mass J U ≤ k := by
  rcases h with ⟨e,he,rfl⟩|⟨f,W,hw,hb⟩
  · exact g.one_live he ht hq
  exact g.branch hw ht hq hb

end Guard

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialGuard
section
/-!
# A guard cannot be avoided by a heavy low-order set

Remove the excursions one by one. The order of every remaining cut
is at most twice the radius. The mass changes by at most the radius,
so it cannot switch between the two possibilities in the balance
hypothesis. This works even for a cut with many disjoint cycles.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}
variable [DecidableEq E] [Fintype E] [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {D : Finset Y} {a b c r : Y} {k : ℕ} {q : X}
    {f : E} {Q : Finset X}
variable {Z : Type*} [Fintype Z] {G : SimpleGraph Z} {I : Incidence G X}
    {M : Medial I} {R : I.Representatives} {J : Finset Z} {K : ℕ}

namespace Guard
variable (g : A.Guard B D H F r k q M R J)
include g

theorem light (hs : B.Strand D S) (ht : A.Tracks F S U) (hq : q ∉ U)
    (hc : A.Clean H q S) (hk : S.card ≤ 2*k) : R.mass J U ≤ 2*k := by
  let _ : Nonempty Y := ⟨r⟩
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · rw [g.none_live ht hq,R.mass_empty]
      exact Nat.zero_le _
    obtain ⟨L,hL,h₁,h₂,h₃,h₄⟩ := hs.peel hn g.tree g.localArcs g.skeleton hc
    obtain ⟨V,hv,hv'⟩ := g.dual.close_strand g.tree h₂ q
    have hm := g.segment h₄ hv' hv
    have hi := ih _ h₁ h₃ (ht.combine hv') (by simp [mem_toggle,hq,hv])
      (fun e he => hc e (h₁.1 he)) ((card_le_card h₁.1).trans hk)
    have hu : U ⊆ toggle U V ∪ V := xor_recover U V
    have hy := (R.mass_mono J hu).trans (R.mass_union_le J _ _)
    have hz := g.dual.length_of_tracks g.tree hs ht
    rw [g.order] at hz
    have := g.big
    have := R.mass_add_compl J U
    have := g.balanced U
    omega

theorem protects (hu : Disjoint U (A.piece Hᶜ q)) (hk : M.order U ≤ k) :
    R.mass J U ≤ M.order U := by
  have hc : A.Clean H q (A.border U) := by
    intro e he hn ht
    have hh := (piece_step A q (mem_compl.mpr hn)).mp ht
    exact mem_border.mp he
      (iff_of_false (disjoint_left.mp hu.symm ht) (disjoint_left.mp hu.symm hh))
  have hi := g.light (.inl (g.dual.even U)) (fun _ _ => Iff.rfl)
    (disjoint_left.mp hu.symm (mem_own _ _ _)) hc (by rw [g.order]; omega)
  have := g.big
  have := R.mass_add_compl J U
  have := g.balanced U
  omega

end Guard

theorem Dual.guard [Nonempty E] [Nonempty X] [Nonempty Y]
    (hd : A.Dual B) (hl : A.Local B)
    (ho : ∀ U, (A.border U).card = 2 * M.order U)
    (hb : ∀ U, R.mass J U ≤ M.order U ∨ R.mass J Uᶜ ≤ M.order U)
    (hm : 5 * k < J.card) (r : Y) :
    ∃ q, ∀ U, Disjoint U (A.piece (B.closeEdges r k)ᶜ q) →
      M.order U ≤ k → R.mass J U ≤ M.order U := by
  obtain ⟨F,hF⟩ := hd.right.shortTree r k
  have hs := hd.skeleton hF.tree hF.sub hF.spans
  obtain ⟨q,hq⟩ := hs.one.center R.site J
  have hg : A.Guard B (B.ballSites r k) (B.closeEdges r k) F r k q M R J :=
    ⟨hF,hd,hl,hs,ho,hb,hm,hq⟩
  exact ⟨q,fun _ => hg.protects⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialGuardDirect
section
/-!
# Protecting all small cuts by a single far component
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}
variable [DecidableEq E] [Fintype E] [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {D : Finset Y} {a b c r : Y} {k : ℕ} {q : X}
    {f : E} {Q : Finset X}
variable {Z : Type*} [Fintype Z] {G : SimpleGraph Z} {I : Incidence G X}
    {M : Medial I} {R : I.Representatives} {J : Finset Z} {K : ℕ}

omit [Fintype E] [DecidableEq E] in
lemma spans_piece {es : Demand.Edges X} (hs : ∀ e ∈ S, (A.tail e,A.head e) ∈ es)
    (x : X) : Sweep.Spans es (A.piece S x) := by
  intro U hu hn
  obtain ⟨y,hy⟩ := hn
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr hu.2
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  obtain ⟨e,he,ha,hb,hc⟩ := (zone_piece _ _ _).change (hu.1 hy) hz hy hz'
  refine ⟨_,hs _ he,?_,(Demand.split_pair _ _ _).mpr hc⟩
  intro v hv
  rcases mem_insert.mp hv with h|h
  · rw [h]; exact ha
  rw [mem_singleton.mp h]
  exact hb

variable {N : Type*} [DecidableEq Z] {es far : Demand.Edges X}
    {ds : Demand.Charges X} {lo hi : ℤ} {names : M.Names R K J N} {marks : Finset N}

theorem Dual.guard_site [Nonempty E] [Nonempty X] [Nonempty Y]
    (hd : A.Dual B) (hl : A.Local B)
    (ho : ∀ U, (A.border U).card = 2 * M.order U)
    (hb : R.Balanced M.order (K/2) J) (hw : J.card = K+1)
    (hp : M.Pricing K es ds lo hi) (ctx : names.Context marks)
    (r : Y) :
    ∃ x, ∀ U, Disjoint U (A.piece (B.closeEdges r (K/5))ᶜ x) → Sweep.cutSize es U ≤ 2*((K/5 : ℕ) : ℤ) →
        Sweep.AllDirect es ds (names.masks marks) lo U := by
  obtain ⟨x,hx⟩ := hd.guard (k := K/5) hl ho ((balanced_all_iff hw.le).mpr hb) (by omega) r
  refine ⟨x,?_⟩
  intro U hu hl C hc
  apply ctx.initial_direct hp hc
  have he := hc.cut_le
  rw [hp.size] at hl
  have hm := hx U hu (by omega)
  have := R.mass_mono J hc.subset
  rw [hp.size,hp.size] at he
  rw [hp.size,R.sweep_mass]
  omega

theorem Dual.guard_direct [Nonempty E] [Nonempty X] [Nonempty Y]
    (hd : A.Dual B) (hl : A.Local B)
    (ho : ∀ U, (A.border U).card = 2 * M.order U)
    (hb : R.Balanced M.order (K/2) J) (hw : J.card = K+1)
    (hp : M.Pricing K es ds lo hi) (ctx : names.Context marks)
    (r : Y) (hf : ∀ e ∉ B.closeEdges r (K/5), (A.tail e,A.head e) ∈ far) :
    ∃ Q : Finset X, Q.Nonempty ∧ Sweep.Spans far Q ∧
      ∀ U, Disjoint U Q → Sweep.cutSize es U ≤ 2*((K/5 : ℕ) : ℤ) →
        Sweep.AllDirect es ds (names.masks marks) lo U := by
  obtain ⟨x,hx⟩ := hd.guard_site hl ho hb hw hp ctx r
  exact ⟨_,⟨x,mem_own _ _ _⟩,spans_piece (fun e he => hf e (mem_compl.mp he)) x,hx⟩

end Planar.Tree.Radial.Arcs
end

-- Planar.PlaneGuardAccess
section
/-!
# Uniform access to the guard masks and their components
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}
open Rotation Drawing PlaneAccess
open scoped Classical

namespace PlaneCase
variable (p : PlaneCase x G K W)

theorem guardAccess {z : ∀ i, Vertex (p.rotation i)}
    (hz : Can x (fun i => (vertices p.graph p.plane p.table).code i (z i)))
    (hr : Can x (fun i => p.data.inc.sites.code i (r i))) :
    Can x (fun i => (darts G p.graph).subsetCode i
      ((radial (p.rotation i)).closeEdges (z i) (K i/5))ᶜ) ∧
    Can x (fun i => p.data.inc.sites.subsetCode i ((ordinary (p.rotation i)).piece
      ((radial (p.rotation i)).closeEdges (z i) (K i/5))ᶜ (r i))) := by
  obtain ⟨s⟩ := p.pins
  have hf := s.radial.far_code hz (p.bound.divide 5 (by decide))
  exact ⟨hf,s.ordinary.piece_code hf hr⟩

theorem guardSpans (i : X) (z : Vertex (p.rotation i)) (t : Edge (G i))
    {far : Demand.Edges (Edge (G i))}
    (hf : ∀ e ∉ (radial (p.rotation i)).closeEdges z (K i / 5),
      (Sweep.Medial.site e, Sweep.Medial.site (p.rotation i e)) ∈ far) :
    let Q := (ordinary (p.rotation i)).piece ((radial (p.rotation i)).closeEdges z (K i/5))ᶜ t
    Q.Nonempty ∧ Sweep.Spans far Q :=
  ⟨⟨t,Arcs.mem_own _ _ _⟩,Arcs.spans_piece (fun e he => hf e (Finset.mem_compl.mp he)) t⟩

end PlaneCase

end Planar.Stack
end

-- Planar.MachinePlaneProtect
section
/-!
# The two protected systems of a short contact path
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Tree.Radial Integrate PlaneAccess

noncomputable def shoreArcs (i : X) :=
  restrict (ordinary (u.plane.rotation i)) (u.shore i) Finset.univ

noncomputable def distant (i : X) (r : Vertex (u.plane.rotation i)) :=
  ((radial (u.plane.rotation i)).closeEdges r (K i/5))ᶜ

noncomputable def safe (i : X) (r : Vertex (u.plane.rotation i)) (a : Edge (G i)) :=
  (ordinary (u.plane.rotation i)).piece (u.distant i r) a

noncomputable def safeArcs (i : X) (r : Vertex (u.plane.rotation i)) (a : Edge (G i)) :=
  restrict (ordinary (u.plane.rotation i)) (u.safe i r a) (u.distant i r)

theorem shorePart (i : X) :
    Part (ordinary (u.plane.rotation i)) (u.shore i) (u.shoreArcs i) :=
  restricted _ (l := (darts G u.plane.graph).rows i) (fun _ _ => Finset.mem_univ _)
    (u.spans i).2

theorem safePart (i : X) (r : Vertex (u.plane.rotation i)) (a : Edge (G i)) :
    (u.safe i r a).Nonempty ∧
      Part (ordinary (u.plane.rotation i)) (u.safe i r a) (u.safeArcs i r a) := by
  let l := (u.distant i r).toList
  have he (e) (h : e ∉ (radial (u.plane.rotation i)).closeEdges r (K i/5)) : e ∈ l :=
    Finset.mem_toList.mpr (Finset.mem_compl.mpr h)
  let A := ordinary (u.plane.rotation i)
  have hc := u.plane.guardSpans i r a (far := l.map (ends A))
    (fun e h => List.mem_map.mpr ⟨e,he e h,rfl⟩)
  exact ⟨hc.1,restricted _ (l := l) (fun _ h => Finset.mem_toList.mp h) hc.2⟩

theorem protectedData {r : ∀ i, Vertex (u.plane.rotation i)} {a : ∀ i, Edge (G i)}
    (hr : Can x (fun i => u.plane.survey.radial.code i (r i)))
    (ha : Can x (fun i => u.plane.survey.sites.code i (a i))) :
    Can x (fun i => u.plane.survey.sites.subsetCode i (u.shore i)) ∧
    Can x (fun i => u.plane.survey.sites.subsetCode i (u.safe i (r i) (a i))) ∧
    Can x (fun i => u.plane.survey.darts.subsetCode i (u.shoreArcs i)) ∧
    Can x (fun i => u.plane.survey.darts.subsetCode i (u.safeArcs i (r i) (a i))) := by
  obtain ⟨hfar,hc⟩ := u.plane.guardAccess (z := r) (r := a) hr ha
  have h := u.lower
  rw [u.sites] at h
  have hp := u.plane.survey.primal
  exact ⟨h,hc,canRestrict hp (S := u.shore) h u.plane.survey.darts.univSet,
    canRestrict hp (S := fun i => u.safe i (r i) (a i))
      (T := fun i => u.distant i (r i)) hc hfar⟩

end Planar.Stack.PlaneCall
end

-- Planar.MachineSparse
section
/-!
# Bounded signed discrepancy records

An ordinary dart belongs to just one charged rim, so two sets of
darts suffice to describe the nonzero discrepancies. The record
also specifies two radial endpoints, one guard seed and one extra
protected site.
-/

namespace Planar.Stack.Integrate

structure Record (E R V : Type) where
  start : R
  finish : R
  seed : V
  extra : V
  pos : Finset E
  neg : Finset E

namespace Record
variable {E R V F : Type} (q : Record E R V)

def Small (k : ℕ) := q.pos.card ≤ k ∧ q.neg.card ≤ k

def discrepancy [DecidableEq E] (_ : F) (e : E) :=
  Demand.bit (e ∈ q.pos) - Demand.bit (e ∈ q.neg)

end Record
end Planar.Stack.Integrate

namespace Planar.Stack.Integrate
open Tree.Radial Sweep.Incidence Sweep.Incidence.Indexed
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V E F R : X → Type}
    [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (R i)]
    {A : ∀ i, Arcs (E i) (V i)} {B : ∀ i, Arcs (E i) (R i)}
    {star : ∀ i, F i → Finset (V i)} {rim : ∀ i, F i → Finset (E i)}
    {a b : ∀ i, R i} {c : ∀ i, E i → ℤ}
    {δ : ∀ i, F i → E i → ℤ} {f : ∀ i, F i → V i → ℤ}

namespace Survey
variable (s : Survey x A B star rim)

noncomputable def recordCode (i : X) (q : Record (E i) (R i) (V i)) :=
  pair (s.radial.code i q.start) (pair (s.radial.code i q.finish)
    (pair (s.sites.code i q.seed) (pair (s.sites.code i q.extra)
      (pair (s.darts.subsetCode i q.pos) (s.darts.subsetCode i q.neg)))))

theorem records (k : ℕ) :
    ∃ L : ∀ i, List (Record (E i) (R i) (V i)),
      Can x (fun i => pack (s.recordCode i) (L i)) ∧ ∀ i q, q.Small k → q ∈ L i := by
  obtain ⟨l,h,ok⟩ := s.darts.shortSets k
  let src := fun i => s.radial.rows i ×ˢ (s.radial.rows i ×ˢ (s.sites.rows i ×ˢ
    (s.sites.rows i ×ˢ (l i ×ˢ l i))))
  let f := fun i => prodCode (s.radial.code i) (prodCode (s.radial.code i)
    (prodCode (s.sites.code i) (prodCode (s.sites.code i)
      (prodCode (s.darts.subsetCode i) (s.darts.subsetCode i)))))
  let build := fun i (a : R i × R i × V i × V i × Finset (E i) × Finset (E i)) =>
    Record.mk a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
  have hh : Can x (fun i => pack (f i) (src i)) := s.radial.listed.product
    (s.radial.listed.product (s.sites.listed.product (s.sites.listed.product (h.product h))))
  refine ⟨_,hh.mapList s.recordCode build (Can.item _ _ _),?_⟩
  intro i q hq
  refine List.mem_map.mpr ⟨(q.start,q.finish,q.seed,q.extra,q.pos,q.neg),?_,rfl⟩
  simp [src,s.radial.covers,s.sites.covers,ok,hq.1,hq.2]

theorem discrepancy {q : ∀ i, Record (E i) (R i) (V i)}
    (hq : Can x (fun i => s.recordCode i (q i))) :
    Uniform₂ x s.charges.code s.darts.code
      (fun i j e => zcode ((q i).discrepancy j e)) := by
  unfold recordCode at hq
  apply Uniform₂.of_call
  intro Y y arg _ a hx _ ha
  have he (S : ∀ i, Finset (E i)) (hs : Can x (fun i => s.darts.subsetCode i (S i))) :
      Can y (fun j => zcode (Demand.bit (a j ∈ S (arg j)))) := by
    have hh := s.darts.memberOf arg (S := fun j => S (arg j)) (a := a)
      (hx.trans (hs.reindex arg)) ha
    apply (hh.ite (Can.const _ (zcode 1)) (Can.const _ (zcode 0))).congr
    intro j
    by_cases h : a j ∈ S (arg j) <;> simp [h,Demand.bit]
  exact (he (fun i => (q i).pos) hq.snd.snd.snd.snd.fst).zsub
    (he (fun i => (q i).neg) hq.snd.snd.snd.snd.snd)

end Survey
end Planar.Stack.Integrate
end

-- Planar.MachinePlaneRecords
section
/-!
# A uniform list for all bounded records in one plane call
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Tree.Radial Integrate PlaneAccess

abbrev Probe (i : X) := Record (G i).Dart (Vertex (u.plane.rotation i)) (Edge (G i))

abbrev Labels (i : X) := PlaneCase.DemandIndex (G := G) i → Edge (G i) → ℤ

def Fits (i : X) (q : u.Probe i) (v : Labels (G := G) i) :=
  Measured (ordinary (u.plane.rotation i)) (radial (u.plane.rotation i)) (u.plane.charged i)
    (u.shoreArcs i) (u.safeArcs i q.start q.seed) q.start q.finish q.discrepancy v

def Found (i : X) (q : u.Probe i) (l : List (Labels (G := G) i)) :=
  ∀ v, u.Fits i q v → ∃ z ∈ l, Sweep.Incidence.Answer (u.plane.supports i)
    (u.plane.costs i) (u.shore i ∪ u.safe i q.start q.seed ∪ {q.extra}) v z

noncomputable def labelCode := u.plane.survey.matrixCode

theorem solveRecord {q : ∀ i, u.Probe i}
    (hq : Can x (fun i => u.plane.survey.recordCode i (q i))) :
    Produces x (fun i => pack (u.labelCode i)) (fun i => u.Found i (q i)) := by
  let s := u.plane.survey
  have hd := s.discrepancy (q := q) hq
  unfold Survey.recordCode at hq
  obtain ⟨hp,hq',ht,hu⟩ := u.protectedData
    (r := fun i => (q i).start) (a := fun i => (q i).seed) hq.fst hq.snd.snd.fst
  exact s.answers (a := fun i => (q i).start) (b := fun i => (q i).finish)
    (δ := fun i => (q i).discrepancy) (r := fun i => (q i).extra)
    u.plane.box u.plane.box_sites u.plane.box_labels hq.fst hq.snd.fst hd
    hp hq' ht hu hq.snd.snd.snd.fst (fun i => (u.spans i).1)
    (fun i => (u.safePart i _ _).1) u.shorePart (fun i => (u.safePart i _ _).2)

theorem readRecords (k : ℕ) :
    Produces x (fun i => pack (u.labelCode i)) (fun i l =>
      ∀ q : u.Probe i, q.Small k → u.Found i q l) := by
  let c := u.plane.survey.recordCode
  obtain ⟨l,hl,ok⟩ := u.plane.survey.records k
  have h : ∃ f : ∀ i, u.Probe i → List (Labels (G := G) i),
      Uniform x c (fun i q => pack (u.labelCode i) (f i q)) ∧ ∀ i q, u.Found i q (f i q) := by
    apply Uniform.build c (fun i => pack (u.labelCode i)) u.Found
    intro Y y arg q hx hq
    exact (u.pull arg hx).solveRecord (q := q) hq
  obtain ⟨f,hf,he⟩ := h
  have ha := hf.call (fun t : Entry l => t.arg) (fun t => t.val)
    (Can.outer x c l) (Can.item x c l)
  refine ⟨_,hl.flatMapList u.labelCode f ha,?_⟩
  intro i q hq v hv
  obtain ⟨z,hz,ans⟩ := he i q v hv
  exact ⟨z,List.mem_flatMap.mpr ⟨q,ok i q hq,hz⟩,ans⟩

end Planar.Stack.PlaneCall
end

-- Planar.MachineRankBound
section
/-!
# Bounding the number of cycles in a three-color interface

Any cut supported on the interface is a union of monochromatic
components. Each edge left out of a spanning forest on the radial
side determines such a cut which crosses it and no other omitted
edge. A constant bound on the number of components therefore gives
a constant bound on the number of omitted edges.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs Stack.Integrate
open scoped Classical
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {L : List E} {F H S T : Finset E} {r b : ℕ}

def boundary (P : Arcs E V) (X Y : Finset V) := P.border X ∪ P.border Y

noncomputable def cells (es : Demand.Edges V) (X Y : Finset V) :=
  components es X ∪ components es Y ∪ components es (X ∪ Y)ᶜ

def FewCuts (P : Arcs E V) (H : Finset E) (r : ℕ) :=
  ∃ J : Finset (Finset V), J.card ≤ r ∧ ∀ Z, P.border Z ⊆ H → Z ∈ J

theorem cells_cover (es : Demand.Edges V) (X Y : Finset V) (x : V) :
    ∃ C ∈ cells es X Y, x ∈ C := by
  let f := fun T => ∃ C ∈ components es T, x ∈ C
  have he (T : Finset V) (h : x ∈ T) : f T := by
    obtain ⟨C,hc,hm⟩ := (spans_singleton es x).component (singleton_nonempty x)
      (singleton_subset_iff.mpr h)
    exact ⟨C,mem_components.mpr hc,singleton_subset_iff.mp hm⟩
  by_cases hx : x ∈ X
  · obtain ⟨C,hc,hm⟩ := he X hx
    exact ⟨C,mem_union_left _ (mem_union_left _ hc),hm⟩
  by_cases hy : x ∈ Y
  · obtain ⟨C,hc,hm⟩ := he Y hy
    exact ⟨C,mem_union_left _ (mem_union_right _ hc),hm⟩
  obtain ⟨C,hc,hm⟩ := he (X ∪ Y)ᶜ (by simp [hx,hy])
  exact ⟨C,mem_union_right _ hc,hm⟩

theorem cells_inside (h : Disjoint X Y) {C : Finset V}
    (hc : C ∈ cells (L.map (ends P)) X Y) :
    ∀ a ∈ L, P.tail a ∈ C → P.head a ∈ C → a ∉ boundary P X Y := by
  intro a _ ht hh
  have hm := Finset.disjoint_left.mp h
  have hn := Finset.disjoint_right.mp h
  simp only [cells,mem_union,mem_components] at hc
  simp only [boundary,mem_union,mem_border]
  rcases hc with (hc | hc) | hc
  · have h₁ := hc.subset ht
    have h₂ := hc.subset hh
    simp [h₁,h₂,hm h₁,hm h₂]
  · have h₁ := hc.subset ht
    have h₂ := hc.subset hh
    simp [h₁,h₂,hn h₁,hn h₂]
  · obtain ⟨h₁,h₂⟩ := notMem_union.mp (mem_compl.mp (hc.subset ht))
    obtain ⟨h₃,h₄⟩ := notMem_union.mp (mem_compl.mp (hc.subset hh))
    simp [h₁,h₂,h₃,h₄]

theorem cells_bound (h : Disjoint X Y) (hk : (cells (L.map (ends P)) X Y).card ≤ r) :
    FewCuts P (boundary P X Y) (2^r) := by
  let es := L.map (ends P)
  let J := cells es X Y
  refine ⟨J.powerset.image (fun M => M.biUnion id),?_,?_⟩
  · exact card_image_le.trans ((card_powerset J).le.trans
      (Nat.pow_le_pow_right (by decide) hk))
  intro Z hz
  let M := J.filter (fun C => C ⊆ Z)
  refine mem_image.mpr ⟨M,mem_powerset.mpr (filter_subset _ _),?_⟩
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨C,hc,hx⟩
    exact (mem_filter.mp hc).2 hx
  intro hx
  obtain ⟨C,hc,hx'⟩ := cells_cover es X Y x
  have hs : Spans es C := by
    simp only [cells,mem_union,mem_components] at hc
    rcases hc with (hc | hc) | hc <;> exact hc.connected
  refine ⟨C,mem_filter.mpr ⟨hc,?_⟩,hx'⟩
  intro y hy
  by_contra hn
  obtain ⟨e,he,hin,hsp⟩ := hs.split_edge ⟨⟨x,hx',hx⟩,y,hy,hn⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact cells_inside h hc a ha (hin (mem_insert_self ..))
    (hin (mem_insert_of_mem (mem_singleton_self _)))
    (hz (mem_border.mpr ((Demand.split_pair ..).mp hsp)))

noncomputable def active (D : Arcs E R) (H : Finset E) := univ.filter (D.Active H)

theorem forest [Nonempty V] [Nonempty R] (hd : P.Dual D) (hc : FewCuts P H r) :
    ∃ F ⊆ H, D.EdgeForest F ∧ F.card ≤ (active D H).card ∧ (H \ F).card ≤ r := by
  have hs : D.Supported H ∅ (active D H) := fun x hx =>
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,Linked.refl _ _ _⟩
  obtain ⟨F,_,hf,tree,span,hk⟩ := (EdgeForest.empty D).grow (empty_subset _) hs
  obtain ⟨J,hj,he⟩ := hc
  refine ⟨F,hf,tree,by simpa using hk,?_⟩
  have ho := hd.skeleton tree hf span
  have hu (e : E) (hm : e ∈ H \ F) : ∃ U, P.Wall Fᶜ e U :=
    ho.wall e (mem_compl.mpr (mem_sdiff.mp hm).2)
      (by simpa using (mem_sdiff.mp hm).1)
  choose! u hu using hu
  apply le_trans _ hj
  refine card_le_card_of_injOn u ?_ ?_
  · intro e hm
    apply he
    intro a ha
    by_cases h : a ∈ F
    · exact hf h
    rw [((hu e hm).crosses a (mem_compl.mpr h)).mp ha]
    exact (mem_sdiff.mp hm).1
  · intro e hm f hn h
    have hh := (hu e hm).edge
    rw [h] at hh
    exact ((hu f hn).crosses e (hu e hm).live).mp hh

end Planar.Sweep.Short
end

-- Planar.RadialGuardSupport
section
/-!
# All spokes of a short connected support lie in the ball
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}
variable [DecidableEq E] [Fintype E] [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {D : Finset Y} {a b c r : Y} {k : ℕ} {q : X}
    {f : E} {Q : Finset X}

lemma Linked.in_ball (h : B.Linked S a r) (hk : S.card ≤ k) :
    a ∈ B.ballSites r k := by
  obtain ⟨T,ht,he⟩ := h.stroke
  have hn : B.Near univ {r} k a := ⟨r,mem_singleton_self _,T,subset_univ _,he,
    (card_le_card ht).trans hk⟩
  exact mem_filter.mpr ⟨mem_univ _,hn.depth_le_bound⟩

lemma Clumped.close_edges (h : B.Clumped S) (hr : B.Active S r) (hk : S.card ≤ k) :
    S ⊆ B.closeEdges r k := by
  intro e he
  exact mem_inside.mpr ⟨mem_univ _,
    (h _ (Active.tail B he) r hr).in_ball hk,(h _ (Active.head B he) r hr).in_ball hk⟩

lemma Clumped.zero_far (h : B.Clumped S) (hr : B.Active S r) (hk : S.card ≤ k)
    {w : E → ℤ} (hw : ∀ e ∉ S, w e = 0) : ∀ e ∉ B.closeEdges r k, w e = 0 :=
  fun e he => hw e (fun ht => he (h.close_edges hr hk ht))

end Planar.Tree.Radial.Arcs
end

-- Planar.MachineDivergence
section
/-!
# Local divergence on the radial graph

A sum of absolute divergences measures the number of unpaired ends.
We use signed ordinary cuts as the coefficients of the radial flow.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

def sectionAt (D : Arcs E R) (S : Finset E) (x : R) :=
  S.filter (fun e => D.tail e = x ∨ D.head e = x)

def flux (c : E → ℤ) (S : Finset E) (e : E) := if e ∈ S then c e else 0

def fee (D : Arcs E R) (c : E → ℤ) (x : R) (e : E) :=
  c e * D.cut {x} e

def div (D : Arcs E R) (c : E → ℤ) (S : Finset E) (x : R) :=
  ∑ e ∈ S, fee D c x e

def mass (D : Arcs E R) (c : E → ℤ) (S : Finset E) :=
  ∑ x, (div D c S x).natAbs

def regular (D : Arcs E R) := ∀ a, D.tail a ≠ D.head a

def oriented (c : E → ℤ) (S : Finset E) := ∀ a ∈ S, (c a).natAbs = 1

theorem mem_section : a ∈ sectionAt D S x ↔ a ∈ S ∧ D.Touch x a := mem_filter

theorem div_flow (h : D.Flow (flux c S) x y) (z : R) :
    div D c S z = Arcs.bit {z} x - Arcs.bit {z} y := by
  rw [← h (Arcs.bit {z})]
  simp [Arcs.pair,flux,div,fee,Arcs.cut,ite_mul]

theorem fee_outside (h : ¬ D.Touch x a) : fee D c x a = 0 := by
  obtain ⟨hl,hh⟩ := not_or.mp h
  simp [fee,Arcs.cut,Arcs.gradient,Arcs.bit,hl,hh]

theorem fee_inside (hd : regular D) (h : D.Touch x a) :
    (fee D c x a).natAbs = (c a).natAbs := by
  rcases h with rfl | rfl <;>
    simp [fee,Arcs.cut,Arcs.gradient,Arcs.bit,hd a,(hd a).symm]

theorem div_section (D : Arcs E R) (c : E → ℤ) (S : Finset E) (x : R) :
    div D c S x = ∑ e ∈ sectionAt D S x, fee D c x e := by
  symm
  exact sum_subset (filter_subset _ _) (fun a ha h => fee_outside
    (fun ht => h (mem_section.mpr ⟨ha,ht⟩)))

theorem div_sub (h : T ⊆ S) (D : Arcs E R) (c : E → ℤ) (x : R) :
    div D c (S \ T) x + div D c T x = div D c S x :=
  sum_sdiff h

theorem flux_border (h : P.border X ⊆ H) :
    flux (P.cut X) H = P.cut X := by
  funext e
  by_cases he : e ∈ H
  · exact if_pos he
  have hn := mt (@h e) he
  have hh := P.cut_abs X e
  simp only [hn,if_false] at hh
  rw [flux,if_neg he]
  omega

theorem div_zero (h : P.Dual D) (hs : P.border X ⊆ H) (x : R) :
    div D (P.cut X) H x = 0 := by
  have hz : D.Flow (flux (P.cut X) H) x x := by
    rw [flux_border hs]
    exact (h.closed (Arcs.bit X)).flow _
  exact (div_flow hz x).trans (sub_self _)

end Planar.Sweep.Short
end
