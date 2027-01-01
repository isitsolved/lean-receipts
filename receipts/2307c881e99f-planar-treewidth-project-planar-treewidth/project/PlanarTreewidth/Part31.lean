import PlanarTreewidth.Part30

/-!
# The screen and its bound
-/

set_option linter.unusedSectionVars false

-- Planar.MachinePlaneHidden
section
/-!
# All held comparison label sums

The enumeration depends only on the common plane call. It includes
the correct sum for every hidden group and every possible seed.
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
variable {L : List (Finset (G i).Dart)} {c : Sweep.Local.Colors (Edge (G i))}
    {v : Edge (G i)} {l : List (Labels (G := G) i)}

def Corrected (i : X) (c : Sweep.Local.Colors (Edge (G i))) (v : Edge (G i))
    (a : Labels (G := G) i) :=
  ∃ (m : ℕ) (R : Fin m → PlaneCase.DemandIndex (G := G) i → Prop)
    (J : Fin m → Finset (Edge (G i))),
    Sweep.Local.Corrections c (u.plane.supports i) (u.plane.costs i)
      (u.plane.ordinals i) v R J ∧
    (∀ k, Sweep.cutSize (u.plane.data.edges i) (J k) ≤ lowLimit (K i)) ∧
    Sweep.Incidence.Equivalent (u.plane.supports i) a
      (c.alpha (u.plane.supports i) +
        Sweep.Incidence.lift (Sweep.Incidence.ind (Sweep.Local.joined J univ)))

theorem rest_iff (c : Sweep.Local.Colors (Edge (G i))) (L : List (Finset (G i).Dart))
    (j : PlaneCase.DemandIndex (G := G) i) :
    j ∈ u.rest i c.G c.U L ↔ c.hidden (u.plane.supports i j) ∧ ∀ k, ¬ u.assignedAt i c L k j := by
  rw [u.supports_eq]
  unfold rest assignedAt pieceLabels
  exact remaining_iff c j

theorem hiddenSums (r : ℕ) :
    Produces x (fun i => pack (u.labelCode i)) (fun i l =>
      ∀ c : Sweep.Local.Colors (Edge (G i)), u.ShortGroup i r c.G c.U →
        ∀ v, ∃ a ∈ l, u.Corrected i c v a) := by
  obtain ⟨p,hp,tail⟩ := u.tails r
  obtain ⟨l,hl,path⟩ := u.readRecords (errors r)
  obtain ⟨B,hB,ok⟩ := u.plane.survey.sites.sums u.plane.survey.indices (p := p) (l := l)
    hp hl (pieces r 21)
  refine ⟨B,hB,?_⟩
  intro i c h v
  obtain ⟨L,hk,hdis,ht,he⟩ := (u.bounded h).split
  obtain ⟨a,ha,ha'⟩ := tail_recovered (tail i) h hk ht he
  obtain ⟨z,J,hz,hsize,hc,hz'⟩ := correct_all (path i) v h ht hdis
  refine ⟨_,ok i a ha _ hk z hz,_,_,_,hc,hsize,?_⟩
  apply hc.sum_equiv (u.plane.expansion i).nonneg (u.plane.priced i).detects
    (u.rest_iff c L) _ hz'
  rwa [Sweep.Incidence.labels_vector]

end Planar.Stack.PlaneCall
end

-- Planar.MachinePlanePrivate
section
/-!
# The private contact at the final group
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs Local Stack.Integrate Incidence.Indexed
variable {E V I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [DecidableEq I]

theorem private_contact (P : Arcs E V) (c : Colors V) (star : I → Finset V) (l : List E)
    (j : E ⊕ I) (hj : j ∈ ord l) :
    j ∈ (contact P c.G c.T).image Sum.inl ↔ c.contact (support (ends P) star j) := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
  simp only [mem_image,Sum.inl.injEq,exists_eq_right,mem_contact c.gt,
    Colors.contact,support,ends,disjoint_insert_left,disjoint_singleton_left]
  have hl := fun h : P.tail a ∈ c.G => disjoint_left.mp c.gt h
  have hr := fun h : P.head a ∈ c.G => disjoint_left.mp c.gt h
  tauto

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
variable {L : List (Finset (G i).Dart)} {c : Sweep.Local.Colors (Edge (G i))}
    {v : Edge (G i)} {l : List (Labels (G := G) i)}

theorem privateList (r : ℕ) :
    Produces x (fun i => pack (u.plane.survey.indices.subsetCode i)) (fun i l =>
      ∀ c : Sweep.Local.Colors (Edge (G i)), u.ShortExact i r c.G c.T →
        ∃ S ∈ l, ∀ j ∈ u.plane.ordinals i, j ∈ S ↔ c.contact (u.plane.supports i j)) := by
  obtain ⟨L,hL,ok⟩ := u.ordinaryList r
  let s := u.plane.survey
  let f := fun i (T : Finset (G i).Dart) => T.image
    (Sum.inl : (G i).Dart → PlaneCase.DemandIndex (G := G) i)
  have hh : Uniform x s.darts.subsetCode (fun i T => s.indices.subsetCode i (f i T)) := by
    apply Uniform.of_call
    intro Y y arg T hx ht
    let d := s.darts.pull arg hx
    exact d.imageSet (s.indices.pull arg hx) (f := fun _ => Sum.inl)
      (U := T) (d.var.cons true) ht
  refine ⟨_,hh.map (b := s.indices.subsetCode) (f := f) hL,?_⟩
  intro i c h
  refine ⟨_,List.mem_map.mpr ⟨_,ok i _ _ (u.need h),rfl⟩,?_⟩
  rw [u.supports_eq]
  exact private_contact _ _ _ _

end Planar.Stack.PlaneCall
end

-- Planar.MachinePlaneKits
section
/-!
# Common data for all held comparisons

Seeds, guessed bits on charged faces, and possible matrices can all be
listed in advance. The private ordinary contact is listed separately.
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
variable {L : List (Finset (G i).Dart)} {c : Sweep.Local.Colors (Edge (G i))}
    {v : Edge (G i)} {l : List (Labels (G := G) i)}
open Sweep.Local

abbrev Supply (i : X) := Kit (PlaneCase.DemandIndex (G := G) i) (Edge (G i))

def KitList (i : X) (r : ℕ) (l : List (Supply (G := G) i)) :=
  ∀ c : Colors (Edge (G i)), (cells (u.plane.data.edges i) c.U c.J).card ≤ r →
    u.ShortGroup i r c.G c.U → ∀ v, ∃ q ∈ l, q.seed = v ∧
      ∃ (m : ℕ) (R : Fin m → PlaneCase.DemandIndex (G := G) i → Prop)
        (J : Fin m → Finset (Edge (G i))),
        Corrections c (u.plane.supports i) (u.plane.costs i) (u.plane.ordinals i) v R J ∧
        (∀ k, Sweep.cutSize (u.plane.data.edges i) (J k) ≤ lowLimit (K i)) ∧
        q.Fits c (u.plane.supports i) (joined J univ) (u.plane.corner i)

theorem kits (r : ℕ) :
    Produces x (fun i => pack (u.localAccess.sites.kitCode u.localAccess.labels i))
      (fun i => u.KitList i r) := by
  obtain ⟨l,hl,hflags⟩ := u.flagList r
  obtain ⟨p,hp,hsums⟩ := u.hiddenSums r
  let d := u.plane.survey.sites
  let e := u.plane.survey.indices
  let L := fun i => d.rows i ×ˢ (l i ×ˢ (l i ×ˢ (l i ×ˢ p i)))
  let f := fun i => prodCode (d.code i) (prodCode (e.subsetCode i) (prodCode (e.subsetCode i)
    (prodCode (e.subsetCode i) (u.labelCode i))))
  let build := fun i (z : Edge (G i) × Finset (PlaneCase.DemandIndex (G := G) i) ×
      Finset (PlaneCase.DemandIndex (G := G) i) × Finset (PlaneCase.DemandIndex (G := G) i) ×
      Labels (G := G) i) => Kit.mk z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hh : Can x (fun i => pack (f i) (L i)) :=
    d.listed.product (hl.product (hl.product (hl.product hp)))
  refine ⟨_,hh.mapList (d.kitCode e) build (Can.item _ _ _),?_⟩

  intro i c hc h v
  obtain ⟨a,ha,m,R,J,hcorr,hsize,he⟩ := hsums i c h v
  have hh := hflags i c hc h
  obtain ⟨F,hF,hf⟩ := hh (fun j => c.flag (u.plane.supports i j)) (Or.inr (fun _ x => x))
  obtain ⟨S,hS,hs⟩ := hh (fun j => c.tri (u.plane.supports i j) ∧ Disjoint (u.plane.supports i j) c.T)
    (Or.inl (fun _ x => x.1))
  obtain ⟨D,hD,hd⟩ := hh (fun j => c.tri (u.plane.supports i j) ∧
      u.plane.corner i j ∈ c.lastSites (joined J univ)) (Or.inl (fun _ x => x.1))
  have hm : (v,F,S,D,a) ∈ L i := by simp [L,d.covers,hF,hS,hD,ha]
  refine ⟨_,List.mem_map.mpr ⟨_,hm,rfl⟩,rfl,m,R,J,hcorr,hsize,?_⟩
  exact ⟨hf,fun j hj => (hs j).trans (and_iff_right hj),
    fun j hj _ => (hd j).trans (and_iff_right hj),markTable_eq (hcorr.subset _) he,hcorr.subset _⟩

end Planar.Stack.PlaneCall
end

-- Planar.TreeLocalPlane
section
/-!
# Common data of a plane call

All raw proposal rounds reuse the same lists. Their construction does
not depend on any previous entries in the crossing table.
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open Planar.Sweep Planar.Sweep.Local
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)

abbrev Privates (i : X) := List (Finset (PlaneCase.DemandIndex (G := G) i))
abbrev Candidates (i : X) := List (Proposal (Edge (G i)) (PlaneCase.DemandIndex (G := G) i))

structure LocalLists (r : ℕ) where
  kits : ∀ i, List (Supply (G := G) i)
  privates : ∀ i, Privates (G := G) i
  common : Can x (fun i => pack (u.localAccess.sites.kitCode u.localAccess.labels i) (kits i))
  generated : Can x (fun i => pack (u.localAccess.labels.subsetCode i) (privates i))
  valid : ∀ i, (u.localInput i).Supplied (kits i) (privates i) r (K i)
    (u.masks i) (lowPrice K n i) (lowLimit (K i)) (u.shore i)

theorem localLists (r : ℕ) : Nonempty (u.LocalLists r) := by
  obtain ⟨Q,hQ,hq⟩ := u.kits r
  obtain ⟨Z,hZ,hz⟩ := u.privateList r
  refine ⟨Q,Z,hQ,hZ,fun i => ⟨?_,hz i⟩⟩
  intro c hc hg v _
  obtain ⟨q,hq',hv,n,R,J,hr,hl,hh⟩ := hq i c hc hg v
  exact ⟨q,hq',_,hh,hv,n,R,J,hr,rfl,hl⟩

namespace LocalLists
variable {u : PlaneCall x G K W} {r : ℕ} (a : u.LocalLists r)
    {k : X → ℕ} {asks : ∀ i, Table.Requests (Edge (G i))}

noncomputable def limit (k : X → ℕ) (i : X) := (u.localInput i).size (a.kits i) (k i)

theorem rows (hk : ∃ p : Bound, ∀ i, k i ≤ p (x i).length) :
    ∃ p : Bound, ∀ i, a.limit k i ≤ p (x i).length :=
  u.localAccess.size_bound hk a.common

theorem retain (arg : Y → X) (B : ∀ j, Table.Entries (Edge (G (arg j))))
    (hx : Can y (fun j => x (arg j))) {T : ∀ j, Candidates (G := G) (arg j)}
    (ht : Can y (fun j => pack
      (u.localAccess.sites.proposalCode u.localAccess.labels (arg j)) (T j)))
    (hs : ∀ j, Input.Screened (T j) (k (arg j)))
    (hr : ∀ j n t p, asks (arg j) n t p → Table.Before (asks (arg j)) n t (B j) →
      (u.localInput (arg j)).Recovered (a.kits (arg j)) (a.privates (arg j)) (T j) p) :
    Produces y (fun j => u.a.sites.prefixCode (arg j))
      (fun j => Table.Round (a.limit k (arg j)) (asks (arg j)) (B j)) := by
  rw [u.sites]
  exact u.localAccess.round u.validInput a.common a.generated arg B hx ht hs hr

end LocalLists

end Planar.Stack.PlaneCall
end

-- Planar.MachineCallSearch
section
/-!
# Compiling the root crossing search

The source of the last contact and the filter on the three-contact
proposals are separate obligations. They can share any preprocessing of
the original plane graph.
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Planar.Sweep

noncomputable def oriented (i : X) (s : Bool) :=
  chronology (u.plane.data.edges i) (u.plane.data.charges i) (u.masks i)
    (lowPrice K n i) (u.shore i)ᶜ (u.a.sites.rows i) s

def under (i : X) : Demand.Signed → Prop := (· < cap (K := K) (n := n) i) ∘ unsigned

theorem permitted (i : X) (s : Bool) (a : Edge (G i)) (ha : a ∈ Finset.univ \ u.shore i) :
    (u.oriented i s).permit {a} :=
  (u.direct_singleton i a).permits
    (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr (Finset.mem_sdiff.mp ha).2))
    (Finset.Subset.refl _)

theorem separates (i : X) : (u.model i).Separates (u.shore i) Finset.univ := by
  obtain ⟨a,ha⟩ := (u.spans i).1
  exact Demand.refined_separates _ _ (u.connected i) ⟨a,.inl ha⟩

theorem keys (i : X) (s : Bool) (L N : Finset (Edge (G i))) :
    (u.oriented i s).SeparateKeys L N :=
  Demand.make_keys _ _ _ (u.a.sites.covers i) s _ _

structure SearchPlan where
  refs : ∀ i, Table.Family (Edge (G i)) Demand.Signed
  root : ∀ i, refs i (u.oriented i true) (under (K := K) (n := n) i) (u.shore i) Finset.univ
  contacts : ∀ i, Table.Contacts (Edge (G i))
  generated : Can x (fun i => pack (u.a.sites.contactCode i) (contacts i))
  finish : ∀ i p, Table.First (u.oriented i true) (under (K := K) (n := n) i)
      (u.shore i) Finset.univ p →
    ∀ (q : List (Step (Edge (G i)))) X T, p = q ++ [(X,T)] → Table.pairs (u.plane.data.edges i) (T \ X) Tᶜ ∈ contacts i
  limit : X → ℕ
  rows : ∃ q : Bound, ∀ i, limit i ≤ q (x i).length
  retain : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (B : ∀ j, Table.Entries (Edge (G (arg j)))),
    Can y (fun j => x (arg j)) →
    Can y (fun j => u.a.sites.prefixCode (arg j) (B j)) →
    (∀ j, Table.Sized (limit (arg j)) (B j)) →
    Can y (fun j => u.a.sites.prefixCode (arg j) (Table.transitions
      (u.plane.data.edges (arg j)) (B j) (contacts (arg j)) (u.a.sites.rows (arg j)))) →
    Produces y (fun j => u.a.sites.prefixCode (arg j))
      (fun j => Table.Round (limit (arg j)) (Table.asked (refs (arg j))) (B j))

namespace SearchPlan
variable {u : PlaneCall x G K W} (s : u.SearchPlan)

theorem read (i : X) (B : Table.Entries (Edge (G i))) :
    Table.Read (Table.First (u.oriented i true) (under (K := K) (n := n) i)
      (u.shore i) Finset.univ) B
    (Table.readings (u.plane.data.edges i) (u.shore i) Finset.univ B
      (s.contacts i) (u.a.sites.rows i)) := by
  apply Table.read_all (M := u.oriented i true) (u.a.sites.covers i)
  intro p h
  obtain ⟨T,_,hp⟩ := id h
  exact Table.last_contact hp (Permitted.hereditary ..) (u.a.sites.covers i)
    (u.plane.pricing i).spans (fun q X => s.finish i p h q X T)

theorem iterate : Produces x u.a.sites.prefixCode (fun i =>
    Table.ok (s.limit i) (Table.asked (s.refs i)) (Table.rounds (Edge (G i)))) := by
  apply u.a.sites.crossingRounds (fun i => Table.ok (s.limit i) (Table.asked (s.refs i)))
    (fun i => Table.init _ (Table.admissible _))
  · obtain ⟨q,hq⟩ := s.rows
    exact ⟨q,fun i _ _ _ hb => hb.rows.trans (hq i)⟩
  · exact fun _ _ _ _ hb => hb.width
  · intro Y y arg t B hx hb _ ok
    have ht := (u.a.sites.pull arg hx).transitions (es := fun j => u.plane.data.edges (arg j))
      (B := B) (C := fun j => s.contacts (arg j)) (hx.trans (u.input.edges.reindex arg)) hb
        (hx.trans (s.generated.reindex arg))
    exact (s.retain arg B hx hb (fun j => (ok j).toSized) ht).mono
      (fun j _ r => Table.step (ok j) r)

include s in
theorem output : u.Output := by
  obtain ⟨B,hb,ok⟩ := s.iterate
  have hr := u.a.sites.readings (es := u.plane.data.edges) (B := B) (C := s.contacts)
    u.input.edges u.lower u.a.sites.univSet hb s.generated
  refine ⟨_,hr,fun i => ?_⟩
  exact Table.complete (π := unsigned) (s.root i) (Demand.make_refines _ _ _ _ _)
    (Demand.make_laws _ _ (Permitted.hereditary ..) _ _) (u.separates i)
    (u.keys i true _ _) (downward_lt _) (u.permitted i true) (ok i) (s.read i (B i))

end SearchPlan

end Planar.Stack.PlaneCall
end

-- Planar.TreeLocalSearch
section
/-!
# Reduction of a plane call to the screened proposals

The number of rounds and the size bound on the crossing table use
only the common lists and the screened boundary count. The proposal
generator may depend on the whole preceding table.
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open Planar.Sweep Planar.Sweep.Local
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)

abbrev RequestFamily (G : ∀ i, SimpleGraph (Fin (n i))) :=
  ∀ i, Table.Family (Edge (G i)) Demand.Signed

def Enough (r : ℕ) (refs : RequestFamily G) (i : X)
    (B : Table.Entries (Edge (G i))) (T : Candidates (G := G) i) :=
  ∀ m t p, Table.asked (refs i) m t p → Table.Before (Table.asked (refs i)) m t B →
    ∀ Q Z, (u.localInput i).Supplied Q Z r (K i)
      (u.masks i) (lowPrice K n i) (lowLimit (K i)) (u.shore i) →
    (u.localInput i).Recovered Q Z T p

def Proposes (r : ℕ) (refs : RequestFamily G) (k : X → ℕ) :=
  ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (B : ∀ j, Table.Entries (Edge (G (arg j)))) (C : ∀ j, Table.Contacts (Edge (G (arg j)))),
    Can y (fun j => x (arg j)) →
    Can y (fun j => u.a.sites.prefixCode (arg j) (B j)) →
    Can y (fun j => pack (u.a.sites.contactCode (arg j)) (C j)) →
    (∀ j, u.ContactList (arg j) r (C j)) →
    Can y (fun j => u.a.sites.prefixCode (arg j) (Table.transitions
      (u.plane.data.edges (arg j)) (B j) (C j) (u.a.sites.rows (arg j)))) →
    Produces y (fun j => pack (u.localAccess.sites.proposalCode u.localAccess.labels (arg j)))
      (fun j T => Input.Screened T (k (arg j)) ∧ u.Enough r refs (arg j) (B j) T)

theorem output_of_proposals {r : ℕ} {refs : RequestFamily G} {k : X → ℕ}
    (root : ∀ i, refs i (u.oriented i true) (under (K := K) (n := n) i) (u.shore i) Finset.univ)
    (last : ∀ i p, Table.First (u.oriented i true) (under (K := K) (n := n) i)
      (u.shore i) Finset.univ p →
      ∀ (q : List (Step (Edge (G i)))) X T, p = q ++ [(X,T)] → u.ShortExact i r (T \ X) Tᶜ)
    (hk : ∃ p : Bound, ∀ i, k i ≤ p (x i).length)
    (gen : u.Proposes r refs k) : u.Output := by
  obtain ⟨a⟩ := u.localLists r
  obtain ⟨C,hC,hc⟩ := u.contacts r
  apply SearchPlan.output
  refine ⟨refs,root,C,hC,?_,a.limit k,a.rows hk,?_⟩
  · intro i p hp q S T he
    exact hc i _ _ (last i p hp q S T he)
  · intro Y y arg B hx hb _ ht
    obtain ⟨T,hT,h⟩ := gen arg B (fun j => C (arg j)) hx hb
      (hx.trans (hC.reindex arg)) (fun j => hc (arg j)) ht
    exact a.retain (k := k) (asks := fun i => Table.asked (refs i)) arg B hx hT
      (fun j => (h j).1) (fun j m t p hp hbefore => (h j).2 m t p hp hbefore _ _ (a.valid _))

end Planar.Stack.PlaneCall
end

-- Planar.SweepPureGrowth
section
/-!
# First and last charges of a contact

Each selected demand is entirely on one side at the initial or
terminal state. The charge at the opposite state pays for its
label oscillation. The same bounds hold for any selected subset.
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
variable {S : Finset α}

theorem phi_charge (ex : Expansion ds es d w) (perm : Finset α → Prop)
    (hs : ∀ D, fee D S S ≤ fee D X Y)
    (hc : ∀ i, R i → ¬ Split (d i) S ∧ Pays (d i) X Y) :
    phi d w (labels T R) ≤ (refined ds es perm).step X Y - (refined ds es perm).price S := by
  rw [le_sub_iff_add_le,phi_total,step_total ex,price_total ex,← Local.total_add]
  apply Local.total_mono ex.nonneg
  intro i
  by_cases h : R i
  · obtain ⟨h₁,h₂⟩ := hc i h
    have hu : fee (d i) S S = 0 := (fee_state _ _).trans (if_neg h₁)
    have hv : fee (d i) X Y = 1 := if_pos h₂
    simp only [labels,h,↓reduceIte,osc_ind,hu,hv,add_zero]
    exact (bit_bounds _).2
  · have hh : osc (d i) 0 = 0 :=
      le_antisymm (osc_le le_rfl (fun _ _ _ _ => by simp)) (osc_nonneg ..)
    simp only [labels,h,↓reduceIte,hh,zero_add]
    exact hs _

theorem phi_first (ex : Expansion ds es d w) (perm : Finset α → Prop)
    (hxy : X ⊆ Y) (hb : B ⊆ Y \ X) (ht : Disjoint T Y)
    (hr : ∀ i, R i → Across B T (d i)) :
    phi d w (labels T R) ≤ (refined ds es perm).step X Y - (refined ds es perm).price X := by
  apply phi_charge ex perm (fun _ => fee_left ..)
  intro i hi
  obtain ⟨hD,⟨x,hx⟩,⟨y,hy⟩⟩ := hr i hi
  refine ⟨?_,.inr ⟨⟨x,(mem_inter.mp hx).1,(mem_sdiff.mp (hb (mem_inter.mp hx).2)).1⟩,
    y,(mem_inter.mp hy).1,disjoint_left.mp ht (mem_inter.mp hy).2⟩⟩
  rintro ⟨⟨a,ha,ha'⟩,_⟩
  rcases mem_union.mp (hD ha) with hh | hh
  · exact (mem_sdiff.mp (hb hh)).2 ha'
  · exact disjoint_left.mp ht hh (hxy ha')

theorem phi_last (ex : Expansion ds es d w) (perm : Finset α → Prop)
    (hxy : X ⊆ Y) (hb : B ⊆ Y \ X) (ht : T ⊆ X)
    (hr : ∀ i, R i → Across B T (d i)) :
    phi d w (labels T R) ≤ (refined ds es perm).step X Y - (refined ds es perm).price Y := by
  apply phi_charge ex perm (fun _ => fee_right ..)
  intro i hi
  obtain ⟨hD,⟨x,hx⟩,⟨y,hy⟩⟩ := hr i hi
  refine ⟨?_,.inl ⟨⟨y,(mem_inter.mp hy).1,ht (mem_inter.mp hy).2⟩,
    x,(mem_inter.mp hx).1,(mem_sdiff.mp (hb (mem_inter.mp hx).2)).2⟩⟩
  rintro ⟨_,a,ha,ha'⟩
  exact ha' (union_subset (hb.trans sdiff_subset) (ht.trans hxy) (hD ha))

end Planar.Sweep.Incidence
end

-- Planar.SweepShortFixed
section
/-!
# Thresholds for future and released contacts

The fixedness supplied by the opposite end of the crossing applies
to every movement, including a one-step departure. At a released
contact one uses the insertion threshold of the held reference.
-/

namespace Planar.Sweep

open Finset Demand Incidence Short

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z A B : Finset V} {p q r u v : List (Step V)}
  {β : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  [Fintype ι] {d : ι → Finset V} {w : ι → Refined}
variable {D : Finset V} {θ : Refined}

theorem Track.future_fixed (h : Track es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P)
    (hd : (chronology es ds masks c Pᶜ l s).Departure U Y p)
    (hg : HasMove p G) (ex : Local.Expansion ds es d w) :
    ContactFixed es ds d w G Yᶜ := by
  let perm := Permitted es ds masks c Pᶜ
  let M := chronology es ds masks c Pᶜ l s
  let F := marked es ds masks c Pᶜ
  have href : M.Refines F unsigned := make_refines ds es perm l s
  have hl := make_laws ds es (Permitted.hereditary es ds masks c Pᶜ) l s
  have hs := href.separates (h.separates a)
  have hk := make_keys ds es perm a.marking.listed s U Y
  obtain ⟨e,he⟩ := hd.passage.peak (fun he => hd.proper.2 (subset_of_eq he.symm)) hk
  have ho : M.FixedOpt U Y ([] ++ p) := h.frame.optimum
  have hf := hd.fixed_reverse ho (.nil _) hl hs hk he
  have hm := href.minOn (hd.min_end h.frame.optimum hl hs)
  have hp := (h.group a hg).permitted
  obtain ⟨b,hb,rfl⟩ := hg
  obtain ⟨hu,hb',hy,_⟩ := hd.passage.mem hb
  have hh : b.2 \ b.1 ⊆ Uᶜ :=
    fun _ hx => mem_compl.mpr (fun hm => (mem_sdiff.mp hx).2 (hu hm))
  refine ⟨perm,unsigned (M.key e) - F.price Y,fun _ ha => hp.hered ha,
    (href.outward_fixed (refined_symmetric ..) hf le_rfl).restrict
      (union_subset hh (compl_subset_compl.mpr hd.passage.subset)),?_⟩
  intro R hr
  have ht : Disjoint Yᶜ b.2 :=
    disjoint_left.mpr fun _ hx hv => mem_compl.mp hx (hy hv)
  exact (phi_first ex perm hb'.1 Subset.rfl ht hr).trans
    (sub_le_sub (he.refined_le hd.passage href hb) (hm.le hu (hb'.1.trans hy)))

theorem TrackedCrossing.released_fixed
    (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
    (ht : TrackedRead es ds masks c l fs K P s β L N U H Y X Z D e θ)
    (hr : Released (marked es ds masks c Pᶜ) U Hᶜ Yᶜ X e)
    (ex : Local.Expansion ds es d w) : ContactFixed es ds d w (Y \ H) U := by
  let perm := Permitted es ds masks c Pᶜ
  obtain ⟨ν,hν,hf⟩ := h.released ht hr
  have hp := (h.track.group h.conditions ⟨(H,Y),h.last,rfl⟩).permitted
  refine ⟨perm,ν,fun _ ha => hp.hered ha,hf,fun R hx => ?_⟩
  exact (phi_last ex perm h.upper Subset.rfl h.lower.1 hx).trans
    ((sub_le_sub h.last_le le_rfl).trans hν.le)

end Planar.Sweep
end

-- Planar.SweepShortLast
section
/-!
# Exact last contacts

The same certificate is used by final reads and by the two halves
of a transition. The hidden contact has the weaker certificate until
the held comparison releases it.
-/

namespace Planar.Sweep

open Finset Demand Incidence Short

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z A B : Finset V} {p q r u v : List (Step V)}
  {β : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  [Fintype ι] {d : ι → Finset V} {w : ι → Refined}
variable {D : Finset V} {θ : Refined}

theorem Track.last_exact (h : Track es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P)
    (hd : (chronology es ds masks c Pᶜ l s).Departure U Y p)
    (hl : (H,Y) ∈ p) (ex : Local.Expansion ds es d w) :
    Short.Exact contactBudget K es ds d w masks c P (Y \ H) Yᶜ := by
  obtain ⟨q,rfl,_⟩ := hd.passage.last_split hl
  have hc := (h.center a hd).future_cells
  rw [union_sdiff_of_subset (hd.passage.mem hl).2.1.1] at hc
  have hg : HasMove (q ++ [(H,Y)]) (Y \ H) := ⟨(H,Y),hl,rfl⟩
  have hdis : Disjoint (Y \ H) Yᶜ :=
    disjoint_left.mpr fun _ hx hx' => mem_compl.mp hx' (mem_sdiff.mp hx).1
  exact ⟨h.short_group a hg hdis hc,.inr (h.future_fixed a hd hg ex)⟩

namespace TrackedCrossing

variable (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
include h

theorem private_last (ex : Local.Expansion ds es d w) :
    Short.Exact contactBudget K es ds d w masks c P (Y \ H) Yᶜ :=
  h.track.last_exact h.conditions h.departure h.last ex

omit [Fintype ι] in
theorem hidden : Short.Group contactBudget K es ds masks c P (Y \ H) U :=
  h.track.hidden_group h.conditions h.departure h.last

theorem released_exact
    (ht : TrackedRead es ds masks c l fs K P s β L N U H Y X Z D e θ)
    (hr : Released (marked es ds masks c Pᶜ) U Hᶜ Yᶜ X e)
    (ex : Local.Expansion ds es d w) :
    Short.Exact contactBudget K es ds d w masks c P (Y \ H) U :=
  ⟨h.hidden,.inr (h.released_fixed ht hr ex)⟩

end TrackedCrossing

end Planar.Sweep
end

-- Planar.SweepShortMiddle
section
/-!
# Components for the two remaining first-group contacts

The passage between the two omitted movements consists of two
proper prefixes. Each has at most the interior component budget.
-/

namespace Planar.Sweep

open Finset Demand Incidence Short

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z A B : Finset V} {p q r u v : List (Step V)}
  {β : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  [Fintype ι] {d : ι → Finset V} {w : ι → Refined}
omit [Fintype ι]

theorem Short.middle_cells (hu : U ⊆ X) (hx : X ⊆ H) (hy : H ⊆ Y)
    (hs : Shores es ds U Yᶜ) (ha : Spans es (X \ U)) (hb : Spans es (Y \ H))
    (hm : (components es (H \ X)).card ≤ 2 * interiorBudget) :
    (cells es (X \ U) (Y \ H)).card ≤ contactBudget ∧
    (cells es (X \ U) Yᶜ).card ≤ contactBudget := by
  obtain ⟨hl,hr⟩ := hs.bounds
  have hp := (component_count_union es U Yᶜ).trans (Nat.add_le_add hl hr)
  have he := (component_count_union es U (H \ X)).trans (Nat.add_le_add hl hm)
  have h₁ := (component_count_union es (U ∪ Yᶜ) (H \ X)).trans (Nat.add_le_add hp hm)
  have h₂ := (component_count_union es (U ∪ (H \ X)) (Y \ H)).trans
    (Nat.add_le_add he (connected_count hb))
  constructor
  · refine cells_le (connected_count ha) (connected_count hb) h₁ ?_
      (by unfold contactBudget; omega)
    ext x
    by_cases h : x ∈ U
    · simp [h,hx (hu h)]
    by_cases h' : x ∈ X
    · simp [h,h',hx h',hy (hx h')]
    by_cases h'' : x ∈ H
    · simp [h,h',h'']
    · simp [h,h',h'']
  · refine cells_le (connected_count ha) hr h₂ ?_ (by unfold contactBudget; omega)
    ext x
    by_cases h : x ∈ U
    · simp [h,hy (hx (hu h))]
    by_cases h' : x ∈ X
    · simp [h,h',hx h']
    by_cases h'' : x ∈ H
    · simp [h,h',h'',hy h'']
    · simp [h,h',h'']

end Planar.Sweep
end

-- Planar.SweepShortSplit
section
/-!
# Both halves of a tracked binary split

Reversing the left half identifies its omitted last movement with
the initial movement of the parent. The two shorter departures
also give a component estimate for all intervening movements.
-/

namespace Planar.Sweep

open Finset Demand Incidence Short

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z A B : Finset V} {p q r u v : List (Step V)}
  {β : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  [Fintype ι] {d : ι → Finset V} {w : ι → Refined}

omit [Fintype ι] in
theorem Track.parts (h : Track es ds masks c l fs K P s β L N U Y (p ++ q))
    (hp : (chronology es ds masks c Pᶜ l s).Passage U Z p)
    (hq : (chronology es ds masks c Pᶜ l s).Passage Z Y q) :
    Track es ds masks c l fs K P s β L N U Z p ∧
    Track es ds masks c l fs K P s β L N Z Y q := by
  rcases h with h | h
  · obtain ⟨hl,hr⟩ := h.trace.parts hp hq
    exact ⟨.inl ⟨h.ready,h.history,hl⟩,.inl ⟨h.ready,h.history,hr⟩⟩
  · have hb := h.trace
    rw [revPass_append] at hb
    obtain ⟨hr,hl⟩ := hb.parts hq.flip hp.flip
    exact ⟨.inr ⟨h.ready,h.history,hl⟩,.inr ⟨h.ready,h.history,hr⟩⟩

theorem Track.left_exact (h : Track es ds masks c l fs K P s β L N U Z ((U,X) :: q))
    (a : Conditions es ds masks c l K P)
    (hd : (chronology es ds masks c Pᶜ l s).reverse.Departure Zᶜ Uᶜ (revPass ((U,X) :: q)))
    (ex : Local.Expansion ds es d w) :
    (components es (Z \ X)).card ≤ interiorBudget ∧
    Short.Exact contactBudget K es ds d w masks c P (X \ U) U := by
  have hh := h.reverse
  have hd' := reverse_sign.same_departure hd
  rw [revPass_cons] at hh hd'
  have he : (Xᶜ,Uᶜ) ∈ revPass q ++ [revStep (U,X)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hc := (hh.center a hd').count
  have hf := hh.last_exact a hd' he ex
  rw [rev_movement,compl_compl] at hf
  rw [rev_movement] at hc
  exact ⟨hc,hf⟩

omit [Fintype ι] [Fintype V] in
theorem Short.middle_count
    (hx : X ⊆ Z) (hz : Z ⊆ H)
    (hl : (components es (Z \ X)).card ≤ interiorBudget)
    (hr : (components es (H \ Z)).card ≤ interiorBudget) :
    (components es (H \ X)).card ≤ 2 * interiorBudget := by
  have hh := (component_count_union es (H \ Z) (Z \ X)).trans (Nat.add_le_add hr hl)
  rwa [sdiff_union_sdiff_cancel hz hx,← two_mul] at hh

end Planar.Sweep
end

-- Planar.SweepShortTriple
section
/-!
# All three contacts at a binary split

Both omitted movements are minimal groups. The left departure
supplies the contact with the old shore. The parent departure
supplies the threshold for the contact with the future shore.
-/

namespace Planar.Sweep

open Finset Demand Incidence Short

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z A B : Finset V} {p q r u v : List (Step V)}
  {β : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  [Fintype ι] {d : ι → Finset V} {w : ι → Refined}

theorem Track.triple
    (h : Track es ds masks c l fs K P s β L N U Y (((U,X) :: q) ++ (r ++ [(H,Y)])))
    (a : Conditions es ds masks c l K P)
    (hd : (chronology es ds masks c Pᶜ l s).Departure U Y (((U,X) :: q) ++ (r ++ [(H,Y)])))
    (hl : (chronology es ds masks c Pᶜ l s).reverse.Departure Zᶜ Uᶜ (revPass ((U,X) :: q)))
    (hr : (chronology es ds masks c Pᶜ l s).Departure Z Y (r ++ [(H,Y)]))
    (ex : Local.Expansion ds es d w) :
    Short.Exact contactBudget K es ds d w masks c P (X \ U) U ∧
    Short.Exact contactBudget K es ds d w masks c P (X \ U) (Y \ H) ∧
    Short.Exact contactBudget K es ds d w masks c P (X \ U) Yᶜ := by
  have hp : (chronology es ds masks c Pᶜ l s).Passage U Z ((U,X) :: q) := by
    simpa only [Model.reverse_reverse,compl_compl,revPass_revPass] using hl.passage.reverse
  obtain ⟨hl',hr'⟩ := h.parts hp hr.passage
  obtain ⟨hleft,hf⟩ := hl'.left_exact a hl ex
  have he : (H,Y) ∈ r ++ [(H,Y)] := List.mem_append_right _ (List.mem_singleton_self _)
  have hc := hr'.center a hr
  have hlast := hr'.group a ⟨_,he,rfl⟩
  have h₀ : (U,X) ∈ (U,X) :: q := List.mem_cons_self ..
  have hmove : HasMove (((U,X) :: q) ++ (r ++ [(H,Y)])) (X \ U) :=
    ⟨(U,X),List.mem_append_left _ h₀,rfl⟩

  obtain ⟨_,hux,hxz,_⟩ := hp.mem h₀
  obtain ⟨hzh,hhy,_,_⟩ := hr.passage.mem he
  have hm := Short.middle_count hxz hzh hleft hc.count
  obtain ⟨h₁,h₂⟩ := Short.middle_cells hux.1 (hxz.trans hzh) hhy.1
    (h.shores a hd.proper) hf.minimal.spans hlast.spans hm
  have hdis : Disjoint (X \ U) (Y \ H) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (hzh (hxz (mem_sdiff.mp hx).1))
  have hdis' : Disjoint (X \ U) Yᶜ :=
    disjoint_left.mpr fun _ hx hy => mem_compl.mp hy (hhy.1 (hzh (hxz (mem_sdiff.mp hx).1)))
  exact ⟨hf,⟨h.short_group a hmove hdis h₁,.inl hlast⟩,
    ⟨h.short_group a hmove hdis' h₂,.inr (h.future_fixed a hd hmove ex)⟩⟩

end Planar.Sweep
end

-- Planar.SweepShortTransition
section
/-!
# Every requested initialSegment occurs among the transitions

A complete contact list recovers both true split prefixes followed
by the missing first group. Shorter prefixes are available by rank.
-/

namespace Planar.Sweep

open Finset Demand Incidence Short

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z A B : Finset V} {p q r u v : List (Step V)}
  {β : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  [Fintype ι] {d : ι → Finset V} {w : ι → Refined}
open Table

theorem Track.transition {C : Table.Contacts V} {B : Entries V}
    (h : Track es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P)
    (hd : (chronology es ds masks c Pᶜ l s).Departure U Y p)
    (ex : Local.Expansion ds es d w)
    (hc : ∀ A H, Short.Exact contactBudget K es ds d w masks c P A H → pairs es A H ∈ C)
    (hb : Before (asked (references es ds masks c l fs K P)) (N \ L).card (Y \ U).card B) :
    proper p ∈ transitions es B C l := by
  by_cases hn : 2 ≤ p.length
  · have hs := (make_refines ds es _ l s).separates (h.separates a)
    obtain ⟨X,Z,q,r,rfl,hq,_,hl,_,hr,h₁,h₂,hp⟩ := h.frame.split hd hs hn hb
    obtain ⟨H,he⟩ := hr.passage.last hr.length_pos
    obtain ⟨r,rfl,hr'⟩ := hr.passage.last_split he
    obtain ⟨ha,hb,hc'⟩ := h.triple a hd hl hr ex
    rw [proper_append] at h₂ hp
    rw [hp]
    have hx : U ⊂ X := (hd.passage.mem
      (List.mem_append_left (r ++ [(H,Y)]) (show (U,X) ∈ (U,X) :: q from .head _))).2.1
    exact transition_member a.marking.listed hx hq hr' (hr.passage.mem he).2.1.1
      ha.minimal.spans h₁ h₂ (hc _ _ ha) (hc _ _ hb) (hc _ _ hc')
  · have hh : proper p = [] := by
      cases p with
      | nil => rfl
      | cons e p =>
        cases p with
        | nil => rfl
        | cons f p => simp at hn
    rw [hh]
    exact List.mem_cons_self ..

end Planar.Sweep
end

-- Planar.SweepProposalListing
section
/-!
# All auxiliary departure requests have already been met

Each child interval omits every movement of the parent crossing.
A nonsingleton parent therefore gives the rank inequality for every
departure of either child. Their last contacts use the common list.
-/

namespace Planar.Sweep

open Finset Demand Local Model Short Tree.Medial Table

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Table.Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}

variable [Fintype ι] {m b : ℕ}

def Table.ContactList (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (K : ℕ) (P : Finset V) (d : ι → Finset V) (w : ι → Refined)
    (C : Table.Contacts V) : Prop :=
  ∀ A H, Short.Exact contactBudget K es ds d w masks c P A H → Table.pairs es A H ∈ C

theorem Active.listing (h : Active es ds masks c fs K P L N β)
    (a : Conditions es ds masks c l K P) (ex : Expansion ds es d w)
    (hc : ContactList es ds masks c K P d w C)
    (hb : Before (asked (references es ds masks c l fs K P)) m b B)
    (hwide : 2 ≤ b) (hsmall : (N \ L).card + b ≤ m) (t : Bool) :
    Listing es B C (chronology es ds masks c Pᶜ l t) ((· < β) ∘ unsigned) L N := by
  intro S T p ht hg
  have hh : Track es ds masks c l fs K P t β L N S T p := .inl ⟨h.ready,h.history,ht⟩
  exact ⟨hh.frame.auxiliary hg.departure hb hwide hsmall,
    fun _ hl => hc _ _ (hh.last_exact a hg.departure hl ex)⟩

theorem Active.auxiliary
    (h : Active es ds masks c fs K P (child O U) (child O X)
      (childCap es ds masks c P U O e))
    (a : Conditions es ds masks c l K P) (ex : Expansion ds es d w)
    (hc : ContactList es ds masks c K P d w C)
    (hb : Before (asked (references es ds masks c l fs K P)) m b B)
    (hwide : 2 ≤ b) (hsmall : (child O X \ child O U).card + b ≤ m)
    (hs : ReadSide es ds (Permitted es ds masks c Pᶜ) P l s L N U O X e)
    (hp : Portion es ds (Permitted es ds masks c Pᶜ) l t U O X e S p)
    (hr : Recovered es ds (Permitted es ds masks c Pᶜ) P l t U O X e S p)
    (hf : (Short.cells es U (child O U)).card ≤ contactBudget) :
    Table.Auxiliary es ds (Permitted es ds masks c Pᶜ) P l B C t U O X e S p :=
  ⟨hs.disjoint,hp.chain.passage.subset,(hs.position hp).bound,hf,hr,
    h.listing a ex hc hb hwide hsmall t⟩

omit [Fintype ι] in
theorem TrackedCrossing.wide (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e) :
    2 ≤ (Y \ U).card := by
  have hh := h.departure.passage.length_le
  have he := card_sdiff_of_subset h.departure.passage.subset
  have := h.long
  omega

end Planar.Sweep
end

-- Planar.SweepProposalCenter
section
/-!
# Reconstructing the enlarged center

In the released case both ordinary contacts are available. Removing
the proper initialSegment and deleting those two contacts isolates the
connected last movement of the reference.
-/

namespace Planar.Sweep

open Finset Demand Local Model Short Tree.Medial Table

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Table.Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}

theorem Table.Enlarged.reverse (h : Enlarged es l B C I) : Enlarged es l B C I.reverse := by
  obtain ⟨J,hj,E,he,F,hf,x,hx,hh⟩ := h
  refine ⟨J,hj,E,he,F,hf,x,hx,?_⟩
  rcases hh with hh | hh
  · exact .inr (congrArg List.reverse hh)
  · exact .inl ((congrArg List.reverse hh).trans (List.reverse_reverse _))

namespace TrackedCrossing

variable (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
include h

theorem proper_join : joinMasks (proper q) = H \ U := by
  obtain ⟨a,he,ha⟩ := h.departure.passage.last_split h.last
  rw [he,proper_append,join_movements ha]

theorem proper_plus_group : proper q ++ [Y \ H] = movements q := by
  obtain ⟨a,he,_⟩ := h.departure.passage.last_split h.last
  rw [he,proper_append,movements_append]
  rfl

theorem recover_last {x : V} (hx : x ∈ Y \ H) :
    recover es (pairs es (Y \ H) U ∪ pairs es (Y \ H) Yᶜ) (joinMasks (proper q))ᶜ x =
      Y \ H := by
  rw [h.proper_join,← pairs_union]
  have hu := h.lower.1
  refine recover_pairs h.center.group hx ?_ ?_ ?_
  · exact fun _ hh => mem_compl.mpr (fun hm => (mem_sdiff.mp hh).2 (mem_sdiff.mp hm).1)
  · intro a ha
    obtain ⟨hm,hn⟩ := mem_sdiff.mp ha
    by_cases hy : a ∈ Y
    · have hh : a ∈ H := not_not.mp fun ht => hn (mem_sdiff.mpr ⟨hy,ht⟩)
      exact mem_union_left _ (not_not.mp fun ht => mem_compl.mp hm (mem_sdiff.mpr ⟨hh,ht⟩))
    · exact mem_union_right _ (mem_compl.mpr hy)
  · exact disjoint_union_right.mpr ⟨(h.center.disjoint.mono_left hu).symm,
      disjoint_compl_right.mono_left sdiff_subset⟩

variable [Fintype ι]

theorem enlarged
    (ht : TrackedRead es ds masks c l fs K P s β L N U H Y X Z D e θ)
    (hr : Released (marked es ds masks c Pᶜ) U Hᶜ Yᶜ X e)
    (ex : Expansion ds es d w) (hc : ContactList es ds masks c K P d w C)
    (hb : Before (asked (references es ds masks c l fs K P)) (N \ L).card (Y \ U).card B) :
    Enlarged es l B C (movements q) := by
  obtain ⟨x,hx⟩ := h.center.nonempty
  refine ⟨proper q,h.track.transition h.conditions h.departure ex hc hb,
    _,hc _ _ (h.released_exact ht hr ex),_,hc _ _ (h.private_last ex),x,
    h.conditions.marking.listed x,?_⟩
  dsimp only
  exact .inl (h.proper_plus_group.symm.trans
    (congrArg (fun G => proper q ++ [G]) (h.recover_last hx).symm))

end TrackedCrossing

end Planar.Sweep
end

-- Planar.SweepProposalAccess
section
/-!
# Access to all three true auxiliary runs

These statements are uniform in the requested stopping point. The
child rank uses the size of the original crossing also for the held
child and the child read in the opposite direction.
-/

namespace Planar.Sweep

open Finset Demand Local Model Short Tree.Medial Table

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Table.Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}

def Table.Access (es : Edges V) (ds : Charges V) (perm : Finset V → Prop) (P : Finset V)
    (l : List V) (B : Entries V) (C : Table.Contacts V) (t : Bool)
    (U O X : Finset V) (e : Step V) : Prop :=
  ∀ S p, Portion es ds perm l t U O X e S p →
    Recovered es ds perm P l t U O X e S p →
    (Short.cells es U (child O U)).card ≤ contactBudget →
    Table.Auxiliary es ds perm P l B C t U O X e S p

namespace TrackedCrossing

variable [Fintype ι] (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
    (ht : TrackedRead es ds masks c l fs K P s β L N U H Y X Z D e θ)
    (ex : Expansion ds es d w) (hc : ContactList es ds masks c K P d w C)
    (hb : Before (asked (references es ds masks c l fs K P)) (N \ L).card (Y \ U).card B)
include h ht ex hc hb

theorem held_access :
    Access es ds (Permitted es ds masks c Pᶜ) P l B C (!s) U Hᶜ X e := by
  intro S u hp hr hf
  have hh := ht.held
  have hu := child_size hh.lower hh.shore h.departure.passage.subset h.right.subset hh.disjoint
  exact ht.held_call.auxiliary h.conditions ex hc hb h.wide hu hh hp hr hf

theorem left_access :
    Access es ds (Permitted es ds masks c Pᶜ) P l B C (!s) U Yᶜ X e := by
  intro S u hp hr hf
  have hh := ht.pair.left
  have hu := child_size hh.lower hh.shore h.departure.passage.subset h.right.subset hh.disjoint
  exact ht.left_call.auxiliary h.conditions ex hc hb h.wide hu hh hp hr hf

theorem right_access :
    Access es ds (Permitted es ds masks c Pᶜ) P l B C s Yᶜ U Z (revStep e) := by
  intro S u hp hr hf
  have hh := ht.pair.right
  have hu := child_size hh.lower hh.shore (compl_subset_compl.mpr h.departure.passage.subset)
    (compl_subset_compl.mpr h.left.subset) hh.disjoint
  rw [rev_movement,rev_movement] at hu
  exact ht.right_call.auxiliary h.conditions ex hc hb h.wide hu hh hp hr hf

end TrackedCrossing

end Planar.Sweep
end

-- Planar.SweepProposalKept
section
/-!
# Exact proposals required after screening

Only the true held or released case of a requested crossing has to
survive. Each source supplies the movements before the last one.
The full cases store the last movement of the opposite auxiliary
run separately.
-/

namespace Planar.Sweep.Table

open Finset Demand Local Model Short Tree.Medial

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}

abbrev EarlierRows (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (l : List V) (fs : List (Finset V)) (K : ℕ) (P : Finset V)
    (B : Entries V) (L N U Y : Finset V) :=
  Before (asked (references es ds masks c l fs K P)) (N \ L).card (Y \ U).card B

structure Kept (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (l : List V) (fs : List (Finset V)) (K : ℕ) (P : Finset V)
    (d : ι → Finset V) (B : Entries V) (T : List (Proposal V ι)) : Prop where
  held : ∀ {s β L N U H Y p q r e X Z D θ S u A}
    (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
    (ht : TrackedRead es ds masks c l fs K P s β L N U H Y X Z D e θ),
    EarlierRows es ds masks c l fs K P B L N U Y →
    HeldRead es ds (Permitted es ds masks c Pᶜ) l s U Hᶜ Yᶜ X e θ S u →
    X ⊆ A → ∀ ha : A ⊆ U, S = child Hᶜ A →
    assemble (movements u) (proper q) []
      ((readColors ha ht.held.disjoint (compl_subset_compl.mpr h.upper)).boundary d) ∈ T

  full : ∀ {s β L N U H Y p q r e X Z D θ S W u v A}
    (_ : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
    (ht : TrackedRead es ds masks c l fs K P s β L N U H Y X Z D e θ),
    EarlierRows es ds masks c l fs K P B L N U Y →
    Released (marked es ds masks c Pᶜ) U Hᶜ Yᶜ X e →
    FullRead es ds (Permitted es ds masks c Pᶜ) l s U Yᶜ X Z e θ S W u v →
    X ⊆ A → ∀ ha : A ⊆ U, S = child Yᶜ A →
    assemble (movements u) (movements q) (movements v)
      ((readColors ha ht.pair.disjoint Subset.rfl).boundary d) ∈ T
  reverse : ∀ {s β L N U H Y p q r e X Z D θ S W u v A}
    (_ : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e)
    (ht : TrackedRead es ds masks c l fs K P s β L N U H Y X Z D e θ),
    EarlierRows es ds masks c l fs K P B L N U Y →
    Released (marked es ds masks c Pᶜ) U Hᶜ Yᶜ X e →
    FullRead es ds (Permitted es ds masks c Pᶜ) l (!s) Yᶜ U Z X (revStep e) θ S W u v →
    Z ⊆ A → ∀ ha : A ⊆ Yᶜ, S = child U A →
    assemble (movements u) (movements q).reverse (movements v)
      ((readColors ha ht.pair.disjoint.symm Subset.rfl).boundary d) ∈ T

end Planar.Sweep.Table
end

-- Planar.FilterMoves
section
/-!
# The ordered movements of the extended departure
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α : Type} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {L N P Q S T U W O X Y Z A B J : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α} {full : Bool}

variable {θ : Refined} {t : Bool} {ι : Type}

omit [Fintype α] in
lemma moves_adjoin {F : Model α Signed} (ha : F.Passage A S u) (hd : Disjoint S O) :
    Table.movements (u.map (adjoinStep O)) = Table.movements u := by
  rw [Table.movements,List.map_map]
  apply List.map_congr_left
  intro b hb
  obtain ⟨_,_,hh,_⟩ := ha.mem hb
  change (b.2 ∪ O) \ (b.1 ∪ O) = b.2 \ b.1
  refine Subset.antisymm (join_move_subset _ _ _) ?_
  intro a ha'
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha'
  exact mem_sdiff.mpr ⟨mem_union_left _ h₁,notMem_union.mpr
    ⟨h₂,disjoint_left.mp hd (hh h₁)⟩⟩

lemma portion_moves (hx : X ⊆ U) (hu : Portion es ds perm l t U O X e S u) :
    Table.movements (u.map (adjoinStep O)) = Table.movements u :=
  moves_adjoin hu.chain.passage ((child_apart O X).mono_left (hu.chain.upper (compl_subset_compl.mpr (union_subset_union_left hx))))

lemma moves_extended_of {O U : Finset α}
    (hu : Table.movements (u.map (adjoinStep O)) = Table.movements u)
    (hv : Table.movements (v.map (adjoinStep U)) = Table.movements v) :
    moves (extended O U u p e q v) =
      (moves u).reverse ++ moves (p ++ e :: q) ++ moves v := by
  change Table.movements (extended O U u p e q v) =
    (Table.movements u).reverse ++ Table.movements (p ++ e :: q) ++ Table.movements v
  rw [extended,Table.movements_append,Table.movements_append,Table.movements_reverse,hu]
  simp only [Table.movements,List.map_cons,List.map_append,List.append_assoc,List.cons_append] at hv ⊢
  rw [hv]

theorem moves_full (hx : X ⊆ U) (ha : A ⊆ O) (hr : FullRead es ds perm l s U O X A e θ S W u v) :
    moves (extended O U u p e q v) =
      (moves u).reverse ++ moves (p ++ e :: q) ++ moves v := by
  obtain ⟨_,hu⟩ := hr.first
  exact moves_extended_of (portion_moves hx hu.portion) (portion_moves ha hr.opposite)

theorem moves_short (hx : X ⊆ U) (hr : HeldRead es ds perm l s U O T X e θ S u) :
    moves (extended O U u p e q []) =
      (moves u).reverse ++ moves (p ++ e :: q) := by
  obtain ⟨_,hu⟩ := hr.first
  rw [moves_extended_of (U := U) (v := []) (portion_moves hx hu.portion) rfl]
  exact List.append_nil _

end Planar.Sweep.Local
end

-- Planar.SweepProposalWindows
section
/-!
# Windows of the extended order

The original proper initialSegment occurs consecutively in all three
orientations. In a full proposal exactly the final movement of
the opposite auxiliary run is set aside.
-/

namespace Planar.Sweep

open Finset Demand Local Model Short Tree.Medial Table

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D F : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Table.Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}

theorem FullRead.nonempty (hr : FullRead es ds perm l s U O X Y e θ S W u v) : v ≠ [] := by
  intro he
  subst v
  have hp := hr.opposite.chain.passage
  cases hp
  have hk := hr.sorted.target
  rw [(refined_symmetric ds es perm).states.start] at hk
  exact hk.not_ge hr.range.2.le

omit [Fintype V] in
theorem Table.full_finish (I J : Order V) (b : Boundary ι V) (hv : v ≠ []) :
    let a := assemble I J (movements v) b
    a.1.active ++ [a.2] = I.reverse ++ J ++ movements v := by
  induction v using List.reverseRecOn with
  | nil => exact (hv rfl).elim
  | append_singleton r e _ =>
    simp [assemble,movements]

omit [Fintype V] in
theorem Table.original_windows (I J : Order V) (q : List (Step V)) :
    proper q ∈ windows (I ++ movements q ++ J) ∧
    proper q ∈ windows (I ++ (movements q).reverse ++ J) := by
  induction q using List.reverseRecOn with
  | nil =>
    have hh := (inside I [] J).1
    exact ⟨hh,hh⟩
  | append_singleton q e _ =>
    rw [proper_append,movements_append,List.reverse_append]
    constructor
    · simpa only [List.append_assoc] using (inside I (movements q)
        (movements [e] ++ J)).1
    · simpa only [List.append_assoc,List.reverse_reverse] using
        (inside (I ++ (movements [e]).reverse) (movements q).reverse J).2

omit [Fintype V] in
theorem Table.snoc {R : Type} {M : Model V R}
    (h : M.Passage A Y p) (hh : H ⊆ Y)
    (hm : movements p = I ++ [Y \ H]) :
    ∃ r, p = r ++ [(H,Y)] ∧ movements r = I := by
  have hn : 0 < p.length := by
    have := congrArg List.length hm
    simp only [movements,List.length_map,List.length_append,List.length_cons,List.length_nil] at this
    omega
  obtain ⟨X,hx⟩ := h.last hn
  have hx' : X ⊆ Y := (h.mem hx).2.1.1
  obtain ⟨r,rfl,_⟩ := h.last_split hx
  rw [movements_append] at hm
  change movements r ++ [Y \ X] = _ at hm
  have h₁ : movements r = I := by simpa using congrArg List.dropLast hm
  have h₂ : Y \ X = Y \ H := by simpa using congrArg List.getLast? hm
  have he : X = H := by
    ext x
    have ht : x ∈ Y \ X ↔ x ∈ Y \ H := by rw [h₂]
    by_cases hy : x ∈ Y
    · simpa only [mem_sdiff,hy,true_and,not_iff_not] using ht
    · exact iff_of_false (fun h => hy (hx' h)) (fun h => hy (hh h))
  subst X
  exact ⟨r,rfl,h₁⟩

end Planar.Sweep
end

-- Planar.FilterFull
section
/-!
# The full choice is a canonical extended departure
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α : Type*} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {L N P Q S T U W O X Y Z A B J : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α}
variable {θ β : Refined} {D I E V : Finset α} {a b : List (Step α)}

theorem Central.full (h : Central ds es perm l s L B U Y e p q)
    (ha : ReadPair es ds perm I l s L B U Yᶜ X A e β D θ)
    (hr : FullRead es ds perm l s U Yᶜ X A e θ S W u v) :
    ∃ P T, X ⊆ P ∧ P ⊆ U ∧ S = child Yᶜ P ∧ A ⊆ T ∧ T ⊆ Yᶜ ∧ W = child U T ∧
      Complete true ds es perm l s U Yᶜ P Tᶜ Aᶜ e (extended Yᶜ U u p e q v) := by
  obtain ⟨_,hu⟩ := hr.first
  obtain ⟨P,hx,hp,he,_,hf⟩ := ha.left.held (ha.left.position hu.portion)
  obtain ⟨T,ht,ht',hw,_⟩ := ha.right.restore (ha.right.position hr.opposite)
  have hc := hr.range.2
  have hs := hr.sorted
  have hv := hr.opposite
  have hn := sub_of_sub_compl ha.right.lower
  rw [he] at hc hu
  rw [he,hw] at hs
  rw [hw] at hv
  refine ⟨P,T,hx,hp,he,ht,ht',hw,?_⟩
  have hv' := right_opt ha.disjoint ha.right.shore ht' hs
  rw [compl_compl] at hv'
  refine h.complete (fun _ => disjoint_compl_right) ha.disjoint (ha.left.lower.trans hx)
    hp hn (hf.restrict hn) hu.portion hv' ?_ ?_
  · intro a ha'
    rw [(refined_symmetric ds es perm).states Y] at hc
    obtain ⟨hl,he',hh,_⟩ := h.right.mem ha'
    exact hc.le.trans ((make_refines ds es perm l s).le
      (h.finish.le hl (he'.1.trans hh)))
  apply right_under ha.disjoint hv.chain.passage
  intro F
  have hh : F.key (revStep e) = F.key e := refined_reverse ds es perm e.1 e.2
  rw [h.bound,← hh]
  exact ((make_refines ds es perm l s).under hv.chain.passage).mp hv.chain.under

end Planar.Sweep.Local
end

-- Planar.FilterHeld
section
/-!
# The held choice is a canonical extended departure
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α : Type*} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {L N P Q S T U W O X Y Z A B J : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α} {full : Bool}
variable {θ β : Refined} {D I E V : Finset α} {a b : List (Step α)}

theorem Central.held (h : Central ds es perm l s L B U Y e p q)
    (hg : (make ds es perm l s).Departure U Y (p ++ e :: q))
    (ha : ReadSide es ds perm I l s L B U O X e)
    (hr : HeldRead es ds perm l s U O Yᶜ X e θ S u) :
    ∃ P, X ⊆ P ∧ P ⊆ U ∧ S = child O P ∧
      Complete false ds es perm l s U O P Y B e (extended O U u p e q []) := by
  obtain ⟨_,hu⟩ := hr.first
  obtain ⟨P,hx,hp,he,_,hf⟩ := ha.held (ha.position hu.portion)
  have hc := hr.range
  have hc₁ := hc.1
  have hc₂ := hc.2
  rw [← show (refined ds es perm).price Y = (refined ds es perm).price Yᶜ
    from ((refined_symmetric ds es perm).states Y).symm] at hc₂
  rw [he] at hc₁ hc₂ hu
  obtain ⟨_,_,_,hb,_⟩ := h.physical
  refine ⟨P,hx,hp,he,h.complete (by simp) ha.disjoint (ha.lower.trans hx) hp Subset.rfl hf
    hu.portion ?_ ?_ under_nil⟩
  · refine ⟨.nil _,hb.subset,?_,?_⟩
    · exact (Held.model_right ds es perm O h.passage.subset (Subset.rfl (s := Y))).trans_lt hc₂
    rintro W w _ _ _ ⟨_,ha,_⟩
    exact List.not_mem_nil ha
  intro a ha'
  exact hc₁.trans ((make_refines ds es perm l s).le
    (hg.first _ (List.mem_append_right _ (List.mem_cons_of_mem _ ha'))))

end Planar.Sweep.Local
end

-- Planar.FilterReverse
section
/-!
# Reversal of the central comparison
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α : Type*} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {L N P Q S T U W O X Y Z A B J : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α} {full : Bool}

theorem Central.reverse (h : Central ds es perm l s L B U Y e p q) :
    Central ds es perm l (!s) Bᶜ Lᶜ Yᶜ Uᶜ (revStep e) (revPass q) (revPass p) := by
  let M := make ds es perm l s
  let H := make ds es perm l (!s)
  have href : M.reverse.Refines H id := by
    refine ⟨fun _ => Iff.rfl,monotone_id,?_⟩
    intro X Y hh
    have hu := make_reverse ds es perm l (!s) hh
    rw [Bool.not_not] at hu
    exact hu
  have he : H.key (revStep e) = M.key e := make_reverse ds es perm l s h.valid.1
  refine ⟨h.hered,h.connected,?_,h.listed,compl_ssubset_compl.mpr h.valid,?_,
    href.passage.mp h.right.reverse,href.passage.mp h.left.reverse,?_,
    href.minOn h.finish.reverse,href.minOn h.start.reverse,?_⟩
  · obtain ⟨a,ha⟩ := h.pin
    exact ⟨a,by simpa only [mem_compl,not_not,or_comm] using ha⟩
  · change perm (e.1ᶜ \ e.2ᶜ)
    rw [rev_movement]
    exact h.permit
  · obtain ⟨a,b,ha,hb,ho⟩ := h.physical
    refine ⟨_,_,href.passage.mp hb.reverse,href.passage.mp ha.reverse,?_⟩
    simpa only [revPass_append,revPass_cons,List.append_assoc,List.cons_append,List.nil_append]
      using href.fixedOpt ho.reverse
  change H.Under (· ≤ H.key (revStep e)) _
  rw [he]
  have hh := (href.under (cap := (· ≤ M.key e)) h.passage.reverse).mp h.peak.reverse
  simpa only [revPass_append,revPass_cons,List.append_assoc,List.cons_append,List.nil_append] using hh

end Planar.Sweep.Local
end

-- Planar.FilterTracked
section
/-!
# Every tracked crossing has the required center
-/

namespace Planar.Sweep
open Finset Demand Model
variable {α : Type} [DecidableEq α] [Fintype α]
    {ds : Charges α} {es : Edges α} {masks : Finset α → Prop} {c : ℤ}
    {L N P Q S T U W O X Y Z A B J H : Finset α} {s : Bool} {l : List α}
    {p q r u v : List (Step α)} {e : Step α} {full : Bool}
    {β : Refined} {K : ℕ} {fs : List (Finset α)}

theorem TrackedCrossing.central (h : TrackedCrossing es ds masks c l fs K P s β L N U H Y p q r e) :
    ∃ a b, q = a ++ e :: b ∧ Local.Central ds es (Permitted es ds masks c Pᶜ) l s L N U Y e a b := by
  let M := chronology es ds masks c Pᶜ l s
  let D := Permitted es ds masks c Pᶜ
  have ha := h.conditions
  have hh : ∀ ⦃X Y⦄, X ⊆ Y → D Y → D X := fun _ _ he hg => hg.hered he
  have hs : M.Separates L N := (make_refines ds es _ l s).separates
    (h.band.oriented.separates ha.marking ha.nonempty)
  have hc := hs.restrict h.left.subset h.right.subset
  have hm := make_laws ds es hh l s
  have ho := h.optimum.between h.left h.departure.passage h.right
  have h₁ := h.departure.min_before ho hm hc h.peak.mem
  have h₂ := h.departure.min_end ho hm hc
  obtain ⟨hl,ht,hr,hp⟩ := h.departure.passage.mem h.peak.mem
  obtain ⟨a,b,he,h₃,h₄⟩ := h.departure.passage.split_step h.peak.mem
  refine ⟨a,b,he,hh,ha.marking.connected,?_,ha.marking.listed,ht,hp,h₃,h₄,?_,h₁,
    h₂.restrict (hl.trans ht.1) hr Subset.rfl Subset.rfl,?_⟩
  · obtain ⟨w,hw⟩ := ha.nonempty
    exact ⟨w,or_iff_not_imp_left.mpr fun hn hx =>
      mem_compl.mp (h.band.oriented.parent.free (mem_sdiff.mpr ⟨hx,hn⟩)) hw⟩
  · refine ⟨p,r,h.left,h.right,?_⟩
    simpa only [he,List.append_assoc,List.cons_append] using h.optimum
  intro H₀
  rw [← he]
  intro f hf
  by_cases hn : f = e
  · rw [hn]
  exact (h.peak.greatest _ hf hn).le

end Planar.Sweep
end

-- Planar.SweepProposalSource
section
/-!
# The actual source and the outer interval in the full case

The rebase domain contains all sites outside the two anchors.
In particular it covers every site of the complete extended
passage between its fixed endpoints.
-/

namespace Planar.Sweep.Local.Input

open Finset Demand Model Short Tree.Medial Table

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D F : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Table.Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}
variable [DecidableEq ι] [Fintype ι] {m : Local.Input ι V}
    {Q : List (Kit ι V)} {R : List (Finset ι)} {T' : List (Proposal V ι)} {Λ : ℤ}

omit [DecidableEq ι] [Fintype ι] in
theorem actual_full
    (hm : m.available = Pᶜ) (he : m.permit = perm)
    (h : ReadPair m.edges m.demands perm P m.sites s L N U O X Z e β D θ)
    (hp : FullRead m.edges m.demands perm m.sites s U O X Z e θ S W u v)
    (hx : X ⊆ A) (ha : A ⊆ U) (hs : S = child O A) (hz : Z ⊆ F)
    (hc : Complete true m.demands m.edges perm m.sites s U O A Fᶜ Zᶜ e p) :
    m.FullSource (readColors ha h.disjoint Subset.rfl) s D Z Zᶜ Fᶜ e p := by
  have hh : Fᶜ \ A ⊆ D ∩ Zᶜ := by
    intro x h'
    obtain ⟨hf,ha'⟩ := mem_sdiff.mp h'
    have hz' : x ∉ Z := fun h => mem_compl.mp hf (hz h)
    exact mem_inter.mpr ⟨h.base.active (mem_compl.mpr
      (notMem_union.mpr ⟨fun h => ha' (hx h),hz'⟩)),mem_compl.mpr hz'⟩

  refine ⟨?_,?_,inter_subset_right,hh,?_⟩
  · rw [he,readColors_U,readColors_O,readColors_P]
    exact hc
  · rw [hm,threshold,physical,he]
    exact h.full_actual hp ha hs
  · rw [hm]
    exact hh.trans (inter_subset_left.trans h.free)

structure Setup (m : Local.Input ι V) (Q : List (Kit ι V)) (R : List (Finset ι))
    (masks : Finset V → Prop) (c Λ : ℤ) (K : ℕ) (P : Finset V) : Prop where
  valid : m.Valid
  available : m.available = Pᶜ
  permit : m.permit = Permitted m.edges m.demands masks c Pᶜ
  supplied : m.Supplied Q R contactBudget K masks c Λ P
  join : Joining m.edges m.demands masks c K
  order : OrderRule m.edges m.demands c Λ
  price : 5 * Λ ≤ 4 * (K : ℤ) + 3

end Planar.Sweep.Local.Input
end

-- Planar.SweepProposalFull
section
/-!
# Recovery of either full proposal

The comparison supplies the true first and opposite endpoints.
The listed final movement completes exactly the extended order.
Both orientations use the same local retention argument.
-/

namespace Planar.Sweep.Local.Input

open Finset Demand Model Short Tree.Medial Table

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D F : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Table.Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}
variable [DecidableEq ι] [Fintype ι] {m : Local.Input ι V}
    {Q : List (Kit ι V)} {R : List (Finset ι)} {T' : List (Proposal V ι)} {Λ : ℤ}

theorem Setup.full
    (a : Setup m Q R masks c Λ K P)
    (h : Central m.demands m.edges (Permitted m.edges m.demands masks c Pᶜ) m.sites s
      L N U Y e p q) (ho : O = Yᶜ)
    (hh : ReadPair m.edges m.demands (Permitted m.edges m.demands masks c Pᶜ)
      P m.sites s L N U O X Z e β D θ)
    (hr : FullRead m.edges m.demands (Permitted m.edges m.demands masks c Pᶜ)
      m.sites s U O X Z e θ S W u v)
    (hk : ∀ A, X ⊆ A → ∀ ha : A ⊆ U, S = child O A →
      assemble (movements u) (movements (p ++ e :: q)) (movements v)
        ((readColors ha hh.disjoint Subset.rfl).boundary m.d) ∈ T')
    (hw : ∀ I J, proper r ∈ windows (I ++ movements (p ++ e :: q) ++ J)) :
    m.Recovered Q R T' r := by
  subst O
  obtain ⟨A,F,hx,ha,hs,hz,_,_,hc⟩ := h.full hh hr
  have hf := actual_full a.available a.permit hh hr hx ha hs hz hc
  apply a.valid.recovered_full hf (hk A hx ha hs) rfl
  · rw [moves_full hh.left.shore hh.right.shore hr]
    exact Table.full_finish _ _ _ hr.nonempty
  · rw [moves_full hh.left.shore hh.right.shore hr]
    exact hw _ _

end Planar.Sweep.Local.Input
end

-- Planar.SweepProposalBoth
section
/-!
# Unwrapping the selected full orientation

The reverse case changes the sign and the order of the central
movements together. A window of the reversed extended order then
gives the original proper initialSegment in its original orientation.
-/

namespace Planar.Sweep.Local.Input

open Finset Demand Model Short Tree.Medial Table

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D F : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Table.Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}
variable [DecidableEq ι] [Fintype ι] {m : Local.Input ι V}
    {Q : List (Kit ι V)} {R : List (Finset ι)} {T' : List (Proposal V ι)} {Λ : ℤ}
variable (a : Setup m Q R masks c Λ K P)
    (hk : Kept m.edges m.demands masks c m.sites fs K P m.d B T')
    (h : TrackedCrossing m.edges m.demands masks c m.sites fs K P s β L N U H Y p q r e)
    (ht : TrackedRead m.edges m.demands masks c m.sites fs K P s β L N U H Y X Z D e θ)
    (hb : EarlierRows m.edges m.demands masks c m.sites fs K P B L N U Y)
include a hk h ht hb

theorem Setup.forward
    (hrel : Released (marked m.edges m.demands masks c Pᶜ) U Hᶜ Yᶜ X e)
    (hr : FullRead m.edges m.demands (Permitted m.edges m.demands masks c Pᶜ)
      m.sites s U Yᶜ X Z e θ S W u v) : m.Recovered Q R T' q := by
  obtain ⟨p',q',he,hcent⟩ := h.central
  apply a.full hcent rfl ht.pair hr
  · intro A hx ha hs
    rw [← he]
    exact hk.full h ht hb hrel hr hx ha hs
  · intro I J
    rw [← he]
    exact (Table.original_windows I J q).1

theorem Setup.backward
    (hrel : Released (marked m.edges m.demands masks c Pᶜ) U Hᶜ Yᶜ X e)
    (hr : FullRead m.edges m.demands (Permitted m.edges m.demands masks c Pᶜ)
      m.sites (!s) Yᶜ U Z X (revStep e) θ S W u v) : m.Recovered Q R T' q := by
  obtain ⟨p',q',he,hcent⟩ := h.central
  have he' : movements (revPass q' ++ revStep e :: revPass p') = (movements q).reverse := by
    rw [← movements_reverse,he,revPass_append,revPass_cons,List.append_assoc]
    rfl
  apply a.full hcent.reverse (compl_compl U).symm ht.pair.reverse hr
  · intro A hz ha hs
    rw [he']
    exact hk.reverse h ht hb hrel hr hz ha hs
  · intro I J
    rw [he']
    exact (Table.original_windows I J q).2

end Planar.Sweep.Local.Input
end

-- Planar.SweepProposalRaw
section
/-!
# Realizing the exact proposal data before screening

The auxiliary movements are read from their own child domains.
Their union is the omitted part of the near shore. The exit
component estimates follow from the same coloring.
-/

namespace Planar.Sweep.Table

open Finset Demand Local Model Short Tree.Medial

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}
variable {T' : List (Proposal V ι)}

theorem left_join (hp : Portion es ds perm l t U O X e S u)
    (hd : Disjoint U O) (ha : A ⊆ U) (hs : S = child O A) :
    joinMasks (movements u) = U \ A := by
  rw [join_movements hp.chain.passage,hs,child_diff ha hd]

theorem Supplies.full_read (h : Supplies es ds perm P l d B C T')
    (hh : ReadPair es ds perm P l s L N U O X Y e β D θ)
    (hr : FullRead es ds perm l s U O X Y e θ S W u v)
    (ha : A ⊆ U) (hs : S = child O A)
    (hco : ColorBounds es (readColors ha hh.disjoint Subset.rfl))
    (hl : Access es ds perm P l B C (!s) U O X e)
    (ht : Access es ds perm P l B C s O U Y (revStep e))
    (he : Enlarged es l B C J) (hj : joinMasks J = child O U) :
    assemble (movements u) J (movements v)
      ((readColors ha hh.disjoint Subset.rfl).boundary d) ∈ T' := by
  obtain ⟨_,hu⟩ := hr.first
  obtain ⟨h₁,h₂⟩ := hh.full_recovery hr
  have hc := hco.exit_old
  have hc' := hco.exit_far
  rw [readColors_U,readColors_J] at hc
  rw [readColors_O,readColors_J,child,union_comm] at hc'
  refine h.full _ J X Y S W e s u v he hj (left_join hu.portion hh.disjoint ha hs) ?_ ?_
  · rw [readColors_U,readColors_O]
    exact hl S u hu.portion h₁ hc
  · rw [readColors_U,readColors_O]
    exact ht W v hr.opposite h₂ hc'

theorem Supplies.held_read (h : Supplies es ds perm P l d B C T')
    (hh : ReadPair es ds perm P l s L N U T X Y e β D θ)
    (h₀ : ReadSide es ds perm P l s L N U O X e)
    (ht : T ⊆ O) (hr : HeldRead es ds perm l s U O T X e θ S u)
    (ha : A ⊆ U) (hs : S = child O A)
    (hco : ColorBounds es (readColors ha h₀.disjoint ht))
    (hl : Access es ds perm P l B C (!s) U O X e)
    (he : I ∈ transitions es B C l) (hj : joinMasks I = child O U) :
    assemble (movements u) I [] ((readColors ha h₀.disjoint ht).boundary d) ∈ T' := by
  obtain ⟨_,hu⟩ := hr.first
  have hc := hco.exit_old
  rw [readColors_U,readColors_J] at hc
  refine h.held _ I X S e s u he hj (left_join hu.portion h₀.disjoint ha hs) ?_
  rw [readColors_U,readColors_O]
  exact hl S u hu.portion (hh.held_recovery h₀ ht hr) hc

end Planar.Sweep.Table
end

-- Planar.SweepProposalHeld
section
/-!
# Recovery of the held proposal

The final step of the extended departure is the original last
movement. The active initialSegment ends immediately before it. The kit
and private contact hypotheses come from the two short interfaces.
-/

namespace Planar.Sweep.Local.Input

open Finset Demand Model Short Tree.Medial Table

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D F : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Table.Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}
variable [DecidableEq ι] [Fintype ι] {m : Local.Input ι V}
    {Q : List (Kit ι V)} {R : List (Finset ι)} {T' : List (Proposal V ι)} {Λ : ℤ}
variable (a : Setup m Q R masks c Λ K P)
    (hk : Kept m.edges m.demands masks c m.sites fs K P m.d B T')
    (h : TrackedCrossing m.edges m.demands masks c m.sites fs K P s β L N U H Y p q r e)
    (ht : TrackedRead m.edges m.demands masks c m.sites fs K P s β L N U H Y X Z D e θ)
    (hb : EarlierRows m.edges m.demands masks c m.sites fs K P B L N U Y)
include a hk h ht hb

theorem Setup.held
    (hr : HeldRead m.edges m.demands (Permitted m.edges m.demands masks c Pᶜ)
      m.sites s U Hᶜ Yᶜ X e θ S u) : m.Recovered Q R T' q := by
  obtain ⟨p',q',he,hcent⟩ := h.central
  have hd := h.departure
  rw [he] at hd
  obtain ⟨A,hx,ha,hs,hcomp⟩ := hcent.held hd ht.held hr
  let co := readColors ha ht.held.disjoint (compl_subset_compl.mpr h.upper)
  let π := extended Hᶜ U u p' e q' []
  have hm : movements π = (movements u).reverse ++ proper q ++ [Y \ H] := by
    have hh := moves_short (p := p') (q := q') ht.held.shore hr
    rw [← he] at hh
    rw [List.append_assoc,h.proper_plus_group]
    exact hh
  obtain ⟨w,hw,hm'⟩ := Table.snoc hcomp.departure.passage h.upper hm
  have hu : co.U = U := readColors_U ha ht.held.disjoint _
  have hg : co.G = Y \ H := rev_movement H Y
  have ht' : co.T = Yᶜ := rfl

  have hpre : co.beforeLast = H := (read_before ha ht.held.disjoint _).trans (compl_compl _)
  have hpost : co.afterLast = Y := (read_after ha ht.held.disjoint _).trans (compl_compl _)
  have hc : Complete false m.demands m.edges m.permit m.sites s co.U co.O co.P
      co.afterLast N e (w ++ [(co.beforeLast,co.afterLast)]) := by
    rw [a.permit,hu,show co.O = Hᶜ from readColors_O ha ht.held.disjoint _,hpost,hpre,← hw]
    exact hcomp
  have hh : HeldWitness m.edges m.demands m.permit P D co e := by
    rw [a.permit]
    exact h.held_actual ht hr ha hs
  have hhid : Short.Group contactBudget K m.edges m.demands masks c P co.G co.U := by
    rw [hg,hu]
    exact h.hidden
  have hpr : Short.Exact contactBudget K m.edges m.demands m.d m.w masks c P co.G co.T := by
    rw [hg,ht']
    exact h.private_last a.valid.expansion
  have hQ := a.supplied.kits co (h.colors_held ht hr ha hs).exit_old hhid
  have hZ := a.supplied.privateList co hpr
  have hrow := hk.held h ht hb hr hx ha hs
  have hf : co.L ∪ co.G ⊆ m.available := by
    rw [a.available]
    exact (union_subset hh.barriers.active hh.barriers.last).trans ht.pair.free
  have hperm : m.permit = Permitted m.edges m.demands masks c m.available := by
    rw [a.available,a.permit]
  refine a.valid.recovered_held hh a.available hc (ht.pair.base.free.trans sdiff_subset)
    hf hperm a.join a.order a.price ((a.order _).mp hhid.minimal.direct.1) hQ hZ hrow ?_ ?_ ?_

  · obtain ⟨_,hr'⟩ := hr.first
    refine ⟨Table.left_join hr'.portion ht.held.disjoint ha hs,?_,empty_subset _,rfl⟩
    change joinMasks (proper q) = child Hᶜ U
    rw [h.proper_join,child,compl_union,compl_compl,sdiff_eq_inter_compl,inter_comm]
  · change (movements u).reverse ++ proper q ++ [] = movements w
    rw [hm',List.append_nil]
  · change proper q ∈ windows (movements w)
    rw [hm']
    simpa only [List.append_nil] using (Local.inside (movements u).reverse (proper q) []).1

end Planar.Sweep.Local.Input
end

-- Planar.SweepProposalRealized
section
/-!
# Every true proposal occurs in the unfiltered list

The released cases use the same enlarged center, possibly reversed.
In the held case no information about the last movement is used to
form the proposal.
-/

namespace Planar.Sweep.Table

open Finset Demand Local Model Short Tree.Medial

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}
variable [Fintype ι] {T' : List (Proposal V ι)}

theorem Supplies.kept
    (h : Supplies es ds (Permitted es ds masks c Pᶜ) P l d B C T')
    (ex : Expansion ds es d w) (hc : ContactList es ds masks c K P d w C) :
    Kept es ds masks c l fs K P d B T' := by
  constructor
  · intro s β L N U H Y p q r e X Z D θ S u A hh ht hb hr _ ha hs
    have hu := hh.track.transition hh.conditions hh.departure ex hc hb
    refine h.held_read ht.pair ht.held (compl_subset_compl.mpr hh.upper) hr ha hs
      (hh.colors_held ht hr ha hs) (hh.held_access ht ex hc hb) hu ?_
    rw [hh.proper_join,child,compl_union,compl_compl,sdiff_eq_inter_compl,inter_comm]
  · intro s β L N U H Y p q r e X Z D θ S W u v A hh ht hb hrel hr _ ha hs
    refine h.full_read ht.pair hr ha hs (hh.colors_full ht hr ha hs)
      (hh.left_access ht ex hc hb) (hh.right_access ht ex hc hb)
      (hh.enlarged ht hrel ex hc hb) ?_
    rw [join_movements hh.departure.passage,child,compl_union,compl_compl,
      sdiff_eq_inter_compl,inter_comm]

  · intro s β L N U H Y p q r e X Z D θ S W u v A hh ht hb hrel hr _ ha hs
    refine h.full_read ht.pair.reverse hr ha hs (hh.colors_reverse ht hr ha hs)
      ?_ ?_ (hh.enlarged ht hrel ex hc hb).reverse ?_
    · rw [Bool.not_not]
      exact hh.right_access ht ex hc hb
    · rw [revStep_revStep]
      exact hh.left_access ht ex hc hb
    · rw [join_reverse,join_movements hh.departure.passage,child,compl_union,
        compl_compl,sdiff_eq_inter_compl]

end Planar.Sweep.Table
end

-- Planar.SweepProposalRound
section
/-!
# Semantic completeness of one proposal round

Any screened list retaining the chosen proposals, together with the
fixed lists of kits and private contacts, gives the next table. This
conclusion needs no hypothesis on incorrect guesses.
-/

namespace Planar.Sweep.Local.Input

open Finset Demand Model Short Tree.Medial Table

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D F : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Table.Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}
variable [DecidableEq ι] [Fintype ι] {m : Local.Input ι V}
    {Q : List (Kit ι V)} {R : List (Finset ι)} {T' : List (Proposal V ι)} {Λ : ℤ}
variable (a : Setup m Q R masks c Λ K P)
    (hk : Kept m.edges m.demands masks c m.sites fs K P m.d B T')
    (h : TrackedCrossing m.edges m.demands masks c m.sites fs K P s β L N U H Y p q r e)
    (ht : TrackedRead m.edges m.demands masks c m.sites fs K P s β L N U H Y X Z D e θ)
    (hb : EarlierRows m.edges m.demands masks c m.sites fs K P B L N U Y)
include a hk
variable {b : ℕ}

theorem Setup.recovered
    (hc : Conditions m.edges m.demands masks c m.sites K P)
    (n b : ℕ) (q : List (Step V))
    (hq : asked (references m.edges m.demands masks c m.sites fs K P) n b q)
    (hbefore : Before (asked (references m.edges m.demands masks c m.sites fs K P)) n b B) :
    m.Recovered Q R T' q := by
  obtain ⟨s,β,L,N,U,Y,h,hd,rfl,rfl⟩ := track_of_asked hq
  by_cases hn : 2 ≤ q.length
  · obtain ⟨H,p,r,e,hh⟩ := h.crossing hc hd hn
    obtain ⟨X,Z,D,θ,ht⟩ := hh.read
    rcases ht.choice with ⟨S,u,hr⟩ | ⟨hrel,⟨S,W,u,v,hr⟩ | ⟨S,W,u,v,hr⟩⟩
    · exact a.held hk hh ht hbefore hr
    · exact a.forward hk hh ht hbefore hrel hr
    · exact a.backward hk hh ht hbefore hrel hr
  · left
    cases q with
    | nil => rfl
    | cons e q =>
      cases q with
      | nil => rfl
      | cons f q => simp at hn

theorem Setup.round
    (hc : Conditions m.edges m.demands masks c m.sites K P)
    (hs : Screened T' n) :
    Round (m.size Q n) (asked (references m.edges m.demands masks c m.sites fs K P))
      B (m.compute Q R T') :=
  a.valid.round hs (a.recovered hk hc)

end Planar.Sweep.Local.Input
end

-- Planar.MachineScreen
section
/-!
# Reduction of the gain solver to screening the unfiltered proposals

The only remaining test on a raw proposal list is to bound the number
of retained boundaries while preserving the genuine crossing proposals.
The order of this list and all spurious entries are immaterial.
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Sweep Local Table Short

set_option maxHeartbeats 600000 in
abbrev Regular (i : X) :=
  Conditions (u.plane.data.edges i) (u.plane.data.charges i) (u.masks i)
    (lowPrice K n i) (u.a.sites.rows i) (K i) (u.shore i)

set_option maxHeartbeats 600000 in
abbrev Chosen (i : X) (B : Entries (Edge (G i))) (T : Candidates (G := G) i) :=
  Kept (u.plane.data.edges i) (u.plane.data.charges i) (u.masks i)
    (lowPrice K n i) (u.a.sites.rows i) (u.stars i) (K i) (u.shore i) (u.plane.supports i) B T

set_option maxHeartbeats 600000 in
noncomputable def family : RequestFamily G :=
  fun i => references (u.plane.data.edges i) (u.plane.data.charges i) (u.masks i)
    (lowPrice K n i) (u.a.sites.rows i) (u.stars i) (K i) (u.shore i)

set_option maxHeartbeats 600000 in
def Screens (k : X → ℕ) :=
  ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (B : ∀ j, Entries (Edge (G (arg j)))) (T : ∀ j, Candidates (G := G) (arg j)),
    Can y (fun j => x (arg j)) →
    Can y (fun j => u.a.sites.prefixCode (arg j) (B j)) →
    Can y (fun j => pack (u.localAccess.sites.proposalCode u.localAccess.labels (arg j)) (T j)) →
    (∀ j, u.Chosen (arg j) (B j) (T j)) →
    Produces y (fun j => pack (u.localAccess.sites.proposalCode u.localAccess.labels (arg j)))
      (fun j Z => Input.Screened Z (k (arg j)) ∧ u.Chosen (arg j) (B j) Z)

set_option maxHeartbeats 600000 in
def Screening : Prop :=
  ∀ {X : Type} {x : X → Word} {n K : X → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))} (u : PlaneCall x G K W),
    u.Cheap → u.Blocked → (∀ i, u.Regular i) →
    ∃ k : X → ℕ, (∃ p : Bound, ∀ i, k i ≤ p (x i).length) ∧ u.Screens k

set_option maxHeartbeats 600000 in
theorem enough (i : X) {B : Entries (Edge (G i))} {T : Candidates (G := G) i}
    (hd : u.Regular i) (h : u.Chosen i B T) : u.Enough contactBudget u.family i B T := by
  intro m t p hp hb Q Z hh
  have hc := u.plane.pricing i
  have ha : Input.Setup (u.localInput i) Q Z (u.masks i)
      (lowPrice K n i) (lowLimit (K i)) (K i) (u.shore i) :=
    ⟨u.validInput i,rfl,rfl,hh,(u.ctx i).joining hc,hc.orderRule,by unfold lowLimit; omega⟩
  exact ha.recovered h hd m t p hp hb

set_option maxHeartbeats 600000 in
theorem proposing {k : X → ℕ} (h : u.Screens k) (hd : ∀ i, u.Regular i) :
    u.Proposes contactBudget u.family k := by
  intro Y y arg B C hx hb hc hs _
  obtain ⟨T,ht,hT⟩ := (u.pull arg hx).proposals (B := B) (C := C) hb hc
  obtain ⟨Z,hz,ok⟩ := h arg B T hx hb ht
    (fun j => (hT j).kept (u.plane.expansion (arg j)) (hs j))
  exact ⟨Z,hz,fun j => ⟨(ok j).1,u.enough (arg j) (hd _) (ok j).2⟩⟩

set_option maxHeartbeats 600000 in
theorem solveScreened {k : X → ℕ}
    (hc : u.Cheap) (hb : u.Blocked) (hd : ∀ i, u.Regular i)
    (hk : ∃ p : Bound, ∀ i, k i ≤ p (x i).length) (h : u.Screens k) : u.Output := by
  apply u.output_of_proposals _ _ hk (u.proposing h hd)
  · intro i
    exact ⟨true,cap (K := K) (n := n) i,⟨fun _ => Iff.rfl,monotone_id,fun _ _ _ => rfl⟩,
      rfl,u.ready hc hb i,History.root _ (u.spans i).2⟩
  · intro i p hp q S T he
    obtain ⟨Y,ht,hy⟩ := id hp
    subst p
    have hh := hy.passage.split_known.2
    cases hh
    have tr : Track (u.plane.data.edges i) (u.plane.data.charges i) (u.masks i)
        (lowPrice K n i) (u.a.sites.rows i) (u.stars i) (K i) (u.shore i) true
        (cap (K := K) (n := n) i) (u.shore i) Finset.univ (u.shore i) T (q ++ [(S,T)]) :=
      .inl ⟨u.ready hc hb i,History.root _ (u.spans i).2,ht⟩
    exact tr.last_exact (hd i) hy.departure (List.mem_append_right _ List.mem_cons_self)
      (u.plane.expansion i)

end Planar.Stack.PlaneCall
end

-- Planar.MachineScreenDriver
section
/-!
# The plane gain interface and the remaining screening problem
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Sweep Local

theorem guesses :
    Can x (fun i => pack (u.localAccess.labels.guessCode i)
      (Guess.list (u.localInput i).ord (PlaneCase.originals (G := G) i) (scaleAt K n i))) :=
  u.localAccess.labels.guesses u.localAccess.ordinary u.plane.box.facial u.plane.box.weight

theorem driver (h : Screening) : Driver := by
  intro X x n K G W u hc hb
  obtain ⟨k,hk,hs⟩ := h u hc hb u.conditions
  exact u.solveScreened hc hb u.conditions hk hs

theorem gain_of_screening (h : Screening) : PlaneCase.GainSolver :=
  gainSolver (driver h)

end Planar.Stack.PlaneCall
end

-- Planar.TreeLocalFormatSlot
section
/-!
# Comparing individual fields of a proposed boundary

The empty slot code carries no masks. For a live slot both masks
are compared in order with the two shores of the marked support.
-/

namespace Planar.Stack.LocalAccess
open Sweep Sweep.Filter Sweep.Local
open scoped Classical
variable {X : Type} {x : X → Word} {V I : X → Type}
    [∀ i, DecidableEq (V i)] {m : ∀ i, Input (I i) (V i)}
    (u : LocalAccess x m)
    {j l : ∀ i, I i} {b : ∀ i, Boundary (I i) (V i)}
    {A L : ∀ i, Finset (V i)} {P : X → Prop}

theorem triTrue (hb : Can x (fun i => u.sites.boundaryCode u.labels i (b i)))
    (hj : Can x (fun i => u.labels.code i (j i))) :
    Decides x (fun i => (b i (j i)).1 = true) :=
  (((u.sites.boundary_iff u.labels).mp hb).1.call id j (Can.refl x) hj).decides
    (fun _ => Iff.rfl)

theorem triFalse (hb : Can x (fun i => u.sites.boundaryCode u.labels i (b i)))
    (hj : Can x (fun i => u.labels.code i (j i))) :
    Decides x (fun i => (b i (j i)).1 = false) :=
  (u.triTrue hb hj).neg.congr (by intro i; simp)

theorem slotSome (hb : Can x (fun i => u.sites.boundaryCode u.labels i (b i)))
    (hj : Can x (fun i => u.labels.code i (j i))) :
    Decides x (fun i => (b i (j i)).2 ≠ none) :=
  (((u.sites.boundary_iff u.labels).mp hb).2.1.call id j (Can.refl x) hj).decides
    (by intro i; simp only [id_eq]; cases (b i (j i)).2 <;> simp)

theorem slotNone (hb : Can x (fun i => u.sites.boundaryCode u.labels i (b i)))
    (hj : Can x (fun i => u.labels.code i (j i))) :
    Decides x (fun i => (b i (j i)).2 = none) :=
  (u.slotSome hb hj).neg.congr (fun _ => not_not)

theorem slotEq (hb : Can x (fun i => u.sites.boundaryCode u.labels i (b i)))
    (hj : Can x (fun i => u.labels.code i (j i)))
    (ha : Can x (fun i => u.sites.subsetCode i (A i)))
    (hl : Can x (fun i => u.sites.subsetCode i (L i)))
    (hp : Decides x P) :
    Decides x (fun i => (b i (j i)).2 = splitSlots (A i) (L i) (P i)) := by
  obtain ⟨_,_,hd,he⟩ := (u.sites.boundary_iff u.labels).mp hb
  have hf := u.sites.eqSet (hd.call id j (Can.refl x) hj) (u.sites.diff ha hl)
  have hg := u.sites.eqSet (he.call id j (Can.refl x) hj) (u.sites.inter ha hl)
  apply (((u.slotSome hb hj).iff hp).and (hp.imp (hf.and hg))).congr
  intro i
  simp only [id_eq]
  by_cases hh : P i <;> cases (b i (j i)).2 <;> simp [splitSlots,hh,Prod.ext_iff]

end Planar.Stack.LocalAccess
end

-- Planar.TreeLocalFormatDart
section
/-!
# Local consistency on every dart occurrence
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

theorem sourceShape (hsame : h.sites = u.sites)
    (hs : Can x (fun i => u.sites.sourceCode u.labels i (s i))) :
    Can x (fun i => h.shapeCode i ((s i).shape (τ i) (v i) (m i).d)) :=
  h.observedSource u hsame hs

theorem allMarks (ht : Can x (fun i => h.shapeCode i (t i)))
    (hq : Can x (fun i => h.faces.code i (q i))) :
    Decides x (fun i => ∀ d, face (σ i * τ i) d = q i →
      ¬ (v i d ∈ (t i).L ↔ v i ((σ i * τ i) d) ∈ (t i).L) → d ∈ (t i).marks) := by
  let F := h.darts
  have he := h.faces.eq Sigma.fst (a := fun u : Σ i, D i => face (σ u.1 * τ u.1) u.2)
    (b := fun u => q u.1) h.faceOf (F.lift hq)
  have hl := h.pathLabels ht
  have hn := F.ask (fun i d => v i d ∈ (t i).L) hl Sigma.fst
    (fun u : Σ i, D i => (σ u.1 * τ u.1) u.2) F.outer h.next
  exact F.all _ (he.imp ((hl.iff hn).neg.imp (h.shape_iff.mp ht).2))

theorem sameTri (hb : Can x (fun i => u.sites.boundaryCode u.labels i (b i)))
    (hj : Can x (fun i => u.labels.code i (j i))) :
    Decides x (fun i => ∀ l, (m i).d (j i) = (m i).d l →
      (b i (j i)).1 = (b i l).1) := by
  let F := u.labels
  let w := u.pull Sigma.fst F.outer
  have he := w.sites.eqSet (S := fun e : Σ i, I i => (m e.1).d (j e.1))
    (T := fun e : Σ i, I i => (m e.1).d e.2)
    (F.lift (u.support.call id j (Can.refl x) hj)) u.support
  have ht := w.triTrue (b := fun e => b e.1) (j := fun e => j e.1) (F.lift hb) (F.lift hj)
  have hl := w.triTrue (b := fun e => b e.1) (j := Sigma.snd) (F.lift hb) F.var
  exact F.all _ (he.imp ((ht.iff hl).congr (fun _ => Bool.eq_iff_iff.symm)))

theorem dartFormat (hsame : h.sites = u.sites)
    (ht : Can x (fun i => h.shapeCode i (t i)))
    (hb : Can x (fun i => u.sites.boundaryCode u.labels i (b i)))
    (hj : Can x (fun i => u.labels.code i (j i)))
    (ha : Can x (fun i => h.darts.code i (a i))) :
    Decides x (fun i => (m i).d (j i) = {v i (a i),v i (τ i (a i))} →
      b i (j i) = (false,(t i).edgeSlots (τ i) (v i) (a i))) := by
  have hp := h.dartSet ha
  have hl := (h.shape_iff.mp ht).1
  rw [hsame] at hp hl
  exact (h.dartEq u hsame hj ha).imp (((u.triFalse hb hj).and
    (u.slotEq hb hj hp hl (h.marked ht ha))).congr
      (fun _ => ⟨fun h => Prod.ext h.1 h.2,fun h => Prod.ext_iff.mp h⟩))

theorem allDartFormat (hsame : h.sites = u.sites)
    (ht : Can x (fun i => h.shapeCode i (t i)))
    (hb : Can x (fun i => u.sites.boundaryCode u.labels i (b i)))
    (hj : Can x (fun i => u.labels.code i (j i))) :
    Decides x (fun i => ∀ d, (m i).d (j i) = {v i d,v i (τ i d)} →
      b i (j i) = (false,(t i).edgeSlots (τ i) (v i) d)) := by
  let F := h.darts
  let g := h.pull Sigma.fst F.outer
  let w := u.pull Sigma.fst F.outer
  have he : g.sites = w.sites := congrArg (fun d => Domain.pull d Sigma.fst F.outer) hsame
  exact F.all _ (g.dartFormat w he (t := fun e => t e.1) (b := fun e => b e.1)
    (j := fun e => j e.1) (a := Sigma.snd) (F.lift ht) (F.lift hb) (F.lift hj) F.var)

end Planar.Stack.FilterAccess
end

-- Planar.TreeLocalFormatRim
section
/-!
# Checking a rim against a proposed boundary

A tricolor rim must be listed among the breaks and carry no slot.
On every other rim, compare the proposed ordered pair and require
all switches on a live rim to carry a mark.
-/

namespace Planar.Sweep.Filter
open Equiv Interface Paths Local
variable {α ι D : Type} [DecidableEq α] [Fintype D]
    {σ τ : Perm D} {v : D → α} {B : Finset (Face (σ * τ))}
    {p : ι → Finset α} {t : Shape α D} {b : Boundary ι α}

def RimFormat (φ : Perm D) (v : D → α) (B : Finset (Face φ))
    (p : ι → Finset α) (t : Shape α D) (b : Boundary ι α) (j : ι) (q : Face φ) :=
  p j = rim v q →
    ((b j).1 = true → q ∈ B ∧ (b j).2 = none) ∧
    ((b j).1 = false → (b j).2 = t.slots φ v q ∧
      (t.live φ q → ∀ d, face φ d = q → ¬ (v d ∈ t.L ↔ v (φ d) ∈ t.L) → d ∈ t.marks))

theorem format_iff :
    Format σ τ v p B t b ↔
      ∀ j, (∀ l, p j = p l → (b j).1 = (b l).1) ∧
        (∀ d, p j = {v d,v (τ d)} → b j = (false,t.edgeSlots τ v d)) ∧
        ∀ q, RimFormat (σ * τ) v B p t b j q := by
  constructor
  · intro h j
    exact ⟨h.same j,h.edge j,fun q he =>
      ⟨h.tri j q he,fun ht => ⟨h.binary j q he ht,h.exact_marks j q he ht⟩⟩⟩
  intro h
  exact ⟨fun i => (h i).1,fun i => (h i).2.1,fun i q he => ((h i).2.2 q he).1,
    fun i q he ht => (((h i).2.2 q he).2 ht).1,
    fun i q he ht => (((h i).2.2 q he).2 ht).2⟩

end Planar.Sweep.Filter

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

theorem rimFormat (hsame : h.sites = u.sites)
    (ht : Can x (fun i => h.shapeCode i (t i)))
    (hb : Can x (fun i => u.sites.boundaryCode u.labels i (b i)))
    (he : Can x (fun i => h.faces.subsetCode i (B i)))
    (hj : Can x (fun i => u.labels.code i (j i)))
    (hq : Can x (fun i => h.faces.code i (q i))) :
    Decides x (fun i => RimFormat (σ i * τ i) (v i) (B i) (m i).d (t i) (b i) (j i) (q i)) := by
  have hp := h.rimCode hq
  have hl := (h.shape_iff.mp ht).1
  rw [hsame] at hp hl
  have hm := h.live ht hq
  have hs := u.slotEq hb hj hp hl hm
  exact (h.rimEq u hsame hj hq).imp
    (((u.triTrue hb hj).imp ((h.faces.member he hq).and (u.slotNone hb hj))).and
      ((u.triFalse hb hj).imp (hs.and (hm.imp (h.allMarks ht hq)))))

theorem allRimFormat (hsame : h.sites = u.sites)
    (ht : Can x (fun i => h.shapeCode i (t i)))
    (hb : Can x (fun i => u.sites.boundaryCode u.labels i (b i)))
    (he : Can x (fun i => h.faces.subsetCode i (B i)))
    (hj : Can x (fun i => u.labels.code i (j i))) :
    Decides x (fun i => ∀ q, RimFormat (σ i * τ i) (v i) (B i) (m i).d (t i) (b i) (j i) q) := by
  let F := h.faces
  let g := h.pull Sigma.fst F.outer
  let w := u.pull Sigma.fst F.outer
  have heq : g.sites = w.sites := congrArg (fun d => Domain.pull d Sigma.fst F.outer) hsame
  exact F.all _ (g.rimFormat w heq (t := fun e => t e.1) (b := fun e => b e.1)
    (B := fun e => B e.1) (j := fun e => j e.1) (q := Sigma.snd)
    (F.lift ht) (F.lift hb) (F.lift he) (F.lift hj) F.var)

end Planar.Stack.FilterAccess
end

-- Planar.TreeLocalFormat
section
/-!
# A uniform check of the source shape and all reported slots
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

theorem formatTest (hsame : h.sites = u.sites)
    (ht : Can x (fun i => h.shapeCode i (t i)))
    (hb : Can x (fun i => u.sites.boundaryCode u.labels i (b i)))
    (he : Can x (fun i => h.faces.subsetCode i (B i))) :
    Decides x (fun i => Sweep.Filter.Format (σ i) (τ i) (v i) (m i).d (B i) (t i) (b i)) := by
  let F := u.labels
  let g := h.pull Sigma.fst F.outer
  let w := u.pull Sigma.fst F.outer
  have heq : g.sites = w.sites := congrArg (fun d => Domain.pull d Sigma.fst F.outer) hsame
  have hl := sameTri w (b := fun e => b e.1) (j := Sigma.snd) (F.lift hb) F.var
  have hd := g.allDartFormat w heq (t := fun e => t e.1) (b := fun e => b e.1)
    (j := Sigma.snd) (F.lift ht) (F.lift hb) F.var
  have hh := g.allRimFormat w heq (t := fun e => t e.1) (b := fun e => b e.1)
    (B := fun e => B e.1) (j := Sigma.snd) (F.lift ht) (F.lift hb) (F.lift he) F.var
  exact (F.all _ (hl.and (hd.and hh))).congr (fun _ => format_iff.symm)

theorem soundShape {k : X → ℕ} (hsame : h.sites = u.sites)
    (hs : Can x (fun i => u.sites.sourceCode u.labels i (s i)))
    (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hi : ∀ i, Function.Involutive (τ i)) (hk : Can x (fun i => unary (k i))) :
    Decides x (fun i => SoundShape (σ i) (τ i) (v i) (m i).d (B i) (k i) (s i)) := by
  have ht := h.sourceShape u hsame hs
  have hf := ((u.sites.source_iff u.labels).mp hs).2.2.2.2
  exact (h.pathCross ht).and
    ((h.pathCertified ht hb hi (fun i => (s i).stable (hi i) _ _) hk).and
      (h.formatTest u hsame ht hf hb))

end Planar.Stack.FilterAccess
end
