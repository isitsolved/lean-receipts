import PlanarTreewidth.Part06

/-!
# Partial decompositions and search
-/

set_option linter.unusedSectionVars false

-- Planar.MachineTreeOps
section
/-!
# Operations on encoded decompositions

The joining procedure finds the first bag covering a required separator
in each tree. It renames all nodes, retains both edge lists and adds one
edge between the renamed anchors.
-/

namespace Planar.Stack.Can
open Diagram
variable {X : Type} {x : X → Word} {n : X → ℕ} {u v : X → Word}
    {L R : ∀ i, Diagram (Fin (n i))} {S : ∀ i, Finset (Fin (n i))}

theorem treeSingle (h : Can x (fun i => setCode (S i))) :
    Can x (fun i => (single (S i)).code) :=
  (((const x []).pair h).pair (const x [])).pair (const x [])

theorem treeNodes (h : Can x (fun i => (L i).code)) :
    Can x (fun i => pack nodeCode (L i).nodes) := by
  unfold code at h
  exact h.fst

theorem treeLinks (h : Can x (fun i => (L i).code)) :
    Can x (fun i => pack linkCode (L i).links) := by
  unfold code at h
  exact h.snd

theorem tagNodes (h : Can x (fun i => (L i).code)) (b : Bool) :
    Can x (fun i => pack nodeCode ((L i).nodes.map (tagNode b))) := by
  apply h.treeNodes.mapList (B := fun i => Word × Finset (Fin (n i)))
    (fun _ => nodeCode) (fun _ => tagNode b)
  have ht := item x (fun i => @nodeCode (n i)) (fun i => (L i).nodes)
  unfold nodeCode at ht
  exact (ht.fst.cons b).pair ht.snd

theorem tagLinks (h : Can x (fun i => (L i).code)) (b : Bool) :
    Can x (fun i => pack linkCode ((L i).links.map (tagEdge b))) := by
  apply h.treeLinks.mapList (B := fun _ => Word × Word) (fun _ => linkCode)
    (fun _ => tagEdge b)
  have ht := item x (fun _ => linkCode) (fun i => (L i).links)
  unfold linkCode at ht
  exact (ht.fst.cons b).pair (ht.snd.cons b)

theorem treeJoin (h : Can x (fun i => (L i).code)) (k : Can x (fun i => (R i).code))
    (hu : Can x u) (hv : Can x v) :
    Can x (fun i => ((L i).join (R i) (u i) (v i)).code) := by
  have hn := (h.tagNodes false).append (k.tagNodes true)
  have he := (h.tagLinks false).append (k.tagLinks true)
  apply (hn.pair (((hu.cons false).pair (hv.cons true)).pair he)).congr
  intro i
  simp only [code, join, Pack.append, Pack.cons, linkCode]

theorem treeAnchor (h : Can x (fun i => (L i).code))
    (hn : Can x (fun i => unary (n i))) (hs : Can x (fun i => setCode (S i)))
    (ok : ∀ i, ∃ a ∈ (L i).nodes, S i ⊆ a.2) :
    ∃ a : ∀ i, Word × Finset (Fin (n i)),
      (∀ i, a i ∈ (L i).nodes ∧ S i ⊆ (a i).2) ∧ Can x (fun i => (a i).1) := by
  let l := fun i => (L i).nodes
  let f := fun i => @nodeCode (n i)
  have ht := item x f l
  have test : Decides (entryWord x f l) (fun u => S u.arg ⊆ u.val.2) := by
    unfold f nodeCode at ht
    exact (hn.inEntry f l).subset (hs.inEntry f l) ht.snd
  obtain ⟨a, ha, hc⟩ := h.treeNodes.chooseEntry (fun i a => S i ⊆ a.2) test ok
  unfold nodeCode at hc
  exact ⟨a, ha, hc.fst⟩

end Planar.Stack.Can
end

-- Planar.MachineNames
section
/-!
# Polynomial domains from externally assigned names

An abstract node type may have no canonical finite enumeration. A list
of all the valid names, possibly with repetitions, suffices if every
name in the list denotes a unique node.
-/

namespace Planar.Stack.Domain
variable {X α : Type} {x : X → Word} {A : X → Type}

private theorem ofWords (f : α → Word) (l : List Word)
    (h : ∀ a ∈ l, ∃ i, f i = a) : ∃ r : List α, r.map f = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨i,rfl⟩ := h a List.mem_cons_self
    obtain ⟨r,hr⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨i :: r, by simp [hr]⟩

noncomputable def ofNames (f : ∀ i, A i → Word) (inj : ∀ i, Function.Injective (f i))
    (l : X → List Word) (can : Can x (fun i => pack id (l i)))
    (covers : ∀ i a, a ∈ l i ↔ ∃ j, f i j = a) : Domain x A := by
  have aux (i : X) := ofWords (f i) (l i).dedup
    (fun a ha => (covers i _).mp (List.mem_dedup.mp ha))
  let r := fun i => (aux i).choose
  have eq (i : X) : (r i).map (f i) = (l i).dedup := (aux i).choose_spec
  refine ⟨f,inj,r,?_,?_,?_⟩
  · intro i a
    have hm : f i a ∈ (r i).map (f i) := by
      rw [eq, List.mem_dedup, covers]
      exact ⟨a,rfl⟩
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact inj i he ▸ hb
  · intro i
    exact List.Nodup.of_map (f i) (by rw [eq]; exact List.nodup_dedup _)
  · apply (can.dedup (fun _ => Function.injective_id)).congr
    intro i
    rw [← eq, Pack.map]
    rfl

end Planar.Stack.Domain
end

-- Planar.MachineTreeAccess
section
/-!
# Accessing the abstract nodes of a presented decomposition

The node names give a polynomial domain. The edge list implements the
adjacency test on this domain, and the bag list implements the set-valued
node labels. The presentation may repeat rows.
-/

namespace Planar.Stack
open Planar.Tree Diagram
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n : X → ℕ}
    {L : ∀ i, Diagram (Fin (n i))} {U : ∀ i, Finset (Fin (n i))}
    {G : ∀ i, SimpleGraph (Fin (n i))} {D : ∀ i, Piece (G i) (U i)}
    {f : ∀ i, (D i).ι → Word}

theorem Can.linked (h : Can x (fun i => (L i).code)) {a b : X → Word}
    (ha : Can x a) (hb : Can x b) : Decides x (fun i => (L i).Linked (a i) (b i)) := by
  have inj : Function.Injective linkCode := by
    intro u v e
    exact Prod.ext (pair_injective e).1 (pair_injective e).2
  have hl := Decides.mem (a := fun i => (a i,b i)) (fun _ => inj) (ha.pair hb) h.treeLinks
  have hr := Decides.mem (a := fun i => (b i,a i)) (fun _ => inj) (hb.pair ha) h.treeLinks
  exact hl.or hr

structure Named (x : X → Word) (L : ∀ i, Diagram (Fin (n i)))
    (D : ∀ i, Piece (G i) (U i)) (f : ∀ i, (D i).ι → Word) : Prop where
  code : Can x (fun i => (L i).code)
  present : ∀ i, (L i).Presents (D i) (f i)

namespace Named

theorem pull (h : Named x L D f) (arg : Y → X) (hx : Can y (fun i => x (arg i))) :
    Named y (fun i => L (arg i)) (fun i => D (arg i)) (fun i => f (arg i)) :=
  ⟨hx.trans (h.code.reindex arg), fun i => h.present (arg i)⟩

noncomputable def domain (h : Named x L D f) : Domain x (fun i => (D i).ι) := by
  refine Domain.ofNames f (fun i => (h.present i).inj)
    (fun i => (L i).nodes.map Prod.fst) ?_ ?_
  · have hn := Can.item x (fun i => @nodeCode (n i)) (fun i => (L i).nodes)
    unfold nodeCode at hn
    exact h.code.treeNodes.mapList (B := fun _ => Word) (fun _ => id)
      (fun _ => Prod.fst) hn.fst
  · intro i a
    constructor
    · intro ha
      obtain ⟨⟨b,S⟩,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,rfl,_⟩ := ((h.present i).nodes _ _).mp hb
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact List.mem_map.mpr ⟨(f i j,(D i).bag j),
        ((h.present i).nodes _ _).mpr ⟨j,rfl,rfl⟩,rfl⟩

theorem bag (h : Named x L D f) {j : ∀ i, (D i).ι} (hj : Can x (fun i => f i (j i))) :
    Can x (fun i => setCode ((D i).bag (j i))) := by
  let l := fun i => (L i).nodes
  let g := fun i => @nodeCode (n i)
  have hc := Can.item x g l
  unfold g nodeCode at hc
  have test := (hc.fst.eq (hj.inEntry g l)).decides
    (P := fun u => u.val.1 = f u.arg (j u.arg)) (by intro u; simp)
  obtain ⟨a, ha, ht⟩ := h.code.treeNodes.chooseEntry (fun i b => b.1 = f i (j i)) test
    (fun i => ⟨(f i (j i),(D i).bag (j i)),
      ((h.present i).nodes _ _).mpr ⟨j i,rfl,rfl⟩,rfl⟩)
  unfold nodeCode at ht
  apply ht.snd.congr
  intro i
  obtain ⟨k,hk,hb⟩ := ((h.present i).nodes (a i).1 (a i).2).mp (ha i).1
  rw [← hb, (h.present i).inj (hk.trans (ha i).2)]

theorem adjacent (h : Named x L D f) {j k : ∀ i, (D i).ι}
    (hj : Can x (fun i => f i (j i))) (hk : Can x (fun i => f i (k i))) :
    Decides x (fun i => (D i).tree.Adj (j i) (k i)) := by
  apply (h.code.linked hj hk).congr
  intro i
  rw [(h.present i).links]
  simp [(h.present i).inj.eq_iff]

end Named
end Planar.Stack
end

-- Planar.TreeCut
section
/-!
# Separations used in removing flaps

For cuts of a finite vertex set the two opposite corner orders add up
to the sum of the original orders. Thus a minimum separation between
two flaps can be used to project a small bag without enlarging it.
This proves the requisite cardinality inequality directly, without
constructing disjoint paths. See §2, “Removing flaps”, in
`algorithm/polynomial-table/planar-polynomial.tex`.
-/

open SimpleGraph

namespace Planar.Tree

variable {V : Type*} {G : SimpleGraph V} {A B C D X Y P Q : Finset V}

/-- Two sets do not touch if they have no vertex and no edge between them. -/
structure Apart (G : SimpleGraph V) (A B : Finset V) : Prop where
  disjoint : Disjoint A B
  noEdge : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b

lemma Apart.symm (h : Apart G A B) : Apart G B A :=
  ⟨h.disjoint.symm, fun b hb a ha hba => h.noEdge a ha b hb hba.symm⟩

lemma Apart.mono (h : Apart G A B) (hC : C ⊆ A) (hD : D ⊆ B) : Apart G C D :=
  ⟨h.disjoint.mono hC hD, fun _ hc _ hd => h.noEdge _ (hC hc) _ (hD hd)⟩

variable [Fintype V] [DecidableEq V]

/-- A vertex separation. Its separator is `X ∩ Y`. -/
structure Separation (G : SimpleGraph V) (X Y : Finset V) : Prop where
  covers : X ∪ Y = Finset.univ
  sep : Separated G X Y

lemma Separation.symm (h : Separation G X Y) : Separation G Y X :=
  ⟨(Finset.union_comm _ _).trans h.covers, h.sep.symm⟩

lemma Separation.mem (h : Separation G X Y) (v : V) : v ∈ X ∨ v ∈ Y :=
  Finset.mem_union.mp (by rw [h.covers]; exact Finset.mem_univ _)

lemma Separation.corner (h : Separation G X Y) (p : Separation G P Q) :
    Separation G (X ∩ P) (Y ∪ Q) := by
  constructor
  · ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_univ, iff_true]
    have := h.mem v
    have := p.mem v
    tauto
  · intro x hx hx' y _ hy' hxy
    rw [Finset.mem_inter] at hx hy'
    rw [Finset.mem_union] at hx'
    have hyX : y ∈ X := by
      by_contra hn
      exact h.sep _ hx.1 (fun h => hx' (.inl h)) _ ((h.mem y).resolve_left hn) hn hxy
    have hyP : y ∈ P := by
      by_contra hn
      exact p.sep _ hx.2 (fun h => hx' (.inr h)) _ ((p.mem y).resolve_left hn) hn hxy
    exact hy' ⟨hyX, hyP⟩

/-- Counting the two corner separators. -/
lemma Separation.corner_card (h : Separation G X Y) (p : Separation G P Q) :
    ((X ∩ P) ∩ (Y ∪ Q)).card + ((X ∪ P) ∩ (Y ∩ Q)).card =
      (X ∩ Y).card + (P ∩ Q).card := by
  have hl := Finset.card_union_add_card_inter (X ∩ P) (Y ∪ Q)
  have hr := Finset.card_union_add_card_inter (X ∪ P) (Y ∩ Q)
  have hxy := Finset.card_union_add_card_inter X Y
  have hpq := Finset.card_union_add_card_inter P Q
  have hxp := Finset.card_union_add_card_inter X P
  have hyq := Finset.card_union_add_card_inter Y Q
  rw [(h.corner p).covers] at hl
  rw [(h.symm.corner p.symm).symm.covers] at hr
  rw [h.covers] at hxy
  rw [p.covers] at hpq
  omega

/-- `A` and `B` lie strictly on opposite sides. -/
structure Divides (G : SimpleGraph V) (A B X Y : Finset V) extends Separation G X Y where
  left : Disjoint A Y
  right : Disjoint B X

lemma Divides.symm (h : Divides G A B X Y) : Divides G B A Y X :=
  ⟨h.toSeparation.symm, h.right, h.left⟩

lemma Divides.corner (h : Divides G A B X Y) (p : Separation G P Q) (ha : Disjoint A Q) :
    Divides G A B (X ∩ P) (Y ∪ Q) := by
  refine ⟨h.toSeparation.corner p, ?_, h.right.mono_right Finset.inter_subset_left⟩
  exact Finset.disjoint_left.mpr fun _ hv hu =>
    (Finset.mem_union.mp hu).elim (Finset.disjoint_left.mp h.left hv)
      (Finset.disjoint_left.mp ha hv)

lemma Apart.divides [DecidableRel G.Adj] (h : Apart G A B) :
    Divides G A B (A ∪ external G A) (Finset.univ \ A) := by
  have hsub : external G A ⊆ Finset.univ \ A :=
    fun _ hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (mem_external.mp hx).1⟩
  refine ⟨⟨?_, (separated_external G _ _ hsub).symm⟩, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  · exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  · refine Finset.disjoint_left.mpr fun v hv hu => ?_
    rcases Finset.mem_union.mp hu with hm | hm
    · exact Finset.disjoint_left.mp h.disjoint hm hv
    · obtain ⟨_, a, ha, hav⟩ := mem_external.mp hm
      exact h.noEdge a ha v hv hav

structure MinimumCut (G : SimpleGraph V) (A B X Y : Finset V) extends Divides G A B X Y where
  least : ∀ P Q, Divides G A B P Q → (X ∩ Y).card ≤ (P ∩ Q).card

lemma Apart.exists_minimumCut (h : Apart G A B) : ∃ X Y, MinimumCut G A B X Y := by
  classical
  let orders := {k : ℕ | ∃ X Y, Divides G A B X Y ∧ (X ∩ Y).card = k}
  have hne : orders.Nonempty := ⟨_, _, _, h.divides, rfl⟩
  obtain ⟨X, Y, hd, heq⟩ := Nat.sInf_mem hne
  exact ⟨X, Y, hd, fun P Q hp => heq.le.trans (Nat.sInf_le (s := orders) ⟨P, Q, hp, rfl⟩)⟩

lemma MinimumCut.symm (h : MinimumCut G A B X Y) : MinimumCut G B A Y X := by
  refine ⟨h.toDivides.symm, fun P Q hp => ?_⟩
  rw [Finset.inter_comm Y X, Finset.inter_comm P Q]
  exact h.least _ _ hp.symm

/-- The opposite corner cannot cost more than the old separator. -/
lemma MinimumCut.corner_le (h : MinimumCut G A B X Y) (p : Separation G P Q)
    (ha : Disjoint A Q) : ((X ∪ P) ∩ (Y ∩ Q)).card ≤ (P ∩ Q).card := by
  have hmin := h.least _ _ (h.toDivides.corner p ha)
  have heq := h.toSeparation.corner_card p
  omega

end Planar.Tree
end

-- Planar.TreePartial
section
/-!
# A partial decomposition with implicit leaves

The small bags decompose the covered vertex set `U`. The components of
the complement are the flaps. Each has an anchor bag containing its
external neighborhood. Attaching a leaf containing that component and
its neighborhood is therefore implicit in the representation.
-/

open SimpleGraph

namespace Planar.Tree

section Approach

variable {ι : Type*} {T : SimpleGraph ι} {r : ι} {s : Set ι}

/-- Nodes visited by every walk from `r` into `s`. -/
def approach (T : SimpleGraph ι) (r : ι) (s : Set ι) : Set ι :=
  {i | ∀ j ∈ s, ∀ q : T.Walk r j, i ∈ q.support}

lemma root_mem_approach : r ∈ approach T r s :=
  fun _ _ q => q.start_mem_support

lemma approach_inter (ht : T.IsTree) (hs : (T.induce s).Connected) (r : ι) :
    (s ∩ approach T r s).Nonempty := by
  obtain ⟨i, hi, hgate⟩ := ht.exists_gate hs r
  exact ⟨i, hi, hgate⟩

/-- The approach is exactly the path to the gate. -/
lemma connected_approach (ht : T.IsTree) (hs : (T.induce s).Connected) (r : ι) :
    (T.induce (approach T r s)).Connected := by
  classical
  obtain ⟨i, hi, hgate⟩ := ht.exists_gate hs r
  obtain ⟨w⟩ := ht.connected.preconnected r i
  let p := w.toPath
  have heq : approach T r s = {t | t ∈ p.val.support} := by
    ext t
    constructor
    · exact fun h => h i hi p.val
    · intro h j hj q
      have hqi := hgate j hj q
      have he := (ht.isAcyclic.subsingleton_path r i).elim p (q.takeUntil i hqi).toPath
      apply q.support_takeUntil_subset_support hqi
      apply (q.takeUntil i hqi).support_toPath_subset_support
      rw [← he]
      exact h
  rw [heq]
  exact p.val.connected_induce_support

end Approach

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U A B C : Finset V} {K : ℕ} {x y : V}

/-- A connected region left outside the small bags. -/
abbrev Flap (G : SimpleGraph V) (U C : Finset V) : Prop :=
  Component G (Finset.univ \ U) C

omit [DecidableRel G.Adj] in
lemma Flap.outside (h : Flap G U C) (hx : x ∈ C) : x ∉ U :=
  (Finset.mem_sdiff.mp (h.subset hx)).2

lemma Flap.boundary (h : Flap G U C) : external G C ⊆ U :=
  h.external_subset (by simp [external_univ])

lemma exists_flap (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∉ U) :
    ∃ C, Flap G U C ∧ x ∈ C := by
  have hx' : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
  exact ⟨_, componentFrom_spec G hx', mem_componentFrom G hx'⟩

/-- A partial decomposition in which all unresolved leaves are implicit.
The tree is nonempty even if its covered vertex set is empty. -/
structure Patch (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (U : Finset V) where
  D : Piece G U
  small : ∀ i, (D.bag i).card ≤ K
  anchors : ∀ C, Flap G U C → {i // external G C ⊆ D.bag i}

namespace Patch

/-- A combinatorial construction may keep only existence proofs.
An executable construction supplies the selected anchors directly. -/
noncomputable def ofAnchors (D : Piece G U) (h : ∀ i, (D.bag i).card ≤ K)
    (ha : ∀ C, Flap G U C → ∃ i, external G C ⊆ D.bag i) : Patch G K U where
  D := D
  small := h
  anchors := fun C hc => ⟨Classical.choose (ha C hc), Classical.choose_spec (ha C hc)⟩

def star (G : SimpleGraph V) [DecidableRel G.Adj] (h : U.card ≤ K) :
    Patch G K U where
  D := Piece.single G U
  small := fun _ => h
  anchors := fun _ hc => ⟨⟨()⟩, Flap.boundary hc⟩

lemma complete (P : Patch G K Finset.univ) : Small G K :=
  ⟨P.D.toDecomposition, P.small⟩

def ofDecomposition (D : G.TreeDecomposition) (h : ∀ i, (D.bag i).card ≤ K) :
    Patch G K Finset.univ where
  D := Piece.ofDecomposition D
  small := h
  anchors := fun C hc => by
    exfalso
    obtain ⟨v, hv⟩ := hc.nonempty
    exact Flap.outside hc hv (Finset.mem_univ _)

variable (P : Patch G K U)

def anchor (C : Finset V) (h : Flap G U C) : P.D.ι := (P.anchors C h).1

lemma anchor_covers (C : Finset V) (h : Flap G U C) :
    external G C ⊆ P.D.bag (P.anchor C h) := (P.anchors C h).2

/-- Covered vertices occur at their bags. An uncovered vertex is represented
at the anchor of its unique flap. -/
noncomputable def locations (v : V) : Set P.D.ι :=
  if hv : v ∈ U then {i | v ∈ P.D.bag i}
  else {i | i = P.anchor (componentFrom G (Finset.univ \ U) v)
    (componentFrom_spec G (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩))}

lemma locations_inside (hx : x ∈ U) :
    P.locations x = {i | x ∈ P.D.bag i} := by simp [locations, hx]

lemma locations_flap (hC : Flap G U C) (hx : x ∈ C) :
    P.locations x = {P.anchor C hC} := by
  have hx' := hC.subset hx
  have heq := (componentFrom_spec G hx').unique hC (mem_componentFrom G hx') hx
  unfold locations
  split
  · exact False.elim (Flap.outside hC hx (by assumption))
  · subst C
    rfl

lemma mem_locations_of_bag {i : P.D.ι} (hx : x ∈ P.D.bag i) : i ∈ P.locations x := by
  rw [P.locations_inside (P.D.inside i hx)]
  exact hx

lemma connected_locations (x : V) : (P.D.tree.induce (P.locations x)).Connected := by
  by_cases hx : x ∈ U
  · rw [P.locations_inside hx]
    exact P.D.connected x hx
  · obtain ⟨C, hC, hxC⟩ := exists_flap G hx
    rw [P.locations_flap hC hxC]
    exact { preconnected := Preconnected.of_subsingleton, nonempty := ⟨⟨_, rfl⟩⟩ }

lemma anchor_mem_locations (hC : Flap G U C) (hx : x ∈ C) (hxy : G.Adj x y) :
    P.anchor C hC ∈ P.locations y := by
  by_cases hy : y ∈ U
  · have hyn : y ∉ C := fun hyC => Flap.outside hC hyC hy
    exact P.mem_locations_of_bag
      (P.anchor_covers C hC (mem_external.mpr ⟨hyn, x, hx, hxy⟩))
  · have hyC := hC.closed x hx _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩) hxy
    rw [P.locations_flap hC hyC]
    exact rfl

lemma locations_adj (hxy : G.Adj x y) : ∃ i, i ∈ P.locations x ∧ i ∈ P.locations y := by
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · obtain ⟨i, hi, hj⟩ := P.D.edge_mem x hx y hy hxy
      exact ⟨i, P.mem_locations_of_bag hi, P.mem_locations_of_bag hj⟩
    · obtain ⟨C, hC, hyC⟩ := exists_flap G hy
      exact ⟨_, P.anchor_mem_locations hC hyC hxy.symm, by rw [P.locations_flap hC hyC]; rfl⟩
  · obtain ⟨C, hC, hxC⟩ := exists_flap G hx
    exact ⟨P.anchor C hC, by rw [P.locations_flap hC hxC]; rfl, P.anchor_mem_locations hC hxC hxy⟩

/-- All occurrences are reachable without visiting `i` whenever one is
and the vertex is absent from the bag of `i`. -/
lemma avoid_location {i r : P.D.ι} (hx : x ∉ P.D.bag i)
    (ha : i ∉ approach P.D.tree r (P.locations x)) {j : P.D.ι} (hj : j ∈ P.locations x) :
    ∃ q : P.D.tree.Walk r j, i ∉ q.support := by
  classical
  change ¬∀ z ∈ P.locations x, ∀ q : P.D.tree.Walk r z, i ∈ q.support at ha
  push Not at ha
  obtain ⟨z, hz, p, hp⟩ := ha
  by_cases hu : x ∈ U
  · obtain ⟨q, hq⟩ := (induce_connected_iff_walks.mp (P.connected_locations x)).2 z hz j hj
    refine ⟨p.append q, ?_⟩
    rw [Walk.mem_support_append_iff]
    refine fun h => hx ?_
    have hi := hq i (h.resolve_left hp)
    rw [P.locations_inside hu] at hi
    exact hi
  · obtain ⟨C, hc, hxC⟩ := exists_flap G hu
    rw [P.locations_flap hc hxC, Set.mem_singleton_iff] at hj hz
    subst z j
    exact ⟨p, hp⟩

end Patch

end Planar.Tree
end

-- Planar.MachinePatch
section
/-!
# Implicit leaves in a partial decomposition

For every outside component there must be a named node containing its
whole external neighborhood. Selecting the first such node in the input
list gives a polynomial-time anchor function for the abstract patch.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical

structure Diagram.Anchored {V : Type} [Fintype V] [DecidableEq V]
    (L : Diagram V) (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (K : ℕ) : Prop where
  valid : L.Valid G U K
  anchors : ∀ C, Flap G U C → ∃ a ∈ L.nodes, external G C ⊆ a.2

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {K : ℕ} {L : Diagram V}

theorem Diagram.anchored_single (G : SimpleGraph V) [DecidableRel G.Adj] (h : U.card ≤ K) :
    (single U).Anchored G U K :=
  ⟨single_valid G h, fun _ hc => ⟨([],U),List.mem_cons_self,Flap.boundary hc⟩⟩

theorem Diagram.Presents.anchored (P : Patch G K U) {f : P.D.ι → Word}
    (h : L.Presents P.D f) : L.Anchored G U K := by
  refine ⟨⟨P.D,f,h,P.small⟩,fun C hc => ?_⟩
  let j := P.anchor C hc
  exact ⟨(f j,P.D.bag j),(h.nodes _ _).mpr ⟨j,rfl,rfl⟩,P.anchor_covers C hc⟩

end
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {L : ∀ i, Diagram (Fin (n i))} {U C : ∀ i, Finset (Fin (n i))}
    {G : ∀ i, SimpleGraph (Fin (n i))}

structure EffectivePatch (x : X → Word) (L : ∀ i, Diagram (Fin (n i)))
    (P : ∀ i, Patch (G i) (K i) (U i)) (f : ∀ i, (P i).D.ι → Word) : Prop where
  graph : Can x (fun i => encode (G i))
  covered : Can x (fun i => setCode (U i))
  named : Named x L (fun i => (P i).D) f
  anchor : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (C : ∀ j, Finset (Fin (n (arg j)))),
    Can y (fun j => x (arg j)) → Can y (fun j => setCode (C j)) →
    ∀ hc : ∀ j, Flap (G (arg j)) (U (arg j)) (C j),
      Can y (fun j => f (arg j) ((P (arg j)).anchor (C j) (hc j)))

theorem effectivePatch (h : ∀ i, (L i).Anchored (G i) (U i) (K i))
    (hg : Can x (fun i => encode (G i))) (hu : Can x (fun i => setCode (U i)))
    (hl : Can x (fun i => (L i).code)) :
    ∃ (P : ∀ i, Patch (G i) (K i) (U i)) (f : ∀ i, (P i).D.ι → Word),
      EffectivePatch x L P f := by
  choose D name present small using fun i => (h i).valid
  let F := Σ i, {C // Flap (G i) (U i) C}
  let w := fun u : F => pair (x u.1) (setCode u.2.val)
  have he := Can.refl w
  unfold w at he
  have g := he.fst.trans (hg.reindex Sigma.fst)
  have l := he.fst.trans (hl.reindex Sigma.fst)
  let H := fun u : F => G u.1
  have b := Can.external (n := fun u : F => n u.1) H g (C := fun u => u.2.val) he.snd
  obtain ⟨a,ok,read⟩ := l.treeAnchor (Can.order H g) b
    (fun u => (h u.1).anchors u.2.val u.2.property)
  choose j hj hb using fun u : F =>
    (present u.1 |>.nodes (a u).1 (a u).2).mp (ok u).1
  let P := fun i => (⟨D i,small i,fun C hc => ⟨j ⟨i,C,hc⟩,by
    rw [hb ⟨i,C,hc⟩]
    exact (ok ⟨i,C,hc⟩).2⟩⟩ : Patch (G i) (K i) (U i))
  refine ⟨P,name,hg,hu,⟨hl,present⟩,?_⟩
  intro Y y arg C hx hc okC
  let call := fun t => (⟨arg t,C t,okC t⟩ : F)
  exact ((hx.pair hc).trans (read.reindex call)).congr (fun t => (hj (call t)).symm)

namespace EffectivePatch
variable {P : ∀ i, Patch (G i) (K i) (U i)} {f : ∀ i, (P i).D.ι → Word}

theorem pull (h : EffectivePatch x L P f) (arg : Y → X) (hx : Can y (fun i => x (arg i))) :
    EffectivePatch y (fun i => L (arg i)) (fun i => P (arg i)) (fun i => f (arg i)) := by
  refine ⟨hx.trans (h.graph.reindex arg), hx.trans (h.covered.reindex arg),
    h.named.pull arg hx, ?_⟩
  intro Z z a C hy hc ok
  exact h.anchor (arg ∘ a) C (hy.trans (hx.reindex a)) hc ok

theorem readAnchor (h : EffectivePatch x L P f) (hc : Can x (fun i => setCode (C i)))
    (ok : ∀ i, Flap (G i) (U i) (C i)) :
    Can x (fun i => f i ((P i).anchor (C i) (ok i))) :=
  h.anchor id C (Can.refl x) hc ok

end EffectivePatch
end Planar.Stack
end

-- Planar.MachineApproach
section
/-!
# Paths to a set in an explicitly named tree

A node is on every approach from a specified root to a target set if
and only if removing it leaves no reachable target. This test works on
any polynomial domain and does not require the target set to be connected.
-/

namespace Planar.Stack.Domain
open Planar.Tree SimpleGraph Relation
variable {X α : Type} {x : X → Word} {A : X → Type}

private theorem avoids (G : SimpleGraph α) (a r j : α) :
    (∃ q : G.Walk r j, a ∉ q.support) ↔
      a ≠ r ∧ ReflTransGen (fun u v => G.Adj u v ∧ a ≠ v) r j := by
  constructor
  · rintro ⟨q,hq⟩
    induction q with
    | nil => exact ⟨by simpa using hq,.refl⟩
    | @cons u v w h q ih =>
      rw [Walk.support_cons, List.mem_cons, not_or] at hq
      obtain ⟨hne,hr⟩ := ih hq.2
      exact ⟨hq.1,hr.head ⟨h,hne⟩⟩
  · rintro ⟨hne,hr⟩
    induction hr using ReflTransGen.head_induction_on with
    | refl => exact ⟨.nil,by simpa using hne⟩
    | head he _ ih =>
      obtain ⟨q,hq⟩ := ih he.2
      exact ⟨.cons he.1 q,by simpa only [Walk.support_cons,List.mem_cons,not_or]
        using (And.intro hne hq)⟩

private theorem approach_iff (G : SimpleGraph α) (a r : α) (S : Set α) :
    a ∈ approach G r S ↔
      ¬ (a ≠ r ∧ ∃ j, j ∈ S ∧ ReflTransGen (fun u v => G.Adj u v ∧ a ≠ v) r j) := by
  constructor
  · rintro h ⟨hne,j,hj,hr⟩
    obtain ⟨q,hq⟩ := (avoids _ _ _ _).mpr ⟨hne,hr⟩
    exact hq (h j hj q)
  · intro hn j hj q
    by_contra hq
    obtain ⟨hne,hr⟩ := (avoids G a r j).mp ⟨q,hq⟩
    exact hn ⟨hne,j,hj,hr⟩

theorem onApproach (d : Domain x A) (G : ∀ i, SimpleGraph (A i))
    (s : ∀ i, Set (A i)) (r a : ∀ i, A i)
    (hg : Decides (d.product d).bind (fun u => (G u.1).Adj u.2.1 u.2.2))
    (hs : Decides d.bind (fun u => u.2 ∈ s u.1))
    (hr : Can x (fun i => d.code i (r i))) (ha : Can x (fun i => d.code i (a i))) :
    Decides x (fun i => a i ∈ approach (G i) (r i) (s i)) := by
  let rel := fun i u v => (G i).Adj u v ∧ a i ≠ v
  let e := d.product d
  have he := hg.and (d.eq Sigma.fst (e.lift ha) (d.pairVar d).snd).neg
  have hc := d.reach rel r hr he
  have hm := (d.table_iff (fun i => ReflTransGen (rel i) (r i))).mp hc
  have h := d.ex (fun i j => j ∈ s i ∧ ReflTransGen (rel i) (r i) j) (hs.and hm)
  exact ((d.eq id ha hr).neg.and h).neg.congr (fun _ => (approach_iff _ _ _ _).symm)

end Planar.Stack.Domain
end

-- Planar.TreeProject
section
/-!
# Projection of a partial decomposition across a minimum cut

For a flap `A` on the left of a separation `(X,Y)`, keep the covered
vertices in `Y` and add every vertex of `X ∩ Y` on its path from the
anchor of `A` to its former occurrence set. The small-bag bound follows
by taking the opposite corner with the separation at the old bag.
-/

open SimpleGraph

namespace Planar.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U A B C X Y : Finset V} {K : ℕ} {x y : V}

/-- Covered vertices on the retained side, together with the whole separator. -/
def projectedSet (U X Y : Finset V) : Finset V := (U ∩ Y) ∪ (X ∩ Y)

omit [Fintype V] in
@[simp] lemma mem_projectedSet :
    x ∈ projectedSet U X Y ↔ (x ∈ U ∧ x ∈ Y) ∨ (x ∈ X ∧ x ∈ Y) := by
  simp [projectedSet]

omit [Fintype V] in
lemma projectedSet_subset : projectedSet U X Y ⊆ Y :=
  Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right

namespace Patch

variable (P : Patch G K U) (ha : Flap G U A)

noncomputable def route (ha : Flap G U A) (v : V) : Set P.D.ι :=
  approach P.D.tree (P.anchor A ha) (P.locations v)

open scoped Classical in
noncomputable def nearSide (ha : Flap G U A) (i : P.D.ι) : Finset V :=
  Finset.univ.filter fun v => v ∈ A ∨ v ∈ P.D.bag i ∨ i ∉ P.route ha v

open scoped Classical in
noncomputable def farSide (ha : Flap G U A) (i : P.D.ι) : Finset V :=
  Finset.univ.filter fun v => v ∉ A ∧ (v ∈ P.D.bag i ∨ i ∈ P.route ha v)

@[simp] lemma mem_nearSide {i : P.D.ι} :
    x ∈ P.nearSide ha i ↔ x ∈ A ∨ x ∈ P.D.bag i ∨ i ∉ P.route ha x := by
  simp [nearSide]

@[simp] lemma mem_farSide {i : P.D.ι} :
    x ∈ P.farSide ha i ↔ x ∉ A ∧ (x ∈ P.D.bag i ∨ i ∈ P.route ha x) := by
  simp [farSide]

lemma sides_inter (i : P.D.ι) : P.nearSide ha i ∩ P.farSide ha i = P.D.bag i := by
  ext x
  rw [Finset.mem_inter, mem_nearSide, mem_farSide]
  have hx : x ∈ P.D.bag i → x ∉ A := fun h hm => Flap.outside ha hm (P.D.inside i h)
  tauto

lemma disjoint_farSide (i : P.D.ι) : Disjoint A (P.farSide ha i) :=
  Finset.disjoint_left.mpr fun _ hx hy => (P.mem_farSide ha |>.mp hy).1 hx

/-- Each small bag separates the portion toward the chosen flap from the
portion beyond the bag. Vertices of a flap are assigned to its anchor. -/
lemma side_separation (i : P.D.ι) : Separation G (P.nearSide ha i) (P.farSide ha i) := by
  constructor
  · ext v
    rw [Finset.mem_union, mem_nearSide, mem_farSide]
    have := Finset.mem_univ v
    tauto
  · intro x _ hx y _ hy hxy
    rw [mem_farSide] at hx
    rw [mem_nearSide] at hy
    have hyn : y ∉ A := fun h => hy (.inl h)
    have hyb : y ∉ P.D.bag i := fun h => hy (.inr (.inl h))
    have hroute : i ∈ P.route ha y := by
      by_contra hn
      exact hy (.inr (.inr hn))
    by_cases hxa : x ∈ A
    · have hloc := P.anchor_mem_locations ha hxa hxy
      have hi := hroute _ hloc Walk.nil
      simp only [Walk.support_nil, List.mem_singleton] at hi
      subst i
      exact hyb (P.anchor_covers A ha (mem_external.mpr ⟨hyn, x, hxa, hxy⟩))
    · have hxb : x ∉ P.D.bag i := fun h => hx ⟨hxa, .inl h⟩
      have hxr : i ∉ P.route ha x := fun h => hx ⟨hxa, .inr h⟩
      obtain ⟨j, hxj, hyj⟩ := P.locations_adj hxy
      obtain ⟨q, hq⟩ := P.avoid_location hxb hxr hxj
      exact hq (hroute j hyj q)

open scoped Classical in
noncomputable def projectBag (ha : Flap G U A) (X Y : Finset V) (i : P.D.ι) : Finset V :=
  (P.D.bag i ∩ Y) ∪ ((X ∩ Y).filter fun v => i ∈ P.route ha v)

@[simp] lemma mem_projectBag {i : P.D.ι} :
    x ∈ P.projectBag ha X Y i ↔
      (x ∈ P.D.bag i ∧ x ∈ Y) ∨ (x ∈ X ∩ Y ∧ i ∈ P.route ha x) := by
  simp [projectBag]

lemma projectBag_inside (X Y : Finset V) (i : P.D.ι) :
    P.projectBag ha X Y i ⊆ projectedSet U X Y := by
  intro v hv
  rw [mem_projectBag] at hv
  rw [mem_projectedSet]
  exact hv.elim (fun h => .inl ⟨P.D.inside i h.1, h.2⟩)
    (fun h => .inr (Finset.mem_inter.mp h.1))

lemma projectBag_root (X Y : Finset V) :
    X ∩ Y ⊆ P.projectBag ha X Y (P.anchor A ha) :=
  fun _ hx => (P.mem_projectBag ha).mpr (.inr ⟨hx, root_mem_approach⟩)

lemma projectBag_at_anchor (hC : Flap G U C) (hx : x ∈ C) (hs : x ∈ X ∩ Y) :
    x ∈ P.projectBag ha X Y (P.anchor C hC) := by
  rw [mem_projectBag]
  refine .inr ⟨hs, ?_⟩
  unfold route
  rw [P.locations_flap hC hx]
  rintro j (rfl : j = _) q
  exact q.end_mem_support

/-- No projected bag has more vertices than its original. -/
lemma projectBag_card (h : MinimumCut G A B X Y) (i : P.D.ι) :
    (P.projectBag ha X Y i).card ≤ (P.D.bag i).card := by
  have hc := h.corner_le (P.side_separation ha i) (P.disjoint_farSide ha i)
  rw [P.sides_inter ha] at hc
  refine (Finset.card_le_card ?_).trans hc
  intro v hv
  rw [mem_projectBag] at hv
  simp only [Finset.mem_inter, Finset.mem_union, mem_nearSide, mem_farSide]
  have hy : v ∈ Y := projectedSet_subset (P.projectBag_inside ha X Y i
    ((P.mem_projectBag ha).mpr hv))
  have hn : v ∉ A := fun hm => Finset.disjoint_left.mp h.left hm hy
  rw [Finset.mem_inter] at hv
  tauto

omit [Fintype V] in
lemma separator_of_outside (hx : x ∈ projectedSet U X Y) (hxu : x ∉ U) :
    x ∈ X ∩ Y :=
  Finset.mem_inter.mpr ((mem_projectedSet.mp hx).resolve_left (fun h => hxu h.1))

lemma projectBag_adj_outside (hx : x ∈ projectedSet U X Y) (hxu : x ∉ U)
    (hy : y ∈ projectedSet U X Y) (hxy : G.Adj x y) :
    ∃ i, x ∈ P.projectBag ha X Y i ∧ y ∈ P.projectBag ha X Y i := by
  obtain ⟨C, hC, hxC⟩ := exists_flap G hxu
  refine ⟨_, P.projectBag_at_anchor ha hC hxC (separator_of_outside hx hxu), ?_⟩
  by_cases hyC : y ∈ C
  · exact P.projectBag_at_anchor ha hC hyC (separator_of_outside hy (Flap.outside hC hyC))
  · have hyN : y ∈ external G C := mem_external.mpr ⟨hyC, x, hxC, hxy⟩
    exact (P.mem_projectBag ha).mpr (.inl ⟨P.anchor_covers C hC hyN, projectedSet_subset hy⟩)

lemma projectBag_adj (hx : x ∈ projectedSet U X Y) (hy : y ∈ projectedSet U X Y)
    (hxy : G.Adj x y) :
    ∃ i, x ∈ P.projectBag ha X Y i ∧ y ∈ P.projectBag ha X Y i := by
  by_cases hxu : x ∈ U
  · by_cases hyu : y ∈ U
    · obtain ⟨i, hi, hj⟩ := P.D.edge_mem x hxu y hyu hxy
      exact ⟨i, (P.mem_projectBag ha).mpr (.inl ⟨hi, projectedSet_subset hx⟩),
        (P.mem_projectBag ha).mpr (.inl ⟨hj, projectedSet_subset hy⟩)⟩
    · obtain ⟨i, hi, hj⟩ := P.projectBag_adj_outside ha hy hyu hx hxy.symm
      exact ⟨i, hj, hi⟩
  · exact P.projectBag_adj_outside ha hx hxu hy hxy

lemma projectBag_connected (hx : x ∈ projectedSet U X Y) :
    (P.D.tree.induce {i | x ∈ P.projectBag ha X Y i}).Connected := by
  have hy : x ∈ Y := projectedSet_subset hx
  have hconn := P.connected_locations x
  have hc : (P.D.tree.induce (P.route ha x)).Connected :=
    connected_approach P.D.isTree hconn _
  by_cases hu : x ∈ U
  · by_cases hs : x ∈ X ∩ Y
    · have heq : {i | x ∈ P.projectBag ha X Y i} = P.locations x ∪ P.route ha x := by
        ext i
        rw [Set.mem_ofPred, mem_projectBag, P.locations_inside hu, Set.mem_union, Set.mem_ofPred]
        tauto
      rw [heq]
      exact induce_union_connected hconn.preconnected hc.preconnected
        (approach_inter P.D.isTree hconn _)
    · have heq : {i | x ∈ P.projectBag ha X Y i} = P.locations x := by
        ext i
        rw [Set.mem_ofPred, mem_projectBag, P.locations_inside hu, Set.mem_ofPred]
        tauto
      rw [heq]
      exact hconn
  · have hs := separator_of_outside hx hu
    have heq : {i | x ∈ P.projectBag ha X Y i} = P.route ha x := by
      ext i
      rw [Set.mem_ofPred, mem_projectBag]
      have hn : x ∉ P.D.bag i := fun hi => hu (P.D.inside i hi)
      tauto
    rw [heq]
    exact hc

/-- Restriction to one side with the whole separator extended to the anchor. -/
noncomputable def project (ha : Flap G U A) (X Y : Finset V) :
    Piece G (projectedSet U X Y) where
  ι := P.D.ι
  tree := P.D.tree
  isTree := P.D.isTree
  bag := P.projectBag ha X Y
  inside := P.projectBag_inside ha X Y
  vertex_mem := fun _ hx => (induce_connected_iff_walks.mp (P.projectBag_connected ha hx)).1
  edge_mem := fun _ hx _ hy => P.projectBag_adj ha hx hy
  connected := fun _ hx => P.projectBag_connected ha hx

/-- A remaining component inside an old flap can still use its old anchor. -/
lemma project_covers_boundary {F : Finset V} (hC : Flap G U C) (hf : F ⊆ C)
    (hn : external G F ⊆ projectedSet U X Y) :
    external G F ⊆ P.projectBag ha X Y (P.anchor C hC) := by
  intro v hv
  by_cases hc : v ∈ C
  · exact P.projectBag_at_anchor ha hC hc (separator_of_outside (hn hv) (Flap.outside hC hc))
  · obtain ⟨_, w, hw, hwv⟩ := mem_external.mp hv
    have hvC := P.anchor_covers C hC (mem_external.mpr ⟨hc, w, hf hw, hwv⟩)
    exact (P.mem_projectBag ha).mpr (.inl ⟨hvC, projectedSet_subset (hn hv)⟩)

end Patch

end Planar.Tree
end

-- Planar.MachineLocations
section
/-!
# Computing projected bags

A covered vertex is located at all nodes whose bags contain it. For
an uncovered vertex first compute its outside component, then the
component's chosen anchor. The approach test decides whether to add
the vertex at the current node during projection.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x y : X → Word} {n K : X → ℕ}
    {L : ∀ i, Diagram (Fin (n i))} {U C S T : ∀ i, Finset (Fin (n i))}
    {G : ∀ i, SimpleGraph (Fin (n i))}

theorem Can.guard {p : X → Prop} (test : Decides x p)
    (yes : Can (fun u : {i // p i} => x u) (fun u => y u))
    (no : Can (fun u : {i // ¬p i} => x u) (fun u => y u)) : Can x y := by
  apply test.decide.branch
  · exact yes.reindex (fun u : {i // decide (p i) = true} => ⟨u.val,of_decide_eq_true u.property⟩)
  · exact no.reindex (fun u : {i // decide (p i) = false} => ⟨u.val,of_decide_eq_false u.property⟩)

theorem Decides.branch {p q : X → Prop} (test : Decides x p)
    (yes : Decides (fun u : {i // p i} => x u) (fun u => q u))
    (no : Decides (fun u : {i // ¬p i} => x u) (fun u => q u)) : Decides x q :=
  (Can.guard (y := fun i => [Decidable.decide (q i)]) test yes.decide no.decide).decides
    (by intro i; simp)

namespace EffectivePatch
variable {P : ∀ i, Patch (G i) (K i) (U i)} {f : ∀ i, (P i).D.ι → Word}
    {v : ∀ i, Fin (n i)} {j : ∀ i, (P i).D.ι}

theorem locations (h : EffectivePatch x L P f) (hv : Can x (fun i => vertexCode (v i)))
    (hj : Can x (fun i => f i (j i))) :
    Decides x (fun i => j i ∈ (P i).locations (v i)) := by
  apply (h.covered.memSet hv).branch
  · apply (((h.named.bag hj).memSet hv).reindex Subtype.val).congr
    intro u
    rw [Patch.locations_inside _ u.property]
    rfl
  · let args := {i // v i ∉ U i}
    let a := fun u : args => u.val
    let W := fun i => Finset.univ \ U i
    let F := fun i => componentFrom (G i) (W i) (v i)
    have mem (u : args) : v (a u) ∈ W (a u) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,u.property⟩
    have hc (u : args) : Flap (G (a u)) (U (a u)) (F (a u)) :=
      componentFrom_spec _ (mem u)
    have hn := Can.order G h.graph
    have hF := Can.component G h.graph (hn.diff hn.univSet h.covered) hv
    have ha := h.anchor a (fun u => F (a u)) (Can.refl _) (hF.reindex a) hc
    apply ((hj.reindex a).eq ha).decides
    intro u
    rw [Patch.locations_flap _ (hc u) (mem_componentFrom _ (mem u))]
    simp [(h.named.present (a u)).inj.eq_iff, a]

theorem route (h : EffectivePatch x L P f) (hc : Can x (fun i => setCode (C i)))
    (ok : ∀ i, Flap (G i) (U i) (C i))
    (hv : Can x (fun i => vertexCode (v i))) (hj : Can x (fun i => f i (j i))) :
    Decides x (fun i => j i ∈ (P i).route (ok i) (v i)) := by
  let d := h.named.domain
  let e := d.product d
  have he := d.pairVar d
  have adj := (h.named.pull Sigma.fst e.outer).adjacent
    (j := fun u => u.2.1) (k := fun u => u.2.2) he.fst he.snd
  have loc := (h.pull Sigma.fst d.outer).locations (d.lift hv) (j := fun u : Σ i, (P i).D.ι => u.2) d.var
  exact d.onApproach (fun i => (P i).D.tree) (fun i => (P i).locations (v i))
    (fun i => (P i).anchor _ (ok i)) j adj loc (h.readAnchor hc ok) hj

theorem projectBag (h : EffectivePatch x L P f) (hc : Can x (fun i => setCode (C i)))
    (ok : ∀ i, Flap (G i) (U i) (C i)) (hs : Can x (fun i => setCode (S i)))
    (ht : Can x (fun i => setCode (T i))) (hj : Can x (fun i => f i (j i))) :
    Can x (fun i => setCode ((P i).projectBag (ok i) (S i) (T i) (j i))) := by
  have hn := Can.order G h.graph
  apply hn.collect
  have v := Can.varV x n
  have m := ((h.named.bag hj).liftV n).memSet v
  have b := (ht.liftV n).memSet v
  have c := ((hn.inter hs ht).liftV n).memSet v
  have r := (h.pull Sigma.fst (Can.liftV (Can.refl x) n)).route
    (hc.liftV n) (fun u => ok u.1) v (hj.liftV n)
  exact ((m.and b).or (c.and r)).congr (fun _ => (Patch.mem_projectBag _ _).symm)

end EffectivePatch
end Planar.Stack
end

-- Planar.MachineProduces
section
/-!
# Relational specifications for polynomial routines

A routine may return any witness satisfying a postcondition. The same
routine must work uniformly on all inputs. This allows internal choices,
such as obtaining a minimum separator or selecting a successful table row,
to be hidden behind the specification.
-/

namespace Planar.Stack
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {A : X → Type}
    {f : ∀ i, A i → Word} {p q : ∀ i, A i → Prop}

def Produces (x : X → Word) {A : X → Type} (f : ∀ i, A i → Word)
    (p : ∀ i, A i → Prop) : Prop :=
  ∃ a : ∀ i, A i, Can x (fun i => f i (a i)) ∧ ∀ i, p i (a i)

namespace Produces

theorem mono (h : Produces x f p) (e : ∀ i a, p i a → q i a) : Produces x f q := by
  obtain ⟨a,ha,ok⟩ := h
  exact ⟨a,ha,fun i => e i _ (ok i)⟩

theorem pull (h : Produces x f p) (arg : Y → X) (hx : Can y (fun i => x (arg i))) :
    Produces y (fun i => f (arg i)) (fun i => p (arg i)) := by
  obtain ⟨a,ha,ok⟩ := h
  exact ⟨fun i => a (arg i),hx.trans (ha.reindex arg),fun i => ok (arg i)⟩

theorem branch {test : X → Prop} (ht : Decides x test)
    (yes : Produces (fun u : {i // test i} => x u) (fun u => f u) (fun u => p u))
    (no : Produces (fun u : {i // ¬test i} => x u) (fun u => f u) (fun u => p u)) :
    Produces x f p := by
  obtain ⟨a,ha,pa⟩ := yes
  obtain ⟨b,hb,pb⟩ := no
  let c := fun i => if h : test i then a ⟨i,h⟩ else b ⟨i,h⟩
  refine ⟨c,Can.guard ht ?_ ?_,?_⟩
  · exact ha.congr (fun i => by simp [c,i.property])
  · exact hb.congr (fun i => by simp [c,i.property])
  · intro i
    unfold c
    split
    next h => exact pa ⟨i,h⟩
    next h => exact pb ⟨i,h⟩

open Planar.Stack.Bound in
theorem descend (f : ∀ i, A i → Word) (k : X → ℕ)
    (rank : ∀ i, A i → ℕ) (start : ∀ i, A i)
    (hk : Can x (fun i => unary (k i))) (hs : Can x (fun i => f i (start i)))
    (init : ∀ i, rank i (start i) ≤ k i)
    (space : ∃ p : Bound, ∀ i a, (f i a).length ≤ p (x i).length)
    (step : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (a : ∀ j, A (arg j)),
      Can y (fun j => x (arg j)) → Can y (fun j => f (arg j) (a j)) →
      Produces y (fun j => f (arg j))
        (fun j b => rank (arg j) b ≤ rank (arg j) (a j) - 1)) :
    Produces x f (fun i a => rank i a = 0) := by
  let source := fun u : Σ i, A i => pair (x u.1) (f u.1 u.2)
  have hc := Can.refl source
  unfold source at hc
  obtain ⟨b,hb,hb'⟩ := step Sigma.fst Sigma.snd hc.fst hc.snd
  let next := fun i (a : A i) => b ⟨i,a⟩
  let run := fun i t => (next i)^[t] (start i)
  have adv (i : X) (t : ℕ) : run i (t+1) = b ⟨i,run i t⟩ :=
    Function.iterate_succ_apply' _ _ _
  have bound (i : X) (t : ℕ) : rank i (run i t) ≤ k i - t := by
    induction t with
    | zero => exact init i
    | succ t ih =>
      rw [adv]
      exact (hb' ⟨i,run i t⟩).trans (Nat.sub_le_sub_right ih 1 |>.trans
        (le_of_eq (Nat.sub_sub _ _ _)))
  let s := fun i t => pair (x i) (f i (run i t))
  have final : Can x (fun i => s i (k i)) := by
    refine Can.repeatN k s hk ((Can.refl x).pair hs) ?_ ?_
    · apply ((hc.fst.pair hb).reindex (fun u : Tick k =>
        (⟨u.arg,run u.arg u.time⟩ : Σ i, A i))).congr
      intro u
      simp only [s,adv]
    · obtain ⟨p,hp⟩ := space
      refine ⟨2 * size + p + 1,?_⟩
      intro i t _
      simp only [s,length_pair,eval_add,eval_num,eval_mul,eval_size]
      exact Nat.succ_le_succ (Nat.add_le_add_left (hp i _) _)
  unfold s at final
  exact ⟨fun i => run i (k i),final.snd,fun i =>
    Nat.eq_zero_of_le_zero ((bound i _).trans (le_of_eq (Nat.sub_self _)))⟩

end Produces
end Planar.Stack
end

-- Planar.MachineUniform
section
/-!
# Uniform families of unary and binary polynomial operations

Arguments may range over types too large to enumerate. A call receives
the actual argument words together with the original input. Running a
witness constructor on this entire indexed family yields a function
available for later calls, with a fixed and uniform choice of witnesses.
-/

namespace Planar.Stack
variable {X Y : Type} {x : X → Word} {y : Y → Word} {A B C : X → Type}
    {a : ∀ i, A i → Word} {b : ∀ i, B i → Word} {c : ∀ i, C i → Word}

def Uniform (x : X → Word) (a : ∀ i, A i → Word) (f : ∀ i, A i → Word) :=
  Can (fun u : Σ i, A i => pair (x u.1) (a u.1 u.2)) (fun u => f u.1 u.2)

namespace Uniform
variable {f : ∀ i, A i → Word}

theorem call (h : Uniform x a f) (arg : Y → X) (v : ∀ j, A (arg j))
    (hx : Can y (fun j => x (arg j))) (hv : Can y (fun j => a (arg j) (v j))) :
    Can y (fun j => f (arg j) (v j)) :=
  (hx.pair hv).trans (Can.reindex h (fun j => ⟨arg j,v j⟩))

theorem pull (h : Uniform x a f) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Uniform y (fun j => a (arg j)) (fun j => f (arg j)) := by
  have he := Can.refl (fun u : Σ j, A (arg j) => pair (y u.1) (a (arg u.1) u.2))
  exact h.call (fun u => arg u.1) Sigma.snd (he.fst.trans (hx.reindex Sigma.fst)) he.snd

theorem build (a : ∀ i, A i → Word) (c : ∀ i, C i → Word)
    (p : ∀ i, A i → C i → Prop)
    (body : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (v : ∀ j, A (arg j)),
      Can y (fun j => x (arg j)) → Can y (fun j => a (arg j) (v j)) →
      Produces y (fun j => c (arg j)) (fun j => p (arg j) (v j))) :
    ∃ f : ∀ i, A i → C i, Uniform x a (fun i u => c i (f i u)) ∧ ∀ i u, p i u (f i u) := by
  have h := Can.refl (fun u : Σ i, A i => pair (x u.1) (a u.1 u.2))
  obtain ⟨f,hf,ok⟩ := body Sigma.fst Sigma.snd h.fst h.snd
  exact ⟨fun i u => f ⟨i,u⟩,hf,fun i u => ok ⟨i,u⟩⟩

end Uniform

def Uniform₂ (x : X → Word) (a : ∀ i, A i → Word) (b : ∀ i, B i → Word)
    (f : ∀ i, A i → B i → Word) :=
  Uniform x (fun i => prodCode (a i) (b i)) (fun i z => f i z.1 z.2)

namespace Uniform₂
variable {f : ∀ i, A i → B i → Word}

theorem call (h : Uniform₂ x a b f) (arg : Y → X)
    (v : ∀ j, A (arg j)) (w : ∀ j, B (arg j))
    (hx : Can y (fun j => x (arg j))) (hv : Can y (fun j => a (arg j) (v j)))
    (hw : Can y (fun j => b (arg j) (w j))) :
    Can y (fun j => f (arg j) (v j) (w j)) :=
  Uniform.call h arg (fun j => (v j,w j)) hx (hv.pair hw)

theorem pull (h : Uniform₂ x a b f) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Uniform₂ y (fun j => a (arg j)) (fun j => b (arg j)) (fun j => f (arg j)) :=
  Uniform.pull h arg hx

theorem build (a : ∀ i, A i → Word) (b : ∀ i, B i → Word) (c : ∀ i, C i → Word)
    (p : ∀ i, A i → B i → C i → Prop)
    (body : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
      (v : ∀ j, A (arg j)) (w : ∀ j, B (arg j)),
      Can y (fun j => x (arg j)) → Can y (fun j => a (arg j) (v j)) →
      Can y (fun j => b (arg j) (w j)) →
      Produces y (fun j => c (arg j)) (fun j => p (arg j) (v j) (w j))) :
    ∃ f : ∀ i, A i → B i → C i,
      Uniform₂ x a b (fun i u v => c i (f i u v)) ∧ ∀ i u v, p i u v (f i u v) := by
  have h := Uniform.build (x := x) (fun i => prodCode (a i) (b i)) c
    (fun i z => p i z.1 z.2)
  have he : ∃ f : ∀ i, A i × B i → C i,
      Uniform x (fun i => prodCode (a i) (b i)) (fun i z => c i (f i z)) ∧
        ∀ i z, p i z.1 z.2 (f i z) := by
    apply h
    intro Y y arg v hx hv
    unfold prodCode at hv
    exact body arg (fun j => (v j).1) (fun j => (v j).2) hx hv.fst hv.snd
  obtain ⟨f,hf,ok⟩ := he
  exact ⟨fun i u v => f i (u,v),hf,fun i u v => ok i (u,v)⟩

end Uniform₂
end Planar.Stack
end

-- Planar.MachinePriceFamily
section
/-!
# Uniform interval optimizers

These routines retain the interval endpoints as arguments. The choice
of a minimum is fixed even when the same interval occurs many times.
-/

namespace Planar.Stack.Cut.Hyper
variable {X : Type} {x : X → Word} {V : X → Type} (d : Domain x V)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {ds : ∀ i, Demand.Charges (V i)} {es : ∀ i, Demand.Edges (V i)}
    {l : ∀ i, List (V i)} {s : X → Bool}

theorem rawFamily (hd : Can x (fun i => pack (demandCode d i) (ds i))) :
    ∃ f : ∀ i, Finset (V i) → Finset (V i) → Finset (V i),
      Uniform₂ x d.subsetCode d.subsetCode (fun i L U => d.subsetCode i (f i L U)) ∧
      ∀ i L U, L ⊆ U → (Sweep.raw (ds i)).MinOn L U (f i L U) := by
  apply Uniform₂.build (p := fun i L U S => L ⊆ U → (Sweep.raw (ds i)).MinOn L U S)
  intro Y y arg L U hx hl hu
  exact rawMinimum (d.pull arg hx) (L := L) (U := U) (ds := fun j => ds (arg j))
    hl hu (hx.trans (hd.reindex arg))

theorem refinedFamily (p : ∀ i, Finset (V i) → Prop)
    (hd : Can x (fun i => pack (demandCode d i) (ds i)))
    (he : Can x (fun i => pack (edgeCode d i) (es i))) :
    ∃ f : ∀ i, Finset (V i) → Finset (V i) → Finset (V i),
      Uniform₂ x d.subsetCode d.subsetCode (fun i L U => d.subsetCode i (f i L U)) ∧
      ∀ i L U, L ⊆ U → (Demand.refined (ds i) (es i) (p i)).MinOn L U (f i L U) := by
  apply Uniform₂.build (p := fun i L U S =>
    L ⊆ U → (Demand.refined (ds i) (es i) (p i)).MinOn L U S)
  intro Y y arg L U hx hl hu
  exact refinedMinimum (d.pull arg hx) (L := L) (U := U) (ds := fun j => ds (arg j))
    (es := fun j => es (arg j)) (fun j => p (arg j)) hl hu
    (hx.trans (hd.reindex arg)) (hx.trans (he.reindex arg))

theorem signedFamily (p : ∀ i, Finset (V i) → Prop)
    (hd : Can x (fun i => pack (demandCode d i) (ds i)))
    (he : Can x (fun i => pack (edgeCode d i) (es i)))
    (hv : Can x (fun i => pack (d.code i) (l i))) (hs : Can x (fun i => [s i])) :
    ∃ f : ∀ i, Finset (V i) → Finset (V i) → Finset (V i),
      Uniform₂ x d.subsetCode d.subsetCode (fun i L U => d.subsetCode i (f i L U)) ∧
      ∀ i L U, L ⊆ U → (Demand.make (ds i) (es i) (p i) (l i) (s i)).MinOn L U (f i L U) := by
  apply Uniform₂.build (p := fun i L U S =>
    L ⊆ U → (Demand.make (ds i) (es i) (p i) (l i) (s i)).MinOn L U S)
  intro Y y arg L U hx hl hu
  exact signedMinimum (d.pull arg hx) (L := L) (U := U) (ds := fun j => ds (arg j))
    (es := fun j => es (arg j)) (l := fun j => l (arg j)) (s := fun j => s (arg j))
    (fun j => p (arg j)) hl hu (hx.trans (hd.reindex arg)) (hx.trans (he.reindex arg))
    (hx.trans (hv.reindex arg)) (hx.trans (hs.reindex arg))

end Planar.Stack.Cut.Hyper
end

-- Planar.TreePair
section
/-!
# Removing one non-touching pair of flaps

Join the two projected trees at bags covering the separator. Each connected
component still outside the small bags belongs to one of the old flaps on
the corresponding side of the separation, with its anchor preserved.
-/

open SimpleGraph

namespace Planar.Tree

variable {V : Type*} {G : SimpleGraph V} {U W A B F X Y : Finset V} {K : ℕ}

/-- A property propagating across every edge of a connected set holds
everywhere once it holds at one vertex. -/
lemma connected_propagate {S : Set V} (hc : (G.induce S).Connected) (p : V → Prop)
    (step : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → p a → p b)
    {x : V} (hx : x ∈ S) (hp : p x) : ∀ y ∈ S, p y := by
  intro y hy
  obtain ⟨q⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  have aux {a b : S} (w : (G.induce S).Walk a b) (ha : p a.val) : p b.val := by
    induction w with
    | nil => exact ha
    | @cons a b c hab w ih =>
      exact ih (step _ a.property _ b.property (induce_adj.mp hab) ha)
  exact aux q hp

variable [DecidableEq V]

lemma projected_inter : projectedSet U X Y ∩ projectedSet W Y X ⊆ X ∩ Y := by
  intro v hv
  obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hv
  exact Finset.mem_inter.mpr ⟨projectedSet_subset hr, projectedSet_subset hl⟩

variable [Fintype V]

lemma Separation.projected (h : Separation G X Y) (U W : Finset V) :
    Separated G (projectedSet U X Y) (projectedSet W Y X) := by
  intro x hx hx' y hy hy' hxy
  have hxY := projectedSet_subset hx
  have hyX := projectedSet_subset hy
  exact h.sep _ hyX (fun hyY => hy' (mem_projectedSet.mpr (.inr ⟨hyX, hyY⟩)))
    _ hxY (fun hxX => hx' (mem_projectedSet.mpr (.inr ⟨hxY, hxX⟩))) hxy.symm

lemma Separation.avoid_right (h : Separation G X Y) (hc : (G.induce (F : Set V)).Connected)
    (hd : Disjoint F (X ∩ Y)) {x : V} (hx : x ∈ F) (hxX : x ∈ X) :
    Disjoint F Y := by
  have aux : ∀ z ∈ F, z ∈ X → z ∉ Y := fun z hz hu hv =>
    Finset.disjoint_left.mp hd hz (Finset.mem_inter.mpr ⟨hu, hv⟩)
  have step : ∀ a ∈ (F : Set V), ∀ b ∈ (F : Set V), G.Adj a b → a ∈ X → b ∈ X := by
    intro a ha b _ hab haX
    by_contra hbX
    exact h.sep a haX (aux a ha haX) b ((h.mem b).resolve_left hbX) hbX hab
  have hsub := connected_propagate hc (fun z => z ∈ X) step hx hxX
  exact Finset.disjoint_left.mpr fun z hz => aux z hz (hsub z hz)

/-- A connected set disjoint from the separator is strictly on one side. -/
lemma Separation.connected_side (h : Separation G X Y)
    (hc : (G.induce (F : Set V)).Connected) (hd : Disjoint F (X ∩ Y)) :
    Disjoint F X ∨ Disjoint F Y := by
  obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
  rcases h.mem x with hX | hY
  · exact .inr (h.avoid_right hc hd hx hX)
  · rw [Finset.inter_comm] at hd
    exact .inl (h.symm.avoid_right hc hd hx hY)

variable [DecidableRel G.Adj]

/-- Locate a surviving flap on the right, and locate its boundary in
the projected set of the first tree. -/
lemma Divides.inherit_right (h : Divides G A B X Y)
    (hf : Flap G (projectedSet U X Y ∪ projectedSet W Y X) F) (hd : Disjoint F X) :
    ∃ C, Flap G U C ∧ C ≠ A ∧ F ⊆ C ∧ external G F ⊆ projectedSet U X Y := by
  have hs : F ⊆ Y := fun v hv =>
    (h.mem v).resolve_left (Finset.disjoint_left.mp hd hv)
  have hsub : F ⊆ Finset.univ \ U := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu =>
      Flap.outside hf hv (Finset.mem_union_left _ (mem_projectedSet.mpr (.inl ⟨hu, hs hv⟩)))⟩
  obtain ⟨x, hx⟩ := hf.nonempty
  obtain ⟨C, hC, hxC⟩ := exists_flap G (Finset.mem_sdiff.mp (hsub hx)).2
  have hne : C ≠ A := fun heq =>
    Finset.disjoint_left.mp h.left (heq ▸ hxC) (hs hx)
  refine ⟨C, hC, hne, hC.contains hsub hf.connected hx hxC, ?_⟩
  intro v hv
  rcases Finset.mem_union.mp (Flap.boundary hf hv) with hm | hm
  · exact hm
  · have hvX := projectedSet_subset hm
    obtain ⟨_, w, hw, hwv⟩ := mem_external.mp hv
    have hvY : v ∈ Y := by
      by_contra hn
      exact h.sep v hvX hn w (hs hw) (Finset.disjoint_left.mp hd hw) hwv.symm
    exact mem_projectedSet.mpr (.inr ⟨hvX, hvY⟩)

lemma Divides.inherit (h : Divides G A B X Y)
    (hf : Flap G (projectedSet U X Y ∪ projectedSet W Y X) F) :
    (∃ C, Flap G U C ∧ C ≠ A ∧ F ⊆ C ∧ external G F ⊆ projectedSet U X Y) ∨
    (∃ C, Flap G W C ∧ C ≠ B ∧ F ⊆ C ∧ external G F ⊆ projectedSet W Y X) := by
  have hd : Disjoint F (X ∩ Y) := by
    refine Finset.disjoint_left.mpr fun v hv hxy => Flap.outside hf hv ?_
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hxy)
  rcases h.connected_side hf.connected hd with hx | hy
  · exact .inl (h.inherit_right hf hx)
  · rw [Finset.union_comm] at hf
    exact .inr (h.symm.inherit_right hf hy)

namespace Patch

variable (P : Patch G K U) (Q : Patch G K W) (ha : Flap G U A) (hb : Flap G W B)

/-- Pair the two flaps using a chosen minimum cut. -/
noncomputable def pair (P : Patch G K U) (Q : Patch G K W)
    (ha : Flap G U A) (hb : Flap G W B) (h : MinimumCut G A B X Y) :
    Patch G K (projectedSet U X Y ∪ projectedSet W Y X) := by
  have hl := projected_inter (U := U) (W := W) (X := X) (Y := Y)
  have hr : projectedSet U X Y ∩ projectedSet W Y X ⊆ Y ∩ X := by
    rw [Finset.inter_comm Y X]
    exact hl
  let D := (P.project ha X Y).glue (Q.project hb Y X) (P.anchor A ha) (Q.anchor B hb)
    (h.projected U W) (hl.trans (P.projectBag_root ha X Y))
    (hr.trans (Q.projectBag_root hb Y X))
  refine ofAnchors D ?_ ?_
  · rintro (i | j)
    · exact (P.projectBag_card ha h i).trans (P.small i)
    · exact (Q.projectBag_card hb h.symm j).trans (Q.small j)
  · intro F hf
    rcases h.inherit hf with ⟨C, hC, _, hc, hn⟩ | ⟨C, hC, _, hc, hn⟩
    · exact ⟨Sum.inl (P.anchor C hC), P.project_covers_boundary ha hC hc hn⟩
    · exact ⟨Sum.inr (Q.anchor C hC), Q.project_covers_boundary hb hC hc hn⟩

include P Q ha hb in
/-- Removing one pair. This conclusion tracks the source of every remaining
flap, even if an old flap splits into several components. -/
theorem remove_pair (h : Apart G A B) :
    ∃ R, Nonempty (Patch G K R) ∧ ∀ F, Flap G R F →
      (∃ C, Flap G U C ∧ C ≠ A ∧ F ⊆ C) ∨ (∃ C, Flap G W C ∧ C ≠ B ∧ F ⊆ C) := by
  obtain ⟨X, Y, hc⟩ := h.exists_minimumCut
  refine ⟨_, ⟨P.pair Q ha hb hc⟩, fun _ hf => ?_⟩
  rcases hc.inherit hf with ⟨C, hC, hne, hsub, _⟩ | ⟨C, hC, hne, hsub, _⟩
  · exact .inl ⟨C, hC, hne, hsub⟩
  · exact .inr ⟨C, hC, hne, hsub⟩

end Patch

end Planar.Tree
end

-- Planar.TreeFlaps
section
/-!
# Eliminating two families of flaps

After pairing one flap from each side, any remaining flap is contained
in a non-selected source flap. Induction uses the set of vertices still
available to problematic flaps. This measure decreases even if one old
component splits into several new components.
-/

open SimpleGraph

namespace Planar.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U W A E : Finset V} {K : ℕ} {ok : Finset V → Prop}

/-- Every unresolved component of some partial decomposition satisfies `ok`. -/
def Solution (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (ok : Finset V → Prop) :
    Prop :=
  ∃ U, Nonempty (Patch G K U) ∧ ∀ F, Flap G U F → ok F

lemma Solution.mono {ok' : Finset V → Prop} (h : Solution G K ok)
    (himp : ∀ F, ok F → ok' F) : Solution G K ok' := by
  obtain ⟨U, hU, hF⟩ := h
  exact ⟨U, hU, fun F hf => himp _ (hF F hf)⟩

lemma Solution.of_small (h : Small G K) (ok : Finset V → Prop) : Solution G K ok := by
  obtain ⟨D, hk⟩ := h
  refine ⟨Finset.univ, ⟨Patch.ofDecomposition D hk⟩, fun F hf => ?_⟩
  obtain ⟨v, hv⟩ := hf.nonempty
  exact False.elim (Flap.outside hf hv (Finset.mem_univ _))

lemma Solution.complete (h : Solution G K ok)
    (hbad : ∀ F, F.Nonempty → ¬ok F) : Small G K := by
  obtain ⟨U, ⟨P⟩, hF⟩ := h
  have hu : U = Finset.univ := by
    refine Finset.eq_univ_of_forall fun v => ?_
    by_contra hn
    obtain ⟨C, hc, _⟩ := exists_flap G hn
    exact hbad C hc.nonempty (hF C hc)
  subst U
  exact P.complete

lemma solution_false_iff : Solution G K (fun _ => False) ↔ Small G K :=
  ⟨fun h => h.complete (fun _ _ => id), fun h => Solution.of_small h _⟩

namespace Patch

/-- Pair the fixed flap `A` repeatedly with the second tree's remaining
unacceptable flaps. There are at most `|E|` recursive steps. -/
lemma eliminate_one (P : Patch G K U) (ha : Flap G U A)
    (hered : ∀ ⦃F C⦄, F ⊆ C → ok C → ok F)
    (hp : ∀ C, Flap G U C → C ≠ A → ok C)
    (Q : Patch G K W)
    (hq : ∀ B, Flap G W B → ¬ok B → B ⊆ E ∧ Apart G A B) :
    Solution G K ok := by
  classical
  induction E using Finset.strongInductionOn generalizing W with
  | _ E ih =>
    by_cases hdone : ∀ B, Flap G W B → ok B
    · exact ⟨W, ⟨Q⟩, hdone⟩
    push Not at hdone
    obtain ⟨B, hb, hbad⟩ := hdone
    obtain ⟨hbe, hab⟩ := hq B hb hbad
    obtain ⟨R, ⟨P'⟩, hr⟩ := P.remove_pair Q ha hb hab
    refine ih (E \ B) (Finset.sdiff_ssubset hbe hb.nonempty) P' ?_
    intro F hf hn
    rcases hr F hf with ⟨C, hc, hne, hsub⟩ | ⟨C, hc, hne, hsub⟩
    · exact False.elim (hn (hered hsub (hp C hc hne)))
    · obtain ⟨hce, hap⟩ := hq C hc (fun h => hn (hered hsub h))
      have hd := hc.disjoint_of_ne hb hne
      exact ⟨fun _ hv => Finset.mem_sdiff.mpr
        ⟨hce (hsub hv), Finset.disjoint_left.mp hd (hsub hv)⟩,
        hap.mono (Finset.Subset.refl _) hsub⟩

/-- With the second input fixed, remove all unacceptable first-side flaps.
The outer and inner measures are each bounded by the number of vertices. -/
lemma eliminate_aux (P : Patch G K U) (Q : Patch G K W)
    (hered : ∀ ⦃F C⦄, F ⊆ C → ok C → ok F)
    (hp : ∀ A, Flap G U A → ¬ok A → A ⊆ E)
    (hsep : ∀ A, Flap G U A → ¬ok A → ∀ B, Flap G W B → ¬ok B → Apart G A B) :
    Solution G K ok := by
  classical
  induction E using Finset.strongInductionOn generalizing U with
  | _ E ih =>
    by_cases hdone : ∀ A, Flap G U A → ok A
    · exact ⟨U, ⟨P⟩, hdone⟩
    push Not at hdone
    obtain ⟨A, ha, hbad⟩ := hdone
    let temp := fun F => ok F ∨ ∃ C, Flap G U C ∧ C ≠ A ∧ F ⊆ C
    have ht : ∀ ⦃F C⦄, F ⊆ C → temp C → temp F := by
      rintro F C hf (hc | ⟨D, hd, hn, hcd⟩)
      · exact .inl (hered hf hc)
      · exact .inr ⟨D, hd, hn, hf.trans hcd⟩
    have ht' : ∀ C, Flap G U C → C ≠ A → temp C :=
      fun C hc hn => .inr ⟨C, hc, hn, Finset.Subset.refl _⟩
    have hq : ∀ B, Flap G W B → ¬temp B → B ⊆ Finset.univ ∧ Apart G A B :=
      fun B hb hn => ⟨Finset.subset_univ _, hsep A ha hbad B hb (fun h => hn (.inl h))⟩
    obtain ⟨R, ⟨P'⟩, hr⟩ := P.eliminate_one ha ht ht' Q hq
    have hsource : ∀ F, Flap G R F → ¬ok F →
        ∃ C, Flap G U C ∧ C ≠ A ∧ F ⊆ C ∧ ¬ok C := by
      intro F hf hn
      obtain ⟨C, hc, hne, hsub⟩ := (hr F hf).resolve_left hn
      exact ⟨C, hc, hne, hsub, fun h => hn (hered hsub h)⟩
    refine ih (E \ A) (Finset.sdiff_ssubset (hp A ha hbad) ha.nonempty) P' ?_ ?_
    · intro F hf hn
      obtain ⟨C, hc, hne, hsub, hnc⟩ := hsource F hf hn
      have hd := hc.disjoint_of_ne ha hne
      exact fun _ hv => Finset.mem_sdiff.mpr
        ⟨hp C hc hnc (hsub hv), Finset.disjoint_left.mp hd (hsub hv)⟩
    · intro F hf hn B hb hnb
      obtain ⟨C, hc, _, hsub, hnc⟩ := hsource F hf hn
      exact (hsep C hc hnc B hb hnb).mono hsub (Finset.Subset.refl _)

theorem eliminate (P : Patch G K U) (Q : Patch G K W)
    (hered : ∀ ⦃F C⦄, F ⊆ C → ok C → ok F)
    (hsep : ∀ A, Flap G U A → ¬ok A → ∀ B, Flap G W B → ¬ok B → Apart G A B) :
    Solution G K ok :=
  P.eliminate_aux Q hered (fun _ _ _ => Finset.subset_univ _) hsep

/-- The two-family removal lemma. For each surviving flap this records an
unspecified source flap of one of the inputs that contains it. -/
theorem remove_flaps (P : Patch G K U) (Q : Patch G K W)
    (p q : Finset V → Prop)
    (hsep : ∀ A, Flap G U A → p A → ∀ B, Flap G W B → q B → Apart G A B) :
    Solution G K (fun F =>
      (∃ C, Flap G U C ∧ ¬p C ∧ F ⊆ C) ∨ (∃ C, Flap G W C ∧ ¬q C ∧ F ⊆ C)) := by
  refine P.eliminate Q ?_ ?_
  · rintro F C hf (⟨D, hd, hn, hcd⟩ | ⟨D, hd, hn, hcd⟩)
    · exact .inl ⟨D, hd, hn, hf.trans hcd⟩
    · exact .inr ⟨D, hd, hn, hf.trans hcd⟩
  · intro A ha hn B hb hm
    have hp : p A := by
      by_contra h
      exact hn (.inl ⟨A, ha, h, Finset.Subset.refl _⟩)
    have hq : q B := by
      by_contra h
      exact hm (.inr ⟨B, hb, h, Finset.Subset.refl _⟩)
    exact hsep A ha hp B hb hq

end Patch

/-- A useful formulation for certificates. Each solution has an allowed
exception, and the two exceptions cannot touch. -/
theorem Solution.combine {p q : Finset V → Prop}
    (hp : Solution G K (fun F => ok F ∨ p F)) (hq : Solution G K (fun F => ok F ∨ q F))
    (hered : ∀ ⦃F C⦄, F ⊆ C → ok C → ok F)
    (hsep : ∀ A B, A.Nonempty → B.Nonempty → p A → q B → Apart G A B) :
    Solution G K ok := by
  obtain ⟨U, ⟨P⟩, hP⟩ := hp
  obtain ⟨W, ⟨Q⟩, hQ⟩ := hq
  exact P.eliminate Q hered (fun A ha hn B hb hm =>
    hsep A B ha.nonempty hb.nonempty ((hP A ha).resolve_left hn)
      ((hQ B hb).resolve_left hm))

end Planar.Tree
end

-- Planar.TreeHelly
section
/-!
# Helly property for occurrence subtrees

Pairwise intersecting connected sets in a tree have a common node.
Two consequences are the bag containing any clique and the bag hitting
every member of a bramble.
-/

open SimpleGraph

namespace Planar.Tree

section Subtrees

variable {ι J : Type*} {T : SimpleGraph ι} {A B C : Set ι}

lemma connected_inter (ht : T.IsTree) (ha : (T.induce A).Connected)
    (hb : (T.induce B).Connected) (hne : (A ∩ B).Nonempty) :
    (T.induce (A ∩ B)).Connected := by
  classical
  rw [induce_connected_iff_walks]
  refine ⟨hne, fun x hx y hy => ?_⟩
  obtain ⟨p, hp⟩ := (induce_connected_iff_walks.mp ha).2 x hx.1 y hy.1
  obtain ⟨q, hq⟩ := (induce_connected_iff_walks.mp hb).2 x hx.2 y hy.2
  have heq := (ht.isAcyclic.subsingleton_path x y).elim p.toPath q.toPath
  refine ⟨p.toPath.val, fun z hz => ⟨hp z (p.support_toPath_subset_support hz), ?_⟩⟩
  rw [heq] at hz
  exact hq z (q.support_toPath_subset_support hz)

lemma inter_three (ht : T.IsTree) (ha : (T.induce A).Connected)
    (hb : (T.induce B).Connected) (hc : (T.induce C).Connected)
    (hab : (A ∩ B).Nonempty) (hac : (A ∩ C).Nonempty) (hbc : (B ∩ C).Nonempty) :
    (A ∩ B ∩ C).Nonempty := by
  obtain ⟨x, hxb, hxc⟩ := hbc
  obtain ⟨t, hta, hgate⟩ := ht.exists_gate ha x
  obtain ⟨y, hya, hyb⟩ := hab
  obtain ⟨z, hza, hzc⟩ := hac
  obtain ⟨p, hp⟩ := (induce_connected_iff_walks.mp hb).2 x hxb y hyb
  obtain ⟨q, hq⟩ := (induce_connected_iff_walks.mp hc).2 x hxc z hzc
  exact ⟨t, ⟨hta, hp _ (hgate _ hya p)⟩, hq _ (hgate _ hza q)⟩

/-- The finite Helly property of connected subtrees, including the empty
family since a tree has at least one node. -/
theorem subtree_helly [Finite J] (ht : T.IsTree) (f : J → Set ι)
    (hc : ∀ j, (T.induce (f j)).Connected)
    (hp : ∀ j k, (f j ∩ f k).Nonempty) : ∃ t, ∀ j, t ∈ f j := by
  classical
  let := Fintype.ofFinite J
  let common := fun S : Finset J => {t | ∀ j ∈ S, t ∈ f j}
  have aux (S : Finset J) :
      (T.induce (common S)).Connected ∧ ∀ j, (common S ∩ f j).Nonempty := by
    induction S using Finset.induction_on with
    | empty =>
      have heq : common ∅ = Set.univ := by ext; simp [common]
      rw [heq]
      refine ⟨(T.induceUnivIso).connected_iff.mpr ht.connected, fun j => ?_⟩
      rw [Set.univ_inter]
      exact (induce_connected_iff_walks.mp (hc j)).1
    | @insert j S _ ih =>
      have heq : common (insert j S) = common S ∩ f j := by
        ext t
        simp [common, and_comm]
      rw [heq]
      exact ⟨connected_inter ht ih.1 (hc j) (ih.2 j),
        fun k => inter_three ht ih.1 (hc j) (hc k) (ih.2 j) (ih.2 k) (hp j k)⟩
  obtain ⟨t, ht'⟩ := (induce_connected_iff_walks.mp (aux Finset.univ).1).1
  exact ⟨t, fun j => ht' j (Finset.mem_univ _)⟩

end Subtrees

variable {V : Type*} {G : SimpleGraph V} {U C : Finset V}

/-- A clique in a piece lies in a single bag. -/
lemma Piece.clique_bag (D : Piece G U) (hsub : C ⊆ U)
    (hc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    ∃ i, C ⊆ D.bag i := by
  let f := fun x : C => {i | x.val ∈ D.bag i}
  have hconn : ∀ x, (D.tree.induce (f x)).Connected :=
    fun x => D.connected x.val (hsub x.property)
  have hpair : ∀ x y, (f x ∩ f y).Nonempty := by
    intro x y
    by_cases h : x.val = y.val
    · have hxy : x = y := Subtype.ext h
      subst y
      obtain ⟨i, hi⟩ := D.vertex_mem _ (hsub x.property)
      exact ⟨i, hi, hi⟩
    · exact D.edge_mem _ (hsub x.property) _ (hsub y.property) (hc _ x.property _ y.property h)
  obtain ⟨i, hi⟩ := subtree_helly D.isTree f hconn hpair
  exact ⟨i, fun x hx => hi ⟨x, hx⟩⟩

/-- A family of connected vertex sets, every two of which intersect or
are joined by an edge. -/
structure Bramble (G : SimpleGraph V) where
  members : Set (Finset V)
  connected : ∀ C ∈ members, (G.induce (C : Set V)).Connected
  touches : ∀ A ∈ members, ∀ B ∈ members, ¬Apart G A B

def Bramble.Hits (b : Bramble G) (U : Finset V) : Prop :=
  ∀ C ∈ b.members, ∃ v ∈ C, v ∈ U

/-- Every tree decomposition has a bag meeting every member of a bramble. -/
theorem Bramble.hit_bag [Fintype V] (b : Bramble G) (D : G.TreeDecomposition) :
    ∃ i, b.Hits (D.bag i) := by
  let f := fun C : b.members => {i | ∃ v ∈ C.val, v ∈ D.bag i}
  have hconn : ∀ C, (D.tree.induce (f C)).Connected := fun C =>
    (Piece.ofDecomposition D).connected_meeting (Finset.subset_univ C.val)
      (b.connected C.val C.property)
  have hpair : ∀ A B, (f A ∩ f B).Nonempty := by
    intro A B
    by_contra hn
    apply b.touches A.val A.property B.val B.property
    constructor
    · refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨i, hi⟩ := D.vertex_mem x
      exact hn ⟨i, ⟨x, hx, hi⟩, x, hx', hi⟩
    · intro x hx y hy hxy
      obtain ⟨i, hi, hj⟩ := D.edge_mem hxy
      exact hn ⟨i, ⟨x, hx, hi⟩, y, hy, hj⟩
  obtain ⟨i, hi⟩ := subtree_helly D.isTree f hconn hpair
  exact ⟨i, fun C hc => hi ⟨C, hc⟩⟩

end Planar.Tree
end

-- Planar.TreeCandidate
section
/-!
# Candidate bags and bramble witnesses

If the whole graph has no small decomposition, take a maximal hereditary
collection of allowed flaps for which there is still no solution. The
remaining connected sets form a bramble by the two-family removal lemma.
It gives a common obstruction to all partial decompositions, so testing
the bags of any one supplied tree decomposition suffices.
-/

open SimpleGraph

namespace Planar.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U W X Y : Finset V} {K : ℕ}

/-- Every unresolved flap misses the candidate vertices. -/
def Candidate (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (W : Finset V) : Prop :=
  Solution G K (fun F => Disjoint F W)

lemma candidate_iff_covered :
    Candidate G K W ↔ ∃ U, Nonempty (Patch G K U) ∧ W ⊆ U := by
  constructor
  · rintro ⟨U, hU, hF⟩
    refine ⟨U, hU, fun x hx => ?_⟩
    by_contra hn
    obtain ⟨F, hf, hxF⟩ := exists_flap G hn
    exact Finset.disjoint_left.mp (hF F hf) hxF hx
  · rintro ⟨U, hU, hs⟩
    exact ⟨U, hU, fun _ hf => Finset.disjoint_left.mpr
      fun _ hx hx' => Flap.outside hf hx (hs hx')⟩

lemma Candidate.mono (h : Candidate G K W) (hs : U ⊆ W) : Candidate G K U :=
  Solution.mono h (fun _ hd => hd.mono_right hs)

lemma Candidate.of_card_le (h : W.card ≤ K) : Candidate G K W :=
  candidate_iff_covered.mpr ⟨W, ⟨Patch.star G h⟩, Finset.Subset.refl _⟩

lemma Candidate.of_small (h : Small G K) (W : Finset V) : Candidate G K W :=
  Solution.of_small h _

/-- The two smaller candidates keep the vertices of `W` on their side
and add the entire separating set. -/
lemma Candidate.split (h : Separation G X Y)
    (hl : Candidate G K (projectedSet W Y X))
    (hr : Candidate G K (projectedSet W X Y)) : Candidate G K W := by
  obtain ⟨U, ⟨P⟩, hp⟩ := hl
  obtain ⟨Z, ⟨Q⟩, hq⟩ := hr
  refine P.eliminate Q (fun _ _ hsub hd => hd.mono_left hsub) ?_
  intro A ha hn B hb hm
  have hdA : Disjoint A (X ∩ Y) := by
    rw [Finset.inter_comm]
    exact (hp A ha).mono_right Finset.subset_union_right
  have hdB : Disjoint B (X ∩ Y) := (hq B hb).mono_right Finset.subset_union_right
  have hAX : Disjoint A X := by
    rcases h.connected_side ha.connected hdA with hax | hay
    · exact hax
    · refine False.elim (hn (Finset.disjoint_left.mpr fun x hx hxw => ?_))
      have hxx := (h.mem x).resolve_right (Finset.disjoint_left.mp hay hx)
      exact Finset.disjoint_left.mp (hp A ha) hx (mem_projectedSet.mpr (.inl ⟨hxw, hxx⟩))
  have hBY : Disjoint B Y := by
    rcases h.connected_side hb.connected hdB with hbx | hby
    · refine False.elim (hm (Finset.disjoint_left.mpr fun y hy hyw => ?_))
      have hyy := (h.mem y).resolve_left (Finset.disjoint_left.mp hbx hy)
      exact Finset.disjoint_left.mp (hq B hb) hy (mem_projectedSet.mpr (.inl ⟨hyw, hyy⟩))
    · exact hby
  have hAY : A ⊆ Y := fun x hx => (h.mem x).resolve_left (Finset.disjoint_left.mp hAX hx)
  have hBX : B ⊆ X := fun y hy => (h.mem y).resolve_right (Finset.disjoint_left.mp hBY hy)
  exact ⟨hAX.mono_right hBX, fun _ hx _ hy =>
    h.sep.symm _ (hAY hx) (Finset.disjoint_left.mp hAX hx)
      _ (hBX hy) (Finset.disjoint_left.mp hBY hy)⟩

/-- A maximal hereditary family of flaps that still cannot be attained. -/
private theorem maximal_unsolved (h : ¬Small G K) :
    ∃ ok : Set (Finset V), (∀ ⦃F C⦄, F ⊆ C → C ∈ ok → F ∈ ok) ∧
      ¬Solution G K (· ∈ ok) ∧
      ∀ A ∉ ok, Solution G K (fun F => F ∈ ok ∨ F ⊆ A) := by
  classical
  let bad := {ok : Set (Finset V) |
    (∀ ⦃F C⦄, F ⊆ C → C ∈ ok → F ∈ ok) ∧ ¬Solution G K (· ∈ ok)}
  have hne : bad.Nonempty := by
    refine ⟨∅, ?_, ?_⟩
    · exact fun _ _ _ hc => False.elim hc
    · exact fun hs => h (solution_false_iff.mp hs)
  obtain ⟨ok, hok, hmax⟩ := (Set.toFinite bad).exists_maximal hne
  refine ⟨ok, hok.1, hok.2, fun A ha => ?_⟩
  by_contra hn
  let ext := {F | F ∈ ok ∨ F ⊆ A}
  have hext : ext ∈ bad := by
    refine ⟨?_, hn⟩
    rintro F C hf (hc | hc)
    · exact .inl (hok.1 hf hc)
    · exact .inr (hf.trans hc)
  have hle : ok ⊆ ext := fun _ h => .inl h
  exact ha (hmax hext hle (show A ∈ ext from .inr (Finset.Subset.refl _)))

/-- If the width threshold fails, a single bramble has a member outside
the covered vertices of every partial solution. -/
theorem exists_obstruction (h : ¬Small G K) :
    ∃ b : Bramble G, ∀ U, Patch G K U → ∃ A ∈ b.members, Flap G U A := by
  obtain ⟨ok, hered, hs, extend⟩ := maximal_unsolved h
  let bad := {A : Finset V | (G.induce (A : Set V)).Connected ∧ A ∉ ok}
  have ht : ∀ A ∈ bad, ∀ B ∈ bad, ¬Apart G A B := by
    intro A ha B hb hsep
    apply hs
    exact Solution.combine (extend A ha.2) (extend B hb.2) hered
      (fun _ _ _ _ hA hB => hsep.mono hA hB)
  refine ⟨⟨bad, fun _ ha => ha.1, ht⟩, fun U P => ?_⟩
  by_contra hn
  refine hs ⟨U, ⟨P⟩, fun F hf => ?_⟩
  by_contra hbad
  exact hn ⟨F, ⟨hf.connected, hbad⟩, hf⟩

lemma Candidate.misses_obstruction (h : Candidate G K W) {b : Bramble G}
    (hb : ∀ U, Patch G K U → ∃ A ∈ b.members, Flap G U A) : ¬b.Hits W := by
  obtain ⟨U, ⟨P⟩, hp⟩ := h
  obtain ⟨A, ha, hf⟩ := hb U P
  intro hhit
  obtain ⟨x, hx, hx'⟩ := hhit A ha
  exact Finset.disjoint_left.mp (hp A hf) hx hx'

/-- Sufficiency of the candidates furnished by a tree decomposition,
regardless of the widths of its own bags. -/
theorem small_iff_candidates (D : G.TreeDecomposition) :
    Small G K ↔ ∀ i, Candidate G K (D.bag i) := by
  constructor
  · exact fun h _ => Candidate.of_small h _
  · intro h
    by_contra hn
    obtain ⟨b, hb⟩ := exists_obstruction hn
    obtain ⟨i, hi⟩ := b.hit_bag D
    exact (h i).misses_obstruction hb hi

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The bramble duality criterion, phrased in bag capacities. -/
theorem small_iff_hit_bramble :
    Small G K ↔ ∀ b : Bramble G, ∃ W, W.card ≤ K ∧ b.Hits W := by
  classical
  constructor
  · rintro ⟨D, hk⟩ b
    obtain ⟨i, hi⟩ := b.hit_bag D
    exact ⟨D.bag i, hk i, hi⟩
  · intro h
    by_contra hn
    obtain ⟨b, hb⟩ := exists_obstruction hn
    obtain ⟨W, hW, hh⟩ := h b
    exact (Candidate.of_card_le hW).misses_obstruction hb hh

end Planar.Tree
end

-- Planar.TreeIncidence
section
/-!
# Sites, vertex stars and mask boundaries

The certificate argument uses two incidence properties. Every vertex
has a site, and neighboring graph vertices share a site. In the intended
application the sites are undirected edges. A final construction realizes
the assumptions on the edge type of the target.
-/

open SimpleGraph

namespace Planar.Tree

variable {V α : Type*} {G : SimpleGraph V}

structure Incidence (G : SimpleGraph V) (α : Type*) where
  star : V → Finset α
  nonempty : ∀ v, (star v).Nonempty
  joint : ∀ ⦃v w⦄, G.Adj v w → ∃ e, e ∈ star v ∧ e ∈ star w

namespace Incidence

variable [Fintype V] [DecidableEq α] (I : Incidence G α)
    {X Y : Finset α} {v : V}

/-- Vertices with every incident site in the mask. -/
def interior (X : Finset α) : Finset V :=
  Finset.univ.filter fun v => I.star v ⊆ X

/-- Vertices with incident sites on both sides. -/
def boundary (X : Finset α) : Finset V :=
  Finset.univ.filter fun v => Demand.Split (I.star v) X

/-- Vertices incident to at least one site of the mask. -/
def support (X : Finset α) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ I.star v, e ∈ X

@[simp] lemma mem_interior : v ∈ I.interior X ↔ I.star v ⊆ X := by simp [interior]

@[simp] lemma mem_boundary : v ∈ I.boundary X ↔ Demand.Split (I.star v) X := by
  simp [boundary]

@[simp] lemma mem_support : v ∈ I.support X ↔ ∃ e ∈ I.star v, e ∈ X := by simp [support]

lemma interior_mono (h : X ⊆ Y) : I.interior X ⊆ I.interior Y :=
  fun _ hv => I.mem_interior.mpr ((I.mem_interior.mp hv).trans h)

lemma support_mono (h : X ⊆ Y) : I.support X ⊆ I.support Y := by
  intro v hv
  obtain ⟨e, he, hx⟩ := I.mem_support.mp hv
  exact I.mem_support.mpr ⟨e, he, h hx⟩

@[simp] lemma interior_empty : I.interior ∅ = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
  obtain ⟨e, he⟩ := I.nonempty v
  exact Finset.notMem_empty e (I.mem_interior.mp hv he)

@[simp] lemma boundary_empty : I.boundary ∅ = ∅ := by simp [boundary, Demand.Split]

lemma interior_subset_support (X : Finset α) : I.interior X ⊆ I.support X := by
  intro v hv
  obtain ⟨e, he⟩ := I.nonempty v
  exact I.mem_support.mpr ⟨e, he, I.mem_interior.mp hv he⟩

lemma interior_of_support (hv : v ∈ I.support X) (hn : v ∉ I.boundary X) :
    v ∈ I.interior X := by
  apply I.mem_interior.mpr
  intro e he
  by_contra h
  exact hn (I.mem_boundary.mpr ⟨I.mem_support.mp hv, e, he, h⟩)

lemma apart (h : Disjoint X Y) : Apart G (I.interior X) (I.interior Y) := by
  constructor
  · refine Finset.disjoint_left.mpr fun v hx hy => ?_
    obtain ⟨e, he⟩ := I.nonempty v
    exact Finset.disjoint_left.mp h (I.mem_interior.mp hx he) (I.mem_interior.mp hy he)
  · intro v hv w hw hvw
    obtain ⟨e, he, he'⟩ := I.joint hvw
    exact Finset.disjoint_left.mp h (I.mem_interior.mp hv he) (I.mem_interior.mp hw he')

/-- Each incident site of a connected set off the boundary lies on the
same side of the mask. One site decides which side. -/
lemma interior_of_connected {F : Finset V} (hc : (G.induce (F : Set V)).Connected)
    (hd : Disjoint F (I.boundary X)) (hv : v ∈ F) {e : α} (he : e ∈ I.star v)
    (heX : e ∈ X) : F ⊆ I.interior X := by
  have localMem (w : V) (hw : w ∈ F) (h : w ∈ I.support X) : w ∈ I.interior X :=
    I.interior_of_support h (Finset.disjoint_left.mp hd hw)
  refine connected_propagate hc (fun w => w ∈ I.interior X) ?_ hv
    (localMem v hv (I.mem_support.mpr ⟨e, he, heX⟩))
  intro x _ y hy hxy hx
  obtain ⟨s, hs, hs'⟩ := I.joint hxy
  exact localMem y hy (I.mem_support.mpr ⟨s, hs', I.mem_interior.mp hx hs⟩)

variable [Fintype α]

@[simp] lemma boundary_compl (X : Finset α) : I.boundary Xᶜ = I.boundary X := by
  ext v
  simp [Demand.split_compl]

@[simp] lemma interior_univ : I.interior Finset.univ = Finset.univ := by ext; simp

lemma boundary_eq_inter [DecidableEq V] (X : Finset α) :
    I.boundary X = I.support X ∩ I.support Xᶜ := by
  ext v
  simp [Demand.Split]

omit [Fintype α] in
lemma support_eq_union [DecidableEq V] (X : Finset α) :
    I.support X = I.interior X ∪ I.boundary X := by
  ext v
  rw [Finset.mem_union]
  constructor
  · intro h
    by_cases hn : v ∈ I.boundary X
    · exact .inr hn
    · exact .inl (I.interior_of_support h hn)
  · exact fun h => h.elim (fun hi => I.interior_subset_support _ hi)
      (fun hb => I.mem_support.mpr (I.mem_boundary.mp hb).1)

omit [Fintype α] in
lemma interior_disjoint_boundary (X : Finset α) : Disjoint (I.interior X) (I.boundary X) := by
  refine Finset.disjoint_left.mpr fun v hx hy => ?_
  obtain ⟨e, he, he'⟩ := (I.mem_boundary.mp hy).2
  exact he' (I.mem_interior.mp hx he)

lemma separation [DecidableEq V] (X : Finset α) :
    Separation G (I.support X) (I.support Xᶜ) := by
  constructor
  · ext v
    obtain ⟨e, he⟩ := I.nonempty v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h : e ∈ X
    · exact .inl (I.mem_support.mpr ⟨e, he, h⟩)
    · exact .inr (I.mem_support.mpr ⟨e, he, Finset.mem_compl.mpr h⟩)
  · intro x _ hx y _ hy hxy
    obtain ⟨e, he, he'⟩ := I.joint hxy
    by_cases h : e ∈ X
    · exact hy (I.mem_support.mpr ⟨e, he', h⟩)
    · exact hx (I.mem_support.mpr ⟨e, he, Finset.mem_compl.mpr h⟩)

lemma boundary_sdiff [DecidableEq V] (X Y : Finset α) :
    I.boundary (Y \ X) ⊆ I.boundary X ∪ I.boundary Y := by
  intro v hv
  have heq : Y \ X = Y ∩ Xᶜ := by ext; simp
  rw [heq, mem_boundary] at hv
  rw [Finset.mem_union, mem_boundary, mem_boundary]
  exact hv.inter.elim Or.inr (fun hs => .inl ((Demand.split_compl _ _).mp hs))

omit [Fintype α] in
lemma boundary_union [DecidableEq V] (X Y : Finset α) :
    I.boundary (X ∪ Y) ⊆ I.boundary X ∪ I.boundary Y := by
  intro v hv
  rw [Finset.mem_union, mem_boundary, mem_boundary]
  exact (I.mem_boundary.mp hv).union

section Edges

open OMA.S_b2_tcs_0771

variable {n : ℕ} {H : SimpleGraph (Fin n)}

lemma edge_of_adj {x y : Fin n} (h : H.Adj x y) :
    ∃ e : Edge H, (x = e.val.1 ∨ x = e.val.2) ∧ (y = e.val.1 ∨ y = e.val.2) := by
  rcases lt_or_gt_of_ne h.ne with hlt | hgt
  · exact ⟨⟨(x, y), hlt, h⟩, .inl rfl, .inr rfl⟩
  · exact ⟨⟨(y, x), hgt, h.symm⟩, .inr rfl, .inl rfl⟩

/-- The target's edge labels form a site system whenever the graph has
no isolated vertex, in particular on nontrivial connected pieces. -/
def ofEdges (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (h : ∀ x, ∃ y, H.Adj x y) :
    Incidence H (Edge H) where
  star v := Finset.univ.filter fun e => v = e.val.1 ∨ v = e.val.2
  nonempty v := by
    obtain ⟨w, hw⟩ := h v
    obtain ⟨e, he, _⟩ := edge_of_adj hw
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  joint := fun _ _ hxy => by
    obtain ⟨e, he, he'⟩ := edge_of_adj hxy
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩⟩

end Edges

end Incidence

end Planar.Tree
end

-- Planar.TreeCertificate
section
/-!
# Certificates for a candidate

An allowed unresolved component either misses the candidate or belongs
to the interior of a listed mask. Lists are allowed to repeat or overlap.
This proves the certificate rules of §2, including replacement, composition,
the conflict test and reversal of an affordable step.
-/

open SimpleGraph

namespace Planar.Tree.Incidence

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Incidence G α}
    {K : ℕ} {W B : Finset V} {L M : List (Finset α)} {X Y Z : Finset α}

def Allowed (I : Incidence G α) (W : Finset V) (L : List (Finset α)) (F : Finset V) :
    Prop :=
  Disjoint F W ∨ ∃ X ∈ L, F ⊆ I.interior X

def Certified (I : Incidence G α) (K : ℕ) (W : Finset V) (L : List (Finset α)) : Prop :=
  Solution G K (I.Allowed W L)

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma Allowed.hered {F C : Finset V} (hs : F ⊆ C) (h : I.Allowed W L C) :
    I.Allowed W L F := by
  rcases h with hd | ⟨X, hx, hc⟩
  · exact .inl (hd.mono_left hs)
  · exact .inr ⟨X, hx, hs.trans hc⟩

lemma certified_nil : I.Certified K W [] ↔ Candidate G K W := by
  have heq : I.Allowed W [] = fun F => Disjoint F W := by
    funext F
    simp [Allowed]
  rw [Certified, heq, Candidate]

lemma Certified.mono (h : I.Certified K W L)
    (hm : ∀ X ∈ L, X = ∅ ∨ ∃ Y ∈ M, X ⊆ Y) : I.Certified K W M := by
  obtain ⟨U, hU, hF⟩ := h
  refine ⟨U, hU, fun F hf => ?_⟩
  rcases hF F hf with hd | ⟨X, hx, hs⟩
  · exact .inl hd
  · rcases hm X hx with rfl | ⟨Y, hy, hxy⟩
    · obtain ⟨v, hv⟩ := hf.nonempty
      rw [interior_empty] at hs
      exact False.elim (Finset.notMem_empty _ (hs hv))
    · exact .inr ⟨Y, hy, hs.trans (I.interior_mono hxy)⟩

lemma Certified.extend (h : I.Certified K W L) (hm : ∀ X ∈ L, X ∈ M) :
    I.Certified K W M :=
  h.mono (fun X hx => .inr ⟨X, hm X hx, Finset.Subset.refl _⟩)

lemma Certified.swap (h : I.Certified K W (X :: Y :: L)) :
    I.Certified K W (Y :: X :: L) := by
  apply h.extend
  simp only [List.mem_cons]
  tauto

@[simp] lemma certified_cons_empty : I.Certified K W (∅ :: L) ↔ I.Certified K W L := by
  constructor
  · intro h
    apply h.mono
    intro X hx
    rcases List.mem_cons.mp hx with he | hm
    · exact .inl he
    · exact .inr ⟨X, hm, Finset.Subset.refl _⟩
  · exact fun h => h.extend (fun _ hx => List.mem_cons_of_mem _ hx)

/-- Delete a disjoint pair of masks and concatenate the remaining lists. -/
theorem Certified.merge (h : I.Certified K W (X :: L)) (h' : I.Certified K W (Y :: M))
    (hd : Disjoint X Y) : I.Certified K W (L ++ M) := by
  have hl : Solution G K (fun F => I.Allowed W (L ++ M) F ∨ F ⊆ I.interior X) := by
    refine Solution.mono h (fun F hf => ?_)
    rcases hf with hw | ⟨Z, hz, hs⟩
    · exact .inl (.inl hw)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact .inr hs
      · exact .inl (.inr ⟨Z, List.mem_append.mpr (.inl hz), hs⟩)
  have hr : Solution G K (fun F => I.Allowed W (L ++ M) F ∨ F ⊆ I.interior Y) := by
    refine Solution.mono h' (fun F hf => ?_)
    rcases hf with hw | ⟨Z, hz, hs⟩
    · exact .inl (.inl hw)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact .inr hs
      · exact .inl (.inr ⟨Z, List.mem_append.mpr (.inr hz), hs⟩)
  exact Solution.combine hl hr (fun _ _ hs => Allowed.hered hs)
    (fun _ _ _ _ hx hy => (I.apart hd).mono hx hy)

/-- A covering list has a star certificate whenever the boundaries all
fit in one small bag. The masks themselves need not be disjoint. -/
theorem certified_cover (hcov : ∀ e : α, ∃ X ∈ L, e ∈ X)
    (hb : ∀ X ∈ L, I.boundary X ⊆ B) (hk : B.card ≤ K) : I.Certified K W L := by
  refine ⟨B, ⟨Patch.star G hk⟩, fun F hf => ?_⟩
  obtain ⟨v, hv⟩ := hf.nonempty
  obtain ⟨e, he⟩ := I.nonempty v
  obtain ⟨X, hx, heX⟩ := hcov e
  have hd : Disjoint F (I.boundary X) :=
    Finset.disjoint_left.mpr fun _ hy hy' => Flap.outside hf hy (hb _ hx hy')
  exact .inr ⟨X, hx, I.interior_of_connected hf.connected hd hv he heX⟩

variable [Fintype α]

def Implies (I : Incidence G α) (K : ℕ) (W : Finset V) (X Y : Finset α) : Prop :=
  I.Certified K W [Xᶜ, Y]

def Equivalent (I : Incidence G α) (K : ℕ) (W : Finset V) (X Y : Finset α) : Prop :=
  I.Implies K W X Y ∧ I.Implies K W Y X

def Cleared (I : Incidence G α) (K : ℕ) (W : Finset V) (X : Finset α) : Prop :=
  I.Certified K W [Xᶜ]

lemma cleared_iff : I.Cleared K W X ↔ I.Implies K W X ∅ := by
  constructor
  · intro h
    exact Certified.extend h (by simp)
  · intro h
    exact certified_cons_empty.mp (Certified.swap h)

lemma Implies.reverse (h : I.Implies K W X Y) : I.Implies K W Yᶜ Xᶜ := by
  unfold Implies
  rw [compl_compl]
  exact Certified.swap h

lemma Implies.replace (h : I.Implies K W X Y) (hc : I.Certified K W (X :: L)) :
    I.Certified K W (Y :: L) :=
  Certified.merge h hc disjoint_compl_left

lemma Implies.trans (h : I.Implies K W X Y) (h' : I.Implies K W Y Z) :
    I.Implies K W X Z :=
  Certified.merge (Certified.swap h) h' disjoint_compl_right

lemma Equivalent.symm (h : I.Equivalent K W X Y) : I.Equivalent K W Y X := ⟨h.2, h.1⟩

lemma Equivalent.trans (h : I.Equivalent K W X Y) (h' : I.Equivalent K W Y Z) :
    I.Equivalent K W X Z :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

lemma Cleared.remove (h : I.Cleared K W X) (hc : I.Certified K W (X :: L)) :
    I.Certified K W L :=
  Certified.merge h hc disjoint_compl_left

lemma Cleared.mono (h : I.Cleared K W Y) (hxy : X ⊆ Y) : I.Cleared K W X := by
  apply Certified.mono h
  intro Z hz
  rw [List.mem_singleton] at hz
  subst Z
  exact .inr ⟨Xᶜ, by simp, fun _ hv =>
    Finset.mem_compl.mpr (fun hm => Finset.mem_compl.mp hv (hxy hm))⟩

lemma Implies.cleared (h : I.Implies K W X Y) (hy : I.Cleared K W Y) :
    I.Cleared K W X :=
  hy.remove (Certified.swap h)

lemma Equivalent.cleared_iff (h : I.Equivalent K W X Y) :
    I.Cleared K W X ↔ I.Cleared K W Y :=
  ⟨h.2.cleared, h.1.cleared⟩

lemma Cleared.conflict (h : I.Cleared K W X) (h' : I.Cleared K W Xᶜ) : Candidate G K W :=
  certified_nil.mp (h'.remove h)

lemma implies_self (h : (I.boundary X).card ≤ K) : I.Implies K W X X := by
  refine certified_cover ?_ ?_ h
  · intro e
    by_cases he : e ∈ X
    · exact ⟨X, by simp, he⟩
    · exact ⟨Xᶜ, by simp, Finset.mem_compl.mpr he⟩
  · intro Y hy
    simp at hy
    rcases hy with rfl | rfl <;> simp

lemma implies_of_subset (hxy : X ⊆ Y)
    (hk : (I.boundary X).card ≤ K ∨ (I.boundary Y).card ≤ K) :
    I.Implies K W X Y := by
  rcases hk with hx | hy
  · apply Certified.mono (implies_self (W := W) hx)
    intro Z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact .inr ⟨_, by simp, Finset.Subset.refl _⟩
    · exact .inr ⟨Y, by simp, hxy⟩
  · apply Certified.mono (implies_self (W := W) hy)
    intro Z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact .inr ⟨Xᶜ, by simp, fun _ hv =>
        Finset.mem_compl.mpr (fun hm => Finset.mem_compl.mp hv (hxy hm))⟩
    · exact .inr ⟨_, by simp, Finset.Subset.refl _⟩

/-- An affordable movement by a cleared group gives implications both ways. -/
theorem equivalent_step (hxy : X ⊆ Y) (hk : (I.boundary X ∪ I.boundary Y).card ≤ K)
    (hg : I.Cleared K W (Y \ X)) : I.Equivalent K W X Y := by
  refine ⟨implies_of_subset hxy (.inl ((Finset.card_le_card Finset.subset_union_left).trans hk)),
    hg.remove ?_⟩
  refine certified_cover ?_ ?_ hk
  · intro e
    by_cases hx : e ∈ X
    · exact ⟨X, by simp, hx⟩
    by_cases hy : e ∈ Y
    · exact ⟨Y \ X, by simp, Finset.mem_sdiff.mpr ⟨hy, hx⟩⟩
    · exact ⟨Yᶜ, by simp, Finset.mem_compl.mpr hy⟩
  · intro Z hz
    simp at hz
    rcases hz with rfl | rfl | rfl
    · exact I.boundary_sdiff _ _
    · rw [boundary_compl]
      exact Finset.subset_union_right
    · exact Finset.subset_union_left

end Planar.Tree.Incidence
end

-- Planar.TreeRepresentative
section
/-!
# Representatives, the easy clearing test and candidate splits

Choose one incident site per vertex. A mask's mass counts candidate
vertices represented there, including multiplicity. For the edge-site
system of the target the mass of one site is at most two.
-/

open SimpleGraph

namespace Planar.Tree.Incidence

variable {V α : Type*} {G : SimpleGraph V} {I : Incidence G α}

structure Representatives (I : Incidence G α) where
  site : V → α
  incident : ∀ v, site v ∈ I.star v

noncomputable def representatives (I : Incidence G α) : I.Representatives where
  site v := Classical.choose (I.nonempty v)
  incident v := Classical.choose_spec (I.nonempty v)

variable [DecidableEq α] {W : Finset V} {X Y : Finset α} {K : ℕ}

namespace Representatives

variable (R : I.Representatives)

def represented (W : Finset V) (X : Finset α) : Finset V :=
  W.filter fun v => R.site v ∈ X

def mass (W : Finset V) (X : Finset α) : ℕ :=
  (R.represented W X).card

@[simp] lemma mem_represented {v : V} :
    v ∈ R.represented W X ↔ v ∈ W ∧ R.site v ∈ X := Finset.mem_filter

@[simp] lemma mass_empty (W : Finset V) : R.mass W ∅ = 0 := by
  simp [mass, represented]

lemma mass_le (W : Finset V) (X : Finset α) : R.mass W X ≤ W.card :=
  Finset.card_filter_le _ _

lemma mass_mono (W : Finset V) (h : X ⊆ Y) : R.mass W X ≤ R.mass W Y := by
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hw, hx⟩ := R.mem_represented.mp hv
  exact R.mem_represented.mpr ⟨hw, h hx⟩

lemma mass_add_compl [Fintype α] (W : Finset V) (X : Finset α) :
    R.mass W X + R.mass W Xᶜ = W.card := by
  classical
  have hu : R.represented W X ∪ R.represented W Xᶜ = W := by
    ext v
    simp only [Finset.mem_union, mem_represented, Finset.mem_compl]
    tauto
  have hd : Disjoint (R.represented W X) (R.represented W Xᶜ) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.mem_compl.mp (R.mem_represented.mp hy).2 (R.mem_represented.mp hx).2
  exact (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hu)

lemma mass_add_sdiff (W : Finset V) (h : X ⊆ Y) :
    R.mass W (Y \ X) + R.mass W X = R.mass W Y := by
  classical
  have heq : R.represented W (Y \ X) = R.represented W Y \ R.represented W X := by
    ext v
    simp only [mem_represented, Finset.mem_sdiff]
    tauto
  unfold mass
  rw [heq]
  apply Finset.card_sdiff_add_card_eq_card
  intro v hv
  obtain ⟨hw, hx⟩ := R.mem_represented.mp hv
  exact R.mem_represented.mpr ⟨hw, h hx⟩

@[simp] lemma mass_univ [Fintype α] (W : Finset V) : R.mass W Finset.univ = W.card := by
  simp [mass, represented]

open OMA.S_b2_tcs_0771 in
lemma edge_mass_le_two {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {hn : ∀ v, ∃ w, H.Adj v w} (R : (ofEdges H hn).Representatives)
    (W : Finset (Fin n)) (e : Edge H) : R.mass W {e} ≤ 2 := by
  have hs : R.represented W {e} ⊆ {e.val.1, e.val.2} := by
    intro v hv
    have he := Finset.mem_singleton.mp (R.mem_represented.mp hv).2
    have hi := R.incident v
    rw [he] at hi
    simpa [ofEdges] using hi
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _ |>.trans (by simp))

end Representatives

variable [Fintype V] [DecidableEq V] [Fintype α] [DecidableRel G.Adj]

/-- Candidate remaining on one side of a split. -/
def side (I : Incidence G α) (W : Finset V) (X : Finset α) : Finset V :=
  (W ∩ I.interior X) ∪ I.boundary X

omit [DecidableRel G.Adj] in
lemma side_eq_projected (I : Incidence G α) (W : Finset V) (X : Finset α) :
    I.side W X = projectedSet W (I.support Xᶜ) (I.support X) := by
  rw [side, projectedSet, Finset.inter_comm (I.support Xᶜ), ← boundary_eq_inter]
  rw [support_eq_union]
  ext v
  simp only [Finset.mem_union, Finset.mem_inter]
  tauto

lemma candidate_of_sides (hl : Candidate G K (I.side W X))
    (hr : Candidate G K (I.side W Xᶜ)) : Candidate G K W := by
  rw [side_eq_projected] at hl hr
  rw [compl_compl] at hr
  exact Candidate.split (I.separation X) hl hr

namespace Representatives

variable (R : I.Representatives)

omit [DecidableRel G.Adj] [Fintype α] in
lemma side_card_le (W : Finset V) (X : Finset α) :
    (I.side W X).card ≤ (I.boundary X).card + R.mass W X := by
  have hsub : W ∩ I.interior X ⊆ R.represented W X := by
    intro v hv
    obtain ⟨hw, hi⟩ := Finset.mem_inter.mp hv
    exact R.mem_represented.mpr ⟨hw, I.mem_interior.mp hi (R.incident v)⟩
  rw [side, Nat.add_comm]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_le_card hsub) _)

/-- The star at the boundary together with vertices represented inside
the mask clears it at the candidate. -/
theorem cleared_easy (hle : (I.boundary X).card + R.mass W X ≤ K) : I.Cleared K W X := by
  let B := I.boundary X ∪ R.represented W X
  have hB : B.card ≤ K := (Finset.card_union_le _ _).trans hle
  refine ⟨B, ⟨Patch.star G hB⟩, fun F hf => ?_⟩
  by_cases hd : Disjoint F W
  · exact .inl hd
  · obtain ⟨v, hv, hw⟩ := Finset.not_disjoint_iff.mp hd
    have hb : Disjoint F (I.boundary Xᶜ) := by
      rw [boundary_compl]
      exact Finset.disjoint_left.mpr fun _ hx hx' =>
        Flap.outside hf hx (Finset.mem_union_left _ hx')
    have he : R.site v ∈ Xᶜ := Finset.mem_compl.mpr fun he =>
      Flap.outside hf hv (Finset.mem_union_right _ (R.mem_represented.mpr ⟨hw, he⟩))
    exact .inr ⟨Xᶜ, by simp, I.interior_of_connected hf.connected hb hv (R.incident v) he⟩

end Representatives

lemma cleared_empty (I : Incidence G α) (W : Finset V) (K : ℕ) :
    I.Cleared K W ∅ :=
  I.representatives.cleared_easy (by simp)

lemma cleared_univ_iff : I.Cleared K W Finset.univ ↔ Candidate G K W := by
  simp [Cleared, certified_nil]

end Planar.Tree.Incidence
end

-- Planar.TreeBalance
section
/-!
# Balancing the representatives of a candidate

For any order dominating the vertex boundary, a violating mask splits
the candidate into two strictly smaller candidates. The potential below
counts the remaining opportunities to branch into two large children.
Starting at size at most `3K/2` and order limit at most `5K/12`, there
are at most four large terminal candidates. This argument concerns the
recursion after a violating mask has been found.
-/

open SimpleGraph

namespace Planar.Tree.Incidence.Representatives

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {R : I.Representatives}
    {K lim d : ℕ} {ord : Finset α → ℕ} {W : Finset V} {X : Finset α}
    {L : List (Finset V)}

def Balanced (R : I.Representatives) (ord : Finset α → ℕ) (lim : ℕ) (W : Finset V) :
    Prop :=
  ∀ X, ord X ≤ lim → R.mass W X ≤ ord X ∨ R.mass W Xᶜ ≤ ord X

structure Violation (R : I.Representatives) (ord : Finset α → ℕ) (lim : ℕ)
    (W : Finset V) (X : Finset α) : Prop where
  low : ord X ≤ lim
  left : ord X < R.mass W X
  right : ord X < R.mass W Xᶜ

omit [Fintype V] [DecidableEq V] in
lemma exists_violation (h : ¬R.Balanced ord lim W) : ∃ X, R.Violation ord lim W X := by
  unfold Balanced at h
  push Not at h
  obtain ⟨X, hX, hl, hr⟩ := h
  exact ⟨X, hX, hl, hr⟩

lemma Violation.sizes (h : R.Violation ord lim W X)
    (hord : ∀ X, (I.boundary X).card ≤ ord X) :
    (I.side W X).card < W.card ∧ (I.side W Xᶜ).card < W.card ∧
      (I.side W X).card + (I.side W Xᶜ).card ≤ W.card + 2 * lim := by
  have hl := R.side_card_le W X
  have hr := R.side_card_le W Xᶜ
  rw [boundary_compl] at hr
  have he := R.mass_add_compl W X
  have ho := hord X
  obtain ⟨_, _, _⟩ := h
  omega

inductive Reduction (R : I.Representatives) (ord : Finset α → ℕ) (lim K : ℕ) :
    Finset V → List (Finset V) → ℕ → Prop
  | small {W : Finset V} : W.card ≤ K → Reduction R ord lim K W [] 0
  | terminal {W : Finset V} : K < W.card → R.Balanced ord lim W → Reduction R ord lim K W [W] 1
  | split {W : Finset V} {X : Finset α} {L M : List (Finset V)} {d e : ℕ} :
      K < W.card → R.Violation ord lim W X →
      Reduction R ord lim K (I.side W X) L d →
      Reduction R ord lim K (I.side W Xᶜ) M e →
      Reduction R ord lim K W (L ++ M) (d + e + 1)

theorem exists_reduction (R : I.Representatives) (K lim : ℕ) (W : Finset V)
    (hord : ∀ X, (I.boundary X).card ≤ ord X) :
    ∃ L d, R.Reduction ord lim K W L d := by
  have aux (m : ℕ) (W : Finset V) (hw : W.card ≤ m) :
      ∃ L d, R.Reduction ord lim K W L d := by
    induction m generalizing W with
    | zero => exact ⟨_, _, .small (by omega)⟩
    | succ m ih =>
      by_cases hsmall : W.card ≤ K
      · exact ⟨_, _, .small hsmall⟩
      by_cases hbal : R.Balanced ord lim W
      · exact ⟨_, _, .terminal (by omega) hbal⟩
      obtain ⟨X, hx⟩ := exists_violation hbal
      obtain ⟨hs, ht, _⟩ := hx.sizes hord
      obtain ⟨L, d, hl⟩ := ih (I.side W X) (by omega)
      obtain ⟨M, e, hr⟩ := ih (I.side W Xᶜ) (by omega)
      exact ⟨_, _, .split (by omega) hx hl hr⟩
  exact aux W.card W le_rfl

/-- Potential for large leaves. -/
def potential (K m : ℕ) : ℕ :=
  if m ≤ K then 0 else if 6 * m ≤ 7 * K then 1 else if 6 * m ≤ 8 * K then 2 else 4

lemma potential_le (K m : ℕ) : potential K m ≤ 4 := by
  unfold potential
  split_ifs <;> omega

lemma potential_pos {m : ℕ} (h : K < m) : 1 ≤ potential K m := by
  unfold potential
  split_ifs <;> omega

lemma potential_mono {a b : ℕ} (h : a ≤ b) : potential K a ≤ potential K b := by
  unfold potential
  split_ifs <;> omega

lemma potential_split {a b m : ℕ} (htop : 2 * m ≤ 3 * K) (hlim : 12 * lim ≤ 5 * K)
    (ha : a < m) (hb : b < m) (hs : a + b ≤ m + 2 * lim) :
    potential K a + potential K b ≤ potential K m := by
  by_cases hka : a ≤ K
  · have h0 : potential K a = 0 := by simp [potential, hka]
    rw [h0, Nat.zero_add]
    exact potential_mono hb.le
  by_cases hkb : b ≤ K
  · have h0 : potential K b = 0 := by simp [potential, hkb]
    rw [h0, Nat.add_zero]
    exact potential_mono ha.le
  have h7 : 7 * K < 6 * m := by omega
  have ha8 : 6 * a ≤ 8 * K := by omega
  have hb8 : 6 * b ≤ 8 * K := by omega
  by_cases h8 : 6 * m ≤ 8 * K
  · have ha7 : 6 * a ≤ 7 * K := by omega
    have hb7 : 6 * b ≤ 7 * K := by omega
    simp [potential, hka, hkb, ha7, hb7, h8, h7.not_ge, show ¬m ≤ K by omega]
  · simp only [potential, hka, hkb, ha8, hb8, h7.not_ge, h8, show ¬m ≤ K by omega,
      ↓reduceIte]
    split_ifs <;> omega

namespace Reduction

theorem sound [DecidableRel G.Adj] (h : R.Reduction ord lim K W L d)
    (hc : ∀ B ∈ L, Candidate G K B) : Candidate G K W := by
  induction h with
  | small h => exact Candidate.of_card_le h
  | terminal _ _ => exact hc _ (by simp)
  | split _ _ _ _ ihl ihr =>
    exact candidate_of_sides (ihl (fun _ hb => hc _ (List.mem_append.mpr (.inl hb))))
      (ihr (fun _ hb => hc _ (List.mem_append.mpr (.inr hb))))

theorem terminal_spec (h : R.Reduction ord lim K W L d)
    (hord : ∀ X, (I.boundary X).card ≤ ord X) :
    ∀ B ∈ L, K < B.card ∧ B.card ≤ W.card ∧ R.Balanced ord lim B := by
  induction h with
  | small => simp
  | terminal hk hbal => simp [hk, hbal]
  | split _ hx _ _ ihl ihr =>
    obtain ⟨hl, hr, _⟩ := hx.sizes hord
    intro B hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hk, hle, hbal⟩ := ihl B hb
      exact ⟨hk, hle.trans hl.le, hbal⟩
    · obtain ⟨hk, hle, hbal⟩ := ihr B hb
      exact ⟨hk, hle.trans hr.le, hbal⟩

theorem bounds (h : R.Reduction ord lim K W L d)
    (hord : ∀ X, (I.boundary X).card ≤ ord X) (hlim : 12 * lim ≤ 5 * K)
    (hw : 2 * W.card ≤ 3 * K) :
    L.length ≤ potential K W.card ∧ d ≤ (W.card + 1) * potential K W.card := by
  induction h with
  | small => simp
  | @terminal W hk _ =>
    have hp := potential_pos hk
    exact ⟨hp, hp.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
  | @split W X L M d e hk hx _ _ ihl ihr =>
    obtain ⟨hl, hr, hs⟩ := hx.sizes hord
    obtain ⟨hll, hd⟩ := ihl (by omega)
    obtain ⟨hlr, he⟩ := ihr (by omega)
    have hp := potential_split hw hlim hl hr hs
    refine ⟨by rw [List.length_append]; exact (Nat.add_le_add hll hlr).trans hp, ?_⟩
    have hd' := hd.trans (Nat.mul_le_mul_right _ (show (I.side W X).card + 1 ≤ W.card from hl))
    have he' := he.trans (Nat.mul_le_mul_right _ (show (I.side W Xᶜ).card + 1 ≤ W.card from hr))
    have hde := Nat.add_le_add hd' he'
    rw [← Nat.mul_add] at hde
    rw [Nat.succ_mul]
    exact Nat.add_le_add (hde.trans (Nat.mul_le_mul_left _ hp)) (potential_pos hk)

theorem four_leaves (h : R.Reduction ord lim K W L d)
    (hord : ∀ X, (I.boundary X).card ≤ ord X) (hlim : 12 * lim ≤ 5 * K)
    (hw : 2 * W.card ≤ 3 * K) :
    L.length ≤ 4 ∧ d ≤ (W.card + 1) * 4 := by
  obtain ⟨hl, hd⟩ := h.bounds hord hlim hw
  exact ⟨hl.trans (potential_le _ _), hd.trans (Nat.mul_le_mul_left _ (potential_le _ _))⟩

end Reduction

/-- Replacing every bag of a supplied decomposition by the corresponding
terminal candidates preserves the decision problem. -/
theorem small_iff_reduced [DecidableRel G.Adj] (D : G.TreeDecomposition)
    {leaves : D.ι → List (Finset V)} {steps : D.ι → ℕ}
    (h : ∀ i, R.Reduction ord lim K (D.bag i) (leaves i) (steps i)) :
    Small G K ↔ ∀ i, ∀ B ∈ leaves i, Candidate G K B := by
  constructor
  · exact fun hs _ _ _ => Candidate.of_small hs _
  · exact fun hc => (small_iff_candidates D).mpr (fun i => (h i).sound (hc i))

end Planar.Tree.Incidence.Representatives
end

-- Planar.TreePassage
section
/-!
# From affordable passages to cleared masks

One unit demand per star gives exactly the mixed-star count of an
increasing step. Regardless of the extra edge charges or tie-breaking
coordinates, a passage clears its endpoint if every allowed movement
is cleared and its price cap implies the mixed-star bound.
-/

open SimpleGraph

namespace Planar.Tree.Incidence

variable {V α : Type*} {G : SimpleGraph V} {I : Incidence G α}
    [DecidableEq α] {X Y Z : Finset α}

def starCharges (I : Incidence G α) (vertices : List V) : Demand.Charges α :=
  vertices.map fun v => (I.star v, 1)

lemma cost_starCharges_list (I : Incidence G α) (l : List V) (X Y : Finset α) :
    Demand.cost (I.starCharges l) X Y =
      (l.filter (fun v => decide (Demand.Pays (I.star v) X Y))).length := by
  induction l with
  | nil => simp [starCharges, Demand.cost]
  | cons v l ih =>
    change Demand.cost ((I.star v, 1) :: I.starCharges l) X Y = _
    rw [Demand.cost_cons, ih]
    by_cases h : Demand.Pays (I.star v) X Y <;>
      simp [Demand.fee, Demand.bit, h, add_comm]

variable [Fintype V] [DecidableEq V]

lemma cost_starCharges (I : Incidence G α) {l : List V}
    (hn : l.Nodup) (hc : ∀ v, v ∈ l) (X Y : Finset α) :
    Demand.cost (I.starCharges l) X Y = ((I.boundary X ∪ I.boundary Y).card : ℤ) := by
  rw [cost_starCharges_list, ← List.toFinset_card_of_nodup (hn.filter _)]
  have heq : (l.filter (fun v => decide (Demand.Pays (I.star v) X Y))).toFinset =
      I.boundary X ∪ I.boundary Y := by
    ext v
    simp only [List.mem_toFinset, List.mem_filter, hc, true_and, decide_eq_true_eq,
      Finset.mem_union, mem_boundary]
    rfl
  rw [heq]

variable [Fintype α] [DecidableRel G.Adj] {K : ℕ} {W : Finset V}
    {β : Type*} {M : Sweep.Model α β} {cap : β → Prop} {p : List (Sweep.Step α)}

/-- Every step of a passage through affordable mixed-star cuts and
cleared groups yields a pair of implications. -/
theorem equivalent_passage (hp : M.Passage X Y p) (hbase : (I.boundary X).card ≤ K)
    (ha : ∀ e ∈ p, (I.boundary e.1 ∪ I.boundary e.2).card ≤ K)
    (hg : ∀ e ∈ p, I.Cleared K W (e.2 \ e.1)) : I.Equivalent K W X Y := by
  induction hp with
  | nil => exact ⟨implies_self hbase, implies_self hbase⟩
  | @cons S T U p hst _ _ ih =>
    have hstep := ha (S,T) (by simp)
    have hclear := hg (S,T) (by simp)
    have hnext : (I.boundary T).card ≤ K :=
      (Finset.card_le_card Finset.subset_union_right).trans hstep
    exact (equivalent_step hst.1 hstep hclear).trans
      (ih hnext (fun _ h => ha _ (List.mem_cons_of_mem _ h))
        (fun _ h => hg _ (List.mem_cons_of_mem _ h)))

theorem equivalent_reaches (hr : M.Reaches cap X Y)
    (hbase : (I.boundary X).card ≤ K)
    (ha : ∀ X Y, X ⊂ Y → cap (M.step X Y) → (I.boundary X ∪ I.boundary Y).card ≤ K)
    (hg : ∀ B, M.permit B → I.Cleared K W B) : I.Equivalent K W X Y := by
  obtain ⟨p, hp, hcap⟩ := hr
  refine equivalent_passage hp hbase ?_ ?_
  · intro e he
    exact ha _ _ (hp.mem he).2.1 (hcap e he)
  · intro e he
    exact hg _ (hp.mem he).2.2.2

/-- The soundness step of a progress query. A movement may be any subset
of a cleared direct set contained in the eventual endpoint. -/
theorem cleared_progress (hr : M.Reaches cap ∅ Z)
    (ha : ∀ X Y, X ⊂ Y → cap (M.step X Y) → (I.boundary X ∪ I.boundary Y).card ≤ K)
    (hg : ∀ B, M.permit B → ∃ D, B ⊆ D ∧ D ⊆ Z ∧ I.Cleared K W D) :
    I.Cleared K W Z := by
  have hm : ∀ B, M.permit B → I.Cleared K W B := by
    intro B hb
    obtain ⟨D, hs, _, hd⟩ := hg B hb
    exact hd.mono hs
  have heq := equivalent_reaches hr (by simp : (I.boundary ∅).card ≤ K) ha hm
  exact heq.cleared_iff.mp (cleared_empty _ _ _)

theorem candidate_of_sweep (hr : M.Reaches cap ∅ Finset.univ)
    (ha : ∀ X Y, X ⊂ Y → cap (M.step X Y) → (I.boundary X ∪ I.boundary Y).card ≤ K)
    (hg : ∀ B, M.permit B → I.Cleared K W B) : Candidate G K W :=
  cleared_univ_iff.mp (cleared_progress hr ha (fun B hb =>
    ⟨B, Finset.Subset.refl _, Finset.subset_univ _, hg B hb⟩))

end Planar.Tree.Incidence
end

-- Planar.TreeShore
section
/-!
# Shores and affordable forks

The outer reduction uses the medial adjacency graph for connectivity.
The order counts ordinary edges with multiplicity. Keeping it as a
separate function allows parallel ordinary edges. The large and small
cutoffs are the constants Λ and λ of §2.
-/

open SimpleGraph

namespace Planar.Tree

def lowLimit (K : ℕ) := (4 * K + 3) / 5
def pinLimit (K : ℕ) := (lowLimit K + 1) / 2

lemma lowLimit_le (K : ℕ) : lowLimit K ≤ K := by unfold lowLimit; omega
lemma pinLimit_le_lowLimit (K : ℕ) : pinLimit K ≤ lowLimit K := by unfold pinLimit; omega
lemma twice_gap_le_pinLimit (K : ℕ) : 2 * (K - lowLimit K) ≤ pinLimit K := by
  unfold pinLimit lowLimit
  omega
lemma pinLimit_bound {K : ℕ} (h : 2040 ≤ K) : 12 * pinLimit K ≤ 5 * K := by
  unfold pinLimit lowLimit
  omega
lemma lowLimit_fork_bound (K : ℕ) :
    2 * lowLimit K + lowLimit K / 2 ≤ 2 * K + 1 := by unfold lowLimit; omega

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α}

/-- The data needed from the graph on the sites for the outer reduction.
The submodular order is half the cardinality of the medial cut. -/
structure Medial (I : Incidence G α) where
  graph : SimpleGraph α
  order : Finset α → ℕ
  empty : order ∅ = 0
  compl : ∀ X, order Xᶜ = order X
  submod : ∀ X Y, order (X ∩ Y) + order (X ∪ Y) ≤ order X + order Y
  boundary_le : ∀ X, (I.boundary X).card ≤ order X

namespace Medial

variable {M : Medial I} {K : ℕ} {A B C X Y : Finset α}

def Low (M : Medial I) (K : ℕ) (X : Finset α) : Prop := M.order X ≤ lowLimit K

def Disk (M : Medial I) (X : Finset α) : Prop :=
  (M.graph.induce (X : Set α)).Connected ∧ (M.graph.induce (Xᶜ : Finset α)).Connected

def Affordable [DecidableEq V] (M : Medial I) (K : ℕ) (X Y : Finset α) : Prop :=
  (I.boundary X ∪ I.boundary Y).card ≤ K ∧
    M.order X + M.order (Y \ X) + M.order Y ≤ 2 * K + 2

@[simp] lemma order_univ (M : Medial I) : M.order Finset.univ = 0 := by
  simpa [M.empty] using M.compl ∅

lemma Low.compl (h : M.Low K X) : M.Low K Xᶜ := by
  unfold Low
  rw [M.compl]
  exact h

lemma Low.bound (h : M.Low K X) : M.order X ≤ K := Nat.le_trans h (lowLimit_le K)

lemma Low.boundary (h : M.Low K X) : (I.boundary X).card ≤ K :=
  (M.boundary_le X).trans h.bound

lemma Low.inter_or_union (hx : M.Low K X) (hy : M.Low K Y) :
    M.Low K (X ∩ Y) ∨ M.Low K (X ∪ Y) := by
  have hs := M.submod X Y
  unfold Low at *
  omega

lemma Low.affordable_first [DecidableEq V] (h : M.Low K X) : M.Affordable K ∅ X := by
  have he := h.bound
  constructor
  · simpa using h.boundary
  · simp only [M.empty, Finset.sdiff_empty]
    omega

lemma Disk.compl (h : M.Disk X) : M.Disk Xᶜ := ⟨h.2, by rw [compl_compl]; exact h.1⟩

lemma Disk.nonempty (h : M.Disk X) : X.Nonempty :=
  (induce_connected_iff_walks.mp h.1).1

lemma Disk.proper (h : M.Disk X) : X ≠ Finset.univ := by
  have hn := h.compl.nonempty
  intro he
  simp [he] at hn

lemma Disk.component (h : M.Disk X) : Component M.graph X X :=
  ⟨Finset.Subset.refl _, h.1, fun _ _ _ hy _ => hy⟩

variable [DecidableEq V]

/-- Symmetric description of a fork. The three shores partition all
sites. Every ordering of them has the required two price bounds. -/
structure Fork (M : Medial I) (K : ℕ) (A B C : Finset α) : Prop where
  ab : Disjoint A B
  bc : Disjoint B C
  ca : Disjoint C A
  covers : A ∪ B ∪ C = Finset.univ
  stars : (I.boundary A ∪ I.boundary B ∪ I.boundary C).card ≤ K
  orders : M.order A + M.order B + M.order C ≤ 2 * K + 2

namespace Fork

lemma swap (h : M.Fork K A B C) : M.Fork K B A C := by
  refine ⟨h.ab.symm, h.ca.symm, h.bc.symm, ?_, ?_, ?_⟩
  · rw [Finset.union_comm B A]; exact h.covers
  · rw [Finset.union_comm (I.boundary B) (I.boundary A)]; exact h.stars
  · rw [Nat.add_comm (M.order B) (M.order A)]; exact h.orders

lemma rotate (h : M.Fork K A B C) : M.Fork K B C A := by
  refine ⟨h.bc, h.ca, h.ab, ?_, ?_, ?_⟩
  · rw [Finset.union_comm _ A, ← Finset.union_assoc]; exact h.covers
  · rw [Finset.union_comm _ (I.boundary A), ← Finset.union_assoc]; exact h.stars
  · have := h.orders
    omega

lemma complement (h : M.Fork K A B C) : Cᶜ = A ∪ B := by
  ext e
  have hc : e ∈ A ∪ B ∪ C := by rw [h.covers]; exact Finset.mem_univ _
  rw [Finset.mem_compl, Finset.mem_union]
  simp only [Finset.mem_union] at hc
  have hca : e ∈ C → e ∉ A := fun he => Finset.disjoint_left.mp h.ca he
  have hcb : e ∈ C → e ∉ B := fun he => Finset.disjoint_left.mp h.bc.symm he
  tauto

lemma move (h : M.Fork K A B C) : M.Affordable K A (A ∪ B) := by
  have heq : (A ∪ B) \ A = B := by
    ext e
    have hd : e ∈ B → e ∉ A := fun he => Finset.disjoint_left.mp h.ab.symm he
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  constructor
  · rw [← h.complement, I.boundary_compl]
    exact (Finset.card_le_card (Finset.union_subset_union Finset.subset_union_left
      (Finset.Subset.refl _))).trans h.stars
  · rw [heq, ← h.complement, M.compl]
    exact h.orders

lemma low_or_low_or_low (h : M.Fork K A B C) :
    M.Low K A ∨ M.Low K B ∨ M.Low K C := by
  have := h.orders
  unfold Low lowLimit
  omega

lemma small_third (h : M.Fork K A B C) (ha : ¬M.Low K A) (hb : ¬M.Low K B) :
    M.order C ≤ pinLimit K := by
  have ho := h.orders
  have he := twice_gap_le_pinLimit K
  unfold Low at ha hb
  omega

end Fork

end Medial

end Planar.Tree
end

-- Planar.TreeProgress
section
/-!
# Progress and the existence tree

For fixed marks, a movement must be contained in a direct mask inside
the proposed endpoint. We use `Sweep.Model.Passage` for exactly these
permissions. The induction on the outward branches of a mass-centered
tree tracks reachability and excludes reachability from the opposite
side. This handles arbitrarily long paths of high edges.
-/

open SimpleGraph

namespace Planar.Tree.Medial

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {A B C X Y Z : Finset α} {direct : Finset α → Prop}
    {R : I.Representatives} {W : Finset V}

/-- A group can use a larger direct mask, provided it stays inside the
specified endpoint. -/
def permit (direct : Finset α → Prop) (Z B : Finset α) : Prop :=
  ∃ D, B ⊆ D ∧ D ⊆ Z ∧ direct D

omit [Fintype α] [DecidableEq α] in
lemma permit_hered (h : A ⊆ B) (hb : permit direct Z B) : permit direct Z A := by
  obtain ⟨D, hs, hd, hc⟩ := hb
  exact ⟨D, h.trans hs, hd, hc⟩

def progressModel (M : Medial I) (K : ℕ) (direct : Finset α → Prop) (Z : Finset α) :
    Sweep.Model α Prop where
  permit := permit direct Z
  step := M.Affordable K

/-- There is an affordable passage from the empty mask with its groups
certified by direct masks contained in `Z`. -/
def Built (M : Medial I) (K : ℕ) (direct : Finset α → Prop) (Z : Finset α) : Prop :=
  (M.progressModel K direct Z).Reaches id ∅ Z

lemma Built.cleared [DecidableRel G.Adj] (h : M.Built K direct Z)
    (hd : ∀ D, direct D → I.Cleared K W D) : I.Cleared K W Z := by
  apply Incidence.cleared_progress h (fun _ _ _ ha => ha.1)
  rintro B ⟨D, hs, hz, hD⟩
  exact ⟨D, hs, hz, hd D hD⟩

lemma Built.extend_endpoint (h : M.Built K direct X) (hxy : X ⊆ Y) :
    (M.progressModel K direct Y).Reaches id ∅ X := by
  obtain ⟨p, hp, hc⟩ := h
  refine ⟨p, ?_, hc⟩
  have aux {S T : Finset α} {q : List (Sweep.Step α)}
      (hq : (M.progressModel K direct X).Passage S T q) :
      (M.progressModel K direct Y).Passage S T q := by
    induction hq with
    | nil => exact .nil _
    | cons hst hb _ ih =>
      obtain ⟨D, hs, hd, hD⟩ := hb
      exact .cons hst ⟨D, hs, hd.trans hxy, hD⟩ ih
  exact aux hp

lemma Built.of_low (h : M.Low K X) (hd : direct X) : M.Built K direct X := by
  apply Sweep.Model.Reaches.one (Finset.empty_subset _)
  exact fun _ => ⟨⟨X, Finset.sdiff_subset, Finset.Subset.refl _, hd⟩, h.affordable_first⟩

lemma Built.append (hx : M.Built K direct X) (hD : direct Y)
    (ha : M.Affordable K X (X ∪ Y)) : M.Built K direct (X ∪ Y) := by
  apply (hx.extend_endpoint (Finset.subset_union_left (s₂ := Y))).trans
  apply Sweep.Model.Reaches.one Finset.subset_union_left
  refine fun _ => ⟨⟨Y, ?_, Finset.subset_union_right, hD⟩, ha⟩
  intro v hv
  obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hv
  exact (Finset.mem_union.mp hu).resolve_left hn

lemma Fork.finish (h : M.Fork K A B C) (ha : M.Built K direct A) (hb : direct B) :
    M.Built K direct Cᶜ := by
  rw [h.complement]
  exact ha.append hb h.move

/-- The progress query of §5, including properness of the endpoint. -/
structure Progress (M : Medial I) (K : ℕ) (direct : Finset α → Prop) (Z : Finset α) :
    Prop where
  proper : Z ≠ Finset.univ
  low : M.Low K Z
  built : M.Built K direct Z
  missing : ∃ C, Component M.graph Z C ∧ ¬direct C

lemma Progress.clear_component [DecidableRel G.Adj] (h : M.Progress K direct Z)
    (hd : ∀ D, direct D → I.Cleared K W D) :
    ∃ C, Component M.graph Z C ∧ ¬direct C ∧ I.Cleared K W C := by
  obtain ⟨C, hc, hn⟩ := h.missing
  exact ⟨C, hc, hn, (h.built.cleared hd).mono hc.subset⟩

/-- A branch pointing away from the centroid. Each shore is a disk,
contains at most half the mass and splits with an affordable fork.
Leaf edges have order at most the small cutoff. -/
inductive Outward (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V) :
    Finset α → Prop
  | leaf {e : α} : M.Disk {e} → 2 * R.mass W {e} ≤ W.card → M.order {e} ≤ pinLimit K →
      Outward M R K W {e}
  | fork {A B : Finset α} :
      Outward M R K W A → Outward M R K W B → M.Disk (A ∪ B) →
      2 * R.mass W (A ∪ B) ≤ W.card → M.Fork K A B (A ∪ B)ᶜ →
      Outward M R K W (A ∪ B)

/-- The three outward disks at the centroid of the existence tree. -/
def ExistenceTree (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V) : Prop :=
  ∃ A B C, M.Fork K A B C ∧ M.Outward R K W A ∧ M.Outward R K W B ∧ M.Outward R K W C

/-- Candidate-specific requirements once the marking rules are closed. -/
structure Stalled (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (direct : Finset α → Prop) : Prop where
  easy : ∀ X, M.Disk X → 2 * R.mass W X ≤ W.card → M.order X ≤ pinLimit K → direct X
  consistent : ∀ X, direct X → ¬direct Xᶜ
  stopped : ¬∃ Z, M.Progress K direct Z

structure Status (M : Medial I) (K : ℕ) (direct : Finset α → Prop) (X : Finset α) :
    Prop where
  built : M.Built K direct X
  low_direct : M.Low K X → direct X
  opposite : ¬M.Built K direct Xᶜ

namespace Stalled

lemma direct_of_built (h : M.Stalled R K W direct) (hd : M.Disk X)
    (hb : M.Built K direct X) (hl : M.Low K X) : direct X := by
  by_contra hn
  exact h.stopped ⟨X, hd.proper, hl, hb, X, hd.component, hn⟩

lemma status_small (h : M.Stalled R K W direct) (hd : M.Disk X)
    (hm : 2 * R.mass W X ≤ W.card) (ho : M.order X ≤ pinLimit K) :
    M.Status K direct X := by
  have hx := h.easy X hd hm ho
  have hl : M.Low K X := ho.trans (pinLimit_le_lowLimit K)
  exact ⟨Built.of_low hl hx, fun _ => hx, fun hc =>
    h.consistent X hx (h.direct_of_built hd.compl hc hl.compl)⟩

lemma status_union (h : M.Stalled R K W direct) (ha : M.Status K direct A)
    (hb : M.Status K direct B) (hd : M.Disk (A ∪ B))
    (hm : 2 * R.mass W (A ∪ B) ≤ W.card) (hf : M.Fork K A B (A ∪ B)ᶜ) :
    M.Status K direct (A ∪ B) := by
  by_cases hla : M.Low K A
  · have da := ha.low_direct hla
    have hbu := hf.swap.finish hb.built da
    rw [compl_compl] at hbu
    exact ⟨hbu, h.direct_of_built hd hbu,
      fun hc => hb.opposite (hf.rotate.rotate.finish hc da)⟩
  by_cases hlb : M.Low K B
  · have db := hb.low_direct hlb
    have hbu := hf.finish ha.built db
    rw [compl_compl] at hbu
    exact ⟨hbu, h.direct_of_built hd hbu,
      fun hc => ha.opposite (hf.rotate.swap.finish hc db)⟩
  have hs := hf.small_third hla hlb
  rw [M.compl] at hs
  exact h.status_small hd hm hs

lemma status (h : M.Stalled R K W direct) (ht : M.Outward R K W X) :
    M.Status K direct X := by
  induction ht with
  | leaf hd hm ho => exact h.status_small hd hm ho
  | fork _ _ hd hm hf ha hb => exact h.status_union ha hb hd hm hf

/-- The two-high-edge case is included in `status_union`. At the root
some branch is low, so it can be appended to one of the other branches. -/
theorem not_existenceTree (h : M.Stalled R K W direct) : ¬M.ExistenceTree R K W := by
  rintro ⟨A, B, C, hf, ha, hb, hc⟩
  have sa := h.status ha
  have sb := h.status hb
  have sc := h.status hc
  rcases hf.low_or_low_or_low with hl | hl | hl
  · exact sc.opposite (hf.swap.finish sb.built (sa.low_direct hl))
  · exact sc.opposite (hf.finish sa.built (sb.low_direct hl))
  · exact sa.opposite (hf.rotate.finish sb.built (sc.low_direct hl))

end Stalled

theorem progress_of_tree (ht : M.ExistenceTree R K W)
    (he : ∀ X, M.Disk X → 2 * R.mass W X ≤ W.card → M.order X ≤ pinLimit K → direct X)
    (hc : ∀ X, direct X → ¬direct Xᶜ) : ∃ Z, M.Progress K direct Z := by
  by_contra hn
  exact Stalled.not_existenceTree ⟨he, hc, hn⟩ ht

end Planar.Tree.Medial
end

-- Planar.TreePins
section
/-!
# From packet movements to implications between low masks

The interface `PacketPassages` is the increasing passage from the
“Moving towards a minimum” argument of §3. It allows a packet mask
that overlaps the starting state. Applying it on both sides of a
minimizing cut proves the implication rule used to form names.
-/

open SimpleGraph

namespace Planar.Tree

namespace Incidence

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Incidence G α}
    {K : ℕ} {W : Finset V} {X Y : Finset α}

lemma Equivalent.compl (h : I.Equivalent K W X Y) : I.Equivalent K W Xᶜ Yᶜ :=
  ⟨h.2.reverse, h.1.reverse⟩

end Incidence

namespace Medial

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {R : I.Representatives} {W : Finset V} {P T U X Y : Finset α}

def AgreesOff (T X Y : Finset α) : Prop :=
  ∀ a ∉ T, a ∈ X ↔ a ∈ Y

omit [Fintype α] [DecidableEq α] in
lemma AgreesOff.symm (h : AgreesOff T X Y) : AgreesOff T Y X :=
  fun _ ha => (h _ ha).symm

omit [Fintype α] [DecidableEq α] in
lemma AgreesOff.trans (h : AgreesOff T X Y) (h' : AgreesOff T Y U) : AgreesOff T X U :=
  fun _ ha => (h _ ha).trans (h' _ ha)

omit [Fintype α] in
lemma AgreesOff.diff (h : AgreesOff T X Y) : X \ Y ⊆ T := by
  intro a ha
  obtain ⟨hx, hy⟩ := Finset.mem_sdiff.mp ha
  by_contra ht
  exact hy ((h _ ht).mp hx)

lemma AgreesOff.compl (h : AgreesOff T X Y) : AgreesOff T Xᶜ Yᶜ := by
  intro a ha
  simp only [Finset.mem_compl, h a ha]

/-- Every movement lies in an easy cover contained in the free part of
the packet mask. The endpoint can also include fixed sites in `P`.
The packet mask minimizes order among all changes on `T`, so either
one-sided optimization hypothesis suffices for constructing the passage. -/
def PacketPassages (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (T : Finset α) : Prop :=
  ∀ P U, M.Low K P → M.Low K (P ∪ U) → U \ P ⊆ T →
    (∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z) →
    (M.progressModel K (fun D => M.Low K D ∧ M.order D + R.mass W D ≤ K)
      (T ∩ U)).Reaches id P (P ∪ U)

omit [DecidableEq V] in
lemma exists_minimum_off (M : Medial I) (T X : Finset α) :
    ∃ U, AgreesOff T X U ∧ ∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z := by
  classical
  let family := (Finset.univ : Finset (Finset α)).filter fun U => AgreesOff T X U
  have hx : X ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => Iff.rfl⟩
  obtain ⟨U, hu, hmin⟩ := Finset.exists_min_image family M.order ⟨X, hx⟩
  have hxU := (Finset.mem_filter.mp hu).2
  exact ⟨U, hxU, fun Z hz => hmin Z
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU.trans hz⟩)⟩

omit [DecidableEq V] in
lemma minimum_deletion (hm : ∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z) :
    ∀ D ⊆ T, M.order U ≤ M.order (U \ D) := by
  intro D hd
  apply hm
  intro a ha
  have hn : a ∉ D := fun h => ha (hd h)
  simp [hn]

omit [DecidableEq V] in
lemma minimum_addition (hm : ∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z) :
    ∀ D ⊆ T, M.order U ≤ M.order (U ∪ D) := by
  intro D hd
  apply hm
  intro a ha
  have hn : a ∉ D := fun h => ha (hd h)
  simp [hn]

omit [DecidableEq V] in
lemma minimum_compl (hm : ∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z) :
    ∀ Z, AgreesOff T Uᶜ Z → M.order Uᶜ ≤ M.order Z := by
  intro Z hz
  have ha := hz.compl
  rw [compl_compl] at ha
  simpa only [M.compl] using (hm _ ha)

variable [DecidableRel G.Adj]

lemma PacketPassages.equivalent (h : M.PacketPassages R K W T)
    (hp : M.Low K P) (hu : M.Low K (P ∪ U)) (ht : U \ P ⊆ T)
    (hm : ∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z) :
    I.Equivalent K W P (P ∪ U) := by
  refine Incidence.equivalent_reaches (h P U hp hu ht hm) hp.boundary
    (fun _ _ _ ha => ha.1) ?_
  rintro B ⟨D, hs, _, _, hD⟩
  exact (R.cleared_easy ((Nat.add_le_add_right (M.boundary_le D) _).trans hD)).mono hs

lemma PacketPassages.to_minimum (h : M.PacketPassages R K W T)
    (hx : M.Low K X) (hu : AgreesOff T X U)
    (hm : ∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z) :
    I.Equivalent K W X U := by
  have hlow : M.Low K U := Nat.le_trans (hm X hu.symm) hx
  have hint : M.Low K (X ∩ U) := by
    have hcomp : AgreesOff T U (X ∪ U) := by
      intro a ha
      simp [hu a ha]
    have hs := M.submod X U
    have hl := hm _ hcomp
    unfold Low at *
    omega
  have hfirst : I.Equivalent K W Xᶜ (Xᶜ ∪ Uᶜ) := by
    apply h.equivalent hx.compl _ hu.compl.symm.diff (minimum_compl hm)
    rw [← Finset.compl_inter]
    exact hint.compl
  have hfirst' := hfirst.compl
  rw [compl_compl, Finset.compl_union, compl_compl, compl_compl] at hfirst'
  have hsub : U \ (X ∩ U) ⊆ T := by
    intro a ha
    obtain ⟨hau, han⟩ := Finset.mem_sdiff.mp ha
    exact hu.symm.diff (Finset.mem_sdiff.mpr ⟨hau, fun hax =>
      han (Finset.mem_inter.mpr ⟨hax, hau⟩)⟩)
  have heq : X ∩ U ∪ U = U := Finset.union_eq_right.mpr Finset.inter_subset_right
  have hsecond := h.equivalent hint (by rw [heq]; exact hlow) hsub hm
  rw [heq] at hsecond
  exact hfirst'.trans hsecond

theorem PacketPassages.agree (h : M.PacketPassages R K W T)
    (hx : M.Low K X) (hy : M.Low K Y) (ha : AgreesOff T X Y) :
    I.Equivalent K W X Y := by
  obtain ⟨U, hu, hm⟩ := M.exists_minimum_off T X
  exact (h.to_minimum hx hu hm).trans (h.to_minimum hy (ha.symm.trans hu) hm).symm

/-- The one-sided implication of the connected-pins lemma. -/
theorem PacketPassages.compare (h : M.PacketPassages R K W T)
    (hx : M.Low K X) (hy : M.Low K Y) (ht : X \ Y ⊆ T) :
    I.Implies K W X Y := by
  have himp (a : α) (ha : a ∉ T) : a ∈ X → a ∈ Y := by
    intro hax
    by_contra hay
    exact ha (ht (Finset.mem_sdiff.mpr ⟨hax, hay⟩))
  rcases hx.inter_or_union hy with hi | hu
  · have heq : AgreesOff T X (X ∩ Y) := by
      intro a ha
      rw [Finset.mem_inter]
      exact ⟨fun hax => ⟨hax, himp a ha hax⟩, And.left⟩
    exact (h.agree hx hi heq).1.trans
      (Incidence.implies_of_subset Finset.inter_subset_right (.inr hy.boundary))
  · have heq : AgreesOff T (X ∪ Y) Y := by
      intro a ha
      rw [Finset.mem_union]
      exact ⟨fun h => h.elim (himp a ha) id, Or.inr⟩
    exact (Incidence.implies_of_subset Finset.subset_union_left (.inl hx.boundary)).trans
      (h.agree hu hy heq).1

end Medial

end Planar.Tree
end

-- Planar.TreeNames
section
/-!
# Named low masks and the meaning of a mark

For each retained pin assignment the lower and upper masks specify an
interval. Its representative, the involution reversing bits, packet
passages and coverage of disks are inputs to this module. The proofs
below allow masks outside the interval on one side at a time.
-/

open SimpleGraph

namespace Planar.Tree.Medial

variable {V α N : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {R : I.Representatives} {W : Finset V}

/-- Data supplied by the packet construction for a fixed candidate.
The upper and lower bounds include the empty and universal assignments. -/
structure Names (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (N : Type*) where
  lower : N → Finset α
  upper : N → Finset α
  rep : N → Finset α
  bar : N → N
  involutive : Function.Involutive bar
  lower_le : ∀ n, lower n ⊆ rep n
  le_upper : ∀ n, rep n ⊆ upper n
  low : ∀ n, M.Low K (rep n)
  lower_bar : ∀ n, lower (bar n) = (upper n)ᶜ
  rep_bar : ∀ n, rep (bar n) = (rep n)ᶜ
  packets : ∀ n, M.PacketPassages R K W (upper n \ lower n)
  name : ∀ X, M.Low K X → (M.Disk X ∨ X = ∅ ∨ X = Finset.univ) →
    ∃ n, lower n ⊆ X ∧ X ⊆ upper n

namespace Names

variable {A : M.Names R K W N} {S T : Finset N} {X Y : Finset α} {n : N}

@[simp] lemma bar_bar (A : M.Names R K W N) (n : N) : A.bar (A.bar n) = n :=
  A.involutive n

lemma upper_bar (A : M.Names R K W N) (n : N) : A.upper (A.bar n) = (A.lower n)ᶜ := by
  have h := A.lower_bar (A.bar n)
  rw [bar_bar] at h
  rw [h, compl_compl]

def Direct (A : M.Names R K W N) (S : Finset N) (X : Finset α) : Prop :=
  M.Low K X ∧ ∃ n ∈ S, X ⊆ A.upper n

def Conflict (A : M.Names R K W N) (S : Finset N) : Prop :=
  ∃ n ∈ S, A.bar n ∈ S

def Initial (A : M.Names R K W N) (n : N) : Prop :=
  ∃ Z, A.lower n ⊆ Z ∧ 5 * M.order Z + 4 * R.mass W Z < 4 * (K + 1)

/-- The two consequences of saturation used for detecting progress. -/
structure Ready (A : M.Names R K W N) (S : Finset N) : Prop where
  init : ∀ n, A.Initial n → n ∈ S
  inherit_mark : ∀ n X, A.Direct S X → A.lower n ⊆ X → n ∈ S

lemma Direct.mono (h : A.Direct S X) (hs : S ⊆ T) : A.Direct T X := by
  obtain ⟨hl, n, hn, hx⟩ := h
  exact ⟨hl, n, hs hn, hx⟩

lemma Direct.subset (h : A.Direct S Y) (hs : X ⊆ Y) (hl : M.Low K X) : A.Direct S X := by
  obtain ⟨_, n, hn, hy⟩ := h
  exact ⟨hl, n, hn, hs.trans hy⟩

lemma Direct.rep (hn : n ∈ S) : A.Direct S (A.rep n) :=
  ⟨A.low n, n, hn, A.le_upper n⟩

lemma Ready.consistent (h : A.Ready S) (hc : ¬A.Conflict S) (X : Finset α)
    (hx : A.Direct S X) : ¬A.Direct S Xᶜ := by
  intro hy
  obtain ⟨_, n, hn, hu⟩ := hx
  refine hc ⟨n, hn, h.inherit_mark _ _ hy ?_⟩
  rw [A.lower_bar]
  exact compl_le_compl hu

lemma Ready.empty (h : A.Ready S) : A.Direct S ∅ := by
  have hl : M.Low K ∅ := by simp [Low, M.empty]
  obtain ⟨n, hn, hu⟩ := A.name ∅ hl (.inr (.inl rfl))
  exact ⟨hl, n, h.init n ⟨∅, hn, by simp [M.empty]⟩, hu⟩

omit [DecidableEq V] in
/-- The light half of a balanced split has mass at most the order. -/
lemma balanced_light (hb : R.Balanced M.order (pinLimit K) W)
    (hm : 2 * R.mass W X ≤ W.card) (ho : M.order X ≤ pinLimit K) :
    R.mass W X ≤ M.order X := by
  have hsum := R.mass_add_compl W X
  rcases hb X ho with h | h <;> omega

lemma Ready.easy (h : A.Ready S) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W) (X : Finset α) (hd : M.Disk X)
    (hm : 2 * R.mass W X ≤ W.card) (ho : M.order X ≤ pinLimit K) : A.Direct S X := by
  have hl : M.Low K X := ho.trans (pinLimit_le_lowLimit K)
  obtain ⟨n, hn, hu⟩ := A.name X hl (.inl hd)
  refine ⟨hl, n, h.init n ⟨X, hn, ?_⟩, hu⟩
  have hm' := balanced_light hb hm ho
  have ht := pinLimit_bound hk
  omega

lemma Ready.progress (h : A.Ready S) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W) (hc : ¬A.Conflict S)
    (ht : M.ExistenceTree R K W) : ∃ Z, M.Progress K (A.Direct S) Z :=
  progress_of_tree ht (h.easy hk hb) (h.consistent hc)

variable [DecidableRel G.Adj]

def Sound (A : M.Names R K W N) (S : Finset N) : Prop :=
  ∀ n ∈ S, I.Cleared K W (A.rep n)

lemma Sound.empty (A : M.Names R K W N) : A.Sound ∅ := by simp [Sound]

lemma Sound.union [DecidableEq N] (hs : A.Sound S) (ht : A.Sound T) : A.Sound (S ∪ T) := by
  intro n hn
  exact (Finset.mem_union.mp hn).elim (hs n) (ht n)

lemma Sound.insert [DecidableEq N] (hs : A.Sound S) (hn : I.Cleared K W (A.rep n)) :
    A.Sound (insert n S) := by
  intro m hm
  rcases Finset.mem_insert.mp hm with rfl | h
  · exact hn
  · exact hs m h

lemma from_upper (A : M.Names R K W N) (hx : M.Low K X) (hu : X ⊆ A.upper n) :
    I.Implies K W X (A.rep n) := by
  apply (A.packets n).compare hx (A.low n)
  intro a ha
  obtain ⟨hx', hn⟩ := Finset.mem_sdiff.mp ha
  exact Finset.mem_sdiff.mpr ⟨hu hx', fun hl => hn (A.lower_le n hl)⟩

lemma to_lower (A : M.Names R K W N) (hx : M.Low K X) (hl : A.lower n ⊆ X) :
    I.Implies K W (A.rep n) X := by
  apply (A.packets n).compare (A.low n) hx
  intro a ha
  obtain ⟨ha', hx'⟩ := Finset.mem_sdiff.mp ha
  exact Finset.mem_sdiff.mpr ⟨A.le_upper n ha', fun hn => hx' (hl hn)⟩

lemma equivalent_rep (A : M.Names R K W N) (hx : M.Low K X) (hl : A.lower n ⊆ X)
    (hu : X ⊆ A.upper n) : I.Equivalent K W X (A.rep n) :=
  ⟨A.from_upper hx hu, A.to_lower hx hl⟩

lemma Initial.cleared (h : A.Initial n) : I.Cleared K W (A.rep n) := by
  obtain ⟨Z, hz, hm⟩ := h
  have hl : M.Low K Z := by unfold Low lowLimit; omega
  apply (A.to_lower hl hz).cleared
  have hb := M.boundary_le Z
  exact R.cleared_easy (by omega)

lemma Sound.cleared (h : A.Sound S) (X : Finset α) (hd : A.Direct S X) :
    I.Cleared K W X := by
  obtain ⟨hl, n, hn, hu⟩ := hd
  exact (A.from_upper hl hu).cleared (h n hn)

lemma Sound.inherit_mark (h : A.Sound S) (hd : A.Direct S X) (hl : A.lower n ⊆ X) :
    I.Cleared K W (A.rep n) :=
  (A.to_lower hd.1 hl).cleared (h.cleared X hd)

lemma Sound.conflict (hs : A.Sound S) (h : A.Conflict S) : Candidate G K W := by
  obtain ⟨n, hn, hm⟩ := h
  have hc := hs (A.bar n) hm
  rw [A.rep_bar] at hc
  exact (hs n hn).conflict hc

end Names

end Planar.Tree.Medial
end

-- Planar.TreeRules
section
/-!
# Soundness of the cover and fork marking rules

The cover lemma works for a list of overlapping masks and permits
repetition. It only needs set coverage, so it applies to any assignment
of the source's zero pins to whole masks. For the fork rule it suffices
that the two supports cover the third and the mixed vertices fit in a bag.
-/

open SimpleGraph

namespace Planar.Tree

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {W : Finset V} {L : List (Finset α)} {X Y Z : Finset α}

namespace Incidence

variable [DecidableRel G.Adj]

/-- Replace or delete each entry. Copies of the target coalesce by monotonicity. -/
lemma Certified.collapse (h : I.Certified K W L)
    (hs : ∀ X ∈ L, I.Cleared K W X ∨ I.Implies K W X Y) :
    I.Certified K W [Y] := by
  have hc : I.Certified K W (L ++ [Y]) :=
    h.extend (fun _ hx => List.mem_append.mpr (.inl hx))
  clear h
  induction L with
  | nil => exact hc
  | cons X L ih =>
    refine ih (fun U hu => hs U (List.mem_cons_of_mem _ hu)) ?_
    rcases hs X List.mem_cons_self with hx | hx
    · exact hx.remove hc
    · refine (hx.replace hc).extend ?_
      intro U hu
      rcases List.mem_cons.mp hu with rfl | hu
      · simp
      · exact hu

/-- The two direct supports at a fork may overlap. -/
theorem Cleared.fork (hx : I.Cleared K W X) (hy : I.Cleared K W Y) (hz : Z ⊆ X ∪ Y)
    (hk : (I.boundary X ∪ I.boundary Y ∪ I.boundary Z).card ≤ K) :
    I.Cleared K W Z := by
  apply hy.remove
  apply hx.remove
  refine certified_cover ?_ ?_ hk
  · intro a
    by_cases ha : a ∈ Z
    · rcases Finset.mem_union.mp (hz ha) with hm | hm
      · exact ⟨X, by simp, hm⟩
      · exact ⟨Y, by simp, hm⟩
    · exact ⟨Zᶜ, by simp, Finset.mem_compl.mpr ha⟩
  · intro U hu
    simp at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · rw [boundary_compl]
      exact Finset.subset_union_right

end Incidence

namespace Medial

def joinMasks {β : Type*} [DecidableEq β] : List (Finset β) → Finset β
  | [] => ∅
  | X :: L => X ∪ joinMasks L

omit [Fintype α] in
lemma mem_joinMasks {a : α} : a ∈ joinMasks L ↔ ∃ X ∈ L, a ∈ X := by
  induction L with
  | nil => simp [joinMasks]
  | cons X L ih => simp [joinMasks, ih]

omit [DecidableEq V] in
lemma order_joinMasks (M : Medial I) (L : List (Finset α)) :
    M.order (joinMasks L) ≤ (L.map M.order).sum := by
  induction L with
  | nil => simp [joinMasks, M.empty]
  | cons X L ih =>
    have hs := M.submod X (joinMasks L)
    simp only [joinMasks, List.map_cons, List.sum_cons]
    omega

omit [DecidableEq V] in
lemma order_le_sum (M : Medial I) (hx : X ∈ L) :
    M.order X ≤ (L.map M.order).sum := by
  induction L with
  | nil => simp at hx
  | cons Y L ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact (ih hx).trans (Nat.le_add_left _ _)

omit [Fintype α] in
lemma boundary_joinMasks (I : Incidence G α) (L : List (Finset α)) :
    I.boundary (joinMasks L) ⊆ joinMasks (L.map I.boundary) := by
  induction L with
  | nil => simp [joinMasks]
  | cons X L ih =>
    exact (I.boundary_union _ _).trans (Finset.union_subset_union (Finset.Subset.refl _) ih)

lemma card_boundary_joinMasks (M : Medial I) (L : List (Finset α)) :
    (joinMasks (L.map I.boundary)).card ≤ (L.map M.order).sum := by
  induction L with
  | nil => simp [joinMasks]
  | cons X L ih =>
    simp only [List.map_cons, List.sum_cons, joinMasks]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (M.boundary_le X) ih)

variable [DecidableRel G.Adj]

/-- A residual mask followed by the covering masks always has a star certificate
when the sum of orders is affordable. -/
lemma certified_residual (M : Medial I) (hk : (L.map M.order).sum ≤ K) :
    I.Certified K W ((joinMasks L)ᶜ :: L) := by
  refine Incidence.certified_cover ?_ ?_ ((M.card_boundary_joinMasks L).trans hk)
  · intro a
    by_cases ha : a ∈ joinMasks L
    · obtain ⟨X, hx, he⟩ := mem_joinMasks.mp ha
      exact ⟨X, List.mem_cons_of_mem _ hx, he⟩
    exact ⟨_, List.mem_cons_self, Finset.mem_compl.mpr ha⟩
  · intro X hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [Incidence.boundary_compl]
      exact boundary_joinMasks _ _
    · intro v hv
      exact mem_joinMasks.mpr ⟨_, List.mem_map_of_mem hx, hv⟩

namespace Names

variable {N : Type*} {R : I.Representatives} {A : M.Names R K W N}
    {S : Finset N} {n : N}

def Admissible (A : M.Names R K W N) (S : Finset N) (n : N) (X : Finset α) : Prop :=
  ∃ m, (m ∈ S ∨ m = A.bar n) ∧ X ⊆ A.upper m

def Cover (A : M.Names R K W N) (S : Finset N) (n : N) : Prop :=
  ∃ m L, (m ∈ S ∨ m = A.bar n) ∧ (A.upper m)ᶜ ⊆ joinMasks L ∧
    (L.map M.order).sum ≤ lowLimit K ∧ ∀ X ∈ L, A.Admissible S n X

def ForkRule (A : M.Names R K W N) (S : Finset N) (n : N) : Prop :=
  ∃ X Y Z, A.Direct S X ∧ A.Direct S Y ∧ M.Low K Z ∧ A.lower n ⊆ Z ∧ Z ⊆ X ∪ Y ∧
    (I.boundary X ∪ I.boundary Y ∪ I.boundary Z).card ≤ K

lemma Sound.admissible (hs : A.Sound S) (hx : M.Low K X) (ha : A.Admissible S n X) :
    I.Cleared K W X ∨ I.Implies K W X (A.rep n)ᶜ := by
  obtain ⟨m, hm, hu⟩ := ha
  rcases hm with hm | rfl
  · exact .inl (hs.cleared _ ⟨hx, m, hm, hu⟩)
  · rw [← A.rep_bar]
    exact .inr (A.from_upper hx hu)

theorem Sound.cover (hs : A.Sound S) (h : A.Cover S n) : I.Cleared K W (A.rep n) := by
  obtain ⟨m, L, hm, hc, hk, ha⟩ := h
  have hl : M.Low K (joinMasks L) := (M.order_joinMasks L).trans hk
  refine (M.certified_residual (W := W) (hk.trans (lowLimit_le K))).collapse ?_
  intro X hx
  rcases List.mem_cons.mp hx with rfl | hx
  · apply hs.admissible hl.compl
    refine ⟨m, hm, ?_⟩
    simpa only [compl_compl] using compl_le_compl hc
  · exact hs.admissible ((M.order_le_sum hx).trans hk) (ha X hx)

theorem Sound.fork (hs : A.Sound S) (h : A.ForkRule S n) : I.Cleared K W (A.rep n) := by
  obtain ⟨X, Y, Z, hx, hy, hl, hz, hc, hk⟩ := h
  exact (A.to_lower hl hz).cleared ((hs.cleared _ hx).fork (hs.cleared _ hy) hc hk)

omit [DecidableRel G.Adj] in
lemma cover_of_direct (h : A.Direct S X) (hl : A.lower n ⊆ X) : A.Cover S n := by
  obtain ⟨ho, m, hm, hu⟩ := h
  refine ⟨A.bar n, [X], .inr rfl, ?_, ?_, ?_⟩
  · simpa [upper_bar, joinMasks] using hl
  · simpa only [List.map_singleton, List.sum_singleton, Low] using ho
  · intro Y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨m, .inl hm, hu⟩

end Names
end Medial
end Planar.Tree
end

-- Planar.TreeExterior
section
/-!
# Components and exterior components of the medial graph

For half the size of an ordinary edge cut, orders add on disjoint
sets with no edges between them. From this identity we get a
partition of any mask into connected components with total order
unchanged. The connectivity of the complement of an exterior
component only uses connectivity of the ambient graph and the mask.
-/

open SimpleGraph

namespace Planar.Tree

namespace Component

variable {α : Type*} [DecidableEq α] {H : SimpleGraph α} {X C D : Finset α}

lemma apart_rest (hc : Component H X C) : Apart H C (X \ C) := by
  refine ⟨Finset.disjoint_sdiff, ?_⟩
  intro x hx y hy he
  obtain ⟨hy', hyc⟩ := Finset.mem_sdiff.mp hy
  exact hyc (hc.closed _ hx _ hy' he)

lemma rest_smaller (hc : Component H X C) : (X \ C).card < X.card := by
  obtain ⟨x, hx⟩ := hc.nonempty
  apply Finset.card_lt_card
  refine ⟨Finset.sdiff_subset, fun h => ?_⟩
  exact (Finset.mem_sdiff.mp (h (hc.subset hx))).2 hx

lemma in_rest_of_ne (hc : Component H X C) (hd : Component H X D) (hne : C ≠ D) :
    Component H (X \ C) D := by
  refine ⟨?_, hd.connected, fun x hx y hy => hd.closed x hx y (Finset.mem_sdiff.mp hy).1⟩
  intro x hx
  exact Finset.mem_sdiff.mpr ⟨hd.subset hx, fun hx' => hne (hc.unique hd hx' hx)⟩

variable [Fintype α]

lemma exterior_subset (hd : Component H Xᶜ D) : X ⊆ Dᶜ :=
  fun _ hx => Finset.mem_compl.mpr (fun hm => Finset.mem_compl.mp (hd.subset hm) hx)

/-- Every component outside a connected mask has connected complement. -/
lemma exterior_connected (hd : Component H Xᶜ D) (ha : H.Connected)
    (hx : (H.induce (X : Set α)).Connected) : (H.induce (Dᶜ : Finset α)).Connected := by
  classical
  obtain ⟨x, hxm⟩ : X.Nonempty := (induce_connected_iff_walks.mp hx).1
  let C := componentFrom H Dᶜ x
  have hc : Component H Dᶜ C := componentFrom_spec H (hd.exterior_subset hxm)
  have hxc : x ∈ C := mem_componentFrom H (hd.exterior_subset hxm)
  have hsub : X ⊆ C := hc.contains hd.exterior_subset hx hxm hxc
  have hprop : ∀ y, y ∈ D ∨ y ∈ C := by
    intro y
    refine connected_propagate (H.induceUnivIso.connected_iff.mpr ha)
      (fun z => z ∈ D ∨ z ∈ C) ?_ (Set.mem_univ x) (.inr hxc) y (Set.mem_univ y)
    intro a _ b _ he hm
    rcases hm with hm | hm
    · by_cases hb : b ∈ X
      · exact .inr (hsub hb)
      exact .inl (hd.closed _ hm _ (Finset.mem_compl.mpr hb) he)
    · by_cases hb : b ∈ D
      · exact .inl hb
      exact .inr (hc.closed _ hm _ (Finset.mem_compl.mpr hb) he)
  have heq : C = Dᶜ := Finset.Subset.antisymm hc.subset
    (fun y hy => (hprop y).resolve_left (Finset.mem_compl.mp hy))
  rw [← heq]
  exact hc.connected

end Component

namespace Medial

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {X C D : Finset α}

/-- The two extra properties used to pass from progress to new names. -/
structure Coherent (M : Medial I) : Prop where
  connected : M.graph.Connected
  add : ∀ X Y, Apart M.graph X Y → M.order (X ∪ Y) = M.order X + M.order Y

namespace Coherent

lemma remove (h : M.Coherent) (hc : Component M.graph X C) :
    M.order C + M.order (X \ C) = M.order X := by
  rw [← h.add _ _ hc.apart_rest, Finset.union_sdiff_of_subset hc.subset]

lemma order_le (h : M.Coherent) (hc : Component M.graph X C) : M.order C ≤ M.order X :=
  (Nat.le_add_right _ _).trans_eq (h.remove hc)

lemma low (h : M.Coherent) (hx : M.Low K X) (hc : Component M.graph X C) : M.Low K C :=
  (h.order_le hc).trans hx

lemma pair_le (h : M.Coherent) (hc : Component M.graph X C)
    (hd : Component M.graph X D) (hne : C ≠ D) : M.order C + M.order D ≤ M.order X :=
  (Nat.add_le_add_left (h.order_le (hc.in_rest_of_ne hd hne)) _).trans_eq (h.remove hc)

lemma small_other (h : M.Coherent) (hx : M.Low K X) (hc : Component M.graph X C)
    (hd : Component M.graph X D) (hne : C ≠ D) (ho : pinLimit K < M.order C) :
    M.order D ≤ pinLimit K := by
  have hp := h.pair_le hc hd hne
  unfold Low at hx
  unfold pinLimit at *
  omega

lemma disk (h : M.Coherent) (hx : (M.graph.induce (X : Set α)).Connected)
    (hd : Component M.graph Xᶜ D) : M.Disk D :=
  ⟨hd.connected, hd.exterior_connected h.connected hx⟩

/-- An exact sum of component orders, with a list of the components
usable directly by the covering rule. -/
theorem partition (h : M.Coherent) (X : Finset α) :
    ∃ L, joinMasks L = X ∧ (L.map M.order).sum = M.order X ∧
      ∀ C ∈ L, Component M.graph X C := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨[], by simp [joinMasks, M.empty]⟩
  let C := componentFrom M.graph X x
  have hc : Component M.graph X C := componentFrom_spec M.graph hx
  obtain ⟨L, hl, hs, hd⟩ := h.partition (X \ C)
  refine ⟨C :: L, ?_, ?_, ?_⟩
  · rw [joinMasks, hl, Finset.union_sdiff_of_subset hc.subset]
  · rw [List.map_cons, List.sum_cons, hs, h.remove hc]
  · intro D hD
    rcases List.mem_cons.mp hD with rfl | hD
    · exact hc
    · exact hc.of_sdiff (hd _ hD)
termination_by X.card
decreasing_by exact hc.rest_smaller

end Coherent

namespace Names

variable [DecidableEq V] {N : Type*} {R : I.Representatives} {W : Finset V}
    {A : M.Names R K W N} {S : Finset N} {n : N}

lemma Direct.component (h : A.Direct S X) (hm : M.Coherent) (hc : Component M.graph X C) :
    A.Direct S C := h.subset hc.subset (hm.low h.1 hc)

lemma cover_of_components (hm : M.Coherent) (hx : M.Low K X)
    (hd : ∀ C, Component M.graph X C → A.Direct S C) (hs : A.lower n ⊆ X) :
    A.Cover S n := by
  obtain ⟨L, hl, hsum, hc⟩ := hm.partition X
  refine ⟨A.bar n, L, .inr rfl, ?_, hsum.le.trans hx, ?_⟩
  · rw [A.upper_bar, compl_compl, hl]
    exact hs
  · intro C hC
    obtain ⟨_, m, hm, hu⟩ := hd C (hc _ hC)
    exact ⟨m, .inl hm, hu⟩

end Names
end Medial
end Planar.Tree
end

-- Planar.TreeExtend
section
/-!
# A successful progress query strictly enlarges the marked set

Take a component of the endpoint that is not direct. All but at most
one of its exterior components are direct, by balance and initialization.
After filling these components we obtain a low disk or the universal
mask. Any name for this mask is new. Its representative is cleared by
a residual star certificate and the passage to the endpoint.
-/

open SimpleGraph

namespace Planar.Tree.Medial.Names

variable {V α N : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {R : I.Representatives} {W : Finset V} {A : M.Names R K W N}
    {S : Finset N} {Z C D : Finset α} {n : N}

lemma Ready.exterior_large (h : A.Ready S) (hm : M.Coherent) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W)
    (hc : (M.graph.induce (C : Set α)).Connected) (hl : M.Low K C) (hn : ¬A.Direct S C)
    (hd : Component M.graph Cᶜ D) (hu : ¬A.Direct S D) : pinLimit K < M.order D := by
  by_contra! ho
  have hdisk := hm.disk hc hd
  by_cases hlight : 2 * R.mass W D ≤ W.card
  · exact hu (h.easy hk hb D hdisk hlight ho)
  have hsum := R.mass_add_compl W D
  have hl' : 2 * R.mass W Dᶜ ≤ W.card := by omega
  have ho' : M.order Dᶜ ≤ pinLimit K := by rwa [M.compl]
  exact hn ((h.easy hk hb Dᶜ hdisk.compl hl' ho').subset hd.exterior_subset hl)

/-- The data used to choose a new mark after a positive query. If
there is no exceptional exterior component, `D` is the empty mask. -/
structure Extension (A : M.Names R K W N) (S : Finset N) (Z : Finset α) (n : N) : Prop where
  witness : ∃ C D, Component M.graph Z C ∧ ¬A.Direct S C ∧
    (D = ∅ ∨ Component M.graph Cᶜ D) ∧
    (∀ E, Component M.graph Cᶜ E → E ≠ D → A.Direct S E) ∧
    A.lower n ⊆ Dᶜ ∧ Dᶜ ⊆ A.upper n

lemma Ready.exists_extension (h : A.Ready S) (hm : M.Coherent) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W) (hp : M.Progress K (A.Direct S) Z) :
    ∃ n, A.Extension S Z n := by
  obtain ⟨C, hc, hn⟩ := hp.missing
  have hl := hm.low hp.low hc
  have hex := fun {D : Finset α} =>
    h.exterior_large (D := D) hm hk hb hc.connected hl hn
  by_cases he : ∃ D, Component M.graph Cᶜ D ∧ ¬A.Direct S D
  · obtain ⟨D, hd, hu⟩ := he
    obtain ⟨n, hl', hu'⟩ := A.name Dᶜ (hm.low hl.compl hd).compl
      (.inl (hm.disk hc.connected hd).compl)
    refine ⟨n, ⟨C, D, hc, hn, .inr hd, ?_, hl', hu'⟩⟩
    intro E hE hne
    by_contra huE
    exact (not_lt.mpr (hm.small_other hl.compl hd hE hne.symm (hex hd hu))) (hex hE huE)
  · have hl' : M.Low K Finset.univ := by simp [Low]
    obtain ⟨n, _, hu'⟩ := A.name Finset.univ hl' (.inr (.inr rfl))
    refine ⟨n, ⟨C, ∅, hc, hn, .inl rfl, ?_, by simp, by simpa using hu'⟩⟩
    intro E hE _
    by_contra huE
    exact he ⟨E, hE, huE⟩

omit [DecidableEq V] in
lemma low_exterior (hm : M.Coherent) (hl : M.Low K C)
    (hd : D = ∅ ∨ Component M.graph Cᶜ D) : M.Low K D ∧ C ⊆ Dᶜ := by
  rcases hd with rfl | hd
  · simp [Low, M.empty]
  · exact ⟨hm.low hl.compl hd, hd.exterior_subset⟩

lemma Extension.fresh (h : A.Extension S Z n) (hm : M.Coherent)
    (hl : M.Low K Z) : n ∉ S := by
  intro hn
  obtain ⟨C, D, hc, hu, hd, _, _, hupper⟩ := h.witness
  have hl' := hm.low hl hc
  exact hu ⟨hl', n, hn, (low_exterior hm hl' hd).2.trans hupper⟩

variable [DecidableRel G.Adj]

lemma Sound.filled (h : A.Sound S) (hm : M.Coherent)
    (hl : M.Low K C) (hc : I.Cleared K W C)
    (hd : D = ∅ ∨ Component M.graph Cᶜ D)
    (ho : ∀ E, Component M.graph Cᶜ E → E ≠ D → A.Direct S E) :
    I.Cleared K W Dᶜ := by
  have hld := (low_exterior hm hl hd).1
  obtain ⟨L, heq, hsum, hcomp⟩ := hm.partition Cᶜ
  have hstar := M.certified_residual (W := W) (hsum.le.trans hl.compl.bound)
  rw [heq, compl_compl] at hstar
  unfold Incidence.Cleared
  rw [compl_compl]
  apply (hc.remove hstar).collapse
  intro E he
  by_cases ht : E = D
  · subst E
    exact .inr (Incidence.implies_self hld.boundary)
  exact .inl (h.cleared E (ho E (hcomp _ he) ht))

lemma Extension.cleared (h : A.Extension S Z n) (hm : M.Coherent) (hs : A.Sound S)
    (hp : M.Progress K (A.Direct S) Z) : I.Cleared K W (A.rep n) := by
  obtain ⟨C, D, hc, _, hd, ho, hl, _⟩ := h.witness
  have hsmall := hm.low hp.low hc
  have hclear := (hp.built.cleared hs.cleared).mono hc.subset
  exact (A.to_lower (low_exterior hm hsmall hd).1.compl hl).cleared
    (hs.filled hm hsmall hclear hd ho)

theorem Ready.more [DecidableEq N] (h : A.Ready S) (hm : M.Coherent) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W) (hs : A.Sound S) (hc : ¬A.Conflict S)
    (ht : M.ExistenceTree R K W) : ∃ n, n ∉ S ∧ A.Sound (insert n S) := by
  obtain ⟨Z, hp⟩ := h.progress hk hb hc ht
  obtain ⟨n, hn⟩ := h.exists_extension hm hk hb hp
  exact ⟨n, hn.fresh hm hp.low, hs.insert (hn.cleared hm hs hp)⟩

end Planar.Tree.Medial.Names
end

-- Planar.TreeIterative
section
/-!
# One-vertex iterative compression

Deleting one vertex cannot increase the maximum bag size. In the other
direction a decomposition on the smaller graph lifts to the same tree
on the full graph by inserting the deleted vertex in every bag. At
capacity `K`, this leaves only candidates of cardinality `K+1` to test.
One violation of the balance condition makes both sides small enough
to certify the candidate immediately.
-/

open SimpleGraph

universe u

namespace SimpleGraph.TreeDecomposition

variable {V U : Type u} {G : SimpleGraph V}

/-- Restrict to an induced subgraph, retaining the old tree. -/
noncomputable def pullback (D : G.TreeDecomposition) (f : U ↪ V) :
    (G.comap f).TreeDecomposition where
  ι := D.ι
  tree := D.tree
  isTree := D.isTree
  bag i := (D.bag i).preimage f f.injective.injOn
  vertex_mem v := by
    obtain ⟨i, hi⟩ := D.vertex_mem (f v)
    exact ⟨i, Finset.mem_preimage.mpr hi⟩
  edge_mem := by
    intro v w h
    obtain ⟨i, hi, hj⟩ := D.edge_mem (show G.Adj (f v) (f w) from h)
    exact ⟨i, Finset.mem_preimage.mpr hi, Finset.mem_preimage.mpr hj⟩
  connected v := by
    have he : {i | v ∈ (D.bag i).preimage f f.injective.injOn} =
        {i | f v ∈ D.bag i} := Set.ext fun _ => Finset.mem_preimage
    rw [he]
    exact D.connected (f v)

lemma pullback_card_le (D : G.TreeDecomposition) (f : U ↪ V) (i : D.ι) :
    ((D.pullback f).bag i).card ≤ (D.bag i).card := by
  rw [← Finset.card_map (f := f)]
  exact Finset.card_le_card (Finset.map_subset_iff_subset_preimage.mpr (Finset.Subset.refl _))

variable [DecidableEq V] {f : U ↪ V} {v : V}

/-- Restore one deleted vertex. This operation does not allocate new nodes. -/
def restore (D : (G.comap f).TreeDecomposition) (v : V) (cover : ∀ x ≠ v, ∃ a, f a = x) :
    G.TreeDecomposition where
  ι := D.ι
  tree := D.tree
  isTree := D.isTree
  bag i := insert v ((D.bag i).map f)
  vertex_mem x := by
    by_cases h : x = v
    · obtain ⟨i⟩ := D.nonempty
      exact ⟨i, Finset.mem_insert.mpr (.inl h)⟩
    obtain ⟨a, rfl⟩ := cover x h
    obtain ⟨i, hi⟩ := D.vertex_mem a
    exact ⟨i, Finset.mem_insert_of_mem ((Finset.mem_map' f).mpr hi)⟩
  edge_mem := by
    intro x y he
    by_cases hx : x = v
    · subst x
      obtain ⟨b, rfl⟩ := cover y he.ne.symm
      obtain ⟨i, hi⟩ := D.vertex_mem b
      exact ⟨i, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem ((Finset.mem_map' f).mpr hi)⟩
    obtain ⟨a, rfl⟩ := cover x hx
    by_cases hy : y = v
    · obtain ⟨i, hi⟩ := D.vertex_mem a
      exact ⟨i, Finset.mem_insert_of_mem ((Finset.mem_map' f).mpr hi),
        Finset.mem_insert.mpr (.inl hy)⟩
    obtain ⟨b, rfl⟩ := cover y hy
    obtain ⟨i, ha, hb⟩ := D.edge_mem (show (G.comap f).Adj a b from he)
    exact ⟨i, Finset.mem_insert_of_mem ((Finset.mem_map' f).mpr ha),
      Finset.mem_insert_of_mem ((Finset.mem_map' f).mpr hb)⟩
  connected x := by
    by_cases h : x = v
    · subst x
      have he : {i | v ∈ insert v ((D.bag i).map f)} = Set.univ := by ext; simp
      rw [he]
      exact D.tree.induceUnivIso.connected_iff.mpr D.isTree.connected
    obtain ⟨a, rfl⟩ := cover x h
    have he : {i | f a ∈ insert v ((D.bag i).map f)} = {i | a ∈ D.bag i} := by
      ext i
      simp [h]
    rw [he]
    exact D.connected a

lemma restore_card (D : (G.comap f).TreeDecomposition) (cover : ∀ x ≠ v, ∃ a, f a = x)
    (miss : ∀ a, f a ≠ v) (i : D.ι) :
    ((D.restore v cover).bag i).card = (D.bag i).card + 1 := by
  have h : v ∉ (D.bag i).map f := by
    intro hv
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hv
    exact miss a ha
  change (insert v ((D.bag i).map f)).card = _
  rw [Finset.card_insert_of_notMem h, Finset.card_map]

end SimpleGraph.TreeDecomposition

namespace Planar.Tree

lemma Small.comap {V U : Type u} {G : SimpleGraph V} {K : ℕ} (h : Small G K) (f : U ↪ V) :
    Small (G.comap f) K := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D.pullback f, fun i => (D.pullback_card_le f i).trans (hD i)⟩

section Balanced

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Incidence G α}
    {R : I.Representatives} {M : Medial I} {K lim : ℕ} {W : Finset V}

lemma candidate_of_unbalanced (hs : W.card ≤ K + 1)
    (h : ¬R.Balanced M.order lim W) : Candidate G K W := by
  obtain ⟨X, hx⟩ := Incidence.Representatives.exists_violation h
  obtain ⟨hl, hr, _⟩ := hx.sizes M.boundary_le
  exact Incidence.candidate_of_sides (X := X) (I := I)
    (.of_card_le (by omega)) (.of_card_le (by omega))

/-- Only tight and balanced bags of the coarse decomposition need a test. -/
theorem small_iff_tight_balanced (M : Medial I) (R : I.Representatives) (lim : ℕ)
    (D : G.TreeDecomposition) (hs : ∀ i, (D.bag i).card ≤ K + 1) :
    Small G K ↔ ∀ i, (D.bag i).card = K + 1 →
      R.Balanced M.order lim (D.bag i) → Candidate G K (D.bag i) := by
  rw [small_iff_candidates D]
  refine ⟨fun h i _ _ => h i, fun h i => ?_⟩
  rcases Nat.lt_or_eq_of_le (hs i) with hlo | heq
  · exact .of_card_le (by omega)
  by_cases hb : R.Balanced M.order lim (D.bag i)
  · exact h i heq hb
  exact candidate_of_unbalanced (hs i) hb

end Balanced

section Fin

variable {n K : ℕ} {G : SimpleGraph (Fin (n + 1))} {v : Fin (n + 1)}

open OMA.S_b2_tcs_0771

/-- Restriction of the drawing when taking an induced subgraph, with
the smaller vertex labels in increasing order. -/
lemma planar_comap_strictMono {m r : ℕ} {H : SimpleGraph (Fin m)} (h : IsPlanar H)
    {f : Fin r → Fin m} (hf : StrictMono f) : IsPlanar (H.comap f) := by
  obtain ⟨p, hp, γ, hi, havoids, hmeet⟩ := h
  let g : Edge (H.comap f) → Edge H := fun e =>
    ⟨(f e.val.1, f e.val.2), hf e.2.1, e.2.2⟩
  have hg : Function.Injective g := by
    intro e e' he
    exact Subtype.ext (Prod.ext (hf.injective (congrArg (fun x => x.val.1) he))
      (hf.injective (congrArg (fun x => x.val.2) he)))
  refine ⟨p ∘ f, hp.comp hf.injective, fun e => γ (g e), fun e => hi (g e), ?_, ?_⟩
  · rintro e s h0 h1 ⟨x, hx⟩
    exact havoids (g e) s h0 h1 ⟨f x, hx⟩
  · intro e e' he s t hst
    exact hmeet (g e) (g e') (fun hh => he (hg hh)) s t hst

/-- The smaller instance uses the order-preserving enumeration skipping `v`. -/
abbrev eraseVertex (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :=
  G.comap v.succAboveEmb

lemma planar_erase (h : IsPlanar G) (v : Fin (n + 1)) : IsPlanar (eraseVertex G v) :=
  planar_comap_strictMono h (Fin.strictMono_succAbove v)

def insertVertex (v : Fin (n + 1)) (D : (eraseVertex G v).TreeDecomposition) :
    G.TreeDecomposition :=
  D.restore v (fun _ hx => Fin.exists_succAbove_eq hx)

@[simp] lemma insertVertex_card (D : (eraseVertex G v).TreeDecomposition) (i : D.ι) :
    ((insertVertex v D).bag i).card = (D.bag i).card + 1 :=
  D.restore_card _ (Fin.succAbove_ne v) i

lemma Small.erase (h : Small G K) (v : Fin (n + 1)) : Small (eraseVertex G v) K :=
  h.comap v.succAboveEmb

/-- The smaller instance has a certificate which lifts to a coarse
decomposition with at most `n+1` nodes on `n+1` vertices. -/
theorem coarse_of_erase (h : Small (eraseVertex G v) K) :
    ∃ D : G.TreeDecomposition, (∀ i, (D.bag i).card ≤ K + 1) ∧ Nat.card D.ι ≤ n + 1 := by
  obtain ⟨D, hd, hc⟩ := h.bounded
  refine ⟨insertVertex v D, fun (i : D.ι) => ?_, ?_⟩
  · rw [insertVertex_card D i]
    exact Nat.add_le_add_right (hd i) _
  · rw [Fintype.card_fin] at hc
    exact hc

theorem small_iff_after_delete {α : Type*} [Fintype α] [DecidableEq α]
    [DecidableRel G.Adj] {I : Incidence G α} (M : Medial I) (R : I.Representatives)
    (D : (eraseVertex G v).TreeDecomposition) (hs : ∀ i, (D.bag i).card ≤ K) :
    Small G K ↔ ∀ i, (D.bag i).card = K →
      R.Balanced M.order (pinLimit K) ((insertVertex v D).bag i) →
      Candidate G K ((insertVertex v D).bag i) := by
  have ht (i : D.ι) : ((insertVertex v D).bag i).card ≤ K + 1 := by
    rw [insertVertex_card]
    exact Nat.add_le_add_right (hs i) _
  rw [small_iff_tight_balanced M R (pinLimit K) (insertVertex v D) ht]
  constructor
  · exact fun h i he => h i ((insertVertex_card D i).trans (congrArg (· + 1) he))
  · intro h i he
    exact h i (Nat.add_right_cancel ((insertVertex_card D i).symm.trans he))

end Fin

end Planar.Tree
end

-- Planar.TreeSearch
section
/-!
# The bounded search at a candidate

The loop takes functions for saturation, the progress query and choosing a
new name from a positive query. There are at most `card N + 1` scans. The
proof uses no enumeration of masks. It separates the local implication
from acceptance to a candidate certificate from the implication from an
existence tree to acceptance. Together these decide the graph from a
coarse decomposition with bags of cardinality at most `K+1`.
-/

open SimpleGraph

namespace Planar.Tree

/-- Data for a single search, separate from the specification of names.
This keeps the graph proofs out of the computation. -/
structure Scan (N α : Type*) where
  bar : N → N
  close : Finset N → Finset N
  query : Finset N → Option (Finset α)
  choose : Finset N → Finset α → N

namespace Scan

variable {V α N : Type*} [DecidableEq N]

def clash (p : Scan N α) (S : Finset N) : Bool :=
  decide (∃ n ∈ S, p.bar n ∈ S)

def run (p : Scan N α) : ℕ → Finset N → Bool
  | 0, _ => false
  | t + 1, S =>
    let T := p.close S
    if p.clash T then true
    else match p.query T with
      | none => false
      | some Z => p.run t (insert (p.choose T Z) T)

def accept [Fintype N] (p : Scan N α) : Bool :=
  p.run (Fintype.card N + 1) ∅

variable [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Incidence G α} {M : Medial I}
    {K : ℕ} {R : I.Representatives} {W : Finset V} {A : M.Names R K W N}
    {p : Scan N α} {S : Finset N}

/-- `closed` can include any extra consequences of the cover and fork rules
needed by the progress solver. Query correctness is needed only after
saturation and in the absence of a conflict. -/
structure Valid (p : Scan N α) (A : M.Names R K W N) (closed : Finset N → Prop) : Prop where
  bar : p.bar = A.bar
  inflation : ∀ S, S ⊆ p.close S
  sound : ∀ S, A.Sound S → A.Sound (p.close S)
  saturate : ∀ S, closed (p.close S)
  ready : ∀ S, closed S → A.Ready S
  none : ∀ S, closed S → ¬A.Conflict S → p.query S = none →
    ¬∃ Z, M.Progress K (A.Direct S) Z
  some : ∀ S Z, closed S → ¬A.Conflict S → p.query S = some Z →
    M.Progress K (A.Direct S) Z
  choose : ∀ S Z, closed S → ¬A.Conflict S → p.query S = Option.some Z →
    M.Progress K (A.Direct S) Z →
    A.Extension S Z (p.choose S Z)

variable {closed : Finset N → Prop}

lemma Valid.clash_iff (hp : p.Valid A closed) (S : Finset N) :
    p.clash S = true ↔ A.Conflict S := by
  simp [clash, hp.bar, Medial.Names.Conflict]

variable [Fintype N]

theorem Valid.iteration_spec (hp : p.Valid A closed) (hm : M.Coherent)
    (hk : 2040 ≤ K) (hb : R.Balanced M.order (pinLimit K) W)
    {t : ℕ} (ht : Fintype.card N < t + S.card) (hs : A.Sound S) :
    (p.run t S = true → Candidate G K W) ∧
      (M.ExistenceTree R K W → p.run t S = true) := by
  induction t generalizing S with
  | zero =>
    have hs' := Finset.card_le_univ S
    omega
  | succ t ih =>
    have hT := hp.sound S hs
    have hclosed := hp.saturate S
    by_cases hc : p.clash (p.close S) = true
    · exact ⟨fun _ => hT.conflict ((hp.clash_iff _).mp hc), fun _ => by simp [run, hc]⟩
    have hnc := mt (hp.clash_iff _).mpr hc
    cases hq : p.query (p.close S) with
    | none =>
      refine ⟨by simp [run, hc, hq], fun he => False.elim ?_⟩
      exact hp.none _ hclosed hnc hq ((hp.ready _ hclosed).progress hk hb hnc he)
    | some Z =>
      have hpr := hp.some _ _ hclosed hnc hq
      have he := hp.choose _ _ hclosed hnc hq hpr
      have hs' := hT.insert (he.cleared hm hT hpr)
      have hlt : Fintype.card N < t + (insert (p.choose (p.close S) Z) (p.close S)).card := by
        have hle := Finset.card_le_card (hp.inflation S)
        rw [Finset.card_insert_of_notMem (he.fresh hm hpr.low)]
        omega
      simpa only [run, hc, Bool.false_eq_true, ↓reduceIte, hq] using ih hlt hs'

theorem Valid.spec (hp : p.Valid A closed) (hm : M.Coherent)
    (hk : 2040 ≤ K) (hb : R.Balanced M.order (pinLimit K) W) :
    (p.accept = true → Candidate G K W) ∧ (M.ExistenceTree R K W → p.accept = true) :=
  hp.iteration_spec hm hk hb (t := Fintype.card N + 1) (S := ∅) (by simp) (.empty A)

end Scan

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Incidence G α} {M : Medial I}
    {K : ℕ} {R : I.Representatives} {W : Finset V}

/-- Local specification for a check at a bag. A yes answer is required
if the graph is small, and a yes answer must certify this candidate. -/
def Checks (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (W : Finset V) (b : Bool) : Prop :=
  (b = true → Candidate G K W) ∧ (Small G K → b = true)

lemma checks_of_scan {N : Type*} [Fintype N] [DecidableEq N]
    {A : M.Names R K W N} {p : Scan N α} {closed : Finset N → Prop}
    (hp : p.Valid A closed) (hm : M.Coherent) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W) (he : Small G K → M.ExistenceTree R K W) :
    Checks G K W p.accept :=
  ⟨(hp.spec hm hk hb).1, (hp.spec hm hk hb).2 ∘ he⟩

omit [DecidableRel G.Adj] [DecidableEq V] in
/-- At capacity `K+1` the balance condition for every mask is
equivalent to checking orders up to `K/2`. -/
lemma balanced_all_iff (hs : W.card ≤ K + 1) :
    (∀ X, R.mass W X ≤ M.order X ∨ R.mass W Xᶜ ≤ M.order X) ↔
      R.Balanced M.order (K / 2) W := by
  refine ⟨fun h X _ => h X, fun h X => ?_⟩
  by_cases ho : M.order X ≤ K / 2
  · exact h X ho
  have hm := R.mass_add_compl W X
  omega

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma balanced_pin (hs : W.card ≤ K + 1) (hb : R.Balanced M.order (K / 2) W) :
    R.Balanced M.order (pinLimit K) W :=
  fun X _ => (balanced_all_iff hs).mpr hb X

/-- A balanced-bag test gives a decision procedure at the coarse
decomposition. The small and unbalanced bags need no calls. -/
theorem small_iff_checks (M : Medial I) (R : I.Representatives)
    (D : G.TreeDecomposition) (hd : ∀ i, (D.bag i).card ≤ K + 1)
    (b : D.ι → Bool) (hc : ∀ i, (D.bag i).card = K + 1 →
      R.Balanced M.order (K / 2) (D.bag i) → Checks G K (D.bag i) (b i)) :
    Small G K ↔ ∀ i, (D.bag i).card = K + 1 →
      R.Balanced M.order (K / 2) (D.bag i) → b i = true := by
  refine ⟨fun hs i hi hb => (hc i hi hb).2 hs, fun h => ?_⟩
  apply (small_iff_tight_balanced M R (K / 2) D hd).mpr
  exact fun i hi hb => (hc i hi hb).1 (h i hi hb)

end Planar.Tree
end

-- Planar.TreeClosure
section
/-!
# Saturation and its interface with the progress query

Each round scans the names once, adding all successful names. This needs
only a soundness implication for the tests. For completeness, the cover
test must recognize assignments of whole pins and the fork test must
recognize three connected pairwise adjacent regions. These two properties
are recorded separately from soundness, so shortest-walk implementations
may accept further valid certificates.
-/

open SimpleGraph

namespace Planar.Tree

namespace Marking

variable {N : Type*} [Fintype N] [DecidableEq N]

def step (test : Finset N → N → Bool) (S : Finset N) : Finset N :=
  S ∪ Finset.univ.filter (test S · = true)

def rounds (test : Finset N → N → Bool) : ℕ → Finset N → Finset N
  | 0, S => S
  | k + 1, S => rounds test k (step test S)

def close (test : Finset N → N → Bool) (S : Finset N) : Finset N :=
  rounds test (Fintype.card N) S

variable {test : Finset N → N → Bool} {S : Finset N} {t : ℕ}

lemma le_step (test : Finset N → N → Bool) (S : Finset N) :
    S ⊆ step test S := Finset.subset_union_left

lemma le_rounds (test : Finset N → N → Bool) (S : Finset N) (t : ℕ) :
    S ⊆ rounds test t S := by
  induction t generalizing S with
  | zero => exact Finset.Subset.refl _
  | succ t ih => exact (le_step test S).trans (ih _)

lemma rounds_fixed (h : step test S = S) (t : ℕ) : rounds test t S = S := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rounds, h, ih]

lemma stable (test : Finset N → N → Bool) (h : Fintype.card N ≤ t + S.card) :
    step test (rounds test t S) = rounds test t S := by
  induction t generalizing S with
  | zero =>
    change step test S = S
    symm
    apply Finset.eq_of_subset_of_card_le (le_step test S)
    have := Finset.card_le_univ (step test S)
    omega
  | succ t ih =>
    by_cases he : step test S = S
    · rw [rounds_fixed he, he]
    rw [rounds]
    apply ih
    have hl := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨le_step test S, Ne.symm he⟩)
    omega

lemma closed (test : Finset N → N → Bool) (S : Finset N) (n : N)
    (h : test (close test S) n = true) : n ∈ close test S := by
  have he : step test (close test S) = close test S :=
    stable test (Nat.le_add_right _ _)
  have hn : n ∈ step test (close test S) :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rwa [he] at hn

end Marking

namespace Medial

variable {V α N : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {X Y Z : Finset α} {R : I.Representatives} {W : Finset V}

def Touch (M : Medial I) (X Y : Finset α) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, M.graph.Adj x y

omit [DecidableEq V] in
lemma Touch.symm (h : M.Touch X Y) : M.Touch Y X := by
  obtain ⟨x, hx, y, hy, he⟩ := h
  exact ⟨y, hy, x, hx, he.symm⟩

/-- The geometric completeness condition of the fork test. -/
structure Triangle (M : Medial I) (K : ℕ) (X Y : Finset α) : Prop where
  disjoint : Disjoint X Y
  left : (M.graph.induce (X : Set α)).Connected
  right : (M.graph.induce (Y : Set α)).Connected
  outside : (M.graph.induce ((X ∪ Y)ᶜ : Finset α)).Connected
  xy : M.Touch X Y
  xo : M.Touch X (X ∪ Y)ᶜ
  yo : M.Touch Y (X ∪ Y)ᶜ
  low : M.Low K (X ∪ Y)
  mixed : M.order X + M.order Y + M.order (X ∪ Y) ≤ 2 * K + 1

namespace Names

variable {A : M.Names R K W N} {S : Finset N} {n : N}

/-- The zero pins of each possible source. This interface needs only
connectivity and exact coverage of the forbidden region. -/
structure Pins (A : M.Names R K W N) where
  zero : N → List (Finset α)
  cover : ∀ m, joinMasks (zero m) = (A.upper m)ᶜ
  connected : ∀ m P, P ∈ zero m → (M.graph.induce (P : Set α)).Connected

/-- Each zero pin can be assigned as a whole to one of the masks.
The source and any target of the assignment may be the extra name. -/
def Pins.Assigned (P : A.Pins) (S : Finset N) (n : N) : Prop :=
  ∃ m, ∃ L : List (Finset α), (m ∈ S ∨ m = A.bar n) ∧ (∀ X ∈ P.zero m, ∃ Y ∈ L, X ⊆ Y) ∧
    (L.map M.order).sum ≤ lowLimit K ∧ ∀ X ∈ L, A.Admissible S n X

lemma Pins.Assigned.cover {P : A.Pins} (h : P.Assigned S n) : A.Cover S n := by
  obtain ⟨m, L, hm, ha, ho, hc⟩ := h
  refine ⟨m, L, hm, ?_, ho, hc⟩
  rw [← P.cover m]
  intro a ha'
  obtain ⟨X, hx, hax⟩ := mem_joinMasks.mp ha'
  obtain ⟨Y, hy, hs⟩ := ha X hx
  exact mem_joinMasks.mpr ⟨Y, hy, hs hax⟩

lemma Pins.assigned_of_parts (P : A.Pins) (hm : M.Coherent) {m : N}
    (hs : m ∈ S ∨ m = A.bar n) (hx : (A.upper m)ᶜ ⊆ X) (hl : M.Low K X)
    (ha : ∀ C, Component M.graph X C → A.Admissible S n C) : P.Assigned S n := by
  obtain ⟨L, heq, ho, hc⟩ := hm.partition X
  refine ⟨m, L, hs, ?_, ho.le.trans hl, fun C hC => ha C (hc C hC)⟩
  intro B hB
  have hconn := P.connected _ _ hB
  have hsub : B ⊆ X := by
    intro a hab
    apply hx
    rw [← P.cover m]
    exact mem_joinMasks.mpr ⟨B, hB, hab⟩
  obtain ⟨a, hab⟩ : B.Nonempty := (induce_connected_iff_walks.mp hconn).1
  have hax := hsub hab
  rw [← heq] at hax
  obtain ⟨C, hC, hac⟩ := mem_joinMasks.mp hax
  exact ⟨C, hC, (hc C hC).contains hsub hconn hab hac⟩

/-- A semantic description of the consequences of saturation. -/
structure Closed (A : M.Names R K W N) (S : Finset N) : Prop where
  init : ∀ n, A.Initial n → n ∈ S
  parts : ∀ n m X, (m ∈ S ∨ m = A.bar n) → (A.upper m)ᶜ ⊆ X → M.Low K X →
    (∀ C, Component M.graph X C → A.Admissible S n C) → n ∈ S
  triangle : ∀ n X Y, A.Direct S X → A.Direct S Y → M.Triangle K X Y →
    A.lower n ⊆ X ∪ Y → n ∈ S

lemma Closed.all_components (h : A.Closed S) (hl : M.Low K X)
    (hc : ∀ C, Component M.graph X C → A.Direct S C) (hsub : A.lower n ⊆ X) :
    n ∈ S := by
  refine h.parts n (A.bar n) X (.inr rfl) ?_ hl ?_
  · rw [A.upper_bar, compl_compl]
    exact hsub
  · intro C hC
    obtain ⟨_, m, hm, hu⟩ := hc C hC
    exact ⟨m, .inl hm, hu⟩

lemma Closed.ready (h : A.Closed S) (hm : M.Coherent) : A.Ready S :=
  ⟨h.init, fun _ _ hd hs => h.all_components hd.1 (fun _ hc => hd.component hm hc) hs⟩

lemma Closed.mark_iff (h : A.Closed S) (hm : M.Coherent) (hl : M.Low K X)
    (hlower : A.lower n ⊆ X) (hupper : X ⊆ A.upper n) : n ∈ S ↔ A.Direct S X :=
  ⟨fun hn => ⟨hl, n, hn, hupper⟩, fun hd => (h.ready hm).inherit_mark n X hd hlower⟩

variable [DecidableEq N] [Fintype N] [DecidableRel G.Adj]

/-- The properties of the actual tests. The distinction between
soundness and completeness allows more witnesses on the soundness side. -/
structure Tests (P : A.Pins) (test : Finset N → N → Bool) : Prop where
  witness : ∀ S n, test S n = true → A.Initial n ∨ A.Cover S n ∨ A.ForkRule S n
  init : ∀ S n, A.Initial n → test S n = true
  cover : ∀ S n, P.Assigned S n → test S n = true
  fork : ∀ S n X Y, A.Direct S X → A.Direct S Y → M.Triangle K X Y →
    A.lower n ⊆ X ∪ Y → test S n = true

variable {P : A.Pins} {test : Finset N → N → Bool}

lemma Tests.sound_step (ht : Tests P test) (hs : A.Sound S) : A.Sound (Marking.step test S) := by
  intro n hn
  rcases Finset.mem_union.mp hn with hn | hn
  · exact hs n hn
  rcases ht.witness S n (Finset.mem_filter.mp hn).2 with hi | hc | hf
  · exact hi.cleared
  · exact hs.cover hc
  · exact hs.fork hf

lemma Tests.sound_close (ht : Tests P test) (hs : A.Sound S) : A.Sound (Marking.close test S) := by
  suffices ∀ t, A.Sound (Marking.rounds test t S) from this _
  intro t
  induction t generalizing S with
  | zero => exact hs
  | succ t ih => exact ih (ht.sound_step hs)

omit [DecidableRel G.Adj] in
lemma Tests.closed (ht : Tests P test) (hm : M.Coherent) (S : Finset N) :
    A.Closed (Marking.close test S) := by
  refine ⟨fun n hi => Marking.closed _ _ _ (ht.init _ n hi), ?_, ?_⟩
  · intro n m X hs hx hl ha
    exact Marking.closed _ _ _ (ht.cover _ n (P.assigned_of_parts hm hs hx hl ha))
  · intro n X Y hx hy ht' hs
    exact Marking.closed _ _ _ (ht.fork _ n X Y hx hy ht' hs)

/-- Assemble the executable scan from its three remaining routines. -/
theorem Tests.valid (ht : Tests P test) (hm : M.Coherent) (p : Scan N α)
    (hb : p.bar = A.bar) (hclose : p.close = Marking.close test)
    (hn : ∀ S, A.Closed S → ¬A.Conflict S → p.query S = none →
      ¬∃ Z, M.Progress K (A.Direct S) Z)
    (hy : ∀ S Z, A.Closed S → ¬A.Conflict S → p.query S = some Z →
      M.Progress K (A.Direct S) Z)
    (hp : ∀ S Z, A.Closed S → ¬A.Conflict S → p.query S = some Z →
      M.Progress K (A.Direct S) Z →
      A.Extension S Z (p.choose S Z)) :
    p.Valid A A.Closed := by
  refine ⟨hb, ?_, ?_, ?_, fun _ hs => hs.ready hm, hn, hy, hp⟩
  · intro S
    rw [hclose]
    exact Marking.le_rounds _ _ _
  · intro S h
    rw [hclose]
    exact ht.sound_close h
  · intro S
    rw [hclose]
    exact ht.closed hm S

end Names
end Medial
end Planar.Tree
end

-- Planar.TreeCoverTest
section
/-!
# Testing a cover by minimum cuts on unions of whole pins

For a fixed source, try all groupings of its zero pins. A group costs
one constrained minimum cut per allowable upper mask. The remaining
subproblem depends only on the unassigned pins and the remaining budget.
This direct bounded enumeration uses no subsets of the ambient site set.
-/

namespace Planar.Tree.Medial.CoverTest

variable {α : Type*} [DecidableEq α] {cost : Finset α → Finset α → ℕ}
    {ord : Finset α → ℕ} {u t d : ℕ} {X Y : Finset α}
    {us ps L : List (Finset α)}

/-- Infeasible intervals are assigned a cost strictly larger than `u`.
Cut witnesses only matter up to that ceiling. -/
structure Cuts (ord : Finset α → ℕ) (u : ℕ) (cost : Finset α → Finset α → ℕ) : Prop where
  lower : ∀ X U Y, X ⊆ Y → Y ⊆ U → cost X U ≤ ord Y
  witness : ∀ X U, cost X U ≤ u → ∃ Y, X ⊆ Y ∧ Y ⊆ U ∧ ord Y ≤ cost X U

def best (cost : Finset α → Finset α → ℕ) (u : ℕ) (X : Finset α) :
    List (Finset α) → ℕ
  | [] => u + 1
  | U :: us => min (cost X U) (best cost u X us)

omit [DecidableEq α] in
lemma Cuts.best_le (hc : Cuts ord u cost) (hx : X ⊆ Y)
    (hy : ∃ U ∈ us, Y ⊆ U) : best cost u X us ≤ ord Y := by
  induction us with
  | nil => simp at hy
  | cons U us ih =>
    obtain ⟨B, hb, hs⟩ := hy
    rw [best]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (min_le_left _ _).trans (hc.lower _ _ _ hx hs)
    · exact (min_le_right _ _).trans (ih ⟨B, hb, hs⟩)

omit [DecidableEq α] in
lemma Cuts.best_witness (hc : Cuts ord u cost) (hb : best cost u X us ≤ u) :
    ∃ Y, X ⊆ Y ∧ (∃ U ∈ us, Y ⊆ U) ∧ ord Y ≤ best cost u X us := by
  induction us with
  | nil => simp [best] at hb
  | cons U us ih =>
    rw [best] at hb ⊢
    rcases le_total (cost X U) (best cost u X us) with h | h
    · rw [min_eq_left h] at hb ⊢
      obtain ⟨Y, hx, hy, ho⟩ := hc.witness _ _ hb
      exact ⟨Y, hx, ⟨U, List.mem_cons_self, hy⟩, ho⟩
    · rw [min_eq_right h] at hb ⊢
      obtain ⟨Y, hx, ⟨B, hm, hy⟩, ho⟩ := ih hb
      exact ⟨Y, hx, ⟨B, List.mem_cons_of_mem _ hm, hy⟩, ho⟩

/-- All assigned pins fit in the selected masks and all selected masks
fit in one of the eligible upper masks. Neither list has to be disjoint. -/
def Feasible (ord : Finset α → ℕ) (us ps : List (Finset α)) (t : ℕ) : Prop :=
  ∃ L : List (Finset α), (∀ X ∈ ps, ∃ Y ∈ L, X ⊆ Y) ∧
    (L.map ord).sum ≤ t ∧ ∀ Y ∈ L, ∃ U ∈ us, Y ⊆ U

omit [DecidableEq α] in
lemma feasible_empty (ord : Finset α → ℕ) (us : List (Finset α)) (t : ℕ) :
    Feasible ord us [] t :=
  ⟨[], by simp⟩

def rest (ps J : List (Finset α)) : List (Finset α) :=
  ps.filter (fun X => decide (X ∉ J))

lemma rest_le (ps J : List (Finset α)) : (rest ps J).length ≤ ps.length :=
  List.length_filter_le _ _

def solve (cost : Finset α → Finset α → ℕ) (u : ℕ) (us : List (Finset α)) :
    ℕ → List (Finset α) → ℕ → Bool
  | 0, ps, _ => ps.isEmpty
  | _ + 1, [], _ => true
  | d + 1, X :: ps, t =>
    ps.sublists.any fun J =>
      let price := best cost u (joinMasks (X :: J)) us
      decide (price ≤ t) && solve cost u us d (rest ps J) (t - price)

lemma Feasible.cons {J : List (Finset α)} (hc : Cuts ord u cost)
    (hu : t ≤ u) (ht : best cost u (joinMasks (X :: J)) us ≤ t)
    (hr : Feasible ord us (rest ps J) (t - best cost u (joinMasks (X :: J)) us)) :
    Feasible ord us (X :: ps) t := by
  obtain ⟨Y, hy, hb, ho⟩ := hc.best_witness (ht.trans hu)
  obtain ⟨L, hl, hs, hL⟩ := hr
  refine ⟨Y :: L, ?_, ?_, ?_⟩
  · intro P hp
    by_cases hm : P ∈ X :: J
    · exact ⟨Y, List.mem_cons_self, fun _ ha =>
        hy (mem_joinMasks.mpr ⟨P, hm, ha⟩)⟩
    · have hp' : P ∈ rest ps J := by
        simp only [rest, List.mem_filter, decide_eq_true_eq, List.mem_cons] at *
        tauto
      obtain ⟨U, hU, hsub⟩ := hl P hp'
      exact ⟨U, List.mem_cons_of_mem _ hU, hsub⟩
  · rw [List.map_cons, List.sum_cons]
    omega
  · intro B hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hb
    · exact hL _ hm

lemma Feasible.split (h : Feasible ord us (X :: ps) t) (hc : Cuts ord u cost) :
    ∃ J ∈ ps.sublists, best cost u (joinMasks (X :: J)) us ≤ t ∧
      Feasible ord us (rest ps J) (t - best cost u (joinMasks (X :: J)) us) := by
  obtain ⟨L, hcov, ht, hbound⟩ := h
  obtain ⟨Y, hy, hx⟩ := hcov X List.mem_cons_self
  let J := ps.filter (fun P => decide (P ⊆ Y))
  have hj : J ∈ ps.sublists := List.mem_sublists.mpr (List.filter_sublist)
  have hs : joinMasks (X :: J) ⊆ Y := by
    intro a ha
    obtain ⟨P, hp, hap⟩ := mem_joinMasks.mp ha
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hx hap
    · exact of_decide_eq_true (List.mem_filter.mp hp).2 hap
  have hle := hc.best_le hs (hbound Y hy)
  obtain ⟨pre, post, hlist⟩ := List.mem_iff_append.mp hy
  subst L
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ht
  refine ⟨J, hj, by omega, pre ++ post, ?_, ?_, ?_⟩
  · intro P hp
    obtain ⟨hp', hn⟩ := List.mem_filter.mp hp
    have hny : ¬P ⊆ Y := fun hsub => of_decide_eq_true hn
      (List.mem_filter.mpr ⟨hp', decide_eq_true hsub⟩)
    obtain ⟨U, hU, hsub⟩ := hcov P (List.mem_cons_of_mem _ hp')
    refine ⟨U, ?_, hsub⟩
    simp only [List.mem_append, List.mem_cons] at hU ⊢
    rcases hU with hU | rfl | hU
    · exact .inl hU
    · exact False.elim (hny hsub)
    · exact .inr hU
  · rw [List.map_append, List.sum_append]
    omega
  · intro U hU
    apply hbound U
    simp only [List.mem_append, List.mem_cons] at hU ⊢
    tauto

theorem solve_iff (hc : Cuts ord u cost) (hu : t ≤ u) (hd : ps.length ≤ d) :
    solve cost u us d ps t = true ↔ Feasible ord us ps t := by
  induction d generalizing ps t with
  | zero =>
    have he : ps = [] := by simpa using hd
    subst ps
    exact ⟨fun _ => feasible_empty .., fun _ => rfl⟩
  | succ d ih =>
    cases ps with
    | nil => exact ⟨fun _ => feasible_empty .., fun _ => rfl⟩
    | cons X ps =>
      have hlen : ps.length ≤ d := Nat.le_of_succ_le_succ hd
      simp only [solve, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨J, _, hprice, hr⟩
        have hle := (rest_le ps J).trans hlen
        exact Feasible.cons hc hu hprice ((ih ((Nat.sub_le _ _).trans hu) hle).mp hr)
      · intro h
        obtain ⟨J, hj, hprice, hr⟩ := h.split hc
        exact ⟨J, hj, hprice,
          (ih ((Nat.sub_le _ _).trans hu) ((rest_le ps J).trans hlen)).mpr hr⟩

end Planar.Tree.Medial.CoverTest
end

-- Planar.MachineOrdinary
section
/-!
# Ordinary medial cuts with witnesses

The ordinary price is twice the order. The interval oracle returns the
selected set as well as a scalar cost. An inconsistent interval is
assigned a sentinel above the cover test's budget.
-/

namespace Planar.Stack
variable {X : Type} {x : X → Word} {A B : X → Type}
    {a : ∀ i, A i → Word} {b : ∀ i, B i → Word}

theorem Uniform.of_call {f : ∀ i, A i → Word}
    (body : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (v : ∀ j, A (arg j)),
      Can y (fun j => x (arg j)) → Can y (fun j => a (arg j) (v j)) →
      Can y (fun j => f (arg j) (v j))) : Uniform x a f := by
  have h := Can.refl (fun u : Σ i, A i => pair (x u.1) (a u.1 u.2))
  exact body Sigma.fst Sigma.snd h.fst h.snd

theorem Uniform₂.of_call {f : ∀ i, A i → B i → Word}
    (body : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
      (v : ∀ j, A (arg j)) (w : ∀ j, B (arg j)),
      Can y (fun j => x (arg j)) → Can y (fun j => a (arg j) (v j)) →
      Can y (fun j => b (arg j) (w j)) →
      Can y (fun j => f (arg j) (v j) (w j))) : Uniform₂ x a b f := by
  apply Uniform.of_call
  intro Y y arg v hx hv
  unfold prodCode at hv
  exact body arg (fun j => (v j).1) (fun j => (v j).2) hx hv.fst hv.snd

namespace Cut.Hyper
open Tree.Medial

variable {V : X → Type} (d : Domain x V) [∀ i, DecidableEq (V i)]
    {es : ∀ i, Demand.Edges (V i)} {t u : X → ℕ} {S : ∀ i, Finset (V i)}
    {ord : ∀ i, Finset (V i) → ℕ}

theorem ordinary (he : Can x (fun i => pack (edgeCode d i) (es i)))
    (ht : Can x (fun i => unary (t i))) :
    Can x (fun i => pack (demandCode d i) (Sweep.ordinary (es i) (t i))) := by
  let e := d.pull (fun u : Entry es => u.arg) (Can.outer x (edgeCode d) es)
  have hc := Can.item x (edgeCode d) es
  unfold edgeCode prodCode at hc
  apply he.mapList (B := fun i => Finset (V i) × ℕ) (demandCode d)
    (fun i a => ({a.1,a.2},t i))
  have hs := e.insert (a := fun u : Entry es => u.val.1) hc.fst
    (e.singleton (a := fun u : Entry es => u.val.2) hc.snd)
  exact hs.pair (ht.inEntry _ _)

theorem order (he : Can x (fun i => pack (edgeCode d i) (es i)))
    (real : ∀ i S, Sweep.cutSize (es i) S = 2 * (ord i S : ℤ))
    (hs : Can x (fun i => d.subsetCode i (S i))) :
    Can x (fun i => unary (ord i (S i))) := by
  have hd := ordinary d he (t := fun _ => 1) (Can.const x (unary 1))
  apply (cost d hd hs).div2.congr
  intro i
  change unary (Sweep.cutSize (es i) (S i)).toNat.div2 = _
  rw [real,Nat.div2_val]
  congr 1
  omega

theorem cuts [∀ i, Fintype (V i)]
    (he : Can x (fun i => pack (edgeCode d i) (es i)))
    (real : ∀ i S, Sweep.cutSize (es i) S = 2 * (ord i S : ℤ))
    (hu : Can x (fun i => unary (u i))) :
    ∃ (m : ∀ i, Finset (V i) → Finset (V i) → Finset (V i))
      (c : ∀ i, Finset (V i) → Finset (V i) → ℕ),
      Uniform₂ x d.subsetCode d.subsetCode (fun i L U => d.subsetCode i (m i L U)) ∧
      Uniform₂ x d.subsetCode d.subsetCode (fun i L U => unary (c i L U)) ∧
      ∀ i, CoverTest.Cuts (ord i) (u i) (c i) ∧ ∀ L U, c i L U ≤ u i →
        L ⊆ m i L U ∧ m i L U ⊆ U ∧ ord i (m i L U) ≤ c i L U := by
  have hd := ordinary d he (t := fun _ => 1) (Can.const x (unary 1))
  obtain ⟨m,hm,ok⟩ := rawFamily d hd
  let c := fun i (L U : Finset (V i)) => if L ⊆ U then ord i (m i L U) else u i + 1
  refine ⟨m,c,hm,Uniform₂.of_call ?_,?_⟩
  · intro Y y arg L U hx hl hr
    let e := d.pull arg hx
    have hc := order e (es := fun j => es (arg j)) (ord := fun j => ord (arg j))
      (S := fun j => m (arg j) (L j) (U j)) (hx.trans (he.reindex arg))
      (fun j => real (arg j)) (hm.call arg L U hx hl hr)
    have ht := (hx.trans (hu.reindex arg)).unary_add (b := fun _ => 1) (Can.const y (unary 1))
    apply ((e.subset (S := L) (T := U) hl hr).ite hc ht).congr
    intro j
    simp [c,apply_ite unary]
  · intro i
    have hw : ∀ L U, c i L U ≤ u i →
        L ⊆ m i L U ∧ m i L U ⊆ U ∧ ord i (m i L U) ≤ c i L U := by
      intro L U h
      by_cases hl : L ⊆ U
      · exact ⟨(ok i L U hl).lower,(ok i L U hl).upper,by simp [c,hl]⟩
      · simp [c,hl] at h
    refine ⟨⟨?_,fun L U h => ⟨_,hw L U h⟩⟩,hw⟩
    intro L U S hl hr
    have hf := Finset.Subset.trans hl hr
    have h := (ok i L U hf).le hl hr
    change Sweep.cutSize (es i) (m i L U) ≤ Sweep.cutSize (es i) S at h
    rw [real,real] at h
    simp only [c,if_pos hf]
    omega

end Cut.Hyper
end Planar.Stack
end

-- Planar.MachinePinDP
section
/-!
# Table of coverable pin sets

The rows are pairs consisting of a subset of the pins and a remaining
budget. One step chooses a nonempty group of remaining pins and a
permitted upper mask. The score for the union of the group is obtained
by one interval minimum. The table contains no subsets of the ambient
site set as indices.
-/

namespace Planar.Stack.PinDP
open Planar.Tree.Medial

variable {V P H : Type} {u : ℕ}

abbrev Row (P : Type) (u : ℕ) := Finset P × Fin (u + 1)
abbrev Choice (P H : Type) := Finset P × H

def Valid (ord : Finset V → ℕ) (pin : P → Finset V) (upper : H → Finset V)
    (r : Row P u) (l : List (Finset V)) : Prop :=
  (∀ a ∈ r.1, ∃ Y ∈ l, pin a ⊆ Y) ∧ (l.map ord).sum ≤ r.2.val ∧
  ∀ Y ∈ l, ∃ h, Y ⊆ upper h

def Good (ord : Finset V → ℕ) (pin : P → Finset V) (upper : H → Finset V)
    (r : Row P u) : Prop := ∃ l, Valid ord pin upper r l

def full (P : Type) [Fintype P] (u : ℕ) : Row P u :=
  (Finset.univ,⟨u,Nat.lt_succ_self _⟩)

theorem full_iff (ord : Finset V → ℕ) (us ps : List (Finset V)) (u : ℕ) :
    Good ord ps.get us.get (full (Fin ps.length) u) ↔ CoverTest.Feasible ord us ps u := by
  constructor
  · rintro ⟨l,hc,hs,hu⟩
    refine ⟨l,?_,hs,?_⟩
    · intro Y hy
      obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hy
      exact hc a (Finset.mem_univ _)
    · intro Y hy
      obtain ⟨a,ha⟩ := hu Y hy
      exact ⟨_,List.get_mem _ _,ha⟩
  · rintro ⟨l,hc,hs,hu⟩
    refine ⟨l,fun a _ => hc _ (List.get_mem _ _),hs,?_⟩
    intro Y hy
    obtain ⟨U,hm,ha⟩ := hu Y hy
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hm
    exact ⟨a,ha⟩

variable [DecidableEq V] [DecidableEq P]
    {ord : Finset V → ℕ} {cost : Finset V → Finset V → ℕ}
    {pin : P → Finset V} {upper : H → Finset V} {r : Row P u} {w : Choice P H}

def price (cost : Finset V → Finset V → ℕ) (pin : P → Finset V) (upper : H → Finset V)
    (w : Choice P H) := cost (w.1.biUnion pin) (upper w.2)

def next (cost : Finset V → Finset V → ℕ) (pin : P → Finset V) (upper : H → Finset V)
    (r : Row P u) (w : Choice P H) : Row P u :=
  (r.1 \ w.1,⟨r.2.val - price cost pin upper w,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2.isLt⟩)

def Legal (cost : Finset V → Finset V → ℕ) (pin : P → Finset V) (upper : H → Finset V)
    (p : Row P u → Prop) (r : Row P u) (w : Choice P H) : Prop :=
  (r.1 \ w.1).card < r.1.card ∧ price cost pin upper w ≤ r.2.val ∧
    p (next cost pin upper r w)

def step (cost : Finset V → Finset V → ℕ) (pin : P → Finset V) (upper : H → Finset V)
    (p : Row P u → Prop) (r : Row P u) : Prop :=
  r.1 = ∅ ∨ ∃ w, Legal cost pin upper p r w

theorem monotone (cost : Finset V → Finset V → ℕ) (pin : P → Finset V)
    (upper : H → Finset V) : Monotone (step (u := u) cost pin upper) := by
  intro p q hpq r hr
  rcases hr with h | ⟨w,hs,ht,hw⟩
  · exact .inl h
  · exact .inr ⟨w,hs,ht,hpq _ hw⟩

theorem sound (hc : CoverTest.Cuts ord u cost)
    (hr : step cost pin upper (Good ord pin upper) r) : Good ord pin upper r := by
  rcases hr with h | ⟨w,_,ht,l,hcov,hle,hu⟩
  · exact ⟨[],by simp [Valid,h]⟩
  have hb : price cost pin upper w ≤ u := ht.trans (Nat.le_of_lt_succ r.2.isLt)
  obtain ⟨Y,hy,hy',ho⟩ := hc.witness _ _ hb
  refine ⟨Y :: l,?_,?_,?_⟩
  · intro a ha
    by_cases hw : a ∈ w.1
    · exact ⟨Y,List.mem_cons_self,fun _ hv => hy (Finset.mem_biUnion.mpr ⟨a,hw,hv⟩)⟩
    · obtain ⟨Z,hz,hs⟩ := hcov a (Finset.mem_sdiff.mpr ⟨ha,hw⟩)
      exact ⟨Z,List.mem_cons_of_mem _ hz,hs⟩
  · rw [List.map_cons,List.sum_cons]
    change (l.map ord).sum ≤ r.2.val - price cost pin upper w at hle
    change ord Y ≤ price cost pin upper w at ho
    omega
  · intro Z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨w.2,hy'⟩
    · exact hu Z hz

theorem Good.choose (hr : Good ord pin upper r) (hc : CoverTest.Cuts ord u cost)
    (hne : r.1 ≠ ∅) : ∃ w, Legal cost pin upper (Good ord pin upper) r w := by
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨l,hcov,hle,hu⟩ := hr
  obtain ⟨Y,hy,hs⟩ := hcov a ha
  obtain ⟨h,hh⟩ := hu Y hy
  let T := r.1.filter fun b => pin b ⊆ Y
  let w : Choice P H := (T,h)
  have hy' : T.biUnion pin ⊆ Y := by
    intro v hv
    obtain ⟨b,hb,hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hb).2 hv
  have ht : price cost pin upper w ≤ ord Y := hc.lower _ _ _ hy' hh
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp hy
  subst l
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hle
  refine ⟨w,?_,by omega,pre ++ post,?_,?_,?_⟩
  · apply Finset.card_lt_card
    refine ⟨Finset.sdiff_subset,fun h => ?_⟩
    exact (Finset.mem_sdiff.mp (h ha)).2 (Finset.mem_filter.mpr ⟨ha,hs⟩)
  · intro b hb
    change b ∈ r.1 \ T at hb
    obtain ⟨hbin,hb'⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨Z,hz,hz'⟩ := hcov b hbin
    refine ⟨Z,?_,hz'⟩
    rw [List.mem_append] at hz ⊢
    rcases hz with h | h
    · exact .inl h
    rcases List.mem_cons.mp h with rfl | h
    · exact False.elim (hb' (Finset.mem_filter.mpr ⟨hbin,hz'⟩))
    · exact .inr h
  · change ((pre ++ post).map ord).sum ≤ r.2.val - price cost pin upper w
    rw [List.map_append,List.sum_append]
    omega
  · intro Z hz
    exact hu Z (by simp only [List.mem_append,List.mem_cons] at hz ⊢; tauto)

theorem exact_table (pin : P → Finset V) (upper : H → Finset V)
    (hc : CoverTest.Cuts ord u cost) :
    Sat (step (u := u) cost pin upper) = Good ord pin upper := by
  funext r
  apply propext
  constructor
  · exact fun h => h _ (fun _ => sound hc)
  · intro hr p hp
    suffices ∀ n : ℕ, ∀ b : Row P u, Good ord pin upper b → b.1.card ≤ n → p b from
      this _ r hr le_rfl
    intro n
    induction n with
    | zero =>
      intro b _ hb
      exact hp b (.inl (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hb)))
    | succ n ih =>
      intro b hb hle
      by_cases he : b.1 = ∅
      · exact hp b (.inl he)
      obtain ⟨w,hw,ht,hb'⟩ := hb.choose hc he
      refine hp b (.inr ⟨w,hw,ht,ih _ hb' ?_⟩)
      change (b.1 \ w.1).card ≤ n
      omega

end Planar.Stack.PinDP
end

-- Planar.MachineBiUnion
section
/-!
# Lifting polynomial operations to finite sets and lists
-/

namespace Planar.Stack
variable {X : Type} {x : X → Word} {A B : X → Type}
    {a : ∀ i, A i → Word} {b : ∀ i, B i → Word}
    {l : ∀ i, List (A i)} {f : ∀ i, A i → B i}

theorem Can.get (h : Can x (fun i => pack (a i) (l i))) :
    Uniform x (fun i => @vertexCode (l i).length) (fun i j => a i ((l i).get j)) := by
  apply Uniform.of_call
  intro Y y arg v hx hv
  exact (hx.trans (h.reindex arg)).itemAt (n := fun j => (v j).val) hv (fun j => (v j).isLt)

theorem Uniform.map (h : Uniform x a (fun i v => b i (f i v)))
    (hl : Can x (fun i => pack (a i) (l i))) :
    Can x (fun i => pack (b i) ((l i).map (f i))) :=
  hl.mapList b f (h.call (fun u : Entry l => u.arg) (fun u => u.val)
    (Can.outer x a l) (Can.item x a l))

namespace Domain
variable (p : Domain x A) (d : Domain x B)
    {g : ∀ i, A i → Finset (B i)} {S : ∀ i, Finset (A i)}

theorem biUnion [∀ i, DecidableEq (B i)]
    (hg : Uniform x p.code (fun i v => d.subsetCode i (g i v)))
    (hs : Can x (fun i => p.subsetCode i (S i))) :
    Can x (fun i => d.subsetCode i ((S i).biUnion (g i))) := by
  let e := p.pull Sigma.fst d.outer
  have ha := e.has (S := fun u : Σ i, B i => S u.1) (d.lift hs)
  have hc := hg.call (fun u : Σ j : Σ i, B i, A j.1 => u.1.1) Sigma.snd
    (e.lift d.outer) e.var
  have hb := d.memberOf (fun u : Σ j : Σ i, B i, A j.1 => u.1.1)
    (S := fun u => g u.1.1 u.2) (a := fun u => u.1.2) hc (e.lift d.var)
  exact d.collectSet _ ((e.ex (fun u v => v ∈ S u.1 ∧ u.2 ∈ g u.1 v)
    (ha.and hb)).congr (by intro u; simp))

end Domain
end Planar.Stack
end

-- Planar.MachinePinAccess
section
/-!
# Effective data for pin-cover dynamic programming

A set of pin indices is represented by its table. The size assumption
concerns only the number of such indices. Every operation below remains
available after moving into a nested loop or a restricted branch.
-/

namespace Planar.Stack
variable {X Y : Type} {x : X → Word} {y : Y → Word}

theorem Can.testLe {a b : X → ℕ} (ha : Can x (fun i => unary (a i)))
    (hb : Can x (fun i => unary (b i))) : Decides x (fun i => a i ≤ b i) :=
  (ha.unary_le hb).decides (by intro i; simp)

theorem Can.testLt {a b : X → ℕ} (ha : Can x (fun i => unary (a i)))
    (hb : Can x (fun i => unary (b i))) : Decides x (fun i => a i < b i) :=
  (ha.unary_lt hb).decides (by intro i; simp)

namespace PinDP

variable {V P H : X → Type} {u : X → ℕ}
    {cost : ∀ i, Finset (V i) → Finset (V i) → ℕ}
    {pin : ∀ i, P i → Finset (V i)} {upper : ∀ i, H i → Finset (V i)}

structure Access (x : X → Word) (u : X → ℕ)
    (cost : ∀ i, Finset (V i) → Finset (V i) → ℕ)
    (pin : ∀ i, P i → Finset (V i)) (upper : ∀ i, H i → Finset (V i)) where
  sites : Domain x V
  pins : Domain x P
  masks : Domain x H
  small : ∃ q : Bound, ∀ i, 2 ^ (pins.rows i).length ≤ q (x i).length
  budget : Can x (fun i => unary (u i))
  cut : Uniform₂ x sites.subsetCode sites.subsetCode (fun i L U => unary (cost i L U))
  lower : Uniform x pins.code (fun i a => sites.subsetCode i (pin i a))
  high : Uniform x masks.code (fun i h => sites.subsetCode i (upper i h))

namespace Access
variable (a : Access x u cost pin upper)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Access y (fun j => u (arg j)) (fun j => cost (arg j))
      (fun j => pin (arg j)) (fun j => upper (arg j)) where
  sites := a.sites.pull arg hx
  pins := a.pins.pull arg hx
  masks := a.masks.pull arg hx
  small := by
    obtain ⟨p,hp⟩ := a.small
    obtain ⟨q,hq⟩ := hx.length
    exact ⟨p.comp q,fun j =>
      (hp (arg j)).trans ((p.mono (hq j)).trans_eq (Bound.eval_comp p q _).symm)⟩
  budget := hx.trans (a.budget.reindex arg)
  cut := a.cut.pull arg hx
  lower := a.lower.pull arg hx
  high := a.high.pull arg hx

noncomputable def rows : Domain x (fun i => Row (P i) (u i)) :=
  (a.pins.powerset a.small).product
    (Domain.fin (a.budget.unary_add (b := fun _ => 1) (Can.const x (unary 1))))

noncomputable def options : Domain x (fun i => Choice (P i) (H i)) :=
  (a.pins.powerset a.small).product a.masks

variable {r : ∀ i, Row (P i) (u i)} {w : ∀ i, Choice (P i) (H i)}

theorem pending (hr : Can x (fun i => a.rows.code i (r i))) :
    Can x (fun i => a.pins.subsetCode i (r i).1) := by
  change Can x (fun i => pair (a.pins.subsetCode i (r i).1) (unary (r i).2.val)) at hr
  exact hr.fst

theorem remaining (hr : Can x (fun i => a.rows.code i (r i))) :
    Can x (fun i => unary (r i).2.val) := by
  change Can x (fun i => pair (a.pins.subsetCode i (r i).1) (unary (r i).2.val)) at hr
  exact hr.snd

theorem group (hw : Can x (fun i => a.options.code i (w i))) :
    Can x (fun i => a.pins.subsetCode i (w i).1) := by
  change Can x (fun i => pair (a.pins.subsetCode i (w i).1) (a.masks.code i (w i).2)) at hw
  exact hw.fst

theorem limit (hw : Can x (fun i => a.options.code i (w i))) :
    Can x (fun i => a.sites.subsetCode i (upper i (w i).2)) := by
  change Can x (fun i => pair (a.pins.subsetCode i (w i).1) (a.masks.code i (w i).2)) at hw
  exact a.high.call id (fun i => (w i).2) (Can.refl x) hw.snd

theorem initial [∀ i, Fintype (P i)] :
    Can x (fun i => a.rows.code i (full (P i) (u i))) :=
  a.pins.univSet.pair a.budget

variable [∀ i, DecidableEq (V i)]

theorem unionPins (hw : Can x (fun i => a.options.code i (w i))) :
    Can x (fun i => a.sites.subsetCode i ((w i).1.biUnion (pin i))) :=
  a.pins.biUnion a.sites a.lower (a.group hw)

theorem charge (hw : Can x (fun i => a.options.code i (w i))) :
    Can x (fun i => unary (price (cost i) (pin i) (upper i) (w i))) :=
  a.cut.call id (fun i => (w i).1.biUnion (pin i)) (fun i => upper i (w i).2)
    (Can.refl x) (a.unionPins hw) (a.limit hw)

theorem advance [∀ i, DecidableEq (P i)] (hr : Can x (fun i => a.rows.code i (r i)))
    (hw : Can x (fun i => a.options.code i (w i))) :
    Can x (fun i => a.rows.code i (next (cost i) (pin i) (upper i) (r i) (w i))) :=
  (a.pins.diff (a.pending hr) (a.group hw)).pair
    ((a.remaining hr).unary_sub (a.charge hw))

end Access
end PinDP
end Planar.Stack
end
