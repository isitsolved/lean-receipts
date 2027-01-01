import PlanarTreewidth.Part25

/-!
# Recursive assembly
-/

set_option linter.unusedSectionVars false

-- Planar.TreeFlowCan
section
/-!
# Evaluating signed witnesses

The ordinary cut, its size and its scalar product with the reference
weights are all computable by scans. The paired value at one site can
also be evaluated directly from the extracted list of directed steps.
-/

namespace Planar.Stack
open Tree.Radial

variable {X : Type} {x : X → Word} {E V : X → Type}
    {B : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {w : ∀ i, E i → ℤ} {m k : X → ℕ} {S : ∀ i, Finset (V i)}
    {p : ∀ i, V i → ℤ} {f : ∀ i, V i → E i → ℤ}

namespace Domain

theorem bitValue [∀ i, DecidableEq (V i)] {a : ∀ i, V i}
    (hs : Can x (fun i => v.subsetCode i (S i))) (ha : Can x (fun i => v.code i (a i))) :
    Can x (fun i => zcode (Arcs.bit (S i) (a i))) := by
  apply ((v.member hs ha).ite (Can.const x (zcode 1)) (Can.const x (zcode 0))).congr
  intro i
  simp only [Arcs.bit]
  split <;> rfl

theorem flowSize [∀ i, Fintype (E i)]
    (hw : Can e.bind (fun t => zcode (w t.1 t.2))) :
    Can x (fun i => unary (Arcs.size (w i))) := by
  have hh := e.zsum (fun i d => ((w i d).natAbs : ℤ)) hw.zabs.znat
  apply hh.zparts.1.congr
  intro i
  rw [← Nat.cast_sum,Int.toNat_natCast]
  rfl

theorem potential [∀ i, DecidableEq (E i)] [∀ i, Fintype (E i)]
    {l : ∀ i, List (E i × Bool)}
    (hf : Uniform₂ x v.code e.code (fun i z d => zcode (f i z d)))
    (hl : Can x (fun i => pack (e.directions.code i) (l i))) :
    Uniform x v.code (fun i z => zcode (Arcs.pair (Arcs.traceFlow (l i)) (f i z))) := by
  apply Uniform.of_call
  intro Y y arg z hx hz
  let d := e.pull arg hx
  have he := d.lift (hx.trans (hl.reindex arg))
  have hw := hf.call (fun t : Σ j, E (arg j) => arg t.1) (fun t => z t.1) Sigma.snd
    (d.lift hx) (d.lift hz) d.var
  refine d.pairing (f := fun j => Arcs.traceFlow (l (arg j)))
    (g := fun j => f (arg j) (z j)) ?_ hw
  exact traceValue (e := d.pull Sigma.fst d.outer)
    (l := fun t => l (arg t.1)) (z := Sigma.snd) he d.var

theorem above [∀ i, Fintype (V i)] {a : ∀ i, V i}
    (hp : Uniform x v.code (fun i z => zcode (p i z)))
    (ha : Can x (fun i => v.code i (a i))) :
    Can x (fun i => v.subsetCode i (Arcs.above (p i) (p i (a i)))) := by
  apply v.collectSet
  have ht := hp.call id a (Can.refl x) ha
  have hu := hp.call Sigma.fst Sigma.snd v.outer v.var
  exact ((v.lift ht).zlt hu).congr (by intro t; simp [Arcs.above])

end Domain

namespace ArcAccess

variable [∀ i, DecidableEq (V i)]

theorem cut (h : ArcAccess e v B) (hs : Can x (fun i => v.subsetCode i (S i))) :
    Can e.bind (fun t => zcode ((B t.1).cut (S t.1) t.2)) := by
  let d := v.pull Sigma.fst e.outer
  have ht := h.tail.call Sigma.fst Sigma.snd e.outer e.var
  have hh := h.head.call Sigma.fst Sigma.snd e.outer e.var
  exact (Domain.bitValue (v := d) (S := fun t => S t.1)
    (a := fun t => (B t.1).tail t.2) (e.lift hs) ht).zsub
    (Domain.bitValue (v := d) (S := fun t => S t.1)
      (a := fun t => (B t.1).head t.2) (e.lift hs) hh)

variable [∀ i, Fintype (E i)]

theorem badCut (h : ArcAccess e v B) (hw : Uniform x e.code (fun i d => zcode (w i d)))
    (hm : Can x (fun i => unary (m i))) (hk : Can x (fun i => unary (k i)))
    (hp : ∀ i, 0 < m i) (hs : Can x (fun i => v.subsetCode i (S i))) :
    Decides x (fun i => (B i).BadCut (w i) (m i) (k i) (S i)) := by
  let c := fun i => (B i).cut (S i)
  have hc := h.cut hs
  have ha := Domain.flowSize (e := e) (w := c) hc
  have hr := e.pairing (f := c) (g := w) hc hw
  exact (ha.testLe hk).and (Can.near hm ha hr hp).neg

variable [∀ i, Fintype (V i)]

theorem badLevel (h : ArcAccess e v B) (hw : Uniform x e.code (fun i d => zcode (w i d)))
    (hm : Can x (fun i => unary (m i))) (hk : Can x (fun i => unary (k i)))
    (hp : ∀ i, 0 < m i) (hf : Uniform x v.code (fun i z => zcode (p i z)))
    (hs : ∀ i, Arcs.size ((B i).gradient (p i)) ≤ k i)
    (hn : ∀ i, ¬Near (m i) (Arcs.size ((B i).gradient (p i)))
      (Arcs.pair ((B i).gradient (p i)) (w i))) :
    Produces x v.subsetCode (fun i => (B i).BadCut (w i) (m i) (k i)) := by
  let P := fun i z => (B i).BadCut (w i) (m i) (k i) (Arcs.above (p i) (p i z))
  have ht : Decides v.bind (fun t => P t.1 t.2) := by
    let arg := fun t : Σ i, V i => t.1
    have hu := Domain.above (v := v.pull arg v.outer) (p := fun t => p (arg t))
      (a := Sigma.snd) (hf.pull arg v.outer) v.var
    exact (h.pull arg v.outer).badCut (w := fun t => w (arg t)) (hw.pull arg v.outer)
      (v.lift hm) (v.lift hk) (fun t => hp _) hu
  obtain ⟨z,hz,hc⟩ := v.pick P ht (fun i => Arcs.level_bad (hs i) (hn i))
  exact ⟨fun i => Arcs.above (p i) (p i (z i)),Domain.above (v := v) (a := z) hf hc,hz⟩

end ArcAccess
end Planar.Stack
end

-- Planar.TreeBalanceCan
section
/-!
# Polynomial balance test with witness extraction

The same computed system of routes is used to weight radial darts and
to integrate a rejecting closed walk. A scan of the attained potential
levels then supplies a violating mask for the candidate split.
-/

namespace Planar.Stack.ArcAccess
open Planar.Tree.Radial Planar.Tree SimpleGraph

variable {X : Type} {x : X → Word} {E V P : X → Type}
    {e : Domain x E} {v : Domain x V} {t : Domain x P}
    {A : ∀ i, Arcs (E i) (V i)} {B : ∀ i, Arcs (E i) (P i)}
    {n k : X → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    {I : ∀ i, Incidence (G i) (V i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))} {ord : ∀ i, Finset (V i) → ℕ}
    {f : ∀ i, V i → E i → ℤ}

theorem weight (hn : Can x (fun i => unary (n i)))
    (hw : Can x (fun i => setCode (W i)))
    (hr : Uniform x (fun i => @vertexCode (n i)) (fun i z => v.code i ((R i).site z)))
    (hf : Uniform₂ x v.code e.code (fun i z d => zcode (f i z d))) :
    Uniform x e.code (fun i d => zcode (totalWeight (f i) (R i) (W i) d)) := by
  apply Uniform.of_call
  intro Y y arg d hx hd
  let D := Domain.fin (hx.trans (hn.reindex arg))
  let a := fun u : Σ j, Fin (n (arg j)) => arg u.1
  have he := hr.call a Sigma.snd (D.lift hx) D.var
  have hu := hf.call a (fun u => (R (a u)).site u.2) (fun u => d u.1)
    (D.lift hx) he (D.lift hd)
  exact D.ztotal (u := fun j => W (arg j))
    (fun j z => f (arg j) ((R (arg j)).site z) (d j)) hu (hx.trans (hw.reindex arg))

variable [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, DecidableEq (E i)] [∀ i, Fintype (E i)]

theorem rootRoutes (h : ArcAccess e v A) (hc : ∀ i, (A i).Connected) :
    ∃ (root : ∀ i, V i) (f : ∀ i, V i → E i → ℤ),
      Uniform₂ x v.code e.code (fun i z d => zcode (f i z d)) ∧
      ∀ i, Stroke.Ground (A i) (f i) (root i) := by
  obtain ⟨root,_,hz⟩ := v.pick (fun _ _ => True) (Decides.const _ True)
    (fun i => (show Nonempty (V i) from inferInstance).elim (fun z => ⟨z,trivial⟩))
  exact ⟨root,h.references hc hz⟩

theorem balance (a : ArcAccess e v A) (b : ArcAccess e t B)
    (hd : ∀ i, (A i).Dual (B i)) (ho : ∀ i U, Arcs.size ((A i).cut U) = 2 * ord i U)
    (hn : Can x (fun i => unary (n i))) (hk : Can x (fun i => unary (k i)))
    (hw : Can x (fun i => setCode (W i))) (hp : ∀ i, 0 < (W i).card)
    (hr : Uniform x (fun i => @vertexCode (n i)) (fun i z => v.code i ((R i).site z))) :
    Decides x (fun i => (R i).Balanced (ord i) (k i / 2) (W i)) := by
  obtain ⟨root,f,hf,hg⟩ := a.rootRoutes (fun i => (hd i).left)
  let w := fun i => totalWeight (f i) (R i) (W i)
  have he := weight (e := e) (v := v) (R := R) (f := f) hn hw hr hf
  exact (b.good (w := w) he hw.card hk hp).congr
    (fun i => total_good_iff (hd i) (hg i) (ho i))

theorem violation (a : ArcAccess e v A) (b : ArcAccess e t B)
    (hd : ∀ i, (A i).Dual (B i)) (ho : ∀ i U, Arcs.size ((A i).cut U) = 2 * ord i U)
    (hn : Can x (fun i => unary (n i))) (hk : Can x (fun i => unary (k i)))
    (hw : Can x (fun i => setCode (W i))) (hp : ∀ i, 0 < (W i).card)
    (hr : Uniform x (fun i => @vertexCode (n i)) (fun i z => v.code i ((R i).site z)))
    (bad : ∀ i, ¬(R i).Balanced (ord i) (k i / 2) (W i)) :
    Produces x v.subsetCode (fun i => (R i).Violation (ord i) (k i / 2) (W i)) := by
  obtain ⟨root,f,hf,hg⟩ := a.rootRoutes (fun i => (hd i).left)
  let w := fun i => totalWeight (f i) (R i) (W i)
  have he := weight (e := e) (v := v) (R := R) (f := f) hn hw hr hf
  obtain ⟨l,hl,hc⟩ := b.badFlow (w := w) he hw.card hk hp
    (fun i => mt (total_good_iff (hd i) (hg i) (ho i)).mp (bad i))
  let p := fun i z => Arcs.pair (Arcs.traceFlow (l i)) (f i z)
  have ht := Domain.potential (v := v) (e := e) (f := f) hf hl
  have eq (i : X) : (A i).gradient (p i) = Arcs.traceFlow (l i) :=
    Arcs.ground_gradient (hd i) (hg i) (hc i).1
  have hx := a.badLevel (w := w) (p := p) he hw.card hk hp ht
    (fun i => by rw [eq]; exact (hc i).2.1)
    (fun i => by rw [eq]; exact (hc i).2.2)
  exact hx.mono (fun i U hu => (bad_iff_violation (hg i) (ho i)).mp hu)

end Planar.Stack.ArcAccess
end

-- Planar.MachineCoarse
section
/-!
# Growing a covered region along a coarse decomposition

Maintain a set of requested vertices whose outside components all have
their boundary in a coarse bag. To enlarge the set, select an outside
component, choose such a bag also meeting the component, and restrict
the bag to the component and its boundary. This preserves the invariant
and adds at least one requested vertex.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical

namespace Coarse
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U C B : Finset V} {L : Diagram V} {k : ℕ}

def Ready (G : SimpleGraph V) [DecidableRel G.Adj] (L : Diagram V) (U : Finset V) :=
  ∀ C, Flap G U C → ∃ a ∈ L.nodes, external G C ⊆ a.2

theorem initial (valid : L.Valid G Finset.univ k) : Ready G L ∅ := by
  obtain ⟨D,f,h,_⟩ := valid
  obtain ⟨r⟩ := D.nonempty
  intro C hc
  change Component G (Finset.univ \ ∅) C at hc
  rw [Finset.sdiff_empty] at hc
  exact ⟨_,h.mem r,by rw [hc.external_eq_empty]; exact Finset.empty_subset _⟩

theorem Ready.trial (h : Ready G L U) (valid : L.Valid G Finset.univ k) (hc : Flap G U C) :
    ∃ a ∈ L.nodes, Trial G k C (a.2 ∩ (C ∪ external G C)) := by
  obtain ⟨D,f,hp,hk⟩ := valid
  obtain ⟨⟨a,B⟩,ha,hb⟩ := h C hc
  obtain ⟨i,_,rfl⟩ := (hp.nodes a B).mp ha
  obtain ⟨j,hj,v,hv,hm⟩ := D.exists_meeting_bag (Finset.subset_univ C) hc.connected i hb
    (fun _ hx => (mem_external.mp hx).2)
  exact ⟨_,hp.mem j,Finset.subset_inter hj Finset.subset_union_right,
    Finset.inter_subset_right,⟨v,hv,Finset.mem_inter.mpr ⟨hm,Finset.mem_union_left _ hv⟩⟩,
    (Finset.card_le_card Finset.inter_subset_left).trans (hk j)⟩

theorem Ready.advance (h : Ready G L U) (hc : Flap G U C) (ht : Trial G k C B)
    (hb : ∃ a ∈ L.nodes, B ⊆ a.2) : Ready G L (U ∪ B) := by
  intro D hd
  rcases Frontier.split hc ht hd with hd | hd
  · obtain ⟨a,ma,sa⟩ := hb
    exact ⟨a,ma,(ht.child_boundary hd).trans sa⟩
  · exact h D hd

theorem separation (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    Separation G (Finset.univ \ C) (C ∪ external G C) := by
  refine ⟨?_,separated_external _ _ _ (fun _ h =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(mem_external.mp h).1⟩)⟩
  ext v
  simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,iff_true]
  tauto

theorem projectLeft (hc : Flap G U C) (ht : Trial G k C B) :
    projectedSet (U ∪ B) (C ∪ external G C) (Finset.univ \ C) ⊆ U := by
  intro v hv
  have hn := (Finset.mem_sdiff.mp (projectedSet_subset hv)).2
  have h : v ∈ C ∪ external G C → v ∈ U :=
    fun hu => Flap.boundary hc ((Finset.mem_union.mp hu).resolve_left hn)
  rcases mem_projectedSet.mp hv with ⟨hm,_⟩ | ⟨hm,_⟩
  · exact (Finset.mem_union.mp hm).elim id (fun hb => h (ht.inside hb))
  · exact h hm

theorem projectRight (hc : Flap G U C) (ht : Trial G k C B) :
    projectedSet (U ∪ B) (Finset.univ \ C) (C ∪ external G C) ⊆ B := by
  intro v hv
  have h : v ∉ C → v ∈ B := fun hn =>
    ht.boundary ((Finset.mem_union.mp (projectedSet_subset hv)).resolve_left hn)
  rcases mem_projectedSet.mp hv with ⟨hm,_⟩ | ⟨hm,_⟩
  · exact (Finset.mem_union.mp hm).elim (fun hu => h (fun hh => Flap.outside hc hh hu)) id
  · exact h (Finset.mem_sdiff.mp hm).2

end Coarse

theorem Covers.advance {X : Type} {x : X → Word} {n K k : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {U B C : ∀ i, Finset (Fin (n i))}
    (hg : Can x (fun i => encode (G i))) (hk : Can x (fun i => unary (K i)))
    (hu : Can x (fun i => setCode (U i))) (hb : Can x (fun i => setCode (B i)))
    (hc : ∀ i, Flap (G i) (U i) (C i)) (ht : ∀ i, Trial (G i) (k i) (C i) (B i))
    (hl : Covers x G K U) (hr : Covers x G K B) : Covers x G K (fun i => U i ∪ B i) :=
  Covers.split hg hk ((Can.order G hg).union hu hb)
    (fun i => Coarse.separation (G i) (C i))
    (hl.mono (fun i => Coarse.projectLeft (hc i) (ht i)))
    (hr.mono (fun i => Coarse.projectRight (hc i) (ht i)))

end Planar.Stack
end

-- Planar.MachineCoarseStep
section
/-!
# A step using the supplied coarse-bag routines

The selected component and the selected node are both obtained by
ordinary scans. The coarse decomposition itself is kept unchanged.
-/

namespace Planar.Stack.Coarse
open Planar.Tree Diagram OMA.S_b2_tcs_0771
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {U C : ∀ i, Finset (Fin (n i))}
    {L : ∀ i, Diagram (Fin (n i))}

structure Supplied (x : X → Word) (G : ∀ i, SimpleGraph (Fin (n i))) (K : X → ℕ)
    (L : ∀ i, Diagram (Fin (n i))) : Prop where
  graph : Can x (fun i => encode (G i))
  capacity : Can x (fun i => unary (K i))
  tree : Can x (fun i => (L i).code)
  valid : ∀ i, (L i).Valid (G i) Finset.univ (K i + 1)
  row : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (a : ∀ j, Word × Finset (Fin (n (arg j)))),
    Can y (fun j => x (arg j)) → Can y (fun j => nodeCode (a j)) →
    (∀ j, a j ∈ (L (arg j)).nodes) →
    Covers y (fun j => G (arg j)) (fun j => K (arg j)) (fun j => (a j).2)

namespace Supplied

theorem pull (h : Supplied x G K L) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Supplied y (fun j => G (arg j)) (fun j => K (arg j)) (fun j => L (arg j)) := by
  refine ⟨hx.trans (h.graph.reindex arg),hx.trans (h.capacity.reindex arg),
    hx.trans (h.tree.reindex arg),fun j => h.valid (arg j),?_⟩
  intro Z z t a hy ha hm
  exact h.row (arg ∘ t) a (hy.trans (hx.reindex t)) ha hm

theorem select (h : Supplied x G K L) (ready : ∀ i, Ready (G i) (L i) (U i))
    (hc : Can x (fun i => setCode (C i))) (flap : ∀ i, Flap (G i) (U i) (C i)) :
    ∃ B : ∀ i, Finset (Fin (n i)), Can x (fun i => setCode (B i)) ∧ Covers x G K B ∧
      ∀ i, Trial (G i) (K i+1) (C i) (B i) ∧ ∃ a ∈ (L i).nodes, B i ⊆ a.2 := by
  let l := fun i => (L i).nodes
  let f := fun i => @nodeCode (n i)
  let T := fun i => C i ∪ external (G i) (C i)
  let p := fun i (a : Word × Finset (Fin (n i))) => Trial (G i) (K i+1) (C i) (a.2 ∩ T i)
  have hn := Can.order G h.graph
  have ht := hn.union hc (Can.external G h.graph hc)
  have hk := h.capacity.unary_add (Can.const x (unary 1))
  have hi := Can.item x f l
  unfold f nodeCode at hi
  have test : Decides (entryWord x f l) (fun u => p u.arg u.val) := by
    exact Can.trial (n := fun u : Entry l => n u.arg) (fun u => G u.arg)
      (h.graph.inEntry f l) (k := fun u => K u.arg+1) (hk.inEntry f l)
      (C := fun u => C u.arg) (hc.inEntry f l)
      ((hn.inEntry f l).inter hi.snd (ht.inEntry f l))
  obtain ⟨a,ok,ha⟩ := h.tree.treeNodes.chooseEntry p test
    (fun i => (ready i).trial (h.valid i) (flap i))
  have cover := h.row id a (Can.refl x) ha (fun i => (ok i).1)
  unfold nodeCode at ha
  exact ⟨fun i => (a i).2 ∩ T i,hn.inter ha.snd ht,
    cover.mono (fun _ => Finset.inter_subset_left),fun i =>
      ⟨(ok i).2,a i,(ok i).1,Finset.inter_subset_left⟩⟩

theorem advance (h : Supplied x G K L) (hu : Can x (fun i => setCode (U i)))
    (ready : ∀ i, Ready (G i) (L i) (U i)) (cover : Covers x G K U)
    (live : ∀ i, U i ≠ Finset.univ) :
    ∃ W : ∀ i, Finset (Fin (n i)), Can x (fun i => setCode (W i)) ∧ Covers x G K W ∧
      ∀ i, Ready (G i) (L i) (W i) ∧ (U i).card < (W i).card := by
  have ex (i : X) : ∃ C, Flap (G i) (U i) C ∧ True := by
    by_contra hn
    apply live i
    apply Finset.eq_univ_of_forall
    intro v
    by_contra hv
    obtain ⟨C,hc,_⟩ := exists_flap (G i) hv
    exact hn ⟨C,hc,trivial⟩
  obtain ⟨C,hc,flap⟩ := Fragment.chooseFlap (ok := fun _ _ => True) h.graph hu
    (fun _ _ _ _ => Decides.const _ True) ex
  obtain ⟨B,hb,sol,ok⟩ := h.select ready hc (fun i => (flap i).1)
  have next := Covers.advance h.graph h.capacity hu hb
    (fun i => (flap i).1) (fun i => (ok i).1) cover sol
  exact ⟨fun i => U i ∪ B i,(Can.order G h.graph).union hu hb,next,
    fun i => ⟨(ready i).advance (flap i).1 (ok i).1 (ok i).2,
      Frontier.progress (flap i).1 (ok i).1⟩⟩

end Supplied
end Planar.Stack.Coarse
end

-- Planar.MachineAnswer
section
/-!
# Decision with a decomposition witness

A successful answer includes the entire named tree. A negative answer
is certified by nonexistence of a decomposition of the requested capacity.
The allowance of four times the potential covers a fresh construction
with at most one more bag than vertices. It is also subadditive under
nontrivial splits at separators of size at most two.
-/

namespace Planar.Stack
open Planar.Tree
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}

def allowance (m : ℕ) := 4 * max 1 (m - 2)

theorem allowance_start (m : ℕ) : m + 1 ≤ allowance m := by unfold allowance; omega

theorem allowance_mono : Monotone allowance := by
  intro m n h
  unfold allowance
  omega

theorem allowance_split {m a b : ℕ} (hm : 4 ≤ m)
    (ha : a < m) (hb : b < m) (ht : a + b ≤ m + 2) :
    allowance a + allowance b ≤ allowance m := by
  unfold allowance
  omega

structure Answer {m : ℕ} (g : SimpleGraph (Fin m)) (k : ℕ) where
  yes : Bool
  tree : Diagram (Fin m)
  size : tree.Sized (allowance m)
  valid : yes = true → tree.Valid g Finset.univ k
  negative : yes = false → ¬Small g k

namespace Answer
variable {m k : ℕ} {g : SimpleGraph (Fin m)}

noncomputable def code (a : Answer g k) := a.yes :: a.tree.code

theorem iff (a : Answer g k) : a.yes = true ↔ Small g k := by
  constructor
  · intro h
    obtain ⟨D, _, _, hk⟩ := (a.valid h).full
    exact ⟨D, hk⟩
  · intro h
    cases he : a.yes
    · exact (a.negative he h).elim
    · rfl

def accept (L : Diagram (Fin m)) (h : L.Valid g Finset.univ k)
    (s : L.Sized (allowance m)) : Answer g k :=
  ⟨true, L, s, fun _ => h, by simp⟩

def reject (h : ¬Small g k) : Answer g k :=
  ⟨false, .single ∅, (Diagram.single_sized ∅).mono
    ((Nat.succ_le_succ (Nat.zero_le m)).trans (allowance_start m)), by simp, fun _ => h⟩

def sizeLimit := Diagram.sizeBound Bound.size (4 * (Bound.size + 1)) + 1

theorem code_le (a : Answer g k) : a.code.length ≤ sizeLimit m :=
  Nat.succ_le_succ ((a.size.mono (show allowance m ≤ 4 * (m + 1) by
    unfold allowance; omega)).code_le)

end Answer

def Solves (x : X → Word) (G : ∀ i, SimpleGraph (Fin (n i))) (K : X → ℕ) : Prop :=
  ∃ a : ∀ i, Answer (G i) (K i), Can x (fun i => (a i).code)

namespace Solves

theorem decides (h : Solves x G K) : Decides x (fun i => Small (G i) (K i)) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨fun i => (a i).yes, ha.test (fun b => b.getD false), fun i => (a i).iff⟩

theorem after (h : Solves x G K) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Solves y (fun j => G (arg j)) (fun j => K (arg j)) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨fun j => a (arg j), hx.trans (ha.reindex arg)⟩

theorem branch {flag : X → Bool} (test : Can x (fun i => [flag i]))
    (yes : Solves (fun u : {i // flag i = true} => x u.val) (fun u => G u.val) (fun u => K u.val))
    (no : Solves (fun u : {i // flag i = false} => x u.val) (fun u => G u.val) (fun u => K u.val)) :
    Solves x G K := by
  obtain ⟨a, ha⟩ := yes
  obtain ⟨b, hb⟩ := no
  let c : ∀ i, Answer (G i) (K i) := fun i =>
    if h : flag i = true then a ⟨i,h⟩ else b ⟨i, by simpa using h⟩
  refine ⟨c, test.branch ?_ ?_⟩
  · apply ha.congr
    intro u
    simp [c, u.property]
  · apply hb.congr
    intro u
    simp [c, u.property]

theorem accept (L : ∀ i, Diagram (Fin (n i))) (h : Can x (fun i => (L i).code))
    (ok : ∀ i, (L i).Valid (G i) Finset.univ (K i) ∧ (L i).Sized (allowance (n i))) :
    Solves x G K :=
  ⟨fun i => Answer.accept (L i) (ok i).1 (ok i).2, h.cons true⟩

theorem reject (h : ∀ i, ¬Small (G i) (K i)) : Solves x G K :=
  ⟨fun i => Answer.reject (h i), (Can.emptySet (x := x) n).treeSingle.cons false⟩

theorem of_positive (test : Decides x (fun i => Small (G i) (K i)))
    (solution : Solves (fun u : {i // Small (G i) (K i)} => x u.val)
      (fun u => G u.val) (fun u => K u.val)) : Solves x G K := by
  apply branch test.decide
  · exact solution.after (fun u : {i // decide (Small (G i) (K i)) = true} =>
      ⟨u.val, of_decide_eq_true u.property⟩) (Can.refl _)
  · exact reject (fun u => of_decide_eq_false u.property)

theorem trivial (hn : Can x (fun i => unary (n i))) (hk : ∀ i, n i ≤ K i) :
    Solves x G K := by
  refine accept (fun _ => Diagram.single Finset.univ) hn.univSet.treeSingle ?_
  intro i
  exact ⟨Diagram.single_valid (G i) (by simpa using hk i),
    (Diagram.single_sized _).mono ((Nat.succ_le_succ (Nat.zero_le _)).trans (allowance_start _))⟩

end Solves
end Planar.Stack
end

-- Planar.MachineCoarseLoop
section
/-!
# Assembling the candidate witnesses into a full decomposition

The state retains an explicit bounded partial solution and a subset of
its covered vertices. After at most n strict enlargements that subset
is the full vertex set and the current diagram is the requested witness.
-/

namespace Planar.Stack.Coarse
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {m k : ℕ} {g : SimpleGraph (Fin m)} {l : Diagram (Fin m)}

structure State (g : SimpleGraph (Fin m)) (k : ℕ) (l : Diagram (Fin m)) where
  region : Finset (Fin m)
  piece : Fragment g k
  ready : Ready g l region
  covers : region ⊆ piece.covered

namespace State
open Planar.Stack.Bound

noncomputable def code (s : State g k l) := pair (setCode s.region) s.piece.code
def rank (s : State g k l) := m - s.region.card
def limit : Bound := 2 * (size * (2 * size + 1)) + Fragment.limit + 1

theorem code_le (s : State g k l) : s.code.length ≤ limit m := by
  rw [code,length_pair]
  exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left 2 (setCode_length_bound _))
    s.piece.code_le)

theorem complete (s : State g k l) (h : s.rank = 0) : s.region = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Fintype.card_fin]
  exact Nat.le_antisymm (by simpa using Finset.card_le_univ s.region) (Nat.sub_eq_zero_iff_le.mp h)

theorem full (s : State g k l) (h : s.rank = 0) : s.piece.covered = Finset.univ :=
  Finset.eq_univ_of_forall (fun v => s.covers (by rw [s.complete h]; exact Finset.mem_univ _))

end State

namespace Supplied
variable {X : Type} {x : X → Word} {n K : X → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    {L : ∀ i, Diagram (Fin (n i))} {s : ∀ i, State (G i) (K i) (L i)}

theorem extend (h : Supplied x G K L) (hs : Can x (fun i => (s i).code)) :
    Produces x (fun i => @State.code _ (K i) (G i) (L i))
      (fun i a => a.rank ≤ (s i).rank - 1) := by
  have hn := Can.order G h.graph
  have c := hs
  unfold State.code at c
  have test : Decides x (fun i => (s i).region = Finset.univ) :=
    (hn.subset hn.univSet c.fst).congr (by intro i; simp)
  apply Produces.branch test
  · refine ⟨fun u => s u.val,hs.reindex Subtype.val,?_⟩
    intro u
    simp [State.rank,u.property]
  · let arg := fun u : {i // (s i).region ≠ Finset.univ} => u.val
    have hu := c.fst.reindex arg
    have sol : Covers (fun u => x (arg u)) (fun u => G (arg u)) (fun u => K (arg u))
        (fun u => (s (arg u)).region) :=
      ⟨fun u => (s (arg u)).piece,c.snd.reindex arg,fun u => (s (arg u)).covers⟩
    obtain ⟨W,hw,⟨a,ha,ca⟩,ok⟩ := (h.pull arg (Can.refl _)).advance hu
      (fun u => (s (arg u)).ready) sol (fun u => u.property)
    refine ⟨fun u => ⟨W u,a u,(ok u).1,ca u⟩,hw.pair ha,?_⟩
    intro u
    change n (arg u) - (W u).card ≤ n (arg u) - (s (arg u)).region.card - 1
    have := (ok u).2
    omega

theorem solve (h : Supplied x G K L) : Solves x G K := by
  let z := fun i => Fragment.star (G i) ∅ (k := K i) (by simp)
  let start := fun i =>
    (⟨∅,z i,initial (h.valid i),Finset.empty_subset _⟩ : State (G i) (K i) (L i))
  have hn := Can.order G h.graph
  have empty := Can.emptySet (x := x) n
  have hs : Can x (fun i => (start i).code) :=
    empty.pair (Fragment.start G (K := K) (by simp) empty)
  have run : Produces x (fun i => @State.code _ (K i) (G i) (L i))
      (fun _ s => s.rank = 0) := by
    refine Produces.descend _ n (fun _ s => s.rank) start hn hs
      (fun i => Nat.sub_le _ _) ?_ ?_
    · obtain ⟨p,hp⟩ := hn.unary_bound
      refine ⟨State.limit.comp p,fun i a => a.code_le.trans ?_⟩
      rw [Bound.eval_comp]
      exact State.limit.mono (hp i)
    · intro Y y arg a hx ha
      exact (h.pull arg hx).extend ha
  obtain ⟨a,ha,hzero⟩ := run
  unfold State.code at ha
  refine Solves.accept (fun i => (a i).piece.tree) (Fragment.diagram ha.snd) ?_
  intro i
  have v := (a i).piece.valid.valid
  rw [(a i).full (hzero i)] at v
  exact ⟨v,(a i).piece.size.mono (allowance_start _)⟩

end Supplied
end Planar.Stack.Coarse
end

-- Planar.MachineCertify
section
/-!
# Local certificate interface

A local test may reject only when the graph has no decomposition of
capacity K. On acceptance it produces a bounded partial decomposition
covering the prescribed set. It need not recognize every set admitting
a local certificate on a graph of larger width.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {W : ∀ i, Finset (Fin (n i))}

noncomputable def checkCode {m k : ℕ} {g : SimpleGraph (Fin m)} (a : Bool × Fragment g k) :=
  a.1 :: a.2.code

def Certifies (x : X → Word) (G : ∀ i, SimpleGraph (Fin (n i))) (K : X → ℕ)
    (W : ∀ i, Finset (Fin (n i))) : Prop :=
  Produces x (fun i => @checkCode _ (K i) (G i)) (fun i a =>
    (Small (G i) (K i) → a.1 = true) ∧ (a.1 = true → W i ⊆ a.2.covered))

namespace Certifies

theorem pull (h : Certifies x G K W) (arg : Y → X) (hx : Can y (fun i => x (arg i))) :
    Certifies y (fun i => G (arg i)) (fun i => K (arg i)) (fun i => W (arg i)) :=
  Produces.pull h arg hx

theorem branch {p : X → Prop} (ht : Decides x p)
    (yes : Certifies (fun u : {i // p i} => x u) (fun u => G u) (fun u => K u) (fun u => W u))
    (no : Certifies (fun u : {i // ¬p i} => x u) (fun u => G u) (fun u => K u) (fun u => W u)) :
    Certifies x G K W := by
  apply Produces.branch ht
  · exact yes
  · exact no

theorem accept (h : Covers x G K W) : Certifies x G K W := by
  obtain ⟨a,ha,ok⟩ := h
  exact ⟨fun i => (true,a i),ha.cons true,fun i => ⟨fun _ => rfl,fun _ => ok i⟩⟩

theorem reject (h : ∀ i, ¬Small (G i) (K i)) : Certifies x G K W := by
  obtain ⟨a,ha,_⟩ := (Covers.empty (x := x) (G := G) (K := K))
  exact ⟨fun i => (false,a i),ha.cons false,fun i => ⟨fun hs => (h i hs).elim,by simp⟩⟩

theorem ofDecision {p : X → Prop} (ht : Decides x p)
    (complete : ∀ i, Small (G i) (K i) → p i)
    (yes : Covers (fun u : {i // p i} => x u) (fun u => G u) (fun u => K u) (fun u => W u)) :
    Certifies x G K W :=
  branch ht (accept yes) (reject (fun u h => u.property (complete u.val h)))

theorem tight (hk : Can x (fun i => unary (K i))) (hw : Can x (fun i => setCode (W i)))
    (bound : ∀ i, (W i).card ≤ K i + 1)
    (full : Certifies (fun u : {i // (W i).card = K i + 1} => x u)
      (fun u => G u) (fun u => K u) (fun u => W u)) : Certifies x G K W := by
  have test : Decides x (fun i => (W i).card = K i + 1) :=
    (hw.card.unary_eq (hk.unary_add (Can.const x (unary 1)))).decides (by intro i; simp)
  refine branch test full (accept (Covers.star ?_ (hw.reindex Subtype.val)))
  intro u
  exact Nat.le_of_lt_succ (lt_of_le_of_ne (bound u.val) u.property)

end Certifies
end Planar.Stack
end

-- Planar.PinBalance
section
/-!
# Closing the unbalanced branch for a tight set

A violating mask is a certificate that the two projected sides fit
in single bags. Their combination covers the prescribed set.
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

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    PinSystem (a.pull arg hx) (e.pull arg hx) (d.pull arg hx)
      (fun j => A (arg j)) (fun j => B (arg j)) where
  ordinary := s.ordinary.pull arg hx
  radial := s.radial.pull arg hx
  dual := fun j => s.dual (arg j)
  localArcs := fun j => s.localArcs (arg j)
  displays := fun j => s.displays (arg j)
  order := fun j => s.order (arg j)
  capacity := fun j => s.capacity (arg j)
  size := fun j => s.size (arg j)
  parent := fun j => s.parent (arg j)
  access := s.access.pull arg hx
  picks := fun j => s.picks (arg j)
  trials := fun j => s.trials (arg j)
  listed := hx.trans (s.listed.reindex arg)
  complete := fun j => s.complete (arg j)

include s in
theorem cut (i : X) (Z : Finset (V i)) : Arcs.size ((A i).cut Z) = 2 * (M i).order Z :=
  (Arcs.card_border _ _).symm.trans (s.order i Z)

variable [∀ i, Nonempty (D i)] [∀ i, Nonempty (V i)]
include s

theorem balance (hp : ∀ i, 0 < (W i).card) :
    Decides x (fun i => (R i).Balanced (M i).order (K i / 2) (W i)) :=
  s.ordinary.balance (R := R) (ord := fun i => (M i).order) s.radial s.dual s.cut
    a.inc.order a.inc.capacity a.inc.candidate hp a.representatives

theorem unbalanced (hp : ∀ i, 0 < (W i).card)
    (bad : ∀ i, ¬ (R i).Balanced (M i).order (K i / 2) (W i)) :
    Certifies x G K W := by
  obtain ⟨U,hu,hv⟩ := s.ordinary.violation (R := R) (ord := fun i => (M i).order)
    s.radial s.dual s.cut a.inc.order a.inc.capacity a.inc.candidate hp a.representatives bad
  exact Certifies.accept (a.inc.unbalanced (M := M) (R := R) hu s.size hv)

end PinSystem
end Planar.Stack
end

-- Planar.PlaneCase
section
/-!
# Preparing the plane instance for a prescribed set of K+1 vertices

All data are indexed by the original input word. The choice of
representatives and the plane rotation are fixed before balance is
checked. A branch restricts these same choices to its subfamily.
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}
open Rotation Drawing PlaneAccess
open scoped Classical

structure PlaneCase (x : X → Word) (G : ∀ i, SimpleGraph (Fin (n i)))
    (K : X → ℕ) (W : ∀ i, Finset (Fin (n i))) where
  graph : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i))
  bound : Can x (fun i => unary (K i))
  set : Can x (fun i => setCode (W i))
  high : ∀ i, 6000 ≤ K i
  size : ∀ i, (W i).card = K i+1
  large : ∀ i, 4 ≤ n i
  robust : ∀ i, Resilient (G i)
  neighbor : ∀ i w, ∃ z, (G i).Adj w z
  other : ∀ i, HasOther (G i)
  conn : ∀ i, (G i).Connected
  rotation : ∀ i, Perm (G i).Dart
  plane : ∀ i, Plane (rotation i)
  table : Can x (fun i => Embedding.rotationCode (rotation i))
  rep : ∀ i, (Incidence.ofEdges (G i) (neighbor i)).Representatives
  access : Uniform x (fun i => @vertexCode (n i))
    (fun i v => (sites G graph).code i ((rep i).site v))

namespace PlaneCase

theorem build (hg : Can x (fun i => OMA.S_b2_tcs_0771.encode (G i)))
    (hk : Can x (fun i => unary (K i))) (hw : Can x (fun i => setCode (W i)))
    (hb : ∀ i, 6000 ≤ K i) (hz : ∀ i, (W i).card = K i+1)
    (hr : ∀ i, Resilient (G i)) (hp : ∀ i, Gridded (G i)) :
    Nonempty (PlaneCase x G K W) := by
  have hn (i : X) : 4 ≤ n i := by
    have hc := Finset.card_le_univ (W i)
    rw [Fintype.card_fin,hz] at hc
    have := hb i
    omega
  have h (i : X) := Outer.graph_of_resilient (hr i) (hn i)
  have he (i : X) (w : Fin (n i)) : ∃ z, (G i).Adj w z := by
    obtain ⟨z,ht,_⟩ := Turn.rich (hr i) (by rw [Fintype.card_fin]; exact hn i) w w w
    exact ⟨z,ht⟩
  obtain ⟨ρ,hρ,ht⟩ := Embedding.compute G hg hn hr hp
  obtain ⟨R,ha⟩ := (incidence he hg hk hw).choose_representatives
  exact ⟨⟨hg,hk,hw,hb,hz,hn,hr,he,fun i => (h i).2.1,fun i => (h i).1,ρ,hρ,ht,R,ha⟩⟩

variable (p : PlaneCase x G K W)

noncomputable def model (i : X) := ofPlane (p.plane i) (p.neighbor i)

noncomputable def data : MedialAccess x p.model p.rep K W :=
  medial p.graph p.neighbor p.other p.plane p.table p.bound p.set p.rep p.access

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    PlaneCase y (fun j => G (arg j)) (fun j => K (arg j)) (fun j => W (arg j)) :=
  ⟨hx.trans (p.graph.reindex arg),hx.trans (p.bound.reindex arg),hx.trans (p.set.reindex arg),
    fun j => p.high (arg j),fun j => p.size (arg j),fun j => p.large (arg j),
    fun j => p.robust (arg j),fun j => p.neighbor (arg j),fun j => p.other (arg j),
    fun j => p.conn (arg j),fun j => p.rotation (arg j),fun j => p.plane (arg j),
    hx.trans (p.table.reindex arg),fun j => p.rep (arg j),p.access.pull arg hx⟩

def good (i : X) := (p.rep i).Balanced (p.model i).order (K i/2) (W i)

include p in
theorem darts_nonempty (i : X) : Nonempty (G i).Dart := by
  obtain ⟨v⟩ := (p.conn i).nonempty
  obtain ⟨u,he⟩ := p.neighbor i v
  exact ⟨⟨(v,u),he⟩⟩

theorem vertices_nonempty (i : X) : Nonempty (Vertex (p.rotation i)) :=
  (p.conn i).nonempty.elim fun v => ⟨.inl v⟩

include p in
theorem sites_nonempty (i : X) : Nonempty (Edge (G i)) :=
  (p.darts_nonempty i).elim fun d => ⟨Sweep.Medial.site d⟩

theorem pins :
    Nonempty (PinSystem p.data (darts G p.graph) (vertices p.graph p.plane p.table)
      (fun i => ordinary (p.rotation i)) (fun i => radial (p.rotation i))) := by
  let _ := p.darts_nonempty
  exact pin_system p.graph p.neighbor p.other p.plane p.table p.bound p.set p.rep p.access
    (fun i => (p.conn i).preconnected) p.high (fun i => (p.size i).le)

end PlaneCase
end Planar.Stack
end

-- Planar.MachineMinor
section
/-!
# Minor-closed invariants for the recursive subproblems

Passing to a minor preserves the grid-minor promise proved from the plane
drawing and cannot increase the maximum bag size. In a projected bag we
name each branch set meeting the original bag. Disjointness bounds its
size, and connectivity of each branch set proves the subtree property.
-/

namespace Planar.Stack
open Planar.Drawing Planar.Tree SimpleGraph
open scoped Classical
variable {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V} {K : ℕ}

theorem minor_embedding (G : SimpleGraph U) (f : V ↪ U) : IsMinor (G.comap f) G := by
  refine ⟨fun v => {f v}, ?_, ?_, ?_⟩
  · intro v
    exact { preconnected := Preconnected.of_subsingleton, nonempty := ⟨⟨f v,rfl⟩⟩ }
  · intro a b hab
    exact Set.disjoint_singleton.mpr (f.injective.ne hab)
  · intro a b hab
    exact ⟨f a, rfl, f b, rfl, hab⟩

theorem small_minor [Fintype V] (minor : IsMinor H G) (small : Small G K) : Small H K := by
  obtain ⟨f, connected, disjoint, edges⟩ := minor
  obtain ⟨D, hk⟩ := small
  let B := fun i => Finset.univ.filter (fun v => ∃ a ∈ f v, a ∈ D.bag i)
  have mem (i : D.ι) (v : V) : v ∈ B i ↔ ∃ a ∈ f v, a ∈ D.bag i := by simp [B]
  have size (i : D.ι) : (B i).card ≤ (D.bag i).card := by
    have hs (v : ↥(B i)) : ∃ a : ↥(D.bag i), a.val ∈ f v.val := by
      obtain ⟨a,ha,hb⟩ := (mem i _).mp v.property
      exact ⟨⟨a,hb⟩,ha⟩
    choose g hg using hs
    apply Finset.card_le_card_of_injective (f := g)
    intro a b he
    apply Subtype.ext
    by_contra hn
    have hm := hg a
    rw [he] at hm
    exact Set.disjoint_left.mp (disjoint _ _ hn) hm (hg b)
  refine ⟨⟨D.ι, D.tree, D.isTree, B, ?_, ?_, ?_⟩, fun i => (size i).trans (hk i)⟩
  · intro v
    obtain ⟨a⟩ := (connected v).nonempty
    obtain ⟨i,hi⟩ := D.vertex_mem a.val
    exact ⟨i, (mem _ _).mpr ⟨a.val,a.property,hi⟩⟩
  · intro v w h
    obtain ⟨a,ha,b,hb,hab⟩ := edges v w h
    obtain ⟨i,hi,hj⟩ := D.edge_mem hab
    exact ⟨i, (mem _ _).mpr ⟨a,ha,hi⟩, (mem _ _).mpr ⟨b,hb,hj⟩⟩
  · intro v
    have he : {i | v ∈ B i} = {i | ∃ a ∈ f v, a ∈ D.bag i} := Set.ext fun i => mem i v
    rw [he]
    exact connected_union_along (connected v) (fun a => {i | a ∈ D.bag i})
      (fun a _ => D.connected a) (fun _ _ _ _ h => D.edge_mem h)

end Planar.Stack
end

-- Planar.MachineSeparator
section
/-!
# Separating a graph at at most two vertices

Using a minimum-cardinality separator ensures that each of two selected
components attaches to all separator vertices. This will allow the
separator to be completed to a clique on either side while keeping
both resulting graphs minors of the original graph.
-/

namespace Planar.Stack
open Planar.Tree Planar.Drawing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S A B C : Finset V}

def Disconnects (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∃ a b, a ∈ Finset.univ \ S ∧ b ∈ Finset.univ \ S ∧
    b ∉ componentFrom G (Finset.univ \ S) a

def Breakable (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ S : Finset V, S.card ≤ 2 ∧ Disconnects G S

structure Cutset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop where
  small : S.card ≤ 2
  disconnects : Disconnects G S
  minimal : ∀ T : Finset V, T.card < S.card → ¬Disconnects G T

theorem Breakable.exists_cutset (h : Breakable G) : ∃ S, Cutset G S := by
  let orders := {k : ℕ | ∃ S, Disconnects G S ∧ S.card = k}
  obtain ⟨S,hS,h⟩ := h
  have hn : orders.Nonempty := ⟨S.card,S,h,rfl⟩
  obtain ⟨U,hu,he⟩ := Nat.sInf_mem hn
  have hl : ∀ T, Disconnects G T → U.card ≤ T.card :=
    fun T ht => he.le.trans (Nat.sInf_le (s := orders) ⟨T,ht,rfl⟩)
  exact ⟨U, (hl S h).trans hS, hu, fun T hT ht => (not_lt.mpr (hl T ht)) hT⟩

theorem unbreakable (h : ¬Breakable G) : Resilient G := by
  intro v a
  let S : Finset V := {v,a}
  have hs : S.card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have he : Drawing.Except v a = (↑(Finset.univ \ S) : Set V) := by
    ext x
    simp [Drawing.Except, S]
  rw [he, joined_iff]
  intro x y
  let U := Finset.univ \ S
  have hy : y.val ∈ componentFrom G U x.val := by
    by_contra hn
    exact h ⟨S,hs,x.val,y.val,x.property,y.property,hn⟩
  have hc := componentFrom_spec G (show x.val ∈ U from x.property)
  exact (hc.connected.preconnected ⟨x.val,mem_componentFrom G x.property⟩
    ⟨y.val,hy⟩).map (G.induceHomOfLE hc.subset).toHom

theorem Cutset.external_eq (h : Cutset G S) (hc : Component G (Finset.univ \ S) C)
    (other : ∃ b ∈ Finset.univ \ S, b ∉ C) : external G C = S := by
  have hs : external G C ⊆ S := hc.external_subset (by simp [external_univ])
  by_contra hn
  have hlt : (external G C).card < S.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩)
  obtain ⟨b,hb,hb'⟩ := other
  obtain ⟨a,ha⟩ := hc.nonempty
  have he := component_of_connected hc.connected
  have ha' := he.subset ha
  have heq := he.unique (componentFrom_spec G ha') ha (mem_componentFrom G ha')
  apply h.minimal _ hlt
  exact ⟨a,b,ha', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    fun h => (Finset.mem_sdiff.mp hb).2 (hs h)⟩, by rw [← heq]; exact hb'⟩

structure Attached (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V) : Prop where
  subset : S ⊆ A
  link : ∃ D : Finset V, (G.induce (D : Set V)).Connected ∧ Disjoint D A ∧ S ⊆ external G D

structure ProperSplit (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V) : Prop where
  separation : Separation G A B
  overlap : A ∩ B = S
  small : S.card ≤ 2
  left : Attached G S A
  right : Attached G S B
  left_lt : A.card < Fintype.card V
  right_lt : B.card < Fintype.card V

theorem ProperSplit.sum (h : ProperSplit G S A B) :
    A.card + B.card ≤ Fintype.card V + 2 := by
  have he := Finset.card_union_add_card_inter A B
  rw [h.separation.covers,h.overlap,Finset.card_univ] at he
  exact he.ge.trans (Nat.add_le_add_left h.small _)

theorem Cutset.split (h : Cutset G S) {a b : V} (ha : a ∈ Finset.univ \ S)
    (hb : b ∈ Finset.univ \ S) (hne : b ∉ componentFrom G (Finset.univ \ S) a) :
    let C := componentFrom G (Finset.univ \ S) a
    ProperSplit G S (C ∪ S) (Finset.univ \ C) := by
  let C := componentFrom G (Finset.univ \ S) a
  let D := componentFrom G (Finset.univ \ S) b
  have hc : Component G (Finset.univ \ S) C := componentFrom_spec G ha
  have hd : Component G (Finset.univ \ S) D := componentFrom_spec G hb
  have hac : a ∈ C := mem_componentFrom G ha
  have hbd : b ∈ D := mem_componentFrom G hb
  have hdis : Disjoint D C := hd.disjoint_of_ne hc (fun he => hne (show b ∈ C from he ▸ hbd))
  have had : a ∉ D := fun h => Finset.disjoint_left.mp hdis h hac
  have hec := h.external_eq hc ⟨b,hb,hne⟩
  have hed := h.external_eq hd ⟨a,ha,had⟩
  have hs : S ⊆ Finset.univ \ C := fun _ h =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc' => (Finset.mem_sdiff.mp (hc.subset hc')).2 h⟩
  have hsep : Separated G (C ∪ S) (Finset.univ \ C) := by
    conv => lhs; rw [← hec]
    exact (separated_external G _ C (hec ▸ hs)).symm
  have hcov : C ∪ S ∪ (Finset.univ \ C) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
    tauto
  have hov : (C ∪ S) ∩ (Finset.univ \ C) = S := by
    refine Finset.Subset.antisymm ?_ (Finset.subset_inter Finset.subset_union_right hs)
    intro x hx
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_union.mp hl).resolve_left (Finset.mem_sdiff.mp hr).2
  have hsD : Disjoint D S :=
    Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp (hd.subset h)).2
  refine ⟨⟨hcov,hsep⟩,hov,h.small,
    ⟨Finset.subset_union_right,D,hd.connected,Finset.disjoint_union_right.mpr ⟨hdis,hsD⟩,
      by rw [hed]⟩,
    ⟨hs,C,hc.connected,disjoint_sdiff_self_right,by rw [hec]⟩, ?_, ?_⟩
  · rw [← Finset.card_univ]
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
      ⟨b,Finset.mem_univ _,fun h => (Finset.mem_union.mp h).elim hne (Finset.mem_sdiff.mp hb).2⟩
  · rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.sdiff_ssubset (Finset.subset_univ _) hc.nonempty)

end Planar.Stack
end

-- Planar.MachineBridge
section
/-!
# Completing a small separator on one side

The opposite connected component is assigned to one separator vertex.
When the separator has two vertices this realizes the additional edge by
a minor model. For smaller separators there are no new edges. No drawing
or choice of a particular connecting path is needed at run time.
-/

namespace Planar.Stack
open Planar.Tree Planar.Drawing SimpleGraph
open scoped Classical
variable {V W : Type} {G : SimpleGraph V} {A S : Finset V}

def completeOn (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ∈ S ∧ b ∈ S ∧ a ≠ b)
  symm := ⟨by
    rintro a b (h | ⟨ha,hb,hne⟩)
    · exact .inl h.symm
    · exact .inr ⟨hb,ha,hne.symm⟩⟩
  loopless := ⟨by
    rintro a (h | ⟨_,_,hne⟩)
    · exact h.ne rfl
    · exact hne rfl⟩

theorem completeOn_adj {a b : V} :
    (completeOn G S).Adj a b ↔ G.Adj a b ∨ a ∈ S ∧ b ∈ S ∧ a ≠ b := Iff.rfl

theorem completeOn_le : G ≤ completeOn G S := fun _ _ h => .inl h

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem Attached.minor (h : Attached G S A) (small : S.card ≤ 2) (e : W ↪ V)
    (into : ∀ i, e i ∈ A) : IsMinor ((completeOn G S).comap e) G := by
  by_cases hn : S.Nonempty
  case neg =>
    have he : completeOn G S = G := by
      ext a b
      simp [completeOn_adj, Finset.not_nonempty_iff_eq_empty.mp hn]
    rw [he]
    exact minor_embedding G e
  obtain ⟨a,ha⟩ := hn
  obtain ⟨D,hc,hd,hs⟩ := h.link
  have residual : (S.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha]; omega
  have pivot (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : x = a ∨ y = a := by
    by_contra! h
    exact hne (Finset.card_le_one_iff.mp residual
      (Finset.mem_erase.mpr ⟨h.1,hx⟩) (Finset.mem_erase.mpr ⟨h.2,hy⟩))
  let branch (i : W) : Set V := {e i} ∪ {x | e i = a ∧ x ∈ D}
  have own (i : W) : e i ∈ branch i := .inl rfl
  have conn (i : W) : (G.induce (branch i)).Connected := by
    have single : (G.induce ({e i} : Set V)).Preconnected := Preconnected.of_subsingleton
    by_cases hi : e i = a
    · obtain ⟨_,b,hb,hba⟩ := mem_external.mp (hs ha)
      have he : branch i = {e i} ∪ (D : Set V) := by ext x; simp [branch,hi]
      rw [he]
      exact connected_induce_union (v := e i) (w := b) single hc.preconnected rfl hb
        (by rw [hi]; exact hba.symm)
    · have he : branch i = {e i} := by ext x; simp [branch,hi]
      rw [he]
      exact ⟨single⟩
  have apart (i : W) : e i ∉ D := fun he => Finset.disjoint_left.mp hd he (into i)
  refine ⟨branch, conn, ?_, ?_⟩
  · intro i j hne
    refine Set.disjoint_left.mpr ?_
    rintro x (hi | ⟨hi,hx⟩) (hj | ⟨hj,hy⟩)
    · exact hne (e.injective ((show x = e i from hi).symm.trans hj))
    · exact apart i ((show x = e i from hi) ▸ hy)
    · exact apart j ((show x = e j from hj) ▸ hx)
    · exact hne (e.injective (hi.trans hj.symm))
  · intro i j hij
    change (completeOn G S).Adj (e i) (e j) at hij
    rcases hij with h | ⟨hi,hj,hne⟩
    · exact ⟨_,own i,_,own j,h⟩
    rcases pivot _ _ hi hj hne with he | he
    · obtain ⟨_,b,hb,h'⟩ := mem_external.mp (hs hj)
      exact ⟨b,.inr ⟨he,hb⟩,_,own j,h'⟩
    · obtain ⟨_,b,hb,h'⟩ := mem_external.mp (hs hi)
      exact ⟨_,own i,b,.inr ⟨he,hb⟩,h'.symm⟩

noncomputable def pieceGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S A : Finset (Fin n)) :=
  (completeOn G S).comap (number A)

theorem Attached.piece_minor {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S A : Finset (Fin n)} (h : Attached G S A) (small : S.card ≤ 2) :
    IsMinor (pieceGraph G S A) G :=
  h.minor small (number A) (number_mem A)

end Planar.Stack
end

-- Planar.MachinePieces
section
/-!
# Translating a child decomposition to the ambient graph

Child vertices are the indices of a sorted subset. Mapping every child
bag back gives a decomposition of the completed side, hence also of the
original side. A bag containing the whole separator exists by the clique
property and can be found by a scan of the named tree.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {m K : ℕ} {G : SimpleGraph (Fin m)} {S A : Finset (Fin m)}

noncomputable def liftPiece (G : SimpleGraph (Fin m)) (A : Finset (Fin m))
    (D : (G.comap (number A)).TreeDecomposition) : Piece G A where
  ι := D.ι
  tree := D.tree
  isTree := D.isTree
  bag i := (D.bag i).map (number A)
  inside := by
    intro i v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    exact number_mem _ _
  vertex_mem := by
    intro v hv
    obtain ⟨j,rfl⟩ := number_onto A v hv
    obtain ⟨i,hi⟩ := D.vertex_mem j
    exact ⟨i, (Finset.mem_map' _).mpr hi⟩
  edge_mem := by
    intro v hv w hw he
    obtain ⟨j,rfl⟩ := number_onto A v hv
    obtain ⟨k,rfl⟩ := number_onto A w hw
    obtain ⟨i,hi,hk⟩ := D.edge_mem (show (G.comap (number A)).Adj j k from he)
    exact ⟨i, (Finset.mem_map' _).mpr hi, (Finset.mem_map' _).mpr hk⟩
  connected := by
    intro v hv
    obtain ⟨j,rfl⟩ := number_onto A v hv
    have he : {i | number A j ∈ (D.bag i).map (number A)} = {i | j ∈ D.bag i} := by
      ext i
      simp
    rw [he]
    exact D.connected _

namespace Diagram

noncomputable def rename (A : Finset (Fin m)) (L : Diagram (Fin A.card)) :=
  L.alter (fun B => B.map (number A))

theorem Valid.rename {L : Diagram (Fin A.card)}
    (h : L.Valid (G.comap (number A)) Finset.univ K) :
    (Diagram.rename A L).Valid G A K := by
  obtain ⟨D,f,hf,hk⟩ := h.full
  refine ⟨liftPiece G A D, f, ⟨hf.inj,?_,hf.links⟩, ?_⟩
  · intro s B
    change (s, B) ∈ L.nodes.map (fun a => (a.1, a.2.map (number A))) ↔
      ∃ i : D.ι, f i = s ∧ (D.bag i).map (number A) = B
    constructor
    · intro h
      obtain ⟨⟨t,W⟩,hw,he⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨i,rfl,rfl⟩ := (hf.nodes _ _).mp hw
      exact ⟨i,rfl,rfl⟩
    · rintro ⟨i,rfl,rfl⟩
      exact List.mem_map.mpr ⟨_,(hf.nodes _ _).mpr ⟨i,rfl,rfl⟩,rfl⟩
  · intro i
    change ((D.bag i).map (number A)).card ≤ K
    rw [Finset.card_map]
    exact hk i

theorem Valid.ambient {L : Diagram (Fin A.card)} (h : L.Valid (pieceGraph G S A) Finset.univ K)
    (hs : S ⊆ A) : (Diagram.rename A L).Valid G A K ∧
      ∃ a ∈ (Diagram.rename A L).nodes, S ⊆ a.2 := by
  have hc : (Diagram.rename A L).Valid (completeOn G S) A K := Valid.rename h
  refine ⟨hc.mono (fun _ _ _ _ e => .inl e), ?_⟩
  obtain ⟨D,f,hf,_⟩ := hc
  obtain ⟨i,hi⟩ := D.clique_bag hs (fun _ hx _ hy hne => .inr ⟨hx,hy,hne⟩)
  exact ⟨_,hf.mem i,hi⟩

end Diagram

namespace Can
variable {X : Type} {x : X → Word} {n : X → ℕ}
    {U C : ∀ i, Finset (Fin (n i))}

theorem completed (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hs : Can x (fun i => setCode (U i))) :
    Can x (fun i => encode (completeOn (G i) (U i))) := by
  have hn := Can.graphParts G hg
  apply buildGraph _ hn.fst
  have he := varE x n
  have h := adj (n := fun u : EdgeCtx n => n u.1) (fun u => G u.1)
    (hg.liftE n) (a := fun u => u.2.1) (b := fun u => u.2.2) he.fst he.snd
  exact h.or (((hs.liftE n).memSet he.fst).and
    (((hs.liftE n).memSet he.snd).and (he.fst.eqV he.snd).neg))

theorem piece (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hs : Can x (fun i => setCode (U i))) (ha : Can x (fun i => setCode (C i))) :
    Can x (fun i => encode (pieceGraph (G i) (U i) (C i))) :=
  ha.numbering.comap (fun i => completeOn (G i) (U i)) (completed G hg hs) ha.card

theorem renameTree (hn : Can x (fun i => unary (n i))) (ha : Can x (fun i => setCode (C i)))
    {L : ∀ i, Diagram (Fin (C i).card)} (hl : Can x (fun i => (L i).code)) :
    Can x (fun i => (Diagram.rename (C i) (L i)).code) :=
  hl.mapTree (e := fun i => number (C i)) ha.numbering ha.card hn

end Can
end Planar.Stack
end

-- Planar.MachineFixedWitness
section
/-!
# Full witnesses below an arbitrary fixed cutoff

The graph order is unbounded, and the same machine handles every capacity
up to the chosen cutoff. A positive output includes the full named tree.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n K : X → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}

theorem Strategy.solves {good : ∀ i, Finset (Fin (n i)) → Prop} (h : Strategy x G K good) :
    Solves x G K := by
  obtain ⟨L, hl, ok⟩ := h.extract
  exact Solves.accept L hl (fun i => ⟨(ok i).1, (ok i).2.mono (allowance_start _)⟩)

theorem Solves.fixed (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (k : ℕ) : Solves x G (fun _ => k) := by
  have dec : Decides x (fun i => Small (G i) k) :=
    (Can.fixedCapacity G hg k).congr (fun _ => signedTreewidth_le_capacity_iff)
  apply Solves.of_positive dec
  let pos := {i // Small (G i) k}
  exact (Fixed.strategy (n := fun i : pos => n i.val) (G := fun i => G i.val) k
    (hg.reindex Subtype.val) (fun u => u.property)).solves

theorem Solves.bounded (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hk : Can x (fun i => unary (K i))) (limit : ℕ) (small : ∀ i, K i ≤ limit) :
    Solves x G K := by
  induction limit generalizing X with
  | zero =>
    have he : K = fun _ => 0 := funext (fun i => Nat.eq_zero_of_le_zero (small i))
    rw [he]
    exact .fixed G hg 0
  | succ limit ih =>
    have test : Decides x (fun i => K i ≤ limit) :=
      (hk.unary_le (b := fun _ => limit) (Can.const _ (unary limit))).decides (by intro i; simp)
    apply Solves.branch test.decide
    · let low := {i // decide (K i ≤ limit) = true}
      exact ih (X := low) (n := fun i => n i.val) (fun i => G i.val) (hg.reindex Subtype.val) (hk.reindex Subtype.val)
        (fun i => of_decide_eq_true i.property)
    · let high := {i // decide (K i ≤ limit) = false}
      have he : (fun i : high => K i.val) = fun _ => limit + 1 := by
        funext i
        have := small i.val
        have := of_decide_eq_false i.property
        omega
      rw [he]
      exact .fixed (X := high) (n := fun i => n i.val) (fun i => G i.val) (hg.reindex Subtype.val) _

/-- A witness-producing implementation on all valid planar capacity
queries implies the exact signed-width target. -/
theorem Solves.target (h : Solves Query.word (fun q => q.input.graph) Query.capacity) :
    Planar.Target := by
  have hd : CapacityDecision := h.decides.bit (by
    intro q
    rw [Query.answer, decide_eq_true_eq, signedTreewidth_le_capacity_iff]
    rfl)
  exact hd.target

end Planar.Stack
end

-- Planar.MachineRequest
section
/-!
# Polynomial recursion for planar decomposition requests

Unlike an optimization query, a recursive request may have capacity
larger than the graph order, for instance after a split. The capacity
stays unchanged in the recursion. Each smaller graph is supplied in the
original graph encoding.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical

structure GridInput where
  n : ℕ
  graph : SimpleGraph (Fin n)
  gridded : Drawing.Gridded graph

noncomputable def GridInput.word (g : GridInput) := encode g.graph

theorem GridInput.order_le (g : GridInput) : g.n ≤ g.word.length :=
  Nat.le_trans (Nat.le_succ _) (Input.length_bounds g.graph).1

structure Request where
  input : GridInput
  capacity : ℕ

namespace Request
open Planar.Stack.Bound

abbrev order (p : Request) := p.input.n
abbrev graph (p : Request) := p.input.graph
abbrev Result (p : Request) := Answer p.graph p.capacity

noncomputable def word (p : Request) := pair p.input.word (unary p.capacity)
noncomputable def output (p : Request) (a : Result p) := a.code

theorem parts : Can word (fun p => pair (encode p.graph) (unary p.capacity)) :=
  Can.refl word

theorem lower (p : Request) : p.order + p.capacity ≤ p.word.length := by
  have h : p.order ≤ p.input.word.length := p.input.order_le
  rw [word, length_pair, length_unary]
  omega

def workLimit := 2 * ((size + 1) * (size + 1)) + size + 1 + Answer.sizeLimit

theorem upper (p : Request) (a : Result p) (m : ℕ) (h : p.order + p.capacity ≤ m) :
    p.word.length + (p.output a).length ≤ workLimit m := by
  have ho : p.order ≤ m := by omega
  have hl := (Input.length_bounds p.graph).2
  rw [pow_two] at hl
  have hh : p.input.word.length ≤ (m+1)*(m+1) :=
    hl.trans (Nat.mul_le_mul (Nat.succ_le_succ ho) (Nat.succ_le_succ ho))
  have hs : (p.output a).length ≤ Answer.sizeLimit m :=
    a.code_le.trans (Answer.sizeLimit.mono ho)
  rw [word, length_pair, length_unary]
  simp only [workLimit, eval_add, eval_num, eval_mul, eval_size]
  omega

abbrev Context (kids : Request → List Request) := Returns kids Result
noncomputable def contextWord (kids : Request → List Request) : Context kids → Word :=
  Returns.word word output

def Local (kids : Request → List Request) : Prop :=
  Solves (contextWord kids) (fun u => u.node.graph) (fun u => u.node.capacity)

def rank (p : Request) := 2 * max 1 (p.order - 2) - 1

/-- All recursive children, including both sides of a separation, are
solved at the original capacity. -/
theorem recursive (kids : Request → List Request)
    (expand : Can word (fun p => pack word (kids p)))
    (budget : Budget kids rank)
    (shrink : ∀ p, ∀ a ∈ kids p, a.order ≤ p.order ∧ a.capacity = p.capacity)
    (combine : Local kids) :
    Solves word graph capacity := by
  have sub (p a : Request) (ha : Desc kids p a) :
      a.order + a.capacity ≤ p.word.length := by
    induction ha with
    | refl => exact lower p
    | @tail b a _ he ih =>
      obtain ⟨hl, hk⟩ := shrink b a he
      rw [hk]
      exact (Nat.add_le_add_right hl _).trans ih
  have time (p : Request) : rank p ≤ 2 * (p.word.length + 1) := by
    have := lower p
    unfold rank
    omega
  exact Can.recurseWith id kids rank output (Can.refl word) expand combine budget
    ⟨2 * (size + 1), time⟩ ⟨workLimit, fun p a ha b => upper a b _ (sub p a ha)⟩

theorem target (h : Solves word graph capacity) : Planar.Target :=
  (h.after (fun q : Query =>
    ⟨⟨q.input.n, q.input.graph, Drawing.gridded_of_drawing q.input.planar⟩, q.capacity⟩)
    (Can.refl Query.word)).target

end Request
end Planar.Stack
end

-- Planar.MachineRule
section
/-!
# Composable recursion rules for planar decomposition

A rule expansion sees the encoded request alone. The local solution
routine may use the original request and the list of child answers.
Rules can be combined by a decidable guard before constructing the
global recursion tree. Witnesses in the answers are full decompositions.
-/

namespace Planar.Stack.Request
open Planar.Tree OMA.S_b2_tcs_0771
variable {X Y : Type} {p : X → Request} {y : Y → Word}

inductive Replies : List Request → Word → Prop
  | nil : Replies [] []
  | cons {r : Request} {l : List Request} {w : Word} (a : Result r) :
      Replies l w → Replies (r :: l) (pair a.code w)

theorem Replies.bundle (l : List Request) (a : ∀ q ∈ l, Result q) :
    Replies l (pack (fun u => (a u.val u.property).code) l.attach) := by
  induction l with
  | nil => exact .nil
  | cons q l ih =>
    rw [List.attach_cons, Pack.cons, Pack.map]
    exact .cons _ (ih (fun r hr => a r (List.mem_cons_of_mem q hr)))

theorem Replies.take {c : Y → Request} {l : Y → List Request} {w : Y → Word}
    (h : ∀ i, Replies (c i :: l i) (w i)) (hw : Can y w) :
    ∃ (a : ∀ i, Result (c i)) (rest : Y → Word), Can y (fun i => (a i).code) ∧
      Can y rest ∧ ∀ i, Replies (l i) (rest i) := by
  have he (i : Y) : ∃ (a : Result (c i)) (r : Word),
      w i = pair a.code r ∧ Replies (l i) r := by
    have hh := h i
    generalize w i = v at hh ⊢
    cases hh with
    | cons a hr => exact ⟨a, _, rfl, hr⟩
  choose a r hr using he
  have hp := hw.congr (fun i => (hr i).1)
  exact ⟨a, r, hp.fst, hp.snd, fun i => (hr i).2⟩

noncomputable abbrev source (p : X → Request) (i : X) := (p i).word

def Admissible (p : Request) (l : List Request) : Prop :=
  (l.map rank).sum < rank p ∧ ∀ a ∈ l, a.order ≤ p.order ∧ a.capacity = p.capacity

def HasRule (p : X → Request) : Prop :=
  ∃ kids : X → List Request,
    Can (source p) (fun i => pack word (kids i)) ∧ (∀ i, Admissible (p i) (kids i)) ∧
    ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (w : Y → Word),
      Can y (fun j => (p (arg j)).word) → Can y w →
      (∀ j, Replies (kids (arg j)) (w j)) →
      Solves y (fun j => (p (arg j)).graph) (fun j => (p (arg j)).capacity)

namespace HasRule

theorem after (h : HasRule p) (arg : Y → X) : HasRule (fun j => p (arg j)) := by
  obtain ⟨k, hk, ha, solve⟩ := h
  exact ⟨fun j => k (arg j), hk.reindex arg, fun j => ha (arg j),
    fun f => solve (fun u => arg (f u))⟩

theorem cover (arg : Y → X) (onto : Function.Surjective arg)
    (h : HasRule (fun j => p (arg j))) : HasRule p := by
  choose f hf using onto
  simpa only [hf] using h.after f

theorem base (h : Solves (source p) (fun i => (p i).graph) (fun i => (p i).capacity)) :
    HasRule p := by
  refine ⟨fun _ => [], Can.const _ [], ?_, fun arg _ hx _ _ => h.after arg hx⟩
  intro i
  simp only [Admissible, List.map_nil, List.sum_nil, rank, List.not_mem_nil,
    false_implies, implies_true, and_true]
  omega

theorem branch {flag : X → Bool} (test : Can (source p) (fun i => [flag i]))
    (yes : HasRule (fun u : {i // flag i = true} => p u.val))
    (no : HasRule (fun u : {i // flag i = false} => p u.val)) : HasRule p := by
  obtain ⟨k, hk, ha, solve⟩ := yes
  obtain ⟨l, hl, hb, solve'⟩ := no
  let kids := fun i =>
    if h : flag i = true then k ⟨i,h⟩ else l ⟨i, by simpa using h⟩
  refine ⟨kids, test.branch ?_ ?_, ?_, ?_⟩
  · exact hk.congr (by intro i; simp [kids, i.property])
  · exact hl.congr (by intro i; simp [kids, i.property])
  · intro i
    unfold kids
    split
    next ht => exact ha ⟨i, ht⟩
    next hf => exact hb ⟨i, by simpa using hf⟩
  · intro Z z arg w hx hw hr
    apply Solves.branch (hx.trans (test.reindex arg))
    · let fst := {j : Z // flag (arg j) = true}
      let f := fun u : fst => (⟨arg u.val, u.property⟩ : {i // flag i = true})
      apply solve f (fun u => w u.val) (hx.reindex Subtype.val) (hw.reindex Subtype.val)
      intro u
      simpa only [kids, dif_pos u.property] using hr u.val
    · let snd := {j : Z // flag (arg j) = false}
      let f := fun u : snd => (⟨arg u.val, u.property⟩ : {i // flag i = false})
      apply solve' f (fun u => w u.val) (hx.reindex Subtype.val) (hw.reindex Subtype.val)
      intro u
      have hn : flag (arg u.val) ≠ true := by simp [u.property]
      simpa only [kids, dif_neg hn] using hr u.val

theorem solve (h : HasRule id) : Solves word graph capacity := by
  obtain ⟨k, hk, ha, localSolve⟩ := h
  apply Request.recursive k hk (fun i => (ha i).1) (fun i => (ha i).2)
  exact localSolve (fun u : Context k => u.node) (Returns.bundle output)
    (Returns.outer word output) (Returns.answers word output)
    (fun u => Replies.bundle (k u.node) u.answer)

theorem target (h : HasRule id) : Planar.Target := Request.target h.solve

end HasRule
end Planar.Stack.Request
end

-- Planar.MachineBranches
section
/-!
# Unary and binary decomposition branches

A one-child branch pays for one vertex deletion. A binary branch can
duplicate two vertices in its children. The two answers are decoded
in the order of the children's requests.
-/

namespace Planar.Stack.Request
open Planar.Tree OMA.S_b2_tcs_0771
variable {X : Type} {p : X → Request}

namespace HasRule

theorem single (child : X → Request)
    (hc : Can (source p) (source child))
    (size : ∀ i, 3 < (p i).order ∧ (child i).order < (p i).order ∧
      (child i).capacity = (p i).capacity)
    (merge : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
      (a : ∀ j, Result (child (arg j))), Can y (fun j => (p (arg j)).word) →
      Can y (fun j => (a j).code) →
      Solves y (fun j => (p (arg j)).graph) (fun j => (p (arg j)).capacity)) : HasRule p := by
  refine ⟨fun i => [child i], hc.pair (Can.const _ []), ?_, ?_⟩
  · intro i
    obtain ⟨ht,hl,hk⟩ := size i
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rank]
      omega
    · intro a ha
      rw [List.mem_singleton] at ha
      exact ha ▸ And.intro hl.le hk
  · intro Y y arg w hx hw hr
    obtain ⟨a, _, ha, _, _⟩ := Replies.take (c := fun i => child (arg i))
      (l := fun _ => []) hr hw
    exact merge arg a hx ha

theorem binary (left right : X → Request)
    (hl : Can (source p) (source left)) (hr : Can (source p) (source right))
    (size : ∀ i, 4 ≤ (p i).order ∧ (left i).order < (p i).order ∧
      (right i).order < (p i).order ∧ (left i).order + (right i).order ≤ (p i).order + 2 ∧
      (left i).capacity = (p i).capacity ∧ (right i).capacity = (p i).capacity)
    (merge : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
      (a : ∀ j, Result (left (arg j))) (b : ∀ j, Result (right (arg j))),
      Can y (fun j => (p (arg j)).word) → Can y (fun j => (a j).code) →
      Can y (fun j => (b j).code) →
      Solves y (fun j => (p (arg j)).graph) (fun j => (p (arg j)).capacity)) : HasRule p := by
  refine ⟨fun i => [left i, right i], hl.pair (hr.pair (Can.const _ [])), ?_, ?_⟩
  · intro i
    obtain ⟨ht,hle,hre,hs,hk,hk'⟩ := size i
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rank]
      omega
    · intro a ha
      simp at ha
      rcases ha with rfl | rfl
      · exact ⟨hle.le,hk⟩
      · exact ⟨hre.le,hk'⟩
  · intro Y y arg w hx hw replies
    obtain ⟨a, r, ha, hrest, rest⟩ := Replies.take (c := fun i => left (arg i))
      (l := fun i => [right (arg i)]) replies hw
    obtain ⟨b, _, hb, _, _⟩ := Replies.take (c := fun i => right (arg i))
      (l := fun _ => []) rest hrest
    exact merge arg a b hx ha hb

end HasRule

abbrev Large (limit : ℕ) := {p : Request // max 3 limit < p.capacity ∧ p.capacity < p.order}

theorem cutoff (limit : ℕ) (large : HasRule (fun p : Large limit => p.val)) : HasRule id := by
  have hn := Can.order graph parts.fst
  have hk := parts.snd
  let k := max 3 limit
  have low : Decides word (fun p => p.capacity ≤ k) :=
    (hk.unary_le (b := fun _ => k) (Can.const _ (unary k))).decides (by intro i; simp)
  have high : Decides word (fun p => p.order ≤ p.capacity) :=
    (hn.unary_le hk).decides (by intro i; simp)
  apply HasRule.branch low.decide
  · apply HasRule.base
    exact Solves.bounded (n := fun i : {p : Request // decide (p.capacity ≤ k) = true} =>
        i.val.order) (fun i => i.val.graph) (parts.fst.reindex Subtype.val)
      (hk.reindex Subtype.val) k (fun i => of_decide_eq_true i.property)
  · let bigger := {p : Request // decide (p.capacity ≤ k) = false}
    apply HasRule.branch (high.decide.reindex (fun p : bigger => p.val))
    · apply HasRule.base
      let highCap := {p : bigger // decide (p.val.order ≤ p.val.capacity) = true}
      exact Solves.trivial (n := fun i : highCap => i.val.val.order)
        (K := fun i => i.val.val.capacity) (G := fun i => i.val.val.graph)
        (hn.reindex (fun p : highCap => p.val.val))
        (fun i => of_decide_eq_true i.property)
    · let args := {p : bigger // decide (p.val.order ≤ p.val.capacity) = false}
      exact large.after (fun p : args => ⟨p.val.val,
        Nat.lt_of_not_ge (of_decide_eq_false p.val.property),
        Nat.lt_of_not_ge (of_decide_eq_false p.property)⟩)

end Planar.Stack.Request
end

-- Planar.MachineRestore
section
/-!
# Deleting and reinserting a vertex

The relabeling skips one arbitrary vertex of the larger order. Restoring
it maps every old bag into the larger graph and inserts the vertex in all
bags. No tree edges are modified and the size allowance is unchanged.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n : X → ℕ}
    {v : ∀ i, Fin (n i + 1)} {L : ∀ i, Diagram (Fin (n i))}

namespace Diagram
variable {m p K : ℕ} {G : SimpleGraph (Fin (m+1))} {w : Fin (m+1)}
    {D : Diagram (Fin m)}

def restore (L : Diagram (Fin m)) (v : Fin (m+1)) :=
  L.alter (fun B => insert v (B.map v.succAboveEmb))

theorem Sized.restore (h : D.Sized p) (w : Fin (m+1)) : (D.restore w).Sized p :=
  h.alter _

theorem Valid.restore (h : D.Valid (eraseVertex G w) Finset.univ K) :
    (D.restore w).Valid G Finset.univ (K+1) := by
  obtain ⟨T, f, ht, hk⟩ := h.full
  refine ⟨Piece.ofDecomposition (insertVertex w T), f, ⟨ht.inj, ?_, ht.links⟩, ?_⟩
  · intro s B
    change (s, B) ∈ D.nodes.map (fun a => (a.1, insert w (a.2.map w.succAboveEmb))) ↔
      ∃ i : T.ι, f i = s ∧ insert w ((T.bag i).map w.succAboveEmb) = B
    constructor
    · intro h
      obtain ⟨⟨t,A⟩, ha, he⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨i, rfl, rfl⟩ := (ht.nodes _ _).mp ha
      exact ⟨i, rfl, rfl⟩
    · rintro ⟨i, rfl, rfl⟩
      exact List.mem_map.mpr ⟨_, (ht.nodes _ _).mpr ⟨i, rfl, rfl⟩, rfl⟩
  · intro i
    exact (insertVertex_card (G := G) (v := w) T i).le.trans (Nat.succ_le_succ (hk i))

end Diagram

namespace Can

theorem skip (hv : Can x (fun i => vertexCode (v i))) :
    Relabel (m := n) (n := fun i => n i + 1) x (fun i => (v i).succAboveEmb) := by
  have ha := varV x n
  have ht := ha.unary_lt (hv.liftV n)
  apply (ht.ite ha (ha.cons true)).congr
  intro u
  change (if decide (u.2.val < (v u.1).val) then vertexCode u.2 else true :: vertexCode u.2)
    = vertexCode ((v u.1).succAbove u.2)
  by_cases h : u.2.val < (v u.1).val
  · rw [if_pos (decide_eq_true h), Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [if_neg (by simp [h]), Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt h)]
    simp [vertexCode, unary, List.replicate_succ]

theorem erase (G : ∀ i, SimpleGraph (Fin (n i + 1)))
    (hg : Can x (fun i => encode (G i))) (hv : Can x (fun i => vertexCode (v i))) :
    Can x (fun i => encode (eraseVertex (G i) (v i))) := by
  have hn := Can.graphParts (n := fun i => n i + 1) G hg
  have hm : Can x (fun i => unary (n i)) :=
    hn.fst.tail.congr (by intro i; simp [unary_tail])
  exact hv.skip.comap G hg hm

theorem restore (hl : Can x (fun i => (L i).code)) (hv : Can x (fun i => vertexCode (v i)))
    (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => ((L i).restore (v i)).code) := by
  have hm : Can x (fun i => unary (n i + 1)) :=
    (hn.cons true).congr (by intro i; simp [unary, List.replicate_succ])
  have he := hl.mapTree (e := fun i => (v i).succAboveEmb) hv.skip hn hm
  apply (he.insertTree hv hm).congr
  intro i
  simp [Diagram.restore, Diagram.alter, List.map_map, Function.comp_def]

end Can
end Planar.Stack
end

-- Planar.MachineUpgrade
section
/-!
# Reduction to improving a decomposition by one

On a designated class of large requests we delete the last vertex and
solve the smaller instance at the same capacity. A negative answer rules
out the original request by restriction. A positive answer is restored by
inserting the deleted vertex into every bag. The only remaining operation
is improving this restored decomposition by one, or certifying failure.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n K : X → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}

theorem Can.resultBit {a : ∀ i, Answer (G i) (K i)}
    (h : Can x (fun i => (a i).code)) : Can x (fun i => [(a i).yes]) :=
  h.test (fun b => b.getD false)

theorem Can.resultTree {a : ∀ i, Answer (G i) (K i)}
    (h : Can x (fun i => (a i).code)) : Can x (fun i => (a i).tree.code) := h.tail

namespace Request
variable {limit : ℕ} {active : Request → Prop}

/-- The residual one-step problem on a chosen input class. -/
def Upgrade (limit : ℕ) (active : Request → Prop) : Prop :=
  ∀ {X : Type} {x : X → Word} (p : X → Request)
    (L : ∀ i, Diagram (Fin (p i).order)),
    Can x (source p) → Can x (fun i => (L i).code) →
    (∀ i, max 3 limit < (p i).capacity ∧ (p i).capacity < (p i).order ∧ active (p i)) →
    (∀ i, (L i).Valid (p i).graph Finset.univ ((p i).capacity + 1)) →
    (∀ i, (L i).Sized (allowance (p i).order)) →
    Solves x (fun i => (p i).graph) (fun i => (p i).capacity)

structure NonemptyCase (limit : ℕ) (active : Request → Prop) where
  n : ℕ
  G : SimpleGraph (Fin (n+1))
  grid : Drawing.Gridded G
  K : ℕ
  hi : max 3 limit < K
  lo : K < n+1
  ok : active ⟨⟨n+1,G,grid⟩,K⟩

namespace NonemptyCase

def parent (p : NonemptyCase limit active) : Request := ⟨⟨p.n+1,p.G,p.grid⟩,p.K⟩

def child (p : NonemptyCase limit active) : Request :=
  ⟨⟨p.n, eraseVertex p.G (Fin.last p.n),
    p.grid.minor (minor_embedding p.G (Fin.last p.n).succAboveEmb)⟩,p.K⟩

theorem data :
    Can (source (parent (limit := limit) (active := active)))
      (fun p => pair (encode p.G) (unary p.K)) := Can.refl _

theorem order :
    Can (source (parent (limit := limit) (active := active))) (fun p => unary p.n) := by
  have hn := Can.order (n := fun p : NonemptyCase limit active => p.n+1)
    (fun p => p.G) data.fst
  exact hn.tail.congr (by intro i; simp [unary_tail])

theorem smaller :
    Can (source (parent (limit := limit) (active := active))) (source child) := by
  have h := Can.erase (n := fun p : NonemptyCase limit active => p.n)
    (fun p => p.G) data.fst (v := fun p => Fin.last p.n) order
  exact h.pair data.snd

theorem merge (upgrade : Upgrade limit active) (p : X → NonemptyCase limit active)
    (a : ∀ i, Result (child (p i))) (hp : Can x (fun i => (parent (p i)).word))
    (ha : Can x (fun i => (a i).code)) :
    Solves x (fun i => (parent (p i)).graph) (fun i => (parent (p i)).capacity) := by
  have hy : Can x (fun i => [(a i).yes]) := ha.resultBit
  apply Solves.branch hy
  · let yes := {i // (a i).yes = true}
    let q := fun i : yes => p i.val
    let tree := fun i : yes => (a i.val).tree
    let v := fun i : yes => Fin.last (q i).n
    have hc : Can (fun i : yes => x i.val) (fun i => (tree i).code) :=
      ha.resultTree.reindex Subtype.val
    have hn := (hp.trans (order.reindex p)).reindex (fun i : yes => i.val)
    have hr := Can.restore (n := fun i : yes => (q i).n) (L := tree) (v := v) hc hn hn
    refine upgrade (fun i => (q i).parent) (fun i => (tree i).restore (v i))
      (hp.reindex Subtype.val) hr (fun i => ⟨(q i).hi,(q i).lo,(q i).ok⟩) ?_ ?_
    · intro i
      exact Diagram.Valid.restore (G := (q i).G) (w := v i) ((a i.val).valid i.property)
    · intro i
      exact ((a i.val).size.restore (v i)).mono (allowance_mono (Nat.le_succ _))
  · apply Solves.reject
    intro i h
    exact (a i.val).negative i.property (Small.erase h (Fin.last (p i.val).n))

theorem rule (h : Upgrade limit active) :
    HasRule (parent (limit := limit) (active := active)) := by
  refine HasRule.single child smaller ?_ (merge h)
  intro p
  have := p.hi
  have := p.lo
  exact ⟨show 3 < p.n+1 by omega, Nat.lt_succ_self _, rfl⟩

end NonemptyCase

theorem Upgrade.rule (h : Upgrade limit active) (p : X → Request)
    (eligible : ∀ i, max 3 limit < (p i).capacity ∧ (p i).capacity < (p i).order ∧ active (p i)) :
    HasRule p := by
  have pos (q : Request) (hq : max 3 limit < q.capacity ∧ q.capacity < q.order ∧ active q) :
      ∃ r : NonemptyCase limit active, r.parent = q := by
    rcases q with ⟨⟨_ | n,G,hg⟩,k⟩
    · exact (Nat.not_lt_zero _ hq.2.1).elim
    · exact ⟨⟨n,G,hg,k,hq.1,hq.2.1,hq.2.2⟩, rfl⟩
  choose r hr using fun i => pos (p i) (eligible i)
  simpa only [hr] using (NonemptyCase.rule h).after r

theorem Upgrade.target (h : Upgrade limit (fun _ => True)) : Planar.Target :=
  (cutoff limit (h.rule (fun q : Large limit => q.val)
    (fun q => ⟨q.property.1,q.property.2,trivial⟩))).target

end Request
end Planar.Stack
end

-- Planar.MachineMerge
section
/-!
# Joining positive child answers and propagating negative answers

The separator is a clique in both children. Find one containing bag on
each side and connect the trees by an edge. If a child is negative then
a decomposition of the parent would contradict monotonicity under minors.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n K : X → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    {S A B : ∀ i, Finset (Fin (n i))}

theorem mergePositive (G : ∀ i, SimpleGraph (Fin (n i))) (K : X → ℕ)
    (hn : Can x (fun i => unary (n i))) (large : ∀ i, 4 ≤ n i)
    (split : ∀ i, ProperSplit (G i) (S i) (A i) (B i))
    (hs : Can x (fun i => setCode (S i))) (ha : Can x (fun i => setCode (A i)))
    (hb : Can x (fun i => setCode (B i)))
    {L : ∀ i, Diagram (Fin (A i).card)} {R : ∀ i, Diagram (Fin (B i).card)}
    (hl : Can x (fun i => (L i).code)) (hr : Can x (fun i => (R i).code))
    (left : ∀ i, (L i).Valid (pieceGraph (G i) (S i) (A i)) Finset.univ (K i))
    (right : ∀ i, (R i).Valid (pieceGraph (G i) (S i) (B i)) Finset.univ (K i))
    (sl : ∀ i, (L i).Sized (allowance (A i).card))
    (sr : ∀ i, (R i).Sized (allowance (B i).card)) :
    Solves x G K := by
  let l := fun i => Diagram.rename (A i) (L i)
  let r := fun i => Diagram.rename (B i) (R i)
  have pl (i : X) := (left i).ambient (split i).left.subset
  have pr (i : X) := (right i).ambient (split i).right.subset
  have h₁ := hn.renameTree ha hl
  have h₂ := hn.renameTree hb hr
  obtain ⟨a,ma,ca⟩ := h₁.treeAnchor hn hs (fun i => (pl i).2)
  obtain ⟨b,mb,cb⟩ := h₂.treeAnchor hn hs (fun i => (pr i).2)
  refine Solves.accept (fun i => (l i).join (r i) (a i).1 (b i).1)
    (h₁.treeJoin h₂ ca cb) ?_
  intro i
  have h := split i
  have ht := (pl i).1.join (pr i).1 h.separation.sep (ma i).1 (mb i).1
    (by rw [h.overlap]; exact (ma i).2) (by rw [h.overlap]; exact (mb i).2)
  rw [h.separation.covers] at ht
  have hm : (l i).Sized (allowance (A i).card) := (sl i).alter _
  have hn' : (r i).Sized (allowance (B i).card) := (sr i).alter _
  have limit := allowance_split (m := n i) (a := (A i).card) (b := (B i).card)
    (large i) (by simpa using h.left_lt) (by simpa using h.right_lt) (by simpa using h.sum)
  exact ⟨ht, (hm.join hn' (ma i).1 (mb i).1).mono limit⟩

theorem mergeSplit (G : ∀ i, SimpleGraph (Fin (n i))) (K : X → ℕ)
    (hn : Can x (fun i => unary (n i))) (large : ∀ i, 4 ≤ n i)
    (split : ∀ i, ProperSplit (G i) (S i) (A i) (B i))
    (hs : Can x (fun i => setCode (S i))) (ha : Can x (fun i => setCode (A i)))
    (hb : Can x (fun i => setCode (B i)))
    (a : ∀ i, Answer (pieceGraph (G i) (S i) (A i)) (K i))
    (b : ∀ i, Answer (pieceGraph (G i) (S i) (B i)) (K i))
    (ca : Can x (fun i => (a i).code)) (cb : Can x (fun i => (b i).code)) :
    Solves x G K := by
  let yes := fun i => (a i).yes = true ∧ (b i).yes = true
  have test : Decides x yes :=
    (ca.resultBit.decides (fun _ => Iff.rfl)).and (cb.resultBit.decides (fun _ => Iff.rfl))
  apply Solves.branch test.decide
  · let args := {i // decide (yes i) = true}
    let f := fun u : args => u.val
    have ok (u : args) : yes (f u) := of_decide_eq_true u.property
    exact mergePositive (n := fun u => n (f u)) (fun u => G (f u)) (fun u => K (f u))
      (hn.reindex f) (fun u => large (f u)) (fun u => split (f u))
      (hs.reindex f) (ha.reindex f) (hb.reindex f)
      (L := fun u => (a (f u)).tree) (R := fun u => (b (f u)).tree)
      (ca.resultTree.reindex f) (cb.resultTree.reindex f)
      (fun u => (a (f u)).valid (ok u).1) (fun u => (b (f u)).valid (ok u).2)
      (fun u => (a (f u)).size) (fun u => (b (f u)).size)
  · apply Solves.reject
    intro u h
    have s := split u.val
    exact of_decide_eq_false u.property
      ⟨(a u.val).iff.mpr (small_minor (s.left.piece_minor s.small) h),
       (b u.val).iff.mpr (small_minor (s.right.piece_minor s.small) h)⟩

end Planar.Stack
end

-- Planar.MachineSeparatorSearch
section
/-!
# Finding a smallest separator of size at most two

A bounded tuple supplies every candidate separator, including the empty
set. The test only needs component growth on the remaining vertices.
Repeating the test over strictly smaller candidates lets us select a
minimum-cardinality separator without sorting.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n : X → ℕ}
    {S : ∀ i, Finset (Fin (n i))}

theorem Bag.bind_value (hn : Can x (fun i => unary (n i))) (k : ℕ) :
    Can (Bag.domain hn k).bind (fun u => setCode (Bag.value k u.2)) := by
  let d := Bag.domain hn k
  have hb : Can d.bind (fun u => Bag.code k u.2) :=
    d.var.congr (by intro u; exact Bag.domain_code _ _ _ _)
  exact Bag.can_value k (d.lift hn) Sigma.snd hb

def Far {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) (p : Fin m × Fin m) :=
  p.1 ∈ Finset.univ \ S ∧ p.2 ∈ Finset.univ \ S ∧
  p.2 ∉ componentFrom G (Finset.univ \ S) p.1

theorem far_iff {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
    (∃ p, Far G S p) ↔ Disconnects G S := by simp [Far, Disconnects]

namespace Can

theorem someBag (hn : Can x (fun i => unary (n i))) (k : ℕ)
    (P : ∀ i, Finset (Fin (n i)) → Prop)
    (test : Decides (Bag.domain hn k).bind (fun u => P u.1 (Bag.value k u.2))) :
    Decides x (fun i => ∃ B : Finset (Fin (n i)), B.card ≤ k ∧ P i B) := by
  apply ((Bag.domain hn k).ex (fun i b => P i (Bag.value k b)) test).congr
  intro i
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨_,Bag.size k b,hb⟩
  · rintro ⟨B,hB,h⟩
    obtain ⟨b,rfl⟩ := Bag.covers k B hB
    exact ⟨b,h⟩

theorem far (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hn : Can x (fun i => unary (n i))) (hs : Can x (fun i => setCode (S i))) :
    Decides ((Domain.fin hn).product (Domain.fin hn)).bind
      (fun u => Far (G u.1) (S u.1) u.2) := by
  have hu := hn.diff hn.univSet hs
  let d := Domain.fin hn
  let pairs := d.product d
  let m := fun u : Σ i, Fin (n i) × Fin (n i) => n u.1
  let U := fun i => Finset.univ \ S i
  have hv : Can pairs.bind (fun u => Stack.pair (vertexCode u.2.1) (vertexCode u.2.2)) :=
    pairs.var
  have h := pairs.lift hu
  have hc := Can.component (n := m) (fun u => G u.1) (pairs.lift hg)
    (U := fun u => U u.1) h (a := fun u => u.2.1) hv.fst
  exact (h.memSet hv.fst).and ((h.memSet hv.snd).and (hc.memSet hv.snd).neg)

theorem disconnects (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hs : Can x (fun i => setCode (S i))) : Decides x (fun i => Disconnects (G i) (S i)) := by
  have hn := Can.order G hg
  let d := Domain.fin hn
  exact ((d.product d).ex (fun i => Far (G i) (S i)) (far G hg hn hs)).congr
    (fun _ => far_iff _ _)

theorem breakable (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i))) :
    Decides x (fun i => Breakable (G i)) := by
  have hn := Can.order G hg
  let d := Bag.domain hn 2
  exact hn.someBag 2 (fun i => Disconnects (G i))
    (disconnects (n := fun u : Σ i, Bag.Name 2 (n i) => n u.1)
      (fun u => G u.1) (d.lift hg) (Bag.bind_value hn 2))

theorem smallerBreak (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hs : Can x (fun i => setCode (S i))) :
    Decides x (fun i => ∃ B : Finset (Fin (n i)),
      B.card ≤ 2 ∧ B.card < (S i).card ∧ Disconnects (G i) B) := by
  have hn := Can.order G hg
  let d := Bag.domain hn 2
  have hb := Bag.bind_value hn 2
  have hd := disconnects (n := fun u : Σ i, Bag.Name 2 (n i) => n u.1)
    (fun u => G u.1) (d.lift hg) hb
  have hl := hb.card.unary_lt (d.lift hs.card)
  exact hn.someBag 2 (fun i B => B.card < (S i).card ∧ Disconnects (G i) B)
    ((hl.decides (by intro u; simp)).and hd)

theorem cutset (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (br : ∀ i, Breakable (G i)) :
    ∃ B : ∀ i, Finset (Fin (n i)), Can x (fun i => setCode (B i)) ∧
      ∀ i, Cutset (G i) (B i) := by
  have hn := Can.order G hg
  let d := Bag.domain hn 2
  let m := fun u : Σ i, Bag.Name 2 (n i) => n u.1
  let p := fun i (b : Bag.Name 2 (n i)) => Cutset (G i) (Bag.value 2 b)
  have ex (i : X) : ∃ b, p i b := by
    obtain ⟨B,hB⟩ := (br i).exists_cutset
    obtain ⟨b,rfl⟩ := Bag.covers 2 B hB.small
    exact ⟨b,hB⟩
  have hb := Bag.bind_value hn 2
  have hd := disconnects (n := m) (fun u => G u.1) (d.lift hg) hb
  have hl := smallerBreak (n := m) (fun u => G u.1) (d.lift hg) hb
  have test : Decides d.bind (fun u => p u.1 u.2) := by
    apply (hd.and hl.neg).congr
    intro u
    have hs := Bag.size 2 u.2
    constructor
    · rintro ⟨h,hl⟩
      exact ⟨hs,h,fun B hb ht => hl ⟨B,hb.le.trans hs,hb,ht⟩⟩
    · rintro ⟨hs,h,hl⟩
      exact ⟨h,fun ⟨B,_,hb,ht⟩ => hl B hb ht⟩
  obtain ⟨a,ha,code⟩ := d.pick p test ex
  have hc : Can x (fun i => Bag.code 2 (a i)) :=
    code.congr (by intro i; exact Bag.domain_code _ _ _ _)
  exact ⟨fun i => Bag.value 2 (a i), Bag.can_value 2 hn a hc, ha⟩

theorem properSplit (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (br : ∀ i, Breakable (G i)) :
    ∃ S A B : ∀ i, Finset (Fin (n i)), Can x (fun i => setCode (S i)) ∧
      Can x (fun i => setCode (A i)) ∧ Can x (fun i => setCode (B i)) ∧
      ∀ i, ProperSplit (G i) (S i) (A i) (B i) := by
  obtain ⟨S,hs,hcut⟩ := cutset G hg br
  have hn := Can.order G hg
  let d := Domain.fin hn
  obtain ⟨p,hp,hc⟩ := (d.product d).pick (fun i => Far (G i) (S i)) (far G hg hn hs)
    (fun i => (far_iff _ _).mpr (hcut i).disconnects)
  have hv : Can x (fun i => Stack.pair (vertexCode (p i).1) (vertexCode (p i).2)) := hc
  let C := fun i => componentFrom (G i) (Finset.univ \ S i) (p i).1
  have hC := component G hg (hn.diff hn.univSet hs) hv.fst
  exact ⟨S, fun i => C i ∪ S i, fun i => Finset.univ \ C i, hs, hn.union hC hs,
    hn.diff hn.univSet hC, fun i => (hcut i).split (hp i).1 (hp i).2.1 (hp i).2.2⟩

end Can
end Planar.Stack
end

-- Planar.MachineResilient
section
/-!
# Reduction to one-step improvement on resilient planar graphs

First solve the bounded capacities and trivial large capacities. Split
any remaining graph with a separator of size at most two and complete
that separator to a clique on both sides. Otherwise deleting any two
vertices, even the same vertex twice, leaves a preconnected induced
graph. In this case solve one vertex deletion and lift its answer to a
coarse decomposition. All cases share one polynomial-time recursion
bound, and all recursive graphs retain the grid-minor promise.
-/

namespace Planar.Stack.Request
open Planar.Tree Planar.Drawing OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {limit : ℕ}

noncomputable def piece (p : Request) (S A : Finset (Fin p.order))
    (h : Attached p.graph S A) (small : S.card ≤ 2) : Request :=
  ⟨⟨A.card,pieceGraph p.graph S A,p.input.gridded.minor (h.piece_minor small)⟩,p.capacity⟩

theorem splitRule (p : X → Request) (size : ∀ i, 4 ≤ (p i).order)
    (eligible : ∀ i, Breakable (p i).graph) : HasRule p := by
  let n := fun i => (p i).order
  let g := fun i => (p i).graph
  have hp := parts.reindex p
  have hg := hp.fst
  have hn := Can.order (n := n) g hg
  obtain ⟨S,A,B,hs,ha,hb,split⟩ := Can.properSplit (n := n) g hg eligible
  let l := fun i => (p i).piece (S i) (A i) (split i).left (split i).small
  let r := fun i => (p i).piece (S i) (B i) (split i).right (split i).small
  have hl : Can (source p) (source l) := (Can.piece (n := n) g hg hs ha).pair hp.snd
  have hr : Can (source p) (source r) := (Can.piece (n := n) g hg hs hb).pair hp.snd
  refine HasRule.binary l r hl hr ?_ ?_
  · intro i
    have s := split i
    refine ⟨size i,?_,?_,?_,rfl,rfl⟩
    · exact (show (A i).card < n i by simpa using s.left_lt)
    · exact (show (B i).card < n i by simpa using s.right_lt)
    · exact (show (A i).card + (B i).card ≤ n i + 2 by simpa using s.sum)
  · intro Y y arg a b hx ca cb
    exact mergeSplit (n := fun j => n (arg j)) (fun j => g (arg j))
      (fun j => (p (arg j)).capacity) (hx.trans (hn.reindex arg))
      (fun j => size (arg j)) (fun j => split (arg j))
      (hx.trans (hs.reindex arg)) (hx.trans (ha.reindex arg)) (hx.trans (hb.reindex arg))
      a b ca cb

def Robust (p : Request) : Prop := Resilient p.graph

theorem Upgrade.resilient_rule (h : Upgrade limit Robust) : HasRule id := by
  apply cutoff limit
  let p := fun i : Large limit => i.val
  have hg := parts.fst.reindex p
  have test := Can.breakable (n := fun i => (p i).order) (fun i => (p i).graph) hg
  apply HasRule.branch test.decide
  · apply splitRule
    · intro u
      have hh := u.val.property.1
      have hl := u.val.property.2
      change 4 ≤ u.val.val.order
      omega
    · exact fun u => of_decide_eq_true u.property
  · apply h.rule
    intro u
    exact ⟨u.val.property.1, u.val.property.2, unbreakable (of_decide_eq_false u.property)⟩

theorem Upgrade.resilient_target (h : Upgrade limit Robust) : Planar.Target :=
  h.resilient_rule.target

end Planar.Stack.Request
end

-- Planar.MachineCandidate
section
/-!
# Reduction to local certificates for tight bags

Test each coarse node. A single rejection suffices. When all tests succeed
the verified growth procedure combines their bounded partial solutions
into a new decomposition. This yields a reduction from the exact machine
target to a local task on resilient graphs, with no coarse tree required
as input to that task.
-/

namespace Planar.Stack
open Planar.Tree Diagram OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {L : ∀ i, Diagram (Fin (n i))}

theorem Coarse.solve (hg : Can x (fun i => encode (G i))) (hk : Can x (fun i => unary (K i)))
    (hl : Can x (fun i => (L i).code)) (valid : ∀ i, (L i).Valid (G i) Finset.univ (K i + 1))
    (rows : Certifies (entryWord x (fun i => @nodeCode (n i)) (fun i => (L i).nodes))
      (fun e => G e.arg) (fun e => K e.arg) (fun e => e.val.2)) :
    Solves x G K := by
  let l := fun i => (L i).nodes
  obtain ⟨a,ha,ok⟩ := rows
  let pass := fun i (b : Word × Finset (Fin (n i))) =>
    ∀ h : b ∈ l i, (a ⟨i,b,h⟩).1 = true
  let all := fun i => ∀ b ∈ l i, pass i b
  have ht : Decides x all := by
    apply Decides.forall_mem hl.treeNodes pass
    apply (ha.test (fun b => b.getD false)).decides
    exact fun e => ⟨fun h _ => h,fun h => h e.mem⟩
  apply Solves.branch ht.decide
  · let arg := fun u : {i // decide (all i) = true} => u.val
    have hu : Supplied (fun u => x (arg u)) (fun u => G (arg u))
        (fun u => K (arg u)) (fun u => L (arg u)) := by
      refine ⟨hg.reindex arg,hk.reindex arg,hl.reindex arg,fun u => valid (arg u),?_⟩
      intro Y y t b hx hb mem
      let e := fun j => (⟨arg (t j),b j,mem j⟩ : Entry l)
      have hr := (hx.pair hb).trans (ha.reindex e)
      refine ⟨fun j => (a (e j)).2,hr.tail,fun j => (ok (e j)).2 ?_⟩
      have hh : all (arg (t j)) := of_decide_eq_true (t j).property
      exact hh (b j) (mem j) (mem j)
    exact hu.solve
  · apply Solves.reject
    intro u h
    exact of_decide_eq_false u.property
      (fun b _ m => (ok ⟨u.val,b,m⟩).1 h)

namespace Request
variable {limit : ℕ} {active : Request → Prop}

/-- Only tight candidate sets of cardinality K+1 receive the expensive test. -/
def Tight (limit : ℕ) (active : Request → Prop) : Prop :=
  ∀ {X : Type} {x : X → Word} (p : X → Request)
    (W : ∀ i, Finset (Fin (p i).order)),
    Can x (source p) → Can x (fun i => setCode (W i)) →
    (∀ i, max 3 limit < (p i).capacity ∧ (p i).capacity < (p i).order ∧ active (p i)) →
    (∀ i, (W i).card = (p i).capacity + 1) →
    Certifies x (fun i => (p i).graph) (fun i => (p i).capacity) W

theorem Tight.upgrade (h : Tight limit active) : Upgrade limit active := by
  intro X x p L hp hl large valid _
  let n := fun i => (p i).order
  let f := fun i => @nodeCode (n i)
  let l := fun i => (L i).nodes
  have data := hp.trans (parts.reindex p)
  apply Coarse.solve (n := n) (G := fun i => (p i).graph) (K := fun i => (p i).capacity)
    data.fst data.snd hl valid
  have a := Can.item x f l
  unfold f nodeCode at a
  apply Certifies.tight (data.snd.inEntry f l) a.snd
  · intro e
    obtain ⟨D,name,hp',small⟩ := valid e.arg
    obtain ⟨i,_,he⟩ := (hp'.nodes e.val.1 e.val.2).mp e.mem
    rw [← he]
    exact small i
  · let M := {e : Entry l // e.val.2.card = (p e.arg).capacity + 1}
    let t := fun u : M => u.val
    exact h (fun u => p (t u).arg) (fun u => (t u).val.2)
      ((hp.inEntry f l).reindex t) (a.snd.reindex t)
      (fun u => large (t u).arg) (fun u => u.property)

theorem Tight.resilient_target (h : Tight limit Robust) : Planar.Target :=
  Upgrade.resilient_target (limit := limit) (Tight.upgrade h)

end Request
end Planar.Stack
end

-- Planar.TreeSubsetDomain
section
/-!
# State domains for subsets of a mask

The elements of the domain are arbitrary subsets of the designated
small mask. Their words are ordinary ambient mask codes. The polynomial
assumption is needed only for the powerset of this one mask.
-/

namespace Planar.Stack.Domain

variable {X : Type} {x : X → Word} {A : X → Type}
    {code : ∀ i, A i → Word} {l : ∀ i, List (A i)} {U : ∀ i, Finset (A i)}

/-- Assign a type to an enumerated family, discarding repeats. -/
noncomputable def fromList [∀ i, DecidableEq (A i)] (p : ∀ i, A i → Prop)
    (inj : ∀ i, Function.Injective (code i)) (hl : Can x (fun i => pack (code i) (l i)))
    (spec : ∀ i a, a ∈ l i ↔ p i a) : Domain x (fun i => {a // p i a}) := by
  let L := fun i => (l i).dedup
  have he (i) (a) : a ∈ L i ↔ p i a := by simp [L,spec]
  let g := fun i (z : {a // a ∈ L i}) => (⟨z.val,(he i _).mp z.property⟩ : {a // p i a})
  let rows := fun i => (L i).attach.map (g i)
  have eq (i) : (rows i).map Subtype.val = L i := by
    unfold rows
    rw [List.map_map]
    exact List.attach_map_subtype_val _
  refine ⟨fun i a => code i a.val,fun i _ _ h => Subtype.ext (inj i h),rows,?_,?_,?_⟩
  · intro i a
    have hm : a.val ∈ (rows i).map Subtype.val := by rw [eq]; exact (he i _).mpr a.property
    obtain ⟨b,hb,hv⟩ := List.mem_map.mp hm
    exact (Subtype.ext hv : b = a) ▸ hb
  · intro i
    apply List.Nodup.of_map Subtype.val
    rw [eq]
    exact List.nodup_dedup _
  · apply (hl.dedup inj).congr
    intro i
    exact (congrArg (pack (code i)) (eq i)).symm.trans (Pack.map _ _ _)

variable [∀ i, DecidableEq (A i)] (d : Domain x A)

theorem asSet (hl : Can x (fun i => pack (d.code i) (l i))) :
    Can x (fun i => d.subsetCode i (l i).toFinset) := by
  have ht := Decides.mem (repr := fun u : Σ i, A i => d.code u.1)
    (l := fun u => l u.1) (a := Sigma.snd) (fun u => d.inj _) d.var (d.lift hl)
  exact d.collectSet _ (ht.congr (by intro u; simp))

noncomputable def smallSubsets (hu : Can x (fun i => d.subsetCode i (U i)))
    (small : ∃ q : Bound, ∀ i, 2 ^ (U i).card ≤ q (x i).length) :
    Domain x (fun i => {S : Finset (A i) // S ⊆ U i}) := by
  let L := fun i => d.selected i (fun a => a ∈ U i)
  have hL : Can x (fun i => pack (d.code i) (L i)) := hu
  have len (i : X) : (L i).length = (U i).card := by
    have he : (L i).toFinset = U i := by ext a; simp [L]
    rw [← List.toFinset_card_of_nodup (d.selected_nodup _ _),he]
  have hs := hL.sublists (by simpa only [len] using small)
  let r := fun i => (L i).sublists'
  let arg := fun u : Entry r => u.arg
  let f := fun i => pack (d.code i)
  have h := (d.pull arg (Can.outer x f r)).asSet (l := fun t : Entry r => t.val)
    (Can.item x f r)
  have ht := hs.mapList (B := fun i => Finset (A i)) d.subsetCode (fun _ => List.toFinset) h
  refine fromList (fun i S => S ⊆ U i) d.subsetCode_injective ht ?_
  intro i S
  constructor
  · intro hm
    obtain ⟨s,hsub,rfl⟩ := List.mem_map.mp hm
    intro a ha
    exact (d.mem_selected _ _ _).mp
      ((List.mem_sublists'.mp hsub).subset (List.mem_toFinset.mp ha))
  · intro hsub
    refine List.mem_map.mpr ⟨(L i).filter (fun a => decide (a ∈ S)),
      List.mem_sublists'.mpr List.filter_sublist,?_⟩
    ext a
    simp [L,and_iff_right_of_imp (show a ∈ S → a ∈ U i from fun h => hsub h)]

end Planar.Stack.Domain
end

-- Planar.TreePaint
section
/-!
# Realizing the parity rows by exact length walks

The auxiliary state is a subset of the sampled sites. The signed flow
of a recovered path has this signature on all sampled sites.
-/

namespace Planar.Tree.Radial.Stroke

open Arcs Stack.PathTable

variable {E V P : Type} [Fintype E] [Fintype P] [DecidableEq P] [DecidableEq V]
    {B : Arcs E P} {U S : Finset V} {w : V → E → ℤ}
    {permit : E → Bool} {x y : P} {k : ℕ}

abbrev Marks (U : Finset V) := {S : Finset V // S ⊆ U}

def blank (U : Finset V) : Marks U := ⟨∅,Finset.empty_subset _⟩

def paint (U : Finset V) (w : V → E → ℤ) (permit : E → Bool)
    (a : Marks U) (d : E × Bool) (b : Marks U) :=
  permit d.1 = true ∧ shift U w d a.val = b.val

lemma layer_subset (h : (x,y,S) ∈ layer B U w permit k) : S ⊆ U := by
  cases k with
  | zero =>
    obtain ⟨z,_,he⟩ := Finset.mem_image.mp h
    cases he
    exact Finset.empty_subset _
  | succ k =>
    obtain ⟨t,_,hd⟩ := Finset.mem_biUnion.mp h
    obtain ⟨d,_,he⟩ := Finset.mem_image.mp hd
    cases he
    exact Finset.filter_subset _ _

lemma route_iff_layer {z : Marks U} :
    B.Route (paint U w permit) (y,blank U) (x,z) k ↔ (x,y,z.val) ∈ layer B U w permit k := by
  induction k generalizing x z with
  | zero =>
    change ((x,z) = (y,blank U)) ↔ _
    simp [layer,Subtype.ext_iff,blank,eq_comm]
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨⟨⟨v,q⟩,d⟩,hr,ht,hs,hp,hq⟩ := exact_succ.mp h
      change v = B.tgt d at ht
      change x = B.src d at hs
      change shift U w d q.val = z.val at hq
      subst v x
      rw [← hq]
      exact cons_layer hp (ih.mp hr)
    · intro h
      obtain ⟨⟨a,b,t⟩,ht,hd⟩ := Finset.mem_biUnion.mp h
      obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hd
      obtain ⟨_,ha,hp⟩ := Finset.mem_filter.mp hd
      dsimp only at ha he
      obtain ⟨hx,hy,hz⟩ := (show B.src d = x ∧ b = y ∧ shift U w d t = z.val by
        simpa only [Prod.mk.injEq] using he)
      subst a b x
      let q : Marks U := ⟨t,layer_subset ht⟩
      exact (ih (z := q) |>.mpr ht).step ⟨hp,hz⟩

variable [DecidableEq E]

omit [Fintype P] [DecidableEq P] in
lemma paint_trace {z : Marks U} {l : List (E × Bool)}
    (ht : Trace (B.transition (paint U w permit)) (y,blank U) l (x,z)) :
    B.Flow (traceFlow l) x y ∧ Allows permit (traceFlow l) ∧
      signature U w (traceFlow l) = z.val := by
  refine ⟨flow_of_trace ht,invariant ht (fun _ q c =>
    Allows permit c ∧ signature U w c = q.val) ?_ ?_⟩
  · simp [Allows,blank]
  · intro c v t d hc hd
    refine ⟨?_,?_⟩
    · intro e he
      by_cases hh : e = d.1
      · exact hh.symm ▸ hd.1
      · exact hc.1 e (by simpa [unit,hh] using he)
    · rw [← shift_signature,hc.2]
      exact hd.2

end Planar.Tree.Radial.Stroke
end

-- Planar.TreePaintTable
section
/-!
# The polynomial index set of a fork test

A common pair of endpoints, three length-and-signature pairs and two
binary reference values specify a complete test of three arms.
-/

namespace Planar.Tree.Radial.Stroke

open Arcs Stack.PathTable

variable {E V P : Type} [Fintype E] [Fintype P] [DecidableEq P] [DecidableEq V]
    {B : Arcs E P} {A : Arcs E V} {U : Finset V} {w : V → E → ℤ}
    {permit : E → Bool} {x y : P} {K : ℕ} {s : Finset V → V}
    {L R T : List (Finset V)}

abbrev Arm (U : Finset V) (K : ℕ) := Fin (2*K+2) × Marks U
abbrev Ticket (P : Type) (U : Finset V) (K : ℕ) :=
  (P × P) × (Arm U K × Arm U K) × (Arm U K × Bool × Bool)

def Hit (B : Arcs E P) (w : V → E → ℤ) (permit : E → Bool)
    (x y : P) (a : Arm U K) :=
  (x,y,a.2.val) ∈ layer B U w permit a.1.val

def valid (A : Arcs E V) (B : Arcs E P) (K : ℕ) (s : Finset V → V)
    (w : V → E → ℤ) (L R T : List (Finset V)) (z : Ticket P (samples s L R T) K) :=
  let (x,y) := z.1
  let (a,b) := z.2.1
  let (c,r,t) := z.2.2
  x ≠ y ∧ Budget K a.1 b.1 c.1 ∧ Hit B w (both A L T) x y a ∧
    Hit B w (both A R T) x y b ∧ Hit B w (both A L R) x y c ∧
    consistent s L R T a.2 b.2 c.2 (if r then 1 else 0) (if t then -1 else 0) = true

lemma scan_iff_ticket :
    scan A B K s w L R T = true ↔ ∃ z, valid A B K s w L R T z := by
  simp only [scan,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨l,x,y,X⟩,hl,⟨m,u,v,Y⟩,hm,⟨n,i,j,Z⟩,hn,hp⟩
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hp
    obtain ⟨⟨rfl,rfl,rfl,rfl,hd,hk⟩,r,hr,t,ht,he⟩ := hp
    obtain ⟨hl,ha⟩ := mem_table.mp hl
    obtain ⟨hm,hb⟩ := mem_table.mp hm
    obtain ⟨hn,hc⟩ := mem_table.mp hn
    let U := samples s L R T
    let a : Arm U K := (⟨l,by omega⟩,⟨X,layer_subset ha⟩)
    let b : Arm U K := (⟨m,by omega⟩,⟨Y,layer_subset hb⟩)
    let c : Arm U K := (⟨n,by omega⟩,⟨Z,layer_subset hc⟩)
    refine ⟨((x,y),(a,b),(c,decide (r = 1),decide (t = -1))),hd,hk,ha,hb,hc,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ht
    rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;> exact he
  · rintro ⟨⟨⟨x,y⟩,⟨a,b⟩,c,r,t⟩,hd,hk,ha,hb,hc,he⟩
    refine ⟨(a.1,x,y,a.2.val),mem_table.mpr ⟨by omega,ha⟩,
      (b.1,x,y,b.2.val),mem_table.mpr ⟨by omega,hb⟩,
      (c.1,x,y,c.2.val),mem_table.mpr ⟨by omega,hc⟩,?_⟩
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    exact ⟨⟨trivial,trivial,trivial,trivial,hd,hk⟩,if r then 1 else 0,by cases r <;> simp,
      if t then -1 else 0,by cases t <;> simp,he⟩

def Realizes (B : Arcs E P) (w : V → E → ℤ) (permit : E → Bool)
    (x y : P) (a : Arm U K) (f : E → ℤ) :=
  B.Flow f x y ∧ Allows permit f ∧ signature U w f = a.2.val ∧ size f ≤ a.1.val

omit [Fintype P] [DecidableEq P] in
lemma trace_realizes [DecidableEq E] {a : Arm U K} {l : List (E × Bool)}
    (hl : l.length = a.1.val)
    (ht : Trace (B.transition (paint U w permit)) (y,blank U) l (x,a.2)) :
    Realizes B w permit x y a (traceFlow l) := by
  obtain ⟨hf,ha,hs⟩ := paint_trace ht
  exact ⟨hf,ha,hs,(size_traceFlow l).trans_eq hl⟩

lemma ticket_witness {z : Ticket P (samples s L R T) K} {a b c : E → ℤ}
    (h : valid A B K s w L R T z)
    (ha : Realizes B w (both A L T) z.1.1 z.1.2 z.2.1.1 a)
    (hb : Realizes B w (both A R T) z.1.1 z.1.2 z.2.1.2 b)
    (hc : Realizes B w (both A L R) z.1.1 z.1.2 z.2.2.1 c) :
    Witness A B K s w L R T z.1.1 z.1.2 a b c
      (if z.2.2.2.1 then 1 else 0) (if z.2.2.2.2 then -1 else 0) := by
  obtain ⟨hd,hk,_,_,_,he⟩ := h
  refine ⟨hd,ha.1,hb.1,hc.1,ha.2.1,hb.2.1,hc.2.1,
    hk.mono ha.2.2.2 hb.2.2.2 hc.2.2.2,?_⟩
  simp only [ha.2.2.1,hb.2.2.1,hc.2.2.1]
  exact he

end Planar.Tree.Radial.Stroke
end

-- Planar.TreePaintCan
section
/-!
# Polynomial parity walk labels

One bit is retained for every site in the sampled set. The update
takes the contribution of the chosen dart modulo two at each site.
Masks are represented on the ambient site domain throughout.
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Stroke

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V P : X → Type}
    {e : Domain x E} {v : Domain x V} {t : Domain x P}
    {B : ∀ i, Arcs (E i) (P i)} {w : ∀ i, V i → E i → ℤ}
    {U S : ∀ i, Finset (V i)} {permit : ∀ i, E i → Bool}
    [∀ i, DecidableEq (V i)]

structure PaintAccess (e : Domain x E) (v : Domain x V) (w : ∀ i, V i → E i → ℤ)
    (U : ∀ i, Finset (V i)) : Prop where
  mask : Can x (fun i => v.subsetCode i (U i))
  small : ∃ q : Bound, ∀ i, 2 ^ (U i).card ≤ q (x i).length
  weight : Uniform₂ x v.code e.code (fun i z d => zcode (w i z d))

namespace PaintAccess

variable (a : PaintAccess e v w U)

omit [∀ i, DecidableEq (V i)] in
include a in
theorem pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    PaintAccess (e.pull arg hx) (v.pull arg hx) (fun j => w (arg j)) (fun j => U (arg j)) := by
  refine ⟨hx.trans (a.mask.reindex arg),?_,a.weight.pull arg hx⟩
  obtain ⟨p,hp⟩ := a.small
  obtain ⟨q,hq⟩ := hx.length
  exact ⟨p.comp q,fun j =>
    (hp (arg j)).trans ((p.mono (hq j)).trans_eq (Bound.eval_comp p q _).symm)⟩

noncomputable def marks (a : PaintAccess e v w U) : Domain x (fun i => Planar.Tree.Radial.Stroke.Marks (U i)) :=
  v.smallSubsets a.mask a.small

include a in
theorem update {d : ∀ i, E i × Bool}
    (hd : Can x (fun i => e.directions.code i (d i)))
    (hs : Can x (fun i => v.subsetCode i (S i))) :
    Can x (fun i => v.subsetCode i (shift (U i) (w i) (d i) (S i))) := by
  change Can x (fun i => pair (e.code i (d i).1) [(d i).2]) at hd
  have hw := a.weight.call (fun u : Σ i, V i => u.1) Sigma.snd
    (fun u => (d u.1).1) v.outer v.var (v.lift hd.fst)
  have hc : Can v.bind (fun u => zcode (Arcs.cost (w u.1 u.2) (d u.1))) := by
    apply ((v.lift hd.snd).ite hw hw.zneg).congr
    intro u
    simp only [Arcs.cost]
    split <;> rfl
  have hb := Domain.bitValue (v := v.pull Sigma.fst v.outer) (S := fun t => S t.1)
    (a := Sigma.snd) (v.lift hs) v.var
  exact v.collectSet _ (((v.has a.mask).and (hb.zadd hc).zodd).congr
    (by intro u; rw [shift,Finset.mem_filter]))

theorem tests (hp : Uniform x e.code (fun i d => [permit i d])) :
    LabelTest e a.marks (fun i => paint (U i) (w i) (permit i)) := by
  intro Y y arg u d z hx hu hd hz
  change Can y (fun j => pair (e.code (arg j) (d j).1) [(d j).2]) at hd
  have he := hp.call arg (fun j => (d j).1) hx hd.fst
  have hs := (a.pull arg hx).update (d := d) (S := fun j => (u j).val) hd hu
  exact (he.decides (fun _ => Iff.rfl)).and
    ((v.pull arg hx).eqSet (S := fun j => shift (U (arg j)) (w (arg j)) (d j) (u j).val)
      (T := fun j => (z j).val) hs hz)

variable {K : X → ℕ} {u z : ∀ i, P i} {b : ∀ i, Arm (U i) (K i)}

noncomputable def arms (a : PaintAccess e v w U) (hk : Can x (fun i => unary (K i))) :
    Domain x (fun i => Arm (U i) (K i)) :=
  (Domain.fin ((hk.scale 2).plus 2)).product a.marks

variable [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, Fintype (E i)]

theorem hit (g : ArcAccess e t B) (hk : Can x (fun i => unary (K i)))
    (hp : Uniform x e.code (fun i d => [permit i d]))
    (hu : Can x (fun i => t.code i (u i))) (hz : Can x (fun i => t.code i (z i)))
    (hb : Can x (fun i => (a.arms hk).code i (b i))) :
    Decides x (fun i => Hit (B i) (w i) (permit i) (u i) (z i) (b i)) := by
  change Can x (fun i => pair (unary (b i).1.val) (v.subsetCode i (b i).2.val)) at hb
  have hh := g.decide (u := a.marks)
    (r := fun i => paint (U i) (w i) (permit i)) (a.tests hp)
    (a := fun i => (z i,blank (U i))) (b := fun i => (u i,(b i).2))
    (k := fun i => (b i).1.val) (hz.pair v.emptySet) (hu.pair hb.snd) hb.fst
  exact hh.congr (fun i => route_iff_layer)

variable [∀ i, DecidableEq (E i)]

theorem recover (g : ArcAccess e t B) (hk : Can x (fun i => unary (K i)))
    (hp : Uniform x e.code (fun i d => [permit i d]))
    (hu : Can x (fun i => t.code i (u i))) (hz : Can x (fun i => t.code i (z i)))
    (hb : Can x (fun i => (a.arms hk).code i (b i)))
    (ok : ∀ i, Hit (B i) (w i) (permit i) (u i) (z i) (b i)) :
    Produces x (fun i => pack (e.directions.code i))
      (fun i l => Realizes (B i) (w i) (permit i) (u i) (z i) (b i) (Arcs.traceFlow l)) := by
  change Can x (fun i => pair (unary (b i).1.val) (v.subsetCode i (b i).2.val)) at hb
  have hh := g.extract (u := a.marks)
    (r := fun i => paint (U i) (w i) (permit i)) (a.tests hp)
    (a := fun i => (z i,blank (U i))) (b := fun i => (u i,(b i).2))
    (k := fun i => (b i).1.val) (hz.pair v.emptySet) (hu.pair hb.snd) hb.fst
    (fun i => route_iff_layer.mpr (ok i))
  exact hh.mono (fun _ _ h => trace_realizes h.1 h.2)

end PaintAccess
end Planar.Stack
end

-- Planar.TreePaintPinsCan
section
/-!
# Sampling connected pins and testing parity equations

A sample is any selected site of a nonempty pin. Its code is available
uniformly on all masks. For each of the three arm tables we also compute
which darts avoid the interiors of the specified pins.
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Stroke

variable {X : Type} {x : X → Word} {E V : X → Type}
    {e : Domain x E} {v : Domain x V}
    {A : ∀ i, Arcs (E i) (V i)} {s : ∀ i, Finset (V i) → V i}
    {L R T : ∀ i, List (Finset (V i))}
    {U Z Q : ∀ i, Finset (V i)} {r t : X → ℤ}
    [∀ i, DecidableEq (V i)]

namespace ArcAccess

theorem avoids (a : ArcAccess e v A)
    (hl : Can x (fun i => pack (v.subsetCode i) (L i))) :
    Uniform x e.code (fun i d => [avoid (A i) (L i) d]) := by
  apply Uniform.of_call
  intro Y y arg d hx hd
  let l := fun j => L (arg j)
  let f := fun j => v.subsetCode (arg j)
  let k := fun u : Entry l => arg u.arg
  have hh := a.head.call arg d hx hd
  have ht := a.tail.call arg d hx hd
  have hm := Can.item y f l
  have h₁ := v.memberOf k (S := fun u => u.val)
    (a := fun u => (A (k u)).tail (d u.arg)) hm (ht.inEntry f l)
  have h₂ := v.memberOf k (S := fun u => u.val)
    (a := fun u => (A (k u)).head (d u.arg)) hm (hh.inEntry f l)
  have hp := Decides.forall_mem (repr := f) (l := l) (hx.trans (hl.reindex arg))
    (fun j S => (A (arg j)).tail (d j) ∉ S ∨ (A (arg j)).head (d j) ∉ S)
    (h₁.neg.or h₂.neg)
  exact hp.bit (by intro j; simp [avoid,l])

theorem permits (a : ArcAccess e v A)
    (hl : Can x (fun i => pack (v.subsetCode i) (L i)))
    (hr : Can x (fun i => pack (v.subsetCode i) (R i))) :
    Uniform x e.code (fun i d => [both (A i) (L i) (R i) d]) :=
  Can.bool₂ (a.avoids hl) (a.avoids hr) (· && ·)

end ArcAccess

namespace Domain

omit [∀ i, DecidableEq (V i)] in
theorem sample [∀ i, Nonempty (V i)] (v : Domain x V) :
    ∃ s : ∀ i, Finset (V i) → V i, Uniform x v.subsetCode (fun i U => v.code i (s i U)) ∧
      ∀ i U, U.Nonempty → s i U ∈ U := by
  have hh : ∃ s : ∀ i, Finset (V i) → V i,
      Uniform x v.subsetCode (fun i U => v.code i (s i U)) ∧
      ∀ i U, U = ∅ ∨ s i U ∈ U := by
    apply Uniform.build v.subsetCode v.code (fun _ U z => U = ∅ ∨ z ∈ U)
    intro Y y arg U hx hu
    let d := v.pull arg hx
    have hem := d.eqSet (S := U) (T := fun _ => ∅) hu d.emptySet
    have ht := (hem.reindex Sigma.fst).after d.outer
    obtain ⟨z,hz,hc⟩ := d.pick (fun j z => U j = ∅ ∨ z ∈ U j)
      (ht.or (d.has (S := U) hu)) (by
        intro j
        rcases (U j).eq_empty_or_nonempty with h | ⟨z,hz⟩
        · exact (show Nonempty (V (arg j)) from inferInstance).elim (fun z => ⟨z,.inl h⟩)
        · exact ⟨z,.inr hz⟩)
    exact ⟨z,hc,hz⟩
  obtain ⟨s,hs,h⟩ := hh
  exact ⟨s,hs,fun i U hne => (h i U).resolve_left hne.ne_empty⟩

theorem sampleMask (hs : Uniform x v.subsetCode (fun i S => v.code i (s i S)))
    (hl : Can x (fun i => pack (v.subsetCode i) (L i)))
    (hr : Can x (fun i => pack (v.subsetCode i) (R i)))
    (ht : Can x (fun i => pack (v.subsetCode i) (T i))) :
    Can x (fun i => v.subsetCode i (samples (s i) (L i) (R i) (T i))) := by
  have hh : Can x (fun i => pack (v.subsetCode i) (L i ++ R i ++ T i)) :=
    ((hl.append hr).append ht).congr (by intro i; rw [Pack.append,Pack.append])
  exact v.asSet (l := fun i => (L i ++ R i ++ T i).map (s i))
    (Uniform.map (b := v.code) (f := s) hs hh)

theorem equationTest (hs : Uniform x v.subsetCode (fun i S => v.code i (s i S)))
    (hl : Can x (fun i => pack (v.subsetCode i) (L i)))
    (hu : Can x (fun i => v.subsetCode i (U i)))
    (hz : Can x (fun i => v.subsetCode i (Z i)))
    (hr : Can x (fun i => zcode (r i))) (t : ℤ) (ht : t % 2 = t) :
    Decides x (fun i => equation (s i) (L i) (U i) (Z i) (r i) t = true) := by
  let arg := fun u : Entry L => u.arg
  let f := v.subsetCode
  let d := v.pull arg (Can.outer x f L)
  have he := hs.call arg Entry.val (Can.outer x f L) (Can.item x f L)
  let z := fun u : Entry L => s u.arg u.val
  have ha := bitValue (v := d) (S := fun u => U u.arg) (a := z) (hu.inEntry f L) he
  have hb := bitValue (v := d) (S := fun u => Z u.arg) (a := z) (hz.inEntry f L) he
  have hh := ((ha.zsub hb).zadd (hr.inEntry f L)).zmod
    (b := fun _ => t) (m := fun _ => 2) (Can.const _ _) (Can.const _ _) (by simp)
  have h := Decides.forall_mem hl (fun i S =>
    Arcs.bit (U i) (s i S) - Arcs.bit (Z i) (s i S) + r i ≡ t [ZMOD 2]) hh
  exact h.congr (by intro i; simp [equation,Int.ModEq,ht])

theorem consistentTest (hs : Uniform x v.subsetCode (fun i S => v.code i (s i S)))
    (hl : Can x (fun i => pack (v.subsetCode i) (L i)))
    (hr : Can x (fun i => pack (v.subsetCode i) (R i)))
    (ht : Can x (fun i => pack (v.subsetCode i) (T i)))
    (hu : Can x (fun i => v.subsetCode i (U i)))
    (hz : Can x (fun i => v.subsetCode i (Z i)))
    (hq : Can x (fun i => v.subsetCode i (Q i)))
    (ha : Can x (fun i => zcode (r i))) (hb : Can x (fun i => zcode (t i))) :
    Decides x (fun i => consistent (s i) (L i) (R i) (T i) (U i) (Z i) (Q i)
      (r i) (t i) = true) := by
  have h₁ := equationTest (v := v) (s := s) hs hl hu hq ha 0 rfl
  have h₂ := equationTest (v := v) (s := s) hs hr hz hq hb 0 rfl
  have h₃ := equationTest (v := v) (s := s) hs ht hu hz (ha.zsub hb) 1 rfl
  exact ((h₁.and h₂).and h₃).congr (by intro i; simp only [consistent,Bool.and_eq_true])

end Domain
end Planar.Stack
end

-- Planar.TreeStrokeCan
section
/-!
# Deciding the fork table

The product index contains all three bounded signatures and the two
reference bits. Its cardinality is polynomial when the generated
families have a logarithmic number of pins.
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Stroke

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V P : X → Type}
    {e : Domain x E} {v : Domain x V} {t : Domain x P}
    {A : ∀ i, Arcs (E i) (V i)} {B : ∀ i, Arcs (E i) (P i)}
    {w : ∀ i, V i → E i → ℤ} {s : ∀ i, Finset (V i) → V i}
    {L R T : ∀ i, List (Finset (V i))} {K : X → ℕ}

theorem Can.armBudget {l m n : X → ℕ}
    (hk : Can x (fun i => unary (K i))) (hl : Can x (fun i => unary (l i)))
    (hm : Can x (fun i => unary (m i))) (hn : Can x (fun i => unary (n i))) :
    Decides x (fun i => Planar.Tree.Radial.Stroke.Budget (K i) (l i) (m i) (n i)) := by
  have hc := hk.low.scale 2
  have ht := ((hl.unary_add hm).unary_add hn).testLe ((hk.scale 2).plus 1)
  have ha := (hl.unary_add hn).testLe hc
  have hb := (hm.unary_add hn).testLe hc
  have hu := (hl.unary_add hm).testLe hc
  exact (ha.and (hb.and (hu.and ht))).congr (fun _ =>
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.left,h.right,h.union,h.total⟩⟩)

theorem Can.reference {b : X → Bool} (h : Can x (fun i => [b i])) (z : ℤ) :
    Can x (fun i => zcode (if b i then z else 0)) := by
  apply (h.ite (Can.const x (zcode z)) (Can.const x (zcode 0))).congr
  intro i
  split <;> rfl

variable [∀ i, DecidableEq (V i)]

structure StrokeAccess (e : Domain x E) (v : Domain x V) (t : Domain x P)
    (A : ∀ i, Arcs (E i) (V i)) (B : ∀ i, Arcs (E i) (P i))
    (K : X → ℕ) (s : ∀ i, Finset (V i) → V i) (w : ∀ i, V i → E i → ℤ)
    (L R T : ∀ i, List (Finset (V i))) : Prop where
  ordinary : ArcAccess e v A
  radial : ArcAccess e t B
  cap : Can x (fun i => unary (K i))
  sample : Uniform x v.subsetCode (fun i S => v.code i (s i S))
  weight : Uniform₂ x v.code e.code (fun i z d => zcode (w i z d))
  left : Can x (fun i => pack (v.subsetCode i) (L i))
  right : Can x (fun i => pack (v.subsetCode i) (R i))
  target : Can x (fun i => pack (v.subsetCode i) (T i))
  small : ∃ q : Bound, ∀ i, 2 ^ ((L i).length + (R i).length + (T i).length) ≤ q (x i).length

namespace StrokeAccess

variable (h : StrokeAccess e v t A B K s w L R T)

omit [∀ i, DecidableEq (V i)] in
include h in
theorem pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    StrokeAccess (e.pull arg hx) (v.pull arg hx) (t.pull arg hx)
      (fun j => A (arg j)) (fun j => B (arg j)) (fun j => K (arg j))
      (fun j => s (arg j)) (fun j => w (arg j))
      (fun j => L (arg j)) (fun j => R (arg j)) (fun j => T (arg j)) := by
  refine ⟨h.ordinary.pull arg hx,h.radial.pull arg hx,hx.trans (h.cap.reindex arg),
    h.sample.pull arg hx,h.weight.pull arg hx,hx.trans (h.left.reindex arg),
    hx.trans (h.right.reindex arg),hx.trans (h.target.reindex arg),?_⟩
  obtain ⟨p,hp⟩ := h.small
  obtain ⟨q,hq⟩ := hx.length
  exact ⟨p.comp q,fun j =>
    (hp (arg j)).trans ((p.mono (hq j)).trans_eq (Bound.eval_comp p q _).symm)⟩

include h in
theorem paint : PaintAccess e v w (fun i => samples (s i) (L i) (R i) (T i)) := by
  refine ⟨Domain.sampleMask (v := v) (s := s) h.sample h.left h.right h.target,?_,h.weight⟩
  obtain ⟨q,hq⟩ := h.small
  exact ⟨q,fun i => (Nat.pow_le_pow_right (by decide : 0 < 2)
    (card_samples (s i) (L i) (R i) (T i))).trans (hq i)⟩

noncomputable def tickets (h : StrokeAccess e v t A B K s w L R T) :
    Domain x (fun i => Ticket (P i) (samples (s i) (L i) (R i) (T i)) (K i)) :=
  let a := h.paint.arms h.cap
  (t.product t).product ((a.product a).product (a.product ((Domain.bool x).product (.bool x))))

variable [∀ i, Fintype (E i)] [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {z : ∀ i, Ticket (P i) (samples (s i) (L i) (R i) (T i)) (K i)}

theorem check (hz : Can x (fun i => h.tickets.code i (z i))) :
    Decides x (fun i => valid (A i) (B i) (K i) (s i) (w i) (L i) (R i) (T i) (z i)) := by
  let a := fun i => (z i).2.1.1
  let b := fun i => (z i).2.1.2
  let c := fun i => (z i).2.2.1
  let u := fun i => (z i).1.1
  let y := fun i => (z i).1.2
  change Can x (fun i => pair (pair (t.code i (u i)) (t.code i (y i)))
    (pair (pair (pair (unary (a i).1.val) (v.subsetCode i (a i).2.val))
      (pair (unary (b i).1.val) (v.subsetCode i (b i).2.val)))
      (pair (pair (unary (c i).1.val) (v.subsetCode i (c i).2.val))
        (pair [(z i).2.2.2.1] [(z i).2.2.2.2])))) at hz
  have hd := (t.eq id (a := u) (b := y) hz.fst.fst hz.fst.snd).neg
  have ha := hz.snd.fst.fst
  have hb := hz.snd.fst.snd
  have hc := hz.snd.snd.fst
  have hk := h.cap.armBudget ha.fst hb.fst hc.fst
  have hl := h.paint.hit h.radial h.cap (h.ordinary.permits h.left h.target)
    (u := u) (z := y) (b := a) hz.fst.fst hz.fst.snd ha
  have hr := h.paint.hit h.radial h.cap (h.ordinary.permits h.right h.target)
    (u := u) (z := y) (b := b) hz.fst.fst hz.fst.snd hb
  have ht := h.paint.hit h.radial h.cap (h.ordinary.permits h.left h.right)
    (u := u) (z := y) (b := c) hz.fst.fst hz.fst.snd hc
  have he := Domain.consistentTest (v := v) (s := s) h.sample h.left h.right h.target
    ha.snd hb.snd hc.snd (hz.snd.snd.snd.fst.reference 1) (hz.snd.snd.snd.snd.reference (-1))
  exact hd.and (hk.and (hl.and (hr.and (ht.and he))))

theorem each :
    Decides h.tickets.bind (fun u =>
      valid (A u.1) (B u.1) (K u.1) (s u.1) (w u.1) (L u.1) (R u.1) (T u.1) u.2) :=
  (h.pull Sigma.fst h.tickets.outer).check (z := Sigma.snd) h.tickets.var

include h in
theorem test :
    Decides x (fun i => scan (A i) (B i) (K i) (s i) (w i) (L i) (R i) (T i) = true) :=
  (h.tickets.ex (fun i => valid (A i) (B i) (K i) (s i) (w i) (L i) (R i) (T i)) h.each).congr
    (fun _ => scan_iff_ticket.symm)

theorem choose (ok : ∀ i, scan (A i) (B i) (K i) (s i) (w i) (L i) (R i) (T i) = true) :
    Produces x h.tickets.code
      (fun i => valid (A i) (B i) (K i) (s i) (w i) (L i) (R i) (T i)) := by
  obtain ⟨z,hz,hc⟩ := h.tickets.pick
    (fun i => valid (A i) (B i) (K i) (s i) (w i) (L i) (R i) (T i)) h.each
    (fun i => scan_iff_ticket.mp (ok i))
  exact ⟨z,hc,hz⟩

end StrokeAccess
end Planar.Stack
end

-- Planar.TreeStrokeWitness
section
/-!
# Reading explicit fork masks from a triple of walks

Pair each of the three signed flows with the reference paths. Differences
of two such values give the potential, up to the selected root value.
The odd levels are exactly the three supports in the fork certificate.
-/

namespace Planar.Tree.Radial.Stroke

open Arcs SimpleGraph Medial

variable {V E α ρ : Type} [Fintype E] {A : Arcs E α} {B : Arcs E ρ}
    {K : ℕ} {P Q T : List (Finset α)} {s : Finset α → α}
    {w : α → E → ℤ} {a b c : E → ℤ} {x y : ρ} {r t : ℤ}
    {p : α → ℤ} {root : α}

def read (w : α → E → ℤ) (a c : E → ℤ) (r : ℤ) (i : α) :=
  pair a (w i) - pair c (w i) + r

lemma read_eq (hw : Ground A w root) (hp : A.gradient p = a - c) (hr : p root = r) :
    read w a c r = p := by
  funext i
  have he := hw i p
  rw [hp,pair_sub,hr] at he
  unfold read
  omega

variable [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] [Fintype ρ]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}

def Fits (M : Medial I) (K : ℕ) (P Q T : List (Finset α)) (X Y Z : Finset α) :=
  M.Low K X ∧ M.Low K Y ∧ M.Low K Z ∧ X ⊆ (joinMasks P)ᶜ ∧
    Y ⊆ (joinMasks Q)ᶜ ∧ joinMasks T ⊆ Z ∧ Z ⊆ X ∪ Y ∧
      (I.boundary X ∪ I.boundary Y ∪ I.boundary Z).card ≤ K

theorem Witness.concrete (h : Witness A B K s w P Q T x y a b c r t)
    (hd : A.Dual B) (hc : Contacts M A) (hw : Ground A w root)
    (hP : Pins M s P) (hQ : Pins M s Q) (hT : Pins M s T) :
    Fits M K P Q T (oddSites (read w a c r)) (oddSites (read w b c t))
      (oddSites (read w a c r - read w b c t)) := by
  obtain ⟨p,hp,hr⟩ := potential hd h.first h.third root r
  obtain ⟨q,hq,ht⟩ := potential hd h.second h.third root t
  rw [read_eq hw hp hr,read_eq hw hq ht]
  obtain ⟨hx,hy,hz⟩ := (tests_iff hw hp hq hr ht (P := P) (Q := Q) (T := T)
    (s := s)).mp h.equations
  obtain ⟨ha,ha'⟩ := allows_both.mp h.avoids₁
  obtain ⟨hb,hb'⟩ := allows_both.mp h.avoids₂
  obtain ⟨hc₁,hc₂⟩ := allows_both.mp h.avoids₃
  have hu := sub_potential hp hq
  refine ⟨low_oddSites hc hp h.lengths.left,low_oddSites hc hq h.lengths.right,
    low_oddSites hc hu h.lengths.union,?_,?_,?_,oddSites_sub p q,
    stars_oddSites hc hp hq h.lengths.total⟩
  · intro v hv
    refine Finset.mem_compl.mpr (fun hm => ?_)
    have := hP.propagate hc ha hc₁ hp hx v hm
    rw [mem_oddSites] at hv
    omega
  · intro v hv
    refine Finset.mem_compl.mpr (fun hm => ?_)
    have := hQ.propagate hc hb hc₂ hq hy v hm
    rw [mem_oddSites] at hv
    omega
  · intro v hv
    exact mem_oddSites.mpr (hT.propagate hc ha' hb' hu hz v hv)

end Planar.Tree.Radial.Stroke
end

-- Planar.TreeStrokeExtract
section
/-!
# Extracting the three masks of a successful fork

A selected ticket yields three concrete signed paths. Pairing these
with the computed reference paths produces the three masks passed to
the constructive certificate rule.
-/

namespace Planar.Stack
open Planar.Tree Planar.Tree.Radial Planar.Tree.Radial.Stroke

variable {X : Type} {x : X → Word} {E V P : X → Type}
    {e : Domain x E} {v : Domain x V} {t : Domain x P}
    {A : ∀ i, Arcs (E i) (V i)} {B : ∀ i, Arcs (E i) (P i)}
    {w : ∀ i, V i → E i → ℤ} {s : ∀ i, Finset (V i) → V i}
    {L R T : ∀ i, List (Finset (V i))} {K n : X → ℕ}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (E i)] [∀ i, Fintype (E i)]

namespace Domain

omit [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] in
theorem decoded {a c : ∀ i, List (E i × Bool)} {r : X → ℤ}
    (hw : Uniform₂ x v.code e.code (fun i z d => zcode (w i z d)))
    (ha : Can x (fun i => pack (e.directions.code i) (a i)))
    (hc : Can x (fun i => pack (e.directions.code i) (c i)))
    (hr : Can x (fun i => zcode (r i))) :
    Can v.bind (fun u =>
      zcode (Stroke.read (w u.1) (Arcs.traceFlow (a u.1)) (Arcs.traceFlow (c u.1))
        (r u.1) u.2)) := by
  have h₁ := potential (e := e) (v := v) (f := w) hw ha
  have h₂ := potential (e := e) (v := v) (f := w) hw hc
  exact ((Can.zsub h₁ h₂).zadd (v.lift hr))

omit [∀ i, DecidableEq (V i)] in
theorem oddMask {p : ∀ i, V i → ℤ} (hp : Can v.bind (fun u => zcode (p u.1 u.2))) :
    Can x (fun i => v.subsetCode i (oddSites (p i))) :=
  v.collectSet _ (hp.zodd.congr (by intro u; rw [mem_oddSites]))

end Domain

namespace StrokeAccess

variable [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {root : ∀ i, V i}

theorem extract (h : StrokeAccess e v t A B K s w L R T)
    (hd : ∀ i, (A i).Dual (B i)) (hc : ∀ i, Contacts (M i) (A i))
    (hg : ∀ i, Ground (A i) (w i) (root i))
    (hl : ∀ i, Pins (M i) (s i) (L i)) (hr : ∀ i, Pins (M i) (s i) (R i))
    (ht : ∀ i, Pins (M i) (s i) (T i))
    (ok : ∀ i, scan (A i) (B i) (K i) (s i) (w i) (L i) (R i) (T i) = true) :
    ∃ U Z Q : ∀ i, Finset (V i), Can x (fun i => v.subsetCode i (U i)) ∧
      Can x (fun i => v.subsetCode i (Z i)) ∧ Can x (fun i => v.subsetCode i (Q i)) ∧
      ∀ i, Fits (M i) (K i) (L i) (R i) (T i) (U i) (Z i) (Q i) := by
  obtain ⟨z,hz,hv⟩ := h.choose ok
  let a := fun i => (z i).2.1.1
  let b := fun i => (z i).2.1.2
  let c := fun i => (z i).2.2.1
  let u := fun i => (z i).1.1
  let y := fun i => (z i).1.2
  let g := h.paint.arms h.cap
  change Can x (fun i => pair (pair (t.code i (u i)) (t.code i (y i)))
    (pair (pair (g.code i (a i)) (g.code i (b i)))
      (pair (g.code i (c i)) (pair [(z i).2.2.2.1] [(z i).2.2.2.2])))) at hz
  obtain ⟨l₁,h₁,w₁⟩ := h.paint.recover h.radial h.cap (h.ordinary.permits h.left h.target)
    (u := u) (z := y) (b := a) hz.fst.fst hz.fst.snd hz.snd.fst.fst
    (fun i => (hv i).2.2.1)
  obtain ⟨l₂,h₂,w₂⟩ := h.paint.recover h.radial h.cap (h.ordinary.permits h.right h.target)
    (u := u) (z := y) (b := b) hz.fst.fst hz.fst.snd hz.snd.fst.snd
    (fun i => (hv i).2.2.2.1)
  obtain ⟨l₃,h₃,w₃⟩ := h.paint.recover h.radial h.cap (h.ordinary.permits h.left h.right)
    (u := u) (z := y) (b := c) hz.fst.fst hz.fst.snd hz.snd.snd.fst
    (fun i => (hv i).2.2.2.2.1)
  let p := fun i => Stroke.read (w i) (Arcs.traceFlow (l₁ i)) (Arcs.traceFlow (l₃ i))
    (if (z i).2.2.2.1 then 1 else 0)
  let q := fun i => Stroke.read (w i) (Arcs.traceFlow (l₂ i)) (Arcs.traceFlow (l₃ i))
    (if (z i).2.2.2.2 then -1 else 0)
  have hp := Domain.decoded (v := v) (e := e) (w := w) h.weight h₁ h₃
    (hz.snd.snd.snd.fst.reference 1)
  have hq := Domain.decoded (v := v) (e := e) (w := w) h.weight h₂ h₃
    (hz.snd.snd.snd.snd.reference (-1))
  refine ⟨fun i => oddSites (p i),fun i => oddSites (q i),fun i => oddSites (p i - q i),
    Domain.oddMask (v := v) (p := p) hp,Domain.oddMask (v := v) (p := q) hq,
    Domain.oddMask (v := v) (p := fun i => p i - q i) (hp.zsub hq),?_⟩
  intro i
  exact (ticket_witness (hv i) (w₁ i) (w₂ i) (w₃ i)).concrete
    (hd i) (hc i) (hg i) (hl i) (hr i) (ht i)

end StrokeAccess
end Planar.Stack
end

-- Planar.TreeForkCan
section
/-!
# Running the fork search on pairs of marked names

The ordinary and radial endpoints are the same ones used by the
balance test. Pin-list lengths supply the uniform powerset bounds
for all triples considered by the scan.
-/

namespace Planar.Stack.NameAccess
open Planar.Tree Planar.Tree.Radial Planar.Tree.Radial.Stroke

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {V N E T : X → Type} [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {F : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (F i).Pins}
    {a : NameAccess x F P} {e : Domain x E} {t : Domain x T}
    {A : ∀ i, Arcs (E i) (V i)} {B : ∀ i, Arcs (E i) (T i)}
    [∀ i, Fintype (E i)] [∀ i, Fintype (T i)]

structure ForkAccess (a : NameAccess x F P) (e : Domain x E) (t : Domain x T)
    (A : ∀ i, Arcs (E i) (V i)) (B : ∀ i, Arcs (E i) (T i)) where
  ordinary : ArcAccess e a.sites A
  radial : ArcAccess e t B
  dual : ∀ i, (A i).Dual (B i)
  contacts : ∀ i, Contacts (M i) (A i)
  sample : ∀ i, Finset (V i) → V i
  choose : Uniform x a.sites.subsetCode (fun i S => a.sites.code i (sample i S))
  inside : ∀ i S, S.Nonempty → sample i S ∈ S
  root : ∀ i, V i
  path : ∀ i, V i → E i → ℤ
  weight : Uniform₂ x a.sites.code e.code (fun i z d => zcode (path i z d))
  ground : ∀ i, Ground (A i) (path i) (root i)

namespace ForkAccess

variable (h : ForkAccess a e t A B)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    ForkAccess (a.pull arg hx) (e.pull arg hx) (t.pull arg hx)
      (fun j => A (arg j)) (fun j => B (arg j)) where
  ordinary := h.ordinary.pull arg hx
  radial := h.radial.pull arg hx
  dual := fun j => h.dual (arg j)
  contacts := fun j => h.contacts (arg j)
  sample := fun j => h.sample (arg j)
  choose := h.choose.pull arg hx
  inside := fun j => h.inside (arg j)
  root := fun j => h.root (arg j)
  path := fun j => h.path (arg j)
  weight := h.weight.pull arg hx
  ground := fun j => h.ground (arg j)

theorem pins (i : X) (u : N i) : Pins (M i) (h.sample i) ((P i).zero u) :=
  ⟨(P i).connected u,fun S hS =>
    h.inside i S (SimpleGraph.induce_connected_iff_walks.mp ((P i).connected u S hS)).1⟩

variable {z : ∀ i, N i} {p : ∀ i, N i × N i} {S : ∀ i, Finset (N i)}

theorem armScan (hz : Can x (fun i => a.names.code i (z i)))
    (hp : Can x (fun i => (a.names.product a.names).code i (p i))) :
    StrokeAccess e a.sites t A B K h.sample h.path
      (fun i => (P i).zero (p i).1) (fun i => (P i).zero (p i).2)
      (fun i => (P i).zero ((F i).bar (z i))) := by
  change Can x (fun i => pair (a.names.code i (p i).1) (a.names.code i (p i).2)) at hp
  refine ⟨h.ordinary,h.radial,a.capacity,h.choose,h.weight,
    a.zero.call id (fun i => (p i).1) (Can.refl x) hp.fst,
    a.zero.call id (fun i => (p i).2) (Can.refl x) hp.snd,
    a.zero.call id (fun i => (F i).bar (z i)) (Can.refl x)
      (a.bar.call id z (Can.refl x) hz),?_⟩
  obtain ⟨q,hq⟩ := a.small
  refine ⟨q*q*q,fun i => ?_⟩
  rw [pow_add,pow_add,Bound.eval_mul,Bound.eval_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (hq _ _) (hq _ _)) (hq _ _)

variable [∀ i, DecidableEq (T i)]

def wins (i : X) (S : Finset (N i)) (z : N i) (p : N i × N i) :=
  p.1 ∈ S ∧ p.2 ∈ S ∧
    scan (A i) (B i) (K i) (h.sample i) (h.path i)
      ((P i).zero p.1) ((P i).zero p.2) ((P i).zero ((F i).bar z)) = true

def result (i : X) :=
  fork (A i) (B i) (K i) (h.sample i) (h.path i) (P i).zero (F i).bar

theorem result_iff (i : X) (S : Finset (N i)) (z : N i) :
    h.result i S z = true ↔ ∃ p, h.wins i S z p := by
  simp only [result,fork,decide_eq_true_eq,wins]
  constructor
  · rintro ⟨b,hb,c,hc,h⟩
    exact ⟨(b,c),hb,hc,h⟩
  · rintro ⟨⟨b,c⟩,hb,hc,h⟩
    exact ⟨b,hb,c,hc,h⟩

theorem win (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hz : Can x (fun i => a.names.code i (z i)))
    (hp : Can x (fun i => (a.names.product a.names).code i (p i))) :
    Decides x (fun i => h.wins i (S i) (z i) (p i)) := by
  have ht := (h.armScan hz hp).test
  change Can x (fun i => pair (a.names.code i (p i).1) (a.names.code i (p i).2)) at hp
  exact (a.names.member hs hp.fst).and ((a.names.member hs hp.snd).and ht)

theorem eachPair (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hz : Can x (fun i => a.names.code i (z i))) :
    Decides (a.names.product a.names).bind (fun u => h.wins u.1 (S u.1) (z u.1) u.2) := by
  let d := a.names.product a.names
  exact (h.pull Sigma.fst d.outer).win (S := fun u => S u.1) (z := fun u => z u.1)
    (p := Sigma.snd) (d.lift hs) (d.lift hz) d.var

theorem test (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hz : Can x (fun i => a.names.code i (z i))) :
    Can x (fun i => [h.result i (S i) (z i)]) :=
  ((a.names.product a.names).ex (fun i => h.wins i (S i) (z i))
    (h.eachPair hs hz)).bit (fun i => h.result_iff i _ _)

theorem uniform : Uniform₂ x a.names.subsetCode a.names.code (fun i S z => [h.result i S z]) := by
  apply Uniform₂.of_call
  intro Y y arg S z hx hs hz
  exact (h.pull arg hx).test (S := S) (z := z) hs hz

variable [∀ i, Nonempty (T i)]

def rules (c : a.Cuts) (d : a.Starts) : a.Rules where
  cuts := c
  starts := d
  fork := h.result
  forkTest := fun i => fork_test (h.dual i) (h.contacts i) (h.ground i) (h.inside i) (P i)
  checkFork := h.uniform

end ForkAccess
end Planar.Stack.NameAccess
end

-- Planar.TreeForkExtract
section
/-!
# Polynomial witnesses for the named fork rule
-/

namespace Planar.Stack.NameAccess
open Planar.Tree Planar.Tree.Radial Planar.Tree.Radial.Stroke

variable {X : Type} {x : X → Word} {n K : X → ℕ}
    {V N E T : X → Type} [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {F : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (F i).Pins}
    {a : NameAccess x F P} {e : Domain x E} {t : Domain x T}
    {A : ∀ i, Arcs (E i) (V i)} {B : ∀ i, Arcs (E i) (T i)}
    [∀ i, Fintype (E i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    [∀ i, DecidableEq (E i)]

namespace ForkAccess

variable (h : ForkAccess a e t A B)
    {z : ∀ i, N i} {S : ∀ i, Finset (N i)}

theorem extract (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hz : Can x (fun i => a.names.code i (z i)))
    (ok : ∀ i, h.result i (S i) (z i) = true) :
    ∃ U Z Q : ∀ i, Finset (V i), Can x (fun i => a.sites.subsetCode i (U i)) ∧
      Can x (fun i => a.sites.subsetCode i (Z i)) ∧
      Can x (fun i => a.sites.subsetCode i (Q i)) ∧
      ∀ i, (F i).Direct (S i) (U i) ∧ (F i).Direct (S i) (Z i) ∧
        (M i).Low (K i) (Q i) ∧ (F i).lower (z i) ⊆ Q i ∧ Q i ⊆ U i ∪ Z i ∧
        ((I i).boundary (U i) ∪ (I i).boundary (Z i) ∪ (I i).boundary (Q i)).card ≤ K i := by
  obtain ⟨p,hp,hc⟩ := (a.names.product a.names).pick
    (fun i => h.wins i (S i) (z i)) (h.eachPair hs hz)
    (fun i => (h.result_iff i _ _).mp (ok i))
  obtain ⟨U,Z,Q,hu,hz',hq,hh⟩ := (h.armScan hz hc).extract h.dual h.contacts h.ground
    (fun i => h.pins i _) (fun i => h.pins i _) (fun i => h.pins i _)
    (fun i => (hp i).2.2)
  refine ⟨U,Z,Q,hu,hz',hq,?_⟩
  intro i
  obtain ⟨h₁,h₂,h₃,hU,hZ,hQ,hsub,hk⟩ := hh i
  rw [(P i).cover,compl_compl] at hU hZ
  rw [(P i).cover,(F i).upper_bar,compl_compl] at hQ
  exact ⟨⟨h₁,_,(hp i).1,hU⟩,⟨h₂,_,(hp i).2.1,hZ⟩,h₃,hQ,hsub,hk⟩

theorem witness [∀ i, Nonempty (T i)] (c : a.Cuts) (d : a.Starts) :
    (h.rules c d).ForkWitness := by
  intro Y y arg S z hx hs hz ok
  exact (h.pull arg hx).extract (S := S) (z := z) hs hz ok

end ForkAccess

variable [∀ i, Nonempty (T i)] [∀ i, Nonempty (V i)]

/-- A common implementation of the decision and the extraction sides
of the fork rule. The input domains may be nested inside a larger call. -/
theorem rules_of_arcs (a : NameAccess x F P) (c : a.Cuts) (d : a.Starts)
    (oa : ArcAccess e a.sites A) (rb : ArcAccess e t B)
    (hd : ∀ i, (A i).Dual (B i)) (hc : ∀ i, Contacts (M i) (A i)) :
    ∃ r : a.Rules, r.ForkWitness := by
  obtain ⟨s,hs,hm⟩ := a.sites.sample
  obtain ⟨root,w,hw,hg⟩ := oa.rootRoutes (fun i => (hd i).left)
  let h : ForkAccess a e t A B := ⟨oa,rb,hd,hc,s,hs,hm,root,w,hw,hg⟩
  exact ⟨h.rules c d,h.witness c d⟩

end Planar.Stack.NameAccess
end

-- Planar.TreeBalanceSplit
section
/-!
# Branching on radial balance

An imbalance yields both short sides and the corresponding covering
certificate. On the other branch we retain the balance hypothesis.
-/

namespace Planar.Stack
open Planar.Tree Planar.Tree.Radial

variable {X : Type} {x : X → Word} {n K : X → ℕ}
    {V N E T : X → Type} [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {F : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (F i).Pins}
    {e : Domain x E} {t : Domain x T}
    {A : ∀ i, Arcs (E i) (V i)} {B : ∀ i, Arcs (E i) (T i)}
    [∀ i, Fintype (E i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (E i)]
    [∀ i, Nonempty (T i)] [∀ i, Nonempty (V i)]

namespace MedialAccess
variable (m : MedialAccess x M R K W)

theorem imbalance (oa : ArcAccess e m.inc.sites A) (rb : ArcAccess e t B)
    (hd : ∀ i, (A i).Dual (B i)) (hc : ∀ i, Contacts (M i) (A i))
    (hw : ∀ i, (W i).card = K i + 1)
    (bad : ∀ i, ¬(R i).Balanced (M i).order (K i / 2) (W i)) :
    Covers x G K W := by
  obtain ⟨U,hu,hv⟩ := oa.violation (ord := fun i => (M i).order) (R := R)
    rb hd (fun i => (hc i).order) m.inc.order m.inc.capacity m.inc.candidate
    (fun i => by rw [hw];omega) m.representatives bad
  exact m.inc.unbalanced (M := M) (R := R) (lim := fun i => K i / 2)
    hu (fun i => (hw i).le) hv

theorem balanceSplit (oa : ArcAccess e m.inc.sites A) (rb : ArcAccess e t B)
    (hd : ∀ i, (A i).Dual (B i)) (hc : ∀ i, Contacts (M i) (A i))
    (hw : ∀ i, (W i).card = K i + 1)
    (solve : ∀ {Y : Type} {y : Y → Word} (arg : Y → X), Can y (fun j => x (arg j)) →
      (∀ j, (R (arg j)).Balanced (M (arg j)).order (K (arg j) / 2) (W (arg j))) →
      Certifies y (fun j => G (arg j)) (fun j => K (arg j)) (fun j => W (arg j))) :
    Certifies x G K W := by
  have ht := oa.balance (ord := fun i => (M i).order) (R := R)
    rb hd (fun i => (hc i).order) m.inc.order m.inc.capacity m.inc.candidate
    (fun i => by rw [hw];omega) m.representatives
  apply Certifies.branch ht
  · exact solve Subtype.val (Can.refl _) (fun u => u.property)
  · let arg := fun u : {i // ¬(R i).Balanced (M i).order (K i / 2) (W i)} => u.val
    exact Certifies.accept ((m.pull arg (Can.refl _)).imbalance
      (oa.pull arg (Can.refl _)) (rb.pull arg (Can.refl _))
      (fun u => hd (arg u)) (fun u => hc (arg u)) (fun u => hw (arg u)) (fun u => u.property))

end MedialAccess

theorem NameAccess.radialRules [∀ i, DecidableEq (T i)] (a : NameAccess x F P)
    (m : MedialAccess x M R K W) (same : a.sites = m.inc.sites)
    (oa : ArcAccess e m.inc.sites A) (rb : ArcAccess e t B)
    (hd : ∀ i, (A i).Dual (B i)) (hc : ∀ i, Contacts (M i) (A i)) :
    ∃ r : a.Rules, r.ForkWitness := by
  have he := m.listed
  have hr := m.representatives
  rw [← same] at he hr oa
  obtain ⟨⟨c⟩,⟨d⟩⟩ := a.prices he m.real m.inc.candidate hr
  exact a.rules_of_arcs c d oa rb hd hc

end Planar.Stack
end

-- Planar.PlaneTight
section
/-!
# Reduction of the exact machine statement to the balanced plane case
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

theorem meets (i : X) : Contacts (p.model i) (ordinary (p.rotation i)) :=
  Radial.contacts (p.plane i) (p.neighbor i) (p.other i)

theorem aligned (i : X) : (ordinary (p.rotation i)).Dual (radial (p.rotation i)) := by
  let _ := p.darts_nonempty i
  exact dual (p.plane i) (p.conn i).preconnected (p.neighbor i)

theorem existence (i : X) (h : p.good i) (hs : Small (G i) (K i)) :
    (p.model i).ExistenceTree (p.rep i) (K i) (W i) :=
  Outer.trees_of_resilient (R := p.rep i) (p.plane i) (p.robust i) (p.large i)
    ((by decide : 2040 ≤ 6000).trans (p.high i)) (W i) ⟨p.size i,h⟩ hs

theorem standard (i : X) : (p.model i).Ordinary :=
  ordinary_ofPlane (p.plane i) (p.neighbor i) (p.other i) (p.conn i)

def BalancedSolver : Prop :=
  ∀ {X : Type} {x : X → Word} {n K : X → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))} (p : PlaneCase x G K W),
    (∀ i, p.good i) → Certifies x G K W

include p in
theorem solve (h : BalancedSolver) : Certifies x G K W := by
  let _ := p.vertices_nonempty
  let _ := p.sites_nonempty
  apply p.data.balanceSplit (ordinary_arcs p.graph p.plane p.table)
    (radial_arcs p.graph p.plane p.table) p.aligned p.meets p.size
  intro Y y arg hx hb
  exact h (p.pull arg hx) hb

theorem target (h : BalancedSolver) : Planar.Target := by
  apply Request.Tight.resilient_target (limit := 5999)
  intro X x r W hr hw active hs
  have ha := hr.trans (Request.parts.reindex r)
  obtain ⟨q⟩ := build (n := fun i => (r i).order) (G := fun i => (r i).graph)
    (K := fun i => (r i).capacity) (W := W) ha.fst ha.snd hw (fun i => (active i).1) hs
    (fun i => (active i).2.2) (fun i => (r i).input.gridded)
  exact q.solve h

end PlaneCase
end Planar.Stack
end

-- Planar.PlaneCharges
section
/-!
# Listing the weighted demands and computing both thresholds
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}
variable {V : X → Type} [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
variable {I : ∀ i, Incidence (G i) (V i)}
    {R : ∀ i, (I i).Representatives}
    {M : ∀ i, Medial (I i)}

namespace MedialAccess
variable (a : MedialAccess x M R K W)

noncomputable def starList (I : ∀ i, Incidence (G i) (V i)) (i : X) :=
  (List.finRange (n i)).map (I i).star

def scaleAt (K n : X → ℕ) (i : X) := Sweep.weight (K i) (n i)
def lowPrice (K n : X → ℕ) (i : X) := Sweep.threshold (scaleAt K n i) (lowLimit (K i))
def stepPrice (K n : X → ℕ) (i : X) := Sweep.threshold (scaleAt K n i) ((K i : ℤ)+1)

noncomputable def charges (i : X) :=
  Sweep.weighted (a.edges i) (starList I i) (scaleAt K n i)

include a in
theorem scale : Can x (fun i => unary (scaleAt K n i)) :=
  (((a.inc.capacity.plus 1).scale 4).unary_add a.inc.order).plus 1

include a in
theorem threshold {f : X → ℤ} (hf : Can x (fun i => zcode (f i))) :
    Can x (fun i => zcode (Sweep.threshold (scaleAt K n i) (f i))) :=
  (a.scale.znat.zmul (Can.zmul (a := fun _ => 2) (Can.const _ _) hf)).zadd hf

include a in
theorem lowThreshold : Can x (fun i => zcode (lowPrice K n i)) :=
  a.threshold a.inc.capacity.low.znat

include a in
theorem stepThreshold : Can x (fun i => zcode (stepPrice K n i)) :=
  a.threshold (a.inc.capacity.znat.zadd (b := fun _ => 1) (Can.const _ _))

theorem faces :
    Can x (fun i => pack (Cut.Hyper.demandCode a.inc.sites i) (Sweep.faces (starList I i))) := by
  let d := a.inc.sites
  have hc := a.inc.star.map (b := d.subsetCode) (f := fun i => (I i).star)
    (Domain.fin a.inc.order).listed
  apply hc.mapList (Cut.Hyper.demandCode d) (fun _ s => (s,1))
  exact (Can.item x d.subsetCode (starList I)).pair (Can.const _ (unary 1))

theorem charges_code :
    Can x (fun i => pack (Cut.Hyper.demandCode a.inc.sites i) (a.charges i)) := by
  apply ((Cut.Hyper.ordinary a.inc.sites a.listed a.scale).append a.faces).congr
  intro i
  exact (Pack.append _ _ _).symm

end MedialAccess
end Planar.Stack
end
