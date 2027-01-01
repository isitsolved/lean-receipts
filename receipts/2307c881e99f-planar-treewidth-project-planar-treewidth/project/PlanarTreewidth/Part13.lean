import PlanarTreewidth.Part12

/-!
# Polynomial access to witnesses
-/

set_option linter.unusedSectionVars false

-- Planar.MachineFlapTest
section
/-!
# Testing a predicate on the unresolved components of a partial solution

One seed per outside vertex suffices. Duplicated components do not affect
the truth of a universal test or the correctness of its first counterexample.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {U C A : ∀ i, Finset (Fin (n i))} {G : ∀ i, SimpleGraph (Fin (n i))}
    {ok : ∀ i, Finset (Fin (n i)) → Prop} {a : ∀ i, Fragment (G i) (K i)}

def SetTest (x : X → Word) {n : X → ℕ} (p : ∀ i, Finset (Fin (n i)) → Prop) : Prop :=
  ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (C : ∀ j, Finset (Fin (n (arg j)))),
    Can y (fun j => x (arg j)) → Can y (fun j => setCode (C j)) →
      Decides y (fun j => p (arg j) (C j))

theorem SetTest.pull (h : SetTest x ok) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    SetTest y (fun j => ok (arg j)) := by
  intro Z z b C hy hc
  exact h (arg ∘ b) C (hy.trans (hx.reindex b)) hc

theorem SetTest.test (h : SetTest x ok) (hc : Can x (fun i => setCode (C i))) :
    Decides x (fun i => ok i (C i)) := h id C (Can.refl x) hc

namespace Fragment
variable {m : ℕ} {g : SimpleGraph (Fin m)} {s : Finset (Fin m)}

noncomputable def outside (g : SimpleGraph (Fin m)) (s : Finset (Fin m)) (v : Fin m) :=
  componentFrom g (Finset.univ \ s) v

theorem outside_flap {v : Fin m} (hv : v ∉ s) : Flap g s (outside g s v) :=
  componentFrom_spec _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩)

theorem enumerate_flaps (g : SimpleGraph (Fin m)) (s : Finset (Fin m))
    (p : Finset (Fin m) → Prop) :
    (∃ v, v ∉ s ∧ p (outside g s v)) ↔ ∃ C, Flap g s C ∧ p C := by
  constructor
  · rintro ⟨v,hv,hp⟩
    exact ⟨_,outside_flap hv,hp⟩
  · rintro ⟨C,hc,hp⟩
    obtain ⟨v,hv⟩ := hc.nonempty
    have hn := Flap.outside hc hv
    have he : outside g s v = C :=
      (outside_flap hn).unique hc (mem_componentFrom _ (hc.subset hv)) hv
    exact ⟨v,hn,he.symm ▸ hp⟩

theorem outsideCan (hg : Can x (fun i => encode (G i))) (hu : Can x (fun i => setCode (U i)))
    {v : ∀ i, Fin (n i)} (hv : Can x (fun i => vertexCode (v i))) :
    Can x (fun i => setCode (outside (G i) (U i) (v i))) := by
  have hn := Can.order G hg
  exact Can.component G hg (hn.diff hn.univSet hu) hv

theorem seed (hg : Can x (fun i => encode (G i))) (hu : Can x (fun i => setCode (U i)))
    (test : SetTest x ok) : Decides (bindV x n)
      (fun u => u.2 ∉ U u.1 ∧ ok u.1 (outside (G u.1) (U u.1) u.2)) := by
  have hv := Can.varV x n
  have hx := (Can.refl x).liftV n
  have hc := outsideCan (G := fun u : VertexCtx n => G u.1) (hg.liftV n) (hu.liftV n) hv
  exact ((hu.liftV n).memSet hv).neg.and (test Sigma.fst _ hx hc)

theorem existsFlap (hg : Can x (fun i => encode (G i))) (hu : Can x (fun i => setCode (U i)))
    (test : SetTest x ok) :
    Decides x (fun i => ∃ C, Flap (G i) (U i) C ∧ ok i C) :=
  ((Can.order G hg).exV
    (fun i v => v ∉ U i ∧ ok i (outside (G i) (U i) v)) (seed hg hu test)).congr
      (fun _ => enumerate_flaps _ _ _)

theorem chooseFlap (hg : Can x (fun i => encode (G i))) (hu : Can x (fun i => setCode (U i)))
    (test : SetTest x ok) (ex : ∀ i, ∃ C, Flap (G i) (U i) C ∧ ok i C) :
    ∃ C : ∀ i, Finset (Fin (n i)), Can x (fun i => setCode (C i)) ∧
      ∀ i, Flap (G i) (U i) (C i) ∧ ok i (C i) := by
  have hn := Can.order G hg
  obtain ⟨v,hv,can⟩ := (Domain.fin hn).pick
    (fun i v => v ∉ U i ∧ ok i (outside (G i) (U i) v)) (seed hg hu test)
    (fun i => (enumerate_flaps _ _ _).mpr (ex i))
  exact ⟨fun i => outside (G i) (U i) (v i),outsideCan hg hu (v := v) can,
    fun i => ⟨outside_flap (hv i).1,(hv i).2⟩⟩

theorem allows (hg : Can x (fun i => encode (G i))) (ha : Can x (fun i => (a i).code))
    (test : SetTest x ok) : Decides x (fun i => (a i).Allows (ok i)) := by
  have nt : SetTest x (fun i F => ¬ok i F) :=
    fun arg C hx hc => (test arg C hx hc).neg
  exact (existsFlap (ok := fun i F => ¬ok i F) hg (set ha) nt).neg.congr (by intro i; simp [Allows])

theorem chooseBad (hg : Can x (fun i => encode (G i))) (ha : Can x (fun i => (a i).code))
    (test : SetTest x ok) (bad : ∀ i, ¬(a i).Allows (ok i)) :
    ∃ C : ∀ i, Finset (Fin (n i)), Can x (fun i => setCode (C i)) ∧
      ∀ i, Flap (G i) (a i).covered (C i) ∧ ¬ok i (C i) := by
  have nt : SetTest x (fun i F => ¬ok i F) :=
    fun arg C hx hc => (test arg C hx hc).neg
  exact chooseFlap hg (set ha) nt (by intro i; simpa [Allows] using bad i)

end Fragment
end Planar.Stack
end

-- Planar.MachineFlapRank
section
/-!
# Progress for eliminating a family of unwanted flaps

Count vertices in unwanted components, rather than counting components.
One removal may split a remaining component. Every new unwanted component
is contained in an old one different from the selected component, so the
number of affected vertices strictly decreases.
-/

namespace Planar.Stack
open Planar.Tree
open scoped Classical

def Hereditary {V : Type} (p : Finset V → Prop) : Prop :=
  ∀ ⦃F C⦄, F ⊆ C → p C → p F

namespace Fragment
variable {m k : ℕ} {g : SimpleGraph (Fin m)} {a b c : Fragment g k}
    {ok : Finset (Fin m) → Prop} {A : Finset (Fin m)}

def Other (a : Fragment g k) (A F : Finset (Fin m)) : Prop :=
  ∃ D, Flap g a.covered D ∧ D ≠ A ∧ F ⊆ D

def Remains (a : Fragment g k) (ok : Finset (Fin m) → Prop) (b : Fragment g k) : Prop :=
  ∀ F, Flap g b.covered F → ¬ok F → ∃ D, Flap g a.covered D ∧ F ⊆ D

def Removed (a : Fragment g k) (ok : Finset (Fin m) → Prop)
    (A : Finset (Fin m)) (b : Fragment g k) : Prop :=
  ∀ F, Flap g b.covered F → ¬ok F → a.Other A F

noncomputable def pending (a : Fragment g k) (ok : Finset (Fin m) → Prop) :=
  Finset.univ.filter fun v => ∃ D, Flap g a.covered D ∧ ¬ok D ∧ v ∈ D

theorem pending_le (a : Fragment g k) (ok : Finset (Fin m) → Prop) :
    (a.pending ok).card ≤ m := by simpa using Finset.card_le_univ (a.pending ok)

@[simp] theorem pending_zero : (a.pending ok).card = 0 ↔ a.Allows ok := by
  rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hn F hf
    by_contra hb
    obtain ⟨v,hv⟩ := hf.nonempty
    exact hn v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,F,hf,hb,hv⟩)
  · intro h v hv
    obtain ⟨_,F,hf,hb,_⟩ := Finset.mem_filter.mp hv
    exact hb (h F hf)

theorem Remains.refl (a : Fragment g k) (ok : Finset (Fin m) → Prop) : a.Remains ok a :=
  fun F hf _ => ⟨F,hf,Finset.Subset.refl _⟩

theorem Remains.advance (h : a.Remains ok b) (hered : Hereditary ok) (hs : b.Removed ok A c) :
    a.Remains ok c := by
  intro F hf hn
  obtain ⟨D,hd,_,hsub⟩ := hs F hf hn
  obtain ⟨E,he,hde⟩ := h D hd (fun h => hn (hered hsub h))
  exact ⟨E,he,hsub.trans hde⟩

theorem Removed.smaller (h : a.Removed ok A b) (hered : Hereditary ok)
    (ha : Flap g a.covered A) (hn : ¬ok A) :
    (b.pending ok).card ≤ (a.pending ok).card - 1 := by
  obtain ⟨v,hv⟩ := ha.nonempty
  have hlt : b.pending ok ⊂ a.pending ok := by
    constructor
    · intro u hu
      obtain ⟨_,F,hf,hbad,hm⟩ := Finset.mem_filter.mp hu
      obtain ⟨D,hd,_,hsub⟩ := h F hf hbad
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D,hd,
        fun h => hbad (hered hsub h),hsub hm⟩
    · intro he
      have hm : v ∈ a.pending ok :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,A,ha,hn,hv⟩
      obtain ⟨_,F,hf,hbad,hv'⟩ := Finset.mem_filter.mp (he hm)
      obtain ⟨D,hd,hne,hsub⟩ := h F hf hbad
      exact hne (hd.unique ha (hsub hv') hv)
  have := Finset.card_lt_card hlt
  omega

end Fragment
end Planar.Stack
end

-- Planar.MachineFlapLoop
section
/-!
# Compiling one sweep of a family of unwanted flaps

The loop carries one bounded partial solution. A supplied removal
operation sees an arbitrary offending component and a proof that every
current offending component comes from the original instance. It is
invoked at most once per graph vertex.
-/

namespace Planar.Stack.Fragment
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {ok : ∀ i, Finset (Fin (n i)) → Prop}
    {a : ∀ i, Fragment (G i) (K i)}

theorem sweep (hg : Can x (fun i => encode (G i))) (ha : Can x (fun i => (a i).code))
    (test : SetTest x ok) (hered : ∀ i, Hereditary (ok i))
    (step : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
      (b : ∀ j, Fragment (G (arg j)) (K (arg j)))
      (A : ∀ j, Finset (Fin (n (arg j)))),
      Can y (fun j => x (arg j)) → Can y (fun j => (b j).code) →
      Can y (fun j => setCode (A j)) →
      (∀ j, (a (arg j)).Remains (ok (arg j)) (b j)) →
      (∀ j, Flap (G (arg j)) (b j).covered (A j) ∧ ¬ok (arg j) (A j)) →
      Produces y (fun j => @code _ (K (arg j)) (G (arg j)))
        (fun j c => (b j).Removed (ok (arg j)) (A j) c)) :
    Produces x (fun i => @code _ (K i) (G i)) (fun i b => b.Allows (ok i)) := by
  let State := fun i => {b : Fragment (G i) (K i) // (a i).Remains (ok i) b}
  let f := fun i (b : State i) => b.val.code
  let rank := fun i (b : State i) => (b.val.pending (ok i)).card
  let start := fun i => (⟨a i,Remains.refl _ _⟩ : State i)
  have hn := Can.order G hg
  have space : ∃ p : Bound, ∀ i b, (f i b).length ≤ p (x i).length := by
    obtain ⟨p,hp⟩ := hn.unary_bound
    refine ⟨limit.comp p,fun i b => b.val.code_le.trans ?_⟩
    rw [Bound.eval_comp]
    exact limit.mono (hp i)
  have run : Produces x f (fun i b => rank i b = 0) := by
    refine Produces.descend f n rank start hn ha (fun i => pending_le _ _) space ?_
    intro Y y arg b hx hb
    let B := fun j => (b j).val
    have hg' := hx.trans (hg.reindex arg)
    have test' : SetTest y (fun j => ok (arg j)) := test.pull arg hx
    apply Produces.branch (allows (a := B) (ok := fun j => ok (arg j)) hg' hb test')
    · exact ⟨fun u => b u.val,hb.reindex Subtype.val, fun u =>
        Nat.le_trans ((pending_zero.mpr u.property).le) (Nat.zero_le _)⟩
    · let Active := {j // ¬(B j).Allows (ok (arg j))}
      let t := fun u : Active => u.val
      let g := fun u => arg (t u)
      have hh := hx.reindex t
      obtain ⟨A,hA,bad⟩ := chooseBad (a := fun u => B (t u))
        (ok := fun u => ok (g u)) (hg'.reindex t) (hb.reindex t) (test.pull g hh)
        (fun u => u.property)
      obtain ⟨c,hc,small⟩ := step g (fun u => B (t u)) A hh (hb.reindex t) hA
        (fun u => (b (t u)).property) bad
      exact ⟨fun u => ⟨c u,(b (t u)).property.advance (hered _) (small u)⟩,hc,
        fun u => (small u).smaller (hered _) (bad u).1 (bad u).2⟩
  obtain ⟨b,hb,hzero⟩ := run
  exact ⟨fun i => (b i).val,hb,fun i => pending_zero.mp (hzero i)⟩

end Planar.Stack.Fragment
end

-- Planar.MachineProject
section
/-!
# Projection and joining as diagram operations

After changing the bags, the two diagrams are joined at the selected
anchors. The presentation theorem identifies the result with the exact
abstract patch used in the proof of the flap removal lemma.
-/

namespace Planar.Stack
open Planar.Tree Diagram
open scoped Classical
variable {X : Type} {x : X → Word} {n K : X → ℕ}
    {L : ∀ i, Diagram (Fin (n i))} {U C S T : ∀ i, Finset (Fin (n i))}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {P : ∀ i, Patch (G i) (K i) (U i)} {f : ∀ i, (P i).D.ι → Word}

theorem Can.projectedSet (hn : Can x (fun i => unary (n i)))
    (hu : Can x (fun i => setCode (U i))) (hs : Can x (fun i => setCode (S i)))
    (ht : Can x (fun i => setCode (T i))) :
    Can x (fun i => setCode (Tree.projectedSet (U i) (S i) (T i))) :=
  hn.union (hn.inter hu ht) (hn.inter hs ht)

theorem EffectivePatch.project (h : EffectivePatch x L P f)
    (hc : Can x (fun i => setCode (C i))) (ok : ∀ i, Flap (G i) (U i) (C i))
    (hs : Can x (fun i => setCode (S i))) (ht : Can x (fun i => setCode (T i))) :
    ∃ M : ∀ i, Diagram (Fin (n i)), Can x (fun i => (M i).code) ∧
      ∀ i, (M i).Presents ((P i).project (ok i) (S i) (T i)) (f i) := by
  let d := h.named.domain
  let node := fun i j => (f i j, (P i).projectBag (ok i) (S i) (T i) j)
  let M := fun i => (⟨(d.rows i).map (node i),(L i).links⟩ : Diagram (Fin (n i)))
  have hb := (h.pull Sigma.fst d.outer).projectBag (d.lift hc) (fun u => ok u.1)
    (d.lift hs) (d.lift ht) (j := fun u : Σ i, (P i).D.ι => u.2) d.var
  have hm := d.listed.mapList (B := fun i => Word × Finset (Fin (n i))) (fun _ => nodeCode)
    node ((d.var.pair hb).reindex (fun e : Entry d.rows => ⟨e.arg,e.val⟩))
  refine ⟨M,hm.pair h.named.code.treeLinks,fun i =>
    ⟨(h.named.present i).inj, ?_, (h.named.present i).links⟩⟩
  intro s B
  change (s,B) ∈ (d.rows i).map (node i) ↔
    ∃ j, f i j = s ∧ (P i).projectBag (ok i) (S i) (T i) j = B
  simp [node,d.covers]

section
variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {A B W Z R Q : Finset V} {k : ℕ} {l r : Diagram V}
    {p : Patch H k W} {q : Patch H k Z} {a : p.D.ι → Word} {b : q.D.ι → Word}

theorem Diagram.anchored_join (ha : Flap H W A) (hb : Flap H Z B)
    (h : MinimumCut H A B R Q)
    (hl : l.Presents (p.project ha R Q) a) (hr : r.Presents (q.project hb Q R) b) :
    (l.join r (a (p.anchor A ha)) (b (q.anchor B hb))).Anchored H
      (projectedSet W R Q ∪ projectedSet Z Q R) k := by
  have h₀ := projected_inter (U := W) (W := Z) (X := R) (Y := Q)
  have h₁ : projectedSet W R Q ∩ projectedSet Z Q R ⊆ Q ∩ R := by
    rw [Finset.inter_comm Q R]
    exact h₀
  have hh := hl.join hr (p.anchor A ha) (q.anchor B hb) (h.projected W Z)
    (h₀.trans (p.projectBag_root ha R Q)) (h₁.trans (q.projectBag_root hb Q R))
  exact Diagram.Presents.anchored (p.pair q ha hb h) hh

end
end Planar.Stack
end

-- Planar.MachineVertexCut
section
/-!
# Minimum vertex separations via constrained directed cuts

The only ordinary arcs are bridges from an incoming copy of a vertex to
its outgoing copy. A hard reverse implication forbids leaving that vertex
out of both sides. The remaining implications encode the edge condition
and require the two prescribed sets to lie strictly on opposite sides.
-/

namespace Planar.Stack.VertexCut
open Cut Menger Planar.Tree
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B X Y : Finset V}

def bridges (V : Type) : Network (Node V) V where
  src := Menger.source
  dst := sink
  different := by simp [Menger.source, sink]
  tail := entry
  head := exit
  active := fun _ => True

def rules (G : SimpleGraph V) (A B : Finset V) (u v : Node V) : Prop :=
  (∃ a ∈ A, (u,v) = (Menger.source,exit a)) ∨
  (∃ b ∈ B, (u,v) = (entry b,sink)) ∨
  (∃ a b, (a = b ∨ G.Adj a b) ∧ (u,v) = (exit a,entry b))

def mark (X Y : Finset V) : Node V → Prop
  | (false,none) => True
  | (true,none) => False
  | (false,some a) => a ∈ X
  | (true,some a) => a ∉ Y

variable [Fintype V] [DecidableEq V]

theorem mark_legal (h : Divides G A B X Y) : Respects (rules G A B) (mark X Y) := by
  intro u v hr hv
  rcases hr with ⟨a,ha,he⟩ | ⟨b,hb,he⟩ | ⟨a,b,hab,he⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Finset.disjoint_left.mp h.left ha
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Finset.disjoint_left.mp h.right hb hv
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hu := (h.mem a).resolve_right hv
    rcases hab with rfl | he
    · exact hu
    change b ∈ X
    by_contra hb
    exact h.sep _ hu hv _ ((h.mem b).resolve_left hb) hb he

theorem feasible (h : Apart G A B) : (bridges V).feasible (rules G A B) :=
  ⟨_,⟨True.intro,id⟩,mark_legal h.divides⟩

noncomputable def lhs (P : Node V → Prop) : Finset V := Finset.univ.filter (fun a => P (entry a))
noncomputable def rhs (P : Node V → Prop) : Finset V := Finset.univ.filter (fun a => ¬P (exit a))

omit [DecidableEq V] in
@[simp] theorem mem_lhs {P : Node V → Prop} {a : V} : a ∈ lhs P ↔ P (entry a) := by
  simp [lhs]

omit [DecidableEq V] in
@[simp] theorem mem_rhs {P : Node V → Prop} {a : V} : a ∈ rhs P ↔ ¬P (exit a) := by
  simp [rhs]

theorem decode {P : Node V → Prop} (hp : (bridges V).Separates P)
    (hr : Respects (rules G A B) P) : Divides G A B (lhs P) (rhs P) := by
  have move {a b : V} (hab : a = b ∨ G.Adj a b) : P (exit a) → P (entry b) :=
    hr _ _ (.inr (.inr ⟨a,b,hab,rfl⟩))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · ext a
    simp only [Finset.mem_union, mem_lhs, mem_rhs, Finset.mem_univ, iff_true]
    exact or_iff_not_imp_right.mpr (fun h => move (.inl rfl) (not_not.mp h))
  · intro a _ ha b _ hb hab
    exact hb (mem_lhs.mpr (move (.inr hab) (by simpa using ha)))
  · exact Finset.disjoint_left.mpr (fun a ha hy =>
      (mem_rhs.mp hy) (hr _ _ (.inl ⟨a,ha,rfl⟩) hp.1))
  · exact Finset.disjoint_left.mpr (fun b hb hx =>
      hp.2 (hr _ _ (.inr (.inl ⟨b,hb,rfl⟩)) (mem_lhs.mp hx)))

theorem cost (l : List V) (full : ∀ a, a ∈ l) (P : Node V → Prop) :
    (bridges V).cost l (fun _ => False) P = ((lhs P ∩ rhs P).card : ℤ) := by
  have he : (bridges V).charged l P = lhs P ∩ rhs P := by
    ext a
    rw [Network.mem_charged _ _ full, Finset.mem_inter, mem_lhs, mem_rhs]
    exact ⟨And.right, fun h => ⟨True.intro, h⟩⟩
  change (((bridges V).charged l P).card : ℤ) = _
  rw [he]

theorem minimum (l : List V) (full : ∀ a, a ∈ l) {P : Node V → Prop}
    (h : (bridges V).Best (rules G A B) l P) :
    MinimumCut G A B (lhs P) (rhs P) := by
  refine ⟨decode h.1 h.2.1, fun X Y hxy => ?_⟩
  have hm := h.2.2 (mark X Y) ⟨True.intro,id⟩ (mark_legal hxy)
  have he : lhs (mark X Y) ∩ rhs (mark X Y) = X ∩ Y := by
    ext a
    simp [entry, exit, mark]
  rw [cost l full, cost l full, he] at hm
  exact Int.ofNat_le.mp hm

end Planar.Stack.VertexCut
end

-- Planar.MachineVertexProgram
section
/-!
# Computing a least-order separation for two non-touching sets
-/

namespace Planar.Stack
open Cut Menger Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n : X → ℕ} {a : ∀ i, Fin (n i)}
    {A B : ∀ i, Finset (Fin (n i))} {e : ∀ i, Label (Fin (n i))}

namespace VertexCut

theorem effective (hn : Can x (fun i => unary (n i))) :
    Effective (vertices hn) (Domain.fin hn) (fun i => bridges (Fin (n i))) :=
  ⟨Can.const _ (pair [false] []), Can.const _ (pair [true] []),
   can_entry (Can.varV x n), can_exit (Can.varV x n), Decides.const _ True⟩

theorem beginTest (he : Can x (fun i => labelCode (e i))) (ha : Can x (fun i => vertexCode (a i))) :
    Decides x (fun i => e i = (Menger.source,exit (a i))) := by
  have ht : Can x (fun i => labelCode (Menger.source, exit (a i))) :=
    (Can.const _ (pair [false] [])).pair (can_exit ha)
  exact (he.eq ht).decides (by intro i; simp [label_injective.eq_iff])

theorem endTest (he : Can x (fun i => labelCode (e i))) (ha : Can x (fun i => vertexCode (a i))) :
    Decides x (fun i => e i = (entry (a i),sink)) := by
  have ht : Can x (fun i => labelCode (entry (a i), sink)) :=
    (can_entry ha).pair (Can.const _ (pair [true] []))
  exact (he.eq ht).decides (by intro i; simp [label_injective.eq_iff])

theorem legal (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (ha : Can x (fun i => setCode (A i))) (hb : Can x (fun i => setCode (B i)))
    (he : Can x (fun i => labelCode (e i))) :
    Decides x (fun i => rules (G i) (A i) (B i) (e i).1 (e i).2) := by
  have hn := Can.order G hg
  have hv := Can.varV x n
  have start := hn.exV (fun i v => v ∈ A i ∧ e i = (Menger.source,exit v))
    (((ha.liftV n).memSet hv).and (beginTest (he.liftV n) hv))
  have finish := hn.exV (fun i v => v ∈ B i ∧ e i = (entry v,sink))
    (((hb.liftV n).memSet hv).and (endTest (he.liftV n) hv))
  apply start.or
  apply finish.or
  let d := Domain.fin hn
  let p := d.product d
  let ctx := Σ i, Fin (n i) × Fin (n i)
  have hc : Can p.bind (fun u => pair (vertexCode u.2.1) (vertexCode u.2.2)) := p.var
  have adj := Can.adj (n := fun u : ctx => n u.1) (fun u => G u.1) (p.lift hg)
    (a := fun u => u.2.1) (b := fun u => u.2.2) hc.fst hc.snd
  have test := ((hc.fst.eqV hc.snd).or adj).and (is_edge (p.lift he) hc.fst hc.snd)
  exact (p.ex (fun i a => (a.1 = a.2 ∨ (G i).Adj a.1 a.2) ∧
    e i = (exit a.1, entry a.2)) test).congr (by intro i; simp)

end VertexCut

open VertexCut in
theorem Can.minimumCut (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (ha : Can x (fun i => setCode (A i))) (hb : Can x (fun i => setCode (B i)))
    (apart : ∀ i, Apart (G i) (A i) (B i)) :
    ∃ L R : ∀ i, Finset (Fin (n i)), Can x (fun i => setCode (L i)) ∧
      Can x (fun i => setCode (R i)) ∧ ∀ i, MinimumCut (G i) (A i) (B i) (L i) (R i) := by
  have hn := Can.order G hg
  let E := labels hn
  let D := Menger.vertices hn
  let r := fun i => rules (G i) (A i) (B i)
  have hr := legal (n := fun u : Σ i, Label (Fin (n i)) => n u.1) (fun u => G u.1)
    (E.lift hg) (E.lift ha) (E.lift hb) (e := Sigma.snd) E.var
  obtain ⟨P,hp,hm⟩ := (VertexCut.effective hn).best (R := r) hr (fun i => feasible (apart i))
  refine ⟨fun i => lhs (P i), fun i => rhs (P i), ?_, ?_,
    fun i => minimum _ ((Domain.fin hn).covers i) (hm i)⟩
  · apply hn.collect
    exact (D.lookup (Y := VertexCtx n) (arg := Sigma.fst) (p := fun u => P u.1) (a := fun u => entry u.2)
      (hp.liftV n) (can_entry (Can.varV x n))).congr (fun _ => mem_lhs.symm)
  · apply hn.collect
    exact (D.lookup (Y := VertexCtx n) (arg := Sigma.fst) (p := fun u => P u.1) (a := fun u => exit u.2)
      (hp.liftV n) (can_exit (Can.varV x n))).neg.congr (fun _ => mem_rhs.symm)

end Planar.Stack
end

-- Planar.MachinePairFlaps
section
/-!
# Removing one pair of non-touching flaps in polynomial time

Compute a minimum separation. Project and join the two trees, then
compress the result before returning it. Every surviving flap is
contained in a non-selected source flap, even if a component splits.
-/

namespace Planar.Stack.Fragment
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n K : X → ℕ}
    {A B : ∀ i, Finset (Fin (n i))} {G : ∀ i, SimpleGraph (Fin (n i))}
    {a b : ∀ i, Fragment (G i) (K i)}

def Inherits {m k : ℕ} {g : SimpleGraph (Fin m)} (l r : Fragment g k)
    (S T : Finset (Fin m)) (p : Fragment g k) :=
  p.Allows (fun F => (∃ D, Flap g l.covered D ∧ D ≠ S ∧ F ⊆ D) ∨
    (∃ D, Flap g r.covered D ∧ D ≠ T ∧ F ⊆ D))

theorem removePair (hg : Can x (fun i => encode (G i))) (hk : Can x (fun i => unary (K i)))
    (ha : Can x (fun i => (a i).code)) (hb : Can x (fun i => (b i).code))
    (hA : Can x (fun i => setCode (A i))) (hB : Can x (fun i => setCode (B i)))
    (fa : ∀ i, Flap (G i) (a i).covered (A i)) (fb : ∀ i, Flap (G i) (b i).covered (B i))
    (sep : ∀ i, Apart (G i) (A i) (B i)) :
    ∃ p : ∀ i, Fragment (G i) (K i), Can x (fun i => (p i).code) ∧
      ∀ i, Inherits (a i) (b i) (A i) (B i) (p i) := by
  obtain ⟨S,T,hs,ht,cut⟩ := Can.minimumCut G hg hA hB sep
  obtain ⟨P,f,hp⟩ := effectivePatch (fun i => (a i).valid) hg (set ha) (diagram ha)
  obtain ⟨Q,g,hq⟩ := effectivePatch (fun i => (b i).valid) hg (set hb) (diagram hb)
  obtain ⟨L,hl,pl⟩ := hp.project hA fa hs ht
  obtain ⟨R,hr,pr⟩ := hq.project hB fb ht hs
  have join := hl.treeJoin hr (hp.readAnchor hA fa) (hq.readAnchor hB fb)
  have ok := fun i => Diagram.anchored_join (fa i) (fb i) (cut i) (pl i) (pr i)
  have hn := Can.order G hg
  have hu := hn.union (hn.projectedSet (set ha) hs ht) (hn.projectedSet (set hb) ht hs)
  obtain ⟨p,hc,he⟩ := compressed ok join hn hk hu
  refine ⟨p,hc,fun i F hf => ?_⟩
  rw [he i] at hf
  rcases (cut i).inherit hf with ⟨D,hd,hne,hsub,_⟩ | ⟨D,hd,hne,hsub,_⟩
  · exact .inl ⟨D,hd,hne,hsub⟩
  · exact .inr ⟨D,hd,hne,hsub⟩

end Planar.Stack.Fragment
end

-- Planar.MachineEliminate
section
/-!
# Compiling the two-family removal lemma

For a fixed offending component of the first input, treat all its other
components as temporarily acceptable. A sweep of the second input then
removes this exception. A second sweep, invoking the first as its step,
eliminates all the exceptions of the first input.
-/

namespace Planar.Stack.Fragment
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {ok : ∀ i, Finset (Fin (n i)) → Prop}
    {a b : ∀ i, Fragment (G i) (K i)} {A : ∀ i, Finset (Fin (n i))}

theorem otherTest (hg : Can x (fun i => encode (G i))) (ha : Can x (fun i => (a i).code))
    (hA : Can x (fun i => setCode (A i))) :
    SetTest x (fun i => (a i).Other (A i)) := by
  intro Y y arg F hx hf
  let p := fun j D => D ≠ A (arg j) ∧ F j ⊆ D
  have g := hx.trans (hg.reindex arg)
  apply existsFlap (G := fun j => G (arg j)) (ok := p) g (hx.trans ((set ha).reindex arg))
  intro Z z t D hy hd
  have h := hy.trans ((hx.trans (hA.reindex arg)).reindex t)
  have he : Decides z (fun l => D l = A (arg (t l))) :=
    (hd.eq h).decides (by intro i; simp [setCode_injective.eq_iff])
  have hn := hy.trans ((Can.order (fun j => G (arg j)) g).reindex t)
  exact he.neg.and (hn.subset (hy.trans (hf.reindex t)) hd)

theorem eliminateOne (hg : Can x (fun i => encode (G i))) (hk : Can x (fun i => unary (K i)))
    (ha : Can x (fun i => (a i).code)) (hb : Can x (fun i => (b i).code))
    (hA : Can x (fun i => setCode (A i))) (fa : ∀ i, Flap (G i) (a i).covered (A i))
    (test : SetTest x ok) (hered : ∀ i, Hereditary (ok i))
    (sep : ∀ i D, Flap (G i) (b i).covered D → ¬ok i D → Apart (G i) (A i) D) :
    Produces x (fun i => @code _ (K i) (G i))
      (fun i c => (a i).Removed (ok i) (A i) c) := by
  let temp := fun i F => ok i F ∨ (a i).Other (A i) F
  have ht : SetTest x temp := by
    intro Y y arg F hx hf
    exact (test arg F hx hf).or (otherTest hg ha hA arg F hx hf)
  have down (i : X) : Hereditary (temp i) := by
    rintro F D fd (h | ⟨C,hc,hne,hd⟩)
    · exact .inl (hered i fd h)
    · exact .inr ⟨C,hc,hne,fd.trans hd⟩
  have run : Produces x (fun i => @code _ (K i) (G i)) (fun i c => c.Allows (temp i)) := by
    apply sweep (ok := temp) hg hb ht down
    intro Y y arg c B hx hc hB rem bad
    have hab (j : Y) : Apart (G (arg j)) (A (arg j)) (B j) := by
      obtain ⟨D,hd,hsub⟩ := rem j (B j) (bad j).1 (bad j).2
      have hn : ¬ok (arg j) D := fun h => (bad j).2 (.inl (hered _ hsub h))
      exact (sep (arg j) D hd hn).mono (Finset.Subset.refl _) hsub
    obtain ⟨d,hcan,hs⟩ := removePair (a := fun j => a (arg j)) (b := c)
      (hx.trans (hg.reindex arg)) (hx.trans (hk.reindex arg)) (hx.trans (ha.reindex arg)) hc
      (hx.trans (hA.reindex arg)) hB (fun j => fa (arg j)) (fun j => (bad j).1) hab
    refine ⟨d,hcan,?_⟩
    intro j F hf hn
    exact (hs j F hf).resolve_left (fun h => hn (.inr h))
  exact run.mono (fun _ _ h F hf hn => (h F hf).resolve_left hn)

theorem eliminate (hg : Can x (fun i => encode (G i))) (hk : Can x (fun i => unary (K i)))
    (ha : Can x (fun i => (a i).code)) (hb : Can x (fun i => (b i).code))
    (test : SetTest x ok) (hered : ∀ i, Hereditary (ok i))
    (sep : ∀ i A, Flap (G i) (a i).covered A → ¬ok i A →
      ∀ B, Flap (G i) (b i).covered B → ¬ok i B → Apart (G i) A B) :
    Produces x (fun i => @code _ (K i) (G i)) (fun i c => c.Allows (ok i)) := by
  apply sweep (ok := ok) hg ha test hered
  intro Y y arg c A hx hc hA rem bad
  refine eliminateOne (a := c) (b := fun j => b (arg j)) (ok := fun j => ok (arg j))
    (hx.trans (hg.reindex arg)) (hx.trans (hk.reindex arg)) hc (hx.trans (hb.reindex arg))
    hA (fun j => (bad j).1) (test.pull arg hx) (fun j => hered (arg j)) ?_
  intro j B hb hn
  obtain ⟨D,hd,hsub⟩ := rem j (A j) (bad j).1 (bad j).2
  have hd' : ¬ok (arg j) D := fun h => (bad j).2 (hered _ hsub h)
  exact (sep (arg j) D hd hd' B hb hn).mono hsub (Finset.Subset.refl _)

end Planar.Stack.Fragment
end

-- Planar.MachineCover
section
/-!
# Producing a partial solution covering prescribed vertices

The separation rule combines two partial solutions covering the
corresponding projected sets. It returns an explicit bounded diagram
covering the whole requested set.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical

section
variable {m k : ℕ} {g : SimpleGraph (Fin m)} {a b : Fragment g k}
    {W S T A B : Finset (Fin m)}

theorem Fragment.cover_iff :
    W ⊆ a.covered ↔ a.Allows (fun F => Disjoint F W) := by
  constructor
  · intro h F hf
    exact Finset.disjoint_left.mpr fun _ hv hw => Flap.outside hf hv (h hw)
  · intro h v hv
    by_contra hn
    obtain ⟨C,hc,hm⟩ := exists_flap g hn
    exact Finset.disjoint_left.mp (h C hc) hm hv

private theorem apart (h : Separation g S T)
    (hl : projectedSet W T S ⊆ a.covered) (hr : projectedSet W S T ⊆ b.covered)
    (ha : Flap g a.covered A) (hn : ¬Disjoint A W)
    (hb : Flap g b.covered B) (hm : ¬Disjoint B W) : Apart g A B := by
  have hp := Fragment.cover_iff.mp hl A ha
  have hq := Fragment.cover_iff.mp hr B hb
  have hdA : Disjoint A (S ∩ T) := by
    rw [Finset.inter_comm]
    exact hp.mono_right Finset.subset_union_right
  have hdB : Disjoint B (S ∩ T) := hq.mono_right Finset.subset_union_right
  have hAS : Disjoint A S := by
    rcases h.connected_side ha.connected hdA with hax | hay
    · exact hax
    · refine False.elim (hn (Finset.disjoint_left.mpr fun x hx hxw => ?_))
      have hxx := (h.mem x).resolve_right (Finset.disjoint_left.mp hay hx)
      exact Finset.disjoint_left.mp hp hx (mem_projectedSet.mpr (.inl ⟨hxw,hxx⟩))
  have hBT : Disjoint B T := by
    rcases h.connected_side hb.connected hdB with hbx | hby
    · refine False.elim (hm (Finset.disjoint_left.mpr fun y hy hyw => ?_))
      have hyy := (h.mem y).resolve_left (Finset.disjoint_left.mp hbx hy)
      exact Finset.disjoint_left.mp hq hy (mem_projectedSet.mpr (.inl ⟨hyw,hyy⟩))
    · exact hby
  have hAT : A ⊆ T := fun x hx => (h.mem x).resolve_left (Finset.disjoint_left.mp hAS hx)
  have hBS : B ⊆ S := fun y hy => (h.mem y).resolve_right (Finset.disjoint_left.mp hBT hy)
  exact ⟨hAS.mono_right hBS, fun _ hx _ hy =>
    h.sep.symm _ (hAT hx) (Finset.disjoint_left.mp hAS hx)
      _ (hBS hy) (Finset.disjoint_left.mp hBT hy)⟩

end
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {W U S T : ∀ i, Finset (Fin (n i))}

def Covers (x : X → Word) (G : ∀ i, SimpleGraph (Fin (n i))) (K : X → ℕ)
    (W : ∀ i, Finset (Fin (n i))) : Prop :=
  Produces x (fun i => @Fragment.code _ (K i) (G i)) (fun i a => W i ⊆ a.covered)

namespace Covers

theorem pull (h : Covers x G K W) (arg : Y → X) (hx : Can y (fun i => x (arg i))) :
    Covers y (fun i => G (arg i)) (fun i => K (arg i)) (fun i => W (arg i)) :=
  Produces.pull h arg hx

theorem mono (h : Covers x G K W) (inc : ∀ i, U i ⊆ W i) : Covers x G K U :=
  Produces.mono h (fun i _ h => (inc i).trans h)

theorem star (h : ∀ i, (W i).card ≤ K i) (hw : Can x (fun i => setCode (W i))) :
    Covers x G K W :=
  ⟨fun i => Fragment.star (G i) (W i) (h i),Fragment.start G h hw,fun _ => Finset.Subset.refl _⟩

theorem empty : Covers x G K (fun _ => ∅) :=
  star (by simp) (Can.emptySet n)

theorem split (hg : Can x (fun i => encode (G i))) (hk : Can x (fun i => unary (K i)))
    (hw : Can x (fun i => setCode (W i))) (sep : ∀ i, Separation (G i) (S i) (T i))
    (hl : Covers x G K (fun i => projectedSet (W i) (T i) (S i)))
    (hr : Covers x G K (fun i => projectedSet (W i) (S i) (T i))) :
    Covers x G K W := by
  obtain ⟨a,ha,pa⟩ := hl
  obtain ⟨b,hb,pb⟩ := hr
  let ok := fun i F => Disjoint F (W i)
  have test : SetTest x ok := by
    intro Y y arg F hx hf
    have hn := hx.trans ((Can.order G hg).reindex arg)
    have hu := hx.trans (hw.reindex arg)
    exact (hn.subset (hn.inter hf hu) (Can.emptySet _)).congr (by
      intro j
      simp [ok,Finset.disjoint_iff_inter_eq_empty])
  have run := Fragment.eliminate (ok := ok) hg hk ha hb test
    (fun _ _ _ h t => t.mono_left h)
    (fun i _ fa na _ fb nb => apart (sep i) (pa i) (pb i) fa na fb nb)
  exact run.mono (fun _ _ h => Fragment.cover_iff.mpr h)

end Covers
end Planar.Stack
end

-- Planar.MachineMaskList
section
/-!
# List operations for families of masks
-/

namespace Planar.Stack
open Planar.Tree Planar.Tree.Medial

variable {X : Type} {x : X → Word} {A : X → Type}
    {f : ∀ i, A i → Word} {l r : ∀ i, List (A i)}

namespace Can

theorem sublistsOrder (h : Can x (fun i => pack (f i) (l i)))
    (small : ∃ q : Bound, ∀ i, 2 ^ (l i).length ≤ q (x i).length) :
    Can x (fun i => pack (pack (f i)) (l i).sublists) := by
  let k := fun i => (l i).reverse.sublists'
  let g := fun i => pack (f i)
  have hc := h.reverseList.sublists (by simpa using small)
  have hv := (Can.item x g k)
  unfold g at hv
  apply (hc.mapList (B := fun i => List (A i)) g (fun _ => List.reverse) hv.reverseList).congr
  intro i
  rw [List.sublists_eq_sublists']

theorem firstD (h : Can x (fun i => pack (f i) (l i)))
    (z : ∀ i, A i) (ne : ∀ i, l i ≠ []) :
    Can x (fun i => f i ((l i).headD (z i))) := by
  apply (h.itemAt (n := fun _ => 0) (Can.const x []) (fun i =>
    List.length_pos_iff.mpr (ne i))).congr
  intro i
  have he (t : List (A i)) (ht : t ≠ []) :
      t[0]'(List.length_pos_iff.mpr ht) = t.headD (z i) := by
    cases t with
    | nil => contradiction
    | cons => rfl
  exact congrArg (f i) (he _ (ne i))

theorem inList (inj : ∀ i, Function.Injective (f i))
    (hr : Can x (fun i => pack (f i) (r i))) (l : ∀ i, List (A i)) :
    Decides (entryWord x f l) (fun u => u.val ∈ r u.arg) :=
  Decides.mem (repr := fun u : Entry l => f u.arg) (a := fun u => u.val)
    (l := fun u => r u.arg) (fun u => inj u.arg) (Can.item x f l) (hr.inEntry _ _)

end Can

namespace Domain
variable (d : Domain x A) [∀ i, DecidableEq (A i)]
    {ps : ∀ i, List (Finset (A i))}

theorem joinMasks (hp : Can x (fun i => pack (d.subsetCode i) (ps i))) :
    Can x (fun i => d.subsetCode i (Medial.joinMasks (ps i))) := by
  let p := Domain.fin hp.listLength
  apply (p.biUnion d (g := fun i => (ps i).get) hp.get p.univSet).congr
  intro i
  congr 1
  ext v
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Medial.mem_joinMasks]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,List.get_mem _ _,hj⟩
  · rintro ⟨Y,hy,hv⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
    exact ⟨j,hv⟩

end Domain
end Planar.Stack
end

-- Planar.MachineIncidence
section
/-!
# Incidence operations for effective certificates
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {W : ∀ i, Finset (Fin (n i))} {B : ∀ i, Finset (Fin (n i))}
    {L T : ∀ i, List (Finset (V i))} {U Z Q : ∀ i, Finset (V i)}

structure IncidenceAccess (x : X → Word) (I : ∀ i, Incidence (G i) (V i))
    (K : X → ℕ) (W : ∀ i, Finset (Fin (n i))) where
  sites : Domain x V
  graph : Can x (fun i => encode (G i))
  capacity : Can x (fun i => unary (K i))
  candidate : Can x (fun i => setCode (W i))
  star : Uniform x (fun i => @vertexCode (n i))
    (fun i v => sites.subsetCode i ((I i).star v))

namespace IncidenceAccess
variable (a : IncidenceAccess x I K W)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    IncidenceAccess y (fun j => I (arg j)) (fun j => K (arg j)) (fun j => W (arg j)) where
  sites := a.sites.pull arg hx
  graph := hx.trans (a.graph.reindex arg)
  capacity := hx.trans (a.capacity.reindex arg)
  candidate := hx.trans (a.candidate.reindex arg)
  star := a.star.pull arg hx

omit [∀ i, DecidableEq (V i)] in
include a in
theorem order : Can x (fun i => unary (n i)) := Can.order G a.graph

theorem interior (hu : Can x (fun i => a.sites.subsetCode i (U i))) :
    Can x (fun i => setCode ((I i).interior (U i))) := by
  let e := a.sites.pull Sigma.fst ((Can.refl x).liftV n)
  exact a.order.collect _ ((e.subset
    (S := fun u : VertexCtx n => (I u.1).star u.2) (T := fun u => U u.1)
    a.star (hu.liftV n)).congr (by intro i; simp))

theorem boundary (hu : Can x (fun i => a.sites.subsetCode i (U i))) :
    Can x (fun i => setCode ((I i).boundary (U i))) := by
  let e := a.sites.pull Sigma.fst ((Can.refl x).liftV n)
  have he := e.has (S := fun u : VertexCtx n => (I u.1).star u.2) a.star
  have hm := e.has (S := fun u : VertexCtx n => U u.1) (hu.liftV n)
  have h₁ := e.ex (fun u b => b ∈ (I u.1).star u.2 ∧ b ∈ U u.1) (he.and hm)
  have h₂ := e.ex (fun u b => b ∈ (I u.1).star u.2 ∧ b ∉ U u.1) (he.and hm.neg)
  exact a.order.collect _ ((h₁.and h₂).congr (by intro i; simp [Demand.Split]))

theorem represented {R : ∀ i, (I i).Representatives}
    (hr : Uniform x (fun i => @vertexCode (n i)) (fun i v => a.sites.code i ((R i).site v)))
    (hu : Can x (fun i => a.sites.subsetCode i (U i))) :
    Can x (fun i => setCode ((R i).represented (W i) (U i))) := by
  have hm := a.sites.memberOf (fun u : VertexCtx n => u.1)
    (S := fun u => U u.1) (a := fun u => (R u.1).site u.2) (hu.liftV n) hr
  have hw := (a.candidate.liftV n).memSet (Can.varV x n)
  exact a.order.collect _ ((hw.and hm).congr (by intro i; simp))

theorem allowed (hl : Can x (fun i => pack (a.sites.subsetCode i) (L i)))
    (hb : Can x (fun i => setCode (B i))) :
    Decides x (fun i => (I i).Allowed (W i) (L i) (B i)) := by
  have hd := (Domain.fin a.order).disjoint (S := B) (T := W) hb a.candidate
  let e := a.pull (fun u : Entry L => u.arg) (Can.outer x a.sites.subsetCode L)
  have ht := e.interior (U := fun u : Entry L => u.val) (Can.item x a.sites.subsetCode L)
  exact hd.or (Decides.exists_mem hl (fun i v => B i ⊆ (I i).interior v)
    (e.order.subset (hb.inEntry _ _) ht))

theorem allowedTest (hl : Can x (fun i => pack (a.sites.subsetCode i) (L i))) :
    SetTest x (fun i => (I i).Allowed (W i) (L i)) := by
  intro Y y arg F hx hf
  exact (a.pull arg hx).allowed (L := fun j => L (arg j)) (hx.trans (hl.reindex arg)) hf

end IncidenceAccess
end Planar.Stack
end

-- Planar.MachineWitness
section
/-!
# Producing a bounded certificate for a list of exceptions

A witness is an effective partial decomposition. Every unresolved flap
that meets the candidate is inside one of the listed masks. Merging
deletes a pair of disjoint masks using the two-family elimination
algorithm and returns a fresh bounded decomposition.
-/

namespace Planar.Stack
open Planar.Tree
open scoped Classical

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {W : ∀ i, Finset (Fin (n i))} {B : ∀ i, Finset (Fin (n i))}
    {L T : ∀ i, List (Finset (V i))} {U Z Q : ∀ i, Finset (V i)}

def Witness (x : X → Word) (I : ∀ i, Incidence (G i) (V i))
    (K : X → ℕ) (W : ∀ i, Finset (Fin (n i))) (L : ∀ i, List (Finset (V i))) : Prop :=
  Produces x (fun i => @Fragment.code _ (K i) (G i))
    (fun i c => c.Allows ((I i).Allowed (W i) (L i)))

namespace Witness

theorem pull (h : Witness x I K W L) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Witness y (fun j => I (arg j)) (fun j => K (arg j)) (fun j => W (arg j))
      (fun j => L (arg j)) :=
  Produces.pull h arg hx

theorem branch {test : X → Prop} (ht : Decides x test)
    (yes : Witness (fun i : {j // test j} => x i) (fun i => I i) (fun i => K i)
      (fun i => W i) (fun i => L i))
    (no : Witness (fun i : {j // ¬test j} => x i) (fun i => I i) (fun i => K i)
      (fun i => W i) (fun i => L i)) : Witness x I K W L :=
  Produces.branch ht yes no

theorem mono (h : Witness x I K W L)
    (inc : ∀ i, ∀ U ∈ L i, U = ∅ ∨ ∃ Z ∈ T i, U ⊆ Z) : Witness x I K W T := by
  refine Produces.mono h ?_
  intro i c ok F hf
  rcases ok F hf with hd | ⟨U,hu,hF⟩
  · exact .inl hd
  rcases inc i U hu with rfl | ⟨Z,hz,hs⟩
  · obtain ⟨v,hv⟩ := hf.nonempty
    rw [Incidence.interior_empty] at hF
    exact (Finset.notMem_empty _ (hF hv)).elim
  · exact .inr ⟨Z,hz,hF.trans ((I i).interior_mono hs)⟩

theorem extend (h : Witness x I K W L) (inc : ∀ i, ∀ U ∈ L i, U ∈ T i) :
    Witness x I K W T :=
  h.mono (fun i U hu => .inr ⟨U,inc i U hu,Finset.Subset.refl _⟩)

theorem swap (h : Witness x I K W (fun i => U i :: Z i :: L i)) :
    Witness x I K W (fun i => Z i :: U i :: L i) := by
  apply h.extend
  simp only [List.mem_cons]
  tauto

theorem finish (h : Witness x I K W (fun _ => [])) : Covers x G K W := by
  refine Produces.mono h ?_
  intro i c ok
  exact Fragment.cover_iff.mpr (fun F hf => by simpa [Incidence.Allowed] using ok F hf)

theorem merge (h : Witness x I K W (fun i => U i :: L i))
    (h' : Witness x I K W (fun i => Z i :: T i)) (a : IncidenceAccess x I K W)
    (hl : Can x (fun i => pack (a.sites.subsetCode i) (L i)))
    (ht : Can x (fun i => pack (a.sites.subsetCode i) (T i)))
    (hd : ∀ i, Disjoint (U i) (Z i)) :
    Witness x I K W (fun i => L i ++ T i) := by
  obtain ⟨c,hc,pc⟩ := h
  obtain ⟨b,hb,pb⟩ := h'
  have hu : Can x (fun i => pack (a.sites.subsetCode i) (L i ++ T i)) :=
    (hl.append ht).congr (fun _ => (Pack.append _ _ _).symm)
  refine Fragment.eliminate a.graph a.capacity hc hb (a.allowedTest hu)
    (fun _ _ _ hsub => Incidence.Allowed.hered hsub) ?_
  intro i A ha na B hb' nb
  obtain ⟨X,hx,hA⟩ := (pc i A ha).resolve_left (fun h => na (.inl h))
  obtain ⟨Y,hy,hB⟩ := (pb i B hb').resolve_left (fun h => nb (.inl h))
  rcases List.mem_cons.mp hx with rfl | hx
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact ((I i).apart (hd i)).mono hA hB
    · exact (nb (.inr ⟨Y,List.mem_append.mpr (.inr hy),hB⟩)).elim
  · exact (na (.inr ⟨X,List.mem_append.mpr (.inl hx),hA⟩)).elim

theorem star (hb : Can x (fun i => setCode (B i))) (hk : ∀ i, (B i).card ≤ K i)
    (ok : ∀ i F, Flap (G i) (B i) F → (I i).Allowed (W i) (L i) F) :
    Witness x I K W L :=
  ⟨fun i => Fragment.star (G i) (B i) (hk i),Fragment.start G hk hb,ok⟩

theorem cover (hb : Can x (fun i => setCode (B i))) (hk : ∀ i, (B i).card ≤ K i)
    (cov : ∀ i v, ∃ U ∈ L i, v ∈ U) (fit : ∀ i, ∀ U ∈ L i, (I i).boundary U ⊆ B i) :
    Witness x I K W L := by
  apply star hb hk
  intro i F hf
  obtain ⟨v,hv⟩ := hf.nonempty
  obtain ⟨e,he⟩ := (I i).nonempty v
  obtain ⟨U,hu,heU⟩ := cov i e
  have hd : Disjoint F ((I i).boundary U) :=
    Finset.disjoint_left.mpr fun _ hy hy' => Flap.outside hf hy (fit i _ hu hy')
  exact .inr ⟨U,hu,(I i).interior_of_connected hf.connected hd hv he heU⟩

end Witness
end Planar.Stack
end

-- Planar.MachineClear
section
/-!
# Effective clearing and implication certificates
-/

namespace Planar.Stack
open Planar.Tree

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {W : ∀ i, Finset (Fin (n i))} {B : ∀ i, Finset (Fin (n i))}
    {L T : ∀ i, List (Finset (V i))} {U Z Q : ∀ i, Finset (V i)}
    [∀ i, Fintype (V i)]

def Clear (x : X → Word) (I : ∀ i, Incidence (G i) (V i)) (K : X → ℕ)
    (W : ∀ i, Finset (Fin (n i))) (U : ∀ i, Finset (V i)) :=
  Witness x I K W (fun i => [(U i)ᶜ])

def Arrow (x : X → Word) (I : ∀ i, Incidence (G i) (V i)) (K : X → ℕ)
    (W : ∀ i, Finset (Fin (n i))) (U Z : ∀ i, Finset (V i)) :=
  Witness x I K W (fun i => [(U i)ᶜ,Z i])

namespace Clear

theorem pull (h : Clear x I K W U) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Clear y (fun j => I (arg j)) (fun j => K (arg j)) (fun j => W (arg j))
      (fun j => U (arg j)) :=
  Witness.pull h arg hx

theorem mono (h : Clear x I K W Z) (inc : ∀ i, U i ⊆ Z i) : Clear x I K W U := by
  refine Witness.mono h ?_
  intro i X hx
  obtain rfl := List.mem_singleton.mp hx
  exact .inr ⟨_,List.mem_singleton_self _,compl_le_compl (inc i)⟩

theorem implies (h : Clear x I K W U) (Z : ∀ i, Finset (V i)) : Arrow x I K W U Z :=
  Witness.extend h (fun _ _ he => List.mem_cons.mpr (.inl (List.mem_singleton.mp he)))

theorem remove (h : Clear x I K W U) (c : Witness x I K W (fun i => U i :: L i))
    (a : IncidenceAccess x I K W) (hl : Can x (fun i => pack (a.sites.subsetCode i) (L i))) :
    Witness x I K W L :=
  Witness.merge (L := fun _ => []) h c a (Can.const _ []) hl (fun _ => disjoint_compl_left)

theorem conflict (h : Clear x I K W U) (h' : Clear x I K W Z)
    (a : IncidenceAccess x I K W) (eq : ∀ i, Z i = (U i)ᶜ) : Covers x G K W := by
  have he : Z = fun i => (U i)ᶜ := funext eq
  subst Z
  exact Witness.finish (h'.remove (L := fun _ => []) h a (Can.const _ []))

end Clear

namespace Arrow

theorem pull (h : Arrow x I K W U Z) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Arrow y (fun j => I (arg j)) (fun j => K (arg j)) (fun j => W (arg j))
      (fun j => U (arg j)) (fun j => Z (arg j)) :=
  Witness.pull h arg hx

theorem reverse (h : Arrow x I K W U Z) :
    Arrow x I K W (fun i => (Z i)ᶜ) (fun i => (U i)ᶜ) := by
  apply Witness.extend (Witness.swap h)
  simp

theorem trans (h : Arrow x I K W U Z) (h' : Arrow x I K W Z Q)
    (a : IncidenceAccess x I K W)
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (hq : Can x (fun i => a.sites.subsetCode i (Q i))) : Arrow x I K W U Q :=
  Witness.merge (Witness.swap h) h' a ((a.sites.compl hu).pair (Can.const _ []))
    (hq.pair (Can.const _ [])) (fun _ => disjoint_compl_right)

theorem cleared (h : Arrow x I K W U Z) (hz : Clear x I K W Z)
    (a : IncidenceAccess x I K W)
    (hu : Can x (fun i => a.sites.subsetCode i (U i))) : Clear x I K W U :=
  hz.remove (Witness.swap h) a ((a.sites.compl hu).pair (Can.const _ []))

theorem replace (h : Arrow x I K W U Z) (c : Witness x I K W (fun i => U i :: L i))
    (a : IncidenceAccess x I K W)
    (hz : Can x (fun i => a.sites.subsetCode i (Z i)))
    (hl : Can x (fun i => pack (a.sites.subsetCode i) (L i))) :
    Witness x I K W (fun i => Z i :: L i) :=
  Witness.merge h c a (hz.pair (Can.const _ [])) hl (fun _ => disjoint_compl_left)

theorem refl (a : IncidenceAccess x I K W)
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (hk : ∀ i, ((I i).boundary (U i)).card ≤ K i) : Arrow x I K W U U := by
  refine Witness.cover (a.boundary hu) hk ?_ ?_
  · intro i e
    by_cases h : e ∈ U i
    · exact ⟨U i,by simp,h⟩
    · exact ⟨_,List.mem_cons_self,Finset.mem_compl.mpr h⟩
  · intro i X hx
    simp at hx
    rcases hx with rfl | rfl <;> simp

theorem subset (a : IncidenceAccess x I K W)
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (hk : ∀ i, ((I i).boundary (U i)).card ≤ K i) (hz : ∀ i, U i ⊆ Z i) :
    Arrow x I K W U Z := by
  refine Witness.mono (refl a hu hk) ?_
  intro i X hx
  simp at hx
  rcases hx with rfl | rfl
  · exact .inr ⟨_,List.mem_cons_self,Finset.Subset.refl _⟩
  · exact .inr ⟨Z i,by simp,hz i⟩

end Arrow
end Planar.Stack
end

-- Planar.MachineWitnessStep
section
/-!
# Constructive movement and fork rules
-/

namespace Planar.Stack
open Planar.Tree Planar.Tree.Medial

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {W : ∀ i, Finset (Fin (n i))} {B : ∀ i, Finset (Fin (n i))}
    {L T : ∀ i, List (Finset (V i))} {U Z Q : ∀ i, Finset (V i)}
    [∀ i, Fintype (V i)]

theorem Arrow.backward (a : IncidenceAccess x I K W)
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (hz : Can x (fun i => a.sites.subsetCode i (Z i)))
    (hk : ∀ i, ((I i).boundary (U i) ∪ (I i).boundary (Z i)).card ≤ K i)
    (hg : Clear x I K W (fun i => Z i \ U i)) : Arrow x I K W Z U := by
  refine hg.remove ?_ a ((a.sites.compl hz).pair (hu.pair (Can.const _ [])))
  refine Witness.cover (a.order.union (a.boundary hu) (a.boundary hz)) hk ?_ ?_
  · intro i e
    by_cases h : e ∈ U i
    · exact ⟨U i,by simp,h⟩
    by_cases h' : e ∈ Z i
    · exact ⟨_,List.mem_cons_self,Finset.mem_sdiff.mpr ⟨h',h⟩⟩
    · exact ⟨(Z i)ᶜ,by simp,Finset.mem_compl.mpr h'⟩
  · intro i X hx
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact (I i).boundary_sdiff _ _
    · rw [Incidence.boundary_compl]
      exact Finset.subset_union_right
    · exact Finset.subset_union_left

theorem Clear.fork (h : Clear x I K W U) (h' : Clear x I K W Z)
    (a : IncidenceAccess x I K W) (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (hz : Can x (fun i => a.sites.subsetCode i (Z i)))
    (hq : Can x (fun i => a.sites.subsetCode i (Q i)))
    (hs : ∀ i, Q i ⊆ U i ∪ Z i)
    (hk : ∀ i, ((I i).boundary (U i) ∪ (I i).boundary (Z i) ∪
      (I i).boundary (Q i)).card ≤ K i) : Clear x I K W Q := by
  refine h'.remove ?_ a ((a.sites.compl hq).pair (Can.const _ []))
  refine h.remove ?_ a (hz.pair ((a.sites.compl hq).pair (Can.const _ [])))
  have hb := a.order.union (a.order.union (a.boundary hu) (a.boundary hz)) (a.boundary hq)
  refine Witness.cover hb hk ?_ ?_
  · intro i e
    by_cases he : e ∈ Q i
    · rcases Finset.mem_union.mp (hs i he) with h | h
      · exact ⟨U i,by simp,h⟩
      · exact ⟨Z i,by simp,h⟩
    · exact ⟨(Q i)ᶜ,by simp,Finset.mem_compl.mpr he⟩
  · intro i X hx
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · rw [Incidence.boundary_compl]
      exact Finset.subset_union_right

omit [∀ i, Fintype (V i)] in
theorem IncidenceAccess.boundaryUnion (a : IncidenceAccess x I K W)
    (hl : Can x (fun i => pack (a.sites.subsetCode i) (L i))) :
    Can x (fun i => setCode (joinMasks ((L i).map (I i).boundary))) := by
  let e := a.pull (fun u : Entry L => u.arg) (Can.outer x a.sites.subsetCode L)
  have ho := e.boundary (U := fun u : Entry L => u.val) (Can.item x a.sites.subsetCode L)
  let d := Domain.fin a.order
  have hb := hl.mapList (B := fun i => Finset (Fin (n i))) d.subsetCode
    (fun i => (I i).boundary) ho
  exact d.joinMasks hb

theorem Witness.residual {M : ∀ i, Medial (I i)}
    (a : IncidenceAccess x I K W)
    (hl : Can x (fun i => pack (a.sites.subsetCode i) (L i)))
    (hk : ∀ i, ((L i).map (M i).order).sum ≤ K i) :
    Witness x I K W (fun i => (joinMasks (L i))ᶜ :: L i) := by
  refine Witness.cover (a.boundaryUnion hl)
    (fun i => ((M i).card_boundary_joinMasks (L i)).trans (hk i)) ?_ ?_
  · intro i v
    by_cases h : v ∈ joinMasks (L i)
    · obtain ⟨X,hx,hv⟩ := mem_joinMasks.mp h
      exact ⟨X,List.mem_cons_of_mem _ hx,hv⟩
    · exact ⟨_,List.mem_cons_self,Finset.mem_compl.mpr h⟩
  · intro i X hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [Incidence.boundary_compl]
      exact boundary_joinMasks _ _
    · exact fun _ hv => mem_joinMasks.mpr ⟨_,List.mem_map_of_mem hx,hv⟩

end Planar.Stack
end

-- Planar.MachineWitnessList
section
/-!
# Replacing all exceptions by one target mask
-/

namespace Planar.Stack
open Planar.Tree

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {W : ∀ i, Finset (Fin (n i))} {B : ∀ i, Finset (Fin (n i))}
    {L T : ∀ i, List (Finset (V i))} {U Z Q : ∀ i, Finset (V i)}

theorem Fragment.space (G : ∀ i, SimpleGraph (Fin (n i))) (K : X → ℕ)
    (hn : Can x (fun i => unary (n i))) :
    ∃ q : Bound, ∀ i (a : Fragment (G i) (K i)), a.code.length ≤ q (x i).length := by
  obtain ⟨p,hp⟩ := hn.unary_bound
  exact ⟨limit.comp p,fun i a => a.code_le.trans
    ((limit.mono (hp i)).trans_eq (Bound.eval_comp limit p _).symm)⟩

variable [∀ i, Fintype (V i)]

theorem Witness.collapse (h : Witness x I K W L)
    (a : IncidenceAccess x I K W)
    (hl : Can x (fun i => pack (a.sites.subsetCode i) (L i)))
    (hz : Can x (fun i => a.sites.subsetCode i (Z i)))
    (replace : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (U : ∀ j, Finset (V (arg j))),
      Can y (fun j => x (arg j)) → Can y (fun j => a.sites.subsetCode (arg j) (U j)) →
      (∀ j, U j ∈ L (arg j)) →
      Arrow y (fun j => I (arg j)) (fun j => K (arg j)) (fun j => W (arg j))
        U (fun j => Z (arg j))) :
    Witness x I K W (fun i => [Z i]) := by
  let inv := fun i (r : List (Finset (V i))) (c : Fragment (G i) (K i)) =>
    c.Allows ((I i).Allowed (W i) (r ++ [Z i]))
  have init : Witness x I K W (fun i => L i ++ [Z i]) :=
    h.extend (fun _ _ hm => List.mem_append.mpr (.inl hm))
  refine Produces.consume inv hl init (Fragment.space G K a.order) ?_
  intro Y y arg u r b hx hu hr hb sub valid
  let e := a.pull arg hx
  have he := replace arg u hx hu (fun j => (sub j).subset List.mem_cons_self)
  have hc : Witness y (fun j => I (arg j)) (fun j => K (arg j)) (fun j => W (arg j))
      (fun j => u j :: (r j ++ [Z (arg j)])) := ⟨b,hb,valid⟩
  have hZ := hx.trans (hz.reindex arg)
  have hT : Can y (fun j => pack (e.sites.subsetCode j) (r j ++ [Z (arg j)])) :=
    (hr.append (hZ.pair (Can.const _ []))).congr (fun j =>
      (Pack.append (e.sites.subsetCode j) (r j) [Z (arg j)]).symm)
  have h' := he.replace hc e hZ hT
  exact Witness.extend (T := fun j => r j ++ [Z (arg j)]) h' (by
    intro j v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp
    · exact hv)

end Planar.Stack
end

-- Planar.MachinePassage
section
/-!
# Backward implications along an explicit sweep

The invariant is an implication from the current site set back to the
initial one. At each increasing step the movement clearance is combined
with a boundary star. Only one partial decomposition is carried between
successive steps.
-/

namespace Planar.Stack
open Planar.Tree

namespace Passage
variable {A B : Type}

def first (Z : Finset A) : List (Sweep.Step A) → Finset A
  | [] => Z
  | e :: _ => e.1

def Linked (Z : Finset A) : List (Sweep.Step A) → Prop
  | [] => True
  | e :: l => e.2 = first Z l ∧ Linked Z l

theorem linked [DecidableEq A] {M : Sweep.Model A B} {U Z : Finset A}
    {l : List (Sweep.Step A)} (h : M.Passage U Z l) : first Z l = U ∧ Linked Z l := by
  induction h with
  | nil => exact ⟨rfl,True.intro⟩
  | cons _ _ _ ih => exact ⟨rfl,ih.1.symm,ih.2⟩

end Passage

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {W : ∀ i, Finset (Fin (n i))} {B : ∀ i, Finset (Fin (n i))}
    {L T : ∀ i, List (Finset (V i))} {U Z Q : ∀ i, Finset (V i)}
    [∀ i, Fintype (V i)]

noncomputable def Domain.stepCode (d : Domain x V) (i : X) :=
  prodCode (d.subsetCode i) (d.subsetCode i)

theorem Arrow.passage {p : ∀ i, List (Sweep.Step (V i))}
    (a : IncidenceAccess x I K W)
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (hp : Can x (fun i => pack (a.sites.stepCode i) (p i)))
    (base : ∀ i, ((I i).boundary (U i)).card ≤ K i)
    (path : ∀ i, Passage.first (Z i) (p i) = U i ∧ Passage.Linked (Z i) (p i))
    (afford : ∀ i, ∀ e ∈ p i, ((I i).boundary e.1 ∪ (I i).boundary e.2).card ≤ K i)
    (clear : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (e : ∀ j, Sweep.Step (V (arg j))),
      Can y (fun j => x (arg j)) →
      Can y (fun j => a.sites.subsetCode (arg j) (e j).1) →
      Can y (fun j => a.sites.subsetCode (arg j) (e j).2) →
      (∀ j, e j ∈ p (arg j)) →
      Clear y (fun j => I (arg j)) (fun j => K (arg j)) (fun j => W (arg j))
        (fun j => (e j).2 \ (e j).1)) :
    Arrow x I K W Z U := by
  let inv := fun i (r : List (Sweep.Step (V i))) (c : Fragment (G i) (K i)) =>
    Passage.Linked (Z i) r ∧
      c.Allows ((I i).Allowed (W i) [(Passage.first (Z i) r)ᶜ,U i])
  have init : Produces x (fun i => @Fragment.code _ (K i) (G i))
      (fun i => inv i (p i)) := by
    obtain ⟨b,hb,ok⟩ := Arrow.refl a hu base
    refine ⟨b,hb,?_⟩
    intro i
    refine ⟨(path i).2,?_⟩
    rw [(path i).1]
    exact ok i
  have final : Produces x (fun i => @Fragment.code _ (K i) (G i)) (fun i => inv i []) := by
    refine Produces.consume inv hp init (Fragment.space G K a.order) ?_
    intro Y y arg e r b hx he _ hb sub valid
    unfold Domain.stepCode prodCode at he
    let d := a.pull arg hx
    have mem (j : Y) := (sub j).subset List.mem_cons_self
    have hg := clear arg e hx he.fst he.snd mem
    have h₁ := Arrow.backward d (U := fun j => (e j).1) (Z := fun j => (e j).2)
      he.fst he.snd (fun j => afford _ _ (mem j)) hg
    have h₂ : Arrow y (fun j => I (arg j)) (fun j => K (arg j)) (fun j => W (arg j))
        (fun j => (e j).1) (fun j => U (arg j)) :=
      ⟨b,hb,fun j => (valid j).2⟩
    obtain ⟨c,hc,ok⟩ := h₁.trans h₂ d he.snd (hx.trans (hu.reindex arg))
    refine ⟨c,hc,fun j => ⟨(valid j).1.2,?_⟩⟩
    rw [← (valid j).1.1]
    exact ok j
  exact final.mono (fun _ _ h => h.2)

end Planar.Stack
end

-- Planar.MachineEasy
section
/-!
# Small sides of a candidate and the imbalance rule
-/

namespace Planar.Stack.IncidenceAccess
open Planar.Tree
open scoped Classical

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {W : ∀ i, Finset (Fin (n i))} {B : ∀ i, Finset (Fin (n i))}
    {L T : ∀ i, List (Finset (V i))} {U Z Q : ∀ i, Finset (V i)}
    [∀ i, Fintype (V i)] {M : ∀ i, Medial (I i)}
    {R : ∀ i, (I i).Representatives} (a : IncidenceAccess x I K W)

omit [∀ i, Fintype (V i)] in
theorem side (hu : Can x (fun i => a.sites.subsetCode i (U i))) :
    Can x (fun i => setCode ((I i).side (W i) (U i))) :=
  a.order.union (a.order.inter a.candidate (a.interior hu)) (a.boundary hu)

theorem clearSide (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (hk : ∀ i, ((I i).side (W i) (U i)).card ≤ K i) :
    Clear x I K W U := by
  apply Witness.star (a.side hu) hk
  intro i F hf
  by_cases hd : Disjoint F (W i)
  · exact .inl hd
  obtain ⟨v,hv,hw⟩ := Finset.not_disjoint_iff.mp hd
  have hb : Disjoint F ((I i).boundary (U i)ᶜ) := by
    rw [Incidence.boundary_compl]
    exact Finset.disjoint_left.mpr fun _ hy hy' =>
      Flap.outside hf hy (Finset.mem_union_right _ hy')
  have hn : ¬(I i).star v ⊆ U i := fun h =>
    Flap.outside hf hv (Finset.mem_union_left _
      (Finset.mem_inter.mpr ⟨hw,(I i).mem_interior.mpr h⟩))
  obtain ⟨e,he,he'⟩ := Finset.not_subset.mp hn
  exact .inr ⟨_,List.mem_singleton_self _,(I i).interior_of_connected hf.connected hb hv he
    (Finset.mem_compl.mpr he')⟩

theorem easy (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (hk : ∀ i, ((I i).boundary (U i)).card + (R i).mass (W i) (U i) ≤ K i) :
    Clear x I K W U :=
  a.clearSide hu (fun i => ((R i).side_card_le _ _).trans (hk i))

theorem unbalanced {lim : X → ℕ} (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (hw : ∀ i, (W i).card ≤ K i + 1)
    (hv : ∀ i, (R i).Violation (M i).order (lim i) (W i) (U i)) : Covers x G K W := by
  have hl (i : X) := (hv i).sizes (M i).boundary_le
  have h₁ : Covers x G K (fun i => (I i).side (W i) (U i)) :=
    Covers.star (fun i => by have := (hl i).1; have := hw i; omega) (a.side hu)
  have h₂ : Covers x G K (fun i => (I i).side (W i) (U i)ᶜ) :=
    Covers.star (fun i => by have := (hl i).2.1; have := hw i; omega) (a.side (a.sites.compl hu))
  refine Covers.split a.graph a.capacity a.candidate
    (S := fun i => (I i).support (U i)) (T := fun i => (I i).support (U i)ᶜ)
    (fun i => (I i).separation (U i)) ?_ ?_
  · simpa only [Incidence.side_eq_projected] using h₁
  · simpa only [Incidence.side_eq_projected,compl_compl] using h₂

end Planar.Stack.IncidenceAccess
end

-- Planar.MachineOneSide
section
/-!
# Minimization of an ordinary cut plus one-sided point charges

A point charge is paid when its site is selected. Equal sites are not
identified in the list, so multiplicities contribute correctly.
-/

namespace Planar.Stack.Cut.Hyper
variable {A : Type}

def pointBill (v : A) : Bill A := ⟨{v},false,true⟩

def points (l : List A) (t : ℕ) : List (Bill A) :=
  l.flatMap fun v => List.replicate t (pointBill v)

theorem fee_point [DecidableEq A] (S : Finset A) (v : A) :
    Bill.fee S (pointBill v) = if v ∈ S then 1 else 0 := by
  by_cases h : v ∈ S <;> simp [Bill.fee,pointBill,Bill.Hit,Bill.Miss,bit,h]

theorem total_points [DecidableEq A] (l : List A) (t : ℕ) (S : Finset A) :
    total (points l t) S = (t : ℤ) * (l.filter (fun v => decide (v ∈ S))).length := by
  induction l with
  | nil => simp [points,total]
  | cons v l ih =>
    change total (List.replicate t (pointBill v) ++ points l t) S = _
    rw [total_append,total_replicate,fee_point,ih]
    by_cases h : v ∈ S <;> simp [h,mul_add,add_comm]

variable {X : Type} {x : X → Word} {V : X → Type} (d : Domain x V)
    [∀ i, DecidableEq (V i)] {es : ∀ i, Demand.Edges (V i)}
    {t : X → ℕ} {l : ∀ i, List (V i)} {L : ∀ i, Finset (V i)}
    {ord mass : ∀ i, Finset (V i) → ℕ}

omit [∀ i, DecidableEq (V i)] in
theorem pointList (hl : Can x (fun i => pack (d.code i) (l i)))
    (ht : Can x (fun i => unary (t i))) :
    Can x (fun i => pack (billCode d i) (points (l i) (t i))) := by
  let e := d.pull (fun u : Entry l => u.arg) (Can.outer x d.code l)
  have hc := e.singleton (a := fun u : Entry l => u.val) (Can.item x d.code l)
  apply hl.flatMapList (B := fun i => Bill (V i)) (billCode d)
    (fun i v => List.replicate (t i) (pointBill v))
  exact (ht.inEntry d.code l).replicate (f := fun u : Entry l => billCode d u.arg)
    (a := fun u : Entry l => pointBill u.val) ((hc.cons true).cons false)

theorem startMinimum [∀ i, Fintype (V i)]
    (he : Can x (fun i => pack (edgeCode d i) (es i)))
    (real : ∀ i S, Sweep.cutSize (es i) S = 2 * (ord i S : ℤ))
    (hl : Can x (fun i => pack (d.code i) (l i)))
    (hm : ∀ i S, ((l i).filter (fun v => decide (v ∈ S))).length = mass i S)
    (hx : Can x (fun i => d.subsetCode i (L i))) :
    ∃ S : ∀ i, Finset (V i), Can x (fun i => d.subsetCode i (S i)) ∧
      Can x (fun i => unary (5 * ord i (S i) + 4 * mass i (S i))) ∧
      ∀ i, L i ⊆ S i ∧ ∀ T, L i ⊆ T →
        5 * ord i (S i) + 4 * mass i (S i) ≤ 5 * ord i T + 4 * mass i T := by
  let b := fun i => expand (Sweep.ordinary (es i) 5) ++ points (l i) 8
  have ha := expanded d (ordinary d he (t := fun _ => 5) (Can.const x (unary 5)))
  have hp := pointList d hl (t := fun _ => 8) (Can.const x (unary 8))
  have hb : Can x (fun i => pack (billCode d i) (b i)) :=
    (ha.append hp).congr (fun _ => (Pack.append _ _ _).symm)
  have ht (i : X) (T : Finset (V i)) :
      total (b i) T = 2 * (5 * (ord i T : ℤ) + 4 * (mass i T : ℤ)) := by
    unfold b
    rw [total_append,total_expand,Sweep.ordinary_mul,total_points,hm]
    have h := real i T
    unfold Sweep.cutSize at h
    rw [h]
    norm_num
    omega
  obtain ⟨S,hs,ok⟩ := minimize d hx d.univSet (R := fun _ _ _ => False) (d.product d).empty hb
  refine ⟨S,hs,(evaluate d hb hs).div2.congr ?_,?_⟩
  · intro i
    rw [ht,Nat.div2_val]
    congr 1
    omega
  · intro i
    have h := ok i ⟨L i,interval.mpr ⟨Finset.Subset.refl _,Finset.subset_univ _⟩⟩
    refine ⟨h.1.1,fun T hT => ?_⟩
    have ho := h.2 T (interval.mpr ⟨hT,Finset.subset_univ _⟩)
    rw [ht,ht] at ho
    omega

end Planar.Stack.Cut.Hyper
end

-- Planar.TreeTestRules
section
/-!
# A concrete scan for the marking rules

The only optimization queries used here are one-sided initialization
and constrained minimum cuts. The fork test remains an input with the
two implications of the fork-certificate lemma. The cover test needs
no additional geometric oracle.
-/

open SimpleGraph

namespace Planar.Tree.Medial

namespace CoverTest

variable {α N : Type*} [DecidableEq α] [DecidableEq N]

def available (names : List N) (bar : N → N) (S : Finset N) (n : N) : List N :=
  bar n :: names.filter (fun m => decide (m ∈ S))

omit [DecidableEq α] in
lemma mem_available {names : List N} (hn : ∀ m, m ∈ names)
    {bar : N → N} {S : Finset N} {m n : N} :
    m ∈ available names bar S n ↔ m ∈ S ∨ m = bar n := by
  simp [available, hn, or_comm]

omit [DecidableEq α] in
lemma length_available (names : List N) (bar : N → N) (S : Finset N) (n : N) :
    (available names bar S n).length ≤ names.length + 1 := by
  rw [available, List.length_cons]
  exact Nat.succ_le_succ (List.length_filter_le _ _)

/-- Test every possible source. One group of zero pins chooses one
upper mask, possibly the extra upper mask of the complemented target. -/
def scan (cost : Finset α → Finset α → ℕ) (u : ℕ) (names : List N)
    (bar : N → N) (upper : N → Finset α) (zero : N → List (Finset α))
    (S : Finset N) (n : N) : Bool :=
  let li := available names bar S n
  let us := li.map upper
  li.any fun m => solve cost u us (zero m).length (zero m) u

/-- An empty feasible pin list is intentional. In particular an all-zero
choice on the complement can certify an assignment without extra masks. -/
def trial (cost : Finset α → Finset α → ℕ) (K : ℕ) (names : List N)
    (bar : N → N) (upper : N → Finset α) (zero : N → List (Finset α))
    (start : N → ℕ) (fork : Finset N → N → Bool) (S : Finset N) (n : N) : Bool :=
  decide (start n < 4 * (K + 1)) ||
    scan cost (lowLimit K) names bar upper zero S n || fork S n

end CoverTest

namespace Names

variable {V α N : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {R : I.Representatives} {W : Finset V}
    {A : M.Names R K W N} {P : A.Pins} {S : Finset N} {m n : N}
    {cost : Finset α → Finset α → ℕ} {names : List N}
    {start : N → ℕ} {fork : Finset N → N → Bool}

/-- The initialized price is obtained by minimizing over supersets of
the prescribed one pins. -/
structure Starts (A : M.Names R K W N) (start : N → ℕ) : Prop where
  bound : ∀ n Z, A.lower n ⊆ Z → start n ≤ 5 * M.order Z + 4 * R.mass W Z
  witness : ∀ n, ∃ Z, A.lower n ⊆ Z ∧ 5 * M.order Z + 4 * R.mass W Z ≤ start n

lemma Starts.iff (h : A.Starts start) : start n < 4 * (K + 1) ↔ A.Initial n := by
  constructor
  · intro hn
    obtain ⟨Z, hz, hs⟩ := h.witness n
    exact ⟨Z, hz, hs.trans_lt hn⟩
  · rintro ⟨Z, hz, hs⟩
    exact (h.bound n Z hz).trans_lt hs

structure ForkTest (A : M.Names R K W N) (fork : Finset N → N → Bool) : Prop where
  witness : ∀ S n, fork S n = true → A.ForkRule S n
  complete : ∀ S n X Y, A.Direct S X → A.Direct S Y → M.Triangle K X Y →
    A.lower n ⊆ X ∪ Y → fork S n = true

variable [DecidableEq N]

lemma admissible_iff (A : M.Names R K W N) (hn : ∀ m, m ∈ names) (X : Finset α) :
    A.Admissible S n X ↔
      ∃ U ∈ (CoverTest.available names A.bar S n).map A.upper, X ⊆ U := by
  constructor
  · rintro ⟨m, hm, hs⟩
    exact ⟨_, List.mem_map_of_mem ((CoverTest.mem_available hn).mpr hm), hs⟩
  · rintro ⟨U, hu, hs⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
    exact ⟨m, (CoverTest.mem_available hn).mp hm, hs⟩

lemma Pins.scan_iff (P : A.Pins) (hn : ∀ m, m ∈ names)
    (hc : CoverTest.Cuts M.order (lowLimit K) cost) :
    CoverTest.scan cost (lowLimit K) names A.bar A.upper P.zero S n = true ↔ P.Assigned S n := by
  simp only [CoverTest.scan, List.any_eq_true, CoverTest.mem_available hn,
    CoverTest.solve_iff hc le_rfl le_rfl, CoverTest.Feasible,
    ← admissible_iff A hn, Pins.Assigned]
  constructor
  · rintro ⟨m, hm, L, ha, ho, hb⟩
    exact ⟨m, L, hm, ha, ho, hb⟩
  · rintro ⟨m, L, hm, ha, ho, hb⟩
    exact ⟨m, hm, L, ha, ho, hb⟩

/-- Assembly of the hypotheses used by the bounded saturation loop. -/
theorem tests_of_minima (P : A.Pins) (hn : ∀ m, m ∈ names)
    (hc : CoverTest.Cuts M.order (lowLimit K) cost) (hi : A.Starts start)
    (hf : A.ForkTest fork) :
    Tests P (CoverTest.trial cost K names A.bar A.upper P.zero start fork) := by
  have he (S : Finset N) (n : N) :
      CoverTest.trial cost K names A.bar A.upper P.zero start fork S n = true ↔
        (A.Initial n ∨ P.Assigned S n) ∨ fork S n = true := by
    simp only [CoverTest.trial, Bool.or_eq_true, decide_eq_true_eq, hi.iff, P.scan_iff hn hc]
  refine ⟨?_, fun S n h => (he S n).mpr (.inl (.inl h)),
    fun S n h => (he S n).mpr (.inl (.inr h)), ?_⟩
  · intro S n h
    rcases (he S n).mp h with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h.cover)
    · exact .inr (.inr (hf.witness S n h))
  · intro S n X Y hx hy ht hs
    exact (he S n).mpr (.inr (hf.complete S n X Y hx hy ht hs))

end Names
end Planar.Tree.Medial
end

-- Planar.MachineStartPrice
section
/-!
# Initialization of named masks

Costs and chosen witness masks are both returned. The list of
representatives is indexed by the candidate vertices, so a shared site
is charged once per represented vertex.
-/

namespace Planar.Stack
open Planar.Tree

namespace StartPrice
section Single
variable {m : ℕ} {A : Type} [DecidableEq A] {H : SimpleGraph (Fin m)}
    {J : Incidence H A}

theorem mass (R : J.Representatives) (W : Finset (Fin m)) (S : Finset A) :
    (((vertexRows W).map R.site).filter (fun v => decide (v ∈ S))).length = R.mass W S := by
  rw [List.filter_map,List.length_map]
  have hn : (vertexRows W).Nodup := (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  unfold Incidence.Representatives.mass
  congr 1
  ext a
  simp

end Single

variable {X : Type} {x : X → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))} {es : ∀ i, Demand.Edges (V i)}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)}
    (d : Domain x V) (e : Domain x N)

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem representatives (hw : Can x (fun i => setCode (W i)))
    (hr : Uniform x (fun i => @vertexCode (n i)) (fun i a => d.code i ((R i).site a))) :
    Can x (fun i => pack (d.code i) ((vertexRows (W i)).map (R i).site)) := by
  let l := fun i => vertexRows (W i)
  let f := fun i => @vertexCode (n i)
  change Can x (fun i => pack (f i) (l i)) at hw
  exact hw.mapList d.code (fun i => (R i).site)
    (hr.call (fun u : Entry l => u.arg) (fun u => u.val) (Can.outer x f l) (Can.item x f l))

theorem compute (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (real : ∀ i, (M i).Realizes (es i))
    (hw : Can x (fun i => setCode (W i)))
    (hr : Uniform x (fun i => @vertexCode (n i)) (fun i a => d.code i ((R i).site a)))
    (hl : Uniform x e.code (fun i a => d.subsetCode i ((A i).lower a))) :
    ∃ (f : ∀ i, N i → Finset (V i)) (start : ∀ i, N i → ℕ),
      Uniform x e.code (fun i a => d.subsetCode i (f i a)) ∧
      Uniform x e.code (fun i a => unary (start i a)) ∧
      ∀ i, (A i).Starts (start i) ∧ ∀ a,
        (A i).lower a ⊆ f i a ∧
        5 * (M i).order (f i a) + 4 * (R i).mass (W i) (f i a) ≤ start i a := by
  let l := fun i => (vertexRows (W i)).map (R i).site
  obtain ⟨S,hs,hc,ok⟩ := Cut.Hyper.startMinimum (d.pull Sigma.fst e.outer)
    (es := fun u => es u.1) (ord := fun u => (M u.1).order)
    (mass := fun u => (R u.1).mass (W u.1)) (l := fun u => l u.1)
    (L := fun u => (A u.1).lower u.2) (e.lift he) (fun u => (real u.1).size)
    (e.lift (representatives d hw hr)) (fun u => mass (R u.1) (W u.1)) hl
  let f := fun i a => S ⟨i,a⟩
  let start := fun i a => 5 * (M i).order (f i a) + 4 * (R i).mass (W i) (f i a)
  exact ⟨f,start,hs,hc,fun i => ⟨⟨fun a => (ok ⟨i,a⟩).2,
    fun a => ⟨_,(ok ⟨i,a⟩).1,le_rfl⟩⟩,fun a => ⟨(ok ⟨i,a⟩).1,le_rfl⟩⟩⟩

end StartPrice
end Planar.Stack
end

-- Planar.MachineEasyCover
section
/-!
# Recovering an easy cover for a moving group

The permission proof may only give existence of a containing mask.
Another ordinary cut with a one-sided charge per representative finds a
containing mask cheap enough for the easy certificate.
-/

namespace Planar.Stack
open Planar.Tree

namespace Cut.Hyper
variable {X : Type} {x : X → Word} {V : X → Type} (d : Domain x V)
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {es : ∀ i, Demand.Edges (V i)} {l : ∀ i, List (V i)} {L : ∀ i, Finset (V i)}
    {ord mass : ∀ i, Finset (V i) → ℕ}

theorem easyMinimum
    (he : Can x (fun i => pack (edgeCode d i) (es i)))
    (real : ∀ i S, Sweep.cutSize (es i) S = 2 * (ord i S : ℤ))
    (hl : Can x (fun i => pack (d.code i) (l i)))
    (hm : ∀ i S, ((l i).filter (fun v => decide (v ∈ S))).length = mass i S)
    (hx : Can x (fun i => d.subsetCode i (L i))) :
    ∃ S : ∀ i, Finset (V i), Can x (fun i => d.subsetCode i (S i)) ∧
      ∀ i, L i ⊆ S i ∧ ∀ T, L i ⊆ T →
        ord i (S i) + mass i (S i) ≤ ord i T + mass i T := by
  let b := fun i => expand (Sweep.ordinary (es i) 1) ++ points (l i) 2
  have ha := expanded d (ordinary d he (t := fun _ => 1) (Can.const x (unary 1)))
  have hp := pointList d hl (t := fun _ => 2) (Can.const x (unary 2))
  have hb : Can x (fun i => pack (billCode d i) (b i)) :=
    (ha.append hp).congr (fun _ => (Pack.append _ _ _).symm)
  have ht (i : X) (T : Finset (V i)) :
      total (b i) T = 2 * ((ord i T : ℤ) + (mass i T : ℤ)) := by
    unfold b
    rw [total_append,total_expand,total_points,hm]
    have h := real i T
    unfold Sweep.cutSize at h
    rw [h]
    norm_num
    omega
  obtain ⟨S,hs,ok⟩ := minimize d hx d.univSet (R := fun _ _ _ => False) (d.product d).empty hb
  refine ⟨S,hs,fun i => ?_⟩
  have h := ok i ⟨L i,interval.mpr ⟨Finset.Subset.refl _,Finset.subset_univ _⟩⟩
  refine ⟨h.1.1,fun T hT => ?_⟩
  have ho := h.2 T (interval.mpr ⟨hT,Finset.subset_univ _⟩)
  rw [ht,ht] at ho
  omega

end Cut.Hyper

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {W : ∀ i, Finset (Fin (n i))} {B : ∀ i, Finset (Fin (n i))}
    {L T : ∀ i, List (Finset (V i))} {U Z Q : ∀ i, Finset (V i)}
    [∀ i, Fintype (V i)] {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {es : ∀ i, Demand.Edges (V i)}

theorem IncidenceAccess.easyCover (a : IncidenceAccess x I K W)
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode a.sites i) (es i)))
    (real : ∀ i, (M i).Realizes (es i))
    (hr : Uniform x (fun i => @vertexCode (n i)) (fun i v => a.sites.code i ((R i).site v)))
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (ok : ∀ i, ∃ D, U i ⊆ D ∧ (M i).order D + (R i).mass (W i) D ≤ K i) :
    Clear x I K W U := by
  obtain ⟨S,hs,valid⟩ := Cut.Hyper.easyMinimum a.sites he (ord := fun i => (M i).order)
    (mass := fun i => (R i).mass (W i)) (fun i => (real i).size)
    (StartPrice.representatives a.sites a.candidate hr)
    (fun i => StartPrice.mass (R i) (W i)) hu
  refine Clear.mono (a.easy (R := R) hs ?_) (fun i => (valid i).1)
  intro i
  obtain ⟨D,hd,hk⟩ := ok i
  exact (Nat.add_le_add_right ((M i).boundary_le (S i)) _).trans (((valid i).2 D hd).trans hk)

end Planar.Stack
end

-- Planar.MachineMedial
section
/-!
# Effective medial data for certificate propagation
-/

namespace Planar.Stack
open Planar.Tree

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {W : ∀ i, Finset (Fin (n i))} {B : ∀ i, Finset (Fin (n i))}
    {L T : ∀ i, List (Finset (V i))} {U Z Q : ∀ i, Finset (V i)}
    [∀ i, Fintype (V i)] {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}

structure MedialAccess (x : X → Word) (M : ∀ i, Medial (I i))
    (R : ∀ i, (I i).Representatives) (K : X → ℕ) (W : ∀ i, Finset (Fin (n i))) where
  inc : IncidenceAccess x I K W
  edges : ∀ i, Demand.Edges (V i)
  listed : Can x (fun i => pack (Cut.Hyper.edgeCode inc.sites i) (edges i))
  real : ∀ i, (M i).Realizes (edges i)
  representatives : Uniform x (fun i => @vertexCode (n i))
    (fun i v => inc.sites.code i ((R i).site v))

namespace MedialAccess
variable (a : MedialAccess x M R K W)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    MedialAccess y (fun j => M (arg j)) (fun j => R (arg j))
      (fun j => K (arg j)) (fun j => W (arg j)) where
  inc := a.inc.pull arg hx
  edges := fun j => a.edges (arg j)
  listed := hx.trans (a.listed.reindex arg)
  real := fun j => a.real (arg j)
  representatives := a.representatives.pull arg hx

theorem order (hu : Can x (fun i => a.inc.sites.subsetCode i (U i))) :
    Can x (fun i => unary ((M i).order (U i))) :=
  Cut.Hyper.order a.inc.sites a.listed (fun i => (a.real i).size) hu

theorem low (hu : Can x (fun i => a.inc.sites.subsetCode i (U i))) :
    Decides x (fun i => (M i).Low (K i) (U i)) :=
  (a.order hu).testLe a.inc.capacity.low

theorem mass (hu : Can x (fun i => a.inc.sites.subsetCode i (U i))) :
    Can x (fun i => unary ((R i).mass (W i) (U i))) :=
  (a.inc.represented (R := R) a.representatives hu).card

theorem clearContaining (hu : Can x (fun i => a.inc.sites.subsetCode i (U i)))
    (ok : ∀ i, ∃ D, U i ⊆ D ∧ (M i).order D + (R i).mass (W i) D ≤ K i) :
    Clear x I K W U :=
  a.inc.easyCover a.listed a.real a.representatives hu ok

theorem minimum (hu : Can x (fun i => a.inc.sites.subsetCode i (U i)))
    (hz : Can x (fun i => a.inc.sites.subsetCode i (Z i))) (ok : ∀ i, U i ⊆ Z i) :
    ∃ B : ∀ i, Finset (V i), Can x (fun i => a.inc.sites.subsetCode i (B i)) ∧
      ∀ i, U i ⊆ B i ∧ B i ⊆ Z i ∧ ∀ T, U i ⊆ T → T ⊆ Z i → (M i).order (B i) ≤ (M i).order T := by
  have hd := Cut.Hyper.ordinary a.inc.sites a.listed (t := fun _ => 1) (Can.const _ (unary 1))
  obtain ⟨B,hb,valid⟩ := Cut.Hyper.rawMinimum a.inc.sites hu hz hd
  refine ⟨B,hb,fun i => ⟨(valid i (ok i)).lower,(valid i (ok i)).upper,?_⟩⟩
  intro T hl hr
  have h := (valid i (ok i)).le hl hr
  change Sweep.cutSize (a.edges i) (B i) ≤ Sweep.cutSize (a.edges i) T at h
  rw [(a.real i).size,(a.real i).size] at h
  omega

end MedialAccess
end Planar.Stack
end

-- Planar.MachinePacket
section
/-!
# An interface for effective packet passages

The passage routine only returns the sequence of increasing steps.
Permission to move an easy group is sufficient. The machine separately
recovers a cheap superset and the corresponding clearing certificate.
-/

namespace Planar.Stack
open Planar.Tree Planar.Tree.Medial

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {W : ∀ i, Finset (Fin (n i))} {B : ∀ i, Finset (Fin (n i))}
    {L T : ∀ i, List (Finset (V i))} {U Z Q : ∀ i, Finset (V i)}
    [∀ i, Fintype (V i)] {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {F : ∀ i, Finset (V i)} {a : MedialAccess x M R K W}

def PacketSteps (a : MedialAccess x M R K W) (F : ∀ i, Finset (V i)) : Prop :=
  ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (P U : ∀ j, Finset (V (arg j))),
    Can y (fun j => x (arg j)) →
    Can y (fun j => a.inc.sites.subsetCode (arg j) (P j)) →
    Can y (fun j => a.inc.sites.subsetCode (arg j) (U j)) →
    (∀ j, (M (arg j)).Low (K (arg j)) (P j)) →
    (∀ j, (M (arg j)).Low (K (arg j)) (P j ∪ U j)) →
    (∀ j, U j \ P j ⊆ F (arg j)) →
    (∀ j Z, AgreesOff (F (arg j)) (U j) Z →
      (M (arg j)).order (U j) ≤ (M (arg j)).order Z) →
    Produces y (fun j => pack (a.inc.sites.stepCode (arg j))) (fun j p =>
      let i := arg j
      let m := (M i).progressModel (K i)
        (fun D => (M i).Low (K i) D ∧ (M i).order D + (R i).mass (W i) D ≤ K i)
        (F i ∩ U j)
      m.Passage (P j) (P j ∪ U j) p ∧ m.Under id p)

namespace PacketSteps

theorem pull (h : PacketSteps a F) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    PacketSteps (a.pull arg hx) (fun j => F (arg j)) := by
  intro Z z f P U hy
  exact h (arg ∘ f) P U (hy.trans (hx.reindex f))

theorem back (h : PacketSteps a F)
    (hu : Can x (fun i => a.inc.sites.subsetCode i (U i)))
    (hz : Can x (fun i => a.inc.sites.subsetCode i (Z i)))
    (low : ∀ i, (M i).Low (K i) (U i))
    (ok : ∀ i, (M i).Low (K i) (U i ∪ Z i))
    (sub : ∀ i, Z i \ U i ⊆ F i)
    (optimal : ∀ i Q, AgreesOff (F i) (Z i) Q → (M i).order (Z i) ≤ (M i).order Q) :
    Arrow x I K W (fun i => U i ∪ Z i) U := by
  obtain ⟨p,hp,valid⟩ := h id U Z (Can.refl x) hu hz low ok sub optimal
  refine Arrow.passage a.inc hu hp (fun i => (low i).boundary)
    (fun i => Passage.linked (valid i).1) (fun i e he => ((valid i).2 e he).1) ?_
  intro Y y arg e hx h₁ h₂ mem
  let b := a.pull arg hx
  refine b.clearContaining (b.inc.sites.diff (S := fun j => (e j).2) (T := fun j => (e j).1)
    h₂ h₁) ?_
  intro j
  obtain ⟨D,hd,_,_,hD⟩ := ((valid (arg j)).1.mem (mem j)).2.2.2
  exact ⟨D,hd,hD⟩

end PacketSteps
end Planar.Stack
end

-- Planar.MachinePacketCompare
section
/-!
# Comparing two low masks across a free region

An ordinary interval cut supplies the minimum extension of the fixed
bits. Two one-sided packet passages compare the endpoints with that
minimum. A submodularity test decides which of intersection and union
can be used for a one-way comparison.
-/

namespace Planar.Stack
open Planar.Tree Planar.Tree.Medial

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V : X → Type}
    [∀ i, DecidableEq (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {W : ∀ i, Finset (Fin (n i))} {B : ∀ i, Finset (Fin (n i))}
    {L T : ∀ i, List (Finset (V i))} {U Z Q : ∀ i, Finset (V i)}
    [∀ i, Fintype (V i)] {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {F : ∀ i, Finset (V i)} {a : MedialAccess x M R K W}

theorem agrees_iff {A : Type} [DecidableEq A] (T X Y : Finset A) :
    AgreesOff T X Y ↔ X \ T ⊆ Y ∧ Y ⊆ X ∪ T := by
  constructor
  · intro h
    constructor
    · intro v hv
      obtain ⟨hx,ht⟩ := Finset.mem_sdiff.mp hv
      exact (h v ht).mp hx
    · intro v hv
      by_cases ht : v ∈ T
      · exact Finset.mem_union_right _ ht
      · exact Finset.mem_union_left _ ((h v ht).mpr hv)
  · rintro ⟨h₁,h₂⟩ v ht
    exact ⟨fun hx => h₁ (Finset.mem_sdiff.mpr ⟨hx,ht⟩),fun hy =>
      (Finset.mem_union.mp (h₂ hy)).resolve_right ht⟩

theorem MedialAccess.minimumOff (a : MedialAccess x M R K W)
    (hf : Can x (fun i => a.inc.sites.subsetCode i (F i)))
    (hu : Can x (fun i => a.inc.sites.subsetCode i (U i))) :
    ∃ B : ∀ i, Finset (V i), Can x (fun i => a.inc.sites.subsetCode i (B i)) ∧
      ∀ i, AgreesOff (F i) (U i) (B i) ∧ ∀ T, AgreesOff (F i) (B i) T →
        (M i).order (B i) ≤ (M i).order T := by
  obtain ⟨B,hb,ok⟩ := a.minimum (a.inc.sites.diff hu hf) (a.inc.sites.union hu hf)
    (fun _ => Finset.sdiff_subset.trans Finset.subset_union_left)
  refine ⟨B,hb,fun i => ?_⟩
  have ha := (agrees_iff _ _ _).mpr ⟨(ok i).1,(ok i).2.1⟩
  refine ⟨ha,fun T ht => ?_⟩
  obtain ⟨hl,hr⟩ := (agrees_iff _ _ _).mp (ha.trans ht)
  exact (ok i).2.2 T hl hr

namespace PacketSteps

theorem toMinimum (h : PacketSteps a F)
    (hu : Can x (fun i => a.inc.sites.subsetCode i (U i)))
    (hz : Can x (fun i => a.inc.sites.subsetCode i (Z i)))
    (low : ∀ i, (M i).Low (K i) (U i))
    (agree : ∀ i, AgreesOff (F i) (U i) (Z i))
    (optimal : ∀ i Q, AgreesOff (F i) (Z i) Q → (M i).order (Z i) ≤ (M i).order Q) :
    Arrow x I K W U Z ∧ Arrow x I K W Z U := by
  let d := a.inc.sites
  have hint (i : X) : (M i).Low (K i) (U i ∩ Z i) := by
    have hc : AgreesOff (F i) (Z i) (U i ∪ Z i) := by
      intro v hv
      simp [agree i v hv]
    have hs := (M i).submod (U i) (Z i)
    have hl := optimal i _ hc
    have hx := low i
    unfold Low at *
    omega
  have hi := d.inter hu hz
  have first := h.back (d.compl hu) (d.compl hz) (fun i => (low i).compl)
    (fun i => by rw [← Finset.compl_inter]; exact (hint i).compl)
    (fun i => (agree i).compl.symm.diff) (fun i => minimum_compl (optimal i))
  have fa : Arrow x I K W U (fun i => U i ∩ Z i) := by
    simpa only [Finset.compl_union,compl_compl] using first.reverse
  have sub (i : X) : Z i \ (U i ∩ Z i) ⊆ F i := by
    intro v hv
    obtain ⟨hz',hn⟩ := Finset.mem_sdiff.mp hv
    exact (agree i).symm.diff (Finset.mem_sdiff.mpr ⟨hz',fun h =>
      hn (Finset.mem_inter.mpr ⟨h,hz'⟩)⟩)
  have he (i : X) : U i ∩ Z i ∪ Z i = Z i :=
    Finset.union_eq_right.mpr Finset.inter_subset_right
  have second := h.back hi hz hint (fun i => by
    rw [he]
    exact Nat.le_trans (optimal i _ (agree i).symm) (low i)) sub optimal
  have sa : Arrow x I K W Z (fun i => U i ∩ Z i) := by simpa only [he] using second
  exact ⟨fa.trans (Arrow.subset a.inc hi (fun i => (hint i).boundary)
    (fun _ => Finset.inter_subset_right)) a.inc hu hz,
    sa.trans (Arrow.subset a.inc hi (fun i => (hint i).boundary)
    (fun _ => Finset.inter_subset_left)) a.inc hz hu⟩

theorem agree (h : PacketSteps a F)
    (hf : Can x (fun i => a.inc.sites.subsetCode i (F i)))
    (hu : Can x (fun i => a.inc.sites.subsetCode i (U i)))
    (hz : Can x (fun i => a.inc.sites.subsetCode i (Z i)))
    (low : ∀ i, (M i).Low (K i) (U i)) (low' : ∀ i, (M i).Low (K i) (Z i))
    (agree : ∀ i, AgreesOff (F i) (U i) (Z i)) :
    Arrow x I K W U Z := by
  obtain ⟨B,hb,ok⟩ := a.minimumOff hf hu
  have h₁ := (h.toMinimum hu hb low (fun i => (ok i).1) (fun i => (ok i).2)).1
  have h₂ := (h.toMinimum hz hb low' (fun i => (agree i).symm.trans (ok i).1)
    (fun i => (ok i).2)).2
  exact h₁.trans h₂ a.inc hu hz

theorem compare (h : PacketSteps a F)
    (hf : Can x (fun i => a.inc.sites.subsetCode i (F i)))
    (hu : Can x (fun i => a.inc.sites.subsetCode i (U i)))
    (hz : Can x (fun i => a.inc.sites.subsetCode i (Z i)))
    (low : ∀ i, (M i).Low (K i) (U i)) (low' : ∀ i, (M i).Low (K i) (Z i))
    (sub : ∀ i, U i \ Z i ⊆ F i) :
    Arrow x I K W U Z := by
  have imp (i : X) (v : V i) (hv : v ∉ F i) (hu' : v ∈ U i) : v ∈ Z i := by
    by_contra hn
    exact hv (sub i (Finset.mem_sdiff.mpr ⟨hu',hn⟩))
  let p := fun i => (M i).Low (K i) (U i ∩ Z i)
  apply Witness.branch (a.low (a.inc.sites.inter hu hz))
  · let arg := fun i : {j // p j} => i.val
    let e := a.pull arg (Can.refl _)
    have hi := e.inc.sites.inter (S := fun i => U (arg i)) (T := fun i => Z (arg i))
      (hu.reindex arg) (hz.reindex arg)
    have hi' := PacketSteps.agree (a := e) (F := fun i => F (arg i))
      (h.pull arg (Can.refl _)) (U := fun i => U (arg i))
      (hf.reindex arg) (hu.reindex arg) hi (fun i => low (arg i)) (fun i => i.property)
      (fun i v hv => by
        rw [Finset.mem_inter]
        exact ⟨fun h => ⟨h,imp _ v hv h⟩,And.left⟩)
    exact hi'.trans (Arrow.subset e.inc hi (fun i => Low.boundary i.property)
      (fun _ => Finset.inter_subset_right)) e.inc (hu.reindex arg) (hz.reindex arg)
  · let arg := fun i : {j // ¬p j} => i.val
    let e := a.pull arg (Can.refl _)
    have hi := e.inc.sites.union (S := fun i => U (arg i)) (T := fun i => Z (arg i))
      (hu.reindex arg) (hz.reindex arg)
    have hi' := PacketSteps.agree (a := e) (F := fun i => F (arg i))
      (h.pull arg (Can.refl _)) (Z := fun i => Z (arg i))
      (hf.reindex arg) hi (hz.reindex arg)
      (fun i => ((low (arg i)).inter_or_union (low' (arg i))).resolve_left i.property)
      (fun i => low' (arg i)) (fun i v hv => by
        rw [Finset.mem_union]
        exact ⟨fun h => h.elim (imp _ v hv) id,Or.inr⟩)
    exact (Arrow.subset e.inc (U := fun i => U (arg i)) (hu.reindex arg)
      (fun i => (low (arg i)).boundary) (fun _ => Finset.subset_union_left)).trans hi'
      e.inc (hu.reindex arg) (hz.reindex arg)

end PacketSteps
end Planar.Stack
end

-- Planar.MachinePinState
section
/-!
# Invariant of pin-cover witness extraction

Along a successful table path the selected masks cover every removed
pin. The sum of their orders plus the outstanding budget never exceeds
the initial budget. At least one pin disappears with every new mask.
-/

namespace Planar.Stack.PinDP
variable {V P H : Type} [Fintype P]
    {u : ℕ} {ord : Finset V → ℕ} {pin : P → Finset V} {upper : H → Finset V}
    {cost : Finset V → Finset V → ℕ}

structure State (u : ℕ) (ord : Finset V → ℕ) (pin : P → Finset V) (upper : H → Finset V) where
  row : Row P u
  past : List (Finset V)
  possible : Good ord pin upper row
  handled : ∀ a ∉ row.1, ∃ Y ∈ past, pin a ⊆ Y
  spent : (past.map ord).sum + row.2.val ≤ u
  fits : ∀ Y ∈ past, ∃ h, Y ⊆ upper h
  count : past.length + row.1.card ≤ Fintype.card P

namespace State
variable (s : State u ord pin upper)

def start (h : Good ord pin upper (full P u)) : State u ord pin upper :=
  ⟨full P u,[],h,by simp [full],by simp [full],by simp,by simp [full]⟩

theorem done (h : s.row.1.card = 0) : Valid ord pin upper (full P u) s.past :=
  ⟨fun a _ => s.handled a (by simp [Finset.card_eq_zero.mp h]),
    (Nat.le_add_right _ _).trans s.spent,s.fits⟩

def take [DecidableEq V] [DecidableEq P]
    (w : Choice P H) (hw : Legal cost pin upper (Good ord pin upper) s.row w)
    (Y : Finset V) (hy : w.1.biUnion pin ⊆ Y ∧ Y ⊆ upper w.2 ∧ ord Y ≤ price cost pin upper w) :
    State u ord pin upper where
  row := next cost pin upper s.row w
  past := Y :: s.past
  possible := hw.2.2
  handled := by
    intro a ha
    by_cases h : a ∈ w.1
    · exact ⟨Y,List.mem_cons_self,fun _ hv => hy.1 (Finset.mem_biUnion.mpr ⟨a,h,hv⟩)⟩
    · obtain ⟨Z,hz,hs⟩ := s.handled a (fun h' => ha (Finset.mem_sdiff.mpr ⟨h',h⟩))
      exact ⟨Z,List.mem_cons_of_mem _ hz,hs⟩
  spent := by
    rw [List.map_cons,List.sum_cons]
    change ord Y + (s.past.map ord).sum + (s.row.2.val - price cost pin upper w) ≤ u
    have := s.spent
    have := hw.2.1
    have := hy.2.2
    omega
  fits := by
    intro Z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨w.2,hy.2.1⟩
    · exact s.fits Z hz
  count := by
    rw [List.length_cons]
    change s.past.length + 1 + (s.row.1 \ w.1).card ≤ Fintype.card P
    have := hw.1
    have := s.count
    omega

end State

end Planar.Stack.PinDP

namespace Planar.Stack.PinDP.Access
variable {X : Type} {x : X → Word} {V P H : X → Type} {u : X → ℕ}
    [∀ i, Fintype (P i)]
    {cost : ∀ i, Finset (V i) → Finset (V i) → ℕ}
    {pin : ∀ i, P i → Finset (V i)} {upper : ∀ i, H i → Finset (V i)}
    {ord : ∀ i, Finset (V i) → ℕ}
    (a : Access x u cost pin upper)

noncomputable def code (i : X) (s : State (u i) (ord i) (pin i) (upper i)) : Word :=
  pair (a.rows.code i s.row) (pack (a.sites.subsetCode i) s.past)

open Planar.Stack.Bound in
theorem space (ord : ∀ i, Finset (V i) → ℕ) :
    ∃ q : Bound, ∀ i s, (a.code (ord := ord) i s).length ≤ q (x i).length := by
  obtain ⟨b,hb⟩ := a.rows.listed.length
  obtain ⟨c,hc⟩ := a.sites.listed.length
  obtain ⟨n,hn⟩ := a.pins.count.unary_bound
  refine ⟨2 * b + n * (2 * c + 1) + 1,?_⟩
  intro i s
  have hr := (Pack.member _ (a.rows.covers i s.row)).trans (hb i)
  have ht := Pack.upper (a.sites.subsetCode i) s.past (c (x i).length)
    (fun Y _ => (a.sites.table_le i _).trans (hc i))
  have hl := (Nat.le_add_right _ _).trans (s.count.trans (hn i))
  have hp := ht.trans (Nat.mul_le_mul_right _ hl)
  simp only [code,length_pair,eval_add,eval_num,eval_mul]
  omega

end Planar.Stack.PinDP.Access
end

-- Planar.MachinePinBacktrack
section
/-!
# Constructing a list of witness masks from a successful table row
-/

namespace Planar.Stack.PinDP.Access
open Planar.Tree.Medial

variable {X : Type} {x : X → Word} {V P H : X → Type} {u : X → ℕ}
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (P i)] [∀ i, Fintype (P i)]
    {cost : ∀ i, Finset (V i) → Finset (V i) → ℕ}
    {m : ∀ i, Finset (V i) → Finset (V i) → Finset (V i)}
    {pin : ∀ i, P i → Finset (V i)} {upper : ∀ i, H i → Finset (V i)}
    {ord : ∀ i, Finset (V i) → ℕ}
    (a : Access x u cost pin upper)
    (hc : ∀ i, CoverTest.Cuts (ord i) (u i) (cost i))
    (hm : Uniform₂ x a.sites.subsetCode a.sites.subsetCode
      (fun i L U => a.sites.subsetCode i (m i L U)))
    (hw : ∀ i L U, cost i L U ≤ u i →
      L ⊆ m i L U ∧ m i L U ⊆ U ∧ ord i (m i L U) ≤ cost i L U)
    {s : ∀ i, State (u i) (ord i) (pin i) (upper i)}

include hc hm hw in
theorem progress (hs : Can x (fun i => a.code i (s i)))
    (hne : ∀ i, (s i).row.1 ≠ ∅) :
    Produces x (a.code (ord := ord)) (fun i b => b.row.1.card ≤ (s i).row.1.card - 1) := by
  unfold code at hs
  obtain ⟨w,hc',ok⟩ := a.extract hc (r := fun i => (s i).row)
    hs.fst (fun i => (s i).possible) hne
  let L := fun i => (w i).1.biUnion (pin i)
  let U := fun i => upper i (w i).2
  have ht := hm.call id L U (Can.refl x) (a.unionPins hc') (a.limit hc')
  let b := fun i => (s i).take (w i) (ok i) (m i (L i) (U i))
    (hw i (L i) (U i) ((ok i).2.1.trans (Nat.le_of_lt_succ (s i).row.2.isLt)))
  refine ⟨b,(a.advance (r := fun i => (s i).row) hs.fst hc').pair (ht.pair hs.snd),?_⟩
  intro i
  have h := (ok i).1
  change ((s i).row.1 \ (w i).1).card ≤ (s i).row.1.card - 1
  omega

include hc hm hw in
theorem advanceState (hs : Can x (fun i => a.code i (s i))) :
    Produces x (a.code (ord := ord)) (fun i b => b.row.1.card ≤ (s i).row.1.card - 1) := by
  have hr : Can x (fun i => a.rows.code i (s i).row) := by unfold code at hs; exact hs.fst
  apply Produces.branch (a.pins.eqSet (a.pending hr) a.pins.emptySet)
  · exact ⟨fun i => s i,hs.reindex Subtype.val,fun i => by simp [i.property]⟩
  · let arg := fun i : {j // (s j).row.1 ≠ ∅} => i.val
    exact (a.pull arg (Can.refl _)).progress (ord := fun i => ord (arg i))
      (m := fun i => m (arg i)) (s := fun i => s (arg i)) (fun i => hc (arg i))
      (hm.pull arg (Can.refl _)) (fun i => hw (arg i)) (hs.reindex arg)
      (fun i => i.property)

include hc hm hw in
theorem witness (good : ∀ i, Good (ord i) (pin i) (upper i) (full (P i) (u i))) :
    Produces x (fun i => pack (a.sites.subsetCode i))
      (fun i => Valid (ord i) (pin i) (upper i) (full (P i) (u i))) := by
  have h : Produces x (a.code (ord := ord)) (fun _ s => s.row.1.card = 0) := by
    refine Produces.descend (a.code (ord := ord)) (fun i => Fintype.card (P i))
      (fun _ s => s.row.1.card) (fun i => State.start (good i)) a.pins.count
      (a.initial.pair (Can.const x [])) (by intro i; simp [State.start,full]) (a.space ord) ?_
    intro Y y arg v hx hv
    exact (a.pull arg hx).advanceState (ord := fun j => ord (arg j))
      (m := fun j => m (arg j)) (s := v) (fun j => hc (arg j))
      (hm.pull arg hx) (fun j => hw (arg j)) hv
  obtain ⟨s,hs,ok⟩ := h
  unfold code at hs
  exact ⟨fun i => (s i).past,hs.snd,fun i => (s i).done (ok i)⟩

end Planar.Stack.PinDP.Access
end

-- Planar.MachinePinCover
section
/-!
# Polynomial cover tests on logarithmic lists of pins

The same table computes the Boolean test used in the marking rules and,
on a positive instance, a covering list including explicit masks.
-/

namespace Planar.Stack.PinDP
open Planar.Tree.Medial

variable {X : Type} {x : X → Word} {V : X → Type} {u : X → ℕ}
    {cost : ∀ i, Finset (V i) → Finset (V i) → ℕ}
    {m : ∀ i, Finset (V i) → Finset (V i) → Finset (V i)}
    {ord : ∀ i, Finset (V i) → ℕ} {us ps : ∀ i, List (Finset (V i))}
    (d : Domain x V)
    (hu : Can x (fun i => unary (u i)))
    (hc : Uniform₂ x d.subsetCode d.subsetCode (fun i L U => unary (cost i L U)))
    (hs : Can x (fun i => pack (d.subsetCode i) (us i)))
    (hp : Can x (fun i => pack (d.subsetCode i) (ps i)))
    (small : ∃ q : Bound, ∀ i, 2 ^ (ps i).length ≤ q (x i).length)

noncomputable def ofLists (d : Domain x V)
    (hu : Can x (fun i => unary (u i)))
    (hc : Uniform₂ x d.subsetCode d.subsetCode (fun i L U => unary (cost i L U)))
    (hs : Can x (fun i => pack (d.subsetCode i) (us i)))
    (hp : Can x (fun i => pack (d.subsetCode i) (ps i)))
    (small : ∃ q : Bound, ∀ i, 2 ^ (ps i).length ≤ q (x i).length) :
    Access x u cost (fun i => (ps i).get) (fun i => (us i).get) where
  sites := d
  pins := Domain.fin hp.listLength
  masks := Domain.fin hs.listLength
  small := by
    obtain ⟨q,hq⟩ := small
    exact ⟨q,fun i => by simpa [Domain.fin] using hq i⟩
  budget := hu
  cut := hc
  lower := hp.get
  high := hs.get

variable [∀ i, DecidableEq (V i)] (ok : ∀ i, CoverTest.Cuts (ord i) (u i) (cost i))
include hu hc hs hp small ok

theorem feasible :
    Decides x (fun i => CoverTest.Feasible (ord i) (us i) (ps i) (u i)) := by
  let a := ofLists d hu hc hs hp small
  have ht := a.rows.lookup (arg := id)
    (p := fun i => Good (u := u i) (ord i) (ps i).get (us i).get)
    (a := fun i => full (Fin (ps i).length) (u i)) (a.solve ok) a.initial
  exact ht.congr (fun _ => full_iff ..)

theorem compute :
    Can x (fun i => [CoverTest.solve (cost i) (u i) (us i) (ps i).length (ps i) (u i)]) :=
  (feasible d hu hc hs hp small ok).bit (fun i => CoverTest.solve_iff (ok i) le_rfl le_rfl)

theorem construct
    (hm : Uniform₂ x d.subsetCode d.subsetCode (fun i L U => d.subsetCode i (m i L U)))
    (hw : ∀ i L U, cost i L U ≤ u i →
      L ⊆ m i L U ∧ m i L U ⊆ U ∧ ord i (m i L U) ≤ cost i L U)
    (yes : ∀ i, CoverTest.Feasible (ord i) (us i) (ps i) (u i)) :
    Produces x (fun i => pack (d.subsetCode i)) (fun i l =>
      (∀ X ∈ ps i, ∃ Y ∈ l, X ⊆ Y) ∧ (l.map (ord i)).sum ≤ u i ∧
        ∀ Y ∈ l, ∃ U ∈ us i, Y ⊆ U) := by
  let a := ofLists d hu hc hs hp small
  have h := a.witness ok (m := m) hm hw (fun i => (full_iff ..).mpr (yes i))
  refine h.mono ?_
  rintro i l ⟨hc',hle,hu'⟩
  refine ⟨?_,hle,?_⟩
  · intro Y hy
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
    exact hc' j (Finset.mem_univ _)
  · intro Y hy
    obtain ⟨j,hj⟩ := hu' Y hy
    exact ⟨_,List.get_mem _ _,hj⟩

end Planar.Stack.PinDP
end

-- Planar.MachineNameAccess
section
/-!
# Effective names, pin lists and ordinary cut oracles
-/

namespace Planar.Stack
open Planar.Tree

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}

structure NameAccess (x : X → Word)
    (A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)) (P : ∀ i, (A i).Pins) where
  sites : Domain x V
  names : Domain x N
  capacity : Can x (fun i => unary (K i))
  lower : Uniform x names.code (fun i v => sites.subsetCode i ((A i).lower v))
  upper : Uniform x names.code (fun i v => sites.subsetCode i ((A i).upper v))
  rep : Uniform x names.code (fun i v => sites.subsetCode i ((A i).rep v))
  bar : Uniform x names.code (fun i v => names.code i ((A i).bar v))
  zero : Uniform x names.code (fun i v => pack (sites.subsetCode i) ((P i).zero v))
  small : ∃ q : Bound, ∀ i v, 2 ^ ((P i).zero v).length ≤ q (x i).length

namespace NameAccess
variable (a : NameAccess x A P)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    NameAccess y (fun j => A (arg j)) (fun j => P (arg j)) where
  sites := a.sites.pull arg hx
  names := a.names.pull arg hx
  capacity := hx.trans (a.capacity.reindex arg)
  lower := a.lower.pull arg hx
  upper := a.upper.pull arg hx
  rep := a.rep.pull arg hx
  bar := a.bar.pull arg hx
  zero := a.zero.pull arg hx
  small := by
    obtain ⟨p,hp⟩ := a.small
    obtain ⟨q,hq⟩ := hx.length
    exact ⟨p.comp q,fun j v =>
      (hp (arg j) v).trans ((p.mono (hq j)).trans_eq (Bound.eval_comp p q _).symm)⟩

structure Cuts (a : NameAccess x A P) where
  cost : ∀ i, Finset (V i) → Finset (V i) → ℕ
  mask : ∀ i, Finset (V i) → Finset (V i) → Finset (V i)
  price : Uniform₂ x a.sites.subsetCode a.sites.subsetCode (fun i L U => unary (cost i L U))
  pick : Uniform₂ x a.sites.subsetCode a.sites.subsetCode
    (fun i L U => a.sites.subsetCode i (mask i L U))
  spec : ∀ i, Medial.CoverTest.Cuts (M i).order (lowLimit (K i)) (cost i)
  witness : ∀ i L U, cost i L U ≤ lowLimit (K i) →
    L ⊆ mask i L U ∧ mask i L U ⊆ U ∧ (M i).order (mask i L U) ≤ cost i L U

def Cuts.pull {a : NameAccess x A P} (c : a.Cuts) (arg : Y → X)
    (hx : Can y (fun j => x (arg j))) : (a.pull arg hx).Cuts where
  cost := fun j => c.cost (arg j)
  mask := fun j => c.mask (arg j)
  price := c.price.pull arg hx
  pick := c.pick.pull arg hx
  spec := fun j => c.spec (arg j)
  witness := fun j => c.witness (arg j)

structure Starts (a : NameAccess x A P) where
  start : ∀ i, N i → ℕ
  mask : ∀ i, N i → Finset (V i)
  price : Uniform x a.names.code (fun i v => unary (start i v))
  pick : Uniform x a.names.code (fun i v => a.sites.subsetCode i (mask i v))
  spec : ∀ i, (A i).Starts (start i)
  witness : ∀ i v, (A i).lower v ⊆ mask i v ∧
    5 * (M i).order (mask i v) + 4 * (R i).mass (W i) (mask i v) ≤ start i v

def Starts.pull {a : NameAccess x A P} (c : a.Starts) (arg : Y → X)
    (hx : Can y (fun j => x (arg j))) : (a.pull arg hx).Starts where
  start := fun j => c.start (arg j)
  mask := fun j => c.mask (arg j)
  price := c.price.pull arg hx
  pick := c.pick.pull arg hx
  spec := fun j => c.spec (arg j)
  witness := fun j => c.witness (arg j)

theorem prices {es : ∀ i, Demand.Edges (V i)}
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode a.sites i) (es i)))
    (real : ∀ i, (M i).Realizes (es i))
    (hw : Can x (fun i => setCode (W i)))
    (hr : Uniform x (fun i => @vertexCode (n i)) (fun i v => a.sites.code i ((R i).site v))) :
    Nonempty a.Cuts ∧ Nonempty a.Starts := by
  obtain ⟨m,c,hm,hc,ok⟩ := Cut.Hyper.cuts a.sites he (ord := fun i => (M i).order)
    (fun i => (real i).size) a.capacity.low
  obtain ⟨f,s,hf,hs,valid⟩ := StartPrice.compute a.sites a.names (A := A) he real hw hr a.lower
  exact ⟨⟨⟨c,m,hc,hm,fun i => (ok i).1,fun i => (ok i).2⟩⟩,
    ⟨⟨s,f,hs,hf,fun i => (valid i).1,fun i => (valid i).2⟩⟩⟩

end NameAccess
end Planar.Stack
end

-- Planar.MachineNameScan
section
/-!
# Testing a named cover and recording its assignment
-/

namespace Planar.Stack.NameAccess
open Planar.Tree Planar.Tree.Medial

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    [∀ i, DecidableEq (N i)] (a : NameAccess x A P)
    {S : ∀ i, Finset (N i)} {v m : ∀ i, N i}

def available (i : X) (s : Finset (N i)) (v : N i) :=
  CoverTest.available (a.names.rows i) (A i).bar s v

def limits (i : X) (s : Finset (N i)) (v : N i) :=
  (a.available i s v).map (A i).upper

theorem listed (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i))) :
    Can x (fun i => pack (a.names.code i) (a.available i (S i) (v i))) := by
  let e := a.names
  have ht := e.memberOf (fun u : Entry e.rows => u.arg)
    (S := fun u => S u.arg) (a := fun u => u.val)
    (hs.inEntry e.code e.rows) (Can.item x e.code e.rows)
  exact (a.bar.call id v (Can.refl x) hv).pair (e.listed.filterList
    (fun i z => decide (z ∈ S i)) ht.decide)

theorem masks (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i))) :
    Can x (fun i => pack (a.sites.subsetCode i) (a.limits i (S i) (v i))) :=
  a.upper.map (b := a.sites.subsetCode) (f := fun i => (A i).upper) (a.listed hs hv)

def Possible (i : X) (s : Finset (N i)) (v m : N i) :=
  CoverTest.Feasible (M i).order (a.limits i s v) ((P i).zero m) (lowLimit (K i))

theorem assigned_iff (i : X) (s : Finset (N i)) (v : N i) :
    (P i).Assigned s v ↔ ∃ z ∈ a.available i s v, a.Possible i s v z := by
  simp only [Medial.Names.Pins.Assigned,Possible,CoverTest.Feasible,limits,available,
    CoverTest.mem_available (a.names.covers i),← Medial.Names.admissible_iff (A i) (a.names.covers i)]
  constructor
  · rintro ⟨z,l,hm,hl,ho,hu⟩
    exact ⟨z,hm,l,hl,ho,hu⟩
  · rintro ⟨z,hm,l,hl,ho,hu⟩
    exact ⟨z,l,hm,hl,ho,hu⟩

namespace Cuts
variable {a : NameAccess x A P} (c : a.Cuts)

include c in
theorem possible (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i)))
    (hm : Can x (fun i => a.names.code i (m i))) :
    Decides x (fun i => a.Possible i (S i) (v i) (m i)) := by
  obtain ⟨q,hq⟩ := a.small
  exact PinDP.feasible a.sites a.capacity.low c.price (a.masks hs hv)
    (a.zero.call id m (Can.refl x) hm) ⟨q,fun i => hq i _⟩ c.spec

include c in
theorem test (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i))) :
    let l := fun i => a.available i (S i) (v i)
    Decides (entryWord x a.names.code l) (fun u =>
      a.Possible u.arg (S u.arg) (v u.arg) u.val) := by
  let l := fun i => a.available i (S i) (v i)
  let arg := fun u : Entry l => u.arg
  exact (c.pull arg (Can.outer x a.names.code l)).possible (S := fun u => S (arg u))
    (v := fun u => v (arg u)) (m := fun u => u.val)
    (hs.inEntry _ _) (hv.inEntry _ _) (Can.item x a.names.code l)

include c in
theorem assigned (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i))) :
    Decides x (fun i => (P i).Assigned (S i) (v i)) :=
  (Decides.exists_mem (a.listed hs hv) (fun i => a.Possible i (S i) (v i))
    (c.test hs hv)).congr (fun _ => (a.assigned_iff _ _ _).symm)

theorem scan (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i))) :
    Can x (fun i => [CoverTest.scan (c.cost i) (lowLimit (K i)) (a.names.rows i)
      (A i).bar (A i).upper (P i).zero (S i) (v i)]) :=
  (c.assigned hs hv).bit (fun i => (P i).scan_iff (a.names.covers i) (c.spec i))

include c in
theorem choose (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i)))
    (yes : ∀ i, (P i).Assigned (S i) (v i)) :
    ∃ (m : ∀ i, N i) (l : ∀ i, List (Finset (V i))),
      Can x (fun i => a.names.code i (m i)) ∧
      Can x (fun i => pack (a.sites.subsetCode i) (l i)) ∧
      ∀ i, (m i ∈ S i ∨ m i = (A i).bar (v i)) ∧
        (∀ X ∈ (P i).zero (m i), ∃ Y ∈ l i, X ⊆ Y) ∧
        ((l i).map (M i).order).sum ≤ lowLimit (K i) ∧
        ∀ X ∈ l i, (A i).Admissible (S i) (v i) X := by
  obtain ⟨m,ok,hm⟩ := (a.listed hs hv).chooseEntry (fun i => a.Possible i (S i) (v i))
    (c.test hs hv) (fun i => (a.assigned_iff i _ _).mp (yes i))
  obtain ⟨q,hq⟩ := a.small
  obtain ⟨l,hl,valid⟩ := PinDP.construct a.sites a.capacity.low c.price (a.masks hs hv)
    (a.zero.call id m (Can.refl x) hm) ⟨q,fun i => hq i _⟩ c.spec c.pick c.witness
    (fun i => (ok i).2)
  exact ⟨m,l,hm,hl,fun i => ⟨(CoverTest.mem_available (a.names.covers i)).mp (ok i).1,
    (valid i).1,(valid i).2.1,fun X hX =>
      (Medial.Names.admissible_iff (A i) (a.names.covers i) X).mpr ((valid i).2.2 X hX)⟩⟩

end Cuts
end Planar.Stack.NameAccess
end

-- Planar.MachineMarked
section
/-!
# Uniform iteration and the marking closure
-/

namespace Planar.Stack
open Planar.Tree

variable {X : Type} {x : X → Word} {A : X → Type}
    {a : ∀ i, A i → Word} {f : ∀ i, A i → A i}
    {v : ∀ i, A i} {k : X → ℕ}

open Planar.Stack.Bound in
theorem Uniform.iterate (h : Uniform x a (fun i b => a i (f i b)))
    (space : ∃ q : Bound, ∀ i b, (a i b).length ≤ q (x i).length)
    (hk : Can x (fun i => unary (k i))) (hv : Can x (fun i => a i (v i))) :
    Can x (fun i => a i ((f i)^[k i] (v i))) := by
  let s := fun i t => pair (x i) (a i ((f i)^[t] (v i)))
  have ht : Can x (fun i => s i (k i)) := by
    refine Can.repeatN k s hk ((Can.refl x).pair hv) ?_ ?_
    · have he := Can.refl (fun r : Tick k => s r.arg r.time)
      unfold s at he
      apply (he.fst.pair (h.call Tick.arg (fun r => (f r.arg)^[r.time] (v r.arg))
        he.fst he.snd)).congr
      intro r
      simp only [s,Function.iterate_succ_apply']
    · obtain ⟨q,hq⟩ := space
      refine ⟨2 * size + q + 1,?_⟩
      intro i t _
      simp only [s,length_pair,eval_add,eval_num,eval_size,eval_mul]
      exact Nat.succ_le_succ (Nat.add_le_add_left (hq i _) _)
  unfold s at ht
  exact ht.snd

namespace Domain
variable (d : Domain x A)

theorem subsetSpace : ∃ q : Bound, ∀ i S, (d.subsetCode i S).length ≤ q (x i).length := by
  obtain ⟨q,hq⟩ := d.listed.length
  exact ⟨q,fun i S => (d.table_le i (fun v => v ∈ S)).trans (hq i)⟩

variable [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)]
    {test : ∀ i, Finset (A i) → A i → Bool} {S : ∀ i, Finset (A i)}

theorem markStep (h : Uniform₂ x d.subsetCode d.code (fun i s v => [test i s v])) :
    Uniform x d.subsetCode (fun i s => d.subsetCode i (Marking.step (test i) s)) := by
  apply Uniform.of_call
  intro Y y arg T hx ht
  let e := d.pull arg hx
  have hc := h.call (fun v : Σ j, A (arg j) => arg v.1)
    (fun v => T v.1) Sigma.snd (e.lift hx) (e.lift ht) e.var
  have hp := (e.has (S := T) ht).or (hc.decides (fun _ => Iff.rfl))
  exact e.collectSet _ (hp.congr (by intro j; simp [Marking.step]))

theorem mark (h : Uniform₂ x d.subsetCode d.code (fun i s v => [test i s v]))
    (hs : Can x (fun i => d.subsetCode i (S i))) :
    Can x (fun i => d.subsetCode i (Marking.close (test i) (S i))) := by
  have eq (i : X) (t : ℕ) (s : Finset (A i)) :
      (Marking.step (test i))^[t] s = Marking.rounds (test i) t s := by
    induction t generalizing s with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply,Marking.rounds,ih]
  exact ((d.markStep h).iterate (f := fun i => Marking.step (test i))
    d.subsetSpace d.count hs).congr (fun i => congrArg (d.subsetCode i) (eq i _ _))

end Domain
end Planar.Stack
end

-- Planar.MachineNameTests
section
/-!
# Polynomial closure of the named marking rules

The fork routine is an explicit input to this construction. The price
routines handle initialization and covers, including all source choices
for the latter.
-/

namespace Planar.Stack.NameAccess
open Planar.Tree Planar.Tree.Medial

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {S : ∀ i, Finset (N i)} {v : ∀ i, N i}

structure Rules (a : NameAccess x A P) where
  cuts : a.Cuts
  starts : a.Starts
  fork : ∀ i, Finset (N i) → N i → Bool
  forkTest : ∀ i, (A i).ForkTest (fork i)
  checkFork : Uniform₂ x a.names.subsetCode a.names.code (fun i s v => [fork i s v])

namespace Rules
variable (r : a.Rules)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) : (a.pull arg hx).Rules where
  cuts := r.cuts.pull arg hx
  starts := r.starts.pull arg hx
  fork := fun j => r.fork (arg j)
  forkTest := fun j => r.forkTest (arg j)
  checkFork := r.checkFork.pull arg hx

include r in
theorem initial (hv : Can x (fun i => a.names.code i (v i))) :
    Decides x (fun i => (A i).Initial (v i)) :=
  ((r.starts.price.call id v (Can.refl x) hv).testLt ((a.capacity.plus 1).scale 4)).congr
    (fun i => (r.starts.spec i).iff)

variable [∀ i, DecidableEq (N i)]

def test (i : X) := CoverTest.trial (r.cuts.cost i) (K i) (a.names.rows i) (A i).bar
  (A i).upper (P i).zero (r.starts.start i) (r.fork i)

theorem tests (i : X) : Names.Tests (P i) (r.test i) :=
  Names.tests_of_minima (P i) (a.names.covers i) (r.cuts.spec i)
    (r.starts.spec i) (r.forkTest i)

theorem test_iff (i : X) (S : Finset (N i)) (v : N i) :
    r.test i S v = true ↔
      ((A i).Initial v ∨ (P i).Assigned S v) ∨ r.fork i S v = true := by
  simp only [test,CoverTest.trial,Bool.or_eq_true,decide_eq_true_eq,
    (r.starts.spec i).iff,(P i).scan_iff (a.names.covers i) (r.cuts.spec i)]

theorem trial (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i))) :
    Can x (fun i => [r.test i (S i) (v i)]) := by
  have ht := (r.initial hv).or (r.cuts.assigned hs hv)
  have hf := (r.checkFork.call id S v (Can.refl x) hs hv).decides (fun _ => Iff.rfl)
  exact (ht.or hf).bit (fun i => r.test_iff i _ _)

theorem uniform :
    Uniform₂ x a.names.subsetCode a.names.code (fun i s v => [r.test i s v]) := by
  apply Uniform₂.of_call
  intro Y y arg T z hx ht hz
  exact (r.pull arg hx).trial (S := T) (v := z) ht hz

theorem close [∀ i, Fintype (N i)] (hs : Can x (fun i => a.names.subsetCode i (S i))) :
    Can x (fun i => a.names.subsetCode i (Marking.close (r.test i) (S i))) :=
  a.names.mark (test := r.test) r.uniform hs

end Rules

theorem clashes (a : NameAccess x A P) (hs : Can x (fun i => a.names.subsetCode i (S i))) :
    Decides a.names.bind (fun u => u.2 ∈ S u.1 ∧ (A u.1).bar u.2 ∈ S u.1) :=
  (a.names.has hs).and (a.names.memberOf Sigma.fst (S := fun u => S u.1)
    (a := fun u => (A u.1).bar u.2) (a.names.lift hs) a.bar)

theorem conflict (a : NameAccess x A P) (hs : Can x (fun i => a.names.subsetCode i (S i))) :
    Decides x (fun i => (A i).Conflict (S i)) :=
  a.names.ex (fun i v => v ∈ S i ∧ (A i).bar v ∈ S i) (a.clashes hs)

theorem conflictWitness (a : NameAccess x A P)
    (hs : Can x (fun i => a.names.subsetCode i (S i))) (ok : ∀ i, (A i).Conflict (S i)) :
    ∃ v : ∀ i, N i, (∀ i, v i ∈ S i ∧ (A i).bar (v i) ∈ S i) ∧
      Can x (fun i => a.names.code i (v i)) :=
  a.names.pick (fun i v => v ∈ S i ∧ (A i).bar v ∈ S i) (a.clashes hs) ok

end Planar.Stack.NameAccess
end

-- Planar.MachineNameBridge
section
/-!
# Implications between named representatives and low masks

The packet passage assumption is used only to establish comparisons.
Subsequent operations on certificates can use the implications directly.
-/

namespace Planar.Stack.NameAccess
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {v : ∀ i, N i} {U : ∀ i, Finset (V i)}

structure Bridges (a : NameAccess x A P) : Prop where
  graph : Can x (fun i => encode (G i))
  candidate : Can x (fun i => setCode (W i))
  star : Uniform x (fun i => @vertexCode (n i))
    (fun i v => a.sites.subsetCode i ((I i).star v))
  compare : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (v : ∀ j, N (arg j))
    (U Z : ∀ j, Finset (V (arg j))),
    Can y (fun j => x (arg j)) → Can y (fun j => a.names.code (arg j) (v j)) →
    Can y (fun j => a.sites.subsetCode (arg j) (U j)) →
    Can y (fun j => a.sites.subsetCode (arg j) (Z j)) →
    (∀ j, (M (arg j)).Low (K (arg j)) (U j)) →
    (∀ j, (M (arg j)).Low (K (arg j)) (Z j)) →
    (∀ j, U j \ Z j ⊆ (A (arg j)).upper (v j) \ (A (arg j)).lower (v j)) →
    Arrow y (fun j => I (arg j)) (fun j => K (arg j)) (fun j => W (arg j)) U Z

namespace Bridges

def inc (g : a.Bridges) : IncidenceAccess x I K W :=
  ⟨a.sites,g.graph,a.capacity,g.candidate,g.star⟩

theorem pull (g : a.Bridges) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    (a.pull arg hx).Bridges where
  graph := hx.trans (g.graph.reindex arg)
  candidate := hx.trans (g.candidate.reindex arg)
  star := g.star.pull arg hx
  compare := by
    intro Z z f v U B hy
    exact g.compare (arg ∘ f) v U B (hy.trans (hx.reindex f))

theorem ofPackets (a : NameAccess x A P) (b : MedialAccess x M R K W)
    (same : a.sites = b.inc.sites)
    (steps : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (v : ∀ j, N (arg j))
      (hx : Can y (fun j => x (arg j))), Can y (fun j => a.names.code (arg j) (v j)) →
      PacketSteps (b.pull arg hx) (fun j => (A (arg j)).upper (v j) \ (A (arg j)).lower (v j))) :
    a.Bridges where
  graph := b.inc.graph
  candidate := b.inc.candidate
  star := by rw [same]; exact b.inc.star
  compare := by
    intro Y y arg v U Z hx hv hu hz hl hr sub
    let F := fun j => (A (arg j)).upper (v j) \ (A (arg j)).lower (v j)
    have hf : Can y (fun j => a.sites.subsetCode (arg j) (F j)) :=
      (a.sites.pull arg hx).diff (S := fun j => (A (arg j)).upper (v j))
        (T := fun j => (A (arg j)).lower (v j))
        (a.upper.call arg v hx hv) (a.lower.call arg v hx hv)
    rw [same] at hf hu hz
    exact PacketSteps.compare (a := b.pull arg hx) (F := F) (U := U) (Z := Z)
      (steps arg v hx hv) hf hu hz hl hr sub

theorem fromUpper (g : a.Bridges)
    (hv : Can x (fun i => a.names.code i (v i)))
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (low : ∀ i, (M i).Low (K i) (U i)) (sub : ∀ i, U i ⊆ (A i).upper (v i)) :
    Arrow x I K W U (fun i => (A i).rep (v i)) := by
  refine g.compare id v U (fun i => (A i).rep (v i)) (Can.refl x) hv hu
    (a.rep.call id v (Can.refl x) hv) low (fun i => (A i).low _) ?_
  intro i e he
  obtain ⟨hu',hn⟩ := Finset.mem_sdiff.mp he
  exact Finset.mem_sdiff.mpr ⟨sub i hu',fun h => hn ((A i).lower_le (v i) h)⟩

theorem toLower (g : a.Bridges)
    (hv : Can x (fun i => a.names.code i (v i)))
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (low : ∀ i, (M i).Low (K i) (U i)) (sub : ∀ i, (A i).lower (v i) ⊆ U i) :
    Arrow x I K W (fun i => (A i).rep (v i)) U := by
  refine g.compare id v (fun i => (A i).rep (v i)) U (Can.refl x) hv
    (a.rep.call id v (Can.refl x) hv) hu (fun i => (A i).low _) low ?_
  intro i e he
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp he
  exact Finset.mem_sdiff.mpr ⟨(A i).le_upper (v i) ha,fun h => hn (sub i h)⟩

end Bridges
end Planar.Stack.NameAccess
end

-- Planar.MachineMarkedProof
section
/-!
# Access to the clearing certificates of marked names

A lookup operation must return an actual bounded fragment on every
marked entry. The table implementation is separate from the rules that
use lookups to build new fragments.
-/

namespace Planar.Stack.NameAccess
open Planar.Tree Planar.Tree.Medial

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {v : ∀ i, N i} {U : ∀ i, Finset (V i)}
    {S : ∀ i, Finset (N i)}

def Proofs (a : NameAccess x A P) (S : ∀ i, Finset (N i)) : Prop :=
  ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (v : ∀ j, N (arg j)),
    Can y (fun j => x (arg j)) → Can y (fun j => a.names.code (arg j) (v j)) →
    (∀ j, v j ∈ S (arg j)) →
    Clear y (fun j => I (arg j)) (fun j => K (arg j)) (fun j => W (arg j))
      (fun j => (A (arg j)).rep (v j))

namespace Proofs

theorem pull (h : a.Proofs S) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    (a.pull arg hx).Proofs (fun j => S (arg j)) := by
  intro Z z f v hy
  exact h (arg ∘ f) v (hy.trans (hx.reindex f))

theorem get (h : a.Proofs S) (hv : Can x (fun i => a.names.code i (v i)))
    (mem : ∀ i, v i ∈ S i) :
    Clear x I K W (fun i => (A i).rep (v i)) :=
  h id v (Can.refl x) hv mem

theorem empty (a : NameAccess x A P) : a.Proofs (fun _ => ∅) := by
  intro Y y arg v hx hv hm
  let c := fun j : Y => Fragment.star (G (arg j)) ∅ (Nat.zero_le (K (arg j)))
  exact ⟨c,Fragment.start (fun j => G (arg j)) (U := fun _ => ∅)
    (fun j => Nat.zero_le _) (Can.emptySet _),fun j => (Finset.notMem_empty _ (hm j)).elim⟩

theorem direct (h : a.Proofs S) (g : a.Bridges)
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (ok : ∀ i, (A i).Direct (S i) (U i)) : Clear x I K W U := by
  let e := a.names
  let d := a.sites.pull Sigma.fst e.outer
  have ht := d.subset (S := fun u : Σ i, N i => U u.1) (T := fun u => (A u.1).upper u.2)
    (e.lift hu) a.upper
  obtain ⟨m,valid,hm⟩ := e.pick (fun i v => v ∈ S i ∧ U i ⊆ (A i).upper v)
    ((e.has hs).and ht) (fun i => (ok i).2)
  exact (g.fromUpper hm hu (fun i => (ok i).1) (fun i => (valid i).2)).cleared
    (h.get hm (fun i => (valid i).1)) g.inc hu

theorem conflict (h : a.Proofs S) (g : a.Bridges)
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (ok : ∀ i, (A i).Conflict (S i)) : Covers x G K W := by
  obtain ⟨v,hv,hc⟩ := a.conflictWitness hs ok
  have hb := a.bar.call id v (Can.refl x) hc
  exact (h.get hc (fun i => (hv i).1)).conflict
    (h.get hb (fun i => (hv i).2)) g.inc (fun i => (A i).rep_bar _)

theorem admissible (h : a.Proofs S) (g : a.Bridges)
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i)))
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (low : ∀ i, (M i).Low (K i) (U i))
    (ok : ∀ i, (A i).Admissible (S i) (v i) (U i)) :
    Arrow x I K W U (fun i => ((A i).rep (v i))ᶜ) := by
  let e := a.names
  let d := a.sites.pull Sigma.fst e.outer
  have ht := d.subset (S := fun u : Σ i, N i => U u.1) (T := fun u => (A u.1).upper u.2)
    (e.lift hu) a.upper
  have hb := a.bar.call id v (Can.refl x) hv
  have he := e.eq Sigma.fst e.var (e.lift hb)
  obtain ⟨m,valid,hm⟩ := e.pick (fun i z =>
    (z ∈ S i ∨ z = (A i).bar (v i)) ∧ U i ⊆ (A i).upper z)
    (((e.has hs).or he).and ht) ok
  have ha := g.fromUpper hm hu low (fun i => (valid i).2)
  apply Witness.branch (e.member hs hm)
  · let arg := fun i : {j // m j ∈ S j} => i.val
    have hc := h arg (fun i => m (arg i)) (Can.refl _) (hm.reindex arg) (fun i => i.property)
    have hc' := (ha.pull arg (Can.refl _)).cleared hc (g.pull arg (Can.refl _)).inc
      (hu.reindex arg)
    exact hc'.implies (fun i => ((A (arg i)).rep (v (arg i)))ᶜ)
  · let arg := fun i : {j // m j ∉ S j} => i.val
    have eq (i : {j // m j ∉ S j}) :
        (A (arg i)).rep (m (arg i)) = ((A (arg i)).rep (v (arg i)))ᶜ := by
      rw [((valid (arg i)).1.resolve_left i.property),(A (arg i)).rep_bar]
    have h' := ha.pull arg (Can.refl _)
    rw [funext eq] at h'
    exact h'

end Proofs
end Planar.Stack.NameAccess
end

-- Planar.MachineMarkedRules
section
/-!
# Realizing the initialization, cover and fork marking rules
-/

namespace Planar.Stack.NameAccess.Rules
open Planar.Tree Planar.Tree.Medial

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {v : ∀ i, N i} {U : ∀ i, Finset (V i)}
    {S : ∀ i, Finset (N i)}
    {r : a.Rules}

def ForkWitness (r : a.Rules) : Prop :=
  ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (S : ∀ j, Finset (N (arg j))) (v : ∀ j, N (arg j)),
    Can y (fun j => x (arg j)) → Can y (fun j => a.names.subsetCode (arg j) (S j)) →
    Can y (fun j => a.names.code (arg j) (v j)) →
    (∀ j, r.fork (arg j) (S j) (v j) = true) →
    ∃ U Z Q : ∀ j, Finset (V (arg j)),
      Can y (fun j => a.sites.subsetCode (arg j) (U j)) ∧
      Can y (fun j => a.sites.subsetCode (arg j) (Z j)) ∧
      Can y (fun j => a.sites.subsetCode (arg j) (Q j)) ∧
      ∀ j, (A (arg j)).Direct (S j) (U j) ∧ (A (arg j)).Direct (S j) (Z j) ∧
        (M (arg j)).Low (K (arg j)) (Q j) ∧ (A (arg j)).lower (v j) ⊆ Q j ∧
        Q j ⊆ U j ∪ Z j ∧
        ((I (arg j)).boundary (U j) ∪ (I (arg j)).boundary (Z j) ∪
          (I (arg j)).boundary (Q j)).card ≤ K (arg j)

theorem ForkWitness.pull (h : r.ForkWitness) (arg : Y → X)
    (hx : Can y (fun j => x (arg j))) : (r.pull arg hx).ForkWitness := by
  intro Z z f T v hy
  exact h (arg ∘ f) T v (hy.trans (hx.reindex f))

theorem clearFork (hf : r.ForkWitness) (g : a.Bridges)
    (hs : Can x (fun i => a.names.subsetCode i (S i))) (proofs : a.Proofs S)
    (hv : Can x (fun i => a.names.code i (v i)))
    (yes : ∀ i, r.fork i (S i) (v i) = true) :
    Clear x I K W (fun i => (A i).rep (v i)) := by
  obtain ⟨U,Z,Q,hu,hz,hq,ok⟩ := hf id S v (Can.refl x) hs hv yes
  have hc := (proofs.direct g hs hu (fun i => (ok i).1)).fork
    (proofs.direct g hs hz (fun i => (ok i).2.1)) g.inc hu hz hq
    (fun i => (ok i).2.2.2.2.1) (fun i => (ok i).2.2.2.2.2)
  exact (g.toLower hv hq (fun i => (ok i).2.2.1) (fun i => (ok i).2.2.2.1)).cleared
    hc g.inc (a.rep.call id v (Can.refl x) hv)

theorem clearInitial (r : a.Rules) (g : a.Bridges)
    (hv : Can x (fun i => a.names.code i (v i))) (yes : ∀ i, (A i).Initial (v i)) :
    Clear x I K W (fun i => (A i).rep (v i)) := by
  let Z := fun i => r.starts.mask i (v i)
  have hz := r.starts.pick.call id v (Can.refl x) hv
  have small (i : X) : 5 * (M i).order (Z i) + 4 * (R i).mass (W i) (Z i) <
      4 * (K i + 1) :=
    (r.starts.witness i (v i)).2.trans_lt ((r.starts.spec i).iff.mpr (yes i))
  have hl (i : X) : (M i).Low (K i) (Z i) := by
    have := small i
    unfold Low lowLimit
    omega
  have hc := g.inc.easy (R := R) (U := Z) hz (fun i => by
    have := small i
    have := (M i).boundary_le (Z i)
    omega)
  exact (g.toLower hv hz hl (fun i => (r.starts.witness i _).1)).cleared hc g.inc
    (a.rep.call id v (Can.refl x) hv)

variable [∀ i, DecidableEq (N i)]

theorem clearAssigned (r : a.Rules) (g : a.Bridges)
    (hs : Can x (fun i => a.names.subsetCode i (S i))) (proofs : a.Proofs S)
    (hv : Can x (fun i => a.names.code i (v i))) (yes : ∀ i, (P i).Assigned (S i) (v i)) :
    Clear x I K W (fun i => (A i).rep (v i)) := by
  obtain ⟨m,L,_,hl,valid⟩ := r.cuts.choose hs hv yes
  let T := fun i => (joinMasks (L i))ᶜ :: L i
  have ok (i : X) (U : Finset (V i)) (hu : U ∈ T i) :
      (M i).Low (K i) U ∧ (A i).Admissible (S i) (v i) U := by
    obtain ⟨hm,hcov,hk,ha⟩ := valid i
    rcases List.mem_cons.mp hu with rfl | hu
    · have hlow : (M i).Low (K i) (joinMasks (L i)) :=
        ((M i).order_joinMasks _).trans hk
      refine ⟨hlow.compl,m i,hm,?_⟩
      have hh : ((A i).upper (m i))ᶜ ⊆ joinMasks (L i) := by
        rw [← (P i).cover]
        intro e he
        obtain ⟨X,hx,hX⟩ := mem_joinMasks.mp he
        obtain ⟨Y,hy,hY⟩ := hcov X hx
        exact mem_joinMasks.mpr ⟨Y,hy,hY hX⟩
      simpa only [compl_compl] using compl_le_compl hh
    · exact ⟨((M i).order_le_sum hu).trans hk,ha U hu⟩
  have hc := Witness.residual (M := M) g.inc (L := L) hl
    (fun i => (valid i).2.2.1.trans (lowLimit_le _))
  refine hc.collapse g.inc ((a.sites.compl (a.sites.joinMasks hl)).pair hl)
    (a.sites.compl (a.rep.call id v (Can.refl x) hv)) ?_
  intro Y y arg U hx hu mem
  exact Proofs.admissible (a := a.pull arg hx) (S := fun j => S (arg j))
    (v := fun j => v (arg j)) (U := U) (proofs.pull arg hx) (g.pull arg hx)
    (hx.trans (hs.reindex arg)) (hx.trans (hv.reindex arg)) hu
    (fun j => (ok _ _ (mem j)).1) (fun j => (ok _ _ (mem j)).2)

end Planar.Stack.NameAccess.Rules
end

-- Planar.MachineMarkedStep
section
/-!
# One simultaneous marking step with certificates
-/

namespace Planar.Stack.NameAccess.Rules
open Planar.Tree

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {v : ∀ i, N i} {U : ∀ i, Finset (V i)}
    {S : ∀ i, Finset (N i)}
    [∀ i, DecidableEq (N i)] {r : a.Rules}

theorem assignedOrFork (hf : r.ForkWitness) (g : a.Bridges)
    (hs : Can x (fun i => a.names.subsetCode i (S i))) (proofs : a.Proofs S)
    (hv : Can x (fun i => a.names.code i (v i)))
    (yes : ∀ i, (P i).Assigned (S i) (v i) ∨ r.fork i (S i) (v i) = true) :
    Clear x I K W (fun i => (A i).rep (v i)) := by
  let p := fun i => (P i).Assigned (S i) (v i)
  apply Witness.branch (r.cuts.assigned hs hv)
  · let arg := fun i : {j // p j} => i.val
    exact (r.pull arg (Can.refl _)).clearAssigned (S := fun i => S (arg i))
      (v := fun i => v (arg i)) (g.pull arg (Can.refl _)) (hs.reindex arg)
      (proofs.pull arg (Can.refl _)) (hv.reindex arg) (fun i => i.property)
  · let arg := fun i : {j // ¬p j} => i.val
    exact clearFork (r := r.pull arg (Can.refl _)) (S := fun i => S (arg i))
      (v := fun i => v (arg i)) (hf.pull arg (Can.refl _)) (g.pull arg (Can.refl _))
      (hs.reindex arg) (proofs.pull arg (Can.refl _)) (hv.reindex arg)
      (fun i => (yes (arg i)).resolve_left i.property)

theorem fresh (hf : r.ForkWitness) (g : a.Bridges)
    (hs : Can x (fun i => a.names.subsetCode i (S i))) (proofs : a.Proofs S)
    (hv : Can x (fun i => a.names.code i (v i))) (yes : ∀ i, r.test i (S i) (v i) = true) :
    Clear x I K W (fun i => (A i).rep (v i)) := by
  let p := fun i => (A i).Initial (v i)
  apply Witness.branch (r.initial hv)
  · let arg := fun i : {j // p j} => i.val
    exact (r.pull arg (Can.refl _)).clearInitial (v := fun i => v (arg i))
      (g.pull arg (Can.refl _)) (hv.reindex arg) (fun i => i.property)
  · let arg := fun i : {j // ¬p j} => i.val
    refine assignedOrFork (r := r.pull arg (Can.refl _)) (S := fun i => S (arg i))
      (v := fun i => v (arg i)) (hf.pull arg (Can.refl _)) (g.pull arg (Can.refl _))
      (hs.reindex arg) (proofs.pull arg (Can.refl _)) (hv.reindex arg) ?_
    intro i
    rcases (r.test_iff _ _ _).mp (yes (arg i)) with h | h
    · exact .inl (h.resolve_left i.property)
    · exact .inr h

variable [∀ i, Fintype (N i)]

theorem memberProof (hf : r.ForkWitness) (g : a.Bridges)
    (hs : Can x (fun i => a.names.subsetCode i (S i))) (proofs : a.Proofs S)
    (hv : Can x (fun i => a.names.code i (v i)))
    (yes : ∀ i, v i ∈ Marking.step (r.test i) (S i)) :
    Clear x I K W (fun i => (A i).rep (v i)) := by
  let p := fun i => v i ∈ S i
  apply Witness.branch (a.names.member hs hv)
  · let arg := fun i : {j // p j} => i.val
    exact proofs arg (fun i => v (arg i)) (Can.refl _) (hv.reindex arg) (fun i => i.property)
  · let arg := fun i : {j // ¬p j} => i.val
    exact fresh (r := r.pull arg (Can.refl _)) (S := fun i => S (arg i))
      (v := fun i => v (arg i)) (hf.pull arg (Can.refl _)) (g.pull arg (Can.refl _))
      (hs.reindex arg) (proofs.pull arg (Can.refl _)) (hv.reindex arg)
      (fun i => (Finset.mem_filter.mp
        ((Finset.mem_union.mp (yes (arg i))).resolve_left i.property)).2)

theorem step (hf : r.ForkWitness) (g : a.Bridges)
    (hs : Can x (fun i => a.names.subsetCode i (S i))) (proofs : a.Proofs S) :
    a.Proofs (fun i => Marking.step (r.test i) (S i)) := by
  intro Y y arg v hx hv hm
  exact memberProof (r := r.pull arg hx) (S := fun j => S (arg j)) (v := v)
    (hf.pull arg hx) (g.pull arg hx) (hx.trans (hs.reindex arg)) (proofs.pull arg hx) hv hm

end Planar.Stack.NameAccess.Rules
end

-- Planar.MachineMarkedState
section
/-!
# A bounded table of clearing certificates

The table contains the marked subset and one fragment per name. For
unmarked names a fixed trivial fragment is sufficient. The code stores
the name alongside the fragment, allowing lookups by equality.
-/

namespace Planar.Stack
open Planar.Tree

section
variable {m k : ℕ} {α T : Type} [DecidableEq α] [Fintype α]
    {g : SimpleGraph (Fin m)} {J : Incidence g α} {M : Medial J}
    {R : J.Representatives} {w : Finset (Fin m)}

structure Marks (A : M.Names R k w T) where
  marked : Finset T
  value : T → Fragment g k
  sound : ∀ v ∈ marked, (value v).Allows (J.Allowed w [(A.rep v)ᶜ])

end

namespace NameAccess

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {v : ∀ i, N i} {U : ∀ i, Finset (V i)}
    {S : ∀ i, Finset (N i)}
    {b : ∀ i, Marks (A i)}

noncomputable def record (a : NameAccess x A P) (i : X) (s : Marks (A i)) (v : N i) :=
  pair (a.names.code i v) (s.value v).code

noncomputable def markCode (a : NameAccess x A P) (i : X) (s : Marks (A i)) :=
  pair (a.names.subsetCode i s.marked) (pack (a.record i s) (a.names.rows i))

open Planar.Stack.Bound in
theorem markSpace (g : a.Bridges) :
    ∃ q : Bound, ∀ i b, (a.markCode i b).length ≤ q (x i).length := by
  obtain ⟨p,hp⟩ := a.names.listed.length
  obtain ⟨q,hq⟩ := Fragment.space G K g.inc.order
  refine ⟨2 * p + p * (2 * (2 * p + q + 1) + 1) + 1,?_⟩
  intro i b
  let k := (x i).length
  have hc : ∀ v ∈ a.names.rows i, (a.record i b v).length ≤ 2 * p k + q k + 1 := by
    intro v hv
    rw [record,length_pair]
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _
      ((Pack.member _ hv).trans (hp i))) (hq i _))
  have hl := (Pack.length_le _ _).trans (hp i)
  have ht := (Pack.upper _ _ _ hc).trans (Nat.mul_le_mul_right _ hl)
  have hs := (a.names.table_le i (fun v => v ∈ b.marked)).trans (hp i)
  rw [markCode,length_pair]
  exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _ hs) ht)

theorem marked (hb : Can x (fun i => a.markCode i (b i))) :
    Can x (fun i => a.names.subsetCode i (b i).marked) := by
  unfold markCode at hb
  exact hb.fst

theorem fetch (hb : Can x (fun i => a.markCode i (b i)))
    (hv : Can x (fun i => a.names.code i (v i))) :
    Can x (fun i => ((b i).value (v i)).code) := by
  let l := a.names.rows
  let f := fun i => a.record i (b i)
  have hc := Can.item x f l
  unfold f record at hc
  have he := a.names.eq (fun e : Entry l => e.arg) (a := fun e => e.val)
    (b := fun e => v e.arg) hc.fst (hv.inEntry f l)
  unfold markCode at hb
  obtain ⟨z,ok,hz⟩ := hb.snd.chooseEntry (fun i u => u = v i) he
    (fun i => ⟨_,a.names.covers i (v i),rfl⟩)
  unfold record at hz
  exact hz.snd.congr (by intro i; rw [(ok i).2])

theorem lookup (hb : Can x (fun i => a.markCode i (b i))) :
    a.Proofs (fun i => (b i).marked) := by
  intro Y y arg v hx hv hm
  exact ⟨fun j => (b (arg j)).value (v j),
    fetch (a := a.pull arg hx) (b := fun j => b (arg j)) (v := v)
      (hx.trans (hb.reindex arg)) hv,
    fun j => (b (arg j)).sound _ (hm j)⟩

theorem Proofs.entry (h : a.Proofs S) (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i))) :
    Produces x (fun i => @Fragment.code _ (K i) (G i)) (fun i c =>
      v i ∈ S i → c.Allows ((I i).Allowed (W i) [((A i).rep (v i))ᶜ])) := by
  apply Produces.branch (a.names.member hs hv)
  · let arg := fun i : {j // v j ∈ S j} => i.val
    obtain ⟨c,hc,ok⟩ := h arg (fun i => v (arg i)) (Can.refl _) (hv.reindex arg)
      (fun i => i.property)
    exact ⟨c,hc,fun i _ => ok i⟩
  · let arg := fun i : {j // v j ∉ S j} => i.val
    exact ⟨fun i => Fragment.star (G (arg i)) ∅ (Nat.zero_le (K (arg i))),
      Fragment.start (fun i => G (arg i)) (U := fun _ => ∅) (fun _ => Nat.zero_le _)
        (Can.emptySet _),fun i hm => (i.property hm).elim⟩

theorem Proofs.encode (h : a.Proofs S) (hs : Can x (fun i => a.names.subsetCode i (S i))) :
    Produces x a.markCode (fun i c => c.marked = S i) := by
  let d := a.names
  obtain ⟨f,hf,ok⟩ := Proofs.entry (a := a.pull Sigma.fst d.outer)
    (S := fun u => S u.1) (v := Sigma.snd) (h.pull Sigma.fst d.outer) (d.lift hs) d.var
  let b := fun i => (⟨S i,fun v => f ⟨i,v⟩,fun v => ok ⟨i,v⟩⟩ : Marks (A i))
  have ho := (d.var.pair hf).reindex (fun e : Entry d.rows => (⟨e.arg,e.val⟩ : Σ i, N i))
  have ht := d.listed.mapList (B := N) (fun i => a.record i (b i)) (fun _ => id) ho
  exact ⟨b,hs.pair (ht.congr (fun _ => by rw [List.map_id])),fun _ => rfl⟩

end NameAccess
end Planar.Stack
end
