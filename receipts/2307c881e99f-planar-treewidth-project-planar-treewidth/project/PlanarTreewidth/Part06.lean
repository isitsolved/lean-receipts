import PlanarTreewidth.Part05

/-!
# Polynomial cuts and flow
-/

set_option linter.unusedSectionVars false

-- Planar.MachineDomainSet
section
/-!
# Finite sets on arbitrary polynomial domains

The order of the domain fixes the representation of a set. No intrinsic
ordering on the underlying sites or names is needed.
-/

namespace Planar.Stack.Domain
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {A : X → Type}
    {S T : ∀ i, Finset (A i)} {a : ∀ i, A i} (d : Domain x A)

theorem memberOf (arg : Y → X) {S : ∀ j, Finset (A (arg j))} {a : ∀ j, A (arg j)}
    (hs : Can y (fun j => d.subsetCode (arg j) (S j)))
    (ha : Can y (fun j => d.code (arg j) (a j))) : Decides y (fun j => a j ∈ S j) :=
  d.lookup (arg := arg) (p := fun j b => b ∈ S j) (a := a) hs ha

theorem member (hs : Can x (fun i => d.subsetCode i (S i))) (ha : Can x (fun i => d.code i (a i))) :
    Decides x (fun i => a i ∈ S i) :=
  d.memberOf id (a := a) (S := S) hs ha

theorem has (hs : Can x (fun i => d.subsetCode i (S i))) :
    Decides d.bind (fun u => u.2 ∈ S u.1) :=
  (d.table_iff (fun i b => b ∈ S i)).mp hs

theorem collectSet (S : ∀ i, Finset (A i)) (test : Decides d.bind (fun u => u.2 ∈ S u.1)) :
    Can x (fun i => d.subsetCode i (S i)) :=
  d.collect (fun i a => a ∈ S i) test

theorem eqSet (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) : Decides x (fun i => S i = T i) :=
  Decides.eq d.subsetCode_injective hs ht

theorem subset (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) : Decides x (fun i => S i ⊆ T i) :=
  (d.all (fun i a => a ∈ S i → a ∈ T i) ((d.has hs).imp (d.has ht))).congr
    (fun _ => ⟨fun h _ => h _, fun h _ hm => h hm⟩)

theorem disjoint (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) : Decides x (fun i => Disjoint (S i) (T i)) :=
  (d.all (fun i a => a ∈ S i → a ∉ T i) ((d.has hs).imp (d.has ht).neg)).congr
    (fun _ => ⟨fun h => Finset.disjoint_left.mpr (fun _ => h _),
      fun h _ hm => Finset.disjoint_left.mp h hm⟩)

theorem emptySet : Can x (fun i => d.subsetCode i ∅) :=
  d.collectSet _ ((Decides.const _ False).congr (by intro i; simp))

theorem singleton (ha : Can x (fun i => d.code i (a i))) :
    Can x (fun i => d.subsetCode i {a i}) :=
  d.collectSet _ ((d.eq Sigma.fst d.var (d.lift ha)).congr (by intro i; simp))

theorem card (hs : Can x (fun i => d.subsetCode i (S i))) : Can x (fun i => unary (S i).card) := by
  apply (d.countRows (fun i a => a ∈ S i) (d.has hs)).congr
  intro i
  have he : (d.selected i (fun a => a ∈ S i)).toFinset = S i := by ext a; simp
  rw [← List.toFinset_card_of_nodup (d.selected_nodup i _),he]

theorem univSet [∀ i, Fintype (A i)] : Can x (fun i => d.subsetCode i Finset.univ) :=
  d.collectSet _ ((Decides.const _ True).congr (by intro i; simp))

include d in
theorem count [∀ i, Fintype (A i)] : Can x (fun i => unary (Fintype.card (A i))) := by
  simpa only [Finset.card_univ] using d.card d.univSet

variable [∀ i, DecidableEq (A i)]

theorem union (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) :
    Can x (fun i => d.subsetCode i (S i ∪ T i)) :=
  d.collectSet _ (((d.has hs).or (d.has ht)).congr (by intro i; simp))

theorem inter (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) :
    Can x (fun i => d.subsetCode i (S i ∩ T i)) :=
  d.collectSet _ (((d.has hs).and (d.has ht)).congr (by intro i; simp))

theorem diff (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) :
    Can x (fun i => d.subsetCode i (S i \ T i)) :=
  d.collectSet _ (((d.has hs).and (d.has ht).neg).congr (by intro i; simp))

theorem compl [∀ i, Fintype (A i)] (hs : Can x (fun i => d.subsetCode i (S i))) :
    Can x (fun i => d.subsetCode i (S i)ᶜ) :=
  d.collectSet _ ((d.has hs).neg.congr (by intro i; simp))

theorem insert (ha : Can x (fun i => d.code i (a i)))
    (hs : Can x (fun i => d.subsetCode i (S i))) :
    Can x (fun i => d.subsetCode i (Insert.insert (a i) (S i))) :=
  d.collectSet _ (((d.eq Sigma.fst d.var (d.lift ha)).or (d.has hs)).congr (by intro i; simp))

end Planar.Stack.Domain
end

-- Planar.MachineBag
section
/-!
# Names of bags of bounded size

For a fixed capacity `K`, a bag name is a tuple of `K` optional
vertices. Repetitions and unused slots are harmless. Every small bag
has a name. The enumeration is a fixed iterated Cartesian product, so
the program and its polynomial may depend on `K`.
-/

namespace Planar.Stack
variable {X α : Type} {x : X → Word} {A : X → Type} {n : X → ℕ}

def optionCode (f : α → Word) : Option α → Word
  | none => []
  | some a => true :: f a

theorem optionCode_injective {f : α → Word} (h : Function.Injective f) :
    Function.Injective (optionCode f) := by
  intro u v e
  cases u <;> cases v <;> simp [optionCode, h.eq_iff] at e ⊢
  exact e

def Domain.option (d : Domain x A) : Domain x (fun i => Option (A i)) where
  code := fun i => optionCode (d.code i)
  inj := fun i => optionCode_injective (d.inj i)
  rows := fun i => none :: (d.rows i).map some
  covers := by
    intro i a
    cases a <;> simp [d.covers]
  nodup := by
    intro i
    apply List.nodup_cons.mpr
    exact ⟨by simp, (d.nodup i).map (Option.some_injective _)⟩
  listed := by
    have h := d.listed.mapList (B := fun i => Option (A i))
      (fun i => optionCode (d.code i)) (fun _ => some)
      ((Can.item x d.code d.rows).cons true)
    exact (Can.const x []).pair h

def Domain.unit (x : X → Word) : Domain x (fun _ => Unit) where
  code := fun _ _ => []
  inj := fun _ _ _ _ => Subsingleton.elim _ _
  rows := fun _ => [()]
  covers := by simp
  nodup := by simp
  listed := Can.const _ [false]

namespace Bag

def Name : ℕ → ℕ → Type
  | 0, _ => Unit
  | k + 1, m => Option (Fin m) × Name k m

def empty : (k m : ℕ) → Name k m
  | 0, _ => ()
  | k + 1, m => (none, empty k m)

def add {m : ℕ} (a : Option (Fin m)) (S : Finset (Fin m)) : Finset (Fin m) :=
  a.elim S (fun v => insert v S)

theorem mem_add {m : ℕ} (a : Option (Fin m)) (S : Finset (Fin m)) (v : Fin m) :
    v ∈ add a S ↔ a = some v ∨ v ∈ S := by
  cases a <;> simp [add, eq_comm]

def value : (k : ℕ) → {m : ℕ} → Name k m → Finset (Fin m)
  | 0, _, _ => ∅
  | k + 1, _, a => add a.1 (value k a.2)

def code : (k : ℕ) → {m : ℕ} → Name k m → Word
  | 0, _, _ => []
  | k + 1, _, a => pair (optionCode vertexCode a.1) (code k a.2)

@[simp] theorem value_empty (k m : ℕ) : value k (empty k m) = ∅ := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem size (k : ℕ) {m : ℕ} (a : Name k m) : (value k a).card ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change Option (Fin m) × Name k m at a
    rcases a with ⟨_ | v, b⟩
    · exact Nat.le_succ_of_le (ih b)
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih b))

theorem covers (k : ℕ) {m : ℕ} (S : Finset (Fin m)) (h : S.card ≤ k) :
    ∃ a : Name k m, value k a = S := by
  induction k generalizing S with
  | zero => exact ⟨(), (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)).symm⟩
  | succ k ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨v, hv⟩ := hn
      obtain ⟨b, hb⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
      refine ⟨(some v, b), ?_⟩
      change insert v (value k b) = S
      rw [hb, Finset.insert_erase hv]
    · exact ⟨empty _ _, (value_empty _ _).trans (Finset.not_nonempty_iff_eq_empty.mp hn).symm⟩

def domain (hn : Can x (fun i => unary (n i))) : (k : ℕ) → Domain x (fun i => Name k (n i))
  | 0 => Domain.unit x
  | k + 1 => (Domain.fin hn).option.product (domain hn k)

@[simp] theorem domain_code (hn : Can x (fun i => unary (n i))) (k : ℕ) (i : X)
    (a : Name k (n i)) : (domain hn k).code i a = code k a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change pair (optionCode vertexCode a.1) ((domain hn k).code i a.2) = _
    rw [ih]
    rfl

theorem can_empty (k : ℕ) (n : X → ℕ) :
    Can x (fun i => code k (empty k (n i))) := by
  induction k with
  | zero => exact Can.const x []
  | succ k ih => exact (Can.const x []).pair ih

theorem can_add {a : ∀ i, Option (Fin (n i))} {S : ∀ i, Finset (Fin (n i))}
    (hn : Can x (fun i => unary (n i)))
    (ha : Can x (fun i => optionCode vertexCode (a i))) (hS : Can x (fun i => setCode (S i))) :
    Can x (fun i => setCode (add (a i) (S i))) := by
  apply hn.collect
  have eq : Decides (bindV x n) (fun u => a u.1 = some u.2) := by
    have hv : Can (bindV x n) (fun u => optionCode vertexCode (some u.2)) :=
      (Can.varV x n).cons true
    exact ((ha.liftV n).eq hv).decides
      (by intro u; simp [(optionCode_injective vertexCode_injective).eq_iff])
  exact (eq.or ((hS.liftV n).memSet (Can.varV x n))).congr (fun _ => (mem_add _ _ _).symm)

theorem can_value (k : ℕ) (hn : Can x (fun i => unary (n i))) (a : ∀ i, Name k (n i))
    (ha : Can x (fun i => code k (a i))) : Can x (fun i => setCode (value k (a i))) := by
  induction k with
  | zero => exact Can.emptySet n
  | succ k ih =>
    have h : Can x (fun i => pair (optionCode vertexCode (a i).1) (code k (a i).2)) := ha
    exact can_add hn (a := fun i => (a i).1) h.fst (ih (fun i => (a i).2) h.snd)

end Bag
end Planar.Stack
end

-- Planar.MachineOption
section
/-!
# Optional names and Boolean coordinates of polynomial domains
-/

namespace Planar.Stack
variable {X : Type}

namespace Domain

def bool (x : X → Word) : Domain x (fun _ => Bool) where
  code := fun _ b => [b]
  inj := fun _ _ _ h => (List.cons.inj h).1
  rows := fun _ => [false,true]
  covers := by intro i b; cases b <;> simp
  nodup := by intro i; simp
  listed := Can.const _ _

end Domain
end Planar.Stack
end

-- Planar.MachineCutEffective
section
/-!
# Effective networks

The source and sink, and both endpoints and the activation test for
an arbitrary arc, are polynomial-time computable. Reachability is then
computable after reversing any supplied set of arcs and restricting to
any supplied subset of the labels.
-/

namespace Planar.Stack.Cut
open Relation
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V A : X → Type}
    {D : Domain x V} {E : Domain x A} {N : ∀ i, Network (V i) (A i)}

structure Effective (D : Domain x V) (E : Domain x A)
    (N : ∀ i, Network (V i) (A i)) : Prop where
  src : Can x (fun i => D.code i (N i).src)
  dst : Can x (fun i => D.code i (N i).dst)
  tail : Can E.bind (fun e => D.code e.1 ((N e.1).tail e.2))
  head : Can E.bind (fun e => D.code e.1 ((N e.1).head e.2))
  active : Decides E.bind (fun e => (N e.1).active e.2)

namespace Effective

theorem pull (h : Effective D E N) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Effective (D.pull arg hx) (E.pull arg hx) (fun j => N (arg j)) := by
  let e := E.pull arg hx
  let a := fun u : Σ j, A (arg j) => arg u.1
  have hh := e.lift hx
  exact ⟨hx.trans (h.src.reindex arg), hx.trans (h.dst.reindex arg),
    E.fetch h.tail a Sigma.snd hh e.var, E.fetch h.head a Sigma.snd hh e.var,
    E.ask (fun i => (N i).active) h.active a Sigma.snd hh e.var⟩

theorem activeTable (h : Effective D E N) : Can x (fun i => E.table i (N i).active) :=
  E.collect _ h.active

variable {f M : ∀ i, A i → Prop}

theorem fromV (h : Effective D E N) (hf : Can x (fun i => E.table i (f i))) :
    Can E.bind (fun e => D.code e.1 ((N e.1).fromV (f e.1) e.2)) := by
  apply (((E.table_iff f).mp hf).ite h.head h.tail).congr
  intro e
  rw [Network.fromV, apply_ite (D.code e.1)]

theorem toV (h : Effective D E N) (hf : Can x (fun i => E.table i (f i))) :
    Can E.bind (fun e => D.code e.1 ((N e.1).toV (f e.1) e.2)) := by
  apply (((E.table_iff f).mp hf).ite h.tail h.head).congr
  intro e
  rw [Network.toV, apply_ite (D.code e.1)]

theorem arc (h : Effective D E N) (hf : Can x (fun i => E.table i (f i)))
    (hm : Can x (fun i => E.table i (M i))) :
    Decides (D.product D).bind (fun u =>
      Arc ((N u.1).fromV (f u.1)) ((N u.1).toV (f u.1)) (M u.1) u.2.1 u.2.2) := by
  let v := D.product D
  let e := E.pull Sigma.fst v.outer
  let arg := fun u : Σ j : (Σ i, V i × V i), A j.1 => u.1.1
  have huv := D.pairVar D
  have hx := e.lift v.outer
  have ht := E.fetch (h.fromV hf) arg Sigma.snd hx e.var
  have hh := E.fetch (h.toV hf) arg Sigma.snd hx e.var
  have hm' := E.ask M ((E.table_iff M).mp hm) arg Sigma.snd hx e.var
  apply e.ex
  exact hm'.and ((D.eq arg ht (e.lift huv.fst)).and (D.eq arg hh (e.lift huv.snd)))

theorem route (h : Effective D E N) (hf : Can x (fun i => E.table i (f i)))
    (hm : Can x (fun i => E.table i (M i))) :
    Decides x (fun i => (N i).Route (f i) (M i)) :=
  D.reachable (fun i => Arc ((N i).fromV (f i)) ((N i).toV (f i)) (M i))
    (fun i => (N i).src) (fun i => (N i).dst) h.src h.dst (h.arc hf hm)

end Effective
end Planar.Stack.Cut
end

-- Planar.MachineCutProgram
section
/-!
# Compiling the arc-reversal algorithm

A sequential scan greedily deletes redundant arcs. The resulting trail
can be used both for flow augmentation and for extracting a path from
an integral flow. With one round per arc label the final orientation
describes the full set of minimum cuts.
-/

namespace Planar.Stack
open scoped Classical
variable {X : Type} {x : X → Word} {A V : X → Type}

theorem Domain.removeOne (d : Domain x A) {p : ∀ i, A i → Prop} {a : ∀ i, A i}
    (hp : Can x (fun i => d.table i (p i))) (ha : Can x (fun i => d.code i (a i))) :
    Can x (fun i => d.table i (Cut.Network.remove (p i) (a i))) := by
  apply d.collect
  exact ((d.table_iff p).mp hp).and (d.eq Sigma.fst d.var (d.lift ha)).neg

theorem Domain.toggle (d : Domain x A) {p q : ∀ i, A i → Prop}
    (hp : Can x (fun i => d.table i (p i))) (hq : Can x (fun i => d.table i (q i))) :
    Can x (fun i => d.table i (Cut.Network.flip (p i) (q i))) := by
  apply d.collect
  exact (((d.table_iff p).mp hp).iff ((d.table_iff q).mp hq)).neg

namespace Cut.Effective
variable {D : Domain x V} {E : Domain x A} {N : ∀ i, Network (V i) (A i)}
    {f M : ∀ i, A i → Prop}

theorem trim (h : Effective D E N) (hf : Can x (fun i => E.table i (f i))) :
    Can E.updateWord (fun u => E.table u.arg ((N u.arg).trim (f u.arg) u.old u.cell)) := by
  let e := E.pull Update.arg E.updateOuter
  have hn := h.pull Update.arg E.updateOuter
  have h₀ := E.updateOuter.trans (hf.reindex Update.arg)
  have he := e.removeOne (p := Update.old) (a := Update.cell) E.updateOld E.updateCell
  have hr := hn.route (f := fun u : Update A => f u.arg)
    (M := fun u : Update A => Network.remove u.old u.cell)
    h₀ he
  apply (hr.ite he E.updateOld).congr
  intro u
  rw [Network.trim, apply_ite (E.table u.arg)]
  rfl

theorem reduce (h : Effective D E N) (hf : Can x (fun i => E.table i (f i)))
    (hm : Can x (fun i => E.table i (M i))) :
    Can x (fun i => E.table i ((N i).reduce (f i) (E.rows i) (M i))) :=
  E.fold M (fun i => (N i).trim (f i)) hm (h.trim hf)

theorem chosen (h : Effective D E N) (hf : Can x (fun i => E.table i (f i))) :
    Can x (fun i => E.table i ((N i).chosen (f i) (E.rows i))) :=
  h.reduce hf h.activeTable

theorem augment (h : Effective D E N) (hf : Can x (fun i => E.table i (f i))) :
    Can x (fun i => E.table i ((N i).augment (E.rows i) (f i))) := by
  have hr := h.route hf h.activeTable
  have hs := E.toggle hf (h.chosen hf)
  apply (hr.ite hs hf).congr
  intro i
  rw [Network.augment, apply_ite (E.table i)]

theorem final (h : Effective D E N) :
    Can x (fun i => E.table i ((N i).final (E.rows i))) := by
  apply E.iterateTables (fun _ _ => False) (fun i => (N i).augment (E.rows i))
    E.listed.listLength E.empty
  exact (h.pull Update.arg E.updateOuter).augment (f := Update.old) E.updateOld

theorem side (h : Effective D E N) :
    Can x (fun i => D.table i ((N i).side (E.rows i))) :=
  D.reach _ (fun i => (N i).src) h.src (h.arc h.final h.activeTable)

end Cut.Effective
end Planar.Stack
end

-- Planar.MachineFlowProgram
section
/-!
# Compiling the two-route construction
-/

namespace Planar.Stack.Cut.Effective
variable {X : Type} {x : X → Word} {A V : X → Type}
    {D : Domain x V} {E : Domain x A} {N : ∀ i, Network (V i) (A i)}

theorem narrow (h : Effective D E N) {f : ∀ i, A i → Prop}
    (hf : Can x (fun i => E.table i (f i))) :
    Effective D E (fun i => (N i).narrow (f i)) :=
  ⟨h.src, h.dst, h.tail, h.head, h.active.and ((E.table_iff f).mp hf)⟩

theorem first (h : Effective D E N) :
    Can x (fun i => E.table i ((N i).first (E.rows i))) :=
  (h.narrow h.final).chosen E.empty

theorem second (h : Effective D E N) :
    Can x (fun i => E.table i ((N i).second (E.rows i))) := by
  apply E.collect
  exact ((E.table_iff _).mp h.final).and ((E.table_iff _).mp h.first).neg

end Planar.Stack.Cut.Effective
end

-- Planar.TreeWalk
section
/-!
# Connected sets in trees

We prove the first-node property used by the fixed-width test in §2 of
`algorithm/polynomial-table/planar-polynomial.tex`. The basic walk lemmas
are adapted from Tom C. van der Zanden's
`SubgraphReconfiguration/Std/TreeDecomposition.lean`.
-/

namespace SimpleGraph

variable {α β : Type*} {G : SimpleGraph α} {T : SimpleGraph β}

/-- Lift a walk in an induced graph to the ambient graph. -/
lemma Walk.exists_of_induce {s : Set α} {x y : s}
    (q : (G.induce s).Walk x y) : ∃ p : G.Walk x.1 y.1, ∀ z ∈ p.support, z ∈ s := by
  induction q with
  | nil => exact ⟨Walk.nil, by simp⟩
  | @cons a b c h q ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Walk.cons (induce_adj.mp h) p, ?_⟩
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact a.2
    · exact hp z hz

/-- Connectivity of an induced subgraph, using ambient walks. -/
lemma induce_connected_iff_walks {s : Set α} :
    (G.induce s).Connected ↔
      s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, ∃ p : G.Walk a b, ∀ z ∈ p.support, z ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨x, hx⟩⟩ := h.nonempty
    refine ⟨⟨x, hx⟩, ?_⟩
    intro a ha b hb
    obtain ⟨q⟩ := h.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    exact Walk.exists_of_induce q
  · rintro ⟨⟨x, hx⟩, h⟩
    have : Nonempty s := ⟨⟨x, hx⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨p, hp⟩ := h a.1 a.2 b.1 b.2
    exact ⟨p.induce s hp⟩

/-- The image of a connected induced subgraph under a homomorphism is connected. -/
lemma induce_connected_image (f : G →g T) {s : Set α} (h : (G.induce s).Connected) :
    (T.induce (f '' s)).Connected := by
  rw [induce_connected_iff_walks] at h ⊢
  obtain ⟨hne, hw⟩ := h
  refine ⟨hne.image f, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨p, hp⟩ := hw a ha b hb
  refine ⟨p.map f, ?_⟩
  intro z hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨y, hp y hy, rfl⟩

/-- A walk avoiding either endpoint of an edge survives deletion of the edge. -/
lemma Walk.reachable_delete_of_avoids {a b u v : α} (p : G.Walk a b)
    (h : u ∉ p.support ∨ v ∉ p.support) :
    (G.deleteEdges {s(u, v)}).Reachable a b := by
  induction p with
  | nil => exact .refl _
  | @cons a b c hab q ih =>
    rw [Walk.support_cons, List.mem_cons, List.mem_cons] at h
    refine (Adj.reachable ?_).trans (ih (by tauto))
    rw [deleteEdges_adj]
    refine ⟨hab, ?_⟩
    rw [Set.mem_singleton_iff]
    intro he
    have hb : b ∈ q.support := q.start_mem_support
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hb] at h

/-- From any node outside a connected set of tree nodes, all walks into
that set pass through a common first node. The same holds inside the set. -/
lemma IsTree.exists_gate {s : Set β} (ht : T.IsTree) (hs : (T.induce s).Connected)
    (r : β) : ∃ t ∈ s, ∀ x ∈ s, ∀ q : T.Walk r x, t ∈ q.support := by
  obtain ⟨⟨z, hz⟩, paths⟩ := induce_connected_iff_walks.mp hs
  obtain ⟨p⟩ := ht.connected.preconnected r z
  induction p with
  | nil => exact ⟨_, hz, fun x _ q => q.start_mem_support⟩
  | @cons a b c hab p ih =>
    by_cases ha : a ∈ s
    · exact ⟨a, ha, fun x _ q => q.start_mem_support⟩
    obtain ⟨t, hs', hgate⟩ := ih hz
    refine ⟨t, hs', fun x hx q => ?_⟩
    have h := hgate x hx (Walk.cons hab.symm q)
    rw [Walk.support_cons, List.mem_cons] at h
    rcases h with rfl | h
    · by_contra hq
      obtain ⟨p', hp'⟩ := paths x hx _ hs'
      have havoid : a ∉ p'.support := fun hmem => ha (hp' _ hmem)
      exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hab)
        ((q.reachable_delete_of_avoids (.inr hq)).trans
          (p'.reachable_delete_of_avoids (.inl havoid)))
    · exact h

/-- The union of connected sets indexed by a connected graph is connected
if sets indexed by adjacent vertices overlap. -/
lemma connected_union_along {C : Set α} (hC : (G.induce C).Connected) (f : α → Set β)
    (hc : ∀ a ∈ C, (T.induce (f a)).Connected)
    (he : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → ∃ t, t ∈ f a ∧ t ∈ f b) :
    (T.induce {t | ∃ a ∈ C, t ∈ f a}).Connected := by
  let S := {t | ∃ a ∈ C, t ∈ f a}
  have localPath (a : C) (i j : S) (hi : i.val ∈ f a.val) (hj : j.val ∈ f a.val) :
      (T.induce S).Reachable i j := by
    have hsub : f a.val ⊆ S := fun _ h => ⟨_, a.property, h⟩
    exact ((hc _ a.property).preconnected ⟨_, hi⟩ ⟨_, hj⟩).map
      (T.induceHomOfLE hsub).toHom
  obtain ⟨⟨a, ha⟩⟩ := hC.nonempty
  obtain ⟨⟨t, ht⟩⟩ := (hc a ha).nonempty
  have : Nonempty S := ⟨⟨t, a, ha, ht⟩⟩
  change (T.induce S).Connected
  refine ⟨fun i j => ?_⟩
  obtain ⟨u, hu, hi⟩ := i.property
  obtain ⟨v, hv, hj⟩ := j.property
  have aux {x y : C} (p : (G.induce C).Walk x y)
      (i : S) (hi : i.val ∈ f x.val) (hj : j.val ∈ f y.val) :
      (T.induce S).Reachable i j := by
    induction p generalizing i with
    | nil => exact localPath _ i j hi hj
    | @cons x y z hxy p ih =>
      obtain ⟨w, hw, hw'⟩ := he _ x.property _ y.property (induce_adj.mp hxy)
      let k : S := ⟨w, x.val, x.property, hw⟩
      exact (localPath x i k hi hw).trans (ih k hw' hj)
  obtain ⟨p⟩ := hC.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  exact aux p i hi hj

end SimpleGraph
end

-- Planar.TreePiece
section
/-!
# Rooted decompositions of induced pieces

We keep the ambient vertex type fixed when restricting a decomposition.
Two pieces with no edge between their exclusive sides can be joined at
bags covering the overlap. Node counts add exactly under this operation.
The tree-sum lemma is adapted from Tom C. van der Zanden's
`SubgraphReconfiguration/Std/Glue.lean`.
-/

open SimpleGraph

namespace Planar.Tree

universe u
variable {V : Type u} {G : SimpleGraph V} {U W A B C : Finset V}
    {K b d : ℕ}

/-- A tree decomposition of the graph induced on `U`. The bags are ambient
vertex sets, so an overlap is literally the same set on both sides. -/
structure Piece (G : SimpleGraph V) (U : Finset V) where
  ι : Type u
  [finite : Finite ι]
  tree : SimpleGraph ι
  isTree : tree.IsTree
  bag : ι → Finset V
  inside : ∀ i, bag i ⊆ U
  vertex_mem : ∀ v ∈ U, ∃ i, v ∈ bag i
  edge_mem : ∀ v ∈ U, ∀ w ∈ U, G.Adj v w → ∃ i, v ∈ bag i ∧ w ∈ bag i
  connected : ∀ v ∈ U, (tree.induce {i | v ∈ bag i}).Connected

instance {A : Type u} {H : SimpleGraph A} {S : Finset A} (d : Piece H S) : Finite d.ι := d.finite

namespace Piece

instance nonempty (D : Piece G U) : Nonempty D.ι := D.isTree.connected.nonempty

def single (G : SimpleGraph V) (U : Finset V) : Piece G U where
  ι := ULift Unit
  tree := ⊥
  isTree := IsTree.of_subsingleton
  bag := fun _ => U
  inside := fun _ => Finset.Subset.refl _
  vertex_mem := fun _ h => ⟨⟨()⟩, h⟩
  edge_mem := fun _ h _ h' _ => ⟨⟨()⟩, h, h'⟩
  connected := fun _ h => {
    preconnected := Preconnected.of_subsingleton
    nonempty := ⟨⟨⟨()⟩, h⟩⟩
  }

def ofDecomposition [Fintype V] (D : G.TreeDecomposition) : Piece G Finset.univ where
  ι := D.ι
  tree := D.tree
  isTree := D.isTree
  bag := D.bag
  inside := fun _ => Finset.subset_univ _
  vertex_mem := fun v _ => D.vertex_mem v
  edge_mem := fun _ _ _ _ h => D.edge_mem h
  connected := fun v _ => D.connected v

def toDecomposition [Fintype V] (D : Piece G Finset.univ) : G.TreeDecomposition where
  ι := D.ι
  tree := D.tree
  isTree := D.isTree
  bag := D.bag
  vertex_mem := fun v => D.vertex_mem v (Finset.mem_univ _)
  edge_mem := fun _ _ h => D.edge_mem _ (Finset.mem_univ _) _ (Finset.mem_univ _) h
  connected := fun v => D.connected v (Finset.mem_univ _)

def restrict [DecidableEq V] (D : Piece G U) (h : W ⊆ U) : Piece G W where
  ι := D.ι
  tree := D.tree
  isTree := D.isTree
  bag := fun i => D.bag i ∩ W
  inside := fun _ => Finset.inter_subset_right
  vertex_mem := fun v hv => by
    obtain ⟨i, hi⟩ := D.vertex_mem v (h hv)
    exact ⟨i, Finset.mem_inter.mpr ⟨hi, hv⟩⟩
  edge_mem := fun v hv w hw hvw => by
    obtain ⟨i, hi, hj⟩ := D.edge_mem v (h hv) w (h hw) hvw
    exact ⟨i, Finset.mem_inter.mpr ⟨hi, hv⟩, Finset.mem_inter.mpr ⟨hj, hw⟩⟩
  connected := fun v hv => by
    have hset : {i | v ∈ D.bag i ∩ W} = {i | v ∈ D.bag i} := by
      ext i
      simp [hv]
    rw [hset]
    exact D.connected v (h hv)

/-- The occurrence subtrees of vertices in a connected set form a connected union. -/
lemma connected_meeting (D : Piece G U) (h : C ⊆ U)
    (hc : (G.induce (C : Set V)).Connected) :
    (D.tree.induce {i | ∃ v ∈ C, v ∈ D.bag i}).Connected :=
  connected_union_along hc (fun v => {i | v ∈ D.bag i})
    (fun v hv => D.connected v (h hv)) (fun v hv w hw => D.edge_mem v (h hv) w (h hw))

/-- Entering a connected region from a root bag containing its boundary,
one finds a bag containing that boundary and at least one internal vertex. -/
lemma exists_meeting_bag (D : Piece G U) (hC : C ⊆ U)
    (hc : (G.induce (C : Set V)).Connected) (r : D.ι) (hA : A ⊆ D.bag r)
    (hadj : ∀ v ∈ A, ∃ w ∈ C, G.Adj w v) :
    ∃ t, A ⊆ D.bag t ∧ ∃ x ∈ C, x ∈ D.bag t := by
  obtain ⟨t, ht, hgate⟩ := D.isTree.exists_gate (D.connected_meeting hC hc) r
  refine ⟨t, ?_, ht⟩
  intro v hv
  have hr := hA hv
  have hu := D.inside r hr
  obtain ⟨w, hw, hwv⟩ := hadj v hv
  obtain ⟨i, hi, hi'⟩ := D.edge_mem _ (hC hw) _ hu hwv
  obtain ⟨q, hq⟩ := (induce_connected_iff_walks.mp (D.connected _ hu)).2 r hr i hi'
  exact hq _ (hgate i ⟨w, hw, hi⟩ q)

end Piece

/-- The exclusive sides of the two regions have no edge between them. -/
def Separated (G : SimpleGraph V) (U W : Finset V) : Prop :=
  ∀ x ∈ U, x ∉ W → ∀ y ∈ W, y ∉ U → ¬G.Adj x y

lemma Separated.symm (h : Separated G U W) : Separated G W U :=
  fun _ hx hx' _ hy hy' hadj => h _ hy hy' _ hx hx' hadj.symm

variable [DecidableEq V]

lemma Separated.edge (h : Separated G U W) {x y : V}
    (hx : x ∈ U ∪ W) (hy : y ∈ U ∪ W) (hxy : G.Adj x y) :
    (x ∈ U ∧ y ∈ U) ∨ (x ∈ W ∧ y ∈ W) := by
  rw [Finset.mem_union] at hx hy
  by_cases hxU : x ∈ U
  · by_cases hyU : y ∈ U
    · exact .inl ⟨hxU, hyU⟩
    · have hyW := hy.resolve_left hyU
      exact .inr ⟨Classical.byContradiction fun hxW => h _ hxU hxW _ hyW hyU hxy, hyW⟩
  · have hxW := hx.resolve_left hxU
    exact .inr ⟨hxW, Classical.byContradiction fun hyW =>
      h _ (hy.resolve_right hyW) hyW _ hxW hxU hxy.symm⟩

instance finiteNodeSum {α β : Type u} [Finite α] [Finite β] : Finite (α ⊕ β) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  infer_instance

lemma isTree_sum_sup_edge {α β : Type u} [Finite α] [Finite β] {T : SimpleGraph α}
    {S : SimpleGraph β} (hT : T.IsTree) (hS : S.IsTree) (a : α) (b : β) :
    (T.sum S ⊔ SimpleGraph.edge (Sum.inl a) (Sum.inr b)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨hT.connected.sum_sup_edge hS.connected, ?_⟩
  have h1 := (isTree_iff_connected_and_card.mp hT).2
  have h2 := (isTree_iff_connected_and_card.mp hS).2
  rw [Nat.card_coe_set_eq] at h1 h2
  have hne : (Sum.inl a : α ⊕ β) ≠ Sum.inr b := by simp
  rw [edgeSet_sup, edgeSet_edge_of_ne hne, Set.union_singleton, Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem (by simp [mem_edgeSet])]
  have : (T ⊕g S).edgeSet.ncard = T.edgeSet.ncard + S.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr edgeSetSumEquiv, Nat.card_sum,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  rw [this, Nat.card_sum]
  omega

namespace Piece

/-- Join two trees by one edge between bags containing their common vertices. -/
def glue (D : Piece G U) (E : Piece G W) (r : D.ι) (s : E.ι)
    (h : Separated G U W) (hr : U ∩ W ⊆ D.bag r) (hs : U ∩ W ⊆ E.bag s) :
    Piece G (U ∪ W) := by
  let T := D.tree.sum E.tree ⊔ SimpleGraph.edge (Sum.inl r) (Sum.inr s)
  let f : D.tree →g T := (Hom.ofLE le_sup_left).comp Embedding.sumInl.toHom
  let g : E.tree →g T := (Hom.ofLE le_sup_left).comp Embedding.sumInr.toHom
  let bag : D.ι ⊕ E.ι → Finset V := Sum.elim D.bag E.bag
  refine ⟨D.ι ⊕ E.ι, T, isTree_sum_sup_edge D.isTree E.isTree r s, bag, ?_, ?_, ?_, ?_⟩
  · rintro (i | j) v hv
    · exact Finset.mem_union_left _ (D.inside i hv)
    · exact Finset.mem_union_right _ (E.inside j hv)
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨i, hi⟩ := D.vertex_mem v hv
      exact ⟨.inl i, hi⟩
    · obtain ⟨j, hj⟩ := E.vertex_mem v hv
      exact ⟨.inr j, hj⟩
  · intro v hv w hw hvw
    rcases h.edge hv hw hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · obtain ⟨i, hi, hi'⟩ := D.edge_mem v hv w hw hvw
      exact ⟨.inl i, hi, hi'⟩
    · obtain ⟨j, hj, hj'⟩ := E.edge_mem v hv w hw hvw
      exact ⟨.inr j, hj, hj'⟩
  · intro v hv
    have hunion : {i | v ∈ bag i} =
        f '' {i | v ∈ D.bag i} ∪ g '' {j | v ∈ E.bag j} := by
      ext (i | j) <;> simp [bag, f, g]
    rw [hunion]
    by_cases hU : v ∈ U
    · by_cases hW : v ∈ W
      · have hv' := Finset.mem_inter.mpr ⟨hU, hW⟩
        exact connected_induce_union (v := f r) (w := g s)
          (induce_connected_image f (D.connected v hU)).preconnected
          (induce_connected_image g (E.connected v hW)).preconnected
          ⟨r, hr hv', rfl⟩ ⟨s, hs hv', rfl⟩ (by simp [T, f, g, edge_adj])
      · have hempty : {j | v ∈ E.bag j} = ∅ :=
          Set.eq_empty_of_forall_notMem fun j hj => hW (E.inside j hj)
        rw [hempty, Set.image_empty, Set.union_empty]
        exact induce_connected_image f (D.connected v hU)
    · have hW := (Finset.mem_union.mp hv).resolve_left hU
      have hempty : {i | v ∈ D.bag i} = ∅ :=
        Set.eq_empty_of_forall_notMem fun i hi => hU (D.inside i hi)
      rw [hempty, Set.image_empty, Set.empty_union]
      exact induce_connected_image g (E.connected v hW)

end Piece

/-- A decomposition of `G[U]` with a bag covering `A`, bag capacity `K`,
and at most `b` nodes. -/
def Rooted (G : SimpleGraph V) (K : ℕ) (U A : Finset V) (b : ℕ) : Prop :=
  ∃ (D : Piece G U) (r : D.ι), A ⊆ D.bag r ∧
    (∀ i, (D.bag i).card ≤ K) ∧ Nat.card D.ι ≤ b

namespace Rooted

omit [DecidableEq V] in
lemma single (h : U.card ≤ K) : Rooted G K U U 1 :=
  ⟨Piece.single G U, ⟨()⟩, Finset.Subset.refl _, fun _ => h, by simp [Piece.single]⟩

omit [DecidableEq V] in
lemma weaken (h : Rooted G K U A b) (hA : B ⊆ A) (hb : b ≤ d) :
    Rooted G K U B d := by
  obtain ⟨D, r, hr, hk, hc⟩ := h
  exact ⟨D, r, hA.trans hr, hk, hc.trans hb⟩

lemma restrict (h : Rooted G K U A b) (hW : W ⊆ U) (hB : B ⊆ A) (hBW : B ⊆ W) :
    Rooted G K W B b := by
  obtain ⟨D, r, hr, hk, hc⟩ := h
  refine ⟨D.restrict hW, r, ?_, fun i => ?_, hc⟩
  · exact fun _ hv => Finset.mem_inter.mpr ⟨hr (hB hv), hBW hv⟩
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (hk i)

lemma glue (h : Rooted G K U A b) (h' : Rooted G K W B d)
    (hs : Separated G U W) (ha : U ∩ W ⊆ A) (hb : U ∩ W ⊆ B) :
    Rooted G K (U ∪ W) A (b + d) := by
  obtain ⟨D, r, hr, hk, hc⟩ := h
  obtain ⟨E, s, hr', hk', hc'⟩ := h'
  refine ⟨D.glue E r s hs (ha.trans hr) (hb.trans hr'), .inl r, hr, ?_, ?_⟩
  · rintro (i | j)
    · exact hk i
    · exact hk' j
  · change Nat.card (D.ι ⊕ E.ι) ≤ _
    rw [Nat.card_sum]
    exact Nat.add_le_add hc hc'

omit [DecidableEq V] in
lemma toDecomposition [Fintype V] (h : Rooted G K Finset.univ A b) :
    ∃ D : G.TreeDecomposition, (∀ i, (D.bag i).card ≤ K) ∧ Nat.card D.ι ≤ b := by
  obtain ⟨D, _, _, hk, hc⟩ := h
  exact ⟨D.toDecomposition, hk, hc⟩

end Rooted

end Planar.Tree
end

-- Planar.TreeComponent
section
/-!
# Components of finite induced subgraphs

The fixed-width table uses the connected components of a set of vertices.
We enumerate them by starting a bounded neighborhood expansion at each
vertex. This procedure inspects no powerset of the vertex set.
-/

open SimpleGraph

namespace Planar.Tree

variable {V : Type*} {G : SimpleGraph V} {U S C D : Finset V} {x y : V}

/-- A nonempty connected component of the graph induced on `U`. -/
structure Component (G : SimpleGraph V) (U C : Finset V) : Prop where
  subset : C ⊆ U
  connected : (G.induce (C : Set V)).Connected
  closed : ∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C

namespace Component

lemma nonempty (h : Component G U C) : C.Nonempty :=
  (induce_connected_iff_walks.mp h.connected).1

lemma contains (h : Component G U C) (hD : D ⊆ U)
    (hc : (G.induce (D : Set V)).Connected) (hx : x ∈ D) (hx' : x ∈ C) : D ⊆ C := by
  intro y hy
  obtain ⟨p⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  have aux {a b : (D : Set V)} (q : (G.induce (D : Set V)).Walk a b)
      (ha : a.val ∈ C) : b.val ∈ C := by
    induction q with
    | nil => exact ha
    | @cons a b c hab q ih =>
      exact ih (h.closed _ ha _ (hD b.property) (induce_adj.mp hab))
  exact aux p hx'

lemma unique (h : Component G U C) (h' : Component G U D)
    (hx : x ∈ C) (hx' : x ∈ D) : C = D :=
  Finset.Subset.antisymm (h'.contains h.subset h.connected hx hx')
    (h.contains h'.subset h'.connected hx' hx)

lemma disjoint_of_ne (h : Component G U C) (h' : Component G U D)
    (hne : C ≠ D) : Disjoint C D :=
  Finset.disjoint_left.mpr fun _ hx hx' => hne (h.unique h' hx hx')

lemma of_sdiff [DecidableEq V] (h : Component G U C) (h' : Component G (U \ C) D) :
    Component G U D := by
  refine ⟨h'.subset.trans Finset.sdiff_subset, h'.connected, ?_⟩
  intro x hx y hy hxy
  refine h'.closed x hx y (Finset.mem_sdiff.mpr ⟨hy, ?_⟩) hxy
  have hmem := Finset.mem_sdiff.mp (h'.subset hx)
  exact fun hy' => hmem.2 (h.closed _ hy' _ hmem.1 hxy.symm)

end Component

variable [DecidableEq V] [DecidableRel G.Adj]

/-- One bounded expansion, keeping the previous set inside `U`. -/
def expand (G : SimpleGraph V) [DecidableRel G.Adj] (U C : Finset V) : Finset V :=
  U.filter fun y => y ∈ C ∨ ∃ x ∈ C, G.Adj x y

@[simp] lemma mem_expand :
    y ∈ expand G U C ↔ y ∈ U ∧ (y ∈ C ∨ ∃ x ∈ C, G.Adj x y) :=
  Finset.mem_filter

lemma expand_subset (G : SimpleGraph V) [DecidableRel G.Adj] (U C : Finset V) :
    expand G U C ⊆ U := Finset.filter_subset _ _

lemma subset_expand (G : SimpleGraph V) [DecidableRel G.Adj] (h : C ⊆ U) :
    C ⊆ expand G U C := fun _ hy => mem_expand.mpr ⟨h hy, .inl hy⟩

lemma connected_expand (h : C ⊆ U) (hc : (G.induce (C : Set V)).Connected) :
    (G.induce (expand G U C : Set V)).Connected := by
  have hinc : (C : Set V) ⊆ (expand G U C : Set V) := subset_expand G h
  obtain ⟨⟨a, ha⟩⟩ := hc.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨a, hinc ha⟩, ?_⟩
  have reach (x : V) (hx : x ∈ C) :
      (G.induce (expand G U C : Set V)).Reachable ⟨a, hinc ha⟩ ⟨x, hinc hx⟩ :=
    (hc.preconnected ⟨a, ha⟩ ⟨x, hx⟩).map (G.induceHomOfLE hinc).toHom
  rintro ⟨y, hy⟩
  rcases (mem_expand.mp hy).2 with hy' | ⟨x, hx, hxy⟩
  · exact reach y hy'
  · exact (reach x hx).trans (Adj.reachable (induce_adj.mpr hxy))

/-- Breadth-first expansion up to a fixed number of rounds. -/
def grow (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | k + 1 => expand G U (grow G U x k)

lemma grow_properties (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∈ U) (k : ℕ) :
    grow G U x k ⊆ U ∧ x ∈ grow G U x k ∧
      (G.induce (grow G U x k : Set V)).Connected := by
  induction k with
  | zero =>
    refine ⟨by simpa [grow] using hx, by simp [grow], ?_⟩
    rw [grow, Finset.coe_singleton]
    exact { preconnected := Preconnected.of_subsingleton, nonempty := ⟨⟨x, rfl⟩⟩ }
  | succ k ih =>
    rw [grow]
    exact ⟨expand_subset _ _ _, subset_expand G ih.1 ih.2.1, connected_expand ih.1 ih.2.2⟩

/-- At every step the component has stabilized or contains more vertices
than the number of rounds completed. -/
lemma grow_fixed_or_large (G : SimpleGraph V) [DecidableRel G.Adj]
    (hx : x ∈ U) (k : ℕ) :
    grow G U x (k + 1) = grow G U x k ∨ k < (grow G U x k).card := by
  induction k with
  | zero => right; simp [grow]
  | succ k ih =>
    rcases ih with h | h
    · left
      rw [grow, h]
      exact h
    · by_cases heq : grow G U x (k + 1) = grow G U x k
      · left
        rw [grow, heq]
        exact heq
      · right
        have hsub : grow G U x k ⊆ grow G U x (k + 1) :=
          subset_expand G (grow_properties G hx k).1
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, Ne.symm heq⟩)
        omega

def componentFrom (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) :
    Finset V := grow G U x U.card

lemma mem_componentFrom (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∈ U) :
    x ∈ componentFrom G U x := (grow_properties G hx U.card).2.1

lemma componentFrom_spec (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∈ U) :
    Component G U (componentFrom G U x) := by
  obtain ⟨hsub, _, hc⟩ := grow_properties G hx U.card
  have hfix := (grow_fixed_or_large G hx U.card).resolve_right
    (not_lt.mpr (Finset.card_le_card hsub))
  refine ⟨hsub, hc, fun y hy z hz hyz => ?_⟩
  unfold componentFrom
  rw [← hfix, grow]
  exact mem_expand.mpr ⟨hz, .inr ⟨y, hy, hyz⟩⟩

/-- At most one distinct component per seed vertex. -/
def components (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    Finset (Finset V) := U.image (componentFrom G U)

@[simp] lemma mem_components : C ∈ components G U ↔ Component G U C := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact componentFrom_spec G hx
  · intro h
    obtain ⟨x, hx⟩ := h.nonempty
    have hx' := h.subset hx
    exact Finset.mem_image.mpr ⟨x, hx', (componentFrom_spec G hx').unique h
      (mem_componentFrom G hx') hx⟩

lemma card_components_le (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (components G U).card ≤ U.card := Finset.card_image_le

variable [Fintype V]

/-- The external neighborhood `N(C)` in the full ambient graph. -/
def external (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Finset V :=
  Finset.univ.filter fun y => y ∉ C ∧ ∃ x ∈ C, G.Adj x y

@[simp] lemma mem_external : y ∈ external G C ↔ y ∉ C ∧ ∃ x ∈ C, G.Adj x y := by
  simp [external]

lemma disjoint_external (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    Disjoint C (external G C) :=
  Finset.disjoint_left.mpr fun _ hx hy => (mem_external.mp hy).1 hx

lemma Component.external_subset (h : Component G (U \ S) C)
    (hu : external G U ⊆ S) : external G C ⊆ S := by
  intro y hy
  obtain ⟨hyn, x, hx, hxy⟩ := mem_external.mp hy
  by_cases hyU : y ∈ U
  · by_contra hyS
    exact hyn (h.closed x hx _ (Finset.mem_sdiff.mpr ⟨hyU, hyS⟩) hxy)
  · exact hu (mem_external.mpr ⟨hyU, x, (Finset.mem_sdiff.mp (h.subset hx)).1, hxy⟩)

lemma component_of_connected (hc : (G.induce (C : Set V)).Connected) :
    Component G (Finset.univ \ external G C) C := by
  refine ⟨fun _ hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hc, ?_⟩
  · exact fun hy => (mem_external.mp hy).1 hx
  · intro x hx y hy hxy
    by_contra hyn
    exact (Finset.mem_sdiff.mp hy).2 (mem_external.mpr ⟨hyn, x, hx, hxy⟩)

end Planar.Tree
end

-- Planar.TreeFixed
section
/-!
# Exact component recurrence at a fixed bag capacity

This formalizes the fixed-width test of §2 of
`algorithm/polynomial-table/planar-polynomial.tex`. An entry for a connected
set `C` stands for a decomposition of `C ∪ N(C)` with a bag covering `N(C)`.
The recursion applies for every capacity, including zero.
-/

open SimpleGraph

namespace Planar.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B C D : Finset V} {K : ℕ}

lemma Component.external_mono (h : Component G A C) :
    external G C ⊆ external G A := by
  intro y hy
  obtain ⟨hn, x, hx, hxy⟩ := mem_external.mp hy
  exact mem_external.mpr ⟨fun hy' => hn (h.closed x hx _ hy' hxy), x, h.subset hx, hxy⟩

lemma Component.external_sdiff_subset (h : Component G A C) :
    external G (A \ C) ⊆ external G A := by
  intro y hy
  obtain ⟨hn, x, hx, hxy⟩ := mem_external.mp hy
  obtain ⟨hxA, hxC⟩ := Finset.mem_sdiff.mp hx
  refine mem_external.mpr ⟨?_, x, hxA, hxy⟩
  exact fun hyA => hn (Finset.mem_sdiff.mpr ⟨hyA,
    fun hyC => hxC (h.closed _ hyC _ hxA hxy.symm)⟩)

lemma separated_external (G : SimpleGraph V) [DecidableRel G.Adj] (A C : Finset V)
    (h : external G C ⊆ A) : Separated G A (C ∪ external G C) := by
  intro x _ hx y hy hy' hxy
  have hyC := (Finset.mem_union.mp hy).resolve_right (fun he => hy' (h he))
  have hxC : x ∉ C := fun hmem => hx (Finset.mem_union_left _ hmem)
  exact hx (Finset.mem_union_right _ (mem_external.mpr ⟨hxC, y, hyC, hxy.symm⟩))

/-- Assemble all components at one central bag. Each child consumes at
most one node per vertex of its internal component. -/
lemma assemble (hd : Disjoint A B) (hB : B.card ≤ K) (he : external G A ⊆ B)
    (hchildren : ∀ C, Component G A C →
      Rooted G K (C ∪ external G C) (external G C) C.card) :
    Rooted G K (A ∪ B) B (A.card + 1) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨x, hx⟩ := hA
      let C := componentFrom G A x
      have hC : Component G A C := componentFrom_spec G hx
      have hcb : external G C ⊆ B := hC.external_mono.trans he
      have hrest := ih (A \ C) (Finset.sdiff_ssubset hC.subset hC.nonempty)
        (Disjoint.mono_left Finset.sdiff_subset hd) (hC.external_sdiff_subset.trans he)
        (fun D hD => hchildren D (hC.of_sdiff hD))
      have hinc : external G C ⊆ (A \ C) ∪ B := hcb.trans Finset.subset_union_right
      have hinter : ((A \ C) ∪ B) ∩ (C ∪ external G C) ⊆ external G C := by
        intro v hv
        obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hv
        refine (Finset.mem_union.mp hr).resolve_left fun hvC => ?_
        rcases Finset.mem_union.mp hl with ha | hb
        · exact (Finset.mem_sdiff.mp ha).2 hvC
        · exact Finset.disjoint_left.mp hd (hC.subset hvC) hb
      have hjoined := hrest.glue (hchildren C hC) (separated_external G _ C hinc)
        (hinter.trans hcb) hinter
      have hu : (A \ C) ∪ B ∪ (C ∪ external G C) = A ∪ B := by
        ext v
        simp only [Finset.mem_union, Finset.mem_sdiff]
        have hc : v ∈ C → v ∈ A := fun hv => hC.subset hv
        have hb : v ∈ external G C → v ∈ B := fun hv => hcb hv
        tauto
      rw [hu] at hjoined
      have hcard := Finset.card_sdiff_add_card_eq_card hC.subset
      exact hjoined.weaken (Finset.Subset.refl _) (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.empty_union, Finset.card_empty]
      exact Rooted.single hB

/-- Meaning of a table entry, without a bound on the number of nodes. -/
def Entry (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (C : Finset V) : Prop :=
  ∃ b, Rooted G K (C ∪ external G C) (external G C) b

/-- A candidate bag in the transition for `C`. -/
structure Trial (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (C B : Finset V) :
    Prop where
  boundary : external G C ⊆ B
  inside : B ⊆ C ∪ external G C
  meets : ∃ v ∈ C, v ∈ B
  small : B.card ≤ K

namespace Trial

lemma smaller (h : Trial G K C B) : C \ B ⊂ C := by
  obtain ⟨v, hv, hv'⟩ := h.meets
  exact (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
    ⟨v, hv, fun hn => (Finset.mem_sdiff.mp hn).2 hv'⟩

lemma child_smaller (h : Trial G K C B) (hD : Component G (C \ B) D) : D ⊂ C :=
  Finset.ssubset_of_subset_of_ssubset hD.subset h.smaller

lemma child_boundary (h : Trial G K C B) (hD : Component G (C \ B) D) :
    external G D ⊆ B := hD.external_subset h.boundary

lemma child_inside (h : Trial G K C B) (hD : Component G (C \ B) D) :
    D ∪ external G D ⊆ C ∪ external G C :=
  Finset.union_subset
    ((hD.subset.trans Finset.sdiff_subset).trans Finset.subset_union_left)
    ((h.child_boundary hD).trans h.inside)

lemma sound (h : Trial G K C B) (hchildren : ∀ D, Component G (C \ B) D →
    Rooted G K (D ∪ external G D) (external G D) D.card) :
    Rooted G K (C ∪ external G C) (external G C) C.card := by
  have he : external G (C \ B) ⊆ B := by
    intro y hy
    obtain ⟨hn, x, hx, hxy⟩ := mem_external.mp hy
    by_contra hyB
    have hyC : y ∉ C := fun hc => hn (Finset.mem_sdiff.mpr ⟨hc, hyB⟩)
    exact hyB (h.boundary (mem_external.mpr ⟨hyC, x, (Finset.mem_sdiff.mp hx).1, hxy⟩))
  have hroot := assemble disjoint_sdiff_self_left h.small he hchildren
  have hu : (C \ B) ∪ B = C ∪ external G C := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hin : v ∈ B → v ∈ C ∨ v ∈ external G C :=
      fun hv => Finset.mem_union.mp (h.inside hv)
    have hb : v ∈ external G C → v ∈ B := fun hv => h.boundary hv
    tauto
  rw [hu] at hroot
  exact hroot.weaken h.boundary (Finset.card_lt_card h.smaller)

end Trial

/-- Every witness has a valid transition. The first bag meeting the
connected region contains its entire external neighborhood. -/
lemma Entry.transition (h : Entry G K C) (hc : (G.induce (C : Set V)).Connected) :
    ∃ B, Trial G K C B ∧ ∀ D, Component G (C \ B) D → Entry G K D := by
  obtain ⟨b, D, r, hr, hk, hb⟩ := h
  obtain ⟨t, ht, hm⟩ := D.exists_meeting_bag Finset.subset_union_left hc r hr
    (fun _ hv => (mem_external.mp hv).2)
  have htrial : Trial G K C (D.bag t) := ⟨ht, D.inside t, hm, hk t⟩
  refine ⟨_, htrial, fun A hA => ⟨b, ?_⟩⟩
  have hroot : Rooted G K (C ∪ external G C) (D.bag t) b :=
    ⟨D, t, Finset.Subset.refl _, hk, hb⟩
  exact hroot.restrict (htrial.child_inside hA) (htrial.child_boundary hA)
    Finset.subset_union_right

/-- Every successful entry admits a witness with at most `|C|` nodes. -/
lemma Entry.bounded (h : Entry G K C) (hc : (G.induce (C : Set V)).Connected) :
    Rooted G K (C ∪ external G C) (external G C) C.card := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    obtain ⟨B, ht, hchildren⟩ := h.transition hc
    exact ht.sound fun D hD => ih D (ht.child_smaller hD) (hchildren D hD) hD.connected

/-- The exact fixed-width recurrence. All child entries have strictly smaller
interior and an external neighborhood contained in the chosen bag. -/
theorem entry_iff (hc : (G.induce (C : Set V)).Connected) :
    Entry G K C ↔ ∃ B, Trial G K C B ∧ ∀ D, Component G (C \ B) D → Entry G K D := by
  constructor
  · exact fun h => h.transition hc
  · rintro ⟨B, ht, hchildren⟩
    exact ⟨C.card, ht.sound fun D hD => (hchildren D hD).bounded hD.connected⟩

/-- The capacity formulation of the whole graph. -/
def Small (G : SimpleGraph V) (K : ℕ) : Prop :=
  ∃ D : G.TreeDecomposition, ∀ i, (D.bag i).card ≤ K

lemma external_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    external G Finset.univ = ∅ := by
  ext x
  simp

lemma Component.external_eq_empty (h : Component G Finset.univ C) :
    external G C = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hx => (mem_external.mp (h.external_mono hx)).1
    (Finset.mem_univ _)

lemma Small.entry (h : Small G K) (hC : Component G Finset.univ C) : Entry G K C := by
  obtain ⟨D, hk⟩ := h
  obtain ⟨r⟩ := D.nonempty
  have hroot : Rooted G K Finset.univ ∅ (Nat.card D.ι) :=
    ⟨Piece.ofDecomposition D, r, Finset.empty_subset _, hk, le_rfl⟩
  exact ⟨_, hroot.restrict (Finset.subset_univ _) (by rw [hC.external_eq_empty])
    Finset.subset_union_right⟩

lemma whole_bounded (h : ∀ C, Component G Finset.univ C → Entry G K C) :
    Rooted G K Finset.univ ∅ (Fintype.card V + 1) := by
  have hu : external G Finset.univ ⊆ ∅ := by simp [external_univ]
  have hroot := assemble (Finset.disjoint_empty_right _) (by simp : (∅ : Finset V).card ≤ K)
    hu (fun C hC => (h C hC).bounded hC.connected)
  simpa using hroot

theorem small_iff_entries :
    Small G K ↔ ∀ C, Component G Finset.univ C → Entry G K C := by
  constructor
  · exact fun h _ hC => h.entry hC
  · intro h
    obtain ⟨D, hk, _⟩ := (whole_bounded h).toDecomposition
    exact ⟨D, hk⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Small.bounded (h : Small G K) :
    ∃ D : G.TreeDecomposition, (∀ i, (D.bag i).card ≤ K) ∧ Nat.card D.ι ≤ Fintype.card V + 1 := by
  classical
  exact (whole_bounded (small_iff_entries.mp h)).toDecomposition

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma small_succ_iff : Small G (K + 1) ↔ G.treewidth ≤ K := treewidth_le_iff.symm

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma small_zero_iff : Small G 0 ↔ IsEmpty V := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨fun v => ?_⟩
    obtain ⟨i, hi⟩ := D.vertex_mem v
    exact (Nat.not_lt_of_le (hD i)) (Finset.card_pos.mpr ⟨v, hi⟩)
  · intro h
    exact ⟨.trivial G, fun _ => by simp [TreeDecomposition.trivial]⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma small_iff_lt [Nonempty V] : Small G K ↔ G.treewidth < K := by
  cases K with
  | zero => simp [small_zero_iff]
  | succ k => exact small_succ_iff.trans Nat.lt_succ_iff.symm

end Planar.Tree

namespace Planar

open OMA.S_b2_tcs_0771

variable {n K : ℕ} {G : SimpleGraph (Fin n)}

/-- Limiting the tree to `n+1` nodes preserves all capacity decisions. -/
theorem signedTreewidth_le_capacity_iff_bounded :
    signedTreewidth G ≤ (K : ℤ) - 1 ↔
      ∃ (m : ℕ) (_ : m ≤ n + 1) (T : SimpleGraph (Fin m)) (bag : Fin m → Finset (Fin n)),
        IsTreeDecomposition G T bag ∧ ∀ i, (bag i).card ≤ K := by
  constructor
  · intro h
    have hsmall : Tree.Small G K := signedTreewidth_le_capacity_iff.mp h
    obtain ⟨D, hk, hc⟩ := hsmall.bounded
    let := Fintype.ofFinite D.ι
    let e := (Fintype.equivFin D.ι).symm
    let E := D.reindex e
    refine ⟨Fintype.card D.ι, ?_, E.tree, E.bag, ?_, fun i => hk (e i)⟩
    · simpa [Nat.card_eq_fintype_card] using hc
    · exact ⟨E.isTree, E.vertex_mem, fun _ _ h => E.edge_mem h, E.connected⟩
  · rintro ⟨m, _, T, B, h, hk⟩
    exact signedTreewidth_le_capacity_iff.mpr ⟨ofIsTreeDecomposition h, hk⟩

/-- The unbounded quantifier over trees in the target can be replaced
by at most `n+1` nodes when seeking an optimal decomposition. -/
theorem exists_bounded_optimal (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (_ : m ≤ n + 1) (T : SimpleGraph (Fin m)) (bag : Fin m → Finset (Fin n)),
      IsTreeDecomposition G T bag ∧ IsLeast (widths G) (width bag) := by
  let K := (signedTreewidth G + 1).toNat
  have hbound := (signedTreewidth_bounds G).1
  have heq : signedTreewidth G = (K : ℤ) - 1 := by unfold K; omega
  obtain ⟨m, hm, T, B, h, hk⟩ := signedTreewidth_le_capacity_iff_bounded.mp heq.le
  have hw : width B ∈ widths G := ⟨m, T, B, h, rfl⟩
  have hle : width B ≤ signedTreewidth G := (width_le_capacity_iff.mpr hk).trans heq.ge
  have hwidth := le_antisymm hle (signedTreewidth_le_of_mem hw)
  exact ⟨m, hm, T, B, h, hwidth.symm ▸ isLeast_widths G⟩

end Planar
end

-- Planar.MachineComponent
section
/-!
# Neighborhoods, components and trials

These are the predicates and sets from the component recurrence in
`TreeFixed`. We implement each directly on the specified bit encoding.
In particular the number of rounds for an induced component is the
cardinality of its allowed vertex set.
-/

namespace Planar.Stack
open OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n k : X → ℕ}
  {U C B : ∀ i, Finset (Fin (n i))} {a : ∀ i, Fin (n i)}

theorem setCode_le {m : ℕ} (S : Finset (Fin m)) :
    (setCode S).length ≤ (pack vertexCode (List.finRange m)).length := Pack.filter _ _ _

namespace Can

theorem order (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i))) :
    Can x (fun i => unary (n i)) := (graphParts G hg).fst

theorem neighborIn (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hC : Can x (fun i => setCode (C i))) (ha : Can x (fun i => vertexCode (a i))) :
    Decides x (fun i => ∃ b ∈ C i, (G i).Adj b (a i)) := by
  apply (order G hg).exV (fun i b => b ∈ C i ∧ (G i).Adj b (a i))
  have hb := varV x n
  exact ((hC.liftV n).memSet hb).and
    (adj (n := fun u : VertexCtx n => n u.1) (fun u => G u.1) (hg.liftV n)
      (a := Sigma.snd) (b := fun u => a u.1) hb (ha.liftV n))

theorem external (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hC : Can x (fun i => setCode (C i))) :
    Can x (fun i => setCode (Tree.external (G i) (C i))) := by
  apply (order G hg).collect
  have hm := (hC.liftV n).memSet (varV x n)
  have he := neighborIn (n := fun u : VertexCtx n => n u.1) (fun u => G u.1)
    (hg.liftV n) (C := fun u => C u.1) (hC.liftV n) (a := Sigma.snd) (varV x n)
  exact (hm.neg.and he).congr (by intro u; rw [Tree.mem_external])

theorem expand (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hU : Can x (fun i => setCode (U i))) (hC : Can x (fun i => setCode (C i))) :
    Can x (fun i => setCode (Tree.expand (G i) (U i) (C i))) := by
  apply (order G hg).collect
  have hu := (hU.liftV n).memSet (varV x n)
  have hc := (hC.liftV n).memSet (varV x n)
  have he := neighborIn (n := fun u : VertexCtx n => n u.1) (fun u => G u.1)
    (hg.liftV n) (C := fun u => C u.1) (hC.liftV n) (a := Sigma.snd) (varV x n)
  exact (hu.and (hc.or he)).congr (by intro u; rw [Tree.mem_expand])

/-- A set-valued accumulator has an automatic polynomial space bound. -/
theorem iterateSet (s : ∀ i, ℕ → Finset (Fin (n i))) (hn : Can x (fun i => unary (n i)))
    (hk : Can x (fun i => unary (k i))) (h₀ : Can x (fun i => setCode (s i 0)))
    (step : Can (fun r : Tick k => Stack.pair (x r.arg) (setCode (s r.arg r.time)))
      (fun r => setCode (s r.arg (r.time + 1)))) :
    Can x (fun i => setCode (s i (k i))) := by
  have hs := refl (fun r : Tick k => Stack.pair (x r.arg) (setCode (s r.arg r.time)))
  have h : Can x (fun i => Stack.pair (x i) (setCode (s i (k i)))) := by
    refine repeatN k (fun i t => Stack.pair (x i) (setCode (s i t))) hk ((refl x).pair h₀)
      (hs.fst.pair step) ?_
    obtain ⟨p, hp⟩ := hn.vertices.length
    refine ⟨2 * Bound.size + p + 1, ?_⟩
    intro i t _
    rw [length_pair]
    exact Nat.succ_le_succ (Nat.add_le_add_left ((setCode_le _).trans (hp i)) _)
  exact h.snd

theorem component (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hU : Can x (fun i => setCode (U i))) (ha : Can x (fun i => vertexCode (a i))) :
    Can x (fun i => setCode (Tree.componentFrom (G i) (U i) (a i))) := by
  let k := fun i => (U i).card
  let s := fun i => Tree.grow (G i) (U i) (a i)
  have hn := order G hg
  refine iterateSet s hn hU.card (hn.singleton ha) ?_
  have h := refl (fun r : Tick k => Stack.pair (x r.arg) (setCode (s r.arg r.time)))
  exact expand (n := fun r : Tick k => n r.arg) (fun r => G r.arg)
    (h.fst.trans (hg.reindex Tick.arg)) (U := fun r => U r.arg)
    (h.fst.trans (hU.reindex Tick.arg)) (C := fun r => s r.arg r.time) h.snd

theorem trial (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hk : Can x (fun i => unary (k i))) (hC : Can x (fun i => setCode (C i)))
    (hB : Can x (fun i => setCode (B i))) :
    Decides x (fun i => Tree.Trial (G i) (k i) (C i) (B i)) := by
  have hn := order G hg
  have he := external G hg hC
  have boundary := hn.subset he hB
  have inside := hn.subset hB (hn.union hC he)
  have meets := hn.exV (fun i a => a ∈ C i ∧ a ∈ B i)
    (((hC.liftV n).memSet (varV x n)).and ((hB.liftV n).memSet (varV x n)))
  have small : Decides x (fun i => (B i).card ≤ k i) :=
    (hB.card.unary_le hk).decides (by intro i; simp)
  apply (boundary.and (inside.and (meets.and small))).congr
  intro i
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
    fun h => ⟨h.boundary, h.inside, h.meets, h.small⟩⟩

end Can
end Planar.Stack
end

-- Planar.MachineMengerEffective
section
/-!
# An effective split network

The vertex set is two copies of the input vertices and two terminals.
All ordered pairs serve as labels. The active arcs are precisely the
source, bridge, adjacency and sink arcs of the split graph.
-/

namespace Planar.Stack.Menger
open Cut OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n : X → ℕ} {m : ℕ}

def nodeCode : Node (Fin m) → Word := prodCode (fun b => [b]) (optionCode vertexCode)
def labelCode : Label (Fin m) → Word := prodCode nodeCode nodeCode

theorem node_injective : Function.Injective (@nodeCode m) :=
  prodCode_injective (fun _ _ h => (List.cons.inj h).1) (optionCode_injective vertexCode_injective)

theorem label_injective : Function.Injective (@labelCode m) :=
  prodCode_injective node_injective node_injective

def vertices (hn : Can x (fun i => unary (n i))) : Domain x (fun i => Node (Fin (n i))) :=
  (Domain.bool x).product (Domain.fin hn).option

def labels (hn : Can x (fun i => unary (n i))) : Domain x (fun i => Label (Fin (n i))) :=
  (vertices hn).product (vertices hn)

variable {a b : ∀ i, Fin (n i)} {e : ∀ i, Label (Fin (n i))}

theorem can_entry (ha : Can x (fun i => vertexCode (a i))) :
    Can x (fun i => nodeCode (entry (a i))) := (Can.const _ [false]).pair (ha.cons true)

theorem can_exit (ha : Can x (fun i => vertexCode (a i))) :
    Can x (fun i => nodeCode (exit (a i))) := (Can.const _ [true]).pair (ha.cons true)

theorem can_bridge (ha : Can x (fun i => vertexCode (a i))) :
    Can x (fun i => labelCode (bridge (a i))) := (can_entry ha).pair (can_exit ha)

theorem is_start (he : Can x (fun i => labelCode (e i))) (ha : Can x (fun i => vertexCode (a i))) :
    Decides x (fun i => e i = (source, entry (a i))) := by
  have ht : Can x (fun i => labelCode (source, entry (a i))) :=
    (Can.const _ (pair [false] [])).pair (can_entry ha)
  exact (he.eq ht).decides (by intro i; simp [label_injective.eq_iff])

theorem is_bridge (he : Can x (fun i => labelCode (e i))) (ha : Can x (fun i => vertexCode (a i))) :
    Decides x (fun i => e i = bridge (a i)) :=
  (he.eq (can_bridge ha)).decides (by intro i; simp [label_injective.eq_iff])

theorem is_edge (he : Can x (fun i => labelCode (e i))) (ha : Can x (fun i => vertexCode (a i)))
    (hb : Can x (fun i => vertexCode (b i))) :
    Decides x (fun i => e i = (exit (a i), entry (b i))) := by
  have ht : Can x (fun i => labelCode (exit (a i), entry (b i))) :=
    (can_exit ha).pair (can_entry hb)
  exact (he.eq ht).decides (by intro i; simp [label_injective.eq_iff])

theorem is_finish (he : Can x (fun i => labelCode (e i))) (ha : Can x (fun i => vertexCode (a i))) :
    Decides x (fun i => e i = (exit (a i), sink)) := by
  have ht : Can x (fun i => labelCode (exit (a i), sink)) :=
    (can_exit ha).pair (Can.const _ (pair [true] []))
  exact (he.eq ht).decides (by intro i; simp [label_injective.eq_iff])

variable {U S T : ∀ i, Finset (Fin (n i))}

theorem enabled (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hu : Can x (fun i => setCode (U i))) (hs : Can x (fun i => setCode (S i)))
    (ht : Can x (fun i => setCode (T i))) (he : Can x (fun i => labelCode (e i))) :
    Decides x (fun i => Enabled (G i) (U i) (S i) (T i) (e i)) := by
  have hn := Can.order G hg
  have hv := Can.varV x n
  have hm := (hu.liftV n).memSet hv
  have start := hn.exV (fun i v => v ∈ U i ∧ v ∈ S i ∧ e i = (source,entry v))
    (hm.and (((hs.liftV n).memSet hv).and (is_start (he.liftV n) hv)))
  have across := hn.exV (fun i v => v ∈ U i ∧ e i = bridge v)
    (hm.and (is_bridge (he.liftV n) hv))
  have finish := hn.exV (fun i v => v ∈ U i ∧ v ∈ T i ∧ e i = (exit v,sink))
    (hm.and (((ht.liftV n).memSet hv).and (is_finish (he.liftV n) hv)))
  apply start.or
  apply across.or
  refine Decides.or ?_ finish
  let d := Domain.fin hn
  let p := d.product d
  let ctx := Σ i, Fin (n i) × Fin (n i)
  have hc : Can p.bind (fun u => pair (vertexCode u.2.1) (vertexCode u.2.2)) := p.var
  have adj := Can.adj (n := fun u : ctx => n u.1) (fun u => G u.1) (p.lift hg)
    (a := fun u => u.2.1) (b := fun u => u.2.2) hc.fst hc.snd
  have test := ((p.lift hu).memSet hc.fst).and (((p.lift hu).memSet hc.snd).and
    (adj.and (is_edge (p.lift he) hc.fst hc.snd)))
  exact (p.ex (fun i a => a.1 ∈ U i ∧ a.2 ∈ U i ∧ (G i).Adj a.1 a.2 ∧
    e i = (exit a.1, entry a.2)) test).congr (by intro i; simp)

theorem effective (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hn : Can x (fun i => unary (n i)))
    (hu : Can x (fun i => setCode (U i))) (hs : Can x (fun i => setCode (S i)))
    (ht : Can x (fun i => setCode (T i))) :
    Effective (vertices hn) (labels hn) (fun i => net (G i) (U i) (S i) (T i)) := by
  let E := labels hn
  have he : Can E.bind (fun u => labelCode u.2) := E.var
  have h := (vertices hn).pairVar (vertices hn)
  refine ⟨Can.const _ (pair [false] []), Can.const _ (pair [true] []), h.fst, h.snd, ?_⟩
  exact enabled (n := fun u : Σ i, Label (Fin (n i)) => n u.1) (fun u => G u.1)
    (E.lift hg) (E.lift hu) (E.lift hs) (E.lift ht) he

end Planar.Stack.Menger
end

-- Planar.MachineSum
section
/-!
# Disjoint sums of polynomial domains

A one-bit tag lets a polynomial routine branch between two arbitrarily
different kinds of rows. This is used to distinguish ordinary labels
from copies of forced arcs in constrained flow computations.
-/

namespace Planar.Stack
open scoped Classical
variable {X Y α β : Type} {x y : X → Word} {z w t : Y → Word} {A B : X → Type}

theorem Can.via (h : Can x y) (hz : Can z w)
    (link : ∀ i, ∃ j, w i = x j ∧ t i = y j) : Can z t := by
  choose arg ha hb using link
  exact ((hz.congr ha).trans (h.reindex arg)).congr (fun i => (hb i).symm)

def sumCode (a : α → Word) (b : β → Word) : α ⊕ β → Word
  | .inl v => true :: a v
  | .inr v => false :: b v

theorem sumCode_injective {a : α → Word} {b : β → Word}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (sumCode a b) := by
  intro u v h
  cases u <;> cases v <;> simp [sumCode, ha.eq_iff, hb.eq_iff] at h ⊢ <;> exact h

namespace Domain

def sum (d : Domain x A) (e : Domain x B) : Domain x (fun i => A i ⊕ B i) where
  code := fun i => sumCode (d.code i) (e.code i)
  inj := fun i => sumCode_injective (d.inj i) (e.inj i)
  rows := fun i => (d.rows i).map Sum.inl ++ (e.rows i).map Sum.inr
  covers := by
    intro i a
    cases a <;> simp [d.covers, e.covers]
  nodup := by
    intro i
    refine List.nodup_append.mpr ⟨(d.nodup i).map Sum.inl_injective,
      (e.nodup i).map Sum.inr_injective, ?_⟩
    rintro a ha _ hb rfl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    simp at hb
  listed := by
    let f := fun i => sumCode (d.code i) (e.code i)
    have hl := d.listed.mapList (B := fun i => A i ⊕ B i) f (fun _ => Sum.inl)
      ((Can.item x d.code d.rows).cons true)
    have hr := e.listed.mapList (B := fun i => A i ⊕ B i) f (fun _ => Sum.inr)
      ((Can.item x e.code e.rows).cons false)
    exact (hl.append hr).congr (fun _ => (Pack.append _ _ _).symm)

theorem sumCases (d : Domain x A) (e : Domain x B) (f : ∀ i, A i ⊕ B i → Word)
    (hl : Can d.bind (fun u => f u.1 (.inl u.2)))
    (hr : Can e.bind (fun u => f u.1 (.inr u.2))) :
    Can (d.sum e).bind (fun u => f u.1 u.2) := by
  let s := d.sum e
  have tag := s.var.test (fun b => b.getD false)
  have rest := s.outer.pair s.var.tail
  apply tag.branch
  · apply hl.via (rest.reindex Subtype.val)
    rintro ⟨⟨i,a | b⟩, h⟩
    · exact ⟨⟨i,a⟩,rfl,rfl⟩
    · cases h
  · apply hr.via (rest.reindex Subtype.val)
    rintro ⟨⟨i,a | b⟩, h⟩
    · cases h
    · exact ⟨⟨i,b⟩,rfl,rfl⟩

theorem sumDecides (d : Domain x A) (e : Domain x B) (f : ∀ i, A i ⊕ B i → Prop)
    (hl : Decides d.bind (fun u => f u.1 (.inl u.2)))
    (hr : Decides e.bind (fun u => f u.1 (.inr u.2))) :
    Decides (d.sum e).bind (fun u => f u.1 u.2) := by
  exact (d.sumCases e (fun i a => [decide (f i a)]) hl.decide hr.decide).decides
    (by intro i; simp)

end Domain
end Planar.Stack
end

-- Planar.MachineBarrierProgram
section
/-!
# Compiling constrained minimum cuts

The number of forced labels is polynomial. The residual constraints
are projected to a binary relation on vertices, so retaining them for
future rounds does not increase the row domain.
-/

namespace Planar.Stack.Cut
open scoped Classical
variable {X : Type} {x : X → Word} {A V : X → Type}
    {D : Domain x V} {E : Domain x A} {N : ∀ i, Network (V i) (A i)}

def copies (E : Domain x A) : Domain x (fun i => Fin ((E.rows i).length+1)) :=
  Domain.fin (E.listed.listLength.unary_add (Can.const x (unary 1)))

def augmented (D : Domain x V) (E : Domain x A) :
    Domain x (fun i => Augmented (V i) (A i) (E.rows i).length) :=
  E.sum ((D.product D).product (copies E))

namespace Effective
variable {R : ∀ i, V i → V i → Prop}

theorem enforce (h : Effective D E N)
    (hr : Decides (D.product D).bind (fun u => R u.1 u.2.1 u.2.2)) :
    Effective D (augmented D E) (fun i => (N i).enforce (R i) (E.rows i).length) := by
  let p := D.product D
  let b := p.product (copies E)
  let W := fun i => (N i).enforce (R i) (E.rows i).length
  have hp := (p.pairVar (copies E)).fst
  have ha := p.fetch (D.pairVar D) Sigma.fst (fun u => u.2.1) b.outer hp
  have hb := p.ask (fun i a => R i a.1 a.2) hr Sigma.fst (fun u => u.2.1) b.outer hp
  exact ⟨h.src,h.dst,
    E.sumCases b (fun i a => D.code i ((W i).tail a)) h.tail ha.fst,
    E.sumCases b (fun i a => D.code i ((W i).head a)) h.head ha.snd,
    E.sumDecides b (fun i => (W i).active) h.active hb⟩

theorem residual (h : Effective D E N) : Decides (D.product D).bind
    (fun u => (N u.1).residual (E.rows u.1) u.2.1 u.2.2) :=
  h.arc h.final h.activeTable

theorem best (h : Effective D E N)
    (hr : Decides (D.product D).bind (fun u => R u.1 u.2.1 u.2.2))
    (hf : ∀ i, (N i).feasible (R i)) :
    ∃ P : ∀ i, V i → Prop, Can x (fun i => D.table i (P i)) ∧
      ∀ i, (N i).Best (R i) (E.rows i) (P i) := by
  let L := augmented D E
  let W := fun i => (N i).enforce (R i) (E.rows i).length
  exact ⟨fun i => (W i).side (L.rows i), (h.enforce hr).side,
    fun i => (N i).best_side (R i) (E.rows i) (L.rows i) (E.covers i) (L.covers i) (hf i)⟩

end Effective
end Planar.Stack.Cut
end

-- Planar.MachineGreedy
section
/-!
# Compiling greedy refinement of residual implications

One table on ordered pairs of network vertices is sufficient for all
digits. Even intermediate tables have the same polynomial size bound.
-/

namespace Planar.Stack.Domain
open Cut
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V A : X → Type}
    {R S : ∀ i, V i → V i → Prop} {s t : ∀ i, V i} (d : Domain x V)

noncomputable def relCode (i : X) (r : V i → V i → Prop) :=
  (d.product d).table i (fun a => r a.1 a.2)

theorem rel_iff (R : ∀ i, V i → V i → Prop) :
    Can x (fun i => d.relCode i (R i)) ↔
      Decides (d.product d).bind (fun u => R u.1 u.2.1 u.2.2) :=
  (d.product d).table_iff _

theorem relMem (hr : Can x (fun i => d.relCode i (R i)))
    (hs : Can x (fun i => d.code i (s i))) (ht : Can x (fun i => d.code i (t i))) :
    Decides x (fun i => R i (s i) (t i)) :=
  (d.product d).lookup (arg := id) (p := fun i a => R i a.1 a.2)
    (a := fun i => (s i,t i)) hr (hs.pair ht)

theorem combine (hr : Can x (fun i => d.relCode i (R i)))
    (hu : Can x (fun i => d.relCode i (S i))) :
    Can x (fun i => d.relCode i (Cut.combine (R i) (S i))) :=
  (d.rel_iff _).mpr (((d.rel_iff _).mp hr).or ((d.rel_iff _).mp hu))

theorem possible (hs : Can x (fun i => d.code i (s i))) (ht : Can x (fun i => d.code i (t i)))
    (hr : Can x (fun i => d.relCode i (R i))) : Decides x (fun i => Possible (s i) (t i) (R i)) :=
  (d.reachable R s t hs ht ((d.rel_iff _).mp hr)).neg

theorem insist (hs : Can x (fun i => d.code i (s i))) (ht : Can x (fun i => d.code i (t i)))
    (hr : Can x (fun i => d.relCode i (R i))) (hu : Can x (fun i => d.relCode i (S i))) :
    Can x (fun i => d.relCode i (Cut.insist (s i) (t i) (R i) (S i))) := by
  have hc := d.combine hr hu
  apply ((d.possible hs ht hc).ite hc hr).congr
  intro i
  rw [Cut.insist,apply_ite (d.relCode i)]

theorem greedy {l : ∀ i, List (A i)} {repr : ∀ i, A i → Word}
    (hs : Can x (fun i => d.code i (s i))) (ht : Can x (fun i => d.code i (t i)))
    (hr : Can x (fun i => d.relCode i (R i))) (hl : Can x (fun i => pack (repr i) (l i)))
    (f : ∀ i, A i → V i → V i → Prop)
    (hf : Can (entryWord x repr l) (fun u => d.relCode u.arg (f u.arg u.val))) :
    Can x (fun i => d.relCode i (Cut.greedy (s i) (t i) (R i) (f i) (l i))) := by
  let code := fun i r => d.relCode i (Cut.greedy (s i) (t i) (R i) (f i) r)
  apply hl.foldRight code hr
  · have h := Can.refl (foldWord x repr l code)
    unfold foldWord at h
    let a := fun e : FoldInput l => (⟨e.arg,e.val,e.mem⟩ : Entry l)
    have h₁ := (h.fst.pair h.snd.fst).trans (hf.reindex a)
    let e := d.pull FoldInput.arg h.fst
    exact e.insist (s := fun u => s u.arg) (t := fun u => t u.arg)
      (R := fun u => Cut.greedy (s u.arg) (t u.arg) (R u.arg) (f u.arg) u.rest)
      (S := fun u => f u.arg u.val)
      (h.fst.trans (hs.reindex FoldInput.arg)) (h.fst.trans (ht.reindex FoldInput.arg))
      h.snd.snd h₁
  · obtain ⟨p,hp⟩ := (d.product d).listed.length
    refine ⟨p,fun i r _ => ?_⟩
    exact ((d.product d).table_le _ _).trans (hp i)

end Planar.Stack.Domain
end

-- Planar.MachineRelabel
section
/-!
# Graph construction and vertex maps

To construct the prescribed graph encoding it suffices to decide
adjacency given the names of two vertices. This includes induced
subgraphs under any polynomial-time relabeling, as well as pullbacks
and images of vertex sets.
-/

namespace Planar.Stack
open OMA.S_b2_tcs_0771
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {m n : X → ℕ}

abbrev EdgeCtx (n : X → ℕ) := Σ i, Fin (n i) × Fin (n i)
def bindE (x : X → Word) (n : X → ℕ) (u : EdgeCtx n) := pair (x u.1) (edgeCode u.2)

namespace Can

theorem outerE (x : X → Word) (n : X → ℕ) : Can (bindE x n) (fun u => x u.1) :=
  (refl (fun u : EdgeCtx n => Stack.pair (x u.1) (edgeCode u.2))).fst

theorem liftE {z : X → Word} (h : Can x z) (n : X → ℕ) :
    Can (bindE x n) (fun u => z u.1) := (outerE x n).trans (h.reindex Sigma.fst)

theorem varE (x : X → Word) (n : X → ℕ) :
    Can (bindE x n) (fun u => Stack.pair (vertexCode u.2.1) (vertexCode u.2.2)) :=
  (refl (fun u : EdgeCtx n => Stack.pair (x u.1) (edgeCode u.2))).snd

theorem buildGraph (G : ∀ i, SimpleGraph (Fin (n i))) (hn : Can x (fun i => unary (n i)))
    (test : Decides (bindE x n) (fun u => (G u.1).Adj u.2.1 u.2.2)) :
    Can x (fun i => encode (G i)) := by
  let l := fun i => Input.positions (n i)
  have he := test.decide.reindex fun e : Entry l => (⟨e.arg, e.val⟩ : EdgeCtx n)
  have hp := hn.positions.traverse (fun i a => [decide ((G i).Adj a.1 a.2)]) he
  apply (hn.append (hp.cons false)).congr
  intro i
  rw [Input.encode_eq]
  simp [Input.payload, unary]
  induction Input.positions (n i) <;> simp [*]

end Can

def Relabel (x : X → Word) (f : ∀ i, Fin (m i) → Fin (n i)) : Prop :=
  Can (bindV x m) (fun u => vertexCode (f u.1 u.2))

namespace Relabel
variable {f : ∀ i, Fin (m i) → Fin (n i)}

theorem apply (h : Relabel x f) (arg : Y → X) (hx : Can y (fun j => x (arg j)))
    {a : ∀ j, Fin (m (arg j))} (ha : Can y (fun j => vertexCode (a j))) :
    Can y (fun j => vertexCode (f (arg j) (a j))) :=
  (hx.pair ha).trans (Can.reindex h fun j => (⟨arg j, a j⟩ : VertexCtx m))

theorem pull (h : Relabel x f) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Relabel y (fun j => f (arg j)) :=
  h.apply (fun u : VertexCtx (fun j => m (arg j)) => arg u.1)
    (hx.liftV _) (a := Sigma.snd) (Can.varV _ _)

theorem comap (h : Relabel x f) (G : ∀ i, SimpleGraph (Fin (n i)))
    (hg : Can x (fun i => encode (G i))) (hm : Can x (fun i => unary (m i))) :
    Can x (fun i => encode ((G i).comap (f i))) := by
  apply Can.buildGraph _ hm
  have ha := h.apply Sigma.fst (Can.outerE x m) (a := fun u => u.2.1) (Can.varE x m).fst
  have hb := h.apply Sigma.fst (Can.outerE x m) (a := fun u => u.2.2) (Can.varE x m).snd
  exact Can.adj (n := fun u : EdgeCtx m => n u.1) (fun u => G u.1) (hg.liftE m) ha hb

theorem preimage (h : Relabel x f) (hm : Can x (fun i => unary (m i)))
    {S : ∀ i, Finset (Fin (n i))} (hs : Can x (fun i => setCode (S i))) :
    Can x (fun i => setCode (Finset.univ.filter (fun a => f i a ∈ S i))) := by
  apply hm.collect
  have hc : Can (bindV x m) (fun u => vertexCode (f u.1 u.2)) := h
  exact ((hs.liftV m).memSet hc).congr (by intro u; simp)

theorem image (h : Relabel x f) (hn : Can x (fun i => unary (n i)))
    (hm : Can x (fun i => unary (m i))) {S : ∀ i, Finset (Fin (m i))}
    (hs : Can x (fun i => setCode (S i))) :
    Can x (fun i => setCode ((S i).image (f i))) := by
  apply hn.collect
  let d := fun u : VertexCtx n => m u.1
  let arg := fun u : VertexCtx d => u.1.1
  have hx := ((Can.refl x).liftV n).liftV d
  have ha := Can.varV (bindV x n) d
  have hb := (Can.varV x n).liftV d
  have hm' := ((hs.liftV n).liftV d).memSet ha
  have he := (h.apply arg hx (a := Sigma.snd) ha).eqV hb
  exact ((hm.liftV n).exV (fun u a => a ∈ S u.1 ∧ f u.1 a = u.2)
    (hm'.and he)).congr (by intro u; simp)

theorem map {e : ∀ i, Fin (m i) ↪ Fin (n i)} (h : Relabel x (fun i => e i))
    (hn : Can x (fun i => unary (n i))) (hm : Can x (fun i => unary (m i)))
    {S : ∀ i, Finset (Fin (m i))} (hs : Can x (fun i => setCode (S i))) :
    Can x (fun i => setCode ((S i).map (e i))) := by
  apply (h.image hn hm hs).congr
  intro i
  rw [Finset.map_eq_image]

end Relabel
end Planar.Stack
end

-- Planar.MachineSplit
section
/-!
# Splitting a stack of records

The suffix may be any word. The caller supplies only the length in
records of the initialSegment to be removed.
-/

namespace Planar.Stack
variable {X : Type} {A : X → Type}

theorem pair_append (a b c : Word) : pair a b ++ c = pair a (b ++ c) := by
  simp [pair]

namespace Can
open Planar.Stack.Bound
variable {x y : X → Word} {f : ∀ i, A i → Word} {l : ∀ i, List (A i)}

theorem splitPrefix (h : Can x (fun i => pack (f i) (l i) ++ y i))
    (n : Can x (fun i => unary (l i).length)) :
    Can x (fun i => Stack.pair (pack (f i) (l i)) (y i)) := by
  let k := fun i => (l i).length
  let first := fun i t => pack (f i) ((l i).take t)
  let rest := fun i t => pack (f i) ((l i).drop t) ++ y i
  let state := fun i t => Stack.pair (first i t) (rest i t)
  have he : Can x (fun i => state i (k i)) := by
    refine repeatN k state n ((const x []).pair h) ?_ ?_
    · have h₀ := refl (fun r : Tick k =>
        Stack.pair (first r.arg r.time) (rest r.arg r.time))
      have h₁ : Can (fun r : Tick k => state r.arg r.time)
          (fun r => Stack.pair (f r.arg ((l r.arg)[r.time]'r.valid))
            (rest r.arg (r.time+1))) := by
        apply h₀.snd.congr
        intro r
        simp only [rest, List.drop_eq_getElem_cons r.valid, Pack.cons, pair_append]
      apply ((h₀.fst.append (h₁.fst.pair (const _ []))).pair h₁.snd).congr
      intro r
      simp only [state, first, List.take_succ_eq_append_getElem r.valid,
        Pack.append, Pack.cons, Pack.nil]
    · obtain ⟨p, hp⟩ := h.length
      refine ⟨2 * p + 1, ?_⟩
      intro i t _
      have h₀ : first i t ++ rest i t = pack (f i) (l i) ++ y i := by
        simp only [first, rest, ← List.append_assoc, ← Pack.append, List.take_append_drop]
      have h₁ := hp i
      rw [← h₀, List.length_append] at h₁
      simp only [state, length_pair, eval_add, eval_num, eval_mul]
      omega
  simpa only [state, first, rest, k, List.take_length, List.drop_length, Pack.nil,
    List.nil_append] using he

theorem takeList (h : Can x (fun i => pack (f i) (l i))) {n : X → ℕ}
    (hn : Can x (fun i => unary (n i))) (le : ∀ i, n i ≤ (l i).length) :
    Can x (fun i => pack (f i) ((l i).take (n i))) := by
  let r := fun i => pack (f i) ((l i).drop (n i))
  have h₀ : Can x (fun i => pack (f i) ((l i).take (n i)) ++ r i) :=
    h.congr (by intro i; simp [r, ← Pack.append])
  exact (h₀.splitPrefix (hn.congr (by intro i; simp [le i]))).fst

end Can
end Planar.Stack
end

-- Planar.MachineNumber
section
/-!
# Relabeling an arbitrary vertex subset

A child graph uses exactly the labels from zero to one less than the
subset size. Looking up the original label is a record lookup in the
ordered set code.
-/

namespace Planar.Stack
variable {X : Type} {x : X → Word} {A : X → Type} {m : ℕ}

theorem Can.itemAt {f : ∀ i, A i → Word} {l : ∀ i, List (A i)} {n : X → ℕ}
    (h : Can x (fun i => pack (f i) (l i))) (hn : Can x (fun i => unary (n i)))
    (valid : ∀ i, n i < (l i).length) :
    Can x (fun i => f i ((l i)[n i]'(valid i))) := by
  let r := fun i => pack (f i) ((l i).drop (n i))
  have h₀ : Can x (fun i => pack (f i) ((l i).take (n i)) ++ r i) :=
    h.congr (by intro i; simp [r, ← Pack.append])
  have h₁ := h₀.splitPrefix (hn.congr (by intro i; simp [(valid i).le]))
  have h₂ : Can x (fun i => Stack.pair (f i ((l i)[n i]'(valid i)))
      (pack (f i) ((l i).drop (n i + 1)))) := by
    apply h₁.snd.congr
    intro i
    rw [show r i = pack (f i) ((l i).drop (n i)) from rfl, List.drop_eq_getElem_cons (valid i)]
    rfl
  exact h₂.fst

theorem vertex_index {S : Finset (Fin m)} (i : Fin S.card) : i.val < (vertexRows S).length := by
  rw [vertexRows_length]
  exact i.isLt

noncomputable def number (S : Finset (Fin m)) : Fin S.card ↪ Fin m where
  toFun := fun i => (vertexRows S)[i.val]'(vertex_index i)
  inj' := by
    have nd : (vertexRows S).Nodup := (List.nodup_finRange m).filter _
    intro a b h
    exact Fin.ext (nd.getElem_inj_iff.mp h)

theorem number_mem (S : Finset (Fin m)) (i : Fin S.card) : number S i ∈ S :=
  (mem_vertexRows _ _).mp (List.getElem_mem (vertex_index i))

theorem number_onto (S : Finset (Fin m)) (v : Fin m) (hv : v ∈ S) :
    ∃ i, number S i = v := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((mem_vertexRows S v).mpr hv)
  exact ⟨⟨i, by simpa [vertexRows_length] using hi⟩, he⟩

theorem Can.numbering {n : X → ℕ} {S : ∀ i, Finset (Fin (n i))}
    (h : Can x (fun i => setCode (S i))) : Relabel x (fun i => number (S i)) := by
  let card := fun i => (S i).card
  have ht : Can (bindV x card) (fun u => pack vertexCode (vertexRows (S u.1))) := h.liftV card
  exact ht.itemAt (n := fun u : VertexCtx card => u.2.val) (Can.varV x card) (fun u => vertex_index u.2)

end Planar.Stack
end

-- Planar.MachineHyperCodes
section
/-!
# Encoding bridge nodes and unit hyperedge charges
-/

namespace Planar.Stack.Cut.Hyper
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V : X → Type} {n : X → ℕ}
    (d : Domain x V) (hn : Can x (fun i => unary (n i)))

noncomputable def billCode (i : X) (b : Bill (V i)) :=
  b.forceIn :: b.forceOut :: d.subsetCode i b.sites

def vertices : Domain x (fun i => Node (V i) (n i)) :=
  d.sum (Menger.vertices hn)

def pairs : Domain x (fun i => Node (V i) (n i) × Node (V i) (n i)) :=
  (vertices d hn).product (vertices d hn)

theorem canSource : Can x (fun i => (vertices d hn).code i source) :=
  Can.const x (false :: pair [false] [])

theorem canSink : Can x (fun i => (vertices d hn).code i sink) :=
  Can.const x (false :: pair [true] [])

theorem canSite (arg : Y → X) {a : ∀ j, V (arg j)}
    (ha : Can y (fun j => d.code (arg j) (a j))) :
    Can y (fun j => (vertices d hn).code (arg j) (site (a j))) := ha.cons true

theorem canEntry (arg : Y → X) {a : ∀ j, Fin (n (arg j))}
    (ha : Can y (fun j => vertexCode (a j))) :
    Can y (fun j => (vertices d hn).code (arg j) (entry (a j))) :=
  (Menger.can_entry ha).cons false

theorem canExit (arg : Y → X) {a : ∀ j, Fin (n (arg j))}
    (ha : Can y (fun j => vertexCode (a j))) :
    Can y (fun j => (vertices d hn).code (arg j) (exit (a j))) :=
  (Menger.can_exit ha).cons false

theorem effective : Effective (vertices d hn) (Domain.fin hn) (fun i => net (V i) (n i)) :=
  ⟨canSource d hn,canSink d hn,
    canEntry d hn (Y := VertexCtx n) Sigma.fst (a := Sigma.snd) (Can.varV x n),
    canExit d hn (Y := VertexCtx n) Sigma.fst (a := Sigma.snd) (Can.varV x n),
    Decides.const _ True⟩

theorem pairEq {e : ∀ i, Node (V i) (n i) × Node (V i) (n i)}
    (he : Can x (fun i => (pairs d hn).code i (e i)))
    (arg : Y → X) (hx : Can y (fun j => x (arg j)))
    {u v : ∀ j, Node (V (arg j)) (n (arg j))}
    (hu : Can y (fun j => (vertices d hn).code (arg j) (u j)))
    (hv : Can y (fun j => (vertices d hn).code (arg j) (v j))) :
    Decides y (fun j => e (arg j) = (u j,v j)) :=
  (pairs d hn).eq arg (a := fun j => e (arg j)) (b := fun j => (u j,v j))
    (hx.trans (he.reindex arg)) (hu.pair hv)

theorem billAt {b : ∀ i, List (Bill (V i))} (hb : Can x (fun i => pack (billCode d i) (b i))) :
    Can (bindV x (fun i => (b i).length)) (fun u => billCode d u.1 ((b u.1).get u.2)) :=
  (hb.liftV _).itemAt (n := fun u => u.2.val) (Can.varV _ _) (fun u => u.2.isLt)

end Planar.Stack.Cut.Hyper
end

-- Planar.MachineHyperRules
section
/-!
# Testing the implications of the hypergraph network
-/

namespace Planar.Stack.Cut.Hyper
variable {X : Type} {x : X → Word} {V : X → Type} {n : X → ℕ}
    (d : Domain x V) (hn : Can x (fun i => unary (n i)))
    {R : ∀ i, V i → V i → Prop} {L U : ∀ i, Finset (V i)}
    {B : ∀ i, Fin (n i) → Bill (V i)}

theorem pinTests (hl : Can x (fun i => d.subsetCode i (L i)))
    (hu : Can x (fun i => d.subsetCode i (U i)))
    (hr : Can x (fun i => d.relCode i (R i)))
    {e : ∀ i, Node (V i) (n i) × Node (V i) (n i)}
    (he : Can x (fun i => (pairs d hn).code i (e i))) :
    Decides x (fun i =>
      (∃ j ∈ L i, e i = (source,site j)) ∨
      (∃ j, j ∉ U i ∧ e i = (site j,sink)) ∨
      (∃ a b, R i a b ∧ e i = (site a,site b))) := by
  have v := canSite d hn Sigma.fst (a := Sigma.snd) d.var
  have start := pairEq d hn he Sigma.fst d.outer (d.lift (canSource d hn)) v
  have finish := pairEq d hn he Sigma.fst d.outer v (d.lift (canSink d hn))
  apply Decides.or (d.ex _ ((d.has hl).and start))
  apply Decides.or (d.ex _ ((d.has hu).neg.and finish))
  let p := d.product d
  have hv := d.pairVar d
  have ha := canSite d hn Sigma.fst (a := fun u : Σ i, V i × V i => u.2.1) hv.fst
  have hb := canSite d hn Sigma.fst (a := fun u : Σ i, V i × V i => u.2.2) hv.snd
  have h := pairEq d hn he Sigma.fst p.outer ha hb
  exact (p.ex (fun i a => R i a.1 a.2 ∧ e i = (site a.1,site a.2))
    (((d.rel_iff R).mp hr).and h)).congr (by intro i; simp)

theorem forceTests (hb : Can (bindV x n) (fun u => billCode d u.1 (B u.1 u.2)))
    {e : ∀ i, Node (V i) (n i) × Node (V i) (n i)}
    (he : Can x (fun i => (pairs d hn).code i (e i))) :
    Decides x (fun i =>
      (∃ a, (B i a).forceIn = true ∧ e i = (source,entry a)) ∨
      (∃ a, (B i a).forceOut = true ∧ e i = (exit a,sink))) := by
  have hv := Can.varV x n
  have hx := (Can.refl x).liftV n
  have r := canEntry d hn (Y := VertexCtx n) Sigma.fst (a := Sigma.snd) hv
  have s := canExit d hn (Y := VertexCtx n) Sigma.fst (a := Sigma.snd) hv
  have hi := pairEq d hn he Sigma.fst hx ((canSource d hn).liftV n) r
  have ho := pairEq d hn he Sigma.fst hx s ((canSink d hn).liftV n)
  have f₁ : Decides (bindV x n) (fun u => (B u.1 u.2).forceIn = true) :=
    (hb.test (fun b => b.getD false)).decides (fun _ => Iff.rfl)
  have f₂ : Decides (bindV x n) (fun u => (B u.1 u.2).forceOut = true) :=
    (hb.tail.test (fun b => b.getD false)).decides (fun _ => Iff.rfl)
  exact (hn.exV _ (f₁.and hi)).or (hn.exV _ (f₂.and ho))

theorem incidenceTests (hb : Can (bindV x n) (fun u => billCode d u.1 (B u.1 u.2)))
    {e : ∀ i, Node (V i) (n i) × Node (V i) (n i)}
    (he : Can x (fun i => (pairs d hn).code i (e i))) :
    Decides x (fun i =>
      (∃ a j, j ∈ (B i a).sites ∧ e i = (site j,entry a)) ∨
      (∃ a j, j ∈ (B i a).sites ∧ e i = (exit a,site j))) := by
  let z := Domain.fin hn
  let p := z.product d
  let I := Σ i, Fin (n i) × V i
  have h := z.pairVar d
  have ha : Can p.bind (fun u => vertexCode u.2.1) := h.fst
  have hc := z.fetch hb Sigma.fst (fun u : I => u.2.1) p.outer ha
  have hm := d.memberOf Sigma.fst (Y := I) (S := fun u => (B u.1 u.2.1).sites)
    (a := fun u => u.2.2) hc.tail.tail h.snd
  have v := canSite d hn Sigma.fst (a := fun u : I => u.2.2) h.snd
  have r := canEntry d hn Sigma.fst (a := fun u : I => u.2.1) ha
  have s := canExit d hn Sigma.fst (a := fun u : I => u.2.1) ha
  have hi := hm.and (pairEq d hn he Sigma.fst p.outer v r)
  have ho := hm.and (pairEq d hn he Sigma.fst p.outer s v)
  have mi := p.ex (fun i u => u.2 ∈ (B i u.1).sites ∧ e i = (site u.2,entry u.1)) hi
  have mo := p.ex (fun i u => u.2 ∈ (B i u.1).sites ∧ e i = (exit u.1,site u.2)) ho
  exact (mi.or mo).congr (by intro i; simp)

theorem ruleTest (hl : Can x (fun i => d.subsetCode i (L i)))
    (hu : Can x (fun i => d.subsetCode i (U i)))
    (hr : Can x (fun i => d.relCode i (R i)))
    (hb : Can (bindV x n) (fun u => billCode d u.1 (B u.1 u.2)))
    {e : ∀ i, Node (V i) (n i) × Node (V i) (n i)}
    (he : Can x (fun i => (pairs d hn).code i (e i))) :
    Decides x (fun i => rules (R i) (L i) (U i) (B i) (e i).1 (e i).2) := by
  apply ((pinTests d hn hl hu hr he).or ((forceTests d hn hb he).or
    (incidenceTests d hn hb he))).congr
  intro i
  simp only [rules,or_assoc]

end Planar.Stack.Cut.Hyper
end

-- Planar.MachineHyperMin
section
/-!
# The family of all optimum hypergraph cuts

Every minimum solution admits a canonical extension to all bridge nodes.
Conversely every feasible residual cut projects to a minimizing set.
These two properties support repeated refinements of the objective.
-/

namespace Planar.Stack.Cut.Hyper
open Relation
open scoped Classical
variable {V A : Type} {n : ℕ}

def Optimal {T : Type} [LE T] (allowed : Finset V → Prop) (price : Finset V → T)
    (X : Finset V) := allowed X ∧ ∀ Y, allowed Y → price X ≤ price Y

noncomputable def total (b : List (Bill V)) (X : Finset V) := (b.map (Bill.fee X)).sum

theorem price_eq (b : List (Bill V)) : price b.get = total b := by
  funext X
  exact Fin.sum_univ_fun_getElem b (Bill.fee X)

variable [Fintype V] {R : V → V → Prop} {L U X : Finset V}
    {B : Fin n → Bill V} {P : Node V n → Prop}

structure Describes (B : Fin n → Bill V) (Q : Node V n → Node V n → Prop)
    (target : Finset V → Prop) : Prop where
  possible : Possible source sink Q
  valid : ∀ P, Legal source sink Q P → target (decode P)
  complete : ∀ X, target X → Legal source sink Q (mark B X)

theorem describes (l : List (Fin n)) (full : ∀ a, a ∈ l)
    (L' : List (Augmented (Node V n) (Fin n) l.length)) (all : ∀ a, a ∈ L')
    (h : ∃ X, Allowed R L U X) :
    Describes B (((net V n).enforce (rules R L U B) l.length).residual L')
      (Optimal (Allowed R L U) (price B)) := by
  let N := net V n
  let r := rules R L U B
  have hf : N.feasible r := by
    obtain ⟨X,hx⟩ := h
    exact ⟨_,mark_legal B hx⟩
  have he (P : Node V n → Prop) :
      N.Best r l P ↔ Legal source sink ((N.enforce r l.length).residual L') P :=
    N.best_iff r l L' full all hf P
  refine ⟨((he _).mp (N.best_side r l L' full all hf)).possible,?_,?_⟩
  · intro P hp
    obtain ⟨h₁,h₂,hm⟩ := (he P).mpr hp
    have hh : Legal source sink r P := ⟨h₁,h₂⟩
    refine ⟨allowed hh,fun Y hy => (decode_le l full hh).trans ?_⟩
    rw [← mark_cost l full]
    exact hm _ (mark_legal B hy).1 (mark_legal B hy).2
  · rintro X ⟨hx,hm⟩
    apply (he _).mp
    have hh := mark_legal B hx
    refine ⟨hh.1,hh.2,fun P hp hr => ?_⟩
    have hu : Legal source sink r P := ⟨hp,hr⟩
    exact (mark_cost l full B X).le.trans ((hm _ (allowed hu)).trans (decode_le l full hu))

namespace Describes
variable {Q : Node V n → Node V n → Prop} {p q : Finset V → Prop}

theorem congr (h : Describes B Q p) (e : ∀ X, p X ↔ q X) : Describes B Q q :=
  ⟨h.possible,fun P hp => (e _).mp (h.valid P hp),fun X hx => h.complete X ((e _).mpr hx)⟩

theorem greedy (h : Describes B Q p) {r : ℤ} (hr : 2 ≤ r)
    (f : A → Node V n → Node V n → Prop) (l : List A) (score : Finset V → ℤ)
    (e : ∀ P, Legal source sink Q P → key r f l P = score (decode P)) :
    Describes B (Cut.greedy source sink Q f l) (Optimal p score) := by
  refine ⟨h.possible.greedy f l,?_,?_⟩
  · intro P hp
    obtain ⟨hu,hm⟩ := (legal_greedy hr f l).mp hp
    refine ⟨h.valid _ hu,fun Y hy => ?_⟩
    have hb := h.complete Y hy
    have := hm _ hb
    rwa [e P hu,e _ hb,decode_mark] at this
  · rintro X ⟨hx,hm⟩
    apply (legal_greedy hr f l).mpr
    have hb := h.complete X hx
    refine ⟨hb,fun P hp => ?_⟩
    rw [e _ hb,e _ hp,decode_mark]
    exact hm _ (h.valid _ hp)

theorem choose (h : Describes B Q p) : p (decode (ReflTransGen Q source)) :=
  h.valid _ h.possible.side

end Describes
end Planar.Stack.Cut.Hyper
end

-- Planar.MachineHyperProgram
section
/-!
# Compiling the family of minimizing hypergraph cuts

The result consists of implications on the original sites, the two
terminals and the two auxiliary nodes per charge. One can choose a
solution immediately, or impose further lexicographic preferences.
-/

namespace Planar.Stack.Cut.Hyper
open Relation
variable {X : Type} {x : X → Word} {V : X → Type} {n : X → ℕ}
    (d : Domain x V) [∀ i, Fintype (V i)]
    {R : ∀ i, V i → V i → Prop} {L U : ∀ i, Finset (V i)}
    {b : ∀ i, List (Bill (V i))}

theorem optimize (hl : Can x (fun i => d.subsetCode i (L i)))
    (hu : Can x (fun i => d.subsetCode i (U i)))
    (hr : Can x (fun i => d.relCode i (R i)))
    (hb : Can x (fun i => pack (billCode d i) (b i))) :
    ∃ Q : ∀ i, Node (V i) (b i).length → Node (V i) (b i).length → Prop,
      Can x (fun i => (vertices d hb.listLength).relCode i (Q i)) ∧
      ∀ i, (∃ X, Allowed (R i) (L i) (U i) X) →
        Describes (b i).get (Q i) (Optimal (Allowed (R i) (L i) (U i)) (total (b i))) := by
  let n := fun i => (b i).length
  have hn := hb.listLength
  let H := vertices d hn
  let E := Domain.fin hn
  let p := pairs d hn
  let arg := fun u : Σ i, Node (V i) (n i) × Node (V i) (n i) => u.1
  let S := fun i => rules (R i) (L i) (U i) (b i).get
  have test : Decides p.bind (fun u => S u.1 u.2.1 u.2.2) := by
    let d' := d.pull arg p.outer
    exact ruleTest d' (p.lift hn) (L := fun u => L u.1) (U := fun u => U u.1)
      (R := fun u => R u.1) (B := fun u => (b u.1).get)
      (p.lift hl) (p.lift hu) (p.lift hr)
      (billAt d' (b := fun u => b u.1) (p.lift hb)) (e := fun u => u.2) p.var
  have eff := (effective d hn).enforce (R := S) test
  let T := augmented H E
  let Q := fun i => ((net (V i) (n i)).enforce (S i) (E.rows i).length).residual (T.rows i)
  refine ⟨Q,(H.rel_iff Q).mpr eff.residual,fun i hf => ?_⟩
  rw [← price_eq]
  exact describes (E.rows i) (E.covers i) (T.rows i) (T.covers i) hf

theorem select (hn : Can x (fun i => unary (n i)))
    {Q : ∀ i, Node (V i) (n i) → Node (V i) (n i) → Prop}
    (hq : Can x (fun i => (vertices d hn).relCode i (Q i))) :
    Can x (fun i => d.subsetCode i (decode (ReflTransGen (Q i) source))) := by
  let H := vertices d hn
  have hs := H.reach Q (fun _ => source) (canSource d hn) ((H.rel_iff Q).mp hq)
  have ht := H.lookup (arg := Sigma.fst) (Y := Σ i, V i)
    (p := fun u => ReflTransGen (Q u.1) source) (a := fun u => site u.2)
    (d.lift hs) (canSite d hn Sigma.fst (a := Sigma.snd) d.var)
  exact d.collectSet _ (ht.congr (fun _ => mem_decode.symm))

theorem minimize (hl : Can x (fun i => d.subsetCode i (L i)))
    (hu : Can x (fun i => d.subsetCode i (U i)))
    (hr : Can x (fun i => d.relCode i (R i)))
    (hb : Can x (fun i => pack (billCode d i) (b i))) :
    ∃ X : ∀ i, Finset (V i), Can x (fun i => d.subsetCode i (X i)) ∧
      ∀ i, (∃ Y, Allowed (R i) (L i) (U i) Y) →
        Optimal (Allowed (R i) (L i) (U i)) (total (b i)) (X i) := by
  obtain ⟨Q,hq,spec⟩ := optimize d hl hu hr hb
  exact ⟨_,select d hb.listLength hq,fun i hf => (spec i hf).choose⟩

end Planar.Stack.Cut.Hyper
end

-- Planar.MachinePrice
section
/-!
# Unary capacities and evaluation of demand prices

Every occurrence of a weighted demand is expanded into a unary list of
unit charges. Counting the paid charges recovers the exact integer price
on states. Repeated demands are retained.
-/

namespace Planar.Stack
open scoped Classical
variable {X : Type} {x : X → Word} {A : X → Type}

theorem Can.replicate {m : X → ℕ} {a : ∀ i, A i} {f : ∀ i, A i → Word}
    (hm : Can x (fun i => unary (m i))) (ha : Can x (fun i => f i (a i))) :
    Can x (fun i => pack (f i) (List.replicate (m i) (a i))) := by
  apply (hm.range.mapList f (fun i _ => a i) (ha.inEntry _ _)).congr
  intro i
  rw [List.map_const',List.length_range]

namespace Cut.Hyper
variable {V : Type} {Y : X → Type} (d : Domain x Y)

def unit (S : Finset V) : Bill V := ⟨S,false,false⟩

def expand (ds : Demand.Charges V) : List (Bill V) :=
  ds.flatMap fun a => List.replicate a.2 (unit a.1)

theorem fee_unit [DecidableEq V] (X S : Finset V) :
    Bill.fee X (unit S) = Demand.fee S X X := by
  rw [Demand.fee_state]
  simp [Bill.fee,bit,Demand.bit,unit,Bill.Hit,Bill.Miss,Demand.Split]

theorem total_append (b c : List (Bill V)) (X : Finset V) :
    total (b ++ c) X = total b X + total c X := by simp [total]

theorem total_replicate (n : ℕ) (b : Bill V) (X : Finset V) :
    total (List.replicate n b) X = n * b.fee X := by
  simp [total,List.map_replicate]

theorem total_expand [DecidableEq V] (ds : Demand.Charges V) (X : Finset V) :
    total (expand ds) X = Demand.cost ds X X := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨S,w⟩ := d
    rw [Demand.cost_cons]
    change total (List.replicate w (unit S) ++ expand ds) X = _
    rw [total_append,total_replicate,fee_unit,ih]

theorem total_count (b : List (Bill V)) (X : Finset V) :
    total b X = ((b.filter (fun a => decide (a.Hit X ∧ a.Miss X))).length : ℤ) := by
  induction b with
  | nil => simp [total]
  | cons a b ih =>
    change a.fee X + total b X = _
    by_cases h : a.Hit X ∧ a.Miss X <;> simp [Bill.fee,bit,h,ih,add_comm]

noncomputable def demandCode (i : X) := prodCode (d.subsetCode i) unary
def edgeCode (i : X) := prodCode (d.code i) (d.code i)

variable {ds : ∀ i, Demand.Charges (Y i)} {b : ∀ i, List (Bill (Y i))} {S : ∀ i, Finset (Y i)}

theorem expanded (hd : Can x (fun i => pack (demandCode d i) (ds i))) :
    Can x (fun i => pack (billCode d i) (expand (ds i))) := by
  let f := demandCode d
  have ha := Can.item x f ds
  unfold f demandCode prodCode at ha
  apply hd.flatMapList (B := fun i => Bill (Y i)) (billCode d)
    (fun _ a => List.replicate a.2 (unit a.1))
  exact ha.snd.replicate (f := fun u : Entry ds => billCode d u.arg)
    (a := fun u : Entry ds => unit u.val.1) ((ha.fst.cons false).cons false)

theorem evaluate (hb : Can x (fun i => pack (billCode d i) (b i)))
    (hs : Can x (fun i => d.subsetCode i (S i))) :
    Can x (fun i => unary (total (b i) (S i)).toNat) := by
  let f := billCode d
  let e := d.pull (fun u : Entry b => u.arg) (Can.outer x f b)
  have hc := Can.item x f b
  have hv : Can (entryWord x f b) (fun u => d.subsetCode u.arg u.val.sites) := hc.tail.tail
  have h₁ : Decides (entryWord x f b) (fun u => u.val.forceIn = true) :=
    (hc.test (fun b => b.getD false)).decides (fun _ => Iff.rfl)
  have h₂ : Decides (entryWord x f b) (fun u => u.val.forceOut = true) :=
    (hc.tail.test (fun b => b.getD false)).decides (fun _ => Iff.rfl)
  have hm := e.has (S := fun u : Entry b => S u.arg) (hs.inEntry f b)
  have ht := e.has (S := fun u : Entry b => u.val.sites) hv
  have hit := h₁.or (e.ex (fun u v => v ∈ u.val.sites ∧ v ∈ S u.arg) (ht.and hm))
  have miss := h₂.or (e.ex (fun u v => v ∈ u.val.sites ∧ v ∉ S u.arg) (ht.and hm.neg))
  have htest : Decides (entryWord x f b) (fun u =>
      u.val.Hit (S u.arg) ∧ u.val.Miss (S u.arg)) := hit.and miss
  have hf := hb.filterList (fun i a => decide (a.Hit (S i) ∧ a.Miss (S i))) htest.decide
  exact hf.listLength.congr (by intro i; rw [total_count,Int.toNat_natCast])

theorem cost [∀ i, DecidableEq (Y i)] (hd : Can x (fun i => pack (demandCode d i) (ds i)))
    (hs : Can x (fun i => d.subsetCode i (S i))) :
    Can x (fun i => unary (Demand.cost (ds i) (S i) (S i)).toNat) :=
  (evaluate d (expanded d hd) hs).congr (by intro i; rw [total_expand])

end Cut.Hyper
end Planar.Stack
end

-- Planar.MachineRefine
section
/-!
# Refinement of a family of optimum cuts by edge and site codes

For an ordinary edge, try to put both ends on the same side. For the
final signed tie break, try to put each site on its preferred side.
These are exactly the binary and ternary digits used by the sweep model
when the two endpoint states coincide.
-/

namespace Planar.Stack.Cut.Hyper
variable {V : Type} {n : ℕ}

theorem optimal_lex {S T : Type} [LinearOrder S] [LinearOrder T]
    {p : Finset V → Prop} {f : Finset V → S} {g : Finset V → T} {X : Finset V} :
    Optimal (Optimal p f) g X ↔ Optimal p (fun Y => toLex (f Y,g Y)) X := by
  constructor
  · rintro ⟨⟨hx,hf⟩,hg⟩
    refine ⟨hx,fun Y hy => Prod.Lex.toLex_le_toLex'.mpr ⟨hf Y hy,fun he => ?_⟩⟩
    exact hg Y ⟨hy,fun Z hz => (show f X = f Y from he) ▸ hf Z hz⟩
  · rintro ⟨hx,hm⟩
    have hf := fun Y hy => (Prod.Lex.toLex_le_toLex'.mp (hm Y hy)).1
    refine ⟨⟨hx,hf⟩,?_⟩
    rintro Y ⟨hy,hf'⟩
    exact (Prod.Lex.toLex_le_toLex'.mp (hm Y hy)).2 (le_antisymm (hf Y hy) (hf' X hx))

def align (e : V × V) (u v : Node V n) :=
  (u,v) = (site e.1,site e.2) ∨ (u,v) = (site e.2,site e.1)

def prefer (s : Bool) (a : V) (u v : Node V n) :=
  if s then (u,v) = (site a,sink) else (u,v) = (source,site a)

variable {P : Node V n → Prop}

theorem respects_align (e : V × V) :
    Respects (align e) P ↔ (P (site e.1) ↔ P (site e.2)) := by
  constructor
  · intro h
    exact ⟨h _ _ (.inl rfl),h _ _ (.inr rfl)⟩
  · intro h u v he
    rcases he with he | he <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    · exact h.mp
    · exact h.mpr

theorem respects_prefer (s : Bool) (a : V) (hp : P source ∧ ¬P sink) :
    Respects (prefer s a) P ↔ (if s then ¬P (site a) else P (site a)) := by
  cases s
  · constructor
    · intro h
      exact h _ _ rfl hp.1
    · intro h u v he _
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u,v) = (source,site a) from he)
      exact h
  · constructor
    · intro h ha
      exact hp.2 (h _ _ rfl ha)
    · intro h u v he hu
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u,v) = (site a,sink) from he)
      exact False.elim (h hu)

variable [Fintype V] [DecidableEq V]

theorem loss_align (e : V × V) (P : Node V n → Prop) :
    loss (align e) P = Demand.edgeFee (decode P) (decode P) e := by
  unfold loss Demand.edgeFee
  by_cases h : P (site e.1) ↔ P (site e.2) <;>
    simp [Demand.fee_state, Demand.bit, Demand.split_pair, respects_align,h]

theorem loss_prefer (s : Bool) (a : V) (hp : P source ∧ ¬P sink) :
    loss (prefer s a) P = Demand.digit s (decode P) (decode P) a := by
  unfold loss
  rw [respects_prefer s a hp]
  cases s <;> by_cases he : P (site a) <;> simp [Demand.digit,he]

namespace Describes
variable {Q : Node V n → Node V n → Prop} {B : Fin n → Bill V}
    {p : Finset V → Prop} {T : Type} [LinearOrder T] {f : Finset V → T}

theorem edges (h : Describes B Q (Optimal p f)) (es : Demand.Edges V) :
    Describes B (Cut.greedy source sink Q align es)
      (Optimal p (fun X => toLex (f X,Demand.edgeCode es X X))) := by
  have he := h.greedy (r := 16) (by decide) align es (fun X => Demand.edgeCode es X X)
    (fun P _ => Demand.place_congr 16 (fun a _ => loss_align a P))
  exact he.congr (fun _ => optimal_lex)

theorem sites (h : Describes B Q (Optimal p f)) (s : Bool) (l : List V) :
    Describes B (Cut.greedy source sink Q (prefer s) l)
      (Optimal p (fun X => toLex (f X,Demand.siteCode l s X X))) := by
  have he := h.greedy (r := 3) (by decide) (prefer s) l (fun X => Demand.siteCode l s X X)
    (fun _ hp => Demand.place_congr 3 (fun a _ => loss_prefer s a hp.1))
  exact he.congr (fun _ => optimal_lex)

end Describes
end Planar.Stack.Cut.Hyper
end

-- Planar.MachineRefineProgram
section
/-!
# Compiling the edge-code and signed site-code refinements
-/

namespace Planar.Stack.Cut.Hyper
variable {X : Type} {x : X → Word} {V : X → Type} {n : X → ℕ}
    (d : Domain x V) (hn : Can x (fun i => unary (n i)))
    {es : ∀ i, Demand.Edges (V i)} {l : ∀ i, List (V i)} {s : X → Bool}
    {Q : ∀ i, Node (V i) (n i) → Node (V i) (n i) → Prop}

theorem point {u v : ∀ i, Node (V i) (n i)}
    (hu : Can x (fun i => (vertices d hn).code i (u i)))
    (hv : Can x (fun i => (vertices d hn).code i (v i))) :
    Decides (pairs d hn).bind (fun a => a.2 = (u a.1,v a.1)) := by
  let p := pairs d hn
  exact p.eq Sigma.fst (a := Sigma.snd) (b := fun a => (u a.1,v a.1))
    p.var (p.lift (hu.pair hv))

theorem canAlign {e : ∀ i, V i × V i} (he : Can x (fun i => edgeCode d i (e i))) :
    Can x (fun i => (vertices d hn).relCode i (align (e i))) := by
  unfold edgeCode prodCode at he
  have ha := canSite d hn id (a := fun i => (e i).1) he.fst
  have hb := canSite d hn id (a := fun i => (e i).2) he.snd
  apply ((vertices d hn).rel_iff _).mpr
  exact (point d hn ha hb).or (point d hn hb ha)

theorem canPrefer {a : ∀ i, V i} (hs : Can x (fun i => [s i]))
    (ha : Can x (fun i => d.code i (a i))) :
    Can x (fun i => (vertices d hn).relCode i (prefer (s i) (a i))) := by
  have hv := canSite d hn id (a := a) ha
  have p := point d hn hv (canSink d hn)
  have q := point d hn (canSource d hn) hv
  have ht := ((pairs d hn).lift hs).decides (fun _ => Iff.rfl)
  apply ((vertices d hn).rel_iff _).mpr
  apply ((ht.and p).or (ht.neg.and q)).congr
  intro u
  cases s u.1 <;> simp [prefer]

theorem greedyEdges (hq : Can x (fun i => (vertices d hn).relCode i (Q i)))
    (he : Can x (fun i => pack (edgeCode d i) (es i))) :
    Can x (fun i => (vertices d hn).relCode i (Cut.greedy source sink (Q i) align (es i))) := by
  let hx := Can.outer x (edgeCode d) es
  let e := d.pull Entry.arg hx
  exact (vertices d hn).greedy (canSource d hn) (canSink d hn) hq he
    (fun _ => align) (canAlign e (hn.inEntry _ _) (e := Entry.val) (Can.item _ _ _))

theorem greedySites (hq : Can x (fun i => (vertices d hn).relCode i (Q i)))
    (hl : Can x (fun i => pack (d.code i) (l i))) (hs : Can x (fun i => [s i])) :
    Can x (fun i => (vertices d hn).relCode i
      (Cut.greedy source sink (Q i) (prefer (s i)) (l i))) := by
  let hx := Can.outer x d.code l
  let e := d.pull Entry.arg hx
  exact (vertices d hn).greedy (canSource d hn) (canSink d hn) hq hl
    (fun i => prefer (s i))
    (canPrefer e (hn.inEntry _ _) (a := Entry.val) (hs.inEntry _ _) (Can.item _ _ _))

end Planar.Stack.Cut.Hyper
end

-- Planar.SweepPhysical
section
/-!
# Uniform bounds on actual positions

We track a raw step and its two differences with any bracketing gaps on a
single capped passage. The second and third bounds exchange on reversal.
In a child the raw step itself becomes a difference, and every new
difference is again a single difference in the parent. Thus the original
factor two never grows with recursion depth.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] {F : Model α R} {D : Model α K}
  {S T U V W X Y Z L N A B O P Q : Finset α}
  {cap : R → Prop} {β k : R} {H : K}

/-- A designated step on a capped passage. Stationary pairs are included,
so a bound on these pairs includes every visited state. -/
def Atomic (F : Model α R) (cap : R → Prop) (X Y : Finset α) :=
  X ⊆ Y ∧ (X ≠ Y → F.permit (Y \ X) ∧ cap (F.step X Y))

theorem Atomic.refl (X : Finset α) : F.Atomic cap X X :=
  ⟨Subset.rfl, fun hn => (hn rfl).elim⟩

theorem Atomic.reaches (h : F.Atomic cap X Y) : F.Reaches cap X Y :=
  Reaches.one h.1 h.2

theorem Atomic.reverse [Fintype α] (h : F.Atomic cap X Y) (hs : F.StepSymmetric) :
    F.Atomic cap Yᶜ Xᶜ := by
  refine ⟨compl_subset_compl.mpr h.1, ?_⟩
  intro hn
  rw [rev_movement, hs h.1]
  exact h.2 (fun he => hn (congrArg (fun U : Finset α => Uᶜ) he.symm))

variable [LinearOrder R] [LinearOrder K]

/-- Bracketing gaps P,Q may come from any permitted replacement in a
supported initialSegment. The last bound covers the exterior at every rebase,
even when the full upper endpoint is outside the capped portion. -/
def Physical (F : Model α R) (D : Model α K) (L N : Finset α) (β : R) (H : K) :=
  ∀ ⦃P X Y Q⦄, F.Fits L N β P Q → F.Reaches (· < β) P X →
    F.Atomic (· < β) X Y → F.Reaches (· < β) Y Q →
    D.step X Y ≤ H ∧ D.step (X \ P) (Y \ P) ≤ H ∧
    D.step (Q \ Y) (Q \ X) ≤ H ∧ D.step (N \ Y) (N \ X) ≤ H

theorem Physical.gap (hp : F.Physical D L N β H) (h : F.Fits L N β X X) :
    D.price X ≤ H ∧ D.price (N \ X) ≤ H := by
  have he := hp h (.refl _) (.refl _) (.refl _)
  exact ⟨he.1, he.2.2.2⟩

theorem Physical.exterior [Fintype α] (hp : F.Physical D L N β H)
    (hs : D.Symmetric) (ht : X ⊆ N) (hx : F.Supported (· < β) L X) :
    D.price (N \ X)ᶜ ≤ H := by
  rw [hs]
  exact (hp.gap ⟨hx.1, X, ht, hx.2, .refl _⟩).2

theorem Fits.shrink (h : F.Fits L N β P Q)
    (hl : F.Reaches (· < β) P X) (hr : F.Reaches (· < β) Y Q) :
    F.Fits L N β X Y := by
  obtain ⟨h₁, T, ht, hm, h₂⟩ := h
  exact ⟨h₁.trans hl, T, ht, hm, hr.trans h₂⟩

theorem Reaches.physical_price (hp : F.Reaches (· < β) L X) (h₀ : D.price L ≤ H)
    (hc : ∀ ⦃X Y⦄, X ⊆ Y → F.permit (Y \ X) → F.step X Y < β → D.step X Y ≤ H)
    (he : ∀ ⦃X Y⦄, X ⊆ Y → D.price Y ≤ D.step X Y) : D.price X ≤ H := by
  obtain ⟨p, hp, hb⟩ := hp
  induction hp with
  | nil => exact h₀
  | cons hxy hm _ ih =>
    obtain ⟨hb₀,hb⟩ := under_cons.mp hb
    exact ih ((he hxy.1).trans (hc hxy.1 hm hb₀)) hb

variable [Fintype α] [AddCommGroup K] [IsOrderedAddMonoid K]

theorem Laws.diff_bound (hl : D.Laws) (hs : D.StepSymmetric)
    (hn : ∀ X, 0 ≤ D.price X) (hxy : X ⊆ Y) (hc : D.step X Y ≤ H)
    (hp : D.price P ≤ H) : D.step (X \ P) (Y \ P) ≤ H + H := by
  have h := hl.meet hxy Pᶜ
  rw [← sdiff_eq_inter_compl, ← sdiff_eq_inter_compl, hs.states P] at h
  exact (le_add_of_nonneg_right (hn _)).trans (h.trans (add_le_add hc hp))

theorem Laws.diff_bound_rev (hl : D.Laws) (hs : D.StepSymmetric)
    (hn : ∀ X, 0 ≤ D.price X) (hxy : X ⊆ Y) (hc : D.step X Y ≤ H)
    (hp : D.price P ≤ H) : D.step (P \ Y) (P \ X) ≤ H + H := by
  have h := hl.diff_bound hs hn (compl_subset_compl.mpr hxy)
    ((hs hxy).le.trans hc) ((hs.states P).le.trans hp)
  rwa [rev_movement, rev_movement] at h

theorem physical_root (hl : D.Laws) (hs : D.StepSymmetric) (hn : ∀ X, 0 ≤ D.price X)
    (h₀ : D.price L ≤ H)
    (hc : ∀ ⦃X Y⦄, X ⊆ Y → F.permit (Y \ X) → F.step X Y < β → D.step X Y ≤ H)
    (he : ∀ ⦃X Y⦄, X ⊆ Y → D.price Y ≤ D.step X Y) :
    F.Physical D L univ β (H + H) := by
  intro P X Y Q hfit hp hxy hq
  have hP := hfit.1.physical_price h₀ hc he
  have hQ := (((hfit.1.trans hp).trans hxy.reaches).trans hq).physical_price h₀ hc he
  have hk : D.step X Y ≤ H := by
    by_cases h : X = Y
    · subst Y
      exact hp.physical_price hP hc he
    · exact hc hxy.1 (hxy.2 h).1 (hxy.2 h).2
  have h₁ := hk.trans (le_add_of_nonneg_right ((hn _).trans hP))
  exact ⟨h₁, hl.diff_bound hs hn hxy.1 hk hP, hl.diff_bound_rev hs hn hxy.1 hk hQ,
    (hs hxy.1).le.trans h₁⟩

end Planar.Sweep.Model
end

-- Planar.SweepPhysicalChild
section
/-!
# Physical bounds under a change of reference

Each child step and all of its differences are read against two possible
pairs of bracketing gaps in the parent. Only the single inserted passage
containing the selected child step is used.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] [Fintype α]
  {F : Model α R} {D : Model α K}
  {S T U V W X Y Z L N A B O P Q : Finset α}
  {β k : R} {H : K}

theorem child_antitone (hx : X ⊆ S) (hy : Y ⊆ S) (hd : Disjoint S O) :
    child O Y ⊆ child O X ↔ X ⊆ Y := by
  constructor
  · intro h
    have hh : (X ∪ O) ∩ S ⊆ (Y ∪ O) ∩ S :=
      inter_subset_inter_right (compl_subset_compl.mp h)
    rwa [shore_inter hx hd, shore_inter hy hd] at hh
  · exact fun h => compl_subset_compl.mpr (union_subset_union_left h)

theorem child_as_diff (O X : Finset α) : child O X = Oᶜ \ X := by
  rw [child, compl_union, sdiff_eq_inter_compl, inter_comm]

variable [LinearOrder R] [LinearOrder K]

/-- Difference prices between two bracketing positions are independent of
the orientation of the parent. -/
theorem Physical.band
    (h : (F.Physical D L N β H ∧ F.Fits L N β A B) ∨
      (F.Physical D Nᶜ Lᶜ β H ∧ F.Fits Nᶜ Lᶜ β Bᶜ Aᶜ))
    (hs : F.StepSymmetric)
    (ha : F.Reaches (· < β) A P) (hp : F.Reaches (· < β) P X)
    (hxy : F.Atomic (· < β) X Y) (hq : F.Reaches (· < β) Y Q)
    (hb : F.Reaches (· < β) Q B) :
    D.step (X \ P) (Y \ P) ≤ H ∧ D.step (Q \ Y) (Q \ X) ≤ H := by
  rcases h with ⟨hbnd, hfit⟩ | ⟨hbnd, hfit⟩
  · have hh := hbnd (hfit.shrink ha hb) hp hxy hq
    exact ⟨hh.2.1, hh.2.2.1⟩
  · have hh := hbnd (hfit.shrink (hs.reaches hb) (hs.reaches ha))
      (hs.reaches hq) (hxy.reverse hs) (hs.reaches hp)
    simpa only [rev_movement] using And.intro hh.2.2.1 hh.2.1

variable [AddCommGroup R] [IsOrderedAddMonoid R]

theorem Reaches.unflip (hr : F.Reaches (· < F.reset O S k) (child O Y) (child O X))
    (hl : F.Laws) (hs : F.StepSymmetric) (hd : Disjoint S O)
    (hx : X ⊆ S) (hy : Y ⊆ S) (hk : k ≤ β) : F.Reaches (· < β) X Y := by
  have hxy := (child_antitone hx hy hd).mp hr.subset
  have hrev := hs.reaches hr
  simp only [child, compl_compl] at hrev
  have h := hrev.changeShore hl hxy (hd.mono_left hy)
  apply h.transfer (F := F) (fun _ h => h)
  intro U V _ huv hv hb
  have hle := sub_le_iff_le_add.mp (hl.step_delta hd huv.1 (hv.trans hy))
  rw [add_comm] at hle
  exact (hle.trans_lt (lt_sub_iff_add_lt.mp hb)).trans_le hk

theorem Atomic.unflip (hr : F.Atomic (· < F.reset O S k) (child O Y) (child O X))
    (hl : F.Laws) (hs : F.StepSymmetric) (hd : Disjoint S O)
    (hx : X ⊆ S) (hy : Y ⊆ S) (hk : k ≤ β) : F.Atomic (· < β) X Y := by
  have hxy := (child_antitone hx hy hd).mp hr.1
  refine ⟨hxy, ?_⟩
  intro hn
  obtain ⟨hp, hb⟩ := hr.2 (fun he => hn (child_unique hy hx hd he).symm)
  rw [child_diff hxy (hd.mono_left hy)] at hp
  rw [child, child, hs (union_subset_union_left hxy)] at hb
  have hle := sub_le_iff_le_add.mp (hl.step_delta hd hxy hy)
  rw [add_comm] at hle
  exact ⟨hp, (hle.trans_lt (lt_sub_iff_add_lt.mp hb)).trans_le hk⟩

/-- An arbitrary number of changes of shore preserves the original
uniform bound. No factor is lost in this induction step. -/
theorem physical_child (hl : F.Laws) (hs : F.StepSymmetric) (hd : Disjoint S O)
    (hk : k ≤ β) (hxs : F.Reaches (· < β) X S) (hso : F.Reaches (· < β) S Oᶜ)
    (hparent : (F.Physical D L N β H ∧ F.Fits L N β X Oᶜ) ∨
      (F.Physical D Nᶜ Lᶜ β H ∧ F.Fits Nᶜ Lᶜ β Oᶜᶜ Xᶜ)) :
    F.Physical D (child O S) (child O X) (F.reset O S k) H := by
  intro P A B Q hfit hp hab hq
  obtain ⟨h₀, T, ht, hm, h₁⟩ := hfit
  have ha := h₀.trans hp
  have hb := ha.trans hab.reaches
  have hq' := hb.trans hq
  have htot := hq'.trans h₁
  obtain ⟨U, hxu, hus, rfl, hu, _⟩ :=
    Supported.child ⟨htot, hm⟩ hs hl hxs.subset hd ht
  have hqx := h₁.subset.trans ht
  have hbx := hq.subset.trans hqx
  have hax := hab.1.trans hbx
  obtain ⟨P', hxp, hps, rfl⟩ := child_inverse hxs.subset h₀.subset (hp.subset.trans hax)
  obtain ⟨A', hxa, has, rfl⟩ := child_inverse hxs.subset ha.subset hax
  obtain ⟨B', hxb, hbs, rfl⟩ := child_inverse hxs.subset hb.subset hbx
  obtain ⟨Q', hxq, hqs, rfl⟩ := child_inverse hxs.subset hq'.subset hqx
  have hleft := hxs.meet hl (downward_lt _) (hl.restore_min hd hu) hxu
  have hXQ := hleft.trans (h₁.unflip hl hs hd hus hqs hk)
  have hQB := hq.unflip hl hs hd hqs hbs hk
  have hBA := hab.unflip hl hs hd hbs has hk
  have hAP := hp.unflip hl hs hd has hps hk
  have hPO := (h₀.unflip hl hs hd hps Subset.rfl hk).trans hso
  have hinner := Physical.band hparent hs hXQ hQB hBA hAP hPO
  have houter := Physical.band hparent hs (.refl _) (hXQ.trans hQB) hBA
    (hAP.trans hPO) (.refl _)
  have hQA := hQB.subset.trans hBA.1
  have hBP := hBA.1.trans hAP.subset
  rw [child_diff hAP.subset (hd.mono_left hps), child_diff hBP (hd.mono_left hps),
    child_diff hQB.subset (hd.mono_left hbs), child_diff hQA (hd.mono_left has),
    child_diff hxb (hd.mono_left hbs), child_diff hxa (hd.mono_left has),
    child_as_diff O A', child_as_diff O B']
  exact ⟨houter.2, hinner.2, hinner.1, houter.1⟩

end Planar.Sweep.Model
end

-- Planar.SweepCountPack
section
/-!
# Disjoint families of movements and shore components

Cut counts are additive on separated components. For disjoint sets
that each weakly decrease the order when added to a common base, their
total order is at most twice that of the base. This gives the numerical
packing estimates used in §7 and in the later restricted searches.
-/

namespace Planar.Sweep

open Finset Demand

variable {α ι : Type*} [DecidableEq α] {es : Edges α}
  {X Y S O D A B C W U V E H P Q L N : Finset α}
  {s : Finset ι} {f : ι → Finset α}

theorem Component.same (h : Component es D X) (h' : Component es C X)
    (hh : ¬ Disjoint D C) : D = C := by
  obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hh
  exact Subset.antisymm (h.connected.trapped h.subset h'.closed ⟨a,ha,ha'⟩)
    (h'.connected.trapped h'.subset h.closed ⟨a,ha',ha⟩)

theorem Component.disjoint (h : Component es D X) (h' : Component es C X)
    (hne : D ≠ C) : Disjoint D C := by
  by_contra hn
  exact hne (h.same h' hn)

theorem cutSize_components_le {t : Finset (Finset α)}
    (hc : ∀ D ∈ t, Component es D X) :
    ∑ D ∈ t, cutSize es D ≤ cutSize es X := by
  induction t using Finset.induction_on generalizing X with
  | empty => simpa only [sum_empty] using cutSize_nonneg es X
  | @insert D t hD ih =>
    have hd := hc D (mem_insert_self ..)
    have hsub : ∀ C ∈ t, Component es C (X \ D) := by
      intro C hh
      have hh' := hc C (mem_insert_of_mem hh)
      exact hh'.restrict (subset_sdiff.mpr ⟨hh'.subset,
        hh'.disjoint hd (fun h => hD (h ▸ hh))⟩) sdiff_subset
    rw [sum_insert hD,hd.cut_add]
    exact add_le_add le_rfl (ih hsub)

theorem crossSize_pack (es : Edges α) (hd : ∀ i ∈ s, Disjoint B (f i))
    (hpair : (s : Set ι).PairwiseDisjoint f) :
    ∑ i ∈ s, crossSize es B (f i) = crossSize es B (s.biUnion f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [crossSize_zero (es := es) (X := B) (Y := ∅)
      (by intro h; exact not_nonempty_empty h.symm.nonempty_left)]
  | @insert i s hi ih =>
    have hh : ∀ j ∈ s, Disjoint B (f j) := fun j hj => hd j (mem_insert_of_mem hj)
    have hp : (s : Set ι).PairwiseDisjoint f :=
      fun _ hj _ hk h => hpair (mem_insert_of_mem hj) (mem_insert_of_mem hk) h
    have hdis : Disjoint (f i) (s.biUnion f) := by
      apply (disjoint_biUnion_right ..).mpr
      intro j hj
      exact hpair (mem_insert_self ..) (mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    rw [sum_insert hi,biUnion_insert,ih hh hp,
      crossSize_union es (hd i (mem_insert_self ..)) ((disjoint_biUnion_right ..).mpr hh) hdis]

theorem cutSize_pack (hd : ∀ i ∈ s, Disjoint B (f i))
    (hpair : (s : Set ι).PairwiseDisjoint f)
    (hle : ∀ i ∈ s, cutSize es (B ∪ f i) ≤ cutSize es B) :
    ∑ i ∈ s, cutSize es (f i) ≤ 2 * cutSize es B := by
  have hh : ∀ i ∈ s, cutSize es (f i) ≤ 2 * crossSize es B (f i) := by
    intro i hi
    have h := hle i hi
    have h' := cutSize_union es (hd i hi)
    omega
  apply (sum_le_sum hh).trans
  rw [← mul_sum, crossSize_pack es hd hpair]
  exact mul_le_mul_of_nonneg_left (crossSize_cut es ((disjoint_biUnion_right ..).mpr hd))
    (by decide)

/-- Positive integer site masses are allowed, as are zero masses. -/
def mass (w : α → ℕ) (X : Finset α) : ℤ := ∑ a ∈ X, (w a : ℤ)

omit [DecidableEq α] in
theorem mass_mono (w : α → ℕ) (h : X ⊆ Y) : mass w X ≤ mass w Y :=
  sum_le_sum_of_subset_of_nonneg h (fun a _ _ => Int.natCast_nonneg (w a))

theorem mass_union (w : α → ℕ) (hd : Disjoint X Y) :
    mass w (X ∪ Y) = mass w X + mass w Y := sum_union hd

theorem mass_pack [Fintype α] (w : α → ℕ) (hpair : (s : Set ι).PairwiseDisjoint f) :
    ∑ i ∈ s, mass w (f i) ≤ mass w univ := by
  apply le_trans _ (mass_mono w (subset_univ (s.biUnion f)))
  unfold mass
  rw [sum_biUnion hpair]

theorem card_le_three_of_sum {g : ι → ℤ} {b : ℤ} (hb : 0 ≤ b)
    (hle : ∀ i ∈ s, b ≤ g i) (hs : ∑ i ∈ s, g i < 4 * b) : s.card ≤ 3 := by
  by_contra! h
  have hh := (sum_le_sum hle).trans_lt hs
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.not_ge (mul_le_mul_of_nonneg_right (by omega) hb)

variable [Fintype α] {ds : Charges α} {masks : Finset α → Prop} {c : ℤ}

/-- The uniform three-component bound. The initialization premise
is only used for free components on the given shore. -/
theorem small_free (w : α → ℕ) (K : ℕ) {t : Finset (Finset α)}
    (ht : ∀ D ∈ t, Component es D X ∧ D ⊆ A ∧ ¬ Permitted es ds masks c A D)
    (hm : 2 * mass w univ ≤ 3 * (K : ℤ)) (hx : cutSize es X ≤ 4 * ((K : ℤ) + 1))
    (hi : ∀ D, Component es D X → D ⊆ A →
      5 * cutSize es D + 8 * mass w D < 8 * ((K : ℤ) + 1) → Direct ds masks c D) :
    t.card ≤ 3 := by
  apply card_le_three_of_sum (g := fun D => 5 * cutSize es D + 8 * mass w D)
    (b := 8 * ((K : ℤ) + 1)) (by omega)
  · intro D hD
    obtain ⟨hd,ha,hnot⟩ := ht D hD
    exact le_of_not_gt fun h => hnot ((hi D hd ha h).permits ha Subset.rfl)
  · have hc := cutSize_components_le (t := t) (fun D hD => (ht D hD).1)
    have hpair : (t : Set (Finset α)).PairwiseDisjoint (fun D => D) :=
      fun D hD E hE h => (ht D hD).1.disjoint (ht E hE).1 h
    have hu := mass_pack w hpair
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    omega

end Planar.Sweep
end

-- Planar.SweepPackExterior
section
/-!
# Exterior components of a minimum group

Once group minimality is known relative to the original free set, a
permitted connected group is direct. Any exterior component disjoint
from the fixed sites would give an improvement if it were direct.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c : ℤ}
  {X Y S O D A B C W U V E H P Q L N : Finset α}

structure MinimalGroup (es : Edges α) (ds : Charges α) (masks : Finset α → Prop)
    (c : ℤ) (A B : Finset α) : Prop where
  nonempty : B.Nonempty
  spans : Spans es B
  free : B ⊆ A
  direct : Direct ds masks c B
  strict : ∀ ⦃U⦄, B ⊂ U → Permitted es ds masks c A U →
    (refined ds es (Permitted es ds masks c A)).price B <
      (refined ds es (Permitted es ds masks c A)).price U

theorem MinimalGroup.of_permitted (hn : B.Nonempty) (hs : Spans es B)
    (hp : Permitted es ds masks c A B)
    (hm : ∀ ⦃U⦄, B ⊂ U → Permitted es ds masks c A U →
      (refined ds es (Permitted es ds masks c A)).price B <
      (refined ds es (Permitted es ds masks c A)).price U) :
    MinimalGroup es ds masks c A B := by
  obtain ⟨U,hbu,hua,hd⟩ := hp.cover hn hs
  refine ⟨hn,hs,hp.free,hd.restrict hbu ?_,hm⟩
  by_cases hu : U ⊆ B
  · rw [Subset.antisymm hbu hu]
  · have hlt := hm ⟨hbu,hu⟩ (hd.permits hua Subset.rfl)
    exact (Prod.Lex.toLex_le_toLex'.mp hlt.le).1

theorem MinimalGroup.permitted (h : MinimalGroup es ds masks c A B) :
    Permitted es ds masks c A B := h.direct.permits h.free Subset.rfl

theorem MinimalGroup.lt_of_add (h : MinimalGroup es ds masks c A B)
    (hd : Disjoint B X) (hn : X.Nonempty)
    (hp : Permitted es ds masks c A (B ∪ X)) :
    (refined ds es (Permitted es ds masks c A)).price B <
      (refined ds es (Permitted es ds masks c A)).price (B ∪ X) := by
  obtain ⟨a,ha⟩ := hn
  exact h.strict ⟨subset_union_left,fun hh =>
    disjoint_left.mp hd (hh (mem_union_right _ ha)) ha⟩ hp

variable [Fintype α]

theorem Filling.single (hf : Filling es ds masks c)
    (hn : B.Nonempty) (hs : Spans es B) (hd : Direct ds masks c B)
    (hh : Component es D Bᶜ) (hdir : Direct ds masks c D) :
    Direct ds masks c (B ∪ D) := by
  apply hf hn hs hd subset_union_left
  intro H hH
  by_cases he : H = D
  · subst H
    exact .inl ⟨subset_union_right,hdir⟩
  · exact .inr (disjoint_union_right.mpr ⟨hH.exterior_disjoint,hH.disjoint hh he⟩)

theorem MinimalGroup.exterior_not_direct (h : MinimalGroup es ds masks c A B)
    (hf : Filling es ds masks c) (hd : ∀ d ∈ ds, Spans es d.1)
    (hh : Component es D Bᶜ) (ha : D ⊆ A) : ¬ Direct ds masks c D := by
  intro hdir
  have hnew := hf.single h.nonempty h.spans h.direct hh hdir
  have hlt := h.lt_of_add hh.exterior_disjoint.symm hh.nonempty
    (hnew.permits (union_subset h.free ha) Subset.rfl)
  exact hlt.not_ge ((refined_ends ds es _ subset_union_left).2.trans_eq (hh.initial_price hd))

/-- The remaining exterior conclusion of the marking lemma in §5. -/
def ExteriorRule (es : Edges α) (ds : Charges α) (masks : Finset α → Prop) (c : ℤ) :=
  ∀ ⦃B⦄, B.Nonempty → Spans es B → cost ds B B ≤ c →
    ∀ ⦃D E⦄, Component es D Bᶜ → Component es E Bᶜ →
      ¬ Direct ds masks c D → ¬ Direct ds masks c E → D = E

theorem MinimalGroup.exterior_le_two (h : MinimalGroup es ds masks c Pᶜ B)
    (hp : Spans es P) (hf : Filling es ds masks c) (hr : ExteriorRule es ds masks c)
    (hd : ∀ d ∈ ds, Spans es d.1) {t : Finset (Finset α)}
    (ht : ∀ D ∈ t, Component es D Bᶜ) : t.card ≤ 2 := by
  have h₁ : (t.filter (· ⊆ Pᶜ)).card ≤ 1 := by
    apply card_le_one.mpr
    intro D hD E hE
    obtain ⟨hD,hda⟩ := mem_filter.mp hD
    obtain ⟨hE,hea⟩ := mem_filter.mp hE
    exact hr h.nonempty h.spans h.direct.1 (ht D hD) (ht E hE)
      (h.exterior_not_direct hf hd (ht D hD) hda)
      (h.exterior_not_direct hf hd (ht E hE) hea)
  have h₂ : (t.filter (fun D => ¬ D ⊆ Pᶜ)).card ≤ 1 := by
    apply card_le_one.mpr
    intro D hD E hE
    obtain ⟨hD,hda⟩ := mem_filter.mp hD
    obtain ⟨hE,hea⟩ := mem_filter.mp hE
    obtain ⟨a,ha,hap⟩ := not_subset.mp hda
    obtain ⟨b,hb,hbp⟩ := not_subset.mp hea
    have hpb : P ⊆ Bᶜ := fun _ h' => mem_compl.mpr fun hh => mem_compl.mp (h.free hh) h'
    have hsub := hp.trapped hpb (ht D hD).closed ⟨a,notMem_compl.mp hap,ha⟩
    exact (ht D hD).same (ht E hE) (fun hh =>
      disjoint_left.mp hh (hsub (notMem_compl.mp hbp)) hb)
  have hsum := card_filter_add_card_filter_not (s := t) (fun D => D ⊆ Pᶜ)
  omega

end Planar.Sweep
end

-- Planar.SweepPackSmall
section
/-!
# Small additions to a minimum group

If a small witness contains a component outside every marked mask,
this component is heavy. Its exterior components are therefore direct,
and a disjoint second witness cannot exist.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {masks : Finset α → Prop} {c Λ : ℤ}
  {X Y S O D A B C W U V E H P Q L N : Finset α}
  {w : α → ℕ} {p : Finset α → Prop}

def OrderRule (es : Edges α) (ds : Charges α) (c Λ : ℤ) :=
  ∀ X, cost ds X X ≤ c ↔ cutSize es X ≤ 2 * Λ

def Priority (es : Edges α) (ds : Charges α) :=
  ∀ ⦃X Y⦄, cost ds X X ≤ cost ds Y Y → cutSize es X ≤ cutSize es Y

def AllDirect (es : Edges α) (ds : Charges α) (masks : Finset α → Prop)
    (c : ℤ) (X : Finset α) :=
  ∀ ⦃D⦄, Component es D X → Direct ds masks c D

/-- Only the case of disjoint additions to a connected base is needed
for the packing argument. -/
def Attachment (es : Edges α) (ds : Charges α) (masks : Finset α → Prop)
    (c Λ : ℤ) :=
  ∀ ⦃B X⦄, B.Nonempty → Spans es B → Direct ds masks c B → Disjoint B X →
    cutSize es X ≤ Λ → AllDirect es ds masks c X → cost ds (B ∪ X) (B ∪ X) ≤ c →
      AllDirect es ds masks c (B ∪ X)

theorem AllDirect.permits (h : AllDirect es ds masks c X) (ha : X ⊆ A) :
    Permitted es ds masks c A X :=
  fun _ hd => ⟨_,Subset.rfl,hd.subset.trans ha,h hd⟩

theorem Direct.of_subset (h : Direct ds masks c Y) (hx : X ⊆ Y)
    (hl : cost ds X X ≤ c) : Direct ds masks c X := by
  obtain ⟨_,U,hu,hsub⟩ := h
  exact ⟨hl,U,hu,hx.trans hsub⟩

theorem Component.refined_le (h : Component es D X) (hd : ∀ d ∈ ds, Spans es d.1) :
    (refined ds es p).price D ≤ (refined ds es p).price X := by
  apply refined_le_of_spans p hd
  intro E hc
  rw [fee_state,fee_state]
  exact bit_mono (h.split hc)

def Addition (es : Edges α) (ds : Charges α) (A B X : Finset α) :=
  X.Nonempty ∧ X ⊆ A \ B ∧
    (refined ds es (fun _ => True)).price (B ∪ X) ≤
      (refined ds es (fun _ => True)).price B

theorem Addition.disjoint (h : Addition es ds A B X) : Disjoint B X :=
  (subset_sdiff.mp h.2.1).2.symm

theorem Addition.strict (h : Addition es ds A B X) (hc : Connects es)
    (hn : B.Nonempty) :
    (refined ds es p).price (B ∪ X) < (refined ds es p).price B := by
  apply lt_of_le_of_ne h.2.2
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := h.1
  intro he
  have he' := refined_eq_of_agree hc he a (iff_of_true (mem_union_left _ ha) ha)
  exact disjoint_left.mp h.disjoint (he' ▸ mem_union_right B hb) hb

theorem Addition.cost_le (h : Addition es ds A B X) :
    cost ds (B ∪ X) (B ∪ X) ≤ cost ds B B :=
  (Prod.Lex.toLex_le_toLex'.mp h.2.2).1

theorem MinimalGroup.non_direct (h : MinimalGroup es ds masks c A B)
    (ha : Attachment es ds masks c Λ)
    (hx : Addition es ds A B X) (hsmall : cutSize es X ≤ Λ) :
    ∃ D, Component es D X ∧ ¬ Direct ds masks c D := by
  by_contra hn
  have hdir : AllDirect es ds masks c X := fun D hd => by
    by_contra hd'
    exact hn ⟨D,hd,hd'⟩
  have hdir' := ha h.nonempty h.spans h.direct hx.disjoint hsmall hdir
    (hx.cost_le.trans h.direct.1)
  exact (h.lt_of_add hx.disjoint hx.1 (hdir'.permits
    (union_subset h.free (hx.2.1.trans sdiff_subset)))).not_ge hx.2.2

variable [Fintype α]

def SmallDirect (es : Edges α) (ds : Charges α) (masks : Finset α → Prop)
    (c Λ : ℤ) (w : α → ℕ) :=
  ∀ ⦃D⦄, D.Nonempty → Spans es D → cutSize es D ≤ Λ →
    2 * mass w D ≤ mass w univ → Direct ds masks c D

theorem SmallDirect.exterior (h : SmallDirect es ds masks c Λ w)
    (hn : D.Nonempty) (hs : Spans es D) (hl : cutSize es D ≤ Λ)
    (hd : ¬ Direct ds masks c D) : AllDirect es ds masks c Dᶜ := by
  intro E he
  have heavy : mass w univ < 2 * mass w D :=
    lt_of_not_ge (fun hh => hd (h hn hs hl hh))
  have hm := mass_mono w (subset_univ (E ∪ D))
  rw [mass_union w he.exterior_disjoint] at hm
  have he' := he.cut_le
  rw [cutSize_compl] at he'
  exact h he.nonempty he.connected (he'.trans hl) (by omega)

theorem MinimalGroup.no_addition (h : MinimalGroup es ds masks c A B)
    (hc : Connects es) (hd : ∀ d ∈ ds, Spans es d.1)
    (hdir : AllDirect es ds masks c Dᶜ) (hdis : Disjoint D (B ∪ Y)) :
    ¬ Addition es ds A B Y := by
  intro hy
  obtain ⟨H,hh,hbh⟩ := h.spans.component h.nonempty
    (subset_union_left (s₁ := B) (s₂ := Y))
  have hsub : H ⊆ Dᶜ := fun _ ha =>
    mem_compl.mpr (fun hh' => disjoint_left.mp hdis hh' (hh.subset ha))
  obtain ⟨E,he,hhe⟩ := hh.connected.component hh.nonempty hsub
  have hcost := (hh.cost_le hd).trans (hy.cost_le.trans h.direct.1)
  have hdir' := (hdir he).of_subset hhe hcost
  have hlt : (refined ds es (Permitted es ds masks c A)).price H <
      (refined ds es (Permitted es ds masks c A)).price B :=
    (hh.refined_le hd).trans_lt (hy.strict hc h.nonempty)
  have hstr : B ⊂ H := ⟨hbh,fun hh' => hlt.ne (congrArg _ (Subset.antisymm hh' hbh))⟩
  have hfree := hh.subset.trans (union_subset h.free (hy.2.1.trans sdiff_subset))
  exact hlt.not_ge (h.strict hstr (hdir'.permits hfree Subset.rfl)).le

theorem MinimalGroup.unique_of_small (h : MinimalGroup es ds masks c A B)
    (hc : Connects es) (hd : ∀ d ∈ ds, Spans es d.1)
    (ha : Attachment es ds masks c Λ) (hs : SmallDirect es ds masks c Λ w)
    (hx : Addition es ds A B X) (hl : cutSize es X ≤ Λ)
    (hy : Addition es ds A B Y) (hxy : Disjoint X Y) : False := by
  obtain ⟨D,hD,hn⟩ := h.non_direct ha hx hl
  have hdir := hs.exterior hD.nonempty hD.connected (hD.cut_le.trans hl) hn
  have hdis := (disjoint_union_right.mpr ⟨hx.disjoint.symm,hxy⟩).mono_left hD.subset
  exact h.no_addition hc hd hdir hdis hy

end Planar.Sweep
end

-- Planar.SweepCharges
section
/-!
# The weights for ordinary edges and faces

The integer charge is computed on an actual list of demands. Ordinary
edges occur with multiplicity and may repeat the support of a face.
The perturbation order is independent of this charge order.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {fs : List (Finset α)}
  {X Y S O D A B C W U V E H P Q L N : Finset α}
  {t K : ℕ} {u : ℤ}

def faces (fs : List (Finset α)) : Charges α := fs.map fun X => (X,1)

def weighted (es : Edges α) (fs : List (Finset α)) (t : ℕ) :=
  ordinary es t ++ faces fs

def threshold (t : ℕ) (u : ℤ) := (t : ℤ) * (2 * u) + u

def weight (K n : ℕ) := 4 * (K + 1) + n + 1

theorem threshold_eq (t : ℕ) (u : ℤ) : threshold t u = (2 * (t : ℤ) + 1) * u := by
  rw [threshold,← mul_assoc,mul_comm (t : ℤ),add_mul,one_mul]

theorem weight_priority (K n : ℕ) : n < weight K n := by unfold weight; omega

theorem weight_dominates (K n : ℕ) : (K : ℤ) + 1 < (weight K n : ℤ) := by
  unfold weight
  omega

theorem weighted_spans (hf : ∀ F ∈ fs, Spans es F) (t : ℕ) :
    ∀ d ∈ weighted es fs t, Spans es d.1 := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact ordinary_spans es t _ hd
  · obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hd
    exact hf F hF

theorem cost_append (ds es : Charges α) (X Y : Finset α) :
    cost (ds ++ es) X Y = cost ds X Y + cost es X Y := by
  simp [cost]

theorem ordinary_mul (es : Edges α) (t : ℕ) (X Y : Finset α) :
    cost (ordinary es t) X Y = (t : ℤ) * cost (ordinary es 1) X Y := by
  induction es with
  | nil => simp [ordinary,cost_nil]
  | cons e es ih =>
    simp only [ordinary,List.map_cons,cost_cons,Int.natCast_one,one_mul,mul_add]
    rw [show cost (es.map fun e => ({e.1,e.2},t)) X Y =
      (t : ℤ) * cost (es.map fun e => ({e.1,e.2},1)) X Y from ih]

theorem weighted_cost (es : Edges α) (fs : List (Finset α)) (t : ℕ) (X Y : Finset α) :
    cost (weighted es fs t) X Y = (t : ℤ) * cost (ordinary es 1) X Y + cost (faces fs) X Y := by
  rw [weighted,cost_append,ordinary_mul]

theorem weighted_state (es : Edges α) (fs : List (Finset α)) (t : ℕ) (X : Finset α) :
    cost (weighted es fs t) X X = (t : ℤ) * cutSize es X + cost (faces fs) X X :=
  weighted_cost ..

theorem faces_le_length (fs : List (Finset α)) (X Y : Finset α) :
    cost (faces fs) X Y ≤ (fs.length : ℤ) := by
  induction fs with
  | nil => simp [faces,cost_nil]
  | cons F fs ih =>
    have h : fee F X Y ≤ 1 := (bit_bounds _).2
    change cost ((F,1) :: faces fs) X Y ≤ (((F :: fs).length : ℕ) : ℤ)
    rw [cost_cons,Int.natCast_one,one_mul,List.length_cons]
    omega

theorem weighted_primary (ht : fs.length < t)
    (hle : cost (weighted es fs t) X Y ≤ cost (weighted es fs t) U V) :
    cost (ordinary es 1) X Y ≤ cost (ordinary es 1) U V := by
  by_contra! h
  have hh := mul_le_mul_of_nonneg_left (show cost (ordinary es 1) U V + 1 ≤
    cost (ordinary es 1) X Y by omega) (Int.natCast_nonneg t)
  rw [mul_add,mul_one] at hh
  rw [weighted_cost,weighted_cost] at hle
  have hi := (cost_bounds (faces fs) X Y).1
  have hj := faces_le_length fs U V
  omega

theorem weighted_priority (es : Edges α) (ht : fs.length < t) :
    Priority es (weighted es fs t) := fun _ _ h => weighted_primary ht h

/-- Two ordinary transitions per mixed facial demand. -/
def RimBound (es : Edges α) (fs : List (Finset α)) :=
  ∀ ⦃X Y⦄, X ⊆ Y → 2 * cost (faces fs) X Y ≤ cost (ordinary es 1) X Y

theorem weighted_low (h : RimBound es fs) (ht : u < (t : ℤ)) :
    OrderRule es (weighted es fs t) (threshold t u) u := by
  intro X
  have hh : 2 * cost (faces fs) X X ≤ cutSize es X := h (show X ⊆ X from Subset.rfl)
  rw [weighted_state,threshold]
  constructor
  · intro hle
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left (show 2 * u + 1 ≤ cutSize es X by omega)
      (Int.natCast_nonneg t)
    rw [mul_add,mul_one] at hm
    have hn' := (cost_bounds (faces fs) X X).1
    omega
  · intro hle
    exact add_le_add (mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg t)) (by omega)

theorem weighted_affordable (h : RimBound es fs) (ht : (K : ℤ) + 1 ≤ (t : ℤ))
    (hxy : X ⊆ Y) :
    cost (weighted es fs t) X Y < threshold t ((K : ℤ) + 1) ↔
      cost (faces fs) X Y ≤ (K : ℤ) ∧ cost (ordinary es 1) X Y ≤ 2 * ((K : ℤ) + 1) := by
  rw [weighted_cost,threshold]
  have hh := h hxy
  constructor
  · intro hle
    constructor
    · by_contra! hn
      have hm := mul_le_mul_of_nonneg_left
        (show 2 * ((K : ℤ) + 1) ≤ cost (ordinary es 1) X Y by omega) (Int.natCast_nonneg t)
      omega
    · by_contra! hn
      have hm := mul_le_mul_of_nonneg_left
        (show 2 * ((K : ℤ) + 1) + 1 ≤ cost (ordinary es 1) X Y by omega) (Int.natCast_nonneg t)
      rw [mul_add,mul_one] at hm
      have hn' := (cost_bounds (faces fs) X Y).1
      omega
  · rintro ⟨hf,ho⟩
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ho (Int.natCast_nonneg t)) (by omega)

theorem refined_affordable (p : Finset α → Prop) (h : RimBound es fs) (K : ℕ)
    (hxy : X ⊆ Y) :
    (refined (weighted es fs (weight K fs.length)) es p).step X Y <
        cap (threshold (weight K fs.length) ((K : ℤ) + 1)) ↔
      cost (faces fs) X Y ≤ (K : ℤ) ∧ cost (ordinary es 1) X Y ≤ 2 * ((K : ℤ) + 1) := by
  rw [refined_step_lt,weighted_affordable h (weight_dominates ..).le hxy]

end Planar.Sweep
end

-- Planar.SweepUniform
section
/-!
# Uniform estimates in the marked search

We track the original integer bounds for the two unweighted costs
simultaneously with the pressure and group invariants. Neither the
number of restrictions nor their alternating time directions appear
in the bounds.
-/

namespace Planar.Sweep

open Finset Demand

variable {α R J : Type*} [DecidableEq α] [Fintype α]
  {es : Edges α} {ds : Charges α} {fs : List (Finset α)}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}
  {masks : Finset α → Prop} {c : ℤ} {K : ℕ}

def raw (ds : Charges α) : Model α ℤ :=
  ⟨fun _ => True,cost ds⟩

theorem raw_laws (ds : Charges α) : (raw ds).Laws where
  hered := fun _ _ _ _ => trivial
  meet := fun _ _ h Z => cost_pair ds (fun D => fee_meet D h Z)
  join := fun _ _ h Z => cost_pair ds (fun D => fee_join D h Z)

theorem raw_symmetric (ds : Charges α) : (raw ds).StepSymmetric :=
  fun _ _ _ => cost_reverse ..

omit [Fintype α] in
theorem raw_nonneg (ds : Charges α) (X : Finset α) : 0 ≤ (raw ds).price X :=
  (cost_bounds ..).1

omit [Fintype α] in
theorem raw_upper (ds : Charges α) (_h : X ⊆ Y) :
    (raw ds).price Y ≤ (raw ds).step X Y :=
  cost_le ds (fun D => fee_right D X Y)

namespace Model

variable [LinearOrder R] [AddCommGroup R] [IsOrderedAddMonoid R]
  {F : Model α R} {β : R}

structure Uniform (F : Model α R) (es : Edges α) (fs : List (Finset α)) (K : ℕ)
    (L N : Finset α) (β : R) : Prop where
  stable : F.Stable L N β
  edges : F.Physical (raw (ordinary es 1)) L N β (4 * ((K : ℤ) + 1))
  stars : F.Physical (raw (faces fs)) L N β (2 * (K : ℤ))

theorem Uniform.root (hl : F.Laws) (hs : F.Symmetric)
    (ha : ∀ B, F.permit B → B ⊆ univ \ P)
    (h₀ : F.price P < β)
    (hc : ∀ ⦃X Y⦄, X ⊆ Y → F.step X Y < β →
      cost (faces fs) X Y ≤ (K : ℤ) ∧ cost (ordinary es 1) X Y ≤ 2 * ((K : ℤ) + 1)) :
    F.Uniform es fs K P univ β := by
  obtain ⟨hc₁,hc₂⟩ := hc Subset.rfl h₀
  refine ⟨Stable.root hl hs ha β,?_,?_⟩
  · rw [show 4 * ((K : ℤ) + 1) = 2 * ((K : ℤ) + 1) + 2 * ((K : ℤ) + 1) by omega]
    exact physical_root (raw_laws _) (raw_symmetric _) (raw_nonneg _) hc₂
      (fun _ _ h _ hb => (hc h hb).2) (fun _ _ h => raw_upper _ h)
  · rw [show 2 * (K : ℤ) = (K : ℤ) + K by omega]
    exact physical_root (raw_laws _) (raw_symmetric _) (raw_nonneg _) hc₁
      (fun _ _ h _ hb => (hc h hb).1) (fun _ _ h => raw_upper _ h)

omit [IsOrderedAddMonoid R] in
theorem Uniform.gap (h : F.Uniform es fs K L N β) (hfit : F.Fits L N β X X) :
    cutSize es X ≤ 4 * ((K : ℤ) + 1) ∧ cutSize es (N \ X) ≤ 4 * ((K : ℤ) + 1) ∧
    cost (faces fs) X X ≤ 2 * (K : ℤ) ∧ cost (faces fs) (N \ X) (N \ X) ≤ 2 * (K : ℤ) := by
  obtain ⟨ha,hb⟩ := h.edges.gap hfit
  exact ⟨ha,hb,h.stars.gap hfit⟩

omit [IsOrderedAddMonoid R] in
theorem Uniform.exterior (h : F.Uniform es fs K L N β)
    (ht : X ⊆ N) (hx : F.Supported (· < β) L X) :
    cutSize es (N \ X)ᶜ ≤ 4 * ((K : ℤ) + 1) ∧
    cost (faces fs) (N \ X)ᶜ (N \ X)ᶜ ≤ 2 * (K : ℤ) :=
  ⟨h.edges.exterior (raw_symmetric _).states ht hx,
    h.stars.exterior (raw_symmetric _).states ht hx⟩

omit [IsOrderedAddMonoid R] in
theorem Uniform.step (h : F.Uniform es fs K L N β) (hfit : F.Fits L N β X Y)
    (ha : F.Atomic (· < β) X Y) :
    cost (ordinary es 1) X Y ≤ 4 * ((K : ℤ) + 1) ∧ cost (faces fs) X Y ≤ 2 * (K : ℤ) :=
  ⟨(h.edges hfit (.refl _) ha (.refl _)).1,(h.stars hfit (.refl _) ha (.refl _)).1⟩

variable [LinearOrder J] [AddCommGroup J] [IsOrderedAddMonoid J]
  {M : Model α J} {π : J → R} {p q r : List (Step α)} {e : Step α}

/-- Passing to a child on either side of the crossing. The parent
interval from X to the complement of O must lie in the capped portion.
The two reachability witnesses split it at S. -/
theorem Anchor.child_uniform (ha : M.Anchor L S e.1 Z X (M.key e) p)
    (ho : M.FixedOpt L N (p ++ q ++ e :: r))
    (hq : M.Passage S e.1 q) (ht : M.Passage e.1 N (e :: r))
    (hl : M.Laws) (hf : F.Laws) (hs : F.Separates L N) (href : M.Refines F π)
    (hsym : F.StepSymmetric) (hmove : F.MovementLaw)
    (hd : Disjoint S O) (hk : π (M.key e) < β)
    (hxs : F.Reaches (· < β) X S) (hso : F.Reaches (· < β) S Oᶜ)
    (hparent : (F.Uniform es fs K L N β ∧ F.Fits L N β X Oᶜ) ∨
      (F.Uniform es fs K Nᶜ Lᶜ β ∧ F.Fits Nᶜ Lᶜ β Oᶜᶜ Xᶜ)) :
    F.Uniform es fs K (child O S) (child O X) (F.reset O S (π (M.key e))) := by
  refine ⟨ha.child_stable ho hq ht hl hf hs href hsym hmove hd hk ?_,?_,?_⟩
  · exact hparent.imp (fun h => ⟨h.1.stable,h.2.shrink (.refl _) hso⟩)
      (fun h => ⟨h.1.stable,h.2.shrink (hsym.reaches hso) (.refl _)⟩)
  · exact physical_child hf hsym hd hk.le hxs hso
      (hparent.imp (fun h => ⟨h.1.edges,h.2⟩) (fun h => ⟨h.1.edges,h.2⟩))
  · exact physical_child hf hsym hd hk.le hxs hso
      (hparent.imp (fun h => ⟨h.1.stars,h.2⟩) (fun h => ⟨h.1.stars,h.2⟩))

end Model

theorem marked_uniform_root (h : RimBound es fs) (K : ℕ) (masks : Finset α → Prop) (c : ℤ)
    (h₀ : cost (weighted es fs (weight K fs.length)) P P <
      threshold (weight K fs.length) ((K : ℤ) + 1)) :
    let ds := weighted es fs (weight K fs.length)
    let p := Permitted es ds masks c Pᶜ
    (refined ds es p).Uniform es fs K P univ (cap (threshold (weight K fs.length) ((K : ℤ) + 1))) := by
  intro ds p
  apply Model.Uniform.root (refined_laws ds es (Permitted.hereditary ..))
    (refined_symmetric ..).states _ ((refined_step_lt ..).mpr h₀)
  · exact fun _ _ hxy => (refined_affordable p h K hxy).mp
  · intro B hp
    exact Permitted.free hp

end Planar.Sweep
end

-- Planar.MachineMinimize
section
/-!
# Interval minimizers for the three sweep prices

The main integer cost is handled in unary. Later digits are handled by
the implication tests, never by constructing an exponentially large
capacity. The permission predicate is irrelevant on stationary prices.
-/

namespace Planar.Stack.Cut.Hyper
open Relation
variable {X : Type} {x : X → Word} {V : X → Type} (d : Domain x V)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {L U : ∀ i, Finset (V i)} {ds : ∀ i, Demand.Charges (V i)}
    {es : ∀ i, Demand.Edges (V i)} {l : ∀ i, List (V i)} {s : X → Bool}

def Interval {A : Type} (L U S : Finset A) := L ⊆ S ∧ S ⊆ U

theorem interval {A : Type} {L U S : Finset A} :
    Allowed (fun _ _ => False) L U S ↔ Interval L U S :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun _ _ h => h.elim⟩⟩

theorem minOn {A T : Type} [LinearOrder T] {L U S : Finset A} (M : Sweep.Model A T)
    (h : Optimal (Interval L U) M.price S) : M.MinOn L U S :=
  ⟨h.1.1,h.1.2,fun _ hl hu => h.2 _ ⟨hl,hu⟩⟩

theorem family (hl : Can x (fun i => d.subsetCode i (L i)))
    (hu : Can x (fun i => d.subsetCode i (U i)))
    (hd : Can x (fun i => pack (demandCode d i) (ds i))) :
    let b := fun i => expand (ds i)
    ∃ Q : ∀ i, Node (V i) (b i).length → Node (V i) (b i).length → Prop,
      Can x (fun i => (vertices d (expanded d hd).listLength).relCode i (Q i)) ∧
      ∀ i, L i ⊆ U i → Describes (b i).get (Q i)
        (Optimal (Interval (L i) (U i)) (fun S => Demand.cost (ds i) S S)) := by
  obtain ⟨Q,hq,spec⟩ := optimize d hl hu (R := fun _ _ _ => False)
    (d.product d).empty (expanded d hd)
  refine ⟨Q,hq,fun i hi => ?_⟩
  have h := spec i ⟨L i,interval.mpr ⟨Finset.Subset.refl _,hi⟩⟩
  apply h.congr
  intro S
  simp only [Optimal,interval,total_expand]

theorem rawMinimum (hl : Can x (fun i => d.subsetCode i (L i)))
    (hu : Can x (fun i => d.subsetCode i (U i)))
    (hd : Can x (fun i => pack (demandCode d i) (ds i))) :
    ∃ S : ∀ i, Finset (V i), Can x (fun i => d.subsetCode i (S i)) ∧
      ∀ i, L i ⊆ U i → (Sweep.raw (ds i)).MinOn (L i) (U i) (S i) := by
  obtain ⟨Q,hq,spec⟩ := family d hl hu hd
  exact ⟨_,select d (expanded d hd).listLength hq,fun i hi =>
    minOn _ (spec i hi).choose⟩

theorem refinedMinimum (p : ∀ i, Finset (V i) → Prop)
    (hl : Can x (fun i => d.subsetCode i (L i))) (hu : Can x (fun i => d.subsetCode i (U i)))
    (hd : Can x (fun i => pack (demandCode d i) (ds i)))
    (he : Can x (fun i => pack (edgeCode d i) (es i))) :
    ∃ S : ∀ i, Finset (V i), Can x (fun i => d.subsetCode i (S i)) ∧
      ∀ i, L i ⊆ U i → (Demand.refined (ds i) (es i) (p i)).MinOn (L i) (U i) (S i) := by
  obtain ⟨Q,hq,spec⟩ := family d hl hu hd
  have hn := (expanded d hd).listLength
  have ha := greedyEdges d hn hq he
  exact ⟨_,select d hn ha,fun i hi => minOn _ ((spec i hi).edges (es i)).choose⟩

theorem signedMinimum (p : ∀ i, Finset (V i) → Prop)
    (hl : Can x (fun i => d.subsetCode i (L i))) (hu : Can x (fun i => d.subsetCode i (U i)))
    (hd : Can x (fun i => pack (demandCode d i) (ds i)))
    (he : Can x (fun i => pack (edgeCode d i) (es i)))
    (hv : Can x (fun i => pack (d.code i) (l i))) (hs : Can x (fun i => [s i])) :
    ∃ S : ∀ i, Finset (V i), Can x (fun i => d.subsetCode i (S i)) ∧
      ∀ i, L i ⊆ U i →
        (Demand.make (ds i) (es i) (p i) (l i) (s i)).MinOn (L i) (U i) (S i) := by
  obtain ⟨Q,hq,spec⟩ := family d hl hu hd
  have hn := (expanded d hd).listLength
  have ha := greedySites d hn (greedyEdges d hn hq he) hv hs
  exact ⟨_,select d hn ha,fun i hi =>
    minOn _ (((spec i hi).edges (es i)).sites (s i) (l i)).choose⟩

end Planar.Stack.Cut.Hyper
end

-- Planar.MachineTree
section
/-!
# Concrete tree-decomposition records

A record contains a list of named bags and a list of undirected edges
between the names. The names are words. Prefixing every name by a single
bit allows us to join two trees without assuming disjoint name spaces.
The representation accounts for all bags and all edges in both directions.
-/

namespace Planar.Stack
open Planar.Tree SimpleGraph
variable {V : Type} {G : SimpleGraph V} {U W : Finset V} {K : ℕ}

structure Diagram (V : Type) where
  nodes : List (Word × Finset V)
  links : List (Word × Word)

namespace Diagram

def single (B : Finset V) : Diagram V := ⟨[([], B)], []⟩

def tagNode (b : Bool) (a : Word × Finset V) := (b :: a.1, a.2)
def tagEdge (b : Bool) (e : Word × Word) := (b :: e.1, b :: e.2)

def join (L R : Diagram V) (u v : Word) : Diagram V where
  nodes := L.nodes.map (tagNode false) ++ R.nodes.map (tagNode true)
  links := (false :: u, true :: v) :: (L.links.map (tagEdge false) ++ R.links.map (tagEdge true))

def Linked (L : Diagram V) (s t : Word) := (s, t) ∈ L.links ∨ (t, s) ∈ L.links

/-- All names used by the diagram refer to actual nodes. -/
structure Presents (L : Diagram V) (D : Piece G U) (name : D.ι → Word) : Prop where
  inj : Function.Injective name
  nodes : ∀ s B, (s, B) ∈ L.nodes ↔ ∃ i, name i = s ∧ D.bag i = B
  links : ∀ s t, L.Linked s t ↔
    ∃ i j, name i = s ∧ name j = t ∧ D.tree.Adj i j

def Valid (L : Diagram V) (G : SimpleGraph V) (U : Finset V) (K : ℕ) : Prop :=
  ∃ (D : Piece G U) (name : D.ι → Word), L.Presents D name ∧ ∀ i, (D.bag i).card ≤ K

theorem single_presents (G : SimpleGraph V) (B : Finset V) :
    (single B).Presents (Piece.single G B) (fun _ => []) := by
  refine ⟨?_, ?_, ?_⟩
  · change Function.Injective (fun _ : ULift.{0} Unit => ([] : Word))
    exact fun _ _ _ => Subsingleton.elim _ _
  · intro s C
    simp [single, Piece.single, eq_comm]
  · intro s t
    simp [Linked, single, Piece.single]

theorem single_valid (G : SimpleGraph V) (h : U.card ≤ K) :
    (single U).Valid G U K := ⟨_, _, single_presents G U, fun _ => h⟩

variable {L R : Diagram V}

theorem mem_join (L R : Diagram V) (u v s : Word) (B : Finset V) :
    (s, B) ∈ (L.join R u v).nodes ↔
      (∃ t, (t, B) ∈ L.nodes ∧ false :: t = s) ∨
      (∃ t, (t, B) ∈ R.nodes ∧ true :: t = s) := by
  simp [join, tagNode]

theorem linked_join (L R : Diagram V) (u v s t : Word) :
    (L.join R u v).Linked s t ↔
      (∃ a b, L.Linked a b ∧ false :: a = s ∧ false :: b = t) ∨
      (∃ a b, R.Linked a b ∧ true :: a = s ∧ true :: b = t) ∨
      (s = false :: u ∧ t = true :: v) ∨ (s = true :: v ∧ t = false :: u) := by
  cases s with
  | nil => simp [Linked, join, tagEdge]
  | cons c s =>
    cases t with
    | nil => simp [Linked, join, tagEdge]
    | cons d t =>
      cases c <;> cases d <;> simp [Linked, join, tagEdge]
      tauto

variable [DecidableEq V] {D : Piece G U} {E : Piece G W} {f : D.ι → Word} {g : E.ι → Word}

def tagName (f : D.ι → Word) (g : E.ι → Word) : D.ι ⊕ E.ι → Word :=
  Sum.elim (fun i => false :: f i) (fun j => true :: g j)

theorem Presents.join (h : L.Presents D f) (k : R.Presents E g)
    (r : D.ι) (s : E.ι) (sep : Separated G U W)
    (hr : U ∩ W ⊆ D.bag r) (hs : U ∩ W ⊆ E.bag s) :
    (L.join R (f r) (g s)).Presents (D.glue E r s sep hr hs) (tagName f g) := by
  refine ⟨?_, ?_, ?_⟩
  · change Function.Injective (tagName f g)
    rintro (i | j) (i' | j') he <;>
      simp [tagName, h.inj.eq_iff, k.inj.eq_iff] at he ⊢ <;> assumption
  · intro w B
    change _ ↔ ∃ i : D.ι ⊕ E.ι, tagName f g i = w ∧ Sum.elim D.bag E.bag i = B
    rw [mem_join]
    simp only [h.nodes, k.nodes, Sum.exists, tagName, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (⟨a, ⟨i, rfl, he⟩, rfl⟩ | ⟨a, ⟨j, rfl, he⟩, rfl⟩)
      · exact .inl ⟨i, rfl, he⟩
      · exact .inr ⟨j, rfl, he⟩
    · rintro (⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
      · exact .inl ⟨_, ⟨i, rfl, rfl⟩, rfl⟩
      · exact .inr ⟨_, ⟨j, rfl, rfl⟩, rfl⟩
  · intro a b
    change _ ↔ ∃ i j : D.ι ⊕ E.ι, tagName f g i = a ∧ tagName f g j = b ∧
      (D.tree.sum E.tree ⊔ SimpleGraph.edge (Sum.inl r) (Sum.inr s)).Adj i j
    rw [linked_join]
    simp only [h.links, k.links]
    constructor
    · rintro (⟨_, _, ⟨i, j, rfl, rfl, he⟩, rfl, rfl⟩ |
        ⟨_, _, ⟨i, j, rfl, rfl, he⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨.inl i, .inl j, rfl, rfl, .inl he⟩
      · exact ⟨.inr i, .inr j, rfl, rfl, .inl he⟩
      · exact ⟨.inl r, .inr s, rfl, rfl, .inr (by simp [edge_adj])⟩
      · exact ⟨.inr s, .inl r, rfl, rfl, .inr (by simp [edge_adj])⟩
    · rintro ⟨i, j, rfl, rfl, he | he⟩
      · cases i <;> cases j <;> simp at he
        · exact .inl ⟨_, _, ⟨_, _, rfl, rfl, he⟩, rfl, rfl⟩
        · exact .inr (.inl ⟨_, _, ⟨_, _, rfl, rfl, he⟩, rfl, rfl⟩)
      · simp only [edge_adj] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
        · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

theorem Valid.join (h : L.Valid G U K) (k : R.Valid G W K)
    (sep : Separated G U W) {a b : Word} {A B : Finset V}
    (ha : (a,A) ∈ L.nodes) (hb : (b,B) ∈ R.nodes)
    (hA : U ∩ W ⊆ A) (hB : U ∩ W ⊆ B) :
    (L.join R a b).Valid G (U ∪ W) K := by
  obtain ⟨D, f, hf, hd⟩ := h
  obtain ⟨E, g, hg, he⟩ := k
  obtain ⟨r, rfl, rfl⟩ := (hf.nodes _ _).mp ha
  obtain ⟨s, rfl, rfl⟩ := (hg.nodes _ _).mp hb
  refine ⟨_, _, hf.join hg r s sep hA hB, ?_⟩
  rintro (i | j)
  · exact hd i
  · exact he j

omit [DecidableEq V] in
theorem Valid.full [Fintype V] (h : L.Valid G Finset.univ K) :
    ∃ (T : G.TreeDecomposition) (name : T.ι → Word),
      L.Presents (.ofDecomposition T) name ∧ ∀ i, (T.bag i).card ≤ K := by
  obtain ⟨D, f, hf, hd⟩ := h
  exact ⟨D.toDecomposition, f, hf, hd⟩

end Diagram
end Planar.Stack
end

-- Planar.MachineTreeCode
section
/-!
# Size bounds for tree records

The size parameter bounds the number of nodes, the number of links and
the lengths of all names. It is additive under joining two trees. With
unary vertex labels a diagram of size linear in graph order still takes
only polynomially many bits.
-/

namespace Planar.Stack
variable {V : Type} {n p q : ℕ}

theorem setCode_length_bound (S : Finset (Fin n)) :
    (setCode S).length ≤ n * (2 * n + 1) := by
  have h := Pack.upper vertexCode (vertexRows S) n
    (fun a _ => by rw [vertexCode, length_unary]; exact a.isLt.le)
  rw [vertexRows_length] at h
  exact h.trans (Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ S))

namespace Diagram

structure Sized (L : Diagram V) (p : ℕ) : Prop where
  nodes : L.nodes.length ≤ p
  links : L.links.length < p
  nodeName : ∀ a ∈ L.nodes, a.1.length < p
  endpoints : ∀ e ∈ L.links, e.1.length < p ∧ e.2.length < p

theorem single_sized (B : Finset V) : (single B).Sized 1 :=
  ⟨le_rfl, Nat.zero_lt_one, by simp [single], by simp [single]⟩

theorem Sized.mono {L : Diagram V} (h : L.Sized p) (le : p ≤ q) :
    L.Sized q :=
  ⟨h.nodes.trans le, lt_of_lt_of_le h.links le,
    fun a ha => lt_of_lt_of_le (h.nodeName a ha) le,
    fun e he => ⟨lt_of_lt_of_le (h.endpoints e he).1 le,
      lt_of_lt_of_le (h.endpoints e he).2 le⟩⟩

theorem Sized.join {L R : Diagram V} (h : L.Sized p) (k : R.Sized q)
    {s t : Word} {A B : Finset V} (hs : (s,A) ∈ L.nodes) (ht : (t,B) ∈ R.nodes) :
    (L.join R s t).Sized (p + q) := by
  have hp := h.links
  have hq := k.links
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Diagram.join, List.length_append, List.length_map]
    exact Nat.add_le_add h.nodes k.nodes
  · simp only [Diagram.join, List.length_cons, List.length_append, List.length_map]
    omega
  · intro a ha
    simp only [Diagram.join, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp only [tagNode, List.length_cons]
      have := h.nodeName u hu
      omega
    · simp only [tagNode, List.length_cons]
      have := k.nodeName u hu
      omega
  · intro e he
    simp only [Diagram.join, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · have h₁ : s.length < p := h.nodeName _ hs
      have h₂ : t.length < q := k.nodeName _ ht
      simp only [List.length_cons]
      omega
    · have := h.endpoints u hu
      simp only [tagEdge, List.length_cons]
      omega
    · have := k.endpoints u hu
      simp only [tagEdge, List.length_cons]
      omega

noncomputable def nodeCode (a : Word × Finset (Fin n)) := pair a.1 (setCode a.2)
def linkCode (e : Word × Word) := pair e.1 e.2

noncomputable def code (L : Diagram (Fin n)) :=
  pair (pack nodeCode L.nodes) (pack linkCode L.links)

def sizeLimit (n p : ℕ) :=
  2 * (p * (2 * (2 * p + n * (2 * n + 1) + 1) + 1)) + p * (2 * (3 * p + 1) + 1) + 1

theorem Sized.code_le {L : Diagram (Fin n)} (h : L.Sized p) :
    L.code.length ≤ sizeLimit n p := by
  have hn := Pack.upper nodeCode L.nodes (2 * p + n * (2 * n + 1) + 1)
    (fun a ha => by
      have := h.nodeName a ha
      have := setCode_length_bound a.2
      rw [nodeCode, length_pair]
      omega)
  have he := Pack.upper linkCode L.links (3 * p + 1) (fun e he => by
    have := h.endpoints e he
    rw [linkCode, length_pair]
    omega)
  rw [code, length_pair]
  exact Nat.succ_le_succ (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (hn.trans (Nat.mul_le_mul_right _ h.nodes)))
    (he.trans (Nat.mul_le_mul_right _ h.links.le)))

open Planar.Stack.Bound in
def sizeBound (n p : Bound) :=
  2 * (p * (2 * (2 * p + n * (2 * n + 1) + 1) + 1)) + p * (2 * (3 * p + 1) + 1) + 1

@[simp] theorem eval_sizeBound (n p : Bound) (t : ℕ) :
    sizeBound n p t = sizeLimit (n t) (p t) := rfl

end Diagram
end Planar.Stack
end

-- Planar.MachineChoose
section
/-!
# Obtaining a witness from a successful test

The witness is always the first successful element in the supplied
enumeration. The choice of enumeration is part of the algorithm.
-/

namespace Planar.Stack
open scoped Classical
variable {X : Type} {A : X → Type} {x : X → Word} {f : ∀ i, A i → Word}
  {l : ∀ i, List (A i)}

theorem Can.chooseEntry (items : Can x (fun i => pack (f i) (l i)))
    (P : ∀ i, A i → Prop)
    (test : Decides (entryWord x f l) (fun u => P u.arg u.val))
    (ok : ∀ i, ∃ a ∈ l i, P i a) :
    ∃ a : ∀ i, A i, (∀ i, a i ∈ l i ∧ P i (a i)) ∧ Can x (fun i => f i (a i)) := by
  let good := fun i => (l i).filter (fun a => decide (P i a))
  have hm (i : X) (a : A i) : a ∈ good i ↔ a ∈ l i ∧ P i a := by simp [good]
  have hn (i : X) : good i ≠ [] := by
    obtain ⟨a, ha⟩ := ok i
    exact List.ne_nil_of_mem ((hm i a).mpr ha)
  let a := fun i => (good i).head (hn i)
  have he (i : X) : good i = a i :: (good i).tail :=
    (List.cons_head_tail (hn i)).symm
  refine ⟨a, fun i => (hm _ _).mp (List.head_mem _), ?_⟩
  have h : Can x (fun i => Stack.pair (f i (a i)) (pack (f i) (good i).tail)) := by
    apply (items.filterList (fun i a => decide (P i a)) test.decide).congr
    intro i
    change pack (f i) (good i) = _
    rw [he i]
    rfl
  exact h.fst

end Planar.Stack
end
