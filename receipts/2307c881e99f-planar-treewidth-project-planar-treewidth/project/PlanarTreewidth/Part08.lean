import PlanarTreewidth.Part07

/-!
# Fixed capacities and drawings
-/

set_option linter.unusedSectionVars false

-- Planar.MachineFrontier
section
/-!
# Extracting a decomposition one bag at a time

A frontier is a decomposition on the processed vertices. Each connected
component still to process has its external neighborhood covered by an
existing bag and satisfies a chosen feasibility predicate. A successful
trial adds one bag, preserving all other components and providing anchors
for the new subcomponents. At least one new vertex is processed every time.
-/

namespace Planar.Stack
open Planar.Tree
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U B C D : Finset V} {K : ℕ}
    {L : Diagram V} {good : Finset V → Prop}

structure Frontier (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ)
    (good : Finset V → Prop) (U : Finset V) (L : Diagram V) : Prop where
  valid : L.Valid G U K
  size : L.Sized (U.card + 1)
  pending : ∀ C, Component G (Finset.univ \ U) C →
    good C ∧ ∃ a ∈ L.nodes, external G C ⊆ a.2

namespace Frontier

theorem initial (ok : ∀ C, Component G Finset.univ C → good C) :
    Frontier G K good ∅ (.single ∅) := by
  refine ⟨Diagram.single_valid G (by simp), Diagram.single_sized _, ?_⟩
  intro C hc
  rw [Finset.sdiff_empty] at hc
  exact ⟨ok _ hc, ([], ∅), List.mem_cons_self, by rw [hc.external_eq_empty]⟩

theorem progress (hc : Component G (Finset.univ \ U) C) (ht : Trial G K C B) :
    U.card < (U ∪ B).card := by
  obtain ⟨v, hvc, hvb⟩ := ht.meets
  have hn := (Finset.mem_sdiff.mp (hc.subset hvc)).2
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
    ⟨v, Finset.mem_union_right _ hvb, hn⟩)

theorem split (hc : Component G (Finset.univ \ U) C) (ht : Trial G K C B)
    (hd : Component G (Finset.univ \ (U ∪ B)) D) :
    Component G (C \ B) D ∨ Component G (Finset.univ \ U) D := by
  have hu : D ⊆ Finset.univ \ U := fun _ h =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu =>
      (Finset.mem_sdiff.mp (hd.subset h)).2 (Finset.mem_union_left _ hu)⟩
  have he : external G C ⊆ U := hc.external_subset (by simp [external_univ])
  by_cases hm : ∃ v ∈ D, v ∈ C
  · obtain ⟨v, hv, hv'⟩ := hm
    have hs := hc.contains hu hd.connected hv hv'
    refine .inl ⟨?_, hd.connected, ?_⟩
    · exact fun _ h => Finset.mem_sdiff.mpr ⟨hs h, fun hb =>
        (Finset.mem_sdiff.mp (hd.subset h)).2 (Finset.mem_union_right _ hb)⟩
    · intro a ha b hb hab
      obtain ⟨hbc, hbb⟩ := Finset.mem_sdiff.mp hb
      exact hd.closed _ ha _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
        (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp (hc.subset hbc)).2 hbb⟩) hab
  · refine .inr ⟨hu, hd.connected, ?_⟩
    intro a ha b hb hab
    refine hd.closed _ ha _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩) hab
    intro h
    have hbu := (Finset.mem_sdiff.mp hb).2
    have hbb := (Finset.mem_union.mp h).resolve_left hbu
    have hbc := (Finset.mem_union.mp (ht.inside hbb)).resolve_right fun h => hbu (he h)
    exact hm ⟨a, ha, hc.closed b hbc a (hu ha) hab.symm⟩

theorem advance (h : Frontier G K good U L)
    (hc : Component G (Finset.univ \ U) C) (ht : Trial G K C B)
    (children : ∀ D, Component G (C \ B) D → good D)
    {a : Word × Finset V} (ha : a ∈ L.nodes) (he : external G C ⊆ a.2) :
    Frontier G K good (U ∪ B) (L.join (.single B) a.1 []) := by
  have hU : external G C ⊆ U := hc.external_subset (by simp [external_univ])
  have sep : Separated G U B := by
    intro x hxu hxb y hyb hyu hxy
    have hyc := (Finset.mem_union.mp (ht.inside hyb)).resolve_right fun h => hyu (hU h)
    have hxc : x ∉ C := fun h => (Finset.mem_sdiff.mp (hc.subset h)).2 hxu
    exact hxb (ht.boundary (mem_external.mpr ⟨hxc, y, hyc, hxy.symm⟩))
  have sub : U ∩ B ⊆ a.2 := by
    intro v hv
    obtain ⟨hu, hb⟩ := Finset.mem_inter.mp hv
    exact he ((Finset.mem_union.mp (ht.inside hb)).resolve_left fun h =>
      (Finset.mem_sdiff.mp (hc.subset h)).2 hu)
  have hn : ([],B) ∈ (Diagram.single B).nodes := List.mem_cons_self
  refine ⟨h.valid.join (Diagram.single_valid G ht.small) sep ha hn sub Finset.inter_subset_right,
    (h.size.join (Diagram.single_sized B) ha hn).mono (Nat.succ_le_succ (progress hc ht)), ?_⟩
  intro D hd
  rcases split hc ht hd with hd | hd
  · refine ⟨children D hd, ([true], B), ?_, ht.child_boundary hd⟩
    exact (Diagram.mem_join _ _ _ _ _ _).mpr (.inr ⟨[], hn, rfl⟩)
  · obtain ⟨hg, ⟨s, A⟩, ha, he⟩ := h.pending D hd
    refine ⟨hg, (false :: s, A), ?_, he⟩
    exact (Diagram.mem_join _ _ _ _ _ _).mpr (.inl ⟨s, ha, rfl⟩)

end Frontier
end Planar.Stack
end

-- Planar.MachineStrategy
section
/-!
# Decomposition strategies

A strategy supplies successful trials for a designated family of
components. The predicate describing the family need not be decidable.
The extraction procedure calls the strategy only on feasible components
and retains the original input, so it can also use auxiliary tables.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {good : ∀ i, Finset (Fin (n i)) → Prop}

structure Strategy (x : X → Word) (G : ∀ i, SimpleGraph (Fin (n i))) (K : X → ℕ)
    (good : ∀ i, Finset (Fin (n i)) → Prop) : Prop where
  graph : Can x (fun i => encode (G i))
  roots : ∀ i C, Component (G i) Finset.univ C → good i C
  choose : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (C : ∀ j, Finset (Fin (n (arg j)))),
    Can y (fun j => x (arg j)) → Can y (fun j => setCode (C j)) →
    (∀ j, ((G (arg j)).induce (C j : Set (Fin (n (arg j))))).Connected ∧ good (arg j) (C j)) →
    ∃ B : ∀ j, Finset (Fin (n (arg j))), Can y (fun j => setCode (B j)) ∧
      ∀ j, Trial (G (arg j)) (K (arg j)) (C j) (B j) ∧
        ∀ D, Component (G (arg j)) (C j \ B j) D → good (arg j) D

namespace Strategy

theorem advance (h : Strategy x G K good)
    (arg : Y → X) (U : ∀ j, Finset (Fin (n (arg j))))
    (L : ∀ j, Diagram (Fin (n (arg j))))
    (hx : Can y (fun j => x (arg j))) (hu : Can y (fun j => setCode (U j)))
    (hl : Can y (fun j => (L j).code))
    (ok : ∀ j, Frontier (G (arg j)) (K (arg j)) (good (arg j)) (U j) (L j))
    (live : ∀ j, U j ≠ Finset.univ) :
    ∃ (V : ∀ j, Finset (Fin (n (arg j)))) (M : ∀ j, Diagram (Fin (n (arg j)))),
      Can y (fun j => setCode (V j)) ∧ Can y (fun j => (M j).code) ∧
      ∀ j, (U j).card < (V j).card ∧
        Frontier (G (arg j)) (K (arg j)) (good (arg j)) (V j) (M j) := by
  let m := fun j => n (arg j)
  let g := fun j => G (arg j)
  let rest := fun j => Finset.univ \ U j
  have hg := hx.trans (h.graph.reindex arg)
  have hn := Can.order (n := m) g hg
  have hr : Can y (fun j => pack vertexCode (vertexRows (rest j))) := hn.diff hn.univSet hu
  have hex (j : Y) : ∃ v ∈ vertexRows (rest j), True := by
    by_contra he
    apply live j
    apply Finset.eq_univ_of_forall
    intro v
    by_contra hv
    exact he ⟨v, by simp [rest, hv], trivial⟩
  obtain ⟨a, ha, hac⟩ := hr.chooseEntry (fun _ _ => True) (Decides.const _ True) hex
  let C := fun j => componentFrom (g j) (rest j) (a j)
  have hc : Can y (fun j => setCode (C j)) :=
    Can.component (n := m) g hg (U := rest) hr hac
  have comp (j : Y) : Component (g j) (rest j) (C j) :=
    componentFrom_spec _ ((mem_vertexRows _ _).mp (ha j).1)
  have pend (j : Y) := (ok j).pending (C j) (comp j)
  obtain ⟨B, hb, ht⟩ := h.choose arg C hx hc
    (fun j => ⟨(comp j).connected, (pend j).1⟩)
  have he := Can.external (n := m) g hg (C := C) hc
  obtain ⟨u, hmem, hu'⟩ := hl.treeAnchor hn he (fun j => (pend j).2)
  refine ⟨fun j => U j ∪ B j, fun j => (L j).join (.single (B j)) (u j).1 [],
    hn.union hu hb, hl.treeJoin hb.treeSingle hu' (Can.const _ []), ?_⟩
  intro j
  exact ⟨Frontier.progress (comp j) (ht j).1,
    (ok j).advance (comp j) (ht j).1 (ht j).2 (hmem j).1 (hmem j).2⟩

end Strategy
end Planar.Stack
end

-- Planar.MachineExtract
section
/-!
# Compiling a decomposition strategy

Running the frontier extension once per vertex yields a full explicit
tree with at most one more bag than vertices. Completed frontiers are
kept unchanged. All intermediate states fit the same polynomial bound.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical

structure Construction {m : ℕ} (g : SimpleGraph (Fin m)) (k : ℕ)
    (p : Finset (Fin m) → Prop) where
  covered : Finset (Fin m)
  tree : Diagram (Fin m)
  ok : Frontier g k p covered tree

namespace Construction
open Planar.Stack.Bound
variable {m : ℕ} {g : SimpleGraph (Fin m)} {k : ℕ} {p : Finset (Fin m) → Prop}

noncomputable def code (input : Word) (s : Construction g k p) :=
  pair input (pair (setCode s.covered) s.tree.code)

def limit : Bound := 2 * (size * (2 * size + 1)) + Diagram.sizeBound size (size + 1) + 2

theorem size_le (input : Word) (s : Construction g k p) :
    (s.code input).length ≤ 2 * input.length + limit m := by
  have hc : s.covered.card ≤ m := by simpa using Finset.card_le_univ s.covered
  have hb := (s.ok.size.mono (Nat.succ_le_succ hc)).code_le
  change s.tree.code.length ≤ Diagram.sizeLimit m (m + 1) at hb
  have hs := setCode_length_bound s.covered
  simp only [code, length_pair, limit, eval_add, eval_num, eval_mul, eval_size,
    Diagram.eval_sizeBound]
  omega

end Construction

namespace Strategy
open Planar.Stack.Bound
variable {X : Type} {x : X → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {good : ∀ i, Finset (Fin (n i)) → Prop}

abbrev Frames (G : ∀ i, SimpleGraph (Fin (n i))) (K : X → ℕ)
    (good : ∀ i, Finset (Fin (n i)) → Prop) :=
  Σ i, Construction (G i) (K i) (good i)

theorem step (h : Strategy x G K good) :
    ∃ next : ∀ f : Frames G K good, Construction (G f.1) (K f.1) (good f.1),
      Can (fun f => f.2.code (x f.1)) (fun f => (next f).code (x f.1)) ∧
        ∀ f, f.2.covered = Finset.univ ∧ next f = f.2 ∨
          f.2.covered.card < (next f).covered.card := by
  let src := fun f : Frames G K good => f.2.code (x f.1)
  have hc := Can.refl (fun f : Frames G K good =>
    pair (x f.1) (pair (setCode f.2.covered) f.2.tree.code))
  have hg := hc.fst.trans (h.graph.reindex Sigma.fst)
  have hn := Can.order (n := fun f : Frames G K good => n f.1) (fun f => G f.1) hg
  let live := fun f : Frames G K good => decide (f.2.covered ≠ Finset.univ)
  have test : Can src (fun f => [live f]) := by
    apply (hn.subset hn.univSet hc.snd.fst).neg.bit
    intro f
    simp [live]
  let active := {f : Frames G K good // live f = true}
  let idx := fun u : active => u.val.1
  obtain ⟨V, M, hv, hm, hok⟩ := h.advance idx
    (fun u => u.val.2.covered) (fun u => u.val.2.tree)
    (hc.fst.reindex Subtype.val) (hc.snd.fst.reindex Subtype.val)
    (hc.snd.snd.reindex Subtype.val) (fun u => u.val.2.ok)
    (fun u => of_decide_eq_true u.property)
  let work : ∀ u : active, Construction (G (idx u)) (K (idx u)) (good (idx u)) :=
    fun u => ⟨V u, M u, (hok u).2⟩
  let next := fun f : Frames G K good =>
    if h : live f = true then work ⟨f, h⟩ else f.2
  refine ⟨next, ?_, ?_⟩
  · apply test.branch
    · apply ((hc.fst.reindex Subtype.val).pair (hv.pair hm)).congr
      intro u
      rw [show next u.val = work u from dif_pos u.property]
      rfl
    · apply ((Can.refl src).reindex Subtype.val).congr
      intro u
      have hh : live u.val ≠ true := by simp [u.property]
      rw [show next u.val = u.val.2 from dif_neg hh]
  · intro f
    by_cases he : live f = true
    · right
      rw [show next f = work ⟨f, he⟩ from dif_pos he]
      exact (hok ⟨f, he⟩).1
    · exact .inl ⟨by simpa [live] using he, dif_neg he⟩

theorem extract (h : Strategy x G K good) :
    ∃ L : ∀ i, Diagram (Fin (n i)), Can x (fun i => (L i).code) ∧
      ∀ i, (L i).Valid (G i) Finset.univ (K i) ∧ (L i).Sized (n i + 1) := by
  obtain ⟨next, hnext, progress⟩ := h.step
  let start : ∀ i, Construction (G i) (K i) (good i) :=
    fun i => ⟨∅, .single ∅, Frontier.initial (h.roots i)⟩
  let step := fun i (s : Construction (G i) (K i) (good i)) => next ⟨i,s⟩
  let state := fun i t => (step i)^[t] (start i)
  have more (i : X) (t : ℕ) : t ≤ n i → t ≤ (state i t).covered.card := by
    induction t with
    | zero => exact fun _ => Nat.zero_le _
    | succ t ih =>
      intro ht
      have h₀ := ih (by omega)
      have hs : state i (t+1) = next ⟨i,state i t⟩ := Function.iterate_succ_apply' _ _ _
      rw [hs]
      rcases progress ⟨i,state i t⟩ with ⟨he, he'⟩ | he
      · rw [he', he, Finset.card_univ, Fintype.card_fin]
        exact ht
      · exact lt_of_le_of_lt h₀ he
  let last := fun i => state i (n i)
  refine ⟨fun i => (last i).tree, ?_, ?_⟩
  · have hn := Can.order G h.graph
    let s := fun i t => (state i t).code (x i)
    have hr : Can x (fun i => s i (n i)) := by
      have he := Can.emptySet (x := x) n
      refine Can.repeatN n s hn ((Can.refl x).pair (he.pair he.treeSingle)) ?_ ?_
      · apply (hnext.reindex fun r : Tick n =>
          (⟨r.arg, state r.arg r.time⟩ : Frames G K good)).congr
        intro r
        simp only [s, state, Function.iterate_succ_apply']
        rfl
      · obtain ⟨p, hp⟩ := hn.unary_bound
        refine ⟨2 * size + Construction.limit.comp p, ?_⟩
        intro i t _
        apply ((state i t).size_le (x i)).trans
        rw [eval_add, eval_mul, eval_size, eval_num, eval_comp]
        exact Nat.add_le_add_left (Construction.limit.mono (hp i)) _
    unfold s Construction.code at hr
    exact hr.snd.snd
  · intro i
    have hu : (last i).covered = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      exact Nat.le_antisymm (by simpa using Finset.card_le_univ (last i).covered) (more i _ le_rfl)
    have h₁ := (last i).ok.valid
    have h₂ := (last i).ok.size
    rw [hu] at h₁ h₂
    rw [Finset.card_univ, Fintype.card_fin] at h₂
    exact ⟨h₁, h₂⟩

end Strategy
end Planar.Stack
end

-- Planar.TreeTable
section
/-!
# A computable table for the fixed-width test

First enumerate bags of size at most `K`, then subsets of these bags and
components outside each subset. A row is a pair of an interior and a
candidate bag. We prove that `n` synchronous passes suffice, with at most
`(n + 1)^K * 2^K * n` rows per pass. The exponent in this bound depends
on the capacity. It is suitable for the bounded-capacity part of §2.
-/

open SimpleGraph

namespace Planar.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {B C : Finset V} {K d : ℕ}

/-- Generate all small bags by adding at most one vertex per round. -/
def bags (V : Type*) [Fintype V] [DecidableEq V] : ℕ → Finset (Finset V)
  | 0 => {∅}
  | k + 1 =>
    let old := bags V k
    old ∪ old.biUnion (fun S => Finset.univ.image fun x => insert x S)

@[simp] lemma mem_bags : B ∈ bags V K ↔ B.card ≤ K := by
  induction K generalizing B with
  | zero => simp [bags]
  | succ k ih =>
    rw [bags]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, ih]
    constructor
    · rintro (h | ⟨S, h, x, rfl⟩)
      · exact Nat.le_succ_of_le h
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ h)
    · intro h
      by_cases hB : B.Nonempty
      · obtain ⟨x, hx⟩ := hB
        exact .inr ⟨B.erase x, by rw [Finset.card_erase_of_mem hx]; omega,
          x, Finset.insert_erase hx⟩
      · exact .inl (by simp [Finset.not_nonempty_iff_eq_empty.mp hB])

lemma card_bags_le (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :
    (bags V K).card ≤ (Fintype.card V + 1) ^ K := by
  induction K with
  | zero => simp [bags]
  | succ k ih =>
    rw [bags, pow_succ]
    refine (Finset.card_union_le _ _).trans ?_
    have h := Finset.card_biUnion_le_card_mul (bags V k)
      (fun S => Finset.univ.image fun x => insert x S) (Fintype.card V)
      (fun _ _ => Finset.card_image_le.trans (by simp))
    refine (Nat.add_le_add (le_refl _) h).trans ?_
    rw [Nat.add_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul_right _ ih

variable {G : SimpleGraph V} [DecidableRel G.Adj]

instance decidableTrial : Decidable (Trial G K C B) :=
  decidable_of_iff (external G C ⊆ B ∧ B ⊆ C ∪ external G C ∧
      (∃ x ∈ C, x ∈ B) ∧ B.card ≤ K)
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩,
      fun h => ⟨h.boundary, h.inside, h.meets, h.small⟩⟩

/-- For a fixed bag, try every possible boundary within it. -/
def rowsAt (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (B : Finset V) :
    Finset (Finset V × Finset V) :=
  B.powerset.biUnion fun S =>
    ((components G (Finset.univ \ S)).filter fun C => Trial G K C B).image fun C => (C, B)

def rows (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) :
    Finset (Finset V × Finset V) := (bags V K).biUnion (rowsAt G K)

lemma mem_rows :
    (C, B) ∈ rows G K ↔ (G.induce (C : Set V)).Connected ∧ Trial G K C B := by
  constructor
  · intro h
    obtain ⟨B', _, h'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨S, _, hS⟩ := Finset.mem_biUnion.mp h'
    obtain ⟨D, hD, he⟩ := Finset.mem_image.mp hS
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hc, ht⟩ := Finset.mem_filter.mp hD
    exact ⟨(mem_components.mp hc).connected, ht⟩
  · rintro ⟨hc, ht⟩
    refine Finset.mem_biUnion.mpr ⟨B, mem_bags.mpr ht.small, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨external G C, Finset.mem_powerset.mpr ht.boundary, ?_⟩
    exact Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr
      ⟨mem_components.mpr (component_of_connected hc), ht⟩, rfl⟩

lemma card_rowsAt_le (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (hB : B.card ≤ K) :
    (rowsAt G K B).card ≤ 2 ^ K * Fintype.card V := by
  unfold rowsAt
  refine (Finset.card_biUnion_le_card_mul _ _ (Fintype.card V) ?_).trans ?_
  · intro S _
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
      ((card_components_le G _).trans (Finset.card_le_univ _)))
  · rw [Finset.card_powerset]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hB)

theorem card_rows_le (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) :
    (rows G K).card ≤ (Fintype.card V + 1) ^ K * 2 ^ K * Fintype.card V := by
  rw [Nat.mul_assoc]
  exact (Finset.card_biUnion_le_card_mul _ _ _ (fun B hB =>
    card_rowsAt_le G K (mem_bags.mp hB))).trans (Nat.mul_le_mul_right _ (card_bags_le V K))

/-- A synchronous pass. A row succeeds exactly when each child was accepted
in the preceding pass. -/
def pass (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset (Finset V × Finset V)) (old : Finset (Finset V)) :
    Finset (Finset V) :=
  (R.filter fun p => components G (p.1 \ p.2) ⊆ old).image Prod.fst

def table (G : SimpleGraph V) [DecidableRel G.Adj] (K d : ℕ) :
    Finset (Finset V) :=
  (pass G (rows G K))^[d] ∅

lemma mem_table_succ : C ∈ table G K (d + 1) ↔
    (G.induce (C : Set V)).Connected ∧ ∃ B, Trial G K C B ∧
      ∀ D, Component G (C \ B) D → D ∈ table G K d := by
  unfold table
  rw [Function.iterate_succ_apply']
  constructor
  · intro h
    obtain ⟨⟨D, B⟩, hDB, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hr, hpass⟩ := Finset.mem_filter.mp hDB
    obtain ⟨hc, ht⟩ := mem_rows.mp hr
    exact ⟨hc, B, ht, fun _ hD => hpass (mem_components.mpr hD)⟩
  · rintro ⟨hc, B, ht, hchildren⟩
    exact Finset.mem_image.mpr ⟨(C, B), Finset.mem_filter.mpr
      ⟨mem_rows.mpr ⟨hc, ht⟩, fun _ hD => hchildren _ (mem_components.mp hD)⟩, rfl⟩

theorem mem_table_iff (hd : C.card ≤ d) :
    C ∈ table G K d ↔ (G.induce (C : Set V)).Connected ∧ Entry G K C := by
  induction d generalizing C with
  | zero =>
    have hC := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    rw [hC]
    constructor
    · simp [table]
    · intro h
      obtain ⟨x, hx⟩ := (induce_connected_iff_walks.mp h.1).1
      exact False.elim (Finset.notMem_empty x hx)
  | succ d ih =>
    rw [mem_table_succ]
    refine and_congr_right fun hc => ?_
    rw [entry_iff hc]
    refine exists_congr fun B => and_congr_right fun ht => ?_
    refine forall_congr' fun D => forall_congr' fun hD => ?_
    have hlt := Finset.card_lt_card (ht.child_smaller hD)
    exact (ih (C := D) (by omega)).trans (and_iff_right hD.connected)

lemma card_table_le (G : SimpleGraph V) [DecidableRel G.Adj] (K d : ℕ) :
    (table G K d).card ≤ (rows G K).card := by
  cases d with
  | zero => simp [table]
  | succ d =>
    unfold table
    rw [Function.iterate_succ_apply']
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- The complete fixed-capacity decision test, valid on arbitrary finite graphs. -/
def test (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) : Bool :=
  decide (components G Finset.univ ⊆ table G K (Fintype.card V))

theorem test_eq_true : test G K = true ↔ Small G K := by
  rw [test, decide_eq_true_eq, small_iff_entries]
  constructor
  · exact fun h C hC =>
      ((mem_table_iff (Finset.card_le_univ C)).mp (h (mem_components.mpr hC))).2
  · intro h C hC
    have hc := mem_components.mp hC
    exact (mem_table_iff (Finset.card_le_univ C)).mpr ⟨hc.connected, h C hc⟩

theorem test_succ_eq_true : test G (K + 1) = true ↔ G.treewidth ≤ K :=
  test_eq_true.trans small_succ_iff

theorem test_eq_true_iff_lt [Nonempty V] : test G K = true ↔ G.treewidth < K :=
  test_eq_true.trans small_iff_lt

theorem test_eq_true_iff_signed {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] :
    test H K = true ↔ signedTreewidth H ≤ (K : ℤ) - 1 :=
  test_eq_true.trans signedTreewidth_le_capacity_iff.symm

end Planar.Tree
end

-- Planar.MachineFixedDP
section
/-!
# Indexing the component recurrence by small bags and vertices

A row `(S, v)` stands for the component of `v` outside the named bag
`S`. For a successful candidate `B`, every child can be looked up by
`(B, w)` with `w` in the child. This representation uses a polynomial
domain for each fixed capacity. We prove that it agrees at each round
with the component table in `TreeTable`.
-/

namespace Planar.Stack.Fixed
open Planar.Tree
variable {n K t : ℕ}

abbrev Row (K n : ℕ) := Bag.Name K n × Fin n

def valid (r : Row K n) : Prop := r.2 ∉ Bag.value K r.1

def interior (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Row K n) : Finset (Fin n) :=
  componentFrom G (Finset.univ \ Bag.value K r.1) r.2

def pass (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (K : ℕ)
    (old : Row K n → Prop) (r : Row K n) : Prop :=
  valid r ∧ ∃ b : Bag.Name K n, Trial G K (interior G r) (Bag.value K b) ∧
    ∀ w ∈ interior G r \ Bag.value K b, old (b, w)

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {r : Row K n}
  {C B : Finset (Fin n)} {v : Fin n}

theorem child_eq (ht : Trial G K C B) (hv : v ∈ C \ B) :
    componentFrom G (C \ B) v = componentFrom G (Finset.univ \ B) v := by
  let D := componentFrom G (C \ B) v
  have hd : Component G (C \ B) D := componentFrom_spec G hv
  have hv' : v ∈ Finset.univ \ B :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
  have hfull : Component G (Finset.univ \ B) D := by
    refine ⟨?_, hd.connected, ?_⟩
    · intro a ha
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hd.subset ha)).2⟩
    · intro a ha b hb hab
      by_contra hn
      have he : b ∈ external G D := mem_external.mpr ⟨hn, a, ha, hab⟩
      exact (Finset.mem_sdiff.mp hb).2 (ht.child_boundary hd he)
  exact hfull.unique (componentFrom_spec G hv') (mem_componentFrom G hv) (mem_componentFrom G hv')

theorem pass_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ)
    (r : Row K n) (hr : valid r) :
    (pass G K)^[t] (fun _ => False) r ↔ interior G r ∈ table G K t := by
  induction t generalizing r with
  | zero => simp [table]
  | succ t ih =>
    rw [Function.iterate_succ_apply', mem_table_succ, pass]
    have hv : r.2 ∈ Finset.univ \ Bag.value K r.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩
    have hc : (G.induce (interior G r : Set (Fin n))).Connected :=
      (componentFrom_spec G hv).connected
    constructor
    · rintro ⟨_, b, ht, hold⟩
      refine ⟨hc, Bag.value K b, ht, ?_⟩
      intro D hD
      obtain ⟨w, hw⟩ := hD.nonempty
      have hw' := hD.subset hw
      have he := (hD.unique (componentFrom_spec G hw') hw (mem_componentFrom G hw')).trans
        (child_eq ht hw')
      rw [he]
      exact (ih (b, w) (Finset.mem_sdiff.mp hw').2).mp (hold w hw')
    · rintro ⟨_, B, ht, hchildren⟩
      obtain ⟨b, hb⟩ := Bag.covers K B ht.small
      subst B
      refine ⟨hr, b, ht, ?_⟩
      intro w hw
      apply (ih (b, w) (Finset.mem_sdiff.mp hw).2).mpr
      have hm := hchildren _ (componentFrom_spec G hw)
      rw [child_eq ht hw] at hm
      exact hm

theorem decision_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (K : ℕ) :
    signedTreewidth G ≤ (K : ℤ) - 1 ↔
      ∀ v, (pass G K)^[n] (fun _ => False) (Bag.empty K n, v) := by
  have root (v : Fin n) : (pass G K)^[n] (fun _ => False) (Bag.empty K n, v) ↔
      componentFrom G Finset.univ v ∈ table G K n := by
    have h := pass_iff G n (K := K) (Bag.empty K n, v) (by simp [valid])
    simpa [interior] using h
  rw [← test_eq_true_iff_signed, test, decide_eq_true_eq, Fintype.card_fin]
  constructor
  · intro h v
    exact (root v).mpr (h (mem_components.mpr (componentFrom_spec G (Finset.mem_univ v))))
  · intro h D hD
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hD
    exact (root v).mp (h v)

end Planar.Stack.Fixed
end

-- Planar.MachineFixed
section
/-!
# Machine-level polynomial time for each fixed bag capacity

The control table depends on the fixed capacity but is independent of
the graph order. An update enumerates named bags, checks a trial using
neighborhoods and components, and consults the preceding table at the
name of each child. There are exactly as many passes as vertices.
-/

namespace Planar.Stack
open OMA.S_b2_tcs_0771
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n : X → ℕ}

namespace Fixed

def rowCode (K : ℕ) {m : ℕ} (r : Row K m) := pair (Bag.code K r.1) (vertexCode r.2)

def rows (hn : Can x (fun i => unary (n i))) (K : ℕ) :
    Domain x (fun i => Row K (n i)) :=
  (Bag.domain hn K).product (Domain.fin hn)

@[simp] theorem rows_code (hn : Can x (fun i => unary (n i))) (K : ℕ) (i : X)
    (r : Row K (n i)) : (rows hn K).code i r = rowCode K r := by
  change pair ((Bag.domain hn K).code i r.1) (vertexCode r.2) = _
  rw [Bag.domain_code]
  rfl

theorem interior_can (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (K : ℕ) (r : ∀ i, Row K (n i)) (hr : Can x (fun i => rowCode K (r i))) :
    Decides x (fun i => valid (r i)) ∧ Can x (fun i => setCode (interior (G i) (r i))) := by
  have hn := Can.order G hg
  have h : Can x (fun i => pair (Bag.code K (r i).1) (vertexCode (r i).2)) := hr
  have hs := Bag.can_value K hn (fun i => (r i).1) h.fst
  exact ⟨(hs.memSet h.snd).neg, Can.component G hg (hn.diff hn.univSet hs) h.snd⟩

theorem children (hn : Can x (fun i => unary (n i))) (K : ℕ)
    (arg : Y → X) (old : ∀ j, Row K (n (arg j)) → Prop)
    (b : ∀ j, Bag.Name K (n (arg j))) (W : ∀ j, Finset (Fin (n (arg j))))
    (hN : Can y (fun j => unary (n (arg j))))
    (ht : Can y (fun j => (rows hn K).table (arg j) (old j)))
    (hb : Can y (fun j => Bag.code K (b j))) (hw : Can y (fun j => setCode (W j))) :
    Decides y (fun j => ∀ w ∈ W j, old j (b j, w)) := by
  let m := fun j => n (arg j)
  apply hN.allV (fun j w => w ∈ W j → old j (b j, w))
  have hv := Can.varV y m
  have hm := (hw.liftV m).memSet hv
  apply hm.imp
  apply (rows hn K).lookup (arg := fun u : VertexCtx m => arg u.1)
    (p := fun u => old u.1) (a := fun u => (b u.1, u.2)) (ht.liftV m)
  exact ((hb.liftV m).pair hv).congr (by intro u; rw [rows_code]; rfl)

theorem candidate (hn : Can x (fun i => unary (n i))) (K : ℕ)
    (arg : Y → X) (G : ∀ j, SimpleGraph (Fin (n (arg j))))
    (old : ∀ j, Row K (n (arg j)) → Prop)
    (b : ∀ j, Bag.Name K (n (arg j))) (C : ∀ j, Finset (Fin (n (arg j))))
    (hg : Can y (fun j => encode (G j)))
    (ht : Can y (fun j => (rows hn K).table (arg j) (old j)))
    (hb : Can y (fun j => Bag.code K (b j))) (hc : Can y (fun j => setCode (C j))) :
    Decides y (fun j => Tree.Trial (G j) K (C j) (Bag.value K (b j)) ∧
      ∀ w ∈ C j \ Bag.value K (b j), old j (b j, w)) := by
  have hN := Can.order G hg
  have hB := Bag.can_value K hN b hb
  have trial := Can.trial G hg (k := fun _ => K) (Can.const _ (unary K)) hc hB
  exact trial.and (children hn K arg old b (fun j => C j \ Bag.value K (b j))
    hN ht hb (hN.diff hc hB))

theorem update (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hn : Can x (fun i => unary (n i))) (K : ℕ) :
    Decides (rows hn K).updateWord (fun u => pass (G u.arg) K u.old u.cell) := by
  let d := rows hn K
  let row := fun i => Row K (n i)
  let m := fun u : Update row => n u.arg
  let g := fun u : Update row => G u.arg
  have hG := d.updateOuter.trans (hg.reindex Update.arg)
  have hN := Can.order (n := m) g hG
  have hr : Can d.updateWord (fun u => rowCode K u.cell) :=
    d.updateCell.congr (by intro u; exact rows_code _ _ _ _)
  obtain ⟨hv, hc⟩ := interior_can (n := m) g hG K Update.cell hr
  let bags := Bag.domain hN K
  apply hv.and
  apply bags.ex
  have hb : Can bags.bind (fun u => Bag.code K u.2) :=
    bags.var.congr (by intro u; exact Bag.domain_code _ _ _ _)
  exact candidate hn K (fun u : Σ j : Update row, Bag.Name K (m j) => u.1.arg)
    (fun u => g u.1) (fun u => u.1.old) Sigma.snd (fun u => interior (g u.1) u.1.cell)
    (bags.lift hG) (bags.lift d.updateOld) hb (bags.lift hc)

end Fixed

theorem Can.fixedCapacity (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (K : ℕ) : Decides x (fun i => signedTreewidth (G i) ≤ (K : ℤ) - 1) := by
  have hn := Can.order G hg
  let d := Fixed.rows hn K
  let f := fun i => Fixed.pass (G i) K
  let yes := fun i => (f i)^[n i] (fun _ => False)
  have ht := d.iterate (fun _ _ => False) f hn d.empty (Fixed.update G hg hn K)
  have h : Decides x (fun i => ∀ v, yes i (Bag.empty K (n i), v)) := by
    apply hn.allV (fun i v => yes i (Bag.empty K (n i), v))
    apply d.lookup (arg := Sigma.fst) (p := fun u => yes u.1)
      (a := fun u => (Bag.empty K (n u.1), u.2)) (ht.liftV n)
    exact ((Bag.can_empty (x := x) K n).liftV n |>.pair (Can.varV x n)).congr
      (by intro u; exact (Fixed.rows_code hn K u.1 (Bag.empty K (n u.1), u.2)).symm)
  exact h.congr (fun i => (Fixed.decision_iff (G i) K).symm)

/-- Each fixed capacity admits a polynomial-time target-model test on all
finite graphs, with a total clock on all strings. The exponent is allowed
to depend on the fixed capacity. -/
theorem fixed_capacity_machine (K : ℕ) :
    ∃ (M : Machine) (C k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
      (∀ z : Word, (M.atClock C k z).state = none) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        Writes (M.atClock C k (encode G)) [decide (signedTreewidth G ≤ (K : ℤ) - 1)] := by
  let source := fun g : Input.Instance => encode g.2
  have h := Can.fixedCapacity (n := Sigma.fst) (X := Input.Instance)
    Sigma.snd (Can.refl source) K
  obtain ⟨M, C, k, hC, hk, halt, writes⟩ := h.decide.compile
  exact ⟨M, C, k, hC, hk, halt, fun n G => writes ⟨n, G⟩⟩

end Planar.Stack
end

-- Planar.MachineFixedStrategy
section
/-!
# Recovering successful bags from the component table

For a successful connected interior the extractor chooses the first
named bag that passes all child tests. The table after as many rounds as
vertices decides those tests for every child, so no further recursive
search is required.
-/

namespace Planar.Stack
open Planar.Tree OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n : X → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}

theorem Domain.pick {A : X → Type} (d : Domain x A) (p : ∀ i, A i → Prop)
    (test : Decides d.bind (fun e => p e.1 e.2)) (ok : ∀ i, ∃ a, p i a) :
    ∃ a : ∀ i, A i, (∀ i, p i (a i)) ∧ Can x (fun i => d.code i (a i)) := by
  have ht := test.reindex fun e : Entry d.rows => (⟨e.arg, e.val⟩ : Σ i, A i)
  obtain ⟨a, ha, hc⟩ := d.listed.chooseEntry p ht
    (by intro i; obtain ⟨a,h⟩ := ok i; exact ⟨a,d.covers _ _,h⟩)
  exact ⟨a, fun i => (ha i).2, hc⟩

namespace Fixed
variable {m K : ℕ} {g : SimpleGraph (Fin m)} [DecidableRel g.Adj]

def possible (g : SimpleGraph (Fin m)) [DecidableRel g.Adj]
    (K : ℕ) (C : Finset (Fin m)) (b : Bag.Name K m) :=
  Trial g K C (Bag.value K b) ∧
    ∀ D, Component g (C \ Bag.value K b) D → Tree.Entry g K D

theorem possible_iff (C : Finset (Fin m)) (b : Bag.Name K m) :
    possible g K C b ↔ Trial g K C (Bag.value K b) ∧
      ∀ w ∈ C \ Bag.value K b, (pass g K)^[m] (fun _ => False) (b,w) := by
  unfold possible
  refine and_congr_right (fun ht => ?_)
  constructor
  · intro h w hw
    have hc := componentFrom_spec g hw
    have he := h _ hc
    have hs : (componentFrom g (C \ Bag.value K b) w).card ≤ m := by
      simpa using Finset.card_le_univ (componentFrom g (C \ Bag.value K b) w)
    have hm := (mem_table_iff hs).mpr ⟨hc.connected, he⟩
    rw [child_eq ht hw] at hm
    exact (pass_iff g m (b,w) (Finset.mem_sdiff.mp hw).2).mpr hm
  · intro h D hd
    obtain ⟨w, hw⟩ := hd.nonempty
    have hv := hd.subset hw
    have hm := (pass_iff g m (b,w) (Finset.mem_sdiff.mp hv).2).mp (h w hv)
    have he : D = interior g (b,w) :=
      (hd.unique (componentFrom_spec g hv) hw (mem_componentFrom g hv)).trans (child_eq ht hv)
    rw [← he] at hm
    exact ((mem_table_iff (show D.card ≤ m by simpa using Finset.card_le_univ D)).mp hm).2

theorem chooseBag (K : ℕ) (hg : Can x (fun i => encode (G i)))
    (C : ∀ i, Finset (Fin (n i))) (hc : Can x (fun i => setCode (C i)))
    (ok : ∀ i, ((G i).induce (C i : Set (Fin (n i)))).Connected ∧ Tree.Entry (G i) K (C i)) :
    ∃ B : ∀ i, Finset (Fin (n i)), Can x (fun i => setCode (B i)) ∧
      ∀ i, Trial (G i) K (C i) (B i) ∧
        ∀ D, Component (G i) (C i \ B i) D → Tree.Entry (G i) K D := by
  let p := fun i => possible (G i) K (C i)
  have ex (i : X) : ∃ b, p i b := by
    obtain ⟨B, ht, he⟩ := (ok i).2.transition (ok i).1
    obtain ⟨b, rfl⟩ := Bag.covers K B ht.small
    exact ⟨b, ht, he⟩
  have hn := Can.order G hg
  let d := rows hn K
  let f := fun i => pass (G i) K
  let yes := fun i => (f i)^[n i] (fun _ => False)
  have ht := d.iterate (fun _ _ => False) f hn d.empty (update G hg hn K)
  let bags := Bag.domain hn K
  have hb : Can bags.bind (fun u => Bag.code K u.2) :=
    bags.var.congr (by intro u; exact Bag.domain_code _ _ _ _)
  have test : Decides bags.bind (fun u => p u.1 u.2) := by
    have h := candidate hn K (fun u : Σ i, Bag.Name K (n i) => u.1)
      (fun u => G u.1) (fun u => yes u.1) Sigma.snd (fun u => C u.1)
      (bags.lift hg) (bags.lift ht) hb (bags.lift hc)
    exact h.congr (fun _ => (possible_iff _ _).symm)
  obtain ⟨b, hp, hcode⟩ := bags.pick p test ex
  have hh : Can x (fun i => Bag.code K (b i)) :=
    hcode.congr (by intro i; exact Bag.domain_code _ _ _ _)
  exact ⟨fun i => Bag.value K (b i), Bag.can_value K hn b hh, hp⟩

theorem strategy (K : ℕ) (hg : Can x (fun i => encode (G i))) (ok : ∀ i, Small (G i) K) :
    Strategy x G (fun _ => K) (fun i => Tree.Entry (G i) K) := by
  refine ⟨hg, fun i _ hc => (ok i).entry hc, ?_⟩
  intro Y y arg C hx hc he
  exact chooseBag (n := fun j => n (arg j)) (G := fun j => G (arg j)) K
    (hx.trans (hg.reindex arg)) C hc he

end Fixed
end Planar.Stack
end

-- Planar.MachinePinTable
section
/-!
# Polynomial saturation and backtracking decisions for pin covers
-/

namespace Planar.Stack.PinDP.Access
open Planar.Tree.Medial

variable {X : Type} {x : X → Word} {V P H : X → Type} {u : X → ℕ}
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (P i)]
    {cost : ∀ i, Finset (V i) → Finset (V i) → ℕ}
    {pin : ∀ i, P i → Finset (V i)} {upper : ∀ i, H i → Finset (V i)}
    {ord : ∀ i, Finset (V i) → ℕ}
    (a : Access x u cost pin upper)
    {r : ∀ i, Row (P i) (u i)} {w : ∀ i, Choice (P i) (H i)}
    {p : ∀ i, Row (P i) (u i) → Prop}

theorem legal (hr : Can x (fun i => a.rows.code i (r i)))
    (hw : Can x (fun i => a.options.code i (w i)))
    (hp : Can x (fun i => a.rows.table i (p i))) :
    Decides x (fun i => Legal (cost i) (pin i) (upper i) (p i) (r i) (w i)) := by
  have ha := a.pending hr
  have hs := (a.pins.card (a.pins.diff ha (a.group hw))).testLt (a.pins.card ha)
  have ht := (a.charge hw).testLe (a.remaining hr)
  have hn := a.rows.lookup (arg := id) (p := p)
    (a := fun i => next (cost i) (pin i) (upper i) (r i) (w i)) hp (a.advance hr hw)
  exact hs.and (ht.and hn)

theorem check (hr : Can x (fun i => a.rows.code i (r i)))
    (hp : Can x (fun i => a.rows.table i (p i))) :
    Decides a.options.bind (fun v =>
      Legal (cost v.1) (pin v.1) (upper v.1) (p v.1) (r v.1) v.2) :=
  (a.pull Sigma.fst a.options.outer).legal (r := fun v => r v.1)
    (w := Sigma.snd) (p := fun v => p v.1) (a.options.lift hr) a.options.var (a.options.lift hp)

theorem advanceTable (hr : Can x (fun i => a.rows.code i (r i)))
    (hp : Can x (fun i => a.rows.table i (p i))) :
    Decides x (fun i => step (cost i) (pin i) (upper i) (p i) (r i)) :=
  (a.pins.eqSet (a.pending hr) a.pins.emptySet).or
    (a.options.ex (fun i => Legal (cost i) (pin i) (upper i) (p i) (r i)) (a.check hr hp))

theorem solve (hc : ∀ i, CoverTest.Cuts (ord i) (u i) (cost i)) :
    Can x (fun i => a.rows.table i (Good (ord i) (pin i) (upper i))) := by
  let f := fun i => step (u := u i) (cost i) (pin i) (upper i)
  have h := (a.pull Update.arg a.rows.updateOuter).advanceTable
    (r := Update.cell) (p := Update.old) a.rows.updateCell a.rows.updateOld
  apply (a.rows.saturate f (fun i => monotone _ _ _) h).congr
  intro i
  rw [show f i = step (u := u i) (cost i) (pin i) (upper i) from rfl,exact_table _ _ (hc i)]

theorem extract (hc : ∀ i, CoverTest.Cuts (ord i) (u i) (cost i))
    (hr : Can x (fun i => a.rows.code i (r i)))
    (good : ∀ i, Good (ord i) (pin i) (upper i) (r i)) (hne : ∀ i, (r i).1 ≠ ∅) :
    ∃ w : ∀ i, Choice (P i) (H i), Can x (fun i => a.options.code i (w i)) ∧
      ∀ i, Legal (cost i) (pin i) (upper i) (Good (ord i) (pin i) (upper i)) (r i) (w i) := by
  let p := fun i => Good (u := u i) (ord i) (pin i) (upper i)
  obtain ⟨w,ok,hw⟩ := a.options.pick (fun i =>
    Legal (cost i) (pin i) (upper i) (p i) (r i)) (a.check hr (a.solve hc))
    (fun i => (good i).choose (hc i) (hne i))
  exact ⟨w,hw,ok⟩

end Planar.Stack.PinDP.Access
end

-- Planar.MachineArithmetic
section
/-!
# Arithmetic for mask thresholds
-/

namespace Planar.Stack.Can
open Planar.Tree

variable {X : Type} {x : X → Word} {a b : X → ℕ}

theorem plus (h : Can x (fun i => unary (a i))) (k : ℕ) :
    Can x (fun i => unary (a i + k)) :=
  h.unary_add (b := fun _ => k) (Can.const _ _)

theorem scale (h : Can x (fun i => unary (a i))) (k : ℕ) :
    Can x (fun i => unary (k * a i)) :=
  Can.unary_mul (a := fun _ => k) (Can.const _ _) h

theorem unary_div (ha : Can x (fun i => unary (a i))) (hb : Can x (fun i => unary (b i)))
    (pos : ∀ i, 0 < b i) : Can x (fun i => unary (a i / b i)) := by
  let d := Domain.fin (ha.plus 1)
  let p := fun i (q : Fin (a i + 1)) => q.val * b i ≤ a i ∧ a i < (q.val + 1) * b i
  have eq (i : X) (q : Fin (a i + 1)) : p i q ↔ q.val = a i / b i := by
    unfold p
    rw [← Nat.le_div_iff_mul_le (pos i),← Nat.div_lt_iff_lt_mul (pos i)]
    omega
  have hv : Can d.bind (fun v => unary v.2.val) := d.var
  have ht := ((hv.unary_mul (d.lift hb)).testLe (d.lift ha)).and
    ((d.lift ha).testLt ((hv.plus 1).unary_mul (d.lift hb)))
  obtain ⟨q,hq,hc⟩ := d.pick p ht (fun i =>
    ⟨⟨a i / b i,Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩,(eq i _).mpr rfl⟩)
  exact hc.congr (fun i => congrArg unary ((eq i _).mp (hq i)))

theorem divide (ha : Can x (fun i => unary (a i))) (k : ℕ) (hk : 0 < k) :
    Can x (fun i => unary (a i / k)) :=
  ha.unary_div (b := fun _ => k) (Can.const _ _) (fun _ => hk)

theorem low (h : Can x (fun i => unary (a i))) : Can x (fun i => unary (lowLimit (a i))) :=
  ((h.scale 4).plus 3).divide 5 (by decide)

theorem pin (h : Can x (fun i => unary (a i))) : Can x (fun i => unary (pinLimit (a i))) :=
  (h.low.plus 1).divide 2 (by decide)

end Planar.Stack.Can
end

-- Planar.TreePathTable
section
/-!
# Exact length tables on finite domains

A table cell has a polynomial name and each transition carries a label.
The verifier can decide the initial predicate and the transition relation.
This gives a uniform polynomial computation of the whole table at any
unary length. Later we recover a concrete label sequence by backtracking.
-/

namespace Planar.Stack.PathTable

variable {A D : Type} {p : A → Prop} {r : A → D → A → Prop}
    {a b : A} {d : D} {l : List D} {k : ℕ}

def step (r : A → D → A → Prop) (s : A → Prop) (b : A) :=
  ∃ w : A × D, s w.1 ∧ r w.1 w.2 b

def Exact (p : A → Prop) (r : A → D → A → Prop) (k : ℕ) :=
  (step r)^[k] p

@[simp] lemma exact_zero : Exact p r 0 = p := rfl

lemma exact_succ : Exact p r (k+1) b ↔ ∃ w : A × D, Exact p r k w.1 ∧ r w.1 w.2 b := by
  rw [Exact,Function.iterate_succ_apply']
  rfl

lemma extend (h : Exact p r k a) (he : r a d b) : Exact p r (k+1) b :=
  exact_succ.mpr ⟨(a,d),h,he⟩

inductive Trace (r : A → D → A → Prop) : A → List D → A → Prop
  | nil (a : A) : Trace r a [] a
  | cons {a t b : A} {d : D} {l : List D} : r a d t → Trace r t l b → Trace r a (d::l) b

lemma Trace.exact (h : Trace r a l b) (ha : p a) : Exact p r l.length b := by
  suffices hh : ∀ k, Exact p r k a → Exact p r (k + l.length) b by
    simpa using hh 0 ha
  clear ha
  induction h with
  | nil => simp
  | cons he _ ih =>
    intro k hk
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using ih (k+1) (extend hk he)

end Planar.Stack.PathTable

namespace Planar.Stack.PathTable

variable {X Y : Type} {x : X → Word} {y : Y → Word} {A D : X → Type}
    {p : ∀ i, A i → Prop} {r : ∀ i, A i → D i → A i → Prop}
    {k : X → ℕ} {a : ∀ i, A i}

structure Access (x : X → Word) (p : ∀ i, A i → Prop)
    (r : ∀ i, A i → D i → A i → Prop) where
  states : Domain x A
  labels : Domain x D
  initial : Decides states.bind (fun u => p u.1 u.2)
  edge : Decides ((states.product labels).product states).bind
    (fun u => r u.1 u.2.1.1 u.2.1.2 u.2.2)

namespace Access

variable (h : Access x p r)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Access y (fun j => p (arg j)) (fun j => r (arg j)) where
  states := h.states.pull arg hx
  labels := h.labels.pull arg hx
  initial := h.states.ask p h.initial (fun u : Σ j, A (arg j) => arg u.1) Sigma.snd
    ((h.states.pull arg hx).lift hx) (h.states.pull arg hx).var
  edge := by
    let d := (h.states.product h.labels).product h.states
    let e := d.pull arg hx
    exact d.ask (fun i z => r i z.1.1 z.1.2 z.2) h.edge
      (fun u : Σ j, (A (arg j) × D (arg j)) × A (arg j) => arg u.1) Sigma.snd
      (e.lift hx) e.var

def options := h.states.product h.labels

theorem predecessor {old : ∀ i, A i → Prop}
    (ho : Can x (fun i => h.states.table i (old i)))
    (ha : Can x (fun i => h.states.code i (a i))) :
    Decides h.options.bind (fun u => old u.1 u.2.1 ∧ r u.1 u.2.1 u.2.2 (a u.1)) := by
  have hw : Can h.options.bind (fun u =>
      pair (h.states.code u.1 u.2.1) (h.labels.code u.1 u.2.2)) := h.options.var
  have ht := h.states.lookup (arg := Sigma.fst) (p := fun u => old u.1)
    (a := fun u => u.2.1) (h.options.lift ho) hw.fst
  have he := (h.options.product h.states).ask (fun i z => r i z.1.1 z.1.2 z.2)
    h.edge (fun u : Σ i, A i × D i => u.1) (fun u => (u.2,a u.1)) h.options.outer
    (h.options.var.pair (h.options.lift ha))
  exact ht.and he

theorem table (hk : Can x (fun i => unary (k i))) :
    Can x (fun i => h.states.table i (Exact (p i) (r i) (k i))) := by
  refine h.states.iterate p (fun i => step (r i)) hk (h.states.collect p h.initial) ?_
  let H := h.pull Update.arg h.states.updateOuter
  exact H.options.ex (fun u w => u.old w.1 ∧ r u.arg w.1 w.2 u.cell)
    (H.predecessor (old := Update.old) (a := Update.cell) h.states.updateOld h.states.updateCell)

theorem decide (hk : Can x (fun i => unary (k i)))
    (ha : Can x (fun i => h.states.code i (a i))) :
    Decides x (fun i => Exact (p i) (r i) (k i) (a i)) :=
  h.states.lookup (arg := id) (p := fun i => Exact (p i) (r i) (k i)) (a := a)
    (h.table hk) ha

theorem previous (hk : Can x (fun i => unary (k i)))
    (ha : Can x (fun i => h.states.code i (a i)))
    (ht : ∀ i, Exact (p i) (r i) (k i + 1) (a i)) :
    Produces x h.options.code (fun i w => Exact (p i) (r i) (k i) w.1 ∧
      r i w.1 w.2 (a i)) := by
  obtain ⟨w,ok,hw⟩ := h.options.pick
    (fun i w => Exact (p i) (r i) (k i) w.1 ∧ r i w.1 w.2 (a i))
    (h.predecessor (h.table hk) ha) (fun i => exact_succ.mp (ht i))
  exact ⟨w,hw,ok⟩

end Access
end Planar.Stack.PathTable
end

-- Planar.TreePathExtract
section
/-!
# Recovering an exact length label sequence

To select a predecessor, recompute its table at one smaller length.
The saved suffix contains at most the initial number of labels.
-/

namespace Planar.Stack.PathTable

variable {A D : Type} {p : A → Prop} {r : A → D → A → Prop}
    {a : A} {k : ℕ}

structure Back (p : A → Prop) (r : A → D → A → Prop) (k : ℕ) (a : A) where
  left : ℕ
  cell : A
  suffix : List D
  valid : Exact p r left cell
  path : Trace r cell suffix a
  total : left + suffix.length = k

namespace Back

def start (h : Exact p r k a) : Back p r k a :=
  ⟨k,a,[],h,.nil _,rfl⟩

def take (b : Back p r k a) (hn : b.left ≠ 0) (w : A × D)
    (hw : Exact p r (b.left - 1) w.1 ∧ r w.1 w.2 b.cell) : Back p r k a :=
  ⟨b.left - 1,w.1,w.2 :: b.suffix,hw.1,.cons hw.2 b.path,by
    rw [List.length_cons]; have := b.total; omega⟩

lemma done (b : Back p r k a) (he : b.left = 0) :
    b.suffix.length = k ∧ ∃ t, p t ∧ Trace r t b.suffix a := by
  have hh := b.valid
  rw [he, exact_zero] at hh
  exact ⟨by have := b.total; omega, b.cell,hh,b.path⟩

end Back
end Planar.Stack.PathTable

namespace Planar.Stack.PathTable.Access

variable {X : Type} {x : X → Word} {A D : X → Type}
    {p : ∀ i, A i → Prop} {r : ∀ i, A i → D i → A i → Prop}
    {k : X → ℕ} {a : ∀ i, A i} (h : Access x p r)

def code (k : X → ℕ) (a : ∀ i, A i) (i : X) (b : Back (p i) (r i) (k i) (a i)) :=
  pair (unary b.left) (pair (h.states.code i b.cell) (pack (h.labels.code i) b.suffix))

open Planar.Stack.Bound in
theorem space (hk : Can x (fun i => unary (k i))) (a : ∀ i, A i) :
    ∃ q : Bound, ∀ i b, (h.code k a i b).length ≤ q (x i).length := by
  obtain ⟨n,hn⟩ := hk.unary_bound
  obtain ⟨s,hs⟩ := h.states.listed.length
  obtain ⟨d,hd⟩ := h.labels.listed.length
  refine ⟨2 * n + 2 * s + n * (2 * d + 1) + 2,?_⟩
  intro i b
  have ha := (Pack.member _ (h.states.covers i b.cell)).trans (hs i)
  have ht := Pack.upper (h.labels.code i) b.suffix (d (x i).length)
    (fun z _ => (Pack.member _ (h.labels.covers i z)).trans (hd i))
  have hl := b.total
  have h₀ := hn i
  have hp := ht.trans (Nat.mul_le_mul_right _ (show b.suffix.length ≤ n (x i).length by omega))
  simp only [code,length_pair,length_unary,eval_add,eval_num,eval_mul]
  omega

variable {b : ∀ i, Back (p i) (r i) (k i) (a i)}

theorem positive (hb : Can x (fun i => h.code k a i (b i)))
    (hn : ∀ i, (b i).left ≠ 0) :
    Produces x (h.code k a) (fun i c => c.left ≤ (b i).left - 1) := by
  unfold code at hb
  have hk := hb.fst.unary_sub (b := fun _ => 1) (Can.const _ _)
  have he (i : X) : Exact (p i) (r i) ((b i).left - 1 + 1) (b i).cell := by
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (hn i))]
    exact (b i).valid
  obtain ⟨w,hw,ok⟩ := h.previous (a := fun i => (b i).cell) hk hb.snd.fst he
  change Can x (fun i => pair (h.states.code i (w i).1) (h.labels.code i (w i).2)) at hw
  exact ⟨fun i => (b i).take (hn i) (w i) (ok i),hk.pair
    (hw.fst.pair (hw.snd.pair hb.snd.snd)),fun _ => le_rfl⟩

theorem advance (hb : Can x (fun i => h.code k a i (b i))) :
    Produces x (h.code k a) (fun i c => c.left ≤ (b i).left - 1) := by
  have hn : Can x (fun i => unary (b i).left) := by unfold code at hb; exact hb.fst
  have ht := (hn.unary_eq (b := fun _ => 0) (Can.const _ _)).decides
    (P := fun i => (b i).left = 0) (by intro i; simp)
  apply Produces.branch ht
  · exact ⟨fun u => b u,hb.reindex Subtype.val,fun u => by simp [u.property]⟩
  · let arg := fun u : {i // (b i).left ≠ 0} => u.val
    exact (h.pull arg (Can.refl _)).positive (k := fun u => k (arg u))
      (a := fun u => a (arg u)) (b := fun u => b (arg u)) (hb.reindex arg)
      (fun u => u.property)

theorem extract (hk : Can x (fun i => unary (k i)))
    (ha : Can x (fun i => h.states.code i (a i)))
    (ok : ∀ i, Exact (p i) (r i) (k i) (a i)) :
    Produces x (fun i => pack (h.labels.code i))
      (fun i l => l.length = k i ∧ ∃ t, p i t ∧ Trace (r i) t l (a i)) := by
  have hh : Produces x (h.code k a) (fun _ s => s.left = 0) := by
    refine Produces.descend _ k (fun _ b => b.left) (fun i => Back.start (ok i)) hk
      (hk.pair (ha.pair (Can.const x []))) (fun _ => le_rfl) (h.space hk a) ?_
    intro Y y arg v hx hv
    exact (h.pull arg hx).advance (k := fun j => k (arg j))
      (a := fun j => a (arg j)) (b := v) hv
  obtain ⟨t,ht,he⟩ := hh
  unfold code at ht
  exact ⟨fun i => (t i).suffix,ht.snd.snd,fun i => (t i).done (he i)⟩

end Planar.Stack.PathTable.Access
end

-- Planar.TreeResidue
section
/-!
# Circular distance for the radial walk test

The length budget is twice the allowed distance. A short signed
representative of a residue is convenient for concatenating walks.
The executable test compares the two canonical distances.
-/

namespace Planar.Tree.Radial

variable {m l k : ℕ} {a b : ℤ}

def Near (m l : ℕ) (a : ℤ) : Prop :=
  ∃ e : ℤ, a ≡ e [ZMOD (m : ℤ)] ∧ -(l : ℤ) ≤ 2 * e ∧ 2 * e ≤ l

lemma Near.zero (m l : ℕ) : Near m l 0 := ⟨0, .rfl, by omega⟩

lemma Near.congr (ha : Near m l a) (he : a ≡ b [ZMOD (m : ℤ)]) : Near m l b := by
  obtain ⟨e, h, hb⟩ := ha
  exact ⟨e, he.symm.trans h, hb⟩

lemma Near.mono (ha : Near m l a) (hle : l ≤ k) : Near m k a := by
  obtain ⟨e, h, hl, hr⟩ := ha
  exact ⟨e, h, by omega⟩

lemma Near.add (ha : Near m l a) (hb : Near m k b) : Near m (l + k) (a + b) := by
  obtain ⟨x, hx, lx, rx⟩ := ha
  obtain ⟨y, hy, ly, ry⟩ := hb
  exact ⟨x + y, hx.add hy, by omega⟩

lemma near_iff (h₀ : 0 ≤ a) (hm : a ≤ m) :
    Near m l a ↔ 2 * a ≤ l ∨ 2 * (m - a) ≤ l := by
  constructor
  · rintro ⟨e, h, hl, hr⟩
    obtain ⟨t, rfl⟩ := Int.modEq_iff_add_fac.mp h
    by_cases ht : 0 ≤ t
    · have hp : 0 ≤ (m : ℤ) * t := mul_nonneg (by omega) ht
      omega
    · have hn := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega)
        (show 0 ≤ (m : ℤ) by omega)
      rw [mul_neg_one] at hn
      omega
  · rintro (h | h)
    · exact ⟨a, .rfl, by omega⟩
    · refine ⟨a - m, Int.modEq_iff_add_fac.mpr ⟨-1, ?_⟩, by omega⟩
      rw [mul_neg_one, sub_eq_add_neg]

lemma near_mass {x y : ℕ} (h : x + y = m) :
    Near m (2 * l) x ↔ x ≤ l ∨ y ≤ l := by
  rw [near_iff (by omega) (by omega)]
  omega

def short (m l : ℕ) (a : ℤ) : Bool :=
  let r := a % m
  decide (2 * r ≤ l ∨ 2 * (m - r) ≤ l)

lemma short_iff (hm : 0 < m) : short m l a = true ↔ Near m l a := by
  have hp : 0 < (m : ℤ) := by omega
  have h := near_iff (l := l) (m := m) (Int.emod_nonneg a hp.ne')
    (Int.emod_lt_of_pos a hp).le
  simp only [short, decide_eq_true_eq, ← h]
  exact ⟨fun hn => hn.congr (Int.mod_modEq _ _), fun hn => hn.congr (Int.mod_modEq _ _).symm⟩

end Planar.Tree.Radial
end

-- Planar.TreeSigned
section
/-!
# Signed arithmetic for radial labels

An integer is stored as its nonnegative and nonpositive parts in unary.
Normalization uses two truncated subtractions. Congruence checks reduce
to ordinary divisibility of the absolute difference.
-/

namespace Planar.Stack

def zcode (a : ℤ) := pair (unary a.toNat) (unary (-a).toNat)

namespace Can

variable {X : Type} {x : X → Word} {a b : X → ℤ} {m n : X → ℕ}

theorem zparts (h : Can x (fun i => zcode (a i))) :
    Can x (fun i => unary (a i).toNat) ∧ Can x (fun i => unary (-(a i)).toNat) := by
  unfold zcode at h
  exact ⟨h.fst,h.snd⟩

theorem zmake (hm : Can x (fun i => unary (m i))) (hn : Can x (fun i => unary (n i)))
    (e : ∀ i, (m i : ℤ) - n i = a i) : Can x (fun i => zcode (a i)) := by
  apply ((hm.unary_sub hn).pair (hn.unary_sub hm)).congr
  intro i
  have := e i
  unfold zcode
  rw [show (a i).toNat = m i - n i by omega,show (-a i).toNat = n i - m i by omega]

theorem zneg (h : Can x (fun i => zcode (a i))) :
    Can x (fun i => zcode (-a i)) :=
  h.zparts.2.zmake h.zparts.1 (by intro i; omega)

theorem zabs (h : Can x (fun i => zcode (a i))) :
    Can x (fun i => unary (a i).natAbs) :=
  (h.zparts.1.unary_add h.zparts.2).congr (by intro i; congr 1; omega)

theorem znat (h : Can x (fun i => unary (m i))) :
    Can x (fun i => zcode (m i)) :=
  h.zmake (n := fun _ => 0) (Can.const _ _) (by intro i; omega)

theorem zadd (ha : Can x (fun i => zcode (a i))) (hb : Can x (fun i => zcode (b i))) :
    Can x (fun i => zcode (a i + b i)) :=
  (ha.zparts.1.unary_add hb.zparts.1).zmake
    (ha.zparts.2.unary_add hb.zparts.2) (by intro i; omega)

theorem zsub (ha : Can x (fun i => zcode (a i))) (hb : Can x (fun i => zcode (b i))) :
    Can x (fun i => zcode (a i - b i)) :=
  (ha.zadd hb.zneg).congr (by intro i; rw [sub_eq_add_neg])

theorem zmul (ha : Can x (fun i => zcode (a i))) (hb : Can x (fun i => zcode (b i))) :
    Can x (fun i => zcode (a i * b i)) := by
  obtain ⟨pa,na⟩ := ha.zparts
  obtain ⟨pb,nb⟩ := hb.zparts
  refine ((pa.unary_mul pb).unary_add (na.unary_mul nb)).zmake
    ((pa.unary_mul nb).unary_add (na.unary_mul pb)) ?_
  intro i
  have h (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
  push_cast
  calc
    _ = ((a i).toNat - ((-a i).toNat : ℤ)) * ((b i).toNat - ((-b i).toNat : ℤ)) := by ring
    _ = _ := by rw [h,h]

theorem zlt (ha : Can x (fun i => zcode (a i))) (hb : Can x (fun i => zcode (b i))) :
    Decides x (fun i => a i < b i) :=
  ((ha.zparts.1.unary_add hb.zparts.2).testLt
    (hb.zparts.1.unary_add ha.zparts.2)).congr (by intro i; omega)

theorem zeq (ha : Can x (fun i => zcode (a i))) (hb : Can x (fun i => zcode (b i))) :
    Decides x (fun i => a i = b i) :=
  ((ha.zlt hb).neg.and (hb.zlt ha).neg).congr (by intro i; omega)

theorem zmod (ha : Can x (fun i => zcode (a i))) (hb : Can x (fun i => zcode (b i)))
    (hm : Can x (fun i => unary (m i))) (hp : ∀ i, 0 < m i) :
    Decides x (fun i => a i ≡ b i [ZMOD (m i : ℤ)]) := by
  have ht := (hb.zsub ha).zabs
  apply (((ht.unary_div hm hp).unary_mul hm).unary_eq ht).decides
  intro i
  rw [decide_eq_true_eq, Int.modEq_iff_dvd, Int.natCast_dvd]
  exact ⟨fun h => h ▸ dvd_mul_left _ _, Nat.div_mul_cancel⟩

theorem zodd (ha : Can x (fun i => zcode (a i))) :
    Decides x (fun i => a i % 2 = 1) := by
  have ht := ha.zmod (b := fun _ => 1) (m := fun _ => 2)
    (Can.const _ _) (Can.const _ _) (by simp)
  exact ht.congr (by intro i; rfl)

end Can

end Planar.Stack
end

-- Planar.TreeRadialWalk
section
/-!
# Tabulating signed walks in an oriented multigraph

Each edge may be traversed in either direction. A row records only
start, end and residue. After at most K rounds the boolean component
says whether every closed walk so far has a short residue.
-/

namespace Planar.Tree.Radial

structure Arcs (E X : Type*) where
  tail : E → X
  head : E → X

namespace Arcs

variable {E X : Type*} {A : Arcs E X} {w : E → ℤ}
    {x y : X} {k l m : ℕ} {a : ℤ}

def src (A : Arcs E X) (d : E × Bool) : X := if d.2 then A.tail d.1 else A.head d.1

def tgt (A : Arcs E X) (d : E × Bool) : X := if d.2 then A.head d.1 else A.tail d.1

def cost (w : E → ℤ) (d : E × Bool) : ℤ := if d.2 then w d.1 else -(w d.1)

inductive Walk (A : Arcs E X) (w : E → ℤ) : X → X → ℕ → ℤ → Prop
  | nil (x : X) : Walk A w x x 0 0
  | cons (d : E × Bool) {y : X} {l : ℕ} {a : ℤ} :
      Walk A w (A.tgt d) y l a → Walk A w (A.src d) y (l + 1) (cost w d + a)

def Good (A : Arcs E X) (w : E → ℤ) (m k : ℕ) : Prop :=
  ∀ x l a, l ≤ k → A.Walk w x x l a → Near m l a

variable [Fintype E] [Fintype X] [DecidableEq X]

abbrev State (X : Type*) := X × X × ℤ

def initial (X : Type*) [Fintype X] [DecidableEq X] : Finset (State X) :=
  Finset.univ.image (fun x => (x,x,0))

def advance (A : Arcs E X) (w : E → ℤ) (m : ℕ) (s : Finset (State X)) :
    Finset (State X) :=
  s.biUnion fun t =>
    (Finset.univ.filter fun d => A.tgt d = t.1).image
      (fun d => (A.src d, t.2.1, (cost w d + t.2.2) % m))

def ok (m k : ℕ) (s : Finset (State X)) : Bool :=
  decide (∀ t ∈ s, t.1 = t.2.1 → short m k t.2.2 = true)

def table (A : Arcs E X) (w : E → ℤ) (m : ℕ) : ℕ → Finset (State X) × Bool
  | 0 => (initial X, true)
  | k + 1 =>
    let t := A.table w m k
    let s := A.advance w m t.1
    (s, t.2 && ok m (k + 1) s)

def test (A : Arcs E X) (w : E → ℤ) (m k : ℕ) : Bool := (A.table w m k).2

lemma mem_table :
    (x,y,a) ∈ (A.table w m k).1 ↔ ∃ z, A.Walk w x y k z ∧ a = z % m := by
  induction k generalizing x y a with
  | zero =>
    simp only [table, initial, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, he⟩
      cases he
      exact ⟨0, .nil _, by simp⟩
    · rintro ⟨_, hw, rfl⟩
      cases hw
      exact ⟨x, by simp⟩
  | succ k ih =>
    simp only [table, advance, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u,v,b⟩, ht, d, he, hj⟩
      dsimp only at he hj
      subst u
      cases hj
      obtain ⟨z, hz, rfl⟩ := ih.mp ht
      exact ⟨_, .cons d hz, ((Int.mod_modEq z m).add_left _).eq⟩
    · rintro ⟨_, hw, rfl⟩
      cases hw with
      | @cons d y l z hz =>
        refine ⟨(A.tgt d,y,z % m), ih.mpr ⟨_, hz, rfl⟩, d, rfl, ?_⟩
        exact congrArg (fun a => (A.src d,y,a)) ((Int.mod_modEq z m).add_left _).eq

lemma test_iff (hm : 0 < m) : A.test w m k = true ↔ A.Good w m k := by
  induction k with
  | zero =>
    simp only [test, table, true_iff]
    intro x l a hl hw
    have hz : l = 0 := by omega
    subst l
    cases hw
    exact Near.zero _ _
  | succ k ih =>
    have he : A.test w m (k + 1) = (A.test w m k && ok m (k + 1)
        (A.table w m (k + 1)).1) := rfl
    rw [he, Bool.and_eq_true, ih, ok, decide_eq_true_eq]
    constructor
    · rintro ⟨hb, hs⟩ x l a hl hw
      rcases Nat.eq_or_lt_of_le hl with h | h
      · subst l
        have hn := hs (x,x,a % m) (mem_table.mpr ⟨a, hw, rfl⟩) rfl
        exact ((short_iff hm).mp hn).congr (Int.mod_modEq _ _)
      · exact hb x l a (by omega) hw
    · intro hg
      refine ⟨fun x l a hl hw => hg x l a (by omega) hw, ?_⟩
      rintro ⟨x,y,b⟩ ht he
      dsimp only at he
      subst y
      obtain ⟨a, hw, rfl⟩ := mem_table.mp ht
      exact (short_iff hm).mpr ((hg _ _ _ le_rfl hw).congr (Int.mod_modEq _ _).symm)

lemma card_table (A : Arcs E X) (w : E → ℤ) (k : ℕ) (hm : 0 < m) :
    (A.table w m k).1.card ≤ Fintype.card X * (Fintype.card X * m) := by
  let residues := (Finset.range m).image (fun i : ℕ => (i : ℤ))
  have hs : (A.table w m k).1 ⊆
      (Finset.univ : Finset X) ×ˢ ((Finset.univ : Finset X) ×ˢ residues) := by
    rintro ⟨x,y,a⟩ ht
    obtain ⟨z, _, rfl⟩ := mem_table.mp ht
    have hp : 0 < (m : ℤ) := by omega
    have h₀ := Int.emod_nonneg z hp.ne'
    have h₁ := Int.emod_lt_of_pos z hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, residues, Finset.mem_image,
      Finset.mem_range]
    exact ⟨(z % m).toNat, by omega⟩
  have hc : residues.card ≤ m := Finset.card_image_le.trans (Finset.card_range _).le
  have h := Finset.card_le_card hs
  rw [Finset.card_product, Finset.card_product, Finset.card_univ] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))

end Arcs
end Planar.Tree.Radial
end

-- Planar.TreeFlow
section
/-!
# Signed walks and integer circulations

A flow is specified by its pairing with every integer potential.
A unit imbalance gives an outgoing step that reduces the absolute
size by one. The same induction also deals with balanced flows,
taking off closed walks until there are no edges left.
-/

namespace Planar.Tree.Radial.Arcs

variable {E X : Type*} [Fintype E] {A : Arcs E X} {w c : E → ℤ}
    {x y : X} {d : E × Bool} {k l m : ℕ} {a : ℤ}

def size (c : E → ℤ) := ∑ e, (c e).natAbs

def pair (c w : E → ℤ) := ∑ e, c e * w e

def gradient (A : Arcs E X) (p : X → ℤ) (e : E) := p (A.tail e) - p (A.head e)

def Flow (A : Arcs E X) (c : E → ℤ) (x y : X) :=
  ∀ p : X → ℤ, pair c (A.gradient p) = p x - p y

def Closed (A : Arcs E X) (c : E → ℤ) :=
  ∀ p : X → ℤ, pair c (A.gradient p) = 0

lemma Closed.flow (h : A.Closed c) (x : X) : A.Flow c x x := by
  intro p
  rw [h, sub_self]

lemma Flow.closed (h : A.Flow c x x) : A.Closed c := by
  intro p
  rw [h, sub_self]

lemma Flow.advance (h : A.Flow c x y) (hne : x ≠ y) :
    ∃ d, A.src d = x ∧ 0 < cost c d := by
  classical
  by_contra ht
  let p : X → ℤ := fun t => if t = x then 1 else 0
  have hn : pair c (A.gradient p) ≤ 0 := by
    refine Finset.sum_nonpos (fun e _ => ?_)
    have hl : A.tail e = x → c e ≤ 0 := fun he => le_of_not_gt
      (fun hh => ht ⟨(e,true), he, hh⟩)
    have hr : A.head e = x → 0 ≤ c e := fun he => le_of_not_gt
      (fun hh => ht ⟨(e,false), he, neg_pos.mpr hh⟩)
    by_cases h₁ : A.tail e = x <;> by_cases h₂ : A.head e = x <;>
      simp [gradient, p, h₁, h₂] <;> first | exact hl h₁ | exact hr h₂
  rw [h] at hn
  simp [p, hne.symm] at hn

omit [Fintype E] in
lemma positive_cost (hn : ¬∀ e, c e = 0) : ∃ d, 0 < cost c d := by
  obtain ⟨e, he⟩ := not_forall.mp hn
  rcases lt_or_gt_of_ne he with hh | hh
  · exact ⟨(e,false), neg_pos.mpr hh⟩
  · exact ⟨(e,true), hh⟩

omit [Fintype E] in
lemma cost_gradient (A : Arcs E X) (p : X → ℤ) (d : E × Bool) :
    cost (A.gradient p) d = p (A.src d) - p (A.tgt d) := by
  rcases d with ⟨e,_|_⟩ <;> simp [src, tgt, cost, gradient]

variable [DecidableEq E]

def unit (d : E × Bool) (e : E) : ℤ :=
  if e = d.1 then (if d.2 then 1 else -1) else 0

lemma pair_unit (d : E × Bool) (w : E → ℤ) : pair (unit d) w = cost w d := by
  simp [pair, unit, ite_mul, cost]

lemma pair_add_unit (d : E × Bool) (c w : E → ℤ) :
    pair (c + unit d) w = pair c w + cost w d := by
  rw [← pair_unit]
  simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma pair_sub_unit (d : E × Bool) (c w : E → ℤ) :
    pair (c - unit d) w = pair c w - cost w d := by
  rw [← pair_unit]
  simp only [pair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma size_sub_unit (hd : 0 < cost c d) : size c = size (c - unit d) + 1 := by
  have he (e : E) :
      (c e).natAbs = ((c - unit d) e).natAbs + (if e = d.1 then 1 else 0) := by
    by_cases h : e = d.1
    · subst e
      rcases d with ⟨e,_|_⟩ <;> simp [unit, cost] at hd ⊢ <;> omega
    · simp [unit, h]
  simp only [size, he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma size_add_unit_le (d : E × Bool) (c : E → ℤ) :
    size (c + unit d) ≤ size c + 1 := by
  have he (e : E) :
      ((c + unit d) e).natAbs ≤ (c e).natAbs + (if e = d.1 then 1 else 0) := by
    by_cases h : e = d.1
    · subst e
      rcases d with ⟨e,_|_⟩ <;> simp [unit] <;> omega
    · simp [unit, h]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ => he e)
  simpa only [size, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h

lemma Flow.sub_unit (h : A.Flow c (A.src d) y) : A.Flow (c - unit d) (A.tgt d) y := by
  intro p
  rw [pair_sub_unit, h, cost_gradient]
  omega

lemma Flow.add_unit (h : A.Flow c (A.tgt d) y) : A.Flow (c + unit d) (A.src d) y := by
  intro p
  rw [pair_add_unit, h, cost_gradient]
  omega

lemma Walk.flow (h : A.Walk w x y l a) :
    ∃ c, A.Flow c x y ∧ size c ≤ l ∧ pair c w = a := by
  induction h with
  | nil x =>
    refine ⟨fun _ => 0, fun p => ?_, ?_, ?_⟩ <;> simp [pair, size]
  | cons d _ ih =>
    obtain ⟨c, hc, hl, rfl⟩ := ih
    exact ⟨_, hc.add_unit, (size_add_unit_le d c).trans (Nat.add_le_add_right hl _),
      by rw [pair_add_unit, add_comm]⟩

/-- After leaving an open path from x to y, the rest contributes a short
residue. In the closed case we can choose the path to be empty. -/
lemma Good.trail (h : A.Good w m k) (hc : A.Flow c x y) (hk : size c ≤ k) :
    ∃ l a, A.Walk w x y l a ∧ l ≤ size c ∧ Near m (size c - l) (pair c w - a) := by
  induction hn : size c using Nat.strong_induction_on generalizing c x y with
  | h n ih =>
    have step (d : E × Bool) (v : X) (hd : 0 < cost c d) (hf : A.Flow c (A.src d) v) :
        ∃ l a, A.Walk w (A.src d) v l a ∧ l ≤ n ∧ Near m (n - l) (pair c w - a) := by
      have hs := size_sub_unit hd
      obtain ⟨l, a, hw, hl, hr⟩ := ih (size (c - unit d)) (by omega)
        hf.sub_unit (by omega) rfl
      refine ⟨l + 1, cost w d + a, .cons d hw, by omega, ?_⟩
      rw [pair_sub_unit] at hr
      have he : n - (l + 1) = size (c - unit d) - l := by omega
      rw [he, show pair c w - (cost w d + a) = pair c w - cost w d - a by omega]
      exact hr
    by_cases he : x = y
    · subst y
      refine ⟨0, 0, .nil _, Nat.zero_le _, ?_⟩
      rw [Nat.sub_zero, sub_zero]
      by_cases hz : ∀ e, c e = 0
      · rw [show pair c w = 0 by simp [pair, hz]]
        exact Near.zero _ _
      obtain ⟨d, hd⟩ := positive_cost hz
      obtain ⟨l, a, hw, hl, hr⟩ := step d _ hd (hc.closed.flow _)
      have hs := (h _ _ _ (by omega) hw).add hr
      rw [Nat.add_sub_of_le hl, add_sub_cancel] at hs
      exact hs
    · obtain ⟨d, rfl, hd⟩ := hc.advance he
      exact step d _ hd hc

lemma Good.closed (h : A.Good w m k) (hc : A.Closed c) (hk : size c ≤ k) :
    Near m (size c) (pair c w) := by
  by_cases hz : ∀ e, c e = 0
  · rw [show pair c w = 0 by simp [pair, hz]]
    exact Near.zero _ _
  obtain ⟨d, _⟩ := positive_cost hz
  obtain ⟨l, a, hw, hl, hr⟩ := h.trail (hc.flow (A.src d)) hk
  have hs := (h _ _ _ (hl.trans hk) hw).add hr
  rw [Nat.add_sub_of_le hl, add_sub_cancel] at hs
  exact hs

end Planar.Tree.Radial.Arcs
end

-- Planar.TreeSignedSum
section
/-!
# Signed sums and flow pairings on the stack machine
-/

namespace Planar.Stack

variable {X : Type} {x : X → Word} {A : X → Type}
    {repr : ∀ i, A i → Word} {l : ∀ i, List (A i)}

namespace Can

theorem unaryTotal (h : Can x (fun i => pack (repr i) (l i))) (f : ∀ i, A i → ℕ)
    (hf : Can (entryWord x repr l) (fun u => unary (f u.arg u.val))) :
    Can x (fun i => unary ((l i).map (f i)).sum) := by
  apply (h.traverse (fun i a => unary (f i a)) hf).congr
  intro i
  induction l i with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons,ih,List.map_cons,List.sum_cons,Stack.unary_add]

theorem ztotal (h : Can x (fun i => pack (repr i) (l i))) (f : ∀ i, A i → ℤ)
    (hf : Can (entryWord x repr l) (fun u => zcode (f u.arg u.val))) :
    Can x (fun i => zcode ((l i).map (f i)).sum) := by
  have hp := h.unaryTotal (fun i a => (f i a).toNat) hf.zparts.1
  have hn := h.unaryTotal (fun i a => (-f i a).toNat) hf.zparts.2
  apply hp.zmake hn
  intro i
  induction l i with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

end Can

private lemma sum_enum {B : Type} [DecidableEq B] {s : List B} (h : s.Nodup) (f : B → ℤ) :
    (s.map f).sum = ∑ a ∈ s.toFinset, f a := by
  induction s with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp h
    simp [ha,ih ht]

namespace Domain

variable (d : Domain x A)

theorem ztotal (f : ∀ i, A i → ℤ)
    (hf : Can d.bind (fun u => zcode (f u.1 u.2))) {u : ∀ i, Finset (A i)}
    (hu : Can x (fun i => d.subsetCode i (u i))) :
    Can x (fun i => zcode (∑ a ∈ u i, f i a)) := by
  classical
  let L := fun i => d.selected i (fun a => a ∈ u i)
  apply (Can.ztotal (repr := d.code) (l := L) hu f
    (hf.reindex fun e : Entry L => (⟨e.arg,e.val⟩ : Σ i, A i))).congr
  intro i
  have he : (L i).toFinset = u i := by ext; simp [L]
  rw [sum_enum (d.selected_nodup _ _) _,he]

theorem zsum [∀ i, Fintype (A i)] (f : ∀ i, A i → ℤ)
    (hf : Can d.bind (fun u => zcode (f u.1 u.2))) :
    Can x (fun i => zcode (∑ a, f i a)) :=
  d.ztotal f hf d.univSet

open Tree.Radial in
theorem pairing [∀ i, Fintype (A i)] {f g : ∀ i, A i → ℤ}
    (hf : Can d.bind (fun u => zcode (f u.1 u.2)))
    (hg : Can d.bind (fun u => zcode (g u.1 u.2))) :
    Can x (fun i => zcode (Arcs.pair (f i) (g i))) :=
  d.zsum (fun i a => f i a * g i a) (hf.zmul hg)

end Domain
end Planar.Stack
end

-- Planar.TreeCollision
section
/-!
# An integral dimension argument by counting bounded boxes

There are more inputs than outputs for an integer map with one
extra coordinate whose output coordinates grow at most linearly.
The two distinguished input coordinates are preserved separately.
-/

namespace Planar.Tree.Radial

variable {E X Y : Type*}

abbrev Box (X Y : Type*) (n : ℕ) := (X → Fin n) × (Y → Fin n) × Fin n

def encode (b n : ℕ) (hn : 0 < n) (z : ℤ) (hz : z.natAbs ≤ b * n) :
    Fin ((2 * b + 1) * n) := by
  refine ⟨(z + ↑(b * n)).toNat, ?_⟩
  rw [Nat.add_mul, Nat.mul_assoc, one_mul]
  omega

lemma encode_injective {b n : ℕ} {a c : ℤ} {hn : 0 < n}
    {ha : a.natAbs ≤ b * n} {hc : c.natAbs ≤ b * n}
    (h : encode b n hn a ha = encode b n hn c hc) : a = c := by
  have he := congrArg Fin.val h
  change (a + ↑(b * n)).toNat = (c + ↑(b * n)).toNat at he
  omega

variable [Fintype X] [Fintype Y] [Fintype E]

lemma more_inputs [DecidableEq X] [DecidableEq Y] [DecidableEq E] {b n : ℕ}
    (h : Fintype.card X + Fintype.card Y = Fintype.card E + 2)
    (hn : (2 * b + 1) ^ Fintype.card E < n) :
    Fintype.card ((E → Fin ((2 * b + 1) * n)) × Fin n × Fin n) <
      Fintype.card (Box X Y n) := by
  classical
  have hp := Nat.zero_lt_of_lt hn
  simp only [Box, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← Nat.mul_assoc (n ^ Fintype.card X), ← Nat.pow_add, h, Nat.mul_pow, Nat.pow_add,
    Nat.pow_two, Nat.mul_assoc ((2 * b + 1) ^ Fintype.card E)]
  rw [Nat.mul_comm ((2 * b + 1) ^ Fintype.card E)]
  exact Nat.mul_lt_mul_of_pos_left hn (Nat.mul_pos (Nat.pow_pos hp) (Nat.mul_pos hp hp))

theorem collision (x : X) (y : Y) {b n : ℕ}
    (h : Fintype.card X + Fintype.card Y = Fintype.card E + 2)
    (hn : (2 * b + 1) ^ Fintype.card E < n) (f : Box X Y n → E → ℤ)
    (hb : ∀ t e, (f t e).natAbs ≤ b * n) :
    ∃ u v, u ≠ v ∧ (∀ e, f u e = f v e) ∧ u.1 x = v.1 x ∧ u.2.1 y = v.2.1 y := by
  classical
  let g (t : Box X Y n) :=
    ((fun e => encode b n (Nat.zero_lt_of_lt hn) (f t e) (hb t e)), t.1 x, t.2.1 y)
  have hg : ¬Function.Injective g := fun hi =>
    (more_inputs h hn).not_ge (Fintype.card_le_of_injective g hi)
  unfold Function.Injective at hg
  push Not at hg
  obtain ⟨u,v,he,huv⟩ := hg
  obtain ⟨hf, hx, hy⟩ := (Prod.mk.inj he).imp_right Prod.mk.inj
  exact ⟨u, v, huv, fun e => encode_injective (congrFun hf e), hx, hy⟩

end Planar.Tree.Radial
end

-- Planar.TreeDual
section
/-!
# Integral duality from Euler's equality

The two gradient spaces are orthogonal. After fixing one additive
constant on each side, Euler's equality rules out any additional
independent circulation. We apply the bounded-box count to get an
integer relation and divide the potential by its nonzero coefficient.
The divisions are exact on differences, even with negative values.
-/

namespace Planar.Tree.Radial.Arcs

variable {E X Y : Type*} [Fintype E] {A : Arcs E X} {B : Arcs E Y}
    {c : E → ℤ}

def Connected (A : Arcs E X) :=
  ∀ p : X → ℤ, (∀ e, p (A.tail e) = p (A.head e)) → ∀ x y, p x = p y

lemma orthogonal_unique {u v w : E → ℤ} (ht : ∀ e, w e = u e + v e)
    (hu : pair u v = 0) (hw : pair w v = 0) : ∀ e, v e = 0 := by
  have hh : ∑ e, v e * v e = 0 := by
    unfold pair at hu hw
    simp only [ht, add_mul, Finset.sum_add_distrib, hu, zero_add] at hw
    exact hw
  intro e
  have hz : v e * v e = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => mul_self_nonneg (v e))).mp hh e
      (Finset.mem_univ _)
  exact (mul_eq_zero.mp hz).elim id id

def lift (f : X → Fin n) (x : X) : ℤ := f x

def pressure (A : Arcs E X) (B : Arcs E Y) (c : E → ℤ) (t : Box X Y n) (e : E) : ℤ :=
  (t.2.2.val : ℤ) * c e - A.gradient (lift t.1) e - B.gradient (lift t.2.1) e

lemma pressure_bound (A : Arcs E X) (B : Arcs E Y) (c : E → ℤ) (t : Box X Y n) (e : E) :
    (A.pressure B c t e).natAbs ≤ (size c + 2) * n := by
  have hs : (c e).natAbs ≤ size c :=
    Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  have hm : ((t.2.2.val : ℤ) * c e).natAbs ≤ size c * n := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
    exact Nat.mul_le_mul hs t.2.2.isLt.le
  rw [Nat.add_mul]
  simp only [pressure, gradient, lift]
  omega

variable [Fintype X] [Fintype Y]

structure Dual (A : Arcs E X) (B : Arcs E Y) : Prop where
  left : A.Connected
  right : B.Connected
  orthogonal : ∀ p q, pair (A.gradient p) (B.gradient q) = 0
  euler : Fintype.card X + Fintype.card Y = Fintype.card E + 2

namespace Dual

variable (h : A.Dual B)

include h

lemma closed (p : X → ℤ) : B.Closed (A.gradient p) := h.orthogonal p

lemma potential [Nonempty X] [Nonempty Y] (hc : B.Closed c) :
    ∃ p, A.gradient p = c := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨u,v,huv,he,hx,hy⟩ := collision x y h.euler
    (Nat.lt_succ_self ((2 * (size c + 2) + 1) ^ Fintype.card E))
    (A.pressure B c) (A.pressure_bound B c)
  let p := lift u.1 - lift v.1
  let q := lift u.2.1 - lift v.2.1
  let r : ℤ := u.2.2.val - (v.2.2.val : ℤ)
  have ht (e : E) : r * c e = A.gradient p e + B.gradient q e := by
    have hh := he e
    simp only [pressure, gradient, p, q, r, Pi.sub_apply, sub_mul] at hh ⊢
    omega
  have hw : pair (fun e => r * c e) (B.gradient q) = 0 := by
    simp only [pair, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ e, c e * B.gradient q e = 0 from hc q, mul_zero]
  have hq := orthogonal_unique (w := fun e => r * c e) ht (h.orthogonal p q) hw
  have hp (e : E) : p (A.tail e) - p (A.head e) = r * c e := by
    rw [ht, hq, add_zero]
    rfl
  have hr : r ≠ 0 := by
    intro hz
    have hh := h.left p (fun e => sub_eq_zero.mp ((hp e).trans (by rw [hz, zero_mul])))
    have hi := h.right q (fun e => sub_eq_zero.mp (hq e))
    apply huv
    refine Prod.ext (funext fun z => Fin.ext ?_) (Prod.ext (funext fun z => Fin.ext ?_) (Fin.ext ?_))
    · have he' := hh z x
      simp only [p, lift, Pi.sub_apply, hx] at he'
      omega
    · have he' := hi z y
      simp only [q, lift, Pi.sub_apply, hy] at he'
      omega
    · unfold r at hz
      omega
  refine ⟨fun z => p z / r, funext (fun e => ?_)⟩
  have he' := sub_eq_iff_eq_add'.mp (hp e)
  simp only [gradient, he', Int.add_mul_ediv_left _ _ hr, add_sub_cancel_left]

end Dual
end Planar.Tree.Radial.Arcs
end

-- Planar.TreeRoutes
section
/-!
# Signed crossing weights

A breadth-first expansion finds a route from each requested site to a
common root. The first suitable direction in the input list may be used
at every step. The signed edge counts telescope against every potential.
-/

namespace Planar.Tree.Radial.Arcs

variable {E X : Type*} [Fintype E] [DecidableEq X] {A : Arcs E X}
    {x y : X} {k : ℕ}

def up (A : Arcs E X) (x : X) (U : Finset X) : Finset X :=
  insert x ((Finset.univ.filter (fun d => A.tgt d ∈ U)).image A.src)

def ball (A : Arcs E X) (x : X) : ℕ → Finset X
  | 0 => {x}
  | k + 1 => A.up x (A.ball x k)

lemma mem_up {U : Finset X} :
    y ∈ A.up x U ↔ y = x ∨ ∃ d, A.tgt d ∈ U ∧ A.src d = y := by
  simp [up]

lemma mem_ball (A : Arcs E X) (x : X) (k : ℕ) : x ∈ A.ball x k := by
  cases k <;> simp [ball, mem_up]

lemma ball_subset (A : Arcs E X) (x : X) (k : ℕ) :
    A.ball x k ⊆ A.ball x (k + 1) := by
  induction k with
  | zero => simpa [ball] using A.mem_ball x 1
  | succ k ih =>
    rw [ball, ball]
    intro y hy
    rcases mem_up.mp hy with rfl | ⟨d,hd,rfl⟩
    · exact mem_up.mpr (.inl rfl)
    · exact mem_up.mpr (.inr ⟨d, ih hd, rfl⟩)

lemma ball_stable_or_large (A : Arcs E X) (x : X) (k : ℕ) :
    A.ball x (k + 1) = A.ball x k ∨ k < (A.ball x k).card := by
  induction k with
  | zero => right; simp [ball]
  | succ k ih =>
    rcases ih with he | hl
    · left
      rw [ball, he]
      exact he
    · by_cases he : A.ball x (k + 1) = A.ball x k
      · left
        rw [ball, he]
        exact he
      · have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨A.ball_subset x k, Ne.symm he⟩)
        right
        omega

lemma Connected.full [Fintype X] (h : A.Connected) (x y : X) :
    y ∈ A.ball x (Fintype.card X) := by
  let U := A.ball x (Fintype.card X)
  have he : A.up x U = U := (A.ball_stable_or_large x (Fintype.card X)).resolve_right
    (not_lt.mpr (Finset.card_le_univ _))
  have hs (d : E × Bool) (hd : A.tgt d ∈ U) : A.src d ∈ U :=
    he ▸ mem_up.mpr (.inr ⟨d, hd, rfl⟩)
  let p : X → ℤ := fun z => if z ∈ U then 1 else 0
  have hc : ∀ e, p (A.tail e) = p (A.head e) := by
    intro e
    have hh : A.tail e ∈ U ↔ A.head e ∈ U := ⟨hs (e,false), hs (e,true)⟩
    simp [p, hh]
  have hx : x ∈ U := A.mem_ball x _
  have hh := h p hc y x
  simpa [p, hx, U] using hh

def directions (L : List E) : List (E × Bool) :=
  L.flatMap (fun e => [(e,true), (e,false)])

variable {L : List E}

omit [Fintype E] in
lemma mem_directions (he : ∀ e, e ∈ L) (d : E × Bool) : d ∈ directions L := by
  cases d with
  | mk e b => cases b <;> simp [directions, he]

def pick (A : Arcs E X) (L : List E) (x y : X) (k : ℕ) :=
  (directions L).find? fun d => decide (A.tgt d ∈ A.ball x k ∧ A.src d = y)

lemma pick_spec (he : ∀ e, e ∈ L) (hy : y ∈ A.ball x (k+1)) (hne : y ≠ x) :
    ∃ d, A.pick L x y k = some d ∧ A.tgt d ∈ A.ball x k ∧ A.src d = y := by
  unfold pick
  cases hf : (directions L).find? (fun d =>
      decide (A.tgt d ∈ A.ball x k ∧ A.src d = y)) with
  | none =>
    obtain ⟨d,hd,hs⟩ := (mem_up.mp hy).resolve_left hne
    have hh := List.find?_eq_none.mp hf d (mem_directions he d)
    simp [hd, hs] at hh
  | some d =>
    have hx := List.find?_some hf
    exact ⟨d, rfl, of_decide_eq_true hx⟩

variable [DecidableEq E]

def route (A : Arcs E X) (L : List E) (x : X) : ℕ → X → (E → ℤ)
  | 0, _ => 0
  | k + 1, y =>
    if y = x then 0 else
      match A.pick L x y k with
      | none => 0
      | some d => A.route L x k (A.tgt d) + unit d

lemma route_spec (he : ∀ e, e ∈ L) (hy : y ∈ A.ball x k) :
    A.Flow (A.route L x k y) y x ∧ size (A.route L x k y) ≤ k := by
  induction k generalizing y with
  | zero =>
    have heq : y = x := by simpa [ball] using hy
    subst y
    simp [route, Flow, pair, size]
  | succ k ih =>
    by_cases h : y = x
    · subst y
      simp [route, Flow, pair, size]
    obtain ⟨d,hd,ht,hs⟩ := pick_spec he hy h
    obtain ⟨hf,hl⟩ := ih ht
    simp only [route, h, ↓reduceIte, hd]
    rw [← hs]
    exact ⟨hf.add_unit, (size_add_unit_le _ _).trans (Nat.add_le_add_right hl _)⟩

variable [Fintype X]

def weights {V : Type*} (A : Arcs E X) (L : List E) (x : X) (W : Finset V)
    (r : V → X) (e : E) : ℤ :=
  ∑ v ∈ W, A.route L x (Fintype.card X) (r v) e

lemma Connected.telescope {V : Type*} (h : A.Connected) (he : ∀ e, e ∈ L)
    (x : X) (W : Finset V) (r : V → X) (p : X → ℤ) :
    pair (A.gradient p) (A.weights L x W r) = ∑ v ∈ W, (p (r v) - p x) := by
  simp only [pair, weights, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_comm (A.gradient p _)]
  exact (route_spec he (h.full x (r v))).1 p

end Planar.Tree.Radial.Arcs
end

-- Planar.TreeTraceFlow
section
/-!
# Labelled walks as signed flows

A table cell consists of a current vertex and a short auxiliary state.
Transitions add oriented darts at the start of the walk. The extracted
sequence gives a signed flow satisfying any invariant preserved by such
additions. In particular we can read all of its coefficients in unary.
-/

namespace Planar.Tree.Radial.Arcs

open Stack PathTable

variable {E V C : Type} {B : Arcs E V}
    {r : C → E × Bool → C → Prop} {a b : V × C} {k : ℕ} {l : List (E × Bool)}

def transition (B : Arcs E V) (r : C → E × Bool → C → Prop)
    (a : V × C) (d : E × Bool) (b : V × C) :=
  a.1 = B.tgt d ∧ b.1 = B.src d ∧ r a.2 d b.2

def Route (B : Arcs E V) (r : C → E × Bool → C → Prop)
    (a b : V × C) (k : ℕ) :=
  Exact (· = a) (B.transition r) k b

lemma Route.nil : B.Route r a a 0 := rfl

lemma Route.step {u v c : C} {x : V} {d : E × Bool}
    (h : B.Route r (x,u) (B.tgt d,v) k) (hr : r v d c) :
    B.Route r (x,u) (B.src d,c) (k+1) :=
  extend h ⟨rfl,rfl,hr⟩

lemma Connected.route_exists [Fintype E] [Fintype V] [DecidableEq V]
    (h : B.Connected) (x y : V) :
    ∃ k : Fin (Fintype.card V+1), B.Route (fun _ _ _ => True) (x,()) (y,()) k := by
  suffices hh : ∀ n : ℕ, y ∈ B.ball x n →
      ∃ k : Fin (n+1), B.Route (fun _ _ _ => True) (x,()) (y,()) k by
    exact hh _ (h.full _ _)
  intro n
  induction n generalizing y with
  | zero =>
    intro hy
    have he : y = x := by simpa [ball] using hy
    rw [he]
    exact ⟨⟨0,by omega⟩,.nil⟩
  | succ n ih =>
    intro hy
    rcases mem_up.mp hy with rfl | ⟨d,hd,rfl⟩
    · exact ⟨⟨0,by omega⟩,.nil⟩
    obtain ⟨k,hk⟩ := ih _ hd
    exact ⟨⟨k+1,by omega⟩,hk.step trivial⟩

variable [DecidableEq E]

def traceFlow (l : List (E × Bool)) : E → ℤ := (l.map unit).sum

lemma traceFlow_apply (l : List (E × Bool)) (e : E) :
    traceFlow l e = (l.map (fun d => unit d e)).sum := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [traceFlow,List.map_cons,List.sum_cons,Pi.add_apply] at ih ⊢
    rw [ih]

variable [Fintype E]

lemma size_traceFlow (l : List (E × Bool)) : size (traceFlow l) ≤ l.length := by
  induction l with
  | nil => simp [traceFlow,size]
  | cons d l ih =>
    have he : traceFlow (d :: l) = traceFlow l + unit d := by simp [traceFlow,add_comm]
    rw [he,List.length_cons]
    exact (size_add_unit_le _ _).trans (Nat.add_le_add_right ih _)

omit [Fintype E] in
lemma invariant (h : Trace (B.transition r) a l b)
    (P : V → C → (E → ℤ) → Prop) (hi : P a.1 a.2 0)
    (step : ∀ c v w d, P (B.tgt d) v c → r v d w → P (B.src d) w (c + unit d)) :
    P b.1 b.2 (traceFlow l) := by
  suffices hh : ∀ c, P a.1 a.2 c → P b.1 b.2 (c + traceFlow l) by
    simpa using hh 0 hi
  clear hi
  induction h with
  | nil => simp [traceFlow]
  | @cons a t b d l he _ ih =>
    intro c hc
    obtain ⟨ha,ht,hr⟩ := he
    have hz : P t.1 t.2 (c + unit d) := by
      rw [ha] at hc
      rw [ht]
      exact step _ _ _ _ hc hr
    simpa only [traceFlow,List.map_cons,List.sum_cons,add_assoc] using ih _ hz

lemma flow_of_trace (h : Trace (B.transition r) a l b) :
    B.Flow (traceFlow l) b.1 a.1 := by
  refine invariant h (fun x _ c => B.Flow c x a.1) ?_ (fun _ _ _ _ hf _ => hf.add_unit)
  simp [Flow,pair]

end Planar.Tree.Radial.Arcs
end

-- Planar.TreeArcAccess
section
/-!
# Effective arcs, signed paths and transition labels
-/

namespace Planar.Stack
open Tree.Radial

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V C : X → Type}
    {B : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {u : Domain x C} {r : ∀ i, C i → E i × Bool → C i → Prop}

namespace Domain

def directions (e : Domain x E) := e.product (.bool x)

variable [∀ i, DecidableEq (E i)] {d : ∀ i, E i × Bool} {z : ∀ i, E i}

theorem unitValue (hd : Can x (fun i => e.directions.code i (d i)))
    (hz : Can x (fun i => e.code i (z i))) :
    Can x (fun i => zcode (Arcs.unit (d i) (z i))) := by
  change Can x (fun i => pair (e.code i (d i).1) [(d i).2]) at hd
  have he := e.eq id (a := z) (b := fun i => (d i).1) hz hd.fst
  have hb := hd.snd.ite (Can.const x (zcode 1)) (Can.const x (zcode (-1)))
  apply (he.ite hb (Can.const x (zcode 0))).congr
  intro i
  simp only [Arcs.unit]
  split <;> first | rfl | split <;> rfl

theorem traceValue {l : ∀ i, List (E i × Bool)}
    (hl : Can x (fun i => pack (e.directions.code i) (l i)))
    (hz : Can x (fun i => e.code i (z i))) :
    Can x (fun i => zcode (Arcs.traceFlow (l i) (z i))) := by
  let f := e.pull (fun u : Entry l => u.arg) (Can.outer x e.directions.code l)
  have he := hz.inEntry e.directions.code l
  have hd := Can.item x e.directions.code l
  have h := unitValue (e := f) (z := fun u => z u.arg) (d := Entry.val) hd he
  apply (hl.ztotal (fun i d => Arcs.unit d (z i)) h).congr
  intro i
  rw [Arcs.traceFlow_apply]

end Domain

structure ArcAccess (e : Domain x E) (v : Domain x V) (B : ∀ i, Arcs (E i) (V i)) : Prop where
  tail : Uniform x e.code (fun i d => v.code i ((B i).tail d))
  head : Uniform x e.code (fun i d => v.code i ((B i).head d))

def LabelTest (e : Domain x E) (u : Domain x C)
    (r : ∀ i, C i → E i × Bool → C i → Prop) : Prop :=
  ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (a : ∀ j, C (arg j)) (d : ∀ j, E (arg j) × Bool) (b : ∀ j, C (arg j)),
    Can y (fun j => x (arg j)) → Can y (fun j => u.code (arg j) (a j)) →
    Can y (fun j => e.directions.code (arg j) (d j)) →
    Can y (fun j => u.code (arg j) (b j)) →
    Decides y (fun j => r (arg j) (a j) (d j) (b j))

namespace ArcAccess

theorem pull (h : ArcAccess e v B) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    ArcAccess (e.pull arg hx) (v.pull arg hx) (fun j => B (arg j)) :=
  ⟨h.tail.pull arg hx,h.head.pull arg hx⟩

theorem ends (h : ArcAccess e v B) {d : ∀ i, E i × Bool}
    (hd : Can x (fun i => e.directions.code i (d i))) :
    Can x (fun i => v.code i ((B i).src (d i))) ∧
    Can x (fun i => v.code i ((B i).tgt (d i))) := by
  change Can x (fun i => pair (e.code i (d i).1) [(d i).2]) at hd
  have hl := h.tail.call id (fun i => (d i).1) (Can.refl x) hd.fst
  have hr := h.head.call id (fun i => (d i).1) (Can.refl x) hd.fst
  constructor
  · apply (hd.snd.ite hl hr).congr
    intro i
    simp only [Arcs.src]
    split <;> rfl
  · apply (hd.snd.ite hr hl).congr
    intro i
    simp only [Arcs.tgt]
    split <;> rfl

variable {a b : ∀ i, V i × C i} {k : X → ℕ}

def path (h : ArcAccess e v B) (test : LabelTest e u r)
    (ha : Can x (fun i => (v.product u).code i (a i))) :
    PathTable.Access x (fun i => (· = a i)) (fun i => (B i).transition (r i)) where
  states := v.product u
  labels := e.directions
  initial := (v.product u).eq Sigma.fst (a := Sigma.snd) (b := fun z => a z.1)
    (v.product u).var ((v.product u).lift ha)
  edge := by
    let D := ((v.product u).product e.directions).product (v.product u)
    let T := Σ i, ((V i × C i) × (E i × Bool)) × (V i × C i)
    let f := fun t : T => t.1
    have hw : Can D.bind (fun t =>
        pair (pair (pair (v.code t.1 t.2.1.1.1) (u.code t.1 t.2.1.1.2))
          (e.directions.code t.1 t.2.1.2))
          (pair (v.code t.1 t.2.2.1) (u.code t.1 t.2.2.2))) := D.var
    have hx := D.outer
    obtain ⟨hl,hr⟩ := (h.pull f hx).ends (d := fun t => t.2.1.2) hw.fst.snd
    have ht := test f (fun t => t.2.1.1.2) (fun t => t.2.1.2) (fun t => t.2.2.2)
      hx hw.fst.fst.snd hw.fst.snd hw.snd.snd
    have h₁ := v.eq f (a := fun t => t.2.1.1.1)
      (b := fun t => (B t.1).tgt t.2.1.2) hw.fst.fst.fst hr
    have h₂ := v.eq f (a := fun t => t.2.2.1)
      (b := fun t => (B t.1).src t.2.1.2) hw.snd.fst hl
    exact h₁.and (h₂.and ht)

theorem decide (h : ArcAccess e v B) (test : LabelTest e u r)
    (ha : Can x (fun i => (v.product u).code i (a i)))
    (hb : Can x (fun i => (v.product u).code i (b i)))
    (hk : Can x (fun i => unary (k i))) :
    Decides x (fun i => (B i).Route (r i) (a i) (b i) (k i)) :=
  (h.path test ha).decide (a := b) hk hb

theorem extract (h : ArcAccess e v B) (test : LabelTest e u r)
    (ha : Can x (fun i => (v.product u).code i (a i)))
    (hb : Can x (fun i => (v.product u).code i (b i)))
    (hk : Can x (fun i => unary (k i)))
    (ok : ∀ i, (B i).Route (r i) (a i) (b i) (k i)) :
    Produces x (fun i => pack (e.directions.code i))
      (fun i l => l.length = k i ∧ PathTable.Trace ((B i).transition (r i)) (a i) l (b i)) := by
  apply Produces.mono ((h.path test ha).extract (a := b) hk hb ok)
  rintro i l ⟨hl,t,ht,hp⟩
  exact ⟨hl, ht ▸ hp⟩

end ArcAccess
end Planar.Stack
end

-- Planar.TreeDirect
section
/-!
# Direct masks after saturation

The complementary disks of exterior components suffice to recognize
a connected low mask. This gives the initialization and filling properties
used by the progress solver. Only ordinary connectivity, additivity of
orders off adjacencies, and the marking rules enter the proofs.
-/

open SimpleGraph

namespace Planar.Tree

namespace Incidence.Representatives

variable {V α : Type*} [DecidableEq α] {G : SimpleGraph V} {I : Incidence G α}

lemma mass_union_le (R : I.Representatives) (W : Finset V) (X Y : Finset α) :
    R.mass W (X ∪ Y) ≤ R.mass W X + R.mass W Y := by
  classical
  have heq : R.represented W (X ∪ Y) = R.represented W X ∪ R.represented W Y := by
    ext
    simp only [mem_represented, Finset.mem_union, and_or_left]
  unfold mass
  rw [heq]
  exact Finset.card_union_le _ _

end Incidence.Representatives

namespace Medial

variable {V α N : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {X Y C D E : Finset α} {R : I.Representatives} {W : Finset V}

lemma Coherent.mass_le_of_components (hm : M.Coherent)
    (h : ∀ C, Component M.graph X C → R.mass W C ≤ M.order C) :
    R.mass W X ≤ M.order X := by
  obtain ⟨L, heq, ho, hc⟩ := hm.partition X
  have aux : R.mass W (joinMasks L) ≤ (L.map M.order).sum := by
    clear heq ho
    induction L with
    | nil => simp [joinMasks]
    | cons C L ih =>
      have hC := h C (hc _ List.mem_cons_self)
      have hL := ih (fun D hd => hc D (List.mem_cons_of_mem _ hd))
      exact (R.mass_union_le _ _ _).trans (Nat.add_le_add hC hL)
  rwa [heq, ho] at aux

lemma Coherent.fill_order (hm : M.Coherent) (hxy : X ⊆ Y)
    (h : ∀ C, Component M.graph Xᶜ C → C ⊆ Y ∨ Disjoint C Y) :
    M.order Y + M.order (Y \ X) = M.order X := by
  classical
  have ha : Apart M.graph Yᶜ (Y \ X) := by
    refine ⟨disjoint_compl_left.mono_right Finset.sdiff_subset, ?_⟩
    intro a ha b hb he
    have han := Finset.mem_compl.mp ha
    obtain ⟨hby, hbx⟩ := Finset.mem_sdiff.mp hb
    have hax : a ∈ Xᶜ := Finset.mem_compl.mpr (fun hm => han (hxy hm))
    have hc := componentFrom_spec M.graph hax
    have hac := mem_componentFrom M.graph hax
    have hbc := hc.closed a hac b (Finset.mem_compl.mpr hbx) he
    rcases h _ hc with hs | hd
    · exact han (hs hac)
    · exact Finset.disjoint_left.mp hd hbc hby
  have heq : Yᶜ ∪ Y \ X = Xᶜ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
    have hs : a ∈ X → a ∈ Y := fun ha => hxy ha
    tauto
  have ht := hm.add _ _ ha
  rw [heq, M.compl, M.compl] at ht
  exact ht.symm

namespace Names

variable [DecidableEq V] {A : M.Names R K W N} {S : Finset N}

/-- If an exterior component is small but not direct, its complement
is direct and contains all the other exterior components. -/
lemma Ready.complement_of_small (h : A.Ready S) (hm : M.Coherent) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W)
    (hc : (M.graph.induce (C : Set α)).Connected)
    (hd : Component M.graph Cᶜ D) (hs : M.order D ≤ pinLimit K) (hn : ¬A.Direct S D) :
    A.Direct S Dᶜ := by
  have hdisk := hm.disk hc hd
  have hlight : ¬2 * R.mass W D ≤ W.card := fun hlight =>
    hn (h.easy hk hb D hdisk hlight hs)
  have hsum := R.mass_add_compl W D
  exact h.easy hk hb Dᶜ hdisk.compl (by omega) (by rwa [M.compl])

lemma Ready.other_direct (h : A.Ready S) (hm : M.Coherent) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W)
    (hc : (M.graph.induce (C : Set α)).Connected) (hl : M.Low K C)
    (hd : Component M.graph Cᶜ D) (hn : ¬A.Direct S D)
    (he : Component M.graph Cᶜ E) (hne : E ≠ D) : A.Direct S E := by
  by_contra hu
  have aux {F H : Finset α} (hf : Component M.graph Cᶜ F) (hnf : ¬A.Direct S F)
      (hh : Component M.graph Cᶜ H) (hnh : ¬A.Direct S H) (hne : F ≠ H) :
      pinLimit K < M.order F := by
    by_contra! hs
    have hdir := h.complement_of_small hm hk hb hc hf hs hnf
    exact hnh (hdir.subset (fun _ hx => Finset.mem_compl.mpr fun hy =>
      hne (hf.unique hh hy hx)) (hm.low hl.compl hh))
  exact not_lt.mpr (hm.small_other hl.compl hd he hne.symm (aux hd hn he hu hne.symm))
    (aux he hu hd hn hne)

lemma Ready.light_exterior (h : A.Ready S) (hm : M.Coherent) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W)
    (hc : (M.graph.induce (C : Set α)).Connected) (hl : M.Low K C)
    (hn : ¬A.Direct S C) (hd : Component M.graph Cᶜ D) (hs : M.order D ≤ pinLimit K) :
    R.mass W D ≤ M.order D := by
  apply balanced_light hb _ hs
  by_contra! hmass
  have hsum := R.mass_add_compl W D
  have hdir := h.easy hk hb Dᶜ (hm.disk hc hd).compl (by omega) (by rwa [M.compl])
  exact hn (hdir.subset hd.exterior_subset hl)

lemma Ready.initial_direct (h : A.Ready S) (hm : M.Coherent) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W)
    (hc : (M.graph.induce (C : Set α)).Connected)
    (heasy : 5 * M.order C + 4 * R.mass W C < 4 * (K + 1)) : A.Direct S C := by
  have hl : M.Low K C := by unfold Low lowLimit; omega
  by_contra hn
  have hsmall := fun {D : Finset α} => h.light_exterior (D := D) hm hk hb hc hl hn
  have aux (Y : Finset α) (hsub : C ⊆ Y) (hy : M.Disk Y ∨ Y = Finset.univ)
      (ho : M.order Y + M.order (Y \ C) = M.order C)
      (hmass : R.mass W (Y \ C) ≤ M.order (Y \ C)) : False := by
    have hsum := R.mass_add_sdiff W hsub
    have hl' : M.Low K Y := by unfold Low at *; omega
    obtain ⟨n, hlower, hupper⟩ := A.name Y hl' (hy.imp_right Or.inr)
    exact hn ⟨hl, n, h.init n ⟨Y, hlower, by omega⟩, hsub.trans hupper⟩
  by_cases he : ∃ D, Component M.graph Cᶜ D ∧ pinLimit K < M.order D
  · obtain ⟨D, hd, ho⟩ := he
    have heq : Dᶜ \ C = Cᶜ \ D := by ext; simp [and_comm]
    refine aux Dᶜ hd.exterior_subset (.inl (hm.disk hc hd).compl) ?_ ?_
    · rw [M.compl, heq, hm.remove hd, M.compl]
    · rw [heq]
      apply hm.mass_le_of_components
      intro E hE
      have hE' := hd.of_sdiff hE
      have hne : D ≠ E := by
        obtain ⟨x, hx⟩ := hE.nonempty
        intro hde
        exact (Finset.mem_sdiff.mp (hE.subset hx)).2 (hde.symm ▸ hx)
      exact hsmall hE' (hm.small_other hl.compl hd hE' hne ho)
  · refine aux Finset.univ (Finset.subset_univ _) (.inr rfl) ?_ ?_
    · simp [← Finset.compl_eq_univ_sdiff, M.compl]
    · rw [← Finset.compl_eq_univ_sdiff]
      exact hm.mass_le_of_components (fun D hd => hsmall hd
        (le_of_not_gt (fun ho => he ⟨D, hd, ho⟩)))

lemma Ready.easy_connected (h : A.Ready S) (hm : M.Coherent) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W)
    (hc : (M.graph.induce (C : Set α)).Connected)
    (hmass : 2 * R.mass W C ≤ W.card) (ho : M.order C ≤ pinLimit K) :
    A.Direct S C := by
  apply h.initial_direct hm hk hb hc
  have hs := balanced_light hb hmass ho
  have ht := pinLimit_bound hk
  omega

lemma Closed.fill_except (h : A.Closed S) (hm : M.Coherent)
    (hc : (M.graph.induce (C : Set α)).Connected) (hd : A.Direct S C)
    (he : D = ∅ ∨ Component M.graph Cᶜ D)
    (ho : ∀ E, Component M.graph Cᶜ E → E ≠ D → A.Direct S E) :
    A.Direct S Dᶜ := by
  have hl := (low_exterior hm hd.1 he).1.compl
  have hshape : M.Disk Dᶜ ∨ Dᶜ = ∅ ∨ Dᶜ = Finset.univ := by
    rcases he with rfl | he
    · simp
    · exact .inl (hm.disk hc he).compl
  obtain ⟨n, hlower, hupper⟩ := A.name Dᶜ hl hshape
  obtain ⟨hlc, m, hm', hu⟩ := hd
  refine ⟨hl, n, h.parts n m Cᶜ (.inl hm') (compl_le_compl hu) hlc.compl ?_, hupper⟩
  intro E hE
  by_cases heq : E = D
  · subst E
    refine ⟨A.bar n, .inr rfl, ?_⟩
    rw [A.upper_bar]
    simpa only [compl_compl] using compl_le_compl hlower
  obtain ⟨_, k, hk, hs⟩ := ho E hE heq
  exact ⟨k, .inl hk, hs⟩

lemma Closed.not_univ (h : A.Closed S) (hm : M.Coherent) (hn : ¬A.Conflict S) :
    ¬A.Direct S Finset.univ := by
  have hr := h.ready hm
  simpa only [Finset.compl_empty] using hr.consistent hn ∅ hr.empty

lemma Closed.exceptional (h : A.Closed S) (hm : M.Coherent) (hn : ¬A.Conflict S)
    (hc : (M.graph.induce (C : Set α)).Connected) (hd : A.Direct S C) :
    ∃ D, Component M.graph Cᶜ D ∧ ¬A.Direct S D := by
  by_contra he
  apply h.not_univ hm hn
  rw [← Finset.compl_empty]
  apply h.fill_except hm hc hd (.inl rfl)
  intro E hE _
  by_contra hE'
  exact he ⟨E, hE, hE'⟩

lemma Closed.disk_test (h : A.Closed S) (hm : M.Coherent) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W) (hn : ¬A.Conflict S)
    (hc : (M.graph.induce (C : Set α)).Connected) (hl : M.Low K C) :
    A.Direct S C ↔ ∃ D, Component M.graph Cᶜ D ∧ A.Direct S Dᶜ := by
  constructor
  · intro hd
    obtain ⟨D, he, hu⟩ := h.exceptional hm hn hc hd
    exact ⟨D, he, h.fill_except hm hc hd (.inr he) (fun _ =>
      (h.ready hm).other_direct hm hk hb hc hl he hu)⟩
  · rintro ⟨D, he, hu⟩
    exact hu.subset he.exterior_subset hl

/-- Fill any selection of direct exterior components. -/
theorem Closed.fill (h : A.Closed S) (hm : M.Coherent) (hk : 2040 ≤ K)
    (hb : R.Balanced M.order (pinLimit K) W) (hn : ¬A.Conflict S)
    (hc : (M.graph.induce (C : Set α)).Connected) (hd : A.Direct S C)
    (hsub : C ⊆ Y)
    (hsel : ∀ D, Component M.graph Cᶜ D → (D ⊆ Y ∧ A.Direct S D) ∨ Disjoint D Y) :
    A.Direct S Y := by
  obtain ⟨D, he, hu⟩ := h.exceptional hm hn hc hd
  have hdir := h.fill_except hm hc hd (.inr he) (fun _ =>
    (h.ready hm).other_direct hm hk hb hc hd.1 he hu)
  have hdis := (hsel D he).resolve_left (fun hs => hu hs.2)
  have ho := hm.fill_order hsub (fun E hE => (hsel E hE).imp_left And.left)
  exact hdir.subset (fun _ hy => Finset.mem_compl.mpr (fun hm =>
    Finset.disjoint_left.mp hdis hm hy))
    ((Nat.le_add_right _ _).trans (ho.le.trans hd.1))

end Names
end Medial
end Planar.Tree
end

-- Planar.TreeTouch
section
/-!
# Adjacencies of connected masks

We isolate the elementary graph facts used to grow a pair of adjacent
direct masks. For the order calculations we add the equality of increments
for two parts separated in the exterior. It holds for ordinary edge cuts.
-/

open SimpleGraph

namespace Planar.Tree.Medial

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y Z D E : Finset α}

lemma Touch.mono (h : M.Touch X Y) (hx : X ⊆ Z) (hy : Y ⊆ D) : M.Touch Z D := by
  obtain ⟨x, hxm, y, hym, hxy⟩ := h
  exact ⟨x, hx hxm, y, hy hym, hxy⟩

lemma Touch.union (h : M.Touch X (Y ∪ Z)) : M.Touch X Y ∨ M.Touch X Z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  rcases Finset.mem_union.mp hy with hy | hy
  · exact .inl ⟨x, hx, y, hy, hxy⟩
  · exact .inr ⟨x, hx, y, hy, hxy⟩

lemma Touch.connected (h : M.Touch X Y)
    (hx : (M.graph.induce (X : Set α)).Connected)
    (hy : (M.graph.induce (Y : Set α)).Connected) :
    (M.graph.induce (↑(X ∪ Y) : Set α)).Connected := by
  classical
  obtain ⟨x, hxm, y, hym, hxy⟩ := h
  have hc := componentFrom_spec M.graph (Finset.mem_union_left Y hxm)
  have he := mem_componentFrom M.graph (Finset.mem_union_left Y hxm)
  have hs := hc.contains Finset.subset_union_left hx hxm he
  have ht := hc.contains Finset.subset_union_right hy hym
    (hc.closed _ he _ (Finset.mem_union_right X hym) hxy)
  rw [← Finset.Subset.antisymm hc.subset (Finset.union_subset hs ht)]
  exact hc.connected

lemma Coherent.touch (hm : M.Coherent) (hx : X.Nonempty)
    (hd : Component M.graph Xᶜ D) : M.Touch D X := by
  by_contra hn
  obtain ⟨x, hxm⟩ := hx
  obtain ⟨d, hdm⟩ := hd.nonempty
  have hxd : x ∈ D := by
    refine connected_propagate (M.graph.induceUnivIso.connected_iff.mpr hm.connected)
      (fun a => a ∈ D) ?_ (Set.mem_univ d) hdm x (Set.mem_univ x)
    intro a _ b _ hab ha
    exact hd.closed _ ha _ (Finset.mem_compl.mpr (fun hb => hn ⟨a, ha, b, hb, hab⟩)) hab
  exact Finset.mem_compl.mp (hd.subset hxd) hxm

lemma exterior_disjoint (hd : Component M.graph Xᶜ D) : Disjoint D X :=
  Finset.disjoint_left.mpr fun _ hv => Finset.mem_compl.mp (hd.subset hv)

lemma exterior_of_no_touch (hd : Component M.graph (X ∪ Y)ᶜ D) (hn : ¬M.Touch D Y) :
    Component M.graph Xᶜ D := by
  refine ⟨hd.subset.trans (compl_le_compl Finset.subset_union_left), hd.connected, ?_⟩
  intro a ha b hb he
  apply hd.closed a ha b _ he
  refine Finset.mem_compl.mpr ?_
  intro h
  exact hn ⟨a, ha, b, (Finset.mem_union.mp h).resolve_left (Finset.mem_compl.mp hb), he⟩

lemma exterior_strict (hd : Component M.graph Xᶜ D) : X ⊂ X ∪ D := by
  obtain ⟨a, ha⟩ := hd.nonempty
  exact ⟨Finset.subset_union_left,
    fun hs => Finset.mem_compl.mp (hd.subset ha) (hs (Finset.mem_union_right _ ha))⟩

lemma Coherent.exterior_order (hm : M.Coherent) (hd : Component M.graph Xᶜ D) :
    M.order (X ∪ D) + M.order D = M.order X := by
  have he : Xᶜ \ D = (X ∪ D)ᶜ := by
    ext x
    simp
  have h := hm.remove hd
  rw [he, M.compl, M.compl, Nat.add_comm] at h
  exact h

lemma Coherent.exterior_le (hm : M.Coherent) (hd : Component M.graph Xᶜ D) :
    M.order (X ∪ D) ≤ M.order X :=
  (Nat.le_add_right _ _).trans_eq (hm.exterior_order hd)

lemma order_union_le (M : Medial I) (X Y : Finset α) :
    M.order (X ∪ Y) ≤ M.order X + M.order Y :=
  (Nat.le_add_left _ _).trans (M.submod _ _)

/-- Within a fixed union, the other shore is the complement of the
base joined to its exterior. -/
lemma exterior_identity (hxy : Disjoint X Y) :
    X ∪ (X ∪ Y)ᶜ = Yᶜ := by
  ext a
  simp only [Finset.mem_union, Finset.mem_compl]
  have h : a ∈ X → a ∉ Y := fun ha => Finset.disjoint_left.mp hxy ha
  tauto

lemma remainder_identity (hxy : Disjoint X Y) (hd : Component M.graph (X ∪ Y)ᶜ D) :
    X ∪ ((X ∪ Y)ᶜ \ D) = (Y ∪ D)ᶜ := by
  ext a
  simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
  have h : a ∈ X → a ∉ Y := fun ha => Finset.disjoint_left.mp hxy ha
  have hd' : a ∈ D → a ∉ X := fun ha hx =>
    Finset.mem_compl.mp (hd.subset ha) (Finset.mem_union_left _ hx)
  tauto

/-- Additive increments on the components of a disjoint set. -/
structure Ordinary (M : Medial I) : Prop extends M.Coherent where
  increments : ∀ X Y D, Component M.graph Y D → Disjoint X Y →
    M.order (X ∪ Y) + M.order X = M.order (X ∪ D) + M.order (X ∪ (Y \ D))

lemma Ordinary.exchange (hm : M.Ordinary) (hxy : Disjoint X Y)
    (hd : Component M.graph (X ∪ Y)ᶜ D) :
    M.order (X ∪ D) + M.order (Y ∪ D) = M.order X + M.order Y := by
  have hxd : Disjoint X (X ∪ Y)ᶜ := disjoint_compl_right.mono_left Finset.subset_union_left
  have h := hm.increments _ _ _ hd hxd
  rw [exterior_identity hxy, remainder_identity hxy hd, M.compl, M.compl] at h
  omega

lemma Ordinary.one_side (hm : M.Ordinary) (hxy : Disjoint X Y)
    (hd : Component M.graph (X ∪ Y)ᶜ D) :
    M.order (X ∪ D) ≤ M.order X ∨ M.order (Y ∪ D) ≤ M.order Y := by
  have h := hm.exchange hxy hd
  omega

lemma remaining_connected (hxy : Disjoint X Y) (hy : (M.graph.induce (Y : Set α)).Connected)
    (hd : Component M.graph (X ∪ Y)ᶜ D)
    (he : ∀ E, Component M.graph (X ∪ Y)ᶜ E → E ≠ D → M.Touch E Y) :
    (M.graph.induce ((X ∪ D)ᶜ : Finset α)).Connected := by
  classical
  let T := (X ∪ D)ᶜ
  have hs : Y ⊆ T := by
    intro a ha
    exact Finset.mem_compl.mpr (fun hm => (Finset.mem_union.mp hm).elim
      (fun hx => Finset.disjoint_left.mp hxy hx ha)
      (fun h => Finset.mem_compl.mp (hd.subset h) (Finset.mem_union_right _ ha)))
  obtain ⟨y, hym⟩ : Y.Nonempty := (induce_connected_iff_walks.mp hy).1
  let C := componentFrom M.graph T y
  have hc : Component M.graph T C := componentFrom_spec M.graph (hs hym)
  have hyc : Y ⊆ C := hc.contains hs hy hym (mem_componentFrom M.graph (hs hym))
  have htc : T ⊆ C := by
    intro a ha
    by_cases hay : a ∈ Y
    · exact hyc hay
    have han := Finset.mem_compl.mp ha
    have ham : a ∈ (X ∪ Y)ᶜ := Finset.mem_compl.mpr (fun h =>
      han (Finset.mem_union_left _ ((Finset.mem_union.mp h).resolve_right hay)))
    let E := componentFrom M.graph (X ∪ Y)ᶜ a
    have hE : Component M.graph (X ∪ Y)ᶜ E := componentFrom_spec M.graph ham
    have hae : a ∈ E := mem_componentFrom M.graph ham
    have hne : E ≠ D := fun heq => han (Finset.mem_union_right _ (heq ▸ hae))
    have hsub : E ⊆ T := by
      intro b hb
      exact Finset.mem_compl.mpr (fun h => (Finset.mem_union.mp h).elim
        (fun hx => Finset.mem_compl.mp (hE.subset hb) (Finset.mem_union_left _ hx))
        (fun hbd => hne (hE.unique hd hb hbd)))
    obtain ⟨e, hem, b, hby, heb⟩ := he E hE hne
    exact hc.contains hsub hE.connected hem (hc.closed _ (hyc hby) _ (hsub hem) heb.symm) hae
  change (M.graph.induce (T : Set α)).Connected
  rw [← Finset.Subset.antisymm hc.subset htc]
  exact hc.connected

lemma Coherent.mixed_le (hm : M.Coherent) (hxy : Disjoint X Y)
    (hd : Component M.graph (X ∪ Y)ᶜ D) :
    M.order X + M.order D + M.order (X ∪ D) ≤ M.order X + M.order Y + M.order (X ∪ Y) := by
  have h := M.order_union_le Y ((X ∪ Y)ᶜ \ D)
  have heq : Y ∪ ((X ∪ Y)ᶜ \ D) = (X ∪ D)ᶜ := by
    rw [Finset.union_comm X Y] at hd ⊢
    exact remainder_identity hxy.symm hd
  rw [heq, M.compl] at h
  have hl := hm.remove hd
  rw [M.compl] at hl
  omega

end Planar.Tree.Medial
end

-- Planar.TreeJoin
section
/-!
# Joining adjacent direct masks

A maximal counterexample has no exterior component that touches only
one side, since such a component could be filled into that side.
Every direct exterior component touching both sides could be moved
into one of them by the fork rule. Thus the exterior is connected,
and a final application of the fork rule rules out the counterexample.
-/

open SimpleGraph

namespace Planar.Tree.Medial.Names

variable {V α N : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {X Y D : Finset α} {R : I.Representatives} {W : Finset V}
    {A : M.Names R K W N} {S : Finset N}

/-- The fixed hypotheses inside a progress query. -/
structure Context (A : M.Names R K W N) (S : Finset N) : Prop where
  ordinary : M.Ordinary
  large : 2040 ≤ K
  balanced : R.Balanced M.order (pinLimit K) W
  closed : A.Closed S
  consistent : ¬A.Conflict S

lemma Context.coherent (h : A.Context S) : M.Coherent := h.ordinary.toCoherent

lemma Context.ready (h : A.Context S) : A.Ready S := h.closed.ready h.coherent

lemma Closed.join_triangle (h : A.Closed S) (hx : A.Direct S X) (hy : A.Direct S Y)
    (ht : M.Triangle K X Y) : A.Direct S (X ∪ Y) := by
  have hd : M.Disk (X ∪ Y) := ⟨ht.xy.connected ht.left ht.right, ht.outside⟩
  obtain ⟨n, hl, hu⟩ := A.name _ ht.low (.inl hd)
  exact ⟨ht.low, n, h.triangle n _ _ hx hy ht hl, hu⟩

/-- The non-geometric hypotheses needed for joining. -/
structure Pair (A : M.Names R K W N) (S : Finset N) (X Y : Finset α) : Prop where
  left : A.Direct S X
  right : A.Direct S Y
  disjoint : Disjoint X Y
  touch : M.Touch X Y
  connX : (M.graph.induce (X : Set α)).Connected
  connY : (M.graph.induce (Y : Set α)).Connected
  low : M.Low K (X ∪ Y)
  mixed : M.order X + M.order Y + M.order (X ∪ Y) ≤ 2 * K + 1

lemma Pair.swap (hp : A.Pair S X Y) : A.Pair S Y X := by
  refine ⟨hp.right, hp.left, hp.disjoint.symm, hp.touch.symm, hp.connY, hp.connX, ?_, ?_⟩
  · rw [Finset.union_comm]; exact hp.low
  · rw [Finset.union_comm, Nat.add_comm (M.order Y)]; exact hp.mixed

lemma Pair.connected (hp : A.Pair S X Y) :
    (M.graph.induce (↑(X ∪ Y) : Set α)).Connected :=
  hp.touch.connected hp.connX hp.connY

namespace Pair

structure Counter (A : M.Names R K W N) (S : Finset N) (X Y : Finset α) : Prop where
  pair : A.Pair S X Y
  bad : ¬A.Direct S (X ∪ Y)
  maximal : ∀ X' Y', A.Pair S X' Y' → ¬X ∪ Y ⊂ X' ∪ Y'

lemma counter (hp : A.Pair S X Y) (hn : ¬A.Direct S (X ∪ Y)) :
    ∃ B C, Counter A S B C := by
  classical
  let F := (Finset.univ : Finset (Finset α × Finset α)).filter fun p =>
    A.Pair S p.1 p.2 ∧ ¬A.Direct S (p.1 ∪ p.2)
  have he : F.Nonempty := ⟨(X, Y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hn⟩⟩
  obtain ⟨⟨B, C⟩, hbc, hmax⟩ := Finset.exists_max_image F (fun p => (p.1 ∪ p.2).card) he
  obtain ⟨_, hpair, hbad⟩ := Finset.mem_filter.mp hbc
  refine ⟨B, C, hpair, hbad, ?_⟩
  intro X' Y' hp' hsub
  have hn' : ¬A.Direct S (X' ∪ Y') := fun h => hbad (h.subset hsub.1 hpair.low)
  exact (not_lt.mpr (hmax (X', Y')
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp', hn'⟩))) (Finset.card_lt_card hsub)

namespace Counter

lemma swap (h : Counter A S X Y) : Counter A S Y X := by
  refine ⟨h.pair.swap, ?_, ?_⟩
  · rw [Finset.union_comm]; exact h.bad
  · rw [Finset.union_comm Y X]; exact h.maximal

lemma cannot_extend (h : Counter A S X Y) (hm : M.Coherent)
    (hd : Component M.graph (X ∪ Y)ᶜ D)
    (ht : M.Touch D X) (hdir : A.Direct S (X ∪ D)) (ho : M.order (X ∪ D) ≤ M.order X) :
    False := by
  have hp := h.pair
  have hey : Disjoint D Y := (exterior_disjoint hd).mono_right Finset.subset_union_right
  have hle := hm.exterior_le hd
  have heq : X ∪ D ∪ Y = X ∪ Y ∪ D := Finset.union_right_comm _ _ _
  apply h.maximal (X ∪ D) Y
  · refine ⟨hdir, hp.right, Finset.disjoint_union_left.mpr ⟨hp.disjoint, hey⟩,
      hp.touch.mono Finset.subset_union_left (Finset.Subset.refl _),
      ht.symm.connected hp.connX hd.connected, hp.connY, ?_, ?_⟩
    · rw [heq]
      exact hle.trans hp.low
    · rw [heq]
      have hmix := hp.mixed
      omega
  · rw [heq]
    exact exterior_strict hd

lemma touches_right (h : Counter A S X Y) (ctx : A.Context S)
    (hd : Component M.graph (X ∪ Y)ᶜ D) : M.Touch D Y := by
  by_contra ht
  have he := exterior_of_no_touch hd ht
  have hp := h.pair
  have hm := ctx.coherent
  have htouch := hm.touch (induce_connected_iff_walks.mp hp.connX).1 he
  by_cases hu : A.Direct S D
  · apply h.cannot_extend hm hd htouch _ (hm.exterior_le he)
    apply ctx.closed.fill hm ctx.large ctx.balanced ctx.consistent hp.connX hp.left
      Finset.subset_union_left
    intro E hE
    by_cases hne : E = D
    · subst E; exact .inl ⟨Finset.subset_union_right, hu⟩
    · exact .inr (Finset.disjoint_union_right.mpr
        ⟨exterior_disjoint hE, hE.disjoint_of_ne he hne⟩)
  · have hdir := ctx.closed.fill_except hm hp.connX hp.left (.inr he) (fun _ =>
      ctx.ready.other_direct hm ctx.large ctx.balanced hp.connX hp.left.1 he hu)
    exact h.bad (hdir.subset hd.exterior_subset hp.low)

lemma touches_left (h : Counter A S X Y) (ctx : A.Context S)
    (hd : Component M.graph (X ∪ Y)ᶜ D) : M.Touch D X := by
  rw [Finset.union_comm] at hd
  exact h.swap.touches_right ctx hd

lemma exposed (h : Counter A S X Y) (ctx : A.Context S)
    (hd : Component M.graph (X ∪ Y)ᶜ D)
    (ho : M.order (X ∪ D) ≤ M.order X) : M.Triangle K X D := by
  have hp := h.pair
  have hdis := (exterior_disjoint hd).symm
  have hsub : Y ⊆ (X ∪ D)ᶜ := by
    intro y hy
    exact Finset.mem_compl.mpr (fun hm => (Finset.mem_union.mp hm).elim
      (fun hx => Finset.disjoint_left.mp hp.disjoint hx hy)
      (fun hd' => Finset.disjoint_left.mp hdis (Finset.mem_union_right _ hy) hd'))
  exact ⟨hdis.mono_left Finset.subset_union_left, hp.connX, hd.connected,
    remaining_connected hp.disjoint hp.connY hd
      (fun _ he _ => h.touches_right ctx he),
    (h.touches_left ctx hd).symm, hp.touch.mono (Finset.Subset.refl _) hsub,
    (h.touches_right ctx hd).mono (Finset.Subset.refl _) hsub, ho.trans hp.left.1,
    (ctx.coherent.mixed_le hp.disjoint hd).trans hp.mixed⟩

lemma not_direct (h : Counter A S X Y) (ctx : A.Context S)
    (hd : Component M.graph (X ∪ Y)ᶜ D) : ¬A.Direct S D := by
  intro hu
  rcases ctx.ordinary.one_side h.pair.disjoint hd with ho | ho
  · exact h.cannot_extend ctx.coherent hd (h.touches_left ctx hd)
      (ctx.closed.join_triangle h.pair.left hu (h.exposed ctx hd ho)) ho
  · rw [Finset.union_comm] at hd
    exact h.swap.cannot_extend ctx.coherent hd (h.swap.touches_left ctx hd)
      (ctx.closed.join_triangle h.pair.right hu (h.swap.exposed ctx hd ho)) ho

lemma proper (h : Counter A S X Y) (ctx : A.Context S) :
    (X ∪ Y)ᶜ.Nonempty := by
  by_contra hn
  have heq : Xᶜ = Y := by
    ext a
    constructor
    · intro hx
      by_contra hy
      exact hn ⟨a, Finset.mem_compl.mpr (fun hm =>
        hy ((Finset.mem_union.mp hm).resolve_left (Finset.mem_compl.mp hx)))⟩
    · intro hy
      exact Finset.mem_compl.mpr (fun hx => Finset.disjoint_left.mp h.pair.disjoint hx hy)
  apply ctx.ready.consistent ctx.consistent X h.pair.left
  rw [heq]
  exact h.pair.right

lemma exterior (h : Counter A S X Y) (ctx : A.Context S) :
    Component M.graph (X ∪ Y)ᶜ (X ∪ Y)ᶜ := by
  classical
  obtain ⟨x, hx⟩ := h.proper ctx
  let D := componentFrom M.graph (X ∪ Y)ᶜ x
  have hd : Component M.graph (X ∪ Y)ᶜ D := componentFrom_spec M.graph hx
  have heq : D = (X ∪ Y)ᶜ := by
    apply Finset.Subset.antisymm hd.subset
    intro y hy
    have he := componentFrom_spec M.graph hy
    have hy' := mem_componentFrom M.graph hy
    by_cases hn : componentFrom M.graph (X ∪ Y)ᶜ y = D
    · exact hn ▸ hy'
    exact False.elim (h.not_direct ctx he (ctx.ready.other_direct ctx.coherent ctx.large
      ctx.balanced h.pair.connected h.pair.low hd (h.not_direct ctx hd) he hn))
  rwa [heq] at hd

lemma impossible (h : Counter A S X Y) (ctx : A.Context S) : False := by
  have hp := h.pair
  have he := h.exterior ctx
  exact h.bad (ctx.closed.join_triangle hp.left hp.right
    ⟨hp.disjoint, hp.connX, hp.connY, he.connected, hp.touch,
      (h.touches_left ctx he).symm, (h.touches_right ctx he).symm, hp.low, hp.mixed⟩)

end Counter

theorem join (hp : A.Pair S X Y) (ctx : A.Context S) : A.Direct S (X ∪ Y) := by
  by_contra hn
  obtain ⟨B, C, h⟩ := hp.counter hn
  exact h.impossible ctx

end Pair

end Planar.Tree.Medial.Names
end

-- Planar.SweepFork
section
/-!
# Ordinary fork prices

The fork consists of the former old set, the moving set and the
remaining future. Summing their boundary counts counts every paid
ordinary edge exactly twice.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {X Y S O D A B C W U V E H P Q L N : Finset α}

theorem edgeFee_fork (h : X ⊆ Y) (e : α × α) :
    2 * edgeFee X Y e =
      edgeFee X X e + edgeFee (Y \ X) (Y \ X) e + edgeFee Y Y e := by
  have h₁ : e.1 ∈ X → e.1 ∈ Y := fun he => h he
  have h₂ : e.2 ∈ X → e.2 ∈ Y := fun he => h he
  by_cases hx : e.1 ∈ X <;> by_cases hy : e.2 ∈ X <;>
    by_cases hz : e.1 ∈ Y <;> by_cases hw : e.2 ∈ Y <;>
    simp_all [edgeFee,fee,Pays,split_pair,bit]

theorem ordinary_fork (es : Edges α) (h : X ⊆ Y) :
    2 * cost (ordinary es 1) X Y =
      cutSize es X + cutSize es (Y \ X) + cutSize es Y := by
  induction es with
  | nil => simp [ordinary,cost_nil]
  | cons e es ih =>
    have hh := edgeFee_fork h e
    have hc : cost (ordinary (e :: es) 1) X Y = edgeFee X Y e + cost (ordinary es 1) X Y := by
      simp [ordinary,cost_cons,edgeFee]
    rw [hc,cutSize_cons,cutSize_cons,cutSize_cons]
    omega

theorem ordinary_fork_add (es : Edges α) (hd : Disjoint X Y) :
    2 * cost (ordinary es 1) X (X ∪ Y) =
      cutSize es X + cutSize es Y + cutSize es (X ∪ Y) := by
  rw [ordinary_fork es subset_union_left,union_sdiff_left,sdiff_eq_self_of_disjoint hd.symm]

theorem ordinary_fork_union (es : Edges α) (hd : Disjoint X Y) :
    cost (ordinary es 1) X (X ∪ Y) =
      cutSize es X + cutSize es Y - crossSize es X Y := by
  have h := ordinary_fork_add es hd
  have h' := cutSize_union es hd
  omega

theorem ordinary_fork_bound {Λ : ℤ} {K : ℕ} (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3)
    (hd : Disjoint X Y) (hx : cutSize es X ≤ 2 * Λ) (hy : cutSize es Y ≤ Λ)
    (hu : cutSize es (X ∪ Y) ≤ 2 * Λ) :
    cost (ordinary es 1) X (X ∪ Y) ≤ 2 * (K : ℤ) + 1 := by
  have h := ordinary_fork_add es hd
  omega

end Planar.Sweep
end

-- Planar.SweepRim
section
/-!
# Ordinary edges from oriented star rims

A dart has a site and a vertex. The successor rotation moves within
one vertex, and every successor-invariant property is constant around
a vertex. The ordinary edge list includes one edge for every dart.
Thus parallel ordinary edges and repeated face supports are retained.
-/

namespace Planar.Sweep

open Finset Demand

structure Rims (α D V : Type*) where
  rotate : Equiv.Perm D
  site : D → α
  vertex : D → V
  preserves : ∀ d, vertex (rotate d) = vertex d
  cyclic : ∀ p : D → Prop, (∀ d, p (rotate d) ↔ p d) →
    ∀ a b, vertex a = vertex b → (p a ↔ p b)

namespace Rims

variable {α D V : Type*} (r : Rims α D V)

def edge (d : D) : α × α := (r.site d,r.site (r.rotate d))

variable [Fintype D] [DecidableEq α] [DecidableEq V]

def darts (v : V) := univ.filter (fun d => r.vertex d = v)

def star (v : V) := (r.darts v).image r.site

noncomputable def edges : Edges α := univ.toList.map r.edge

omit [DecidableEq α] in
theorem mem_darts {v : V} {d : D} : d ∈ r.darts v ↔ r.vertex d = v := by
  simp [darts]

theorem mem_star {v : V} {a : α} : a ∈ r.star v ↔ ∃ d, r.vertex d = v ∧ r.site d = a := by
  simp [star,mem_darts]

theorem here (d : D) : r.site d ∈ r.star (r.vertex d) :=
  r.mem_star.mpr ⟨d,rfl,rfl⟩

theorem next_here (d : D) : r.site (r.rotate d) ∈ r.star (r.vertex d) :=
  r.mem_star.mpr ⟨r.rotate d,r.preserves d,rfl⟩

omit [DecidableEq α] [DecidableEq V] in
theorem edge_mem (d : D) : r.edge d ∈ r.edges :=
  List.mem_map.mpr ⟨d,mem_toList.mpr (mem_univ d),rfl⟩

theorem edge_inside {d : D} {v : V} (h : d ∈ r.darts v) :
    {(r.edge d).1,(r.edge d).2} ⊆ r.star v := by
  rw [← r.mem_darts.mp h]
  exact insert_subset (r.here d) (singleton_subset_iff.mpr (r.next_here d))

theorem split_witness {v : V} {X : Finset α} (hs : Split (r.star v) X) :
    ∃ d ∈ r.darts v, Split {(r.edge d).1,(r.edge d).2} X := by
  obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := hs
  obtain ⟨i,hi,rfl⟩ := r.mem_star.mp ha
  obtain ⟨j,hj,rfl⟩ := r.mem_star.mp hb
  by_contra hn
  let p := fun d => r.vertex d = v ∧ r.site d ∈ X
  have hp : ∀ d, p (r.rotate d) ↔ p d := by
    intro d
    unfold p
    rw [r.preserves]
    apply and_congr_right
    intro h
    by_contra he
    exact hn ⟨d,r.mem_darts.mpr h,(split_pair ..).mpr (fun hh => he hh.symm)⟩
  exact hb' ((r.cyclic p hp i j (hi.trans hj.symm)).mp ⟨hi,ha'⟩).2

theorem star_spans (v : V) : Spans r.edges (r.star v) := by
  apply Spans.of_split_test
  intro X hx
  obtain ⟨d,hd,hs⟩ := r.split_witness hx
  exact ⟨r.edge d,r.edge_mem d,r.edge_inside hd,hs⟩

omit [DecidableEq V] in
theorem ordinary_sum (X Y : Finset α) :
    cost (ordinary r.edges 1) X Y = ∑ d, edgeFee X Y (r.edge d) := by
  simp [cost,ordinary,edges,Function.comp_def,edgeFee]

omit [DecidableEq V] in
theorem cut_sum (X : Finset α) :
    cutSize r.edges X = ∑ d, edgeFee X X (r.edge d) :=
  r.ordinary_sum X X

variable [Fintype V]

noncomputable def stars : List (Finset α) := univ.toList.map r.star

theorem stars_length : r.stars.length = Fintype.card V := by
  simp [stars]

theorem stars_spanned : ∀ F ∈ r.stars, Spans r.edges F := by
  intro F hF
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hF
  exact r.star_spans v

theorem face_sum (X Y : Finset α) :
    cost (faces r.stars) X Y = ∑ v, fee (r.star v) X Y := by
  simp [cost,faces,stars,Function.comp_def]

theorem charges_spanned (t : ℕ) :
    ∀ d ∈ weighted r.edges r.stars t, Spans r.edges d.1 :=
  weighted_spans r.stars_spanned t

end Rims

end Planar.Sweep
end

-- Planar.SweepRimCount
section
/-!
# Two transitions around a mixed star

On every successor-invariant family of darts, the two endpoint counts
agree. Its number of mixed ordinary edges is therefore even. On a
mixed rim this number is positive and hence at least two.
-/

namespace Planar.Sweep.Rims

open Finset Demand

variable {α D V : Type*} [DecidableEq α] (r : Rims α D V)
  {X Y : Finset α} {s : Finset D}

theorem even_edge (e : α × α) (X : Finset α) :
    edgeFee X X e + bit (e.1 ∈ X) + bit (e.2 ∈ X) =
      2 * bit (e.1 ∈ X ∨ e.2 ∈ X) := by
  by_cases ha : e.1 ∈ X <;> by_cases hb : e.2 ∈ X <;>
    simp [ha,hb,edgeFee,split_pair,bit]

theorem even_sum (hs : ∀ d, d ∈ s ↔ r.rotate d ∈ s) (X : Finset α) :
    ∃ n : ℤ, ∑ d ∈ s, edgeFee X X (r.edge d) = 2 * n := by
  have he : ∑ d ∈ s, bit ((r.edge d).2 ∈ X) = ∑ d ∈ s, bit ((r.edge d).1 ∈ X) :=
    sum_equiv r.rotate hs (fun _ _ => rfl)
  have hh := sum_congr (s₁ := s) rfl (fun d _ => even_edge (r.edge d) X)
  rw [sum_add_distrib,sum_add_distrib,he,← mul_sum] at hh
  refine ⟨(∑ d ∈ s, bit ((r.edge d).1 ∈ X ∨ (r.edge d).2 ∈ X)) -
    (∑ d ∈ s, bit ((r.edge d).1 ∈ X)),?_⟩
  omega

variable [Fintype D]

theorem even_cut (X : Finset α) : ∃ n : ℤ, cutSize r.edges X = 2 * n := by
  rw [r.cut_sum]
  exact r.even_sum (fun _ => by simp) X

variable [DecidableEq V]

theorem two_edges {v : V} (hs : Split (r.star v) X) :
    2 ≤ ∑ d ∈ r.darts v, edgeFee X X (r.edge d) := by
  obtain ⟨d,hd,hpaid⟩ := r.split_witness hs
  obtain ⟨n,hn⟩ := r.even_sum (s := r.darts v)
    (fun d => by rw [r.mem_darts,r.mem_darts,r.preserves]) X
  have h₁ : edgeFee X X (r.edge d) = 1 := by
    simp [edgeFee,bit,hpaid]
  have h₂ : edgeFee X X (r.edge d) ≤ ∑ i ∈ r.darts v, edgeFee X X (r.edge i) :=
    single_le_sum (f := fun i => edgeFee X X (r.edge i))
      (fun i _ => (edgeFee_digit X X (r.edge i)).1) hd
  omega

theorem rim_fee (v : V) (X Y : Finset α) :
    2 * fee (r.star v) X Y ≤ ∑ d ∈ r.darts v, edgeFee X Y (r.edge d) := by
  by_cases hp : Pays (r.star v) X Y
  · simp [fee,bit,hp]
    rcases hp with hs | hs
    · exact (r.two_edges hs).trans (sum_le_sum (fun _ _ => fee_left ..))
    · exact (r.two_edges hs).trans (sum_le_sum (fun _ _ => fee_right ..))
  · simp [fee,bit,hp]
    exact sum_nonneg (fun d _ => (edgeFee_digit X Y (r.edge d)).1)

variable [Fintype V]

theorem rim_bound : RimBound r.edges r.stars := by
  intro X Y _
  rw [r.face_sum,r.ordinary_sum,mul_sum]
  apply (sum_le_sum (s := univ) (fun v _ => r.rim_fee v X Y)).trans
  exact (sum_fiberwise univ r.vertex (fun d => edgeFee X Y (r.edge d))).le

theorem low {u : ℤ} {t : ℕ} (ht : u < (t : ℤ)) :
    OrderRule r.edges (weighted r.edges r.stars t) (threshold t u) u :=
  weighted_low r.rim_bound ht

theorem affordable (p : Finset α → Prop) (K : ℕ) (hxy : X ⊆ Y) :
    (refined (weighted r.edges r.stars (weight K (Fintype.card V))) r.edges p).step X Y <
        cap (threshold (weight K (Fintype.card V)) ((K : ℤ) + 1)) ↔
      cost (faces r.stars) X Y ≤ (K : ℤ) ∧ cost (ordinary r.edges 1) X Y ≤ 2 * ((K : ℤ) + 1) := by
  rw [← r.stars_length]
  exact refined_affordable p r.rim_bound K hxy

end Planar.Sweep.Rims
end

-- Planar.Trace
section
/-!
# From a topological drawing to compact connected pieces

Cut each injective edge path at two interior parameters. A vertex piece
contains the incident end segments. The remaining middle pieces represent
the edges. Overlaps of pieces are now exactly vertex-edge incidences.
No polygonal approximation, differentiability or local tameness is assumed.
-/

namespace Planar.Drawing
open OMA.S_b2_tcs_0771 Set

abbrev Point := ℝ × ℝ

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A representation of the once-subdivided graph by intersections. -/
structure Pieces (G : SimpleGraph (Fin n)) {α : Type*} (P : Set α → Prop) where
  hub : Fin n → Set α
  bar : Edge G → Set α
  hub_ok : ∀ a, P (hub a)
  bar_ok : ∀ e, P (bar e)
  hub_sep : ∀ a b, a ≠ b → Disjoint (hub a) (hub b)
  bar_sep : ∀ e f, e ≠ f → Disjoint (bar e) (bar f)
  incident : ∀ a e, (hub a ∩ bar e).Nonempty ↔ a = e.val.1 ∨ a = e.val.2

def Continuum (S : Set Point) := IsCompact S ∧ IsConnected S

/-- All fields come directly from the planarity promise. -/
structure Trace (G : SimpleGraph (Fin n)) where
  p : Fin n → Point
  inj : Function.Injective p
  path : (e : Edge G) → Path (p e.val.1) (p e.val.2)
  simple : ∀ e, Function.Injective (path e)
  clear : ∀ e (s : unitInterval), s ≠ 0 → s ≠ 1 → path e s ∉ range p
  meet : ∀ e f, e ≠ f → ∀ s t : unitInterval,
    path e s = path f t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)
  lo : unitInterval
  hi : unitInterval
  h₀ : 0 < lo
  h₁ : lo < hi
  h₂ : hi < 1

namespace Trace

theorem exists_trace (hp : IsPlanar G) : Nonempty (Trace G) := by
  obtain ⟨p,hp,γ,hi,hc,hm⟩ := hp
  obtain ⟨lo,hl,hr⟩ := exists_between (show (0 : unitInterval) < 1 from zero_lt_one)
  obtain ⟨hi',hlt,hgt⟩ := exists_between hr
  exact ⟨⟨p,hp,γ,hi,hc,hm,lo,hi',hl,hlt,hgt⟩⟩

variable (T : Trace G)

def segment (e : Edge G) (a b : unitInterval) : Set Point :=
  T.path e '' Icc a b

def bar (e : Edge G) : Set Point := T.segment e T.lo T.hi

def leg (a : Fin n) : Option (Edge G) → Set Point
  | none => {T.p a}
  | some e =>
    if a = e.val.1 then T.segment e 0 T.lo
    else if a = e.val.2 then T.segment e T.hi 1
    else {T.p a}

def hub (a : Fin n) : Set Point := ⋃ i, T.leg a i

theorem segment_ok (e : Edge G) {a b : unitInterval} (h : a ≤ b) :
    Continuum (T.segment e a b) :=
  ⟨isCompact_Icc.image (T.path e).continuous,
    (isConnected_Icc h).image _ (T.path e).continuous.continuousOn⟩

theorem leg_left (e : Edge G) : T.leg e.val.1 (some e) = T.segment e 0 T.lo := by
  simp [leg]

theorem leg_right (e : Edge G) : T.leg e.val.2 (some e) = T.segment e T.hi 1 := by
  simp [leg, e.property.1.ne.symm]

theorem center_leg (a : Fin n) (i : Option (Edge G)) : T.p a ∈ T.leg a i := by
  cases i with
  | none => exact mem_singleton _
  | some e =>
    by_cases h : a = e.val.1
    · rw [h, leg_left]
      exact ⟨0,⟨le_rfl,T.h₀.le⟩,(T.path e).source⟩
    by_cases h' : a = e.val.2
    · rw [h', leg_right]
      exact ⟨1,⟨T.h₂.le,le_rfl⟩,(T.path e).target⟩
    simp [leg,h,h']

theorem leg_ok (a : Fin n) (i : Option (Edge G)) : Continuum (T.leg a i) := by
  cases i with
  | none => exact ⟨isCompact_singleton, isConnected_singleton⟩
  | some e =>
    simp only [leg]
    split_ifs
    · exact T.segment_ok e T.h₀.le
    · exact T.segment_ok e T.h₂.le
    · exact ⟨isCompact_singleton, isConnected_singleton⟩

theorem center_hub (a : Fin n) : T.p a ∈ T.hub a :=
  mem_iUnion.mpr ⟨none,T.center_leg a none⟩

theorem hub_ok (a : Fin n) : Continuum (T.hub a) :=
  ⟨isCompact_iUnion (fun i => (T.leg_ok a i).1), ⟨T.p a,T.center_hub a⟩,
    isPreconnected_iUnion ⟨T.p a,mem_iInter.mpr (T.center_leg a)⟩
      (fun i => (T.leg_ok a i).2.isPreconnected)⟩

def EndAt (a : Fin n) (e : Edge G) (s : unitInterval) : Prop :=
  (a = e.val.1 ∧ s ≤ T.lo) ∨ (a = e.val.2 ∧ T.hi ≤ s)

theorem endAt_unique {a b : Fin n} {e : Edge G} {s : unitInterval}
    (h : T.EndAt a e s) (h' : T.EndAt b e s) : a = b := by
  rcases h with ⟨ha,hl⟩ | ⟨ha,hr⟩ <;> rcases h' with ⟨hb,hl'⟩ | ⟨hb,hr'⟩
  · exact ha.trans hb.symm
  · exact (T.h₁.not_ge (hr'.trans hl)).elim
  · exact (T.h₁.not_ge (hr.trans hl')).elim
  · exact ha.trans hb.symm

theorem hub_cases {a : Fin n} {x : Point} (hx : x ∈ T.hub a) :
    x = T.p a ∨ ∃ e s, s ≠ 0 ∧ s ≠ 1 ∧ T.EndAt a e s ∧ T.path e s = x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  cases i with
  | none => exact Or.inl hi
  | some e =>
    by_cases h : a = e.val.1
    · rw [h, leg_left] at hi
      obtain ⟨s,hs,rfl⟩ := hi
      by_cases h₀ : s = 0
      · exact Or.inl (by rw [h,h₀,(T.path e).source])
      have h₁ : s < 1 := hs.2.trans_lt (T.h₁.trans T.h₂)
      exact Or.inr ⟨e,s,h₀,h₁.ne,Or.inl ⟨h,hs.2⟩,rfl⟩
    by_cases h' : a = e.val.2
    · rw [h', leg_right] at hi
      obtain ⟨s,hs,rfl⟩ := hi
      by_cases h₁ : s = 1
      · exact Or.inl (by rw [h',h₁,(T.path e).target])
      have h₀ : 0 < s := (T.h₀.trans T.h₁).trans_le hs.1
      exact Or.inr ⟨e,s,h₀.ne',h₁,Or.inr ⟨h',hs.1⟩,rfl⟩
    simp [leg,h,h'] at hi
    exact Or.inl hi

theorem unique_edge {e f : Edge G} {s t : unitInterval}
    (h₀ : s ≠ 0) (h₁ : s ≠ 1) (he : T.path e s = T.path f t) : e = f := by
  by_contra hn
  exact (T.meet e f hn s t he).1.elim h₀ h₁

theorem hub_sep (a b : Fin n) (h : a ≠ b) : Disjoint (T.hub a) (T.hub b) := by
  refine disjoint_left.mpr fun x ha hb => ?_
  rcases T.hub_cases ha with ha' | ⟨e,s,h₀,h₁,hes,he⟩ <;>
    rcases T.hub_cases hb with hb' | ⟨f,t,h₂,h₃,hft,hf⟩
  · exact h (T.inj (ha'.symm.trans hb'))
  · exact T.clear f t h₂ h₃ ⟨a,(hf.trans ha').symm⟩
  · exact T.clear e s h₀ h₁ ⟨b,(he.trans hb').symm⟩
  · have eq := he.trans hf.symm
    obtain rfl := T.unique_edge h₀ h₁ eq
    obtain rfl := T.simple _ eq
    exact h (T.endAt_unique hes hft)

theorem bar_sep (e f : Edge G) (h : e ≠ f) : Disjoint (T.bar e) (T.bar f) := by
  refine disjoint_left.mpr fun x ha hb => ?_
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,_,hf⟩ := hb
  exact h (T.unique_edge (T.h₀.trans_le hs.1).ne' (hs.2.trans_lt T.h₂).ne
    (he.trans hf.symm))

theorem incident (a : Fin n) (e : Edge G) :
    (T.hub a ∩ T.bar e).Nonempty ↔ a = e.val.1 ∨ a = e.val.2 := by
  constructor
  · rintro ⟨x,ha,⟨t,ht,he⟩⟩
    rcases T.hub_cases ha with ha' | ⟨f,s,h₀,h₁,hes,hf⟩
    · exact (T.clear e t (T.h₀.trans_le ht.1).ne' (ht.2.trans_lt T.h₂).ne
        ⟨a,(he.trans ha').symm⟩).elim
    · obtain rfl := T.unique_edge h₀ h₁ (hf.trans he.symm)
      exact hes.imp And.left And.left
  · rintro (rfl | rfl)
    · refine ⟨T.path e T.lo, mem_iUnion.mpr ⟨some e,?_⟩, T.lo,⟨le_rfl,T.h₁.le⟩,rfl⟩
      rw [leg_left]
      exact ⟨T.lo,⟨T.h₀.le,le_rfl⟩,rfl⟩
    · refine ⟨T.path e T.hi, mem_iUnion.mpr ⟨some e,?_⟩, T.hi,⟨T.h₁.le,le_rfl⟩,rfl⟩
      rw [leg_right]
      exact ⟨T.hi,⟨le_rfl,T.h₂.le⟩,rfl⟩

def pieces : Pieces G Continuum where
  hub := T.hub
  bar := T.bar
  hub_ok := T.hub_ok
  bar_ok := fun e => T.segment_ok e T.h₁.le
  hub_sep := T.hub_sep
  bar_sep := T.bar_sep
  incident := T.incident

end Trace

theorem pieces_of_planar (hp : IsPlanar G) : Nonempty (Pieces G Continuum) := by
  obtain ⟨T⟩ := Trace.exists_trace hp
  exact ⟨T.pieces⟩

end Planar.Drawing
end

-- Planar.Grid
section
/-!
# Compact connected sets on a square grid

Use the open ball of radius h for the maximum metric at each lattice
point of spacing h. At a single point the cells that contain it are the
vertices of a rectangle with sides of at most one lattice step. This
keeps ordinary four-neighbour connectivity even at a diagonal overlap.
-/

namespace Planar.Drawing

open Set

abbrev Node := ℤ × ℤ

def Adj (a b : Node) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

theorem Adj.symm {a b : Node} (h : Adj a b) : Adj b a := by
  unfold Adj at *
  omega

def lattice : SimpleGraph Node where
  Adj := Adj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a => by unfold Adj; omega⟩

/-- Stability is checked only along edges internal to the set. -/
def Stable (S : Set Node) (p : Node → Prop) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Adj a b → (p a ↔ p b)

def Linked (S : Set Node) : Prop :=
  S.Nonempty ∧ ∀ p : Node → Prop, Stable S p → ∀ a ∈ S, ∀ b ∈ S, p a ↔ p b

def Patch (S : Set Node) : Prop := S.Finite ∧ Linked S

def anchor (h : ℝ) (a : Node) : Point := (h * a.1, h * a.2)

def cell (h : ℝ) (a : Node) : Set Point := Metric.ball (anchor h a) h

def pixels (h : ℝ) (S : Set Point) : Set Node := {a | (S ∩ cell h a).Nonempty}

variable {h : ℝ} {a b : Node} {x : Point} {S : Set Point}

theorem cell_open (h : ℝ) (a : Node) : IsOpen (cell h a) := Metric.isOpen_ball

theorem mem_cell :
    x ∈ cell h a ↔ |x.1 - h * a.1| < h ∧ |x.2 - h * a.2| < h := by
  rw [cell, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  rfl

theorem floor_close (hh : 0 < h) (u : ℝ) :
    |u - h * (⌊u / h⌋ : ℝ)| < h := by
  have ha := (le_div_iff₀ hh).mp (Int.floor_le (u / h))
  have hb := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (u / h))
  rw [add_mul, one_mul] at hb
  rw [mul_comm, abs_of_nonneg (sub_nonneg.mpr ha)]
  exact sub_lt_iff_lt_add'.mpr hb

theorem cover (hh : 0 < h) (x : Point) : ∃ a : Node, x ∈ cell h a :=
  ⟨(⌊x.1 / h⌋, ⌊x.2 / h⌋), mem_cell.mpr ⟨floor_close hh _,floor_close hh _⟩⟩

theorem one_step (hh : 0 < h) {u : ℝ} {a b : ℤ}
    (ha : |u - h * a| < h) (hb : |u - h * b| < h) :
    b - 1 ≤ a ∧ a ≤ b + 1 := by
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  have h₁ : (a : ℝ) < (b : ℝ) + 2 := by
    apply lt_of_mul_lt_mul_left _ hh.le
    rw [mul_add,mul_two]
    linarith
  have h₂ : (b : ℝ) < (a : ℝ) + 2 := by
    apply lt_of_mul_lt_mul_left _ hh.le
    rw [mul_add,mul_two]
    linarith
  have : a < b + 2 := by exact_mod_cast h₁
  have : b < a + 2 := by exact_mod_cast h₂
  omega

theorem near_of_cell (hh : 0 < h) (ha : x ∈ cell h a) (hb : x ∈ cell h b) :
    (b.1 - 1 ≤ a.1 ∧ a.1 ≤ b.1 + 1) ∧ (b.2 - 1 ≤ a.2 ∧ a.2 ≤ b.2 + 1) :=
  ⟨one_step hh (mem_cell.mp ha).1 (mem_cell.mp hb).1,
   one_step hh (mem_cell.mp ha).2 (mem_cell.mp hb).2⟩

theorem Stable.eq_adj {U : Set Node} {p : Node → Prop} (hp : Stable U p)
    (ha : a ∈ U) (hb : b ∈ U) (h : a = b ∨ Adj a b) : p a ↔ p b := by
  rcases h with rfl | h
  · exact Iff.rfl
  · exact hp _ ha _ hb h

theorem common_cell (hh : 0 < h) {p : Node → Prop} (hp : Stable (pixels h S) p)
    (hx : x ∈ S) (ha : x ∈ cell h a) (hb : x ∈ cell h b) : p a ↔ p b := by
  obtain ⟨h₁,h₂⟩ := near_of_cell hh ha hb
  have ha' : a ∈ pixels h S := ⟨x,hx,ha⟩
  have hb' : b ∈ pixels h S := ⟨x,hx,hb⟩
  have hc : (a.1,b.2) ∈ pixels h S :=
    ⟨x,hx,mem_cell.mpr ⟨(mem_cell.mp ha).1, (mem_cell.mp hb).2⟩⟩
  have h₃ : a = (a.1,b.2) ∨ Adj a (a.1,b.2) := by
    by_cases hz : a.2 = b.2
    · exact Or.inl (Prod.ext rfl hz)
    exact Or.inr (Or.inl ⟨rfl, show a.2 + 1 = b.2 ∨ b.2 + 1 = a.2 by omega⟩)
  have h₄ : (a.1,b.2) = b ∨ Adj (a.1,b.2) b := by
    by_cases hz : a.1 = b.1
    · exact Or.inl (Prod.ext hz rfl)
    exact Or.inr (Or.inr ⟨rfl, show a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 by omega⟩)
  exact (hp.eq_adj ha' hc h₃).trans (hp.eq_adj hc hb' h₄)

def region (h : ℝ) (p : Node → Prop) : Set Point := ⋃ a, ⋃ _ : p a, cell h a

theorem region_open (h : ℝ) (p : Node → Prop) : IsOpen (region h p) :=
  isOpen_iUnion fun a => isOpen_iUnion fun _ => cell_open h a

theorem mem_region {p : Node → Prop} :
    x ∈ region h p ↔ ∃ a, p a ∧ x ∈ cell h a := by
  simp [region]

theorem region_cover (hh : 0 < h) (p : Node → Prop) :
    S ⊆ region h p ∪ region h (fun a => ¬ p a) := by
  intro x _
  obtain ⟨a,ha⟩ := cover hh x
  by_cases hp : p a
  · exact Or.inl (mem_region.mpr ⟨a,hp,ha⟩)
  · exact Or.inr (mem_region.mpr ⟨a,hp,ha⟩)

theorem propagate (hh : 0 < h) (hs : IsPreconnected S)
    {p : Node → Prop} (hp : Stable (pixels h S) p)
    (ha : a ∈ pixels h S) (hb : b ∈ pixels h S) (hpa : p a) : p b := by
  by_contra hn
  obtain ⟨x,hx,hax⟩ := ha
  obtain ⟨y,hy,hby⟩ := hb
  have h₁ : (S ∩ region h p).Nonempty :=
    ⟨x,hx,mem_region.mpr ⟨a,hpa,hax⟩⟩
  have h₂ : (S ∩ region h (fun c => ¬ p c)).Nonempty :=
    ⟨y,hy,mem_region.mpr ⟨b,hn,hby⟩⟩
  obtain ⟨z,hz,hz₁,hz₂⟩ := hs _ _ (region_open h _) (region_open h _)
    (region_cover hh p) h₁ h₂
  obtain ⟨u,hu,hzu⟩ := mem_region.mp hz₁
  obtain ⟨v,hv,hzv⟩ := mem_region.mp hz₂
  exact hv ((common_cell hh hp hz hzu hzv).mp hu)

theorem linked_pixels (hh : 0 < h) (hs : IsConnected S) : Linked (pixels h S) := by
  obtain ⟨x,hx⟩ := hs.nonempty
  obtain ⟨a,ha⟩ := cover hh x
  exact ⟨⟨a,x,hx,ha⟩,fun _ hp _ hb _ hc =>
    ⟨propagate hh hs.2 hp hb hc,propagate hh hs.2 hp hc hb⟩⟩

theorem finite_pixels (hh : 0 < h) (hs : IsCompact S) : (pixels h S).Finite := by
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover (cell h) (cell_open h)
    (fun x _ => mem_iUnion.mpr (cover hh x))
  let near : Node → Set Node := fun b =>
    Icc (b.1 - 1) (b.1 + 1) ×ˢ Icc (b.2 - 1) (b.2 + 1)
  have hn : (⋃ b ∈ t, near b).Finite :=
    t.finite_toSet.biUnion fun b _ => (finite_Icc _ _).prod (finite_Icc _ _)
  apply hn.subset
  rintro a ⟨x,hx,ha⟩
  obtain ⟨b,hb,hbx⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion₂.mpr ⟨b,hb,near_of_cell hh ha hbx⟩

theorem patch_pixels (hh : 0 < h) (hs : Continuum S) : Patch (pixels h S) :=
  ⟨finite_pixels hh hs.1,linked_pixels hh hs.2⟩

end Planar.Drawing
end

-- Planar.Mesh
section
/-!
# One mesh for all vertex and edge pieces

Only existence is needed here. The mesh spacing is chosen from the
drawing and no estimate on its numerical size is used in an algorithm.
-/

namespace Planar.Drawing
open Set OMA.S_b2_tcs_0771

variable {ι : Type*} {S T : Set Point} {h : ℝ}

/-- Disjoint continua have a positive distance by compactness. -/
theorem apart (hs : Continuum S) (ht : Continuum T) (hd : Disjoint S T) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ y ∈ T, r ≤ dist x y := by
  obtain ⟨z,hz,hmin⟩ := (hs.1.prod ht.1).exists_isMinOn
    (hs.2.nonempty.prod ht.2.nonempty) (continuous_fst.dist continuous_snd).continuousOn
  have hn : z.1 ≠ z.2 :=
    fun he => disjoint_left.mp hd hz.1 (he.symm ▸ hz.2)
  exact ⟨dist z.1 z.2,dist_pos.mpr hn,fun x hx y hy => hmin (a := (x,y)) ⟨hx,hy⟩⟩

theorem finite_lower {β : Type*} (P : β → ℝ → Prop)
    (mono : ∀ i r t, 0 < t → t ≤ r → P i r → P i t)
    (h : ∀ i, ∃ r, 0 < r ∧ P i r) (s : Finset β) :
    ∃ r, 0 < r ∧ ∀ i ∈ s, P i r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨r,hr,h₁⟩ := h i
    obtain ⟨t,ht,h₂⟩ := ih
    have hu := lt_min hr ht
    refine ⟨min r t,hu,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact mono _ _ _ hu (min_le_left _ _) h₁
    · exact mono _ _ _ hu (min_le_right _ _) (h₂ _ hj)

theorem common_spacing [Finite ι] (A : ι → Set Point) (ha : ∀ i, Continuum (A i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, Disjoint (A i) (A j) →
      ∀ x ∈ A i, ∀ y ∈ A j, r ≤ dist x y := by
  classical
  let := Fintype.ofFinite ι
  let P (p : ι × ι) (r : ℝ) :=
    Disjoint (A p.1) (A p.2) → ∀ x ∈ A p.1, ∀ y ∈ A p.2, r ≤ dist x y
  have hm : ∀ p r t, 0 < t → t ≤ r → P p r → P p t :=
    fun _ _ _ _ hle h hd x hx y hy => hle.trans (h hd x hx y hy)
  have he (p : ι × ι) : ∃ r, 0 < r ∧ P p r := by
    by_cases hd : Disjoint (A p.1) (A p.2)
    · obtain ⟨r,hr,h⟩ := apart (ha _) (ha _) hd
      exact ⟨r,hr,fun _ => h⟩
    · exact ⟨1,one_pos,fun h => (hd h).elim⟩
  obtain ⟨r,hr,hh⟩ := finite_lower P hm he Finset.univ
  exact ⟨r,hr,fun i j => hh (i,j) (Finset.mem_univ _)⟩

theorem pixels_touch (hh : 0 < h) (hs : (S ∩ T).Nonempty) :
    (pixels h S ∩ pixels h T).Nonempty := by
  obtain ⟨x,hx,hy⟩ := hs
  obtain ⟨a,ha⟩ := cover hh x
  exact ⟨a,⟨x,hx,ha⟩,⟨x,hy,ha⟩⟩

theorem pixels_separate (hs : ∀ x ∈ S, ∀ y ∈ T, h + h ≤ dist x y) :
    Disjoint (pixels h S) (pixels h T) := by
  refine disjoint_left.mpr ?_
  rintro a ⟨x,hx,hxa⟩ ⟨y,hy,hya⟩
  have hh : dist x (anchor h a) + dist (anchor h a) y < h + h := by
    rw [dist_comm (anchor h a) y]
    exact add_lt_add (Metric.mem_ball.mp hxa) (Metric.mem_ball.mp hya)
  exact hh.not_ge ((hs x hx y hy).trans (dist_triangle _ _ _))

theorem mesh_exists [Finite ι] (A : ι → Set Point) (ha : ∀ i, Continuum (A i)) :
    ∃ h : ℝ, 0 < h ∧ ∀ i j, Disjoint (A i) (A j) →
      Disjoint (pixels h (A i)) (pixels h (A j)) := by
  obtain ⟨r,hr,h⟩ := common_spacing A ha
  refine ⟨r/2, half_pos hr,?_⟩
  intro i j hd
  apply pixels_separate
  rw [add_halves]
  exact h i j hd

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem pieces_to_patches (D : Pieces G Continuum) : Nonempty (Pieces G Patch) := by
  classical
  let A : Fin n ⊕ Edge G → Set Point := Sum.elim D.hub D.bar
  have ha (i : Fin n ⊕ Edge G) : Continuum (A i) := by
    cases i with
    | inl a => exact D.hub_ok a
    | inr e => exact D.bar_ok e
  obtain ⟨h,hh,hd⟩ := mesh_exists A ha
  refine ⟨{
    hub := fun a => pixels h (D.hub a)
    bar := fun e => pixels h (D.bar e)
    hub_ok := fun a => patch_pixels hh (D.hub_ok a)
    bar_ok := fun e => patch_pixels hh (D.bar_ok e)
    hub_sep := fun a b hn => hd (.inl a) (.inl b) (D.hub_sep a b hn)
    bar_sep := fun e f hn => hd (.inr e) (.inr f) (D.bar_sep e f hn)
    incident := ?_ }⟩
  intro a e
  rw [← D.incident a e]
  refine ⟨?_,pixels_touch hh⟩
  rintro ⟨z,hz,hz'⟩
  by_contra hn
  have ds : Disjoint (D.hub a) (D.bar e) :=
    disjoint_left.mpr fun x hx hy => hn ⟨x,hx,hy⟩
  exact disjoint_left.mp (hd (.inl a) (.inr e) ds) hz hz'

theorem patches_of_planar (hp : IsPlanar G) : Nonempty (Pieces G Patch) := by
  obtain ⟨D⟩ := pieces_of_planar hp
  exact pieces_to_patches D

end Planar.Drawing
end

-- Planar.GridModel
section
/-!
# Branch sets in the ordinary square grid

From each middle piece, attach to the lower endpoint everything
reachable before the upper endpoint's hub. Connectivity of the middle
piece forces a grid edge across this new boundary.
-/

namespace Planar.Drawing
open Set OMA.S_b2_tcs_0771

variable {A B C U : Set Node} {x y : Node}

/-- Closure of the points of A in C under moves inside C avoiding B. -/
def fringe (A B C : Set Node) : Set Node :=
  {z | z ∈ C \ B ∧ ∀ p : Node → Prop, Stable (C \ B) p →
    (∀ a ∈ A ∩ C, p a) → p z}

theorem fringe_start (hd : Disjoint A B) (hx : x ∈ A ∩ C) :
    x ∈ fringe A B C :=
  ⟨⟨hx.2,disjoint_left.mp hd hx.1⟩,fun _ _ hp => hp _ hx⟩

theorem fringe_closed (hx : x ∈ fringe A B C) (hy : y ∈ C \ B) (ha : Adj x y) :
    y ∈ fringe A B C :=
  ⟨hy,fun p hp h => (hp x hx.1 y hy ha).mp (hx.2 p hp h)⟩

theorem fringe_exit (hd : Disjoint A B) (hc : Linked C)
    (ha : (A ∩ C).Nonempty) (hb : (B ∩ C).Nonempty) :
    ∃ x ∈ fringe A B C, ∃ y ∈ B, Adj x y := by
  by_contra hn
  have step (x y : Node) (hx : x ∈ fringe A B C) (hy : y ∈ C)
      (h : Adj x y) : y ∈ fringe A B C :=
    fringe_closed hx ⟨hy,fun h' => hn ⟨x,hx,y,h',h⟩⟩ h
  have hs : Stable C (fun x => x ∈ fringe A B C) :=
    fun x hx y hy h => ⟨fun h' => step x y h' hy h, fun h' => step y x h' hx h.symm⟩
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have h := (hc.2 _ hs a ha.2 b hb.2).mp (fringe_start hd ha)
  exact h.1.2 hb.1

theorem Stable.restrict {p : Node → Prop} (hp : Stable U p) (h : A ⊆ U) : Stable A p :=
  fun x hx y hy => hp x (h hx) y (h hy)

/-- If a predicate is stable inside the enlarged branch set then its
value on the hub determines its value on every attached part. -/
theorem fringe_propagate {p : Node → Prop} (ha : Linked A) (hu : A ⊆ U)
    (hf : fringe A B C ⊆ U) (hp : Stable U p)
    (hx : x ∈ A) (hy : y ∈ fringe A B C) : p x ↔ p y := by
  let q (v : Node) := v ∈ fringe A B C → (p x ↔ p v)
  have hq : Stable (C \ B) q := by
    intro a hat b hbt hab
    constructor
    · intro h hb
      have ha' := fringe_closed hb hat hab.symm
      exact (h ha').trans (hp a (hf ha') b (hf hb) hab)
    · intro h ha'
      have hb := fringe_closed ha' hbt hab
      exact (h hb).trans (hp b (hf hb) a (hf ha') hab.symm)
  exact hy.2 q hq (fun a h _ => ha.2 p (hp.restrict hu) x hx a h.1) hy

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Minor model where the host is the infinite square grid and each
branch set is finite. Only edges of the graph need to be represented. -/
structure GridModel (G : SimpleGraph (Fin n)) where
  branch : Fin n → Set Node
  good : ∀ a, Patch (branch a)
  sep : ∀ a b, a ≠ b → Disjoint (branch a) (branch b)
  realize : ∀ a b, G.Adj a b → ∃ x ∈ branch a, ∃ y ∈ branch b, Adj x y

namespace Pieces
variable (D : Pieces G Patch)

def endPart (e : Edge G) : Set Node :=
  fringe (D.hub e.val.1) (D.hub e.val.2) (D.bar e)

def extend (a : Fin n) : Set Node :=
  D.hub a ∪ ⋃ e : Edge G, ⋃ _ : a = e.val.1, D.endPart e

theorem hub_sub (a : Fin n) : D.hub a ⊆ D.extend a :=
  subset_union_left

theorem part_sub (e : Edge G) : D.endPart e ⊆ D.extend e.val.1 :=
  fun _ hx => Or.inr (mem_iUnion₂.mpr ⟨e,rfl,hx⟩)

theorem part_bar (e : Edge G) : D.endPart e ⊆ D.bar e := fun _ h => h.1.1

theorem extend_finite (a : Fin n) : (D.extend a).Finite := by
  apply (D.hub_ok a).1.union
  apply Set.finite_iUnion
  intro e
  apply Set.finite_iUnion
  exact fun _ => (D.bar_ok e).1.subset (D.part_bar e)

theorem extend_linked (a : Fin n) : Linked (D.extend a) := by
  have ha := (D.hub_ok a).2
  obtain ⟨z,hz⟩ := ha.1
  refine ⟨⟨z,D.hub_sub a hz⟩,?_⟩
  intro p hp
  have he (x : Node) (hx : x ∈ D.extend a) : p z ↔ p x := by
    rcases hx with h | h
    · exact ha.2 p (hp.restrict (D.hub_sub a)) z hz x h
    obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp h
    subst a
    exact fringe_propagate ha (D.hub_sub _) (D.part_sub e) hp hz hx
  exact fun x hx y hy => (he x hx).symm.trans (he y hy)

theorem part_hub {a : Fin n} {e : Edge G} (hx : x ∈ D.hub a)
    (hy : x ∈ D.endPart e) : a = e.val.1 := by
  rcases (D.incident a e).mp ⟨x,hx,D.part_bar e hy⟩ with h | h
  · exact h
  · subst a
    exact (hy.1.2 hx).elim

theorem extend_sep (a b : Fin n) (h : a ≠ b) : Disjoint (D.extend a) (D.extend b) := by
  refine disjoint_left.mpr fun x ha hb => h ?_
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (disjoint_left.mp (D.hub_sep a b h) ha hb).elim
  · obtain ⟨e,he,hb⟩ := mem_iUnion₂.mp hb
    exact (D.part_hub ha hb).trans he.symm
  · obtain ⟨e,he,ha⟩ := mem_iUnion₂.mp ha
    exact he.trans (D.part_hub hb ha).symm
  · obtain ⟨e,he,ha⟩ := mem_iUnion₂.mp ha
    obtain ⟨f,hf,hb⟩ := mem_iUnion₂.mp hb
    by_cases h' : e = f
    · subst f
      exact he.trans hf.symm
    · exact (disjoint_left.mp (D.bar_sep e f h') (D.part_bar e ha) (D.part_bar f hb)).elim

theorem extend_edge (e : Edge G) :
    ∃ x ∈ D.extend e.val.1, ∃ y ∈ D.extend e.val.2, Adj x y := by
  obtain ⟨x,hx,y,hy,ha⟩ := fringe_exit (D.hub_sep _ _ e.property.1.ne)
    (D.bar_ok e).2 ((D.incident _ e).mpr (Or.inl rfl)) ((D.incident _ e).mpr (Or.inr rfl))
  exact ⟨x,D.part_sub e hx,y,D.hub_sub _ hy,ha⟩

def gridModel : GridModel G where
  branch := D.extend
  good := fun a => ⟨D.extend_finite a,D.extend_linked a⟩
  sep := D.extend_sep
  realize := by
    intro a b hab
    rcases lt_or_gt_of_ne hab.ne with h | h
    · exact D.extend_edge ⟨(a,b),h,hab⟩
    · obtain ⟨y,hy,x,hx,he⟩ := D.extend_edge ⟨(b,a),h,hab.symm⟩
      exact ⟨x,hx,y,hy,he.symm⟩

end Pieces

theorem gridModel_of_planar (hp : IsPlanar G) : Nonempty (GridModel G) := by
  obtain ⟨D⟩ := patches_of_planar hp
  exact ⟨D.gridModel⟩

end Planar.Drawing
end

-- Planar.GridMinor
section
/-!
# The finite rectangular grid minor theorem

This version of a minor model uses disjoint nonempty connected branch
sets in the host, including one branch for every isolated vertex. It
allows the two vertex types to differ. Compare the branch set convention
in Tom C. van der Zanden's earlier PlanarTw2/Main.lean.
-/

namespace Planar.Drawing
open Set OMA.S_b2_tcs_0771

def IsMinor {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ μ : V → Set W, (∀ v, (H.induce (μ v)).Connected) ∧
    (∀ v w, v ≠ w → Disjoint (μ v) (μ w)) ∧
    ∀ v w, G.Adj v w → ∃ x ∈ μ v, ∃ y ∈ μ w, H.Adj x y

theorem connected_of_stable {V : Type*} (H : SimpleGraph V) (hne : Nonempty V)
    (ht : ∀ p : V → Prop, (∀ a b, H.Adj a b → (p a ↔ p b)) →
      ∀ a b, p a ↔ p b) : H.Connected := by
  refine ⟨?_⟩
  intro u v
  have hs : ∀ a b, H.Adj a b → (H.Reachable u a ↔ H.Reachable u b) :=
    fun a b h => ⟨fun h' => h'.trans h.reachable,fun h' => h'.trans h.symm.reachable⟩
  exact (ht (H.Reachable u) hs u v).mp (.refl _)

theorem Linked.connected_in {S T : Set Node} (hs : Linked S) (hst : S ⊆ T) :
    ((lattice.induce T).induce {x : T | x.val ∈ S}).Connected := by
  let V := {x : T | x.val ∈ S}
  let idx (x : Node) (hx : x ∈ S) : V := ⟨⟨x,hst hx⟩,hx⟩
  obtain ⟨z,hz⟩ := hs.1
  apply connected_of_stable _ ⟨idx z hz⟩
  intro p hp a b
  let q (x : Node) := ∃ h : x ∈ S, p (idx x h)
  have he (x : Node) (h : x ∈ S) : q x ↔ p (idx x h) :=
    ⟨fun ⟨_,h'⟩ => h',fun hp' => ⟨h,hp'⟩⟩
  have hq : Stable S q := by
    intro x hx y hy hxy
    rw [he x hx,he y hy]
    exact hp _ _ hxy
  exact (he _ a.property).symm.trans
    ((hs.2 _ hq _ a.property _ b.property).trans (he _ b.property))

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem GridModel.minor_in (D : GridModel G) {T : Set Node} (ht : ∀ a, D.branch a ⊆ T) :
    IsMinor G (lattice.induce T) := by
  refine ⟨fun a => {x : T | x.val ∈ D.branch a},
    fun a => (D.good a).2.connected_in (ht a), ?_, ?_⟩
  · intro a b hab
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp (D.sep a b hab) hx hy
  · intro a b hab
    obtain ⟨x,hx,y,hy,he⟩ := D.realize a b hab
    exact ⟨⟨x,ht a hx⟩,hx,⟨y,ht b hy⟩,hy,he⟩

def box (lo hi : Node) : Set Node :=
  Icc lo.1 hi.1 ×ˢ Icc lo.2 hi.2

theorem box_finite (lo hi : Node) : (box lo hi).Finite :=
  (finite_Icc _ _).prod (finite_Icc _ _)

/-- A finite planar graph in the exact topological convention of
b2-tcs-0771 is a minor of a finite rectangular four-neighbour grid. -/
theorem finite_grid_minor (hp : IsPlanar G) :
    ∃ lo hi : Node, lo.1 < hi.1 ∧ lo.2 < hi.2 ∧
      IsMinor G (lattice.induce (box lo hi)) := by
  obtain ⟨D⟩ := gridModel_of_planar hp
  have hf : (insert (0,0) (⋃ a, D.branch a)).Finite :=
    (finite_iUnion (fun a => (D.good a).1)).insert _
  obtain ⟨l,hl⟩ := hf.bddBelow
  obtain ⟨u,hu⟩ := hf.bddAbove
  have h₀ : l ≤ u := (hl (mem_insert _ _)).trans (hu (mem_insert _ _))
  obtain ⟨h₁,h₂⟩ := h₀
  refine ⟨(l.1-1,l.2-1),u,by dsimp; omega,by dsimp; omega,D.minor_in ?_⟩
  intro a x hx
  have h : x ∈ insert (0,0) (⋃ v, D.branch v) :=
    Or.inr (mem_iUnion.mpr ⟨a,hx⟩)
  obtain ⟨h₁,h₂⟩ := hl h
  obtain ⟨h₃,h₄⟩ := hu h
  exact ⟨⟨show l.1 - 1 ≤ x.1 by omega,h₃⟩,⟨show l.2 - 1 ≤ x.2 by omega,h₄⟩⟩

end Planar.Drawing
end

-- Planar.GridFrame
section
/-!
# A finite plane map for a rectangular grid

Give each lattice point four slots, including unused ones. Reading a
slot clockwise gives the vertex rotation. Across an interior edge the
two opposite slots are interchanged. At the boundary the edge permutation
fixes a slot that would point out of the rectangle.
-/

namespace Planar.Rotation
open Equiv

theorem cyc_lower {D A : Type} [Finite D] [Fintype A] (σ : Perm D) (f : D → A)
    (h : ∀ a, f (σ a) = f a) (hs : Function.Surjective f) :
    Fintype.card A ≤ cyc σ := by
  let g : Quotient (orb σ) → A := Quotient.lift f (orb_const h)
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨x,rfl⟩ := hs a
    exact ⟨Quotient.mk _ x,rfl⟩
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective g hg

namespace Rect

abbrev Point (m n : ℕ) := Fin (m+1) × Fin (n+1)
abbrev Dir := Bool × Bool
abbrev Dart (m n : ℕ) := Point m n × Dir

abbrev east : Dir := (false,false)
abbrev north : Dir := (false,true)
abbrev west : Dir := (true,true)
abbrev south : Dir := (true,false)

variable {m n : ℕ}

def turn (m n : ℕ) : Perm (Dart m n) where
  toFun p := (p.1,!p.2.2,p.2.1)
  invFun p := (p.1,p.2.2,!p.2.1)
  left_inv := by rintro ⟨p,i,j⟩; simp
  right_inv := by rintro ⟨p,i,j⟩; simp

def across : Dart m n → Dart m n
  | ((x,y),false,false) => if h : x.val < m then ((⟨x.val+1,by omega⟩,y),west)
                              else ((x,y),east)
  | ((x,y),false,true) => if h : y.val < n then ((x,⟨y.val+1,by omega⟩),south)
                             else ((x,y),north)
  | ((x,y),true,true) => if h : 0 < x.val then ((⟨x.val-1,by omega⟩,y),east)
                            else ((x,y),west)
  | ((x,y),true,false) => if h : 0 < y.val then ((x,⟨y.val-1,by omega⟩),north)
                             else ((x,y),south)

theorem across_involutive : Function.Involutive (across (m := m) (n := n)) := by
  rintro ⟨⟨x,y⟩,i,j⟩
  cases i <;> cases j <;> rw [across] <;> split
  all_goals simp only [east,north,west,south,across]
  all_goals split_ifs <;> first
    | rfl
    | omega
    | simp [Nat.sub_add_cancel (by assumption : 1 ≤ x.val)]
    | simp [Nat.sub_add_cancel (by assumption : 1 ≤ y.val)]

def flip (m n : ℕ) : Perm (Dart m n) where
  toFun := across
  invFun := across
  left_inv := across_involutive
  right_inv := across_involutive

theorem same_vertex (p : Point m n) (d : Dir) :
    orb (turn m n) (p,d) (p,east) := by
  let r := orb (turn m n)
  have hs : r (p,south) (p,east) := orb_apply (turn m n) (p,east)
  have hw : r (p,west) (p,east) := r.trans (orb_apply (turn m n) (p,south)) hs
  have hn : r (p,north) (p,east) := r.trans (orb_apply (turn m n) (p,west)) hw
  rcases d with ⟨(_|_),(_|_)⟩
  · exact r.refl _
  · exact hn
  · exact hs
  · exact hw

theorem turn_orb (a b : Dart m n) : orb (turn m n) a b ↔ a.1 = b.1 := by
  refine ⟨orb_const (σ := turn m n) (f := Prod.fst) (fun _ => rfl) _ _, ?_⟩
  rcases a with ⟨p,d⟩
  rcases b with ⟨q,e⟩
  rintro (rfl : p = q)
  exact (orb _).trans (same_vertex p d) ((orb _).symm (same_vertex p e))

/-- Index the horizontal and vertical edges, with an additional singleton
orbit at either end of each row and column. -/
abbrev Edge (m n : ℕ) :=
  Fin (m+2) × Fin (n+1) ⊕ Fin (m+1) × Fin (n+2)

def edge : Dart m n → Edge m n
  | ((x,y),false,false) => Sum.inl (x.succ,y)
  | ((x,y),false,true) => Sum.inr (x,y.succ)
  | ((x,y),true,true) => Sum.inl (x.castSucc,y)
  | ((x,y),true,false) => Sum.inr (x,y.castSucc)

theorem edge_flip (a : Dart m n) : edge (flip m n a) = edge a := by
  change edge (across a) = _
  rcases a with ⟨⟨x,y⟩,i,j⟩
  cases i <;> cases j <;> rw [across] <;> split
  all_goals first | rfl | (simp [edge,Fin.ext_iff]; omega)

theorem edge_onto : Function.Surjective (edge (m := m) (n := n)) := by
  rintro (⟨i,y⟩ | ⟨x,j⟩)
  · refine Fin.cases ?_ (fun u => ⟨((u,y),east),rfl⟩) i
    exact ⟨((0,y),west),rfl⟩
  · refine Fin.cases ?_ (fun v => ⟨((x,v),north),rfl⟩) j
    exact ⟨((x,0),south),rfl⟩

abbrev Cell (m n : ℕ) := Option (Fin m × Fin n)

/-- An interior face is indexed by the lower left corner of its square.
Every slot whose adjacent square would protrude has the exterior index. -/
def face (a : Dart m n) : Cell m n :=
  let x := a.1.1.val
  let y := a.1.2.val
  let dx := a.2.2.toNat
  let dy := a.2.1.toNat
  if h : dx ≤ x ∧ dy ≤ y ∧ x - dx < m ∧ y - dy < n then
    some (⟨x - dx,h.2.2.1⟩,⟨y - dy,h.2.2.2⟩)
  else none

theorem face_step (a : Dart m n) : face ((turn m n * flip m n) a) = face a := by
  change face (turn m n (across a)) = face a
  rcases a with ⟨⟨x,y⟩,i,j⟩
  cases i <;> cases j <;> rw [across] <;> split <;>
    simp [face,east,north,west,south,turn] <;> split_ifs <;>
    first | rfl | omega

theorem face_onto : Function.Surjective (face (m := m) (n := n)) := by
  rintro (_|⟨x,y⟩)
  · refine ⟨((0,0),west), ?_⟩
    simp [face]
  · refine ⟨((x.castSucc,y.castSucc),east), ?_⟩
    simp [face,x.isLt,y.isLt]

theorem connected (a : Dart m n) :
    conn (turn m n) (flip m n) a ((0,0),east) := by
  let r := conn (turn m n) (flip m n)
  have hor (x : Fin (m+1)) (y : Fin (n+1)) (h : x.val < m) :
      r ((⟨x.val+1,by omega⟩,y),east) ((x,y),east) := by
    refine r.trans ((r.symm (orb_in_conn _ _ _ _ (same_vertex _ west)))) ?_
    have he := edge_in_conn (turn m n) (flip m n) ((x,y),east)
    change r (across ((x,y),east)) _ at he
    rw [across,dif_pos h] at he
    exact he
  have ver (y : Fin (n+1)) (h : y.val < n) :
      r ((0,⟨y.val+1,by omega⟩),east) ((0,y),east) := by
    refine r.trans (r.symm (orb_in_conn _ _ _ _ (same_vertex _ south))) ?_
    have he := edge_in_conn (turn m n) (flip m n) ((0,y),north)
    change r (across ((0,y),north)) _ at he
    rw [across,dif_pos h] at he
    exact r.trans he (orb_in_conn _ _ _ _ (same_vertex _ north))
  rcases a with ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,d⟩
  refine r.trans (orb_in_conn _ _ _ _ (same_vertex _ d)) ?_
  induction x with
  | succ x ih =>
    exact r.trans (hor ⟨x,by omega⟩ _ (by dsimp; omega)) (ih (by omega))
  | zero =>
    induction y with
    | zero => exact r.refl _
    | succ y ih =>
      exact r.trans (ver ⟨y,by omega⟩ (by dsimp; omega)) (ih (by omega))

theorem one_component (m n : ℕ) : comps (turn m n) (flip m n) ≤ 1 := by
  let r := conn (turn m n) (flip m n)
  let f : Unit → Quotient r := fun _ => Quotient.mk r ((0,0),east)
  have h : Function.Surjective f := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a => exact ⟨(), Quotient.sound (r.symm (connected a))⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_unit] using
    Nat.card_le_card_of_surjective f h

theorem grid_flat (m n : ℕ) : Flat (turn m n) (flip m n) := by
  have hv := cyc_lower (turn m n) (Prod.fst : Dart m n → Point m n)
    (fun _ => rfl) (fun p => ⟨(p,east),rfl⟩)
  have he := cyc_lower (flip m n) edge edge_flip edge_onto
  have hf := cyc_lower (turn m n * flip m n) face face_step face_onto
  have hc := one_component m n
  unfold Flat
  apply le_antisymm (euler_ineq _ _)
  simp only [Dart,Point,Dir,Edge,Cell,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_option,Fintype.card_bool] at hv he hf ⊢
  calc
    _ ≤ (m+1)*(n+1)*(2*2) + 2 * 1 := Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left 2 hc)
    _ = (m+1)*(n+1) + ((m+2)*(n+1)+(m+1)*(n+2)) + (m*n + 1) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add hv he) hf

end Rect
end Planar.Rotation
end

-- Planar.GridPlane
section
/-!
# Plane presentations and a grid presentation for the drawing promise

We allow additional edges, loops and unused slots. A host vertex is a
cycle of the vertex permutation. All vertices, including isolated ones,
must be represented. This is the intermediate form convenient for minors.
-/

namespace Planar.Rotation
open Equiv Planar.Drawing

structure Presentation {V D : Type} [Fintype D] (G : SimpleGraph V)
    (σ α : Perm D) (v : D → V) : Prop where
  flat : Flat σ α
  inv : Function.Involutive α
  onto : Function.Surjective v
  vertices : ∀ a b, orb σ a b ↔ v a = v b
  edges : ∀ x y, G.Adj x y → ∃ a : D, v a = x ∧ v (α a) = y

namespace Rect

def coord (lo hi : Node) (hx : lo.1 ≤ hi.1) (hy : lo.2 ≤ hi.2)
    (p : Point (hi.1-lo.1).toNat (hi.2-lo.2).toNat) : box lo hi :=
  ⟨(lo.1+p.1.val,lo.2+p.2.val),⟨by dsimp; omega,by dsimp; omega⟩,
    ⟨by dsimp; omega,by dsimp; omega⟩⟩

theorem coord_inj {lo hi : Node} (hx : lo.1 ≤ hi.1) (hy : lo.2 ≤ hi.2) :
    Function.Injective (coord lo hi hx hy) := by
  intro p q hp
  have he := congrArg Subtype.val hp
  simp only [coord,Prod.mk.injEq,add_right_inj,Int.natCast_inj] at he
  exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)

theorem coord_onto {lo hi : Node} (hx : lo.1 ≤ hi.1) (hy : lo.2 ≤ hi.2) :
    Function.Surjective (coord lo hi hx hy) := by
  rintro ⟨⟨x,y⟩,⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩
  change lo.1 ≤ x at hx₁
  change x ≤ hi.1 at hx₂
  change lo.2 ≤ y at hy₁
  change y ≤ hi.2 at hy₂
  refine ⟨(⟨(x-lo.1).toNat,by omega⟩,⟨(y-lo.2).toNat,by omega⟩),?_⟩
  apply Subtype.ext
  exact Prod.ext (by dsimp [coord]; omega) (by dsimp [coord]; omega)

theorem next_adj {m n : ℕ} (a b : Point m n)
    (h : (a.1 = b.1 ∧ (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val)) ∨
         (a.2 = b.2 ∧ (a.1.val+1 = b.1.val ∨ b.1.val+1 = a.1.val))) :
    ∃ d : Dir, (flip m n (a,d)).1 = b := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  simp only at h
  change ∃ d, (across ((x,y),d)).1 = (u,v)
  rcases h with (⟨rfl,h|h⟩|⟨rfl,h|h⟩)
  · refine ⟨north,?_⟩
    rw [across,dif_pos (by omega)]
    exact Prod.ext rfl (Fin.ext h)
  · refine ⟨south,?_⟩
    rw [across,dif_pos (by omega)]
    exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  · refine ⟨east,?_⟩
    rw [across,dif_pos (by omega)]
    exact Prod.ext (Fin.ext h) rfl
  · refine ⟨west,?_⟩
    rw [across,dif_pos (by omega)]
    exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

theorem box_presentation {lo hi : Node} (hx : lo.1 ≤ hi.1) (hy : lo.2 ≤ hi.2) :
    Presentation (lattice.induce (box lo hi))
      (turn (hi.1-lo.1).toNat (hi.2-lo.2).toNat) (flip _ _)
      (fun p => coord lo hi hx hy p.1) := by
  refine ⟨grid_flat _ _, across_involutive, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨a,rfl⟩ := coord_onto hx hy p
    exact ⟨(a,east),rfl⟩
  · intro a b
    exact (turn_orb a b).trans (coord_inj hx hy).eq_iff.symm
  · intro p q hpq
    obtain ⟨a,rfl⟩ := coord_onto hx hy p
    obtain ⟨b,rfl⟩ := coord_onto hx hy q
    change Planar.Drawing.Adj (coord lo hi hx hy a).val (coord lo hi hx hy b).val at hpq
    simp only [Planar.Drawing.Adj,coord] at hpq
    obtain ⟨d,hd⟩ := next_adj a b (by simp only [Fin.ext_iff]; omega)
    exact ⟨(a,d),rfl,congrArg (coord lo hi hx hy) hd⟩

end Rect
end Planar.Rotation
end

-- Planar.RotationMinor
section
/-!
# Contracting the branch sets of a minor in a plane rotation system

We keep the initial slots and their branch memberships throughout.
When a contraction erases an edge, its ends belong to the same enlarged
vertex orbit. Consequently it suffices to check connectivity once, on
the original graph, after all such contractions.
-/

namespace Planar.Rotation
open Equiv Planar.Drawing Set

variable {V W D : Type} [Fintype D]
variable {H : SimpleGraph W} {σ α : Perm D} {v : D → W}

/-- All branch memberships agree on vertex cycles, and each original
edge still exists or has become internal to a vertex. -/
structure Coarser (σ α : Perm D) (f : D → Set V) (ρ β : Perm D) : Prop where
  flat : Flat ρ β
  inv : Function.Involutive β
  bigger : ∀ a b, orb σ a b → orb ρ a b
  kept : ∀ a, β a = α a ∨ orb ρ a (α a)
  stable : ∀ a b, orb ρ a b → f a = f b

theorem Coarser.step [DecidableEq D] {ρ β : Perm D} {f : D → Set V}
    (h : Coarser σ α f ρ β) {x y : D}
    (he : β x = y) (hn : ¬ orb ρ x y) (hf : f x = f y) :
    Coarser σ α f (ρ * swap x y) (β * swap x y) := by
  have he' : β y = x := he ▸ h.inv x
  have hxy := orb_mul_swap_of_not ρ hn
  have hinc := merge_contains ρ hn
  refine ⟨h.flat.contract hn he he',erase_inv h.inv he,fun a b hab => hinc _ _ (h.bigger a b hab),
    ?_,orb_const ?_⟩
  · intro a
    rcases h.kept a with ha|ha
    · by_cases hx : a = x
      · subst a
        rw [← ha, he]
        exact .inr hxy
      by_cases hy : a = y
      · subst a
        rw [← ha, he']
        exact .inr ((orb _).symm hxy)
      left
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne hx hy,ha]
    · exact .inr (hinc _ _ ha)
  · intro a
    rw [Perm.mul_apply, h.stable _ _ (orb_apply ρ _)]
    exact swap_related (r := Setoid.ker f) hf a

/-- No edge with equal memberships joins different vertex orbits. -/
theorem coarsen (hp : Presentation H σ α v) (u : W → Set V) :
    ∃ ρ β : Perm D, Coarser σ α (u ∘ v) ρ β ∧
      ∀ a, u (v a) = u (v (α a)) → orb ρ a (α a) := by
  classical
  let p (k : ℕ) := ∃ ρ β : Perm D, Coarser σ α (u ∘ v) ρ β ∧ cyc ρ = k
  have hs : ∃ k, p k :=
    ⟨cyc σ,σ,α,⟨hp.flat,hp.inv,fun _ _ h => h,fun _ => Or.inl rfl,
      fun a b h => congrArg u ((hp.vertices a b).mp h)⟩,rfl⟩
  obtain ⟨ρ,β,h,hk⟩ := Nat.find_spec hs
  refine ⟨ρ,β,h,?_⟩
  intro a ha
  by_contra hn
  have he := (h.kept a).resolve_right hn
  have h' := h.step he hn ha
  have hm := Nat.find_min' hs (show p (cyc (ρ * swap a (α a))) from ⟨_,_,h',rfl⟩)
  have := cyc_merge ρ hn
  omega

theorem reachable_rel {A : Type} {G : SimpleGraph A} (r : Setoid A)
    (hr : ∀ a b, G.Adj a b → r a b) {a b : A} (h : G.Reachable a b) : r a b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact r.refl _
  | cons e _ ih => exact r.trans (hr _ _ e) ih

/-- Each vertex has a distinguished slot, identifying an orbit.
There may be unused vertices and edges. -/
structure Realizes (G : SimpleGraph V) (ρ β : Perm D) (b : V → D) : Prop where
  flat : Flat ρ β
  inv : Function.Involutive β
  sep : ∀ i j, orb ρ (b i) (b j) → i = j
  edges : ∀ i j, G.Adj i j → ∃ a : D, orb ρ a (b i) ∧ orb ρ (β a) (b j)

theorem Presentation.minor {G : SimpleGraph V} (hp : Presentation H σ α v)
    (hm : IsMinor G H) : ∃ ρ β : Perm D, ∃ b : V → D, Realizes G ρ β b := by
  classical
  obtain ⟨μ,hconn,hdis,hadj⟩ := hm
  let u : W → Set V := fun x => {i | x ∈ μ i}
  have eq_of_mem {x : W} {i j : V} (hi : x ∈ μ i) (hj : x ∈ μ j) : i = j := by
    by_contra hn
    exact disjoint_left.mp (hdis i j hn) hi hj
  have hue {i : V} {x y : W} (hx : x ∈ μ i) (hy : y ∈ μ i) : u x = u y := by
    ext j
    exact ⟨fun h => eq_of_mem hx h ▸ hy,fun h => eq_of_mem hy h ▸ hx⟩
  obtain ⟨ρ,β,h,hh⟩ := coarsen hp u
  choose pick hpoint using hp.onto
  let rep (i : V) : μ i := Classical.choice (hconn i).nonempty
  let b (i : V) := pick (rep i).val
  have hmem {a d : D} (he : orb ρ a d) (i : V) : v a ∈ μ i ↔ v d ∈ μ i :=
    show i ∈ u (v a) ↔ i ∈ u (v d) from Set.ext_iff.mp (h.stable a d he) i
  have hvb (i : V) : v (b i) ∈ μ i := by
    rw [show v (b i) = _ from hpoint (rep i).val]
    exact (rep i).property
  have hbr (i : V) (a : D) (ha : v a ∈ μ i) : orb ρ a (b i) := by
    let r : Setoid (μ i) := Setoid.comap (fun x => pick x.val) (orb ρ)
    have hstep (x y : μ i) (he : (H.induce (μ i)).Adj x y) : r x y := by
      obtain ⟨d,hx,hy⟩ := hp.edges x y he
      have ht : orb ρ d (α d) := hh d (by rw [hx,hy]; exact hue x.property y.property)
      have hd := h.bigger _ _ ((hp.vertices (pick x.val) d).mpr
        ((hpoint x.val).trans hx.symm))
      have hd' := h.bigger _ _ ((hp.vertices (α d) (pick y.val)).mpr
        (hy.trans (hpoint y.val).symm))
      exact (orb ρ).trans hd ((orb ρ).trans ht hd')
    have hr := reachable_rel r hstep ((hconn i).preconnected ⟨v a,ha⟩ (rep i))
    exact (orb ρ).trans (h.bigger a _ ((hp.vertices a _).mpr (hpoint _).symm)) hr
  refine ⟨ρ,β,b,h.flat,h.inv,?_,?_⟩
  · intro i j he
    exact eq_of_mem ((hmem he i).mp (hvb i)) (hvb j)
  · intro i j hij
    obtain ⟨x,hx,y,hy,he⟩ := hadj i j hij
    obtain ⟨a,ha,ha'⟩ := hp.edges x y he
    have hc : v a ∈ μ i := ha.symm ▸ hx
    have hd : v (α a) ∈ μ j := ha'.symm ▸ hy
    refine ⟨a,hbr i a hc,?_⟩
    rcases h.kept a with hβ|hor
    · rw [hβ]
      exact hbr j _ hd
    exact (hij.ne (eq_of_mem ((hmem hor i).mp hc) hd)).elim

/-- An orbit presentation exists from the exact challenge hypothesis.
The grid and the number of auxiliary slots need not be small. -/
theorem plane_slots {n : ℕ} {G : SimpleGraph (Fin n)}
    (hp : OMA.S_b2_tcs_0771.IsPlanar G) :
    ∃ (D : Type) (_ : Fintype D) (σ α : Perm D) (b : Fin n → D), Realizes G σ α b := by
  obtain ⟨lo,hi,hx,hy,hm⟩ := finite_grid_minor hp
  obtain ⟨σ,α,b,h⟩ := (Rect.box_presentation hx.le hy.le).minor hm
  exact ⟨_,_,σ,α,b,h⟩

end Planar.Rotation
end

-- Planar.RotationRestrict
section
/-!
# Removing the isolated slots

A permutation that fixes all omitted slots restricts to the remaining
ones. In each orbit count the omitted slots contribute exactly one
singleton apiece, and these contributions cancel in Euler's equality.
-/

namespace Planar.Rotation
open Equiv

namespace Restrict

variable {D : Type} {s : D → Prop} [DecidablePred s]

abbrev Classes (t : Setoid (Subtype s)) := Quotient t ⊕ {a // ¬ s a}

def label (t : Setoid (Subtype s)) (a : D) : Classes t :=
  if h : s a then .inl (Quotient.mk t ⟨a,h⟩) else .inr ⟨a,h⟩

theorem label_in (t : Setoid (Subtype s)) (a : Subtype s) :
    label t a.val = Sum.inl (Quotient.mk t a) := by
  simp [label,a.property]

theorem label_out (t : Setoid (Subtype s)) (a : {x // ¬ s x}) :
    label t a.val = Sum.inr a := by
  simp [label,a.property]

theorem label_fixed {σ : Perm D} {ρ : Perm (Subtype s)}
    (h : ∀ a : Subtype s, (ρ a).val = σ a.val) (hk : ∀ a, ¬s a → σ a = a)
    {t : Setoid (Subtype s)} (ht : ∀ a, t (ρ a) a) (a : D) :
    label t (σ a) = label t a := by
  by_cases ha : s a
  · have hb := label_in t (ρ ⟨a,ha⟩)
    rw [h] at hb
    exact hb.trans ((congrArg Sum.inl (Quotient.sound (ht ⟨a,ha⟩))).trans
      (label_in t ⟨a,ha⟩).symm)
  rw [hk a ha]

theorem count [Finite D] {r : Setoid D} {t : Setoid (Subtype s)}
    (hup : ∀ a b : Subtype s, t a b → r a.val b.val)
    (hdn : ∀ a b, r a b → label t a = label t b) :
    Nat.card (Quotient r) = Nat.card (Quotient t) + Nat.card {a // ¬s a} := by
  let f : Quotient r → Classes t := Quotient.lift (label t) hdn
  have hi : Function.Injective f := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        change label t a = label t b → _
        unfold label
        split <;> split
        · intro h
          exact Quotient.sound (hup _ _ (Quotient.exact (Sum.inl.inj h)))
        · simp
        · simp
        · intro h
          exact congrArg (Quotient.mk r) (congrArg Subtype.val (Sum.inr.inj h))
  have hs : Function.Surjective f := by
    rintro (q|x)
    · induction q using Quotient.inductionOn with
      | _ a => exact ⟨Quotient.mk _ a.val,label_in t a⟩
    exact ⟨Quotient.mk _ x.val,label_out t x⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).trans Nat.card_sum

theorem orb_iff {σ : Perm D} {ρ : Perm (Subtype s)}
    (h : ∀ a : Subtype s, (ρ a).val = σ a.val) (hk : ∀ a, ¬s a → σ a = a)
    (a b : Subtype s) :
    orb ρ a b ↔ orb σ a.val b.val := by
  constructor
  · exact orb_le (t := Setoid.comap Subtype.val (orb σ))
      (g := ρ) (fun z => show orb σ (ρ z).val z.val by rw [h]; exact orb_apply _ _) a b
  · intro he
    have hh := orb_const (label_fixed h hk (orb_apply ρ)) _ _ he
    rw [label_in,label_in] at hh
    exact Quotient.exact (Sum.inl.inj hh)

theorem cyc_eq [Finite D] {σ : Perm D} {ρ : Perm (Subtype s)}
    (h : ∀ a : Subtype s, (ρ a).val = σ a.val) (hk : ∀ a, ¬s a → σ a = a) :
    cyc σ = cyc ρ + Nat.card {a // ¬s a} :=
  count (fun a b => (orb_iff h hk a b).mp) (orb_const (label_fixed h hk (orb_apply ρ)))

theorem comps_eq [Finite D] {σ α : Perm D} {ρ β : Perm (Subtype s)}
    (h : ∀ a : Subtype s, (ρ a).val = σ a.val) (hk : ∀ a, ¬s a → σ a = a)
    (e : ∀ a : Subtype s, (β a).val = α a.val) (ek : ∀ a, ¬s a → α a = a) :
    comps σ α = comps ρ β + Nat.card {a // ¬s a} := by
  refine count (r := conn σ α) (t := conn ρ β) ?_ ?_
  · refine closure_orbit_le (t := Setoid.comap Subtype.val (conn σ α)) ?_
    rintro g (rfl|rfl) z
    · change conn σ α (g z).val z.val
      rw [h]
      exact vert_in_conn σ α _
    · change conn σ α (g z).val z.val
      rw [e]
      exact edge_in_conn σ α _
  · refine closure_orbit_le (t := Setoid.ker (label (conn ρ β))) ?_
    rintro g (rfl|rfl) z
    · exact label_fixed h hk (vert_in_conn ρ β) z
    · exact label_fixed e ek (edge_in_conn ρ β) z

theorem flat [Fintype D] {σ α : Perm D} {ρ β : Perm (Subtype s)}
    (hf : Flat σ α)
    (h : ∀ a : Subtype s, (ρ a).val = σ a.val) (hk : ∀ a, ¬s a → σ a = a)
    (e : ∀ a : Subtype s, (β a).val = α a.val) (ek : ∀ a, ¬s a → α a = a) :
    Flat ρ β := by
  have hd : Fintype.card D = Fintype.card (Subtype s) + Nat.card {a // ¬s a} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl s)]
  have he : cyc (σ * α) = cyc (ρ * β) + Nat.card {a // ¬s a} :=
    cyc_eq (fun a => by rw [Perm.mul_apply,h,e,Perm.mul_apply])
      (fun a ha => by rw [Perm.mul_apply,ek a ha,hk a ha])
  unfold Flat at *
  rw [cyc_eq h hk,cyc_eq e ek,he,hd,comps_eq h hk e ek] at hf
  omega

theorem closed {σ : Perm D} (h : ∀ a, ¬s a → σ a = a) (a : D) : s (σ a) ↔ s a := by
  classical
  constructor
  · intro h'
    by_contra ha
    exact ha (h a ha ▸ h')
  · intro ha
    by_contra h'
    have h₀ : σ a = a := σ.injective (h _ h')
    exact h' (h₀.symm ▸ ha)

end Restrict
end Planar.Rotation
end
