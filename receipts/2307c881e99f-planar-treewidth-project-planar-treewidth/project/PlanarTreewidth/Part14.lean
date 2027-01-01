import PlanarTreewidth.Part13

/-!
# Incidence minimization
-/

set_option linter.unusedSectionVars false

-- Planar.MachineMarkedClosure
section
/-!
# Saturating the mark set while maintaining actual partial decompositions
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
    [∀ i, DecidableEq (N i)] [∀ i, Fintype (N i)] {r : a.Rules}
    {b : ∀ i, Marks (A i)}

theorem transition (hf : r.ForkWitness) (g : a.Bridges)
    (hb : Can x (fun i => a.markCode i (b i))) :
    Produces x a.markCode (fun i c =>
      c.marked = Marking.step (r.test i) (b i).marked) := by
  have hs := marked hb
  have next := (a.names.markStep (test := r.test) r.uniform).call id
    (fun i => (b i).marked) (Can.refl x) hs
  exact Proofs.encode (step hf g hs (lookup hb)) next

theorem update (hf : r.ForkWitness) (g : a.Bridges) :
    ∃ f : ∀ i, Marks (A i) → Marks (A i),
      Uniform x a.markCode (fun i b => a.markCode i (f i b)) ∧
      ∀ i b, (f i b).marked = Marking.step (r.test i) b.marked := by
  apply Uniform.build a.markCode a.markCode (p := fun i b c => c.marked = Marking.step (r.test i) b.marked)
  intro Y y arg v hx hv
  exact transition (r := r.pull arg hx) (b := v) (hf.pull arg hx) (g.pull arg hx) hv

theorem closureState (hf : r.ForkWitness) (g : a.Bridges)
    (hs : Can x (fun i => a.names.subsetCode i (S i))) (proofs : a.Proofs S) :
    Produces x a.markCode (fun i c => c.marked = Marking.close (r.test i) (S i)) := by
  obtain ⟨b,hb,ok⟩ := proofs.encode hs
  obtain ⟨f,hf,valid⟩ := update hf g
  have eq (i : X) (t : ℕ) (c : Marks (A i)) :
      ((f i)^[t] c).marked = Marking.rounds (r.test i) t c.marked := by
    induction t generalizing c with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply,Marking.rounds,ih,valid]
  have ht := hf.iterate (f := f) (markSpace g) a.names.count hb
  exact ⟨_,ht,fun i => (eq i (Fintype.card (N i)) (b i)).trans
    (congrArg (Marking.close (r.test i)) (ok i))⟩

theorem closeProofs (hf : r.ForkWitness) (g : a.Bridges)
    (hs : Can x (fun i => a.names.subsetCode i (S i))) (proofs : a.Proofs S) :
    a.Proofs (fun i => Marking.close (r.test i) (S i)) := by
  obtain ⟨c,hc,ok⟩ := closureState hf g hs proofs
  rw [← funext ok]
  exact lookup hc

end Planar.Stack.NameAccess.Rules
end

-- Planar.MachineMarkedMovement
section
/-!
# Recovering direct covers for movements of a successful search
-/

namespace Planar.Stack.NameAccess.Proofs
open Planar.Tree Planar.Tree.Medial

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {v : ∀ i, N i} {U : ∀ i, Finset (V i)}
    {S : ∀ i, Finset (N i)}

theorem covering (h : a.Proofs S) (g : a.Bridges) (c : a.Cuts)
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (ok : ∀ i, ∃ D, U i ⊆ D ∧ (A i).Direct (S i) D) :
    Clear x I K W U := by
  let e := a.names
  have ht := c.price.call (fun u : Σ i, N i => u.1) (fun u => U u.1)
    (fun u => (A u.1).upper u.2) e.outer (e.lift hu) a.upper
  let p := fun i v => v ∈ S i ∧ c.cost i (U i) ((A i).upper v) ≤ lowLimit (K i)
  have ex (i : X) : ∃ v, p i v := by
    obtain ⟨D,hd,hl,v,hm,hv⟩ := ok i
    exact ⟨v,hm,((c.spec i).lower _ _ _ hd hv).trans hl⟩
  obtain ⟨m,valid,hm⟩ := e.pick p ((e.has hs).and (ht.testLe (e.lift a.capacity.low))) ex
  have hc := c.pick.call id U (fun i => (A i).upper (m i)) (Can.refl x) hu
    (a.upper.call id m (Can.refl x) hm)
  have hw (i : X) := c.witness i (U i) ((A i).upper (m i)) (valid i).2
  exact (h.direct g hs hc (fun i =>
    ⟨(hw i).2.2.trans (valid i).2,m i,(valid i).1,(hw i).2.1⟩)).mono (fun i => (hw i).1)

theorem built (h : a.Proofs S) (g : a.Bridges) (c : a.Cuts)
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    {p : ∀ i, List (Sweep.Step (V i))}
    (hp : Can x (fun i => pack (a.sites.stepCode i) (p i)))
    (ok : ∀ i, let m := (M i).progressModel (K i) ((A i).Direct (S i)) (U i)
      m.Passage ∅ (U i) (p i) ∧ m.Under id (p i)) :
    Clear x I K W U := by
  have he : Clear x I K W (fun _ => ∅) :=
    g.inc.clearSide a.sites.emptySet (by intro i; simp [Incidence.side])
  refine Arrow.cleared (Z := fun _ => ∅) ?_ he g.inc hu
  refine Arrow.passage g.inc a.sites.emptySet hp (by intro i; simp)
    (fun i => Passage.linked (ok i).1) (fun i e he => ((ok i).2 e he).1) ?_
  intro Y y arg e hx h₁ h₂ mem
  let d := a.pull arg hx
  refine covering (a := d) (S := fun j => S (arg j)) (U := fun j => (e j).2 \ (e j).1)
    (h.pull arg hx) (g.pull arg hx) (c.pull arg hx) (hx.trans (hs.reindex arg))
    (d.sites.diff (S := fun j => (e j).2) (T := fun j => (e j).1) h₂ h₁) ?_
  intro j
  obtain ⟨D,hd,_,hD⟩ := ((ok (arg j)).1.mem (mem j)).2.2.2
  exact ⟨D,hd,hD⟩

end Planar.Stack.NameAccess.Proofs
end

-- Planar.MachineProbe
section
/-!
# The remaining terminal-search interface

A query is only made after saturation and in the absence of a conflict.
On success it returns an explicit affordable passage to the selected
representative, so the certificate loop can mark that representative.
-/

namespace Planar.Stack.NameAccess
open Planar.Tree Planar.Tree.Medial

section
variable {m k : ℕ} {α T : Type} [DecidableEq α] [Fintype α]
    {g : SimpleGraph (Fin m)} {J : Incidence g α} {M : Medial J}
    {R : J.Representatives} {w : Finset (Fin m)}

def Success (A : M.Names R k w T) (S : Finset T) (v : T) : Prop :=
  A.Terminal S v ∧ M.Built k (A.Direct S) (A.rep v)

def Route (A : M.Names R k w T) (S : Finset T) (v : T) (p : List (Sweep.Step α)) : Prop :=
  let m := M.progressModel k (A.Direct S) (A.rep v)
  m.Passage ∅ (A.rep v) p ∧ m.Under id p

end

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {v : ∀ i, N i} {U : ∀ i, Finset (V i)}
    {S : ∀ i, Finset (N i)}
    {r : a.Rules}

structure Probes (a : NameAccess x A P) : Prop where
  test : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (S : ∀ j, Finset (N (arg j))) (v : ∀ j, N (arg j)),
    Can y (fun j => x (arg j)) → Can y (fun j => a.names.subsetCode (arg j) (S j)) →
    Can y (fun j => a.names.code (arg j) (v j)) →
    (∀ j, (A (arg j)).Context (S j)) →
    Decides y (fun j => Success (A (arg j)) (S j) (v j))
  trace : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (S : ∀ j, Finset (N (arg j))) (v : ∀ j, N (arg j)),
    Can y (fun j => x (arg j)) → Can y (fun j => a.names.subsetCode (arg j) (S j)) →
    Can y (fun j => a.names.code (arg j) (v j)) →
    (∀ j, (A (arg j)).Context (S j)) →
    (∀ j, Success (A (arg j)) (S j) (v j)) →
    Produces y (fun j => pack (a.sites.stepCode (arg j)))
      (fun j => Route (A (arg j)) (S j) (v j))

namespace Probes

theorem pull (h : a.Probes) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    (a.pull arg hx).Probes where
  test := by
    intro Z z f T v hy
    exact h.test (arg ∘ f) T v (hy.trans (hx.reindex f))
  trace := by
    intro Z z f T v hy
    exact h.trace (arg ∘ f) T v (hy.trans (hx.reindex f))

theorem allNames (h : a.Probes) (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (ctx : ∀ i, (A i).Context (S i)) :
    Decides a.names.bind (fun u => Success (A u.1) (S u.1) u.2) :=
  h.test Sigma.fst (fun u => S u.1) Sigma.snd a.names.outer (a.names.lift hs) a.names.var
    (fun u => ctx u.1)

theorem any (h : a.Probes) (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (ctx : ∀ i, (A i).Context (S i)) : Decides x (fun i => ∃ v, Success (A i) (S i) v) :=
  a.names.ex (fun i => Success (A i) (S i)) (h.allNames hs ctx)

theorem pick (h : a.Probes) (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (ctx : ∀ i, (A i).Context (S i)) (yes : ∀ i, ∃ v, Success (A i) (S i) v) :
    ∃ v : ∀ i, N i, (∀ i, Success (A i) (S i) (v i)) ∧ Can x (fun i => a.names.code i (v i)) :=
  a.names.pick (fun i => Success (A i) (S i)) (h.allNames hs ctx) yes

end Probes

structure Search (r : a.Rules) : Prop where
  bridges : a.Bridges
  forks : r.ForkWitness
  probes : a.Probes
  ordinary : ∀ i, (M i).Ordinary
  large : ∀ i, 2040 ≤ K i
  balanced : ∀ i, (R i).Balanced (M i).order (pinLimit (K i)) (W i)
  complete : ∀ i S, (A i).Context S → Small (G i) (K i) → ∃ v, Success (A i) S v

namespace Search

theorem pull (h : Search r) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Search (r.pull arg hx) where
  bridges := h.bridges.pull arg hx
  forks := Rules.ForkWitness.pull h.forks arg hx
  probes := h.probes.pull arg hx
  ordinary := fun j => h.ordinary (arg j)
  large := fun j => h.large (arg j)
  balanced := fun j => h.balanced (arg j)
  complete := fun j => h.complete (arg j)

theorem ofData {ds : ∀ i, Demand.Charges (V i)} {es : ∀ i, Demand.Edges (V i)}
    {c q : X → ℤ}
    (bridges : a.Bridges) (forks : r.ForkWitness) (probes : a.Probes)
    (ordinary : ∀ i, (M i).Ordinary) (large : ∀ i, 2040 ≤ K i)
    (balanced : ∀ i, (R i).Balanced (M i).order (pinLimit (K i)) (W i))
    (pricing : ∀ i, (M i).Pricing (K i) (es i) (ds i) (c i) (q i))
    (prepared : ∀ i, (A i).Prepared (ds i))
    (tree : ∀ i, Small (G i) (K i) → (M i).ExistenceTree (R i) (K i) (W i)) :
    Search r := by
  refine ⟨bridges,forks,probes,ordinary,large,balanced,?_⟩
  intro i S ctx hg
  exact (Names.progress_iff_terminal (pricing i) ctx (prepared i)).mp
    (ctx.ready.progress ctx.large ctx.balanced ctx.consistent (tree i hg))

theorem clear (h : Search r) (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (proofs : a.Proofs S) (hv : Can x (fun i => a.names.code i (v i)))
    (ctx : ∀ i, (A i).Context (S i)) (yes : ∀ i, Success (A i) (S i) (v i)) :
    Clear x I K W (fun i => (A i).rep (v i)) := by
  obtain ⟨p,hp,valid⟩ := h.probes.trace id S v (Can.refl x) hs hv ctx yes
  exact proofs.built h.bridges r.cuts hs (a.rep.call id v (Can.refl x) hv) hp valid

end Search
end Planar.Stack.NameAccess
end

-- Planar.TreeGain
section
/-!
# Checking a representative by marked gain searches

Reversal changes a passage to `Z` into a completion starting at `Zᶜ`.
After a successful gain, project to the minimizing position and retain
only the sites still free. The advance preserves both connectivity of
the start and existence of a completion. Every gain removes at least one
free site. These statements require no assumptions about a particular
implementation of the gain or minimum-cut subroutines.
-/

open SimpleGraph

namespace Planar.Tree.Medial

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {P T U Z : Finset α} {masks : Finset α → Prop}
    {es : Demand.Edges α} {ds : Demand.Charges α} {c q : ℤ}

namespace Completion

/-- At each new immutable set the marked model uses exactly its complement
as the original free set. -/
abbrev model (es : Demand.Edges α) (ds : Demand.Charges α) (masks : Finset α → Prop)
    (c : ℤ) (P : Finset α) :=
  Sweep.marked es ds masks c Pᶜ

def Possible (es : Demand.Edges α) (ds : Demand.Charges α) (masks : Finset α → Prop)
    (c q : ℤ) (P : Finset α) : Prop :=
  (model es ds masks c P).Reaches (· < Demand.cap q) P Finset.univ

lemma possible_iff : Possible es ds masks c q Zᶜ ↔
    (Sweep.marked es ds masks c Z).Reaches (· < Demand.cap q) ∅ Z := by
  unfold Possible model
  rw [compl_compl]
  have hs := Sweep.refined_symmetric ds es (Sweep.Permitted es ds masks c Z)
  constructor
  · intro h
    simpa only [Finset.compl_univ, compl_compl] using hs.reaches h
  · intro h
    simpa only [Finset.compl_empty] using hs.reaches h

lemma laws (es : Demand.Edges α) (ds : Demand.Charges α) (masks : Finset α → Prop)
    (c : ℤ) (P : Finset α) : (model es ds masks c P).Laws :=
  Demand.refined_laws _ _ (Sweep.Permitted.hereditary ..)

lemma cheaper_univ (hp : M.Pricing K es ds c q) (hm : M.Coherent)
    (hx : P.Nonempty) (hne : P ≠ Finset.univ) :
    (model es ds masks c P).price Finset.univ < (model es ds masks c P).price P := by
  by_contra! hle
  have hc : Demand.cost ds P P ≤ Demand.cost ds Finset.univ Finset.univ :=
    (Prod.Lex.toLex_le_toLex'.mp hle).1
  have ho := hp.priority_order hc
  rw [M.order_univ] at ho
  exact not_lt.mpr ho (hp.order_pos hm hx hne)

lemma Possible.gain (h : Possible es ds masks c q P) (hp : M.Pricing K es ds c q)
    (hm : M.Coherent) (hx : P.Nonempty) (hne : P ≠ Finset.univ) :
    (model es ds masks c P).Gain (· < Demand.cap q) P Finset.univ :=
  ⟨_, Finset.Subset.refl _, h, cheaper_univ hp hm hx hne⟩

structure Advance (es : Demand.Edges α) (ds : Demand.Charges α)
    (masks : Finset α → Prop) (c q : ℤ) (P T : Finset α) : Prop where
  strict : P ⊂ T
  supported : (model es ds masks c P).Supported (· < Demand.cap q) P T

namespace Advance

lemma of_minimum
    (hr : (model es ds masks c P).Reaches (· < Demand.cap q) P U)
    (hlt : (model es ds masks c P).price U < (model es ds masks c P).price P)
    (hmin : (model es ds masks c P).MinOn P U T) :
    Advance es ds masks c q P T := by
  refine ⟨⟨hmin.lower, ?_⟩, hr.support (laws ..) (Sweep.downward_lt _) hmin⟩
  intro ht
  have he := Finset.Subset.antisymm hmin.lower ht
  exact hlt.not_ge (he.symm ▸ hmin.le_right)

lemma connected (h : Advance es ds masks c q P T)
    (hp : M.Pricing K es ds c q) (hm : M.Coherent)
    (hc : (M.graph.induce (P : Set α)).Connected) :
    (M.graph.induce (T : Set α)).Connected := by
  classical
  obtain ⟨x, hx⟩ : P.Nonempty := (induce_connected_iff_walks.mp hc).1
  let C := componentFrom M.graph T x
  have hc' : Component M.graph T C := componentFrom_spec M.graph (h.strict.1 hx)
  have hsub : P ⊆ C := hc'.contains h.strict.1 hc hx (mem_componentFrom M.graph (h.strict.1 hx))
  have heq : C = T := by
    refine Finset.Subset.antisymm hc'.subset ?_
    intro y hy
    by_cases hpy : y ∈ P
    · exact hsub hpy
    have hym : y ∈ T \ P := Finset.mem_sdiff.mpr ⟨hy, hpy⟩
    have hd := componentFrom_spec M.graph hym
    have hconn := hp.edges.connects.mpr hm.connected.preconnected
    have ht := (hp.component.mp hd).attaches hconn hp.spans h.supported.2 ⟨x, .inl hx⟩
    obtain ⟨a, ha, b, hb, he⟩ := hp.touch.mpr ht
    have hdt := hd.subset.trans Finset.sdiff_subset
    exact hc'.contains hdt hd.connected ha
      (hc'.closed b (hsub hb) a (hdt ha) he.symm) (mem_componentFrom M.graph hym)
  rw [← heq]
  exact hc'.connected

lemma forward (h : Advance es ds masks c q P T) (hr : Possible es ds masks c q P) :
    Possible es ds masks c q T := by
  have hj := Sweep.Model.Reaches.join hr (laws ..) (Sweep.downward_lt _) h.supported.2
  rw [Finset.union_eq_left.mpr (Finset.subset_univ T)] at hj
  obtain ⟨l, hl, hu⟩ := hj
  refine ⟨l, Names.transfer_steps hl ?_, hu⟩
  intro e he
  obtain ⟨hte, _, _, hper⟩ := hl.mem he
  have hs : e.2 \ e.1 ⊆ Tᶜ := fun _ hx =>
    Finset.mem_compl.mpr (fun hm => (Finset.mem_sdiff.mp hx).2 (hte hm))
  exact (Sweep.marked_shrink h.supported.2 hs).mp hper

lemma backward (h : Advance es ds masks c q P T) (hr : Possible es ds masks c q T) :
    Possible es ds masks c q P := by
  apply h.supported.1.trans
  refine Sweep.Model.Reaches.transfer hr ?_ (fun _ _ _ _ _ he => he)
  intro B hb
  exact Sweep.Permitted.enlarge hb (compl_le_compl h.strict.1)

theorem iff (h : Advance es ds masks c q P T) :
    Possible es ds masks c q P ↔ Possible es ds masks c q T := ⟨h.forward, h.backward⟩

end Advance

end Completion

end Planar.Tree.Medial
end

-- Planar.TreeVerification
section
/-!
# Bounded verification by gains and terminal scans

The executable driver receives an ordered list of names, tests on those
names, a marked gain search and a constrained minimum cut. All calls to
the gain search start at a nonempty connected set. Its failure certificate
is required only on such inputs. After a successful call a strict advance
occurs, so the number of calls per terminal is at most the site count.
-/

open SimpleGraph

namespace Planar.Tree

structure Walker (α : Type*) where
  gain : Finset α → Option (Finset α)
  minimize : Finset α → Finset α → Finset α

namespace Walker

variable {V α : Type*} [Fintype α] [DecidableEq α]

def run (w : Walker α) : ℕ → Finset α → Bool
  | 0, P => decide (P = Finset.univ)
  | t + 1, P =>
    if P = Finset.univ then true else
      match w.gain P with
      | none => false
      | some U => w.run t (w.minimize P U)

def verify (w : Walker α) (P : Finset α) : Bool :=
  w.run (Fintype.card α) P

open Medial.Completion

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {I : Incidence G α}
    {M : Medial I} {K : ℕ} {es : Demand.Edges α} {ds : Demand.Charges α}
    {masks : Finset α → Prop} {c q : ℤ} {P : Finset α} {w : Walker α}

structure Valid (w : Walker α) (M : Medial I) (es : Demand.Edges α)
    (ds : Demand.Charges α) (masks : Finset α → Prop) (c q : ℤ) : Prop where
  failure : ∀ P : Finset α, (M.graph.induce (P : Set α)).Connected →
    P ≠ Finset.univ → w.gain P = none →
    (model es ds masks c P).Fixed (· < Demand.cap q) P Finset.univ
  success : ∀ P U : Finset α, (M.graph.induce (P : Set α)).Connected → P ≠ Finset.univ →
    w.gain P = some U →
    (model es ds masks c P).Reaches (· < Demand.cap q) P U ∧
      (model es ds masks c P).price U < (model es ds masks c P).price P
  minimum : ∀ P U, P ⊆ U → (model es ds masks c P).MinOn P U (w.minimize P U)

omit [DecidableEq V] in
lemma Valid.advance (hw : w.Valid M es ds masks c q)
    (hc : (M.graph.induce (P : Set α)).Connected) (hne : P ≠ Finset.univ)
    {U : Finset α} (hu : w.gain P = some U) :
    Advance es ds masks c q P (w.minimize P U) := by
  obtain ⟨hr, hlt⟩ := hw.success _ _ hc hne hu
  exact Advance.of_minimum hr hlt (hw.minimum _ _ hr.subset)

theorem Valid.execute_iff (hw : w.Valid M es ds masks c q) (hp : M.Pricing K es ds c q)
    (hm : M.Coherent) (hc : (M.graph.induce (P : Set α)).Connected)
    {t : ℕ} (ht : Fintype.card α ≤ t + P.card) :
    w.run t P = true ↔ Possible es ds masks c q P := by
  induction t generalizing P with
  | zero =>
    have he : P = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simpa using ht
    subst P
    exact ⟨fun _ => Sweep.Model.Reaches.refl _, fun _ => by simp [run]⟩
  | succ t ih =>
    by_cases he : P = Finset.univ
    · subst P
      exact ⟨fun _ => Sweep.Model.Reaches.refl _, fun _ => by simp [run]⟩
    cases hu : w.gain P with
    | none =>
      refine ⟨by simp [run, he, hu], fun h => False.elim ?_⟩
      exact hw.failure _ hc he hu (h.gain hp hm (induce_connected_iff_walks.mp hc).1 he)
    | some U =>
      have ha := hw.advance hc he hu
      have hsm := Finset.card_lt_card ha.strict
      have hnext := ih (ha.connected hp hm hc) (by omega)
      simpa only [run, he, ↓reduceIte, hu] using hnext.trans ha.iff.symm

theorem Valid.verify_iff (hw : w.Valid M es ds masks c q) (hp : M.Pricing K es ds c q)
    (hm : M.Coherent) (hc : (M.graph.induce (P : Set α)).Connected) :
    w.verify P = true ↔ Possible es ds masks c q P :=
  hw.execute_iff hp hm hc (Nat.le_add_right _ _)

end Walker

end Planar.Tree
end

-- Planar.TreeGainAccess
section
/-!
# Access to the marked gain routine

The input shore need only be connected and proper. A successful call
supplies the endpoint and a sweep witnessing a strict improvement.
The caller is responsible for minimizing on this interval.
-/

namespace Planar.Stack.NameAccess
open Planar.Tree Planar.Tree.Medial

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {es : ∀ i, Demand.Edges (V i)}
    {ds : ∀ i, Demand.Charges (V i)} {c q : X → ℤ}

structure Gains (a : NameAccess x A P) (es : ∀ i, Demand.Edges (V i))
    (ds : ∀ i, Demand.Charges (V i)) (c q : X → ℤ) : Prop where
  test : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (S : ∀ j, Finset (N (arg j))) (U : ∀ j, Finset (V (arg j))),
    Can y (fun j => x (arg j)) → Can y (fun j => a.names.subsetCode (arg j) (S j)) →
    Can y (fun j => a.sites.subsetCode (arg j) (U j)) →
    (∀ j, (A (arg j)).Context (S j)) →
    (∀ j, ((M (arg j)).graph.induce (U j : Set (V (arg j)))).Connected) →
    (∀ j, U j ≠ Finset.univ) →
    Decides y (fun j => (Completion.model (es (arg j)) (ds (arg j))
      ((A (arg j)).masks (S j)) (c (arg j)) (U j)).Gain
        (· < Demand.cap (q (arg j))) (U j) Finset.univ)
  trace : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (S : ∀ j, Finset (N (arg j))) (U : ∀ j, Finset (V (arg j))),
    Can y (fun j => x (arg j)) → Can y (fun j => a.names.subsetCode (arg j) (S j)) →
    Can y (fun j => a.sites.subsetCode (arg j) (U j)) →
    (∀ j, (A (arg j)).Context (S j)) →
    (∀ j, ((M (arg j)).graph.induce (U j : Set (V (arg j)))).Connected) →
    (∀ j, U j ≠ Finset.univ) →
    (∀ j, (Completion.model (es (arg j)) (ds (arg j))
      ((A (arg j)).masks (S j)) (c (arg j)) (U j)).Gain
        (· < Demand.cap (q (arg j))) (U j) Finset.univ) →
    Produces y (fun j => prodCode (a.sites.subsetCode (arg j)) (pack (a.sites.stepCode (arg j))))
      (fun j zp =>
        let m := Completion.model (es (arg j)) (ds (arg j))
          ((A (arg j)).masks (S j)) (c (arg j)) (U j)
        m.Passage (U j) zp.1 zp.2 ∧ m.Under (· < Demand.cap (q (arg j))) zp.2 ∧
          m.price zp.1 < m.price (U j))

theorem Gains.pull (h : a.Gains es ds c q) (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    (a.pull arg hx).Gains (fun j => es (arg j)) (fun j => ds (arg j)) (c ∘ arg) (q ∘ arg) where
  test := by
    intro Z z f T U hy
    exact h.test (arg ∘ f) T U (hy.trans (hx.reindex f))
  trace := by
    intro Z z f T U hy
    exact h.trace (arg ∘ f) T U (hy.trans (hx.reindex f))

end Planar.Stack.NameAccess
end

-- Planar.TreeSweepCode
section
/-!
# Operations on encoded sweep passages

The space bound uses the number of sites. No bound on a list of all
subsets of the sites is needed.
-/

namespace Planar.Stack
open Planar.Tree Planar.Sweep

variable {X : Type} {x : X → Word} {V : X → Type}

theorem Can.packAppend {f : ∀ i, V i → Word} {p q : ∀ i, List (V i)}
    (hp : Can x (fun i => pack (f i) (p i))) (hq : Can x (fun i => pack (f i) (q i))) :
    Can x (fun i => pack (f i) (p i ++ q i)) :=
  (hp.append hq).congr (fun _ => (Pack.append ..).symm)

namespace Domain
variable (d : Domain x V) [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {p : ∀ i, List (Step (V i))} {U : ∀ i, Finset (V i)}

omit [∀ i, DecidableEq (V i)] in
open Planar.Stack.Bound in
theorem stepsSpace :
    ∃ b : Bound, ∀ i (l : List (Step (V i))), l.length ≤ Fintype.card (V i) →
      (pack (d.stepCode i) l).length ≤ b (x i).length := by
  obtain ⟨q,hq⟩ := d.subsetSpace
  obtain ⟨n,hn⟩ := d.count.unary_bound
  refine ⟨n * (2 * (2 * q + q + 1) + 1),?_⟩
  intro i l hl
  have he (e : Step (V i)) : (d.stepCode i e).length ≤
      2 * q (x i).length + q (x i).length + 1 := by
    simp only [stepCode,prodCode,length_pair]
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _ (hq i _)) (hq i _))
  exact (Pack.upper _ _ _ (fun e _ => he e)).trans
    (Nat.mul_le_mul_right _ (hl.trans (hn i)))

theorem reversePass (hp : Can x (fun i => pack (d.stepCode i) (p i))) :
    Can x (fun i => pack (d.stepCode i) (revPass (p i))) := by
  refine hp.reverseList.mapList d.stepCode (fun _ => revStep) ?_
  let l := fun i => (p i).reverse
  let a := fun e : Entry l => e.arg
  let z := d.pull a (Can.outer x d.stepCode l)
  have he : Can (entryWord x d.stepCode l) (fun u =>
      pair (d.subsetCode u.arg u.val.1) (d.subsetCode u.arg u.val.2)) :=
    Can.item x d.stepCode l
  have hr := z.compl (S := fun u : Entry l => u.val.2) he.snd
  have hl := z.compl (S := fun u : Entry l => u.val.1) he.fst
  exact hr.pair hl

omit [∀ i, Fintype (V i)] in
theorem projectPass {f : ∀ i, Finset (V i) → Finset (V i)}
    (hp : Can x (fun i => pack (d.stepCode i) (p i)))
    (hf : Uniform x d.subsetCode (fun i v => d.subsetCode i (f i v))) :
    Can x (fun i => pack (d.stepCode i) (project (f i) (p i))) := by
  let g := fun i (e : Step (V i)) =>
    if f i e.1 = f i e.2 then [] else [(f i e.1,f i e.2)]
  have he : Can (entryWord x d.stepCode p) (fun u =>
      pair (d.subsetCode u.arg u.val.1) (d.subsetCode u.arg u.val.2)) :=
    Can.item x d.stepCode p
  let a := fun e : Entry p => e.arg
  have hx := Can.outer x d.stepCode p
  have hu := hf.call a (fun u => u.val.1) hx he.fst
  have hv := hf.call a (fun u => u.val.2) hx he.snd
  have h := (d.pull a hx).eqSet (S := fun u : Entry p => f u.arg u.val.1)
    (T := fun u : Entry p => f u.arg u.val.2) hu hv
  have hg : Can (entryWord x d.stepCode p)
      (fun u => pack (d.stepCode u.arg) (g u.arg u.val)) := by
    apply (h.ite (Can.const _ []) ((hu.pair hv).pair (Can.const _ []))).congr
    intro e
    unfold g
    split <;> rfl
  apply (hp.flatMapList d.stepCode g hg).congr
  intro i
  induction p i with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons,project_cons]
    by_cases h : f i e.1 = f i e.2
    · simpa only [g,h,↓reduceIte,List.nil_append] using ih
    · simp only [g,h,↓reduceIte,List.cons_append,List.nil_append,Pack.cons]
      exact congrArg (pair _) ih

omit [∀ i, Fintype (V i)] in
theorem meetPass (hp : Can x (fun i => pack (d.stepCode i) (p i)))
    (hu : Can x (fun i => d.subsetCode i (U i))) :
    Can x (fun i => pack (d.stepCode i) (project (· ∩ U i) (p i))) := by
  apply d.projectPass hp
  apply Uniform.of_call
  intro Y y arg T hx ht
  exact (d.pull arg hx).inter ht (hx.trans (hu.reindex arg))

end Domain
end Planar.Stack
end

-- Planar.TreeLocalTables
section
/-!
# Boolean tables and tables of site masks on demand indices

All encodings depend solely on the two domain enumerations and names,
so accessing a value after pulling to a larger context uses the same
word.
-/

namespace Planar.Stack.Domain

open Planar.Sweep.Local
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I V : X → Type}
    (d : Domain x V) (e : Domain x I)

noncomputable def bitTable (i : X) (f : I i → Bool) :=
  e.table i (fun j => f j = true)

noncomputable def maskTable (i : X) (f : I i → Finset (V i)) :=
  e.arrayCode i (fun j => d.subsetCode i (f j))

theorem bitTable_inj (i : X) : Function.Injective (e.bitTable i) := by
  intro f g h
  have he : e.selected i (fun j => f j = true) = e.selected i (fun j => g j = true) :=
    Pack.injective (e.inj i) h
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [← e.mem_selected i (fun j => f j = true),he,e.mem_selected]

private theorem pack_eq {A : Type} (l : List A) {f g : A → Word}
    (h : pack f l = pack g l) : ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := pair_injective h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hb
    · exact ih hl a ha

theorem maskTable_inj (i : X) : Function.Injective (d.maskTable e i) := by
  intro f g h
  unfold maskTable arrayCode at h
  funext j
  exact d.subsetCode_injective i (pair_injective (pack_eq _ h _ (e.covers i j))).2

theorem bitTable_iff {f : ∀ i, I i → Bool} :
    Can x (fun i => e.bitTable i (f i)) ↔ Uniform x e.code (fun i j => [f i j]) := by
  change Can x (fun i => e.table i (fun j => f i j = true)) ↔
    Can e.bind (fun u => [f u.1 u.2])
  rw [e.table_iff]
  exact ⟨fun h => h.bit (fun _ => Iff.rfl),fun h => h.decides (fun _ => Iff.rfl)⟩

theorem maskTable_iff {f : ∀ i, I i → Finset (V i)} :
    Can x (fun i => d.maskTable e i (f i)) ↔
      Uniform x e.code (fun i j => d.subsetCode i (f i j)) :=
  e.array_iff

theorem bitMember [∀ i, DecidableEq (I i)] {S : ∀ i, Finset (I i)}
    (h : Can x (fun i => e.subsetCode i (S i))) :
    Can x (fun i => e.bitTable i (fun j => decide (j ∈ S i))) :=
  e.bitTable_iff.mpr (e.has h).decide

end Planar.Stack.Domain
end

-- Planar.TreeLocalBoundaryCode
section
/-!
# Uniform encoding of a screened boundary and its source
-/

namespace Planar.Stack.Domain

open Planar.Sweep Planar.Sweep.Local
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I V : X → Type}
    (d : Domain x V) (e : Domain x I)

noncomputable def boundaryCode (i : X) (b : Boundary (I i) (V i)) :=
  pair (e.bitTable i (fun j => (b j).1))
    (pair (e.bitTable i (fun j => (b j).2.isSome))
      (pair (d.maskTable e i (fun j => ((b j).2.getD (∅,∅)).1))
        (d.maskTable e i (fun j => ((b j).2.getD (∅,∅)).2))))

noncomputable def sourceCode (i : X) (a : Sweep.Filter.Source (V i) (I i)) :=
  pair (d.subsetCode i a.R)
    (pair (d.subsetCode i a.J)
      (pair (d.subsetCode i a.S)
        (pair (d.orderCode i a.active) (d.boundaryCode e i a.boundary))))

theorem boundaryCode_inj (i : X) : Function.Injective (d.boundaryCode e i) := by
  intro b c h
  obtain ⟨ht,h⟩ := pair_injective h
  obtain ⟨ho,h⟩ := pair_injective h
  obtain ⟨hp,hq⟩ := pair_injective h
  funext j
  refine Prod.ext (congrFun (e.bitTable_inj i ht) j) ?_
  have h₀ : (b j).2.isSome = (c j).2.isSome := congrFun (e.bitTable_inj i ho) j
  have h₁ : (b j).2.getD (∅,∅) = (c j).2.getD (∅,∅) :=
    Prod.ext (congrFun (d.maskTable_inj e i hp) j) (congrFun (d.maskTable_inj e i hq) j)
  generalize (b j).2 = u at *
  generalize (c j).2 = v at *
  cases u <;> cases v <;> simp_all only [Option.isSome_none,Option.isSome_some,
    Option.getD_some,Bool.false_eq_true,Bool.true_eq_false]

theorem boundary_iff {b : ∀ i, Boundary (I i) (V i)} :
    Can x (fun i => d.boundaryCode e i (b i)) ↔
      Uniform x e.code (fun i j => [(b i j).1]) ∧
      Uniform x e.code (fun i j => [(b i j).2.isSome]) ∧
      Uniform x e.code (fun i j => d.subsetCode i (((b i j).2.getD (∅,∅)).1)) ∧
      Uniform x e.code (fun i j => d.subsetCode i (((b i j).2.getD (∅,∅)).2)) := by
  unfold boundaryCode
  constructor
  · intro h
    exact ⟨e.bitTable_iff.mp h.fst,e.bitTable_iff.mp h.snd.fst,
      (d.maskTable_iff e).mp h.snd.snd.fst,(d.maskTable_iff e).mp h.snd.snd.snd⟩
  · rintro ⟨ht,ho,hp,hq⟩
    exact (e.bitTable_iff.mpr ht).pair ((e.bitTable_iff.mpr ho).pair
      (((d.maskTable_iff e).mpr hp).pair ((d.maskTable_iff e).mpr hq)))

theorem source_iff {a : ∀ i, Sweep.Filter.Source (V i) (I i)} :
    Can x (fun i => d.sourceCode e i (a i)) ↔
      Can x (fun i => d.subsetCode i (a i).R) ∧ Can x (fun i => d.subsetCode i (a i).J) ∧
      Can x (fun i => d.subsetCode i (a i).S) ∧ Can x (fun i => d.orderCode i (a i).active) ∧
      Can x (fun i => d.boundaryCode e i (a i).boundary) := by
  unfold sourceCode
  constructor
  · intro h
    exact ⟨h.fst,h.snd.fst,h.snd.snd.fst,h.snd.snd.snd.fst,h.snd.snd.snd.snd⟩
  · rintro ⟨hr,hj,hs,ha,hb⟩
    exact hr.pair (hj.pair (hs.pair (ha.pair hb)))

theorem sourceCode_inj (i : X) : Function.Injective (d.sourceCode e i) := by
  rintro ⟨r,j,s,l,b⟩ ⟨r',j',s',l',b'⟩ h
  obtain ⟨hr,h⟩ := pair_injective h
  obtain ⟨hj,h⟩ := pair_injective h
  obtain ⟨hs,h⟩ := pair_injective h
  obtain ⟨hl,hb⟩ := pair_injective h
  have er : r = r' := d.subsetCode_injective i hr
  have ej : j = j' := d.subsetCode_injective i hj
  have es : s = s' := d.subsetCode_injective i hs
  have el : l = l' := Pack.injective (d.subsetCode_injective i) hl
  have eb : b = b' := d.boundaryCode_inj e i hb
  rw [er,ej,es,el,eb]

end Planar.Stack.Domain
end

-- Planar.MachineBits
section
/-!
# Canonical binary words

Arithmetic uses least significant bits first, omitting high zeroes. A
normalizing right fold turns any padded bit string into this format.
-/

namespace Planar.Stack
variable {X : Type} {x w : X → Word} {u v z : X → Bool} {a b : X → ℕ}

theorem Can.bool₃ (hu : Can x (fun i => [u i])) (hv : Can x (fun i => [v i]))
    (hz : Can x (fun i => [z i])) (f : Bool → Bool → Bool → Bool) :
    Can x (fun i => [f (u i) (v i) (z i)]) := by
  apply (hu.ite (hv.bool₂ hz (f true)) (hv.bool₂ hz (f false))).congr
  intro i
  cases h : u i <;> rfl

theorem Can.digits (ha : Can x (fun i => unary (a i))) :
    Can x (fun i => (a i).bits) :=
  ha.binary.reverse.congr (fun _ => List.reverse_reverse _)

theorem Can.firstBit (ha : Can x (fun i => (a i).bits)) :
    Can x (fun i => [(a i).bodd]) := by
  apply (ha.test (fun b => b.getD false)).congr
  intro i
  rw [Nat.bodd_eq_bits_head]
  cases (a i).bits <;> rfl

theorem Can.bitShift (ha : Can x (fun i => (a i).bits)) :
    Can x (fun i => (a i).div2.bits) :=
  ha.tail.congr (fun _ => (Nat.div2_bits_eq_tail _).symm)

theorem bits_length_pos (n : ℕ) : 0 < n.bits.length ↔ 0 < n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h,List.length_cons]
    exact iff_of_true (Nat.succ_pos _) (Nat.pos_of_ne_zero (Nat.bit_ne_zero_iff.mpr h))

theorem Can.bitNonzero (ha : Can x (fun i => (a i).bits)) :
    Can x (fun i => [decide (0 < a i)]) := by
  apply (ha.test Option.isSome).congr
  intro i
  have e : (0 < a i) ↔ (a i).bits ≠ [] :=
    (bits_length_pos _).symm.trans List.length_pos_iff
  by_cases h : 0 < a i
  · rw [decide_eq_true h]
    have := e.mp h
    cases t : (a i).bits <;> simp_all
  · rw [decide_eq_false h,not_not.mp (mt e.mpr h)]
    rfl

theorem Can.writeBit (hu : Can x (fun i => [u i])) (ha : Can x (fun i => (a i).bits)) :
    Can x (fun i => (Nat.bit (u i) (a i)).bits) := by
  apply ((hu.bool₂ ha.bitNonzero (· || ·)).ite (hu.append ha) (Can.const _ [])).congr
  intro i
  by_cases h : a i = 0
  · rw [h]
    cases u i <;> rfl
  · rw [Nat.bits_append_bit _ _ (fun h' => (h h').elim)]
    simp [Nat.pos_of_ne_zero h]

namespace Column

def value (w : Word) (n : ℕ) := w.foldr Nat.bit n

theorem value_append (w : Word) (u : Bool) (n : ℕ) :
    value (w ++ [u]) n = value w (Nat.bit u n) := by
  simp [value]

theorem value_length (w : Word) (n : ℕ) :
    (value w n).bits.length ≤ w.length + n.bits.length := by
  induction w with
  | nil => simp [value]
  | cons h t ih =>
    change (Nat.bit h (value t n)).bits.length ≤ (h :: t).length + n.bits.length
    by_cases hz : Nat.bit h (value t n) = 0
    · simp [hz]
    · rw [Nat.bits_append_bit _ _ (Nat.bit_ne_zero_iff.mp hz),List.length_cons,List.length_cons]
      omega

end Column

theorem Can.normalizeBits (hw : Can x w) (ha : Can x (fun i => (a i).bits)) :
    Can x (fun i => (Column.value (w i) (a i)).bits) := by
  refine Can.foldRight (A := fun _ => Bool) hw.bits
    (fun i r => (Column.value r (a i)).bits) ha ?_ ?_
  · have h := Can.refl (fun e : FoldInput (A := fun _ => Bool) w =>
      Stack.pair (x e.arg) (Stack.pair [e.val] (Column.value e.rest (a e.arg)).bits))
    exact h.snd.fst.writeBit h.snd.snd
  · obtain ⟨p,hp⟩ := hw.length
    obtain ⟨q,hq⟩ := ha.length
    exact ⟨p+q,fun i l hl => (Column.value_length l (a i)).trans
      (Nat.add_le_add (hl.length_le.trans (hp i)) (hq i))⟩

end Planar.Stack
end

-- Planar.MachineBitSize
section
/-!
# Width of binary positional sums
-/

namespace Planar.Stack

theorem bits_length_le (n t : ℕ) : n.bits.length ≤ t ↔ n < 2^t := by
  induction n using Nat.binaryRec' generalizing t with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h,List.length_cons]
    cases t with
    | zero =>
      have hn := Nat.bit_ne_zero_iff.mpr h
      rw [pow_zero]
      omega
    | succ t =>
      rw [Nat.bit_lt_two_pow_succ_iff,Nat.succ_le_succ_iff,ih]

theorem bits_length_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length :=
  (bits_length_le _ _).mpr (h.trans_lt ((bits_length_le _ _).mp le_rfl))

theorem linear_bits_length {a b : ℤ} {t : ℕ}
    (ha : a.natAbs.bits.length ≤ t) (hb : b.natAbs.bits.length ≤ t) (r : ℕ) :
    (a + (r : ℤ)*b).natAbs.bits.length ≤ t + r + 1 := by
  have ha' := (bits_length_le _ _).mp ha
  have hb' := (bits_length_le _ _).mp hb
  have hr : r + 1 ≤ 2 ^ (r + 1) := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [pow_succ]
      omega
  apply (bits_length_le _ _).mpr
  rw [Nat.add_assoc,pow_add,Nat.mul_comm]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hr)
  apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.add_mul,one_mul,Nat.add_comm]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left r hb'.le) ha'

end Planar.Stack
end

-- Planar.MachineColumn
section
/-!
# Binary arithmetic by column

The loop consumes one digit from each operand, padding by zero once an
operand runs out. The local rule gives the output digit and the next
carry or borrow. There are no assumptions on the relative bit lengths.
-/

namespace Planar.Stack.Column

structure Args where
  a : ℕ
  b : ℕ
  c : Bool
  w : Word

def src (i : Args) := pair i.a.bits (pair i.b.bits (i.c :: i.w))

def more (i : Args) := decide (0 < i.a) || decide (0 < i.b)

abbrev Rule := Bool → Bool → Bool → Bool

def next (low carry : Rule) (i : Args) : Args where
  a := i.a.div2
  b := i.b.div2
  c := carry i.a.bodd i.b.bodd i.c
  w := i.w ++ [low i.a.bodd i.b.bodd i.c]

private theorem shorter (low carry : Rule) (i : Args) (h : more i = true) :
    (src (next low carry i)).length < (src i).length := by
  simp only [more,Bool.or_eq_true,decide_eq_true_eq] at h
  rw [← bits_length_pos i.a,← bits_length_pos i.b] at h
  simp only [src,next,length_pair,List.length_cons,List.length_append,List.length_nil,
    Nat.div2_bits_eq_tail,List.length_tail]
  omega

theorem process (low carry : Rule) (out : Args → Word)
    (inv : ∀ i, out (next low carry i) = out i)
    (done : Can (fun u : Bool × Word => u.1 :: u.2)
      (fun u => out ⟨0,0,u.1,u.2⟩)) : Can src out := by
  have h := Can.refl (fun i : Args => pair i.a.bits (pair i.b.bits (i.c :: i.w)))
  have ha := h.fst
  have hb := h.snd.fst
  have hc : Can src (fun i => [i.c]) := h.snd.snd.test (fun b => b.getD false)
  have gen := fun f : Rule => ha.firstBit.bool₃ hb.firstBit hc f
  have move : Can src (fun i => src (next low carry i)) :=
    ha.bitShift.pair (hb.bitShift.pair ((gen carry).append (h.snd.snd.tail.append (gen low))))
  have stop := h.snd.snd.trans (done.reindex fun i : Args => (i.c,i.w))
  have hg := ha.bitNonzero.bool₂ hb.bitNonzero (· || ·)
  apply Can.descend more (next low carry) (fun i => (src i).length) (fun i => (src i).length)
  · apply (hg.ite (move.cons true) (stop.cons false)).congr
    intro i
    change (if more i then true :: _ else false :: _) = _
    split
    · rfl
    next hn =>
      have hz : i.a = 0 ∧ i.b = 0 := by
        simp only [more,Bool.or_eq_true,decide_eq_true_eq] at hn
        omega
      cases i with
      | mk a b c w =>
        obtain ⟨rfl,rfl⟩ : a = 0 ∧ b = 0 := hz
        rfl
  · exact shorter low carry
  · exact fun i hi => (shorter low carry i hi).le
  · exact fun i _ => inv i
  · exact fun _ => le_rfl
  · exact ⟨Bound.size + Bound.size,fun _ => le_rfl⟩

end Planar.Stack.Column
end

-- Planar.MachineBinaryAdd
section
/-!
# Binary addition and truncated subtraction
-/

namespace Planar.Stack.Column

def addLow (a b c : Bool) := (a.toNat + b.toNat + c.toNat).bodd
def carry (a b c : Bool) := decide (2 ≤ a.toNat + b.toNat + c.toNat)

def total (i : Args) := i.a + i.b + i.c.toNat

theorem add_column (i : Args) :
    total i = Nat.bit (addLow i.a.bodd i.b.bodd i.c) (total (next addLow carry i)) := by
  have ha := Nat.bodd_add_div2 i.a
  have hb := Nat.bodd_add_div2 i.b
  simp only [Nat.bit_val,total,next]
  cases h₁ : i.a.bodd <;> cases h₂ : i.b.bodd <;> cases i.c <;>
    rw [h₁] at ha <;> rw [h₂] at hb <;>
    simp [carry,addLow] at * <;> omega

theorem add : Can src (fun i => (value i.w (total i)).bits) := by
  apply process addLow carry
  · intro i
    change (value (i.w ++ [_]) _).bits = _
    rw [value_append,← add_column]
  · have h := Can.refl (fun u : Bool × Word => u.1 :: u.2)
    have hc : Can (fun u : Bool × Word => u.1 :: u.2) (fun u => [u.1]) :=
      h.test (fun b => b.getD false)
    have ht := hc.writeBit (a := fun _ => 0) (Can.const _ [])
    apply (h.tail.normalizeBits ht).congr
    rintro ⟨(_|_),_⟩ <;> rfl

def subLow (a b c : Bool) := (a.toNat + 2 - b.toNat - c.toNat).bodd
def borrow (a b c : Bool) := decide (a.toNat < b.toNat + c.toNat)

def need (i : Args) := i.b + i.c.toNat

theorem sub_column (i : Args) :
    i.a + 2 * need (next subLow borrow i) =
      need i + Nat.bit (subLow i.a.bodd i.b.bodd i.c) i.a.div2 := by
  have ha := Nat.bodd_add_div2 i.a
  have hb := Nat.bodd_add_div2 i.b
  simp only [Nat.bit_val,need,next]
  cases h₁ : i.a.bodd <;> cases h₂ : i.b.bodd <;> cases i.c <;>
    rw [h₁] at ha <;> rw [h₂] at hb <;>
    simp [borrow,subLow] at * <;> omega

def diff (i : Args) :=
  if need i ≤ i.a then (value i.w (i.a - need i)).bits else []

theorem sub : Can src diff := by
  apply process subLow borrow
  · intro i
    have h := sub_column i
    rw [Nat.bit_val] at h
    have hl : (subLow i.a.bodd i.b.bodd i.c).toNat ≤ 1 := by cases subLow i.a.bodd i.b.bodd i.c <;> decide
    unfold diff
    change (if need (next subLow borrow i) ≤ i.a.div2 then
      (value (i.w ++ [subLow i.a.bodd i.b.bodd i.c])
        (i.a.div2 - need (next subLow borrow i))).bits else []) = _
    split <;> split
    · rw [value_append]
      congr 2
      rw [Nat.bit_val]
      omega
    · omega
    · omega
    · rfl
  · have h := Can.refl (fun u : Bool × Word => u.1 :: u.2)
    have hc : Can (fun u : Bool × Word => u.1 :: u.2) (fun u => [u.1]) :=
      h.test (fun b => b.getD false)
    apply (hc.ite (Can.const _ []) (h.tail.normalizeBits (a := fun _ => 0)
      (Can.const _ []))).congr
    rintro ⟨(_|_),_⟩ <;> rfl

end Planar.Stack.Column

namespace Planar.Stack.Can
variable {X : Type} {x : X → Word} {a b : X → ℕ}

theorem bitAdd (ha : Can x (fun i => (a i).bits)) (hb : Can x (fun i => (b i).bits)) :
    Can x (fun i => (a i + b i).bits) :=
  (ha.pair (hb.pair (Can.const x [false]))).trans
    (Column.add.reindex (fun i => ⟨a i,b i,false,[]⟩))

theorem bitSub (ha : Can x (fun i => (a i).bits)) (hb : Can x (fun i => (b i).bits)) :
    Can x (fun i => (a i - b i).bits) := by
  apply (ha.pair (hb.pair (Can.const x [false]))).trans
  apply (Column.sub.reindex (fun i => ⟨a i,b i,false,[]⟩)).congr
  intro i
  change (if b i ≤ a i then (a i - b i).bits else []) = (a i - b i).bits
  by_cases h : b i ≤ a i
  · rw [if_pos h]
  · rw [if_neg h,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h),Nat.zero_bits]

end Planar.Stack.Can
end

-- Planar.MachineInteger
section
/-!
# Exact binary integers

An integer is coded by its positive and negative parts. Addition,
subtraction and order work on the bit strings themselves, including for
perturbations whose numerical value is exponentially large.
-/

namespace Planar.Stack
variable {X : Type} {x : X → Word} {a b : X → ℤ}

def wide (v : ℤ) := pair v.toNat.bits (-v).toNat.bits

namespace Can

theorem wideNat {n : X → ℕ} (h : Can x (fun i => unary (n i))) :
    Can x (fun i => wide (n i)) := by
  apply (h.digits.pair (Can.const x [])).congr
  intro i
  simp [wide]

theorem wideNeg (ha : Can x (fun i => wide (a i))) :
    Can x (fun i => wide (-a i)) := by
  unfold wide at ha
  exact (ha.snd.pair ha.fst).congr (by intro i; simp [wide])

theorem wideAdd (ha : Can x (fun i => wide (a i))) (hb : Can x (fun i => wide (b i))) :
    Can x (fun i => wide (a i + b i)) := by
  unfold wide at ha hb
  have hp := ha.fst.bitAdd hb.fst
  have hn := ha.snd.bitAdd hb.snd
  apply ((hp.bitSub hn).pair (hn.bitSub hp)).congr
  intro i
  unfold wide
  have e₁ : (a i).toNat + (b i).toNat - ((-a i).toNat + (-b i).toNat) =
      (a i + b i).toNat := by omega
  have e₂ : (-a i).toNat + (-b i).toNat - ((a i).toNat + (b i).toNat) =
      (-(a i + b i)).toNat := by omega
  rw [e₁,e₂]

theorem wideSub (ha : Can x (fun i => wide (a i))) (hb : Can x (fun i => wide (b i))) :
    Can x (fun i => wide (a i - b i)) :=
  ha.wideAdd hb.wideNeg

theorem wideScale (ha : Can x (fun i => wide (a i))) (r : ℕ) :
    Can x (fun i => wide ((r : ℤ) * a i)) := by
  induction r with
  | zero => simpa only [Nat.cast_zero,zero_mul] using (Can.const x (wide 0))
  | succ r ih => simpa only [Nat.cast_succ,add_mul,one_mul] using ih.wideAdd ha

theorem wideLt (ha : Can x (fun i => wide (a i))) (hb : Can x (fun i => wide (b i))) :
    Decides x (fun i => a i < b i) := by
  have h := hb.wideSub ha
  unfold wide at h
  exact h.fst.bitNonzero.decides fun i => by rw [decide_eq_true_eq]; omega

theorem wideLe (ha : Can x (fun i => wide (a i))) (hb : Can x (fun i => wide (b i))) :
    Decides x (fun i => a i ≤ b i) :=
  (hb.wideLt ha).neg.congr fun _ => not_lt

theorem wideEq (ha : Can x (fun i => wide (a i))) (hb : Can x (fun i => wide (b i))) :
    Decides x (fun i => a i = b i) :=
  ((ha.wideLe hb).and (hb.wideLe ha)).congr fun _ => le_antisymm_iff.symm

end Can
end Planar.Stack
end

-- Planar.MachinePlace
section
/-!
# Positional sums without numerical expansion

Each digit may itself be a signed binary integer of polynomial bit
length. A fixed radix adds only a constant number of bits per item.
Radix one gives arbitrary signed sums.
-/

namespace Planar.Stack
open Planar.Demand Planar.Stack.Bound
variable {X α : Type} {x : X → Word} {A : X → Type}
    {f : ∀ i, A i → Word} {l : ∀ i, List (A i)} {digit : ∀ i, A i → ℤ}

theorem wide_width (a : ℤ) :
    a.natAbs.bits.length ≤ (wide a).length ∧ (wide a).length ≤ 3*a.natAbs.bits.length + 1 := by
  have hp := bits_length_mono (show a.toNat ≤ a.natAbs by omega)
  have hn := bits_length_mono (show (-a).toNat ≤ a.natAbs by omega)
  simp only [wide,length_pair]
  rcases le_total a 0 with h|h
  · have := bits_length_mono (show a.natAbs ≤ (-a).toNat by omega)
    omega
  · have := bits_length_mono (show a.natAbs ≤ a.toNat by omega)
    omega

theorem place_width (r : ℕ) {d : α → ℤ} {s : List α} {k : ℕ}
    (hd : ∀ a ∈ s, (wide (d a)).length ≤ k) :
    (place r s d).natAbs.bits.length ≤ k + (r+1)*s.length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ht := ih (fun b hb => hd b (.tail _ hb))
    have ha := (wide_width (d a)).1.trans (hd a (.head _))
    rw [place_cons,List.length_cons,Nat.mul_succ]
    exact (linear_bits_length (le_trans ha (Nat.le_add_right _ _)) ht r).trans (by omega)

theorem Can.place (hl : Can x (fun i => pack (f i) (l i))) (r : ℕ)
    (hd : Can (entryWord x f l) (fun u => wide (digit u.arg u.val))) :
    Can x (fun i => wide (Demand.place r (l i) (digit i))) := by
  refine hl.foldRight (fun i s => wide (Demand.place r s (digit i)))
    (Can.const _ (wide 0)) ?_ ?_
  · have h := Can.refl (fun u : FoldInput l => Stack.pair (x u.arg)
      (Stack.pair (f u.arg u.val) (wide (Demand.place r u.rest (digit u.arg)))))
    have ha := (h.fst.pair h.snd.fst).trans (hd.reindex (fun u : FoldInput l =>
      ⟨u.arg,u.val,u.mem⟩))
    exact ha.wideAdd (h.snd.snd.wideScale r)
  · obtain ⟨p,hp⟩ := hl.length
    obtain ⟨q,hq⟩ := hd.length
    let b := q.comp (2 * size + p + 1)
    refine ⟨3 * (b + Bound.const (r+1) * p) + 1,?_⟩
    intro i s h
    have hc (a) (ha : a ∈ s) : (wide (digit i a)).length ≤ b (x i).length := by
      have hm := h.subset ha
      apply (hq ⟨i,a,hm⟩).trans
      simp only [entryWord,length_pair,b,eval_comp,eval_add,eval_mul,eval_size,eval_num]
      exact q.mono (Nat.succ_le_succ (Nat.add_le_add_left
        ((Pack.member _ hm).trans (hp i)) _))
    have hn := h.length_le.trans ((Pack.length_le _ _).trans (hp i))
    have hu := (place_width r hc).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _)
    exact (wide_width _).2.trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ hu))

theorem Can.wideSum (hl : Can x (fun i => pack (f i) (l i)))
    (hd : Can (entryWord x f l) (fun u => wide (digit u.arg u.val))) :
    Can x (fun i => wide ((l i).map (digit i)).sum) := by
  apply (hl.place 1 hd).congr
  intro i
  have h (s : List (A i)) : Demand.place 1 s (digit i) = (s.map (digit i)).sum := by
    induction s <;> simp [*]
  rw [Nat.cast_one,h]

end Planar.Stack
end

-- Planar.MachineLex
section
/-!
# Refined and signed prices as tuples of binary integers
-/

namespace Planar.Stack
open Planar.Demand

def refCode (v : Refined) := pair (wide (ofLex v).1) (wide (ofLex v).2)
def signCode (v : Signed) := pair (refCode (ofLex v).1) (wide (ofLex v).2)

theorem bits_injective : Function.Injective Nat.bits := by
  have inv (n : ℕ) : Column.value n.bits 0 = n := by
    induction n using Nat.binaryRec' with
    | zero => rfl
    | bit b n h ih =>
      rw [Nat.bits_append_bit _ _ h]
      change Nat.bit b (Column.value n.bits 0) = _
      rw [ih]
  exact Function.LeftInverse.injective (f := Nat.bits) (g := fun w => Column.value w 0) inv

theorem wide_injective : Function.Injective wide := by
  intro a b h
  obtain ⟨hp,hn⟩ := pair_injective h
  have := bits_injective hp
  have := bits_injective hn
  omega

theorem ref_injective : Function.Injective refCode := by
  intro a b h
  obtain ⟨hp,hn⟩ := pair_injective h
  exact congrArg toLex (Prod.ext (wide_injective hp) (wide_injective hn))

theorem sign_injective : Function.Injective signCode := by
  intro a b h
  obtain ⟨hp,hn⟩ := pair_injective h
  exact congrArg toLex (Prod.ext (ref_injective hp) (wide_injective hn))

namespace Can

variable {X : Type} {x : X → Word} {a b : X → Refined} {s t : X → Signed}

theorem refLt (ha : Can x (fun i => refCode (a i))) (hb : Can x (fun i => refCode (b i))) :
    Decides x (fun i => a i < b i) := by
  unfold refCode at ha hb
  exact ((ha.fst.wideLt hb.fst).or ((ha.fst.wideEq hb.fst).and (ha.snd.wideLt hb.snd))).congr
    fun i => (Prod.Lex.toLex_lt_toLex (x := ofLex (a i)) (y := ofLex (b i))).symm

theorem refLe (ha : Can x (fun i => refCode (a i))) (hb : Can x (fun i => refCode (b i))) :
    Decides x (fun i => a i ≤ b i) :=
  (hb.refLt ha).neg.congr fun _ => not_lt

theorem refEq (ha : Can x (fun i => refCode (a i))) (hb : Can x (fun i => refCode (b i))) :
    Decides x (fun i => a i = b i) :=
  (ha.eq hb).decides fun _ => by simp [ref_injective.eq_iff]

theorem refAdd (ha : Can x (fun i => refCode (a i))) (hb : Can x (fun i => refCode (b i))) :
    Can x (fun i => refCode (a i + b i)) := by
  unfold refCode at ha hb
  exact (ha.fst.wideAdd hb.fst).pair (ha.snd.wideAdd hb.snd)

theorem refSub (ha : Can x (fun i => refCode (a i))) (hb : Can x (fun i => refCode (b i))) :
    Can x (fun i => refCode (a i - b i)) := by
  unfold refCode at ha hb
  exact (ha.fst.wideSub hb.fst).pair (ha.snd.wideSub hb.snd)

theorem signLt (hs : Can x (fun i => signCode (s i))) (ht : Can x (fun i => signCode (t i))) :
    Decides x (fun i => s i < t i) := by
  unfold signCode at hs ht
  exact ((hs.fst.refLt ht.fst).or ((hs.fst.refEq ht.fst).and (hs.snd.wideLt ht.snd))).congr
    fun i => (Prod.Lex.toLex_lt_toLex (x := ofLex (s i)) (y := ofLex (t i))).symm

theorem signLe (hs : Can x (fun i => signCode (s i))) (ht : Can x (fun i => signCode (t i))) :
    Decides x (fun i => s i ≤ t i) :=
  (ht.signLt hs).neg.congr fun _ => not_lt

theorem signEq (hs : Can x (fun i => signCode (s i))) (ht : Can x (fun i => signCode (t i))) :
    Decides x (fun i => s i = t i) :=
  (hs.eq ht).decides fun _ => by simp [sign_injective.eq_iff]

theorem signAdd (hs : Can x (fun i => signCode (s i))) (ht : Can x (fun i => signCode (t i))) :
    Can x (fun i => signCode (s i + t i)) := by
  unfold signCode at hs ht
  exact (hs.fst.refAdd ht.fst).pair (hs.snd.wideAdd ht.snd)

theorem signSub (hs : Can x (fun i => signCode (s i))) (ht : Can x (fun i => signCode (t i))) :
    Can x (fun i => signCode (s i - t i)) := by
  unfold signCode at hs ht
  exact (hs.fst.refSub ht.fst).pair (hs.snd.wideSub ht.snd)

end Can
end Planar.Stack
end

-- Planar.MachineStepPrice
section
/-!
# Computing a step price

The cut price on a stationary step and the price of an actual move use
the same pass over the demand list. An edge contributes one hexadecimal
digit, and each signed site contributes one ternary digit.
-/

namespace Planar.Stack
open Planar.Demand
variable {X : Type} {x : X → Word} {A : X → Type}
    {S T D : ∀ i, Finset (A i)} {P : X → Prop}

theorem Decides.wideBit [∀ i, Decidable (P i)] (h : Decides x P) :
    Can x (fun i => wide (Demand.bit (P i))) := by
  apply (h.ite (Can.const x (wide 1)) (Can.const x (wide 0))).congr
  intro i
  by_cases hp : P i <;> simp [Demand.bit,hp]

variable (d : Domain x A)

theorem Domain.splitBits (hd : Can x (fun i => d.subsetCode i (D i)))
    (hs : Can x (fun i => d.subsetCode i (S i))) : Decides x (fun i => Split (D i) (S i)) :=
  (d.ex (fun i v => v ∈ D i ∧ v ∈ S i) ((d.has hd).and (d.has hs))).and
    (d.ex (fun i v => v ∈ D i ∧ v ∉ S i) ((d.has hd).and (d.has hs).neg))

theorem Domain.pays (hd : Can x (fun i => d.subsetCode i (D i)))
    (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) : Decides x (fun i => Pays (D i) (S i) (T i)) :=
  (d.splitBits hd hs).or (d.splitBits hd ht)

variable [∀ i, DecidableEq (A i)] {v : ∀ i, A i} {s : X → Bool}

theorem Domain.wideDigit (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i)))
    (hv : Can x (fun i => d.code i (v i))) (hb : Can x (fun i => [s i])) :
    Can x (fun i => wide (digit (s i) (S i) (T i) (v i))) := by
  have one := Can.const x (wide 1)
  have zero := Can.const x (wide 0)
  apply ((d.member hs hv).ite (hb.ite one zero)
    ((d.member ht hv).ite (Can.const x (wide 2)) (hb.ite zero one))).congr
  intro i
  by_cases hm : v i ∈ S i <;> by_cases hn : v i ∈ T i <;> cases s i <;> simp [digit,hm,hn]

namespace Cut.Hyper
variable {ds : ∀ i, Charges (A i)} {es : ∀ i, Edges (A i)} {l : ∀ i, List (A i)}

set_option maxHeartbeats 600000 in
theorem wideCost (hd : Can x (fun i => pack (demandCode d i) (ds i)))
    (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) :
    Can x (fun i => wide (Demand.cost (ds i) (S i) (T i))) := by
  let f := demandCode d
  let e := d.pull (fun u : Entry ds => u.arg) (Can.outer x f ds)
  have hc := Can.item x f ds
  unfold f demandCode prodCode at hc
  have hp := e.pays (D := fun u : Entry ds => u.val.1) (S := fun u : Entry ds => S u.arg) (T := fun u : Entry ds => T u.arg)
    hc.fst (hs.inEntry f ds) (ht.inEntry f ds)
  apply hd.wideSum (digit := fun i z => (z.2 : ℤ) * fee z.1 (S i) (T i))
  apply (hp.ite hc.snd.wideNat (Can.const _ (wide 0))).congr
  intro u
  by_cases h : Pays u.val.1 (S u.arg) (T u.arg) <;> simp [fee,Demand.bit,h]

set_option maxHeartbeats 600000 in
theorem wideEdges (he : Can x (fun i => pack (edgeCode d i) (es i)))
    (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) :
    Can x (fun i => wide (Demand.edgeCode (es i) (S i) (T i))) := by
  let f := edgeCode d
  let e := d.pull (fun u : Entry es => u.arg) (Can.outer x f es)
  have hc := Can.item x f es
  unfold f edgeCode prodCode at hc
  have hl := e.insert (a := fun u : Entry es => u.val.1) hc.fst (e.singleton (a := fun u : Entry es => u.val.2) hc.snd)
  apply he.place (digit := fun i => edgeFee (S i) (T i)) 16
  exact (e.pays (D := fun u : Entry es => {u.val.1,u.val.2}) (S := fun u : Entry es => S u.arg) (T := fun u : Entry es => T u.arg)
    hl (hs.inEntry f es) (ht.inEntry f es)).wideBit

set_option maxHeartbeats 600000 in
theorem wideSites (hl : Can x (fun i => pack (d.code i) (l i)))
    (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) (hb : Can x (fun i => [s i])) :
    Can x (fun i => wide (siteCode (l i) (s i) (S i) (T i))) := by
  let e := d.pull (fun u : Entry l => u.arg) (Can.outer x d.code l)
  apply hl.place (digit := fun i => digit (s i) (S i) (T i)) 3
  exact e.wideDigit (S := fun u : Entry l => S u.arg) (T := fun u : Entry l => T u.arg)
    (v := fun u : Entry l => u.val) (s := fun u : Entry l => s u.arg) (hs.inEntry d.code l) (ht.inEntry d.code l)
      (Can.item x d.code l) (hb.inEntry d.code l)

set_option maxHeartbeats 600000 in
theorem refinedStep (hd : Can x (fun i => pack (demandCode d i) (ds i)))
    (he : Can x (fun i => pack (edgeCode d i) (es i)))
    (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) (p : ∀ i, Finset (A i) → Prop) :
    Can x (fun i => refCode ((refined (ds i) (es i) (p i)).step (S i) (T i))) :=
  (wideCost d hd hs ht).pair (wideEdges d he hs ht)

set_option maxHeartbeats 600000 in
theorem signedStep (hd : Can x (fun i => pack (demandCode d i) (ds i)))
    (he : Can x (fun i => pack (edgeCode d i) (es i)))
    (hl : Can x (fun i => pack (d.code i) (l i))) (hb : Can x (fun i => [s i]))
    (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) (p : ∀ i, Finset (A i) → Prop) :
    Can x (fun i => signCode ((make (ds i) (es i) (p i) (l i) (s i)).step (S i) (T i))) :=
  (refinedStep d hd he hs ht p).pair (wideSites d hl hs ht hb)

end Cut.Hyper
end Planar.Stack
end

-- Planar.SweepIncidenceExtrema
section
/-!
# Change of a demand under one unit increment

The maximizing arguments remain responsible for the upper end after
a binary increment. The minimizing arguments control the lower end.
This gives two one-sided cut charges for each demand.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

def high (D : Finset α) (f : α → ℤ) := D.filter (fun x => ∀ y ∈ D, f y ≤ f x)
def low (D : Finset α) (f : α → ℤ) := high D (-f)

@[simp] theorem mem_high : x ∈ high D f ↔ x ∈ D ∧ ∀ y ∈ D, f y ≤ f x :=
  mem_filter

@[simp] theorem mem_low : x ∈ low D f ↔ x ∈ D ∧ ∀ y ∈ D, f x ≤ f y := by
  simp [low]

theorem osc_extrema (hx : x ∈ high D f) (hy : y ∈ low D f) :
    osc D f = f x - f y := by
  obtain ⟨hx,h₁⟩ := mem_high.mp hx
  obtain ⟨hy,h₂⟩ := mem_low.mp hy
  exact le_antisymm (osc_le (sub_nonneg.mpr (h₁ _ hy)) (fun _ ha _ hb =>
    sub_le_sub (h₁ _ ha) (h₂ _ hb))) (sub_le_osc hx hy f)

variable [DecidableEq α]

def hit (D X : Finset α) : ℤ := bit (∃ x ∈ D, x ∈ X)
def miss (D X : Finset α) : ℤ := bit (∃ x ∈ D, x ∉ X)

theorem high_increment (h : D.Nonempty) (f : α → ℤ) (X : Finset α) :
    ∃ x ∈ high D f, x ∈ high D (f + ind X) ∧ ind X x = hit (high D f) X := by
  by_cases hh : ∃ a ∈ high D f, a ∈ X
  · obtain ⟨x,hx,hx'⟩ := hh
    refine ⟨x,hx,mem_high.mpr ⟨(mem_high.mp hx).1,?_⟩,?_⟩
    · intro y hy
      have := (mem_high.mp hx).2 y hy
      have := ind_bounds X y
      have he : ind X x = 1 := by simp [ind,bit,hx']
      simp only [Pi.add_apply]
      omega
    · have he : ∃ a ∈ high D f, a ∈ X := ⟨x,hx,hx'⟩
      simp only [ind,hit,bit,he,hx',ite_true]
  · obtain ⟨x,hx,hmax⟩ := exists_max_image D f h
    have hhx : x ∈ high D f := mem_high.mpr ⟨hx,hmax⟩
    have hx' : x ∉ X := fun h => hh ⟨x,hhx,h⟩
    refine ⟨x,hhx,mem_high.mpr ⟨hx,?_⟩,bit_eq.mpr (iff_of_false hx' hh)⟩
    intro y hy
    have hm := hmax y hy
    by_cases he : f y = f x
    · have hy' : y ∉ X := fun h => hh ⟨y,mem_high.mpr ⟨hy,fun z hz =>
        (hmax z hz).trans_eq he.symm⟩,h⟩
      simp [ind,bit,hx',hy',he]
    · have := ind_bounds X x
      have := ind_bounds X y
      simp only [Pi.add_apply]
      omega

variable [Fintype α]

theorem ind_compl (X : Finset α) (x : α) : ind Xᶜ x = 1 - ind X x := by
  by_cases h : x ∈ X <;> simp [ind,bit,h]

theorem low_increment (h : D.Nonempty) (f : α → ℤ) (X : Finset α) :
    ∃ x ∈ low D f, x ∈ low D (f + ind X) ∧ ind X x = 1 - miss (low D f) X := by
  obtain ⟨x,hx,hh,he⟩ := high_increment h (-f) Xᶜ
  have hm : hit (high D (-f)) Xᶜ = miss (low D f) X := by
    apply bit_eq.mpr
    simp only [low,mem_compl]
  rw [ind_compl,hm] at he
  refine ⟨x,hx,mem_low.mpr ⟨(mem_high.mp hx).1,?_⟩,by omega⟩
  intro y hy
  have := (mem_high.mp hh).2 y hy
  simp only [Pi.add_apply,Pi.neg_apply,ind_compl] at this ⊢
  omega

def increment (D : Finset α) (f : α → ℤ) (X : Finset α) :=
  hit (high D f) X + miss (low D f) X

theorem osc_increment (D : Finset α) (f : α → ℤ) (X : Finset α) :
    osc D (f + ind X) + bit D.Nonempty = osc D f + increment D f X := by
  rcases D.eq_empty_or_nonempty with rfl|hn
  · simp [increment,hit,miss,bit,high,low]
  obtain ⟨x,hx,hx',he⟩ := high_increment hn f X
  obtain ⟨y,hy,hy',hh⟩ := low_increment hn f X
  have h₁ : bit D.Nonempty = 1 := by simp [bit,hn]
  rw [osc_extrema hx hy,osc_extrema hx' hy',h₁,increment]
  simp only [Pi.add_apply]
  omega

end Planar.Sweep.Incidence
end

-- Planar.MachineBoxCharge
section
/-!
# Cut charges for a box increment

For each incidence label take the maximizing and minimizing supports.
The first test asks whether both charges can be avoided. If they cannot,
the second asks whether at least one charge can be avoided. Each test
amounts to a family of implications.
-/

namespace Planar.Stack.Cut.Hyper.Box
open Planar.Sweep.Incidence
open scoped Classical
variable {V A : Type} {n : ℕ}

abbrev Pairing (V : Type) := Finset V × Finset V

def preferences (l : List (Pairing V)) : List (Pairing V × Bool) :=
  l.flatMap fun p => [(p,false),(p,true)]

def single (h l : Finset V) (u v : Node V n) : Prop :=
  ∃ x ∈ h, ∃ y ∈ l, (u,v) = (site x,site y)

def both (h l : Finset V) (u v : Node V n) : Prop :=
  (∃ x ∈ h, (u,v) = (site x,sink)) ∨
  (∃ y ∈ l, (u,v) = (source,site y))

def test (p : Pairing V × Bool) (u v : Node V n) : Prop :=
  if p.2 then both p.1.1 p.1.2 u v else single p.1.1 p.1.2 u v

def bills (t : ℕ) (p : Pairing V) : List (Bill V) :=
  List.replicate t ⟨p.1,false,true⟩ ++ List.replicate t ⟨p.2,true,false⟩

def expand (ord fac : List (Pairing V)) (t : ℕ) :=
  ord.flatMap (bills t) ++ fac.flatMap (bills 1)

variable [DecidableEq V]

def charge (X : Finset V) (p : Pairing V) : ℤ := hit p.1 X + miss p.2 X

theorem cost_bills (t : ℕ) (p : Pairing V) (X : Finset V) :
    total (bills t p) X = t * charge X p := by
  simp [bills,total_append,total_replicate,mul_add,charge,hit,miss,
    Demand.bit,Bill.fee,bit,Bill.Hit,Bill.Miss]

def flag (X : Finset V) (p : Pairing V × Bool) : ℤ :=
  if p.2 then Demand.bit (0 < charge X p.1) else Demand.bit (1 < charge X p.1)

theorem charge_bounds (X : Finset V) (p : Pairing V) :
    0 ≤ charge X p ∧ charge X p ≤ 2 := by
  unfold charge hit miss
  have := Demand.bit_bounds (∃ x ∈ p.1, x ∈ X)
  have := Demand.bit_bounds (∃ x ∈ p.2, x ∉ X)
  omega

variable [Fintype V] {P : Node V n → Prop}

theorem respects_single (h l : Finset V) :
    Respects (single h l) P ↔ charge (decode P) (h,l) ≤ 1 := by
  have he : Respects (single h l) P ↔
      ¬((∃ x ∈ h, P (site x)) ∧ ∃ y ∈ l, ¬ P (site y)) := by
    constructor
    · rintro hr ⟨⟨x,hx,hp⟩,y,hy,hn⟩
      exact hn (hr _ _ ⟨x,hx,y,hy,rfl⟩ hp)
    · rintro hh u v ⟨x,hx,y,hy,he⟩ hu
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      by_contra hn
      exact hh ⟨⟨x,hx,hu⟩,y,hy,hn⟩
  rw [he]
  by_cases hh : ∃ x ∈ h, P (site x) <;> by_cases hl : ∃ y ∈ l, ¬ P (site y) <;>
    simp [charge,hit,miss,Demand.bit,hh,hl]

theorem respects_both (h l : Finset V) (hp : P source ∧ ¬ P sink) :
    Respects (both h l) P ↔ charge (decode P) (h,l) ≤ 0 := by
  have he : Respects (both h l) P ↔
      ¬((∃ x ∈ h, P (site x)) ∨ ∃ y ∈ l, ¬ P (site y)) := by
    constructor
    · rintro hr (⟨x,hx,hp'⟩ | ⟨y,hy,hn⟩)
      · exact hp.2 (hr _ _ (.inl ⟨x,hx,rfl⟩) hp')
      · exact hn (hr _ _ (.inr ⟨y,hy,rfl⟩) hp.1)
    · rintro hh u v (⟨x,hx,he⟩|⟨x,hx,he⟩) hu <;>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      · exact False.elim (hh (.inl ⟨x,hx,hu⟩))
      · by_contra hn
        exact hh (.inr ⟨x,hx,hn⟩)
  rw [he]
  by_cases hh : ∃ x ∈ h, P (site x) <;> by_cases hl : ∃ y ∈ l, ¬ P (site y) <;>
    simp [charge,hit,miss,Demand.bit,hh,hl]

theorem loss_test (p : Pairing V × Bool) (hp : P source ∧ ¬ P sink) :
    loss (test p) P = flag (decode P) p := by
  obtain ⟨⟨h,l⟩,b⟩ := p
  cases b
  · change loss (single h l) P = Demand.bit (1 < charge (decode P) (h,l))
    rw [loss,respects_single,Demand.bit]
    split <;> split <;> omega
  · change loss (both h l) P = Demand.bit (0 < charge (decode P) (h,l))
    rw [loss,respects_both _ _ hp,Demand.bit]
    split <;> split <;> omega

end Planar.Stack.Cut.Hyper.Box
end

-- Planar.MachineBoxKey
section
/-!
# Exact comparison of the two incidence objectives

The three possible totals 0,1,2 at a demand are encoded by pairs of
binary preference flags. Reading those flags at radix four gives the
same order as reading each original demand at radix sixteen.
-/

namespace Planar.Stack.Cut.Hyper.Box
open Planar.Sweep.Incidence
open scoped Classical
variable {V A : Type} {n : ℕ}
variable [DecidableEq V]

open Planar.Sweep

def score (l : List (Pairing V)) (X : Finset V) :=
  Demand.place 4 (preferences l) (flag X)

private theorem flags (p : Pairing V) (X : Finset V) :
    (charge X p = 0 ∧ flag X (p,false) = 0 ∧ flag X (p,true) = 0) ∨
    (charge X p = 1 ∧ flag X (p,false) = 0 ∧ flag X (p,true) = 1) ∨
    (charge X p = 2 ∧ flag X (p,false) = 1 ∧ flag X (p,true) = 1) := by
  have := charge_bounds X p
  have he : charge X p = 0 ∨ charge X p = 1 ∨ charge X p = 2 := by omega
  rcases he with he | he | he <;> simp [flag,Demand.bit,he]

theorem score_iff (l : List (Pairing V)) (X Y : Finset V) :
    score l X ≤ score l Y ↔ Demand.place 16 l (charge X) ≤ Demand.place 16 l (charge Y) := by
  induction l generalizing X Y with
  | nil => exact Iff.rfl
  | cons p l ih =>
    have := ih X Y
    have := ih Y X
    have := flags p X
    have := flags p Y
    change flag X (p,false) + 4*(flag X (p,true) + 4*score l X) ≤
      flag Y (p,false) + 4*(flag Y (p,true) + 4*score l Y) ↔ _
    rw [Demand.place_cons,Demand.place_cons]
    omega

theorem cost_flat (l : List A) (a : A → Pairing V) (t : ℕ) (X : Finset V) :
    total ((l.map a).flatMap (bills t)) X =
      t * Incidence.total l (fun i => charge X (a i)) := by
  induction l with
  | nil => simp [total,Incidence.total]
  | cons i l ih =>
    simp only [List.map_cons,List.flatMap_cons,total_append,cost_bills,ih]
    simp only [Incidence.total,List.map_cons,List.sum_cons,mul_add]

theorem cost_expand (ord fac : List A) (a : A → Pairing V) (t : ℕ) (X : Finset V) :
    total (expand (ord.map a) (fac.map a) t) X =
      t * Incidence.total ord (fun i => charge X (a i)) +
        Incidence.total fac (fun i => charge X (a i)) := by
  rw [expand,total_append,cost_flat,cost_flat,Int.natCast_one,one_mul]

theorem place_map (ord : List A) (a : A → Pairing V) (X : Finset V) :
    Demand.place 16 (ord.map a) (charge X) =
      Demand.place 16 ord (fun i => charge X (a i)) := by
  induction ord with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,Demand.place_cons,ih]

end Planar.Stack.Cut.Hyper.Box
end

-- Planar.SweepIncidenceLength
section
/-!
# Unweighted ordinary length and integer objective

The first price coordinate is a large multiple of ordinary length
plus the sum of charged facial oscillations.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable {ord fac : List ι} {t : ℕ} {i : ι}

theorem total_le {f g : ι → ℤ} {l : List ι} (h : ∀ i ∈ l, f i ≤ g i) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [total,List.map_cons,List.sum_cons]
    exact add_le_add (h _ (.head _)) (ih fun _ hi => h _ (.tail _ hi))

theorem total_mem {f : ι → ℤ} {l : List ι} (hn : ∀ i, 0 ≤ f i) (hi : i ∈ l) :
    f i ≤ total l f := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    simp only [total,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_add_of_nonneg_right (total_nonneg fun _ _ => hn _)
    · exact (ih hi).trans (le_add_of_nonneg_left (hn _))

theorem total_bound {f : ι → ℤ} {l : List ι} {r : ℤ} (h : ∀ i ∈ l, f i ≤ r) :
    total l f ≤ (l.length : ℤ) * r := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [add_mul,one_mul,add_comm _ r]
    exact add_le_add (h _ (.head _)) (ih fun _ hi => h _ (.tail _ hi))

def length (l : List ι) (d : ι → Finset α) (v : ι → α → ℤ) : ℤ :=
  total l (fun i => osc (d i) (v i))

theorem length_nonneg (l : List ι) (d : ι → Finset α) (v : ι → α → ℤ) :
    0 ≤ length l d v := total_nonneg (fun _ _ => osc_nonneg ..)

theorem osc_le_length (hi : i ∈ ord) (d : ι → Finset α) (v : ι → α → ℤ) :
    osc (d i) (v i) ≤ length ord d v := total_mem (fun _ => osc_nonneg ..) hi

theorem length_add (l : List ι) (d : ι → Finset α) (v a : ι → α → ℤ) :
    length l d (v + a) ≤ length l d v + length l d a := by
  rw [length,length,length,← total_add]
  exact total_le fun _ _ => osc_add ..

theorem length_neg (l : List ι) (d : ι → Finset α) (v : ι → α → ℤ) :
    length l d (-v) = length l d v := by simp only [length,Pi.neg_apply,osc_neg]

variable [Fintype ι] [DecidableEq ι]

theorem phi_int (ord fac : List ι) (t : ℕ) (d : ι → Finset α) (v : ι → α → ℤ) :
    (ofLex (phi d (weights ord fac t) v)).1 =
      (t : ℤ) * length ord d v + length fac d v := by
  rw [phi_code]
  rfl

theorem length_primary (ht : 1 ≤ t) (ord fac : List ι) (d : ι → Finset α) (v : ι → α → ℤ) :
    length ord d v ≤ (ofLex (phi d (weights ord fac t) v)).1 := by
  rw [phi_int]
  exact (le_mul_of_one_le_left (length_nonneg ..) (by omega : (1 : ℤ) ≤ t)).trans
    (le_add_of_nonneg_right (length_nonneg ..))

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidenceRange
section
/-!
# Bounding a potential from its ordinary differences

A maximum-cardinality set of sites reachable within the stated bound
contains both ends of every ordinary edge that it meets. Connectivity
therefore forces it to contain every site.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α] [Fintype α] {es : Edges α} {r : ℤ}

theorem connected_le (hc : Connects es) (hr : 0 ≤ r)
    (he : ∀ e ∈ es, osc {e.1,e.2} z ≤ r) (x y : α) :
    z x - z y ≤ (Fintype.card α : ℤ) * r := by
  let ok (S : Finset α) := y ∈ S ∧ ∀ a ∈ S, z a - z y ≤ (S.card : ℤ) * r
  classical
  have hn : (univ.powerset.filter ok).Nonempty := by
    refine ⟨{y},mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),mem_singleton_self _,?_⟩⟩
    intro a ha
    rw [mem_singleton.mp ha,sub_self]
    exact mul_nonneg (Int.natCast_nonneg _) hr
  obtain ⟨S,hS,hmax⟩ := exists_max_image _ card hn
  obtain ⟨_,hy,ha⟩ := mem_filter.mp hS
  have hs {i j : α} (hi : i ∈ S) (hh : z j - z i ≤ r) : j ∈ S := by
    by_contra hj
    have hk : ok (insert j S) := by
      refine ⟨mem_insert_of_mem hy,?_⟩
      intro a ha'
      rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      rcases mem_insert.mp ha' with rfl|ha'
      · have := ha i hi
        omega
      · exact (ha _ ha').trans (le_add_of_nonneg_right hr)
    have := hmax (insert j S) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hk⟩)
    rw [card_insert_of_notMem hj] at this
    omega
  have ht : ∀ e ∈ es, (e.1 ∈ S ↔ e.2 ∈ S) := by
    intro e h
    have hr' := he e h
    have h₁ : e.1 ∈ ({e.1,e.2} : Finset α) := by simp
    have h₂ : e.2 ∈ ({e.1,e.2} : Finset α) := by simp
    exact ⟨fun h => hs h ((sub_le_osc h₂ h₁ z).trans hr'),
      fun h => hs h ((sub_le_osc h₁ h₂ z).trans hr')⟩
  have hx := (hc (fun i => i ∈ S) ht y x).mp hy
  exact (ha x hx).trans (mul_le_mul_of_nonneg_right (by have := card_le_univ S; omega) hr)

theorem connected_range (hc : Connects es) (hr : 0 ≤ r)
    (he : ∀ e ∈ es, osc {e.1,e.2} z ≤ r) :
    osc univ z ≤ (Fintype.card α : ℤ) * r :=
  osc_le (mul_nonneg (Int.natCast_nonneg _) hr) fun x _ y _ => connected_le hc hr he x y

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidenceBox
section
/-!
# One descent step

Every minimizer in the box of unit increments lies below the translated
optimum and above that optimum shifted down by the new range bound.
The proof also allows arbitrary tie choices during descent.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [Fintype ι]

structure BoxStep (d : ι → Finset α) (w : ι → Refined) (v : ι → α → ℤ)
    (P : Finset α) (z u : α → ℤ) : Prop where
  level : Level P u
  box : UnitBox z u
  le : ∀ t, Level P t → UnitBox z t → phi d w (v + lift u) ≤ phi d w (v + lift t)

theorem BoxStep.best (h : BoxStep d w v P z u) (hb : Best d w v P z) :
    Best d w v P u :=
  ⟨h.level,fun _ ht => (h.le _ hb.level (fun _ => ⟨le_rfl,by omega⟩)).trans (hb.le _ ht)⟩

theorem BoxStep.upper (h : BoxStep d w v P z u) (hb : Best d w v P f)
    (hw : ∀ i, 0 ≤ w i) (hd : Detects d w)
    (hl : ∀ a, z a ≤ f a) (hx : z x < f x) : ∀ a, u a ≤ f a := by
  have ht := h.le _ (h.level.meet hb.level) (by
    intro a
    have := h.box a
    have := hl a
    dsimp only
    omega)
  have he : Best d w v P (fun a => max (u a) (f a)) := by
    refine ⟨h.level.join hb.level,fun _ hg => ?_⟩
    exact ((add_le_add_iff_left _).mp ((add_le_add ht le_rfl).trans
      (phi_submod hw d v u f))).trans (hb.le _ hg)
  have hu : f x = max (u x) (f x) := by have := h.box x; omega
  have eq := hb.unique he hw hd (x := x) hu
  intro a
  have hh : f a = max (u a) (f a) := congrFun eq a
  omega

theorem BoxStep.lower (h : BoxStep d w v P z u) (hb : Best d w v P f)
    (hw : ∀ i, 0 ≤ w i) (hd : Detects d w)
    (hl : ∀ a, f a ≤ z a + 1) (hx : f x ≤ z x) : ∀ a, f a ≤ u a := by
  have ht := h.le _ (h.level.join hb.level) (by
    intro a
    have := h.box a
    have := hl a
    dsimp only
    omega)
  have he : Best d w v P (fun a => min (u a) (f a)) := by
    refine ⟨h.level.meet hb.level,fun _ hg => ?_⟩
    have hh := phi_submod hw d v u f
    rw [add_comm (phi d w (v + lift u))] at hh
    exact (Model.cancel_le hh ht).trans (hb.le _ hg)
  have hu : f x = min (u x) (f x) := by have := h.box x; omega
  have eq := hb.unique he hw hd (x := x) hu
  intro a
  have hh : f a = min (u a) (f a) := congrFun eq a
  omega

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidenceDescent
section
/-!
# A bounded number of box minimizations suffices

The relation tracks a translate of a global minimizer lying above
the current potential. The integer parameter is a remaining upper
bound on the gap, independently of any choices made inside a box.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [Fintype ι] {n : ℕ}

def Ahead (d : ι → Finset α) (w : ι → Refined) (v : ι → α → ℤ)
    (P : Finset α) (z : α → ℤ) (n : ℕ) :=
  Best d w v P z ∨ ∃ f, Best d w v P f ∧ (∃ x, z x = f x) ∧
    ∀ x, z x ≤ f x ∧ f x ≤ z x + (n : ℤ)

theorem Ahead.done (h : Ahead d w v P z 0) : Best d w v P z := by
  rcases h with h | ⟨f,hf,_,hl⟩
  · exact h
  · have he : z = f := by funext a; have := hl a; omega
    exact he.symm ▸ hf

theorem Ahead.step (h : Ahead d w v P z (n + 1)) (hu : BoxStep d w v P z u)
    (hw : ∀ i, 0 ≤ w i) (hd : Detects d w) : Ahead d w v P u n := by
  rcases h with h | ⟨f,hf,⟨x,hx⟩,hl⟩
  · exact .inl (hu.best h)
  by_cases he : z = f
  · exact .inl (hu.best (he.symm ▸ hf))
  have hs : ∃ a, z a < f a := by
    by_contra hn
    exact he (funext fun a => le_antisymm (hl a).1 (le_of_not_gt (fun h => hn ⟨a,h⟩)))
  obtain ⟨a,ha⟩ := hs
  have hh := hu.upper hf hw hd (fun t => (hl t).1) ha
  have hh' := hu.lower (hf.shift (-(n : ℤ))) hw hd
    (by intro t; have := hl t; omega) (x := x) (by omega)
  refine .inr ⟨f,hf,⟨x,le_antisymm (hh x) (hx.symm.le.trans (hu.box x).1)⟩,fun y => ⟨hh y,?_⟩⟩
  have : f y + -(n : ℤ) ≤ u y := hh' y
  omega

variable [Fintype α]

theorem Best.init (h : Best d w v P z) (hp : P.Nonempty)
    (hr : osc univ z ≤ n) : Ahead d w v P 0 n := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ z (hp.mono (subset_univ _))
  refine .inr ⟨_,h.shift (-z x),⟨x,by simp⟩,?_⟩
  intro y
  have := hx y (mem_univ _)
  have := sub_le_osc (mem_univ y) (mem_univ x) z
  change 0 ≤ z y + -z x ∧ z y + -z x ≤ 0 + (n : ℤ)
  omega

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidenceBudget
section
/-!
# Polynomial budget for descent

If every input oscillation is at most B, one explicit budget uses
the number of sites, the total integer weight, and B. Bounding every
edge separately is sufficient here.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [Fintype ι] [DecidableEq ι] {ord fac : List ι} {t B : ℕ}

def amount (t m n B : ℕ) := t * (m * B) + n * B

def iterations (a t m n B : ℕ) := a * (2 * amount t m n B)

theorem integer_bound (hv : ∀ i, osc (d i) (v i) ≤ (B : ℤ)) (ord fac : List ι) (t : ℕ) :
    (ofLex (phi d (weights ord fac t) v)).1 ≤ (amount t ord.length fac.length B : ℤ) := by
  simp only [phi_int,amount,Nat.cast_add,Nat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (total_bound (fun i _ => hv i)) (Int.natCast_nonneg t))
    (total_bound (fun i _ => hv i))

theorem Best.secondary (h : Best d (weights ord fac t) v P z) (ht : 1 ≤ t)
    (hv : ∀ i, osc (d i) (v i) ≤ (B : ℤ)) :
    length ord d (lift z) ≤ 2 * (amount t ord.length fac.length B : ℤ) := by
  have hh : phi d (weights ord fac t) (v + lift z) ≤ phi d (weights ord fac t) v := by
    have hu := h.le 0 (fun _ _ _ _ => rfl)
    rw [show (lift (0 : α → ℤ) : ι → α → ℤ) = 0 from rfl,add_zero] at hu
    exact hu
  have he : v + lift z + -v = lift z := by
    funext i x
    simp only [Pi.add_apply,Pi.neg_apply]
    omega
  have hn := length_add ord d (v + lift z) (-v)
  rw [he,length_neg] at hn
  have h₁ : length ord d (v + lift z) ≤ (ofLex (phi d (weights ord fac t) v)).1 :=
    (length_primary ht ord fac d (v + lift z)).trans (Prod.Lex.toLex_le_toLex'.mp hh).1
  have h₂ := length_primary ht ord fac d v
  have h₃ := integer_bound hv ord fac t
  omega

variable [Fintype α] [DecidableEq α] {e : ι → α × α}

theorem Best.range (h : Best d (weights ord fac t) v P z) (ht : 1 ≤ t)
    (hv : ∀ i, osc (d i) (v i) ≤ (B : ℤ))
    (hd : ∀ i ∈ ord, d i = {(e i).1,(e i).2}) (hc : Connects (ord.map e)) :
    osc univ z ≤ (iterations (Fintype.card α) t ord.length fac.length B : ℤ) := by
  simp only [iterations,Nat.cast_mul,Nat.cast_ofNat]
  apply connected_range hc (by have := Int.natCast_nonneg (amount t ord.length fac.length B); omega)
  intro edge hedge
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hedge
  rw [← hd i hi]
  exact (osc_le_length hi d (lift z)).trans (h.secondary ht hv)

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidenceIteration
section
/-!
# Iteration invariant for identified potentials

Every temporary value lies between zero and the iteration count. The
final normalization subtracts the value of one protected site.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [Fintype ι] {n t : ℕ}

structure Iter (d : ι → Finset α) (w : ι → Refined) (v : ι → α → ℤ)
    (P : Finset α) (n t : ℕ) (z : α → ℤ) : Prop where
  level : Level P z
  bounded : ∀ a, 0 ≤ z a ∧ z a ≤ (t : ℤ)
  ahead : Ahead d w v P z (n - t)

theorem Iter.step (h : Iter d w v P n t z) (hu : BoxStep d w v P z u)
    (hw : ∀ i, 0 ≤ w i) (hd : Detects d w) (ht : t < n) :
    Iter d w v P n (t + 1) u := by
  refine ⟨hu.level,fun a => ?_,?_⟩
  · have := h.bounded a
    have := hu.box a
    omega
  · have hh := h.ahead
    rw [show n - t = n - (t + 1) + 1 by omega] at hh
    exact hh.step hu hw hd

theorem Iter.finish (h : Iter d w v P n n z) (hx : x ∈ P) :
    Minimum d w v P (fun y => z y + -z x) := by
  have hh := h.ahead
  rw [Nat.sub_self] at hh
  exact hh.done.normalize hx

variable [Fintype α] [DecidableEq α] [DecidableEq ι] {ord fac : List ι}
  {e : ι → α × α} {B : ℕ}

theorem init (ht : 1 ≤ t) (hp : P.Nonempty)
    (hv : ∀ i, osc (d i) (v i) ≤ (B : ℤ))
    (hd : ∀ i ∈ ord, d i = {(e i).1,(e i).2}) (hc : Connects (ord.map e)) (fac : List ι) :
    Iter d (weights ord fac t) v P (iterations (Fintype.card α) t ord.length fac.length B) 0 0 := by
  obtain ⟨z,hz⟩ := exists_best (weights_positive ord fac t) d v P
  exact ⟨fun _ _ _ _ => rfl,fun _ => by simp,hz.init hp (hz.range ht hv hd hc)⟩

end Planar.Sweep.Incidence
end

-- Planar.SweepIncidenceCut
section
/-!
# The binary subproblem

Minimizing the two one-sided charges per demand gives exactly a box
step. The only hard implications identify the protected sites.
-/

namespace Planar.Sweep.Incidence

open Finset Demand

variable {α ι : Type*} {D E X Y P : Finset α} {x y : α}
  {f g z u : α → ℤ} {d : ι → Finset α} {w : ι → Refined} {v a b : ι → α → ℤ}

variable [DecidableEq α]

def Coherent (P X : Finset α) :=
  ∀ x ∈ P, ∀ y ∈ P, x ∈ X ↔ y ∈ X

theorem Coherent.level (h : Coherent P X) (hz : Level P z) : Level P (z + ind X) :=
  fun x hx y hy => congrArg₂ (· + ·) (hz x hx y hy) (bit_eq.mpr (h x hx y hy))

variable [Fintype α]

theorem UnitBox.indicator (h : UnitBox z u) (hz : Level P z) (hu : Level P u) :
    ∃ X, Coherent P X ∧ u = z + ind X := by
  let X := univ.filter (fun x => z x < u x)
  refine ⟨X,?_,?_⟩
  · intro x hx y hy
    simp [X,hz x hx y hy,hu x hx y hy]
  · funext x
    have := h x
    by_cases h' : z x < u x
    · simp [ind,bit,X,h']
      omega
    · simp [ind,bit,X,h']
      omega

variable [Fintype ι] [DecidableEq ι] {ord fac : List ι} {t : ℕ}

def cutPrice (ord fac : List ι) (t : ℕ) (d : ι → Finset α)
    (a : ι → α → ℤ) (X : Finset α) : Refined :=
  code ord fac t (fun i => increment (d i) (a i) X)

theorem cut_eq (ord fac : List ι) (t : ℕ) (d : ι → Finset α)
    (a : ι → α → ℤ) (X : Finset α) :
    phi d (weights ord fac t) (a + lift (ind X)) + code ord fac t (fun i => bit (d i).Nonempty) =
      phi d (weights ord fac t) a + cutPrice ord fac t d a X := by
  rw [phi_code,phi_code,cutPrice,← map_add,← map_add]
  exact congrArg (code ord fac t) (funext fun i => osc_increment (d i) (a i) X)

theorem cut_step (hz : Level P z) (hx : Coherent P X)
    (h : ∀ Y, Coherent P Y → cutPrice ord fac t d (v + lift z) X ≤
      cutPrice ord fac t d (v + lift z) Y) :
    BoxStep d (weights ord fac t) v P z (z + ind X) := by
  refine ⟨hx.level hz,?_,?_⟩
  · intro x
    have := ind_bounds X x
    simp only [Pi.add_apply]
    omega
  · intro u hu hb
    obtain ⟨Y,hy,rfl⟩ := hb.indicator hz hu
    have hh := add_le_add (le_refl (phi d (weights ord fac t) (v + lift z))) (h Y hy)
    rw [← cut_eq,← cut_eq] at hh
    have he := (add_le_add_iff_right _).mp hh
    rw [add_assoc,add_assoc] at he
    exact he

end Planar.Sweep.Incidence
end

-- Planar.MachineBoxRules
section
/-!
# Exact identification of the optimum binary increment

The residual implications of the primary cut are refined by the two
flags per ordinary demand. The projected optimum is the true refined
minimum of the unit box.
-/

namespace Planar.Stack.Cut.Hyper.Box
open Planar.Sweep.Incidence
open scoped Classical
variable {V A : Type} {n : ℕ}

def pins (P : Finset V) (x y : V) := x ∈ P ∧ y ∈ P

def extrema (d : A → Finset V) (v : A → V → ℤ) (i : A) : Pairing V :=
  (high (d i) (v i),low (d i) (v i))

variable [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
theorem allowed_pins (P X : Finset V) :
    Allowed (pins P) ∅ Finset.univ X ↔ Coherent P X := by
  constructor
  · intro h x hx y hy
    exact ⟨h.2.2 x y ⟨hx,hy⟩,h.2.2 y x ⟨hy,hx⟩⟩
  · intro h
    exact ⟨Finset.empty_subset _,Finset.subset_univ _,fun x y e => (h x e.1 y e.2).mp⟩

omit [DecidableEq V] in
theorem feasible (P : Finset V) : ∃ X, Allowed (pins P) ∅ Finset.univ X :=
  ⟨∅, (allowed_pins _ _).mpr (by intro x _ y _; simp)⟩

variable {Q : Node V n → Node V n → Prop} {B : Fin n → Bill V}
    {d : A → Finset V} {v : A → V → ℤ} {P : Finset V} {ord fac : List A} {t : ℕ}

theorem describe (h : Describes B Q (Optimal (Allowed (pins P) ∅ Finset.univ)
    (total (expand (ord.map (extrema d v)) (fac.map (extrema d v)) t)))) :
    Describes B (Cut.greedy source sink Q test (preferences (ord.map (extrema d v))))
      (Optimal (Coherent P) (cutPrice ord fac t d v)) := by
  let a := extrema d v
  let l := ord.map a
  have hh := h.greedy (r := 4) (by decide) test (preferences l) (score l)
    (fun _ hp => Demand.place_congr 4 (fun p _ => loss_test p hp.1))
  apply hh.congr
  intro X
  let g := total (expand (ord.map a) (fac.map a) t)
  have he' (Y : Finset V) : score l X ≤ score l Y ↔
      Demand.place 16 ord (fun i => charge X (a i)) ≤
      Demand.place 16 ord (fun i => charge Y (a i)) := by
    rw [score_iff,place_map,place_map]
  have ho : Optimal (Optimal (Allowed (pins P) ∅ Finset.univ) g) (score l) X ↔
      Optimal (Optimal (Coherent P) g)
        (fun Y => Demand.place 16 ord (fun i => charge Y (a i))) X := by
    simp only [Optimal,allowed_pins,he']
  rw [ho,optimal_lex]
  have eq : (fun Y => toLex (g Y,Demand.place 16 ord (fun i => charge Y (a i)))) =
      cutPrice ord fac t d v := by
    funext Y
    dsimp only [g]
    rw [cost_expand]
    rfl
  rw [eq]

end Planar.Stack.Cut.Hyper.Box
end

-- Planar.MachineBoxExpand
section
/-!
# Encoding and expanding the one-sided incidence charges
-/

namespace Planar.Stack.Cut.Hyper.Box
open Planar.Sweep.Incidence
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V A : X → Type}
    {n t : X → ℕ} (d : Domain x V)

noncomputable def pairCode (i : X) := prodCode (d.subsetCode i) (d.subsetCode i)
noncomputable def testCode (i : X) := prodCode (pairCode d i) (fun b : Bool => [b])

variable {l r : ∀ i, List (Pairing (V i))}

theorem canPreferences (hl : Can x (fun i => pack (pairCode d i) (l i))) :
    Can x (fun i => pack (testCode d i) (preferences (l i))) := by
  apply hl.flatMapList (testCode d) (fun _ p => [(p,false),(p,true)])
  have h := Can.item x (pairCode d) l
  exact (h.pair (Can.const _ [false])).pair ((h.pair (Can.const _ [true])).pair (Can.const _ []))

theorem canBills (ht : Can x (fun i => unary (t i)))
    (hl : Can x (fun i => pack (pairCode d i) (l i))) :
    Can x (fun i => pack (billCode d i) ((l i).flatMap (bills (t i)))) := by
  apply hl.flatMapList (billCode d) (fun i => bills (t i))
  have h := Can.item x (pairCode d) l
  unfold pairCode prodCode at h
  have hn := ht.inEntry (pairCode d) l
  let f := fun u : Entry l => billCode d u.arg
  have hh := hn.replicate (A := fun u : Entry l => Bill (V u.arg)) (f := f) (a := fun u => ⟨u.val.1,false,true⟩)
    ((h.fst.cons true).cons false)
  have hl := hn.replicate (A := fun u : Entry l => Bill (V u.arg)) (f := f) (a := fun u => ⟨u.val.2,true,false⟩)
    ((h.snd.cons false).cons true)
  exact (hh.append hl).congr (fun _ => (Pack.append _ _ _).symm)

theorem canExpand (ht : Can x (fun i => unary (t i)))
    (hl : Can x (fun i => pack (pairCode d i) (l i)))
    (hr : Can x (fun i => pack (pairCode d i) (r i))) :
    Can x (fun i => pack (billCode d i) (expand (l i) (r i) (t i))) :=
  ((canBills d ht hl).append (canBills d (Can.const _ (unary 1)) hr)).congr
    (fun _ => (Pack.append _ _ _).symm)

theorem canPins {P : ∀ i, Finset (V i)}
    (hp : Can x (fun i => d.subsetCode i (P i))) :
    Can x (fun i => d.relCode i (pins (P i))) := by
  let z := d.product d
  let I := Σ i, V i × V i
  have h := d.pairVar d
  have h₁ := d.memberOf Sigma.fst (Y := I) (S := fun u => P u.1) (a := fun u => u.2.1)
    (z.lift hp) h.fst
  have h₂ := d.memberOf Sigma.fst (Y := I) (S := fun u => P u.1) (a := fun u => u.2.2)
    (z.lift hp) h.snd
  exact (d.rel_iff _).mpr (h₁.and h₂)

end Planar.Stack.Cut.Hyper.Box
end

-- Planar.MachineBoxTest
section
/-!
# Compiling both threshold tests of an ordinary incidence
-/

namespace Planar.Stack.Cut.Hyper.Box
open Planar.Sweep.Incidence
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V A : X → Type}
    {n t : X → ℕ} (d : Domain x V)
variable (hn : Can x (fun i => unary (n i)))

theorem canTestAt {p : ∀ i, Pairing (V i) × Bool}
    (hp : Can x (fun i => testCode d i (p i)))
    {e : ∀ i, Node (V i) (n i) × Node (V i) (n i)}
    (he : Can x (fun i => (pairs d hn).code i (e i))) :
    Decides x (fun i => test (p i) (e i).1 (e i).2) := by
  unfold testCode pairCode prodCode at hp
  have ht := hp.snd.decides (P := fun i => (p i).2 = true) (fun _ => Iff.rfl)
  have hh := hp.fst.fst
  have hl := hp.fst.snd
  have v := canSite d hn Sigma.fst (a := Sigma.snd) d.var
  have start := pairEq d hn he Sigma.fst d.outer (d.lift (canSource d hn)) v
  have finish := pairEq d hn he Sigma.fst d.outer v (d.lift (canSink d hn))
  have hb := (d.ex (fun i a => a ∈ (p i).1.1 ∧ e i = (site a,sink)) ((d.has hh).and finish)).or
    (d.ex (fun i b => b ∈ (p i).1.2 ∧ e i = (source,site b)) ((d.has hl).and start))
  let z := d.product d
  let I := Σ i, V i × V i
  have h := d.pairVar d
  have a := canSite d hn Sigma.fst (a := fun u : I => u.2.1) h.fst
  have b := canSite d hn Sigma.fst (a := fun u : I => u.2.2) h.snd
  have h₁ := d.memberOf Sigma.fst (Y := I) (S := fun u => (p u.1).1.1) (a := fun u => u.2.1)
    (z.lift hh) h.fst
  have h₂ := d.memberOf Sigma.fst (Y := I) (S := fun u => (p u.1).1.2) (a := fun u => u.2.2)
    (z.lift hl) h.snd
  have hs := z.ex (fun i u =>
      u.1 ∈ (p i).1.1 ∧ u.2 ∈ (p i).1.2 ∧ e i = (site u.1,site u.2))
    (h₁.and (h₂.and (pairEq d hn he Sigma.fst z.outer a b)))
  apply ((ht.and hb).or (ht.neg.and hs)).congr
  intro i
  by_cases h : (p i).2 = true <;> simp [h,test,both,single]

theorem canTest {p : ∀ i, Pairing (V i) × Bool}
    (hp : Can x (fun i => testCode d i (p i))) :
    Can x (fun i => (vertices d hn).relCode i (test (p i))) := by
  let z := pairs d hn
  let w := d.pull Sigma.fst z.outer
  exact ((vertices d hn).rel_iff _).mpr
    (canTestAt w (z.lift hn) (p := fun u => p u.1) (z.lift hp) (e := Sigma.snd) z.var)

theorem greedy {Q : ∀ i, Node (V i) (n i) → Node (V i) (n i) → Prop}
    {l : ∀ i, List (Pairing (V i))}
    (hq : Can x (fun i => (vertices d hn).relCode i (Q i)))
    (hl : Can x (fun i => pack (pairCode d i) (l i))) :
    Can x (fun i => (vertices d hn).relCode i
      (Cut.greedy source sink (Q i) test (preferences (l i)))) := by
  let hx := Can.outer x (testCode d) (fun i => preferences (l i))
  let e := d.pull Entry.arg hx
  exact (vertices d hn).greedy (canSource d hn) (canSink d hn) hq
    (canPreferences d hl) (fun _ => test)
    (canTest e (hn.inEntry _ _) (p := Entry.val) (Can.item _ _ _))

end Planar.Stack.Cut.Hyper.Box
end

-- Planar.MachineBoxProgram
section
/-!
# Compiling the optimum coherent increment

The caller supplies access to each support and each incidence value.
Extrema computation takes place by bounded comparisons over the sites.
-/

namespace Planar.Stack.Cut.Hyper.Box
open Planar.Sweep.Incidence
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V A : X → Type}
    {n t : X → ℕ} (d : Domain x V)

theorem canHigh {S : ∀ i, Finset (V i)} {f : ∀ i, V i → ℤ}
    (hs : Can x (fun i => d.subsetCode i (S i)))
    (hf : Uniform x d.code (fun i a => zcode (f i a))) :
    Can x (fun i => d.subsetCode i (high (S i) (f i))) := by
  let e := d.pull Sigma.fst d.outer
  have ha := hf.call Sigma.fst Sigma.snd d.outer d.var
  have hb := hf.call (fun u : Σ j : Σ i, V i, V j.1 => u.1.1) Sigma.snd (e.lift d.outer) e.var
  have ht := ((e.lift ha).zlt hb).neg.congr (Q := fun u => f u.1.1 u.2 ≤ f u.1.1 u.1.2)
    (fun _ => not_lt)
  have he := e.has (S := fun u : Σ i, V i => S u.1) (d.lift hs)
  have h := e.all (fun u b => b ∈ S u.1 → f u.1 b ≤ f u.1 u.2) (he.imp ht)
  exact d.collectSet _ (((d.has hs).and h).congr (fun _ => mem_high.symm))

theorem canLow {S : ∀ i, Finset (V i)} {f : ∀ i, V i → ℤ}
    (hs : Can x (fun i => d.subsetCode i (S i)))
    (hf : Uniform x d.code (fun i a => zcode (f i a))) :
    Can x (fun i => d.subsetCode i (low (S i) (f i))) :=
  canHigh d (f := fun i => -f i) hs
    (Uniform.of_call fun arg v hx hv => (hf.call arg v hx hv).zneg)

variable (e : Domain x A)
    {D : ∀ i, A i → Finset (V i)} {v : ∀ i, A i → V i → ℤ}
    {P : ∀ i, Finset (V i)} {ord fac : ∀ i, List (A i)}

theorem canExtrema (hd : Uniform x e.code (fun i j => d.subsetCode i (D i j)))
    (hv : Uniform₂ x e.code d.code (fun i j a => zcode (v i j a))) :
    Uniform x e.code (fun i j => pairCode d i (extrema (D i) (v i) j)) := by
  apply Uniform.of_call
  intro Y y arg j hx hj
  let z := d.pull arg hx
  have hf : Uniform y z.code (fun i a => zcode (v (arg i) (j i) a)) :=
    Uniform.of_call fun α a h h' => hv.call (arg ∘ α) (fun u => j (α u)) a
      (h.trans (hx.reindex α)) (h.trans (hj.reindex α)) h'
  have hs := hd.call arg j hx hj
  exact (canHigh z (S := fun i => D (arg i) (j i)) hs hf).pair
    (canLow z (S := fun i => D (arg i) (j i)) hs hf)

variable [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

theorem choose (hd : Uniform x e.code (fun i j => d.subsetCode i (D i j)))
    (hv : Uniform₂ x e.code d.code (fun i j a => zcode (v i j a)))
    (ho : Can x (fun i => pack (e.code i) (ord i)))
    (hf : Can x (fun i => pack (e.code i) (fac i)))
    (ht : Can x (fun i => unary (t i)))
    (hp : Can x (fun i => d.subsetCode i (P i))) :
    Produces x d.subsetCode (fun i =>
      Optimal (Coherent (P i)) (cutPrice (ord i) (fac i) (t i) (D i) (v i))) := by
  have he := canExtrema d e hd hv
  have hl := he.map (b := pairCode d) (f := fun i => extrema (D i) (v i)) ho
  have hr := he.map (b := pairCode d) (f := fun i => extrema (D i) (v i)) hf
  have hb := canExpand d ht hl hr
  obtain ⟨Q,hq,spec⟩ := optimize d d.emptySet d.univSet (canPins d hp) hb
  have hh := greedy d hb.listLength hq hl
  exact ⟨_,select d hb.listLength hh,fun i => (describe (spec i (feasible _))).choose⟩

end Planar.Stack.Cut.Hyper.Box
end

-- Planar.MachinePotential
section
/-!
# Integer potentials and their storage bounds
-/

namespace Planar.Stack.Domain

open Planar.Sweep.Incidence
variable {X : Type} {x : X → Word} {V A : X → Type} (d : Domain x V)
    {z : ∀ i, V i → ℤ}

def potentialCode (i : X) (p : V i → ℤ) := d.arrayCode i (fun v => zcode (p v))

theorem storePotential (h : Can d.bind (fun u => zcode (z u.1 u.2))) :
    Can x (fun i => d.potentialCode i (z i)) :=
  d.tabulate (f := fun i a => zcode (z i a)) h

theorem potentialAt (h : Can x (fun i => d.potentialCode i (z i))) :
    Uniform x d.code (fun i a => zcode (z i a)) :=
  d.uniformArray (f := fun i a => zcode (z i a)) h

theorem zeroPotential : Can x (fun i => d.potentialCode i 0) :=
  d.storePotential (z := fun _ => 0) (Can.const _ (zcode 0))

theorem normalizePotential {v : ∀ i, V i}
    (h : Can x (fun i => d.potentialCode i (z i)))
    (hv : Can x (fun i => d.code i (v i))) :
    Can x (fun i => d.potentialCode i (fun a => z i a + -z i (v i))) := by
  have hz := d.potentialAt h
  have hb := hz.call id v (Can.refl _) hv
  exact d.storePotential ((hz.call Sigma.fst Sigma.snd d.outer d.var).zadd (d.lift hb.zneg))

theorem potential_length (i : X) (g : V i → ℤ) (a : V i) :
    (zcode (g a)).length ≤ (d.potentialCode i g).length := by
  have h := Pack.member (fun v => pair (d.code i v) (zcode (g v))) (d.covers _ a)
  rw [length_pair] at h
  exact (by omega : (zcode (g a)).length ≤ 2 * (d.code i a).length + (zcode (g a)).length + 1).trans h

theorem oscillation_bound (e : Domain x A) (D : ∀ i, A i → Finset (V i))
    {v : ∀ i, A i → V i → ℤ}
    (h : Uniform₂ x e.code d.code (fun i j a => zcode (v i j a))) :
    ∃ B : X → ℕ, Can x (fun i => unary (B i)) ∧ ∀ i j, osc (D i j) (v i j) ≤ (B i : ℤ) := by
  let p := e.product d
  let f := fun i (a : A i × V i) => v i a.1 a.2
  have ht := p.storePotential (z := f) h
  refine ⟨_,ht.unary_length.scale 2,fun i j => ?_⟩
  apply osc_le (by exact_mod_cast Nat.zero_le _)
  intro a _ b _
  have ha := p.potential_length i (f i) (j,a)
  have hb := p.potential_length i (f i) (j,b)
  simp only [f,zcode,length_pair,length_unary] at ha hb ⊢
  omega

end Planar.Stack.Domain
end

-- Planar.MachineBoxInput
section
/-!
# An effective instance of incidence minimization

Sites and demands have separate finite domains. The order and
multiplicities of the two demand lists are part of the instance.
-/

namespace Planar.Stack
open Planar.Sweep.Incidence
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V A : X → Type}
    [∀ i, DecidableEq (V i)]
    {D : ∀ i, A i → Finset (V i)} {ord fac : ∀ i, List (A i)} {t : X → ℕ}
    {v : ∀ i, A i → V i → ℤ} {P : ∀ i, Finset (V i)} {z : ∀ i, V i → ℤ}

structure BoxInput (x : X → Word) (D : ∀ i, A i → Finset (V i))
    (ord fac : ∀ i, List (A i)) (t : X → ℕ) where
  sites : Domain x V
  labels : Domain x A
  support : Uniform x labels.code (fun i j => sites.subsetCode i (D i j))
  ordinary : Can x (fun i => pack (labels.code i) (ord i))
  facial : Can x (fun i => pack (labels.code i) (fac i))
  weight : Can x (fun i => unary (t i))
  positive : ∀ i, 1 ≤ t i
  edge : ∀ i, A i → V i × V i
  paired : ∀ i, ∀ j ∈ ord i, D i j = {(edge i j).1,(edge i j).2}
  connects : ∀ i, Demand.Connects ((ord i).map (edge i))

namespace BoxInput

variable (b : BoxInput x D ord fac t)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    BoxInput y (fun j => D (arg j)) (fun j => ord (arg j))
      (fun j => fac (arg j)) (fun j => t (arg j)) where
  sites := b.sites.pull arg hx
  labels := b.labels.pull arg hx
  support := b.support.pull arg hx
  ordinary := hx.trans (b.ordinary.reindex arg)
  facial := hx.trans (b.facial.reindex arg)
  weight := hx.trans (b.weight.reindex arg)
  positive := fun j => b.positive (arg j)
  edge := fun j => b.edge (arg j)
  paired := fun j => b.paired (arg j)
  connects := fun j => b.connects (arg j)

def Values (v : ∀ i, A i → V i → ℤ) :=
  Uniform₂ x b.labels.code b.sites.code (fun i j a => zcode (v i j a))

theorem shifted (hv : b.Values v)
    (hz : Can x (fun i => b.sites.potentialCode i (z i))) :
    b.Values (fun i => v i + lift (z i)) := by
  apply Uniform₂.of_call
  intro Y y arg j a hx hj ha
  have hc := (b.sites.potentialAt hz).call arg a hx ha
  exact ((show Uniform₂ _ _ _ _ from hv).call arg j a hx hj ha).zadd hc

theorem increment (hp : Can x (fun i => b.sites.subsetCode i (P i)))
    (hz : Can x (fun i => b.sites.potentialCode i (z i))) :
    Can x (fun i => b.sites.potentialCode i (z i + ind (P i))) := by
  have h := b.sites.has hp
  have hi : Can b.sites.bind (fun u => zcode (ind (P u.1) u.2)) := by
    apply (h.ite (Can.const _ (zcode 1)) (Can.const _ (zcode 0))).congr
    intro u
    by_cases he : u.2 ∈ P u.1 <;> simp [ind,Demand.bit,he]
  have hc := (b.sites.potentialAt hz).call Sigma.fst Sigma.snd b.sites.outer b.sites.var
  exact b.sites.storePotential (hc.zadd hi)

variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)]

theorem step (hv : b.Values v) (hp : Can x (fun i => b.sites.subsetCode i (P i)))
    (hz : Can x (fun i => b.sites.potentialCode i (z i))) (hl : ∀ i, Level (P i) (z i)) :
    Produces x b.sites.potentialCode
      (fun i => BoxStep (D i) (weights (ord i) (fac i) (t i)) (v i) (P i) (z i)) := by
  obtain ⟨S,hs,ok⟩ := Cut.Hyper.Box.choose b.sites b.labels
    (v := fun i => v i + lift (z i)) b.support (b.shifted hv hz)
    b.ordinary b.facial b.weight hp
  exact ⟨_,b.increment hs hz,fun i => cut_step (hl i) (ok i).1 (ok i).2⟩

end BoxInput
end Planar.Stack
end

-- Planar.TreeLocalWeights
section
/-!
# Computing the indexed comparison weights

Parallel occurrences are kept in list order. In the first coordinate
we sum the unary multiplier at every matching ordinary occurrence
and one at each matching facial occurrence.
-/

namespace Planar.Stack
open Planar.Sweep.Incidence Planar.Demand
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I V : X → Type}
    {t : X → ℕ} {ord fac : ∀ i, List (I i)} {D : ∀ i, I i → Finset (V i)}

lemma scale_sum {ι : Type} (s : List ι) (f : ι → ℤ) (a : ℤ) :
    (s.map (fun i => a * f i)).sum = a * total s f := by
  induction s with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    rw [ih]

variable [∀ i, DecidableEq (I i)] (e : Domain x I)

theorem Domain.weightAt {j : ∀ i, I i}
    (ho : Can x (fun i => pack (e.code i) (ord i)))
    (hf : Can x (fun i => pack (e.code i) (fac i)))
    (ht : Can x (fun i => unary (t i)))
    (hj : Can x (fun i => e.code i (j i))) :
    Can x (fun i => refCode (weights (ord i) (fac i) (t i) (j i))) := by
  have he (l : ∀ i, List (I i)) :
      Decides (entryWord x e.code l) (fun u => u.val = j u.arg) :=
    Decides.eq (repr := fun u : Entry l => e.code u.arg)
      (a := Entry.val) (b := fun u => j u.arg) (fun u => e.inj u.arg)
      (Can.item x e.code l) (hj.inEntry e.code l)
  have hd : Can (entryWord x e.code ord)
      (fun u => wide ((t u.arg : ℤ) * unitAt (j u.arg) u.val)) := by
    apply ((he ord).ite (ht.wideNat.inEntry e.code ord) (Can.const _ (wide 0))).congr
    intro u
    by_cases h : u.val = j u.arg <;> simp [h,unitAt,Demand.bit]
  have h₁ := ho.wideSum (digit := fun i a => (t i : ℤ) * unitAt (j i) a) hd
  have h₂ := hf.wideSum (digit := fun i => unitAt (j i)) (he fac).wideBit
  have h₃ := ho.place (digit := fun i => unitAt (j i)) 16 (he ord).wideBit
  apply ((h₁.wideAdd h₂).pair h₃).congr
  intro i
  rw [scale_sum (ord i) (unitAt (j i)) (t i : ℤ)]
  rfl

variable [∀ i, DecidableEq (V i)]

theorem BoxInput.weights (b : BoxInput x D ord fac t) :
    Uniform x b.labels.code (fun i j => refCode
      (Sweep.Incidence.weights (ord i) (fac i) (t i) j)) := by
  apply Uniform.of_call
  intro Y y arg j hx hj
  let c := b.pull arg hx
  exact c.labels.weightAt c.ordinary c.facial c.weight hj

end Planar.Stack
end

-- Planar.TreeLocalExclude
section
/-!
# Removing selections from the old shore in full offers

Only an activation of the high slot can pay for a new selection.
A charged demand that was already mixed at the far shore has
nonpositive physical increment.
-/

namespace Planar.Sweep.Local.Colors

open Finset Demand
variable {α ι : Type} [DecidableEq α] {D S P A B L T X Y : Finset α}
    {v : α} {c : Colors α}

lemma misses_L (hp : ¬ Disjoint D c.P) (hw : ¬ c.omega D) (ht : ¬ c.tri D) :
    Disjoint D c.L := by
  by_contra hn
  have hh : ¬ (Disjoint D c.J ∨ Disjoint D c.O) :=
    fun h => hw ⟨fun h' => hp (disjoint_union_right.mp h').1,hn,h⟩
  have he := not_or.mp hh
  exact ht ⟨fun h => hp (disjoint_union_right.mp h).1,he.1,he.2⟩

lemma mixed_disjoint (hi : X ⊆ Y) (hd : Disjoint D Y) (B T : Finset α) :
    Increment (.mixed D) D B T X Y := by
  rw [Increment,Atom.charge,Atom.charge,mixed_stationary D T hi hd,
    mixed_stationary D B hi hd,add_comm]

variable [Fintype α]

lemma full_touch (hw : c.omega D) (ho : Disjoint D c.O) (hi : X ⊆ Y) (hy : Y ⊆ c.P) :
    Increment (.slots (D ∩ (c.P ∪ c.O)) (D ∩ c.L)) D c.Pᶜ c.O X Y := by
  have hL : c.L ⊆ c.Pᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp c.pl.symm hx)
  have hn : ¬ D ⊆ Y := fun h => hw.2.1 (c.pl.mono_left (h.trans hy))
  have hd : D ∩ c.L ⊆ c.Pᶜ := inter_subset_right.trans hL
  have hh : Disjoint (D ∩ (c.P ∪ c.O)) c.Pᶜ := by
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨hd,hpo⟩ := mem_inter.mp hx
    exact (mem_compl.mp hm) ((mem_union.mp hpo).resolve_right (disjoint_left.mp ho hd))
  have he : Full.hit D Y = Full.hit (D ∩ (c.P ∪ c.O)) Y := by
    apply bit_eq.mpr
    rw [not_disjoint_iff,not_disjoint_iff]
    exact ⟨fun ⟨x,hx,hm⟩ => ⟨x,mem_inter.mpr ⟨hx,mem_union_left _ (hy hm)⟩,hm⟩,
      fun ⟨x,hx,hm⟩ => ⟨x,(mem_inter.mp hx).1,hm⟩⟩
  rw [Increment,Atom.charge,Atom.charge,Held.fee_add_disjoint ho ho,
    Held.fee_disjoint ho ho,fee_eq_hit hi hn,he,hit_add_disjoint hh,
    Full.hit_zero hh,Held.miss_zero hd,Held.miss_zero (hd.trans subset_union_right)]
  omega

lemma full_exclude_atom (c : Colors α) (D : Finset α) (hi : X ⊆ Y) (hy : Y ⊆ c.P) :
    Increment (c.full D) D c.Pᶜ c.O X Y := by
  unfold full
  split
  · rename_i hw
    by_cases ho : Disjoint D c.O
    · exact full_touch hw ho hi hy
    · refine slots_inc _ ?_ (fee_nonpos hi ho)
      exact fun _ hx => mem_compl.mpr (disjoint_left.mp c.pl.symm (mem_inter.mp hx).2)
  · rename_i hw
    split
    · rename_i ht
      exact slots_inc _ (empty_subset _) (fee_nonpos hi ht.2.2)
    · rename_i ht
      by_cases hp : Disjoint D c.P
      · exact mixed_disjoint hi (hp.mono_right hy) _ _
      · have ho : c.O ⊆ c.Pᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp c.po.symm hx)
        refine mixed_same ho ?_ X Y
        apply disjoint_left.mpr
        intro x hx hm
        have hpo := c.noL.mpr (misses_L hp hw ht) hx
        obtain ⟨hl,hr⟩ := mem_sdiff.mp hm
        exact (mem_compl.mp hl) ((mem_union.mp hpo).resolve_right hr)

variable [Fintype ι] {d : ι → Finset α} {w : ι → Refined}
    {ds : Charges α} {es : Edges α}

theorem full_exclude (ex : Expansion ds es d w) (p : Finset α → Prop)
    (c : Colors α) (v : α) :
    Dominates ((c.fullPrice d v).model w p) (refined ds es p) c.Pᶜ c.O c.P :=
  embedded ex _ _ (.inr rfl) (fun i _ _ hi hy => c.full_exclude_atom (d i) hi hy)

end Planar.Sweep.Local.Colors
end

-- Planar.TreeLocalTest
section
/-!
# Final-site tests on held offers

For the true class the visible trace determines the exact last bits
on the tested special demands. On all other unmarked demands the
normalized ones must stay out of the selected shore.
-/

namespace Planar.Sweep.Local.Colors

open Finset Demand
variable {α ι : Type} [DecidableEq α] {D S P A B L T W F X Y : Finset α}
    {v : α} {c : Colors α}

/-- Sites actually moved by the true held offer. -/
def lastSites (c : Colors α) (A : Finset α) := c.L ∪ (c.G \ A)

lemma last_clean (ha : A ⊆ c.G) :
    Disjoint (c.lastSites A) (c.P ∪ A) := by
  apply disjoint_union_left.mpr
  refine ⟨disjoint_union_right.mpr ⟨c.pl.symm,c.lg.mono_right ha⟩,
    disjoint_union_right.mpr ⟨c.pg.symm.mono_left sdiff_subset,?_⟩⟩
  exact disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)

lemma last_covers (c : Colors α) (A : Finset α) (ht : Disjoint D c.T) :
    D ⊆ c.lastSites A ∪ (c.P ∪ A) := by
  intro x hx
  by_cases ha : x ∈ A
  · exact mem_union_right _ (mem_union_right _ ha)
  rcases c.sides x with hp | hl | ho
  · exact mem_union_right _ (mem_union_left _ hp)
  · exact mem_union_left _ (mem_union_left _ hl)
  · have hg := (mem_union.mp ho).resolve_right (disjoint_left.mp ht hx)
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hg,ha⟩))

structure Tested (c : Colors α) (A W D : Finset α) : Prop where
  unmarked : ¬ c.special D → Disjoint (c.marks D A) W
  trace : c.special D → Disjoint D c.T → D ∩ W = D ∩ c.lastSites A

lemma marks_subset (c : Colors α) (hn : ¬ c.special D) (A : Finset α) :
    c.marks D A ⊆ c.P ∪ A := by
  rw [marks]
  split
  · exact empty_subset _
  intro x hx
  obtain ⟨hd,hx⟩ := mem_inter.mp hx
  rcases mem_union.mp hx with hu | ha
  · rw [source] at hu
    split at hu
    · rename_i hh
      have hr : Disjoint D c.R := not_not.mp (fun h => hn
        (.inl ((c.omega_out (c.hidden_O hh) hh.2.1).mpr h)))
      exact mem_union_left _ ((mem_union.mp hu).resolve_right (disjoint_left.mp hr hd))
    · exact (notMem_empty x hu).elim
  · exact mem_union_right _ ha

lemma true_tested (ha : A ⊆ c.G) (D : Finset α) :
    c.Tested A (c.lastSites A) D :=
  ⟨fun hn => (last_clean ha).symm.mono_left (c.marks_subset hn A),fun _ _ => rfl⟩

lemma Tested.no_extra (h : c.Tested A W D) (ha : A ⊆ c.G)
    (hs : c.special D) (ht : Disjoint D c.T) :
    Disjoint D (W ∩ (c.P ∪ A)) := by
  apply disjoint_left.mpr
  intro x hd hx
  obtain ⟨hw,hm⟩ := mem_inter.mp hx
  have hh : x ∈ D ∩ c.lastSites A := (h.trace hs ht) ▸ mem_inter.mpr ⟨hd,hw⟩
  exact disjoint_left.mp (last_clean ha) (mem_inter.mp hh).2 hm

lemma Tested.rival (h : c.Tested A W D) (ha : A ⊆ c.G)
    (hf : c.lastSites A ⊆ F) (hc : Disjoint F (c.P ∪ A))
    (hi : X ⊆ Y) (hy : Y ⊆ W ∩ F) (hl : v ∈ X → X = W ∩ F) :
    c.HeldStep A v X Y False D := by
  have hd := hc.mono_left (hy.trans inter_subset_right)
  refine ⟨ha,hi,(disjoint_union_right.mp hd).1,(disjoint_union_right.mp hd).2,
    ?_,False.elim,False.elim⟩
  intro hv hs ht x hx
  rw [restore,if_pos hv,hl hv]
  rcases mem_union.mp (c.last_covers A ht hx) with h' | h'
  · have hh : x ∈ D ∩ W := (h.trace hs ht).symm ▸ mem_inter.mpr ⟨hx,h'⟩
    exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hh).2,hf h'⟩))
  · rcases mem_union.mp h' with hp | ha
    · exact mem_union_right _ hp
    · exact mem_union_left _ (mem_union_right _ ha)

lemma last_group (hv : v ∈ c.G) (hn : v ∉ A) : c.FinalGroup A v (c.lastSites A) := by
  refine ⟨disjoint_union_left.mpr ⟨c.lt,c.gt.mono_left sdiff_subset⟩,
    fun h => (h (mem_union_right _ (mem_sdiff.mpr ⟨hv,hn⟩))).elim,?_⟩
  intro _ x hx
  by_cases ha : x ∈ A
  · exact mem_union_right _ ha
  · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx,ha⟩))

lemma true_step (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A) (D : Finset α)
    (hi : X ⊆ Y) (hx : X ⊆ c.L) (hy : Y ⊆ c.L ∨ Y = c.lastSites A) :
    c.HeldStep A v X Y True D := by
  have he : Y ⊆ c.lastSites A := hy.elim
    (fun h => h.trans subset_union_left) (fun h => subset_of_eq h)
  have hd := (last_clean ha).mono_left he
  have hfg {Z : Finset α} (hz : Z ⊆ c.L) : c.FinalGroup A v Z :=
    ⟨c.lt.mono_left hz,fun _ => c.lg.mono_left hz,
      fun h => (disjoint_left.mp c.lg (hz h) hv).elim⟩
  refine ⟨ha,hi,(disjoint_union_right.mp hd).1,(disjoint_union_right.mp hd).2,
    fun h => (disjoint_left.mp c.lg (hx h) hv).elim,fun _ => hfg hx,fun _ => ?_⟩
  rcases hy with h | rfl
  · exact hfg h
  · exact last_group hv hn

lemma true_last (ha : A ⊆ c.G) (hv : v ∈ c.G) (hn : v ∉ A) (D : Finset α) :
    c.HeldStep A v (c.lastSites A) (c.lastSites A) True D := by
  have hh := (true_tested ha D).rival (v := v) (F := c.lastSites A) ha
    Subset.rfl (last_clean ha) (Subset.refl (c.lastSites A)) (subset_inter Subset.rfl Subset.rfl)
    (fun _ => by rw [inter_self])
  exact ⟨ha,hh.inc,hh.old,hh.removed,hh.tested,fun _ => last_group hv hn,fun _ => last_group hv hn⟩

end Planar.Sweep.Local.Colors
end
