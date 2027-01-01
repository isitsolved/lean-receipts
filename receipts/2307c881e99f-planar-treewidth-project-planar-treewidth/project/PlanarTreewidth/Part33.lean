import PlanarTreewidth.Part32

/-!
# Solving the plane case and the final machine
-/

set_option linter.unusedSectionVars false

-- Planar.PinExpand
section
/-!
# Computing a passage with a fixed number of refinement rounds
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
variable {D : X → Type} {d : Domain x D} {B : ∀ i, Arcs (E i) (D i)}
    {t : ∀ i, Trial (E i) (V i) (D i)} {p : ∀ i, Arcs.Pick (E i) (D i)}
    {h : X → ℕ} {u : ∀ i, D i}
variable [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

open Planar.Tree Planar.Tree.Medial
variable {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {R : ∀ i, (I i).Representatives} {W : ∀ i, Finset (Fin (n i))}
    {K : X → ℕ} {M : ∀ i, Medial (I i)}
    {L : ∀ i, List (Trial (E i) (V i) (D i))}

open Planar.Tree.Medial.Packet
variable {a : MedialAccess x M R K W} {P Q S T Z : ∀ i, Finset (V i)} {b k : X → ℕ}
namespace SplitAccess
variable (c : SplitAccess a e d A B F T b)

include c

theorem expand [∀ i, Nonempty (D i)]
    (hp : Can x (fun i => a.inc.sites.subsetCode i (P i)))
    (hu : Can x (fun i => a.inc.sites.subsetCode i (U i)))
    (hl : ∀ i, (M i).Low (K i) (P i))
    (hr : ∀ i, (M i).Low (K i) (P i ∪ U i))
    (hs : ∀ i, U i \ P i ⊆ T i) :
    Produces x (fun i => pack (a.inc.sites.stepCode i)) (fun i =>
      Stage (M i) (R i) (K i) (W i) ((A i).Atom (F i)ᶜ (T i)) (b i)
        (T i) (U i) 0 (P i) (P i ∪ U i)) := by
  let v := a.inc.sites
  let H := fun i => Pending (M i) (R i) (K i) (W i) ((A i).Atom (F i)ᶜ (T i))
    (b i) (T i) (U i) (P i)
  let code := fun i (z : H i) => pack (v.stepCode i) z.steps
  let init : ∀ i, H i := fun i =>
    ⟨_,_,(c.region i).start (hl i) (hr i) (hs i)⟩
  have space : ∃ p : Bound, ∀ i (z : H i), (code i z).length ≤ p (x i).length := by
    obtain ⟨p,hp⟩ := v.step_space
    refine ⟨p,fun i z => hp i z.steps ?_⟩
    exact (Nat.le_add_left _ _).trans
      (z.valid.chain.length_le.trans (Finset.card_le_univ _))
  have solution : Produces x code (fun _ z => z.rank = 0) := by
    refine Produces.descend code (fun i => Fintype.card (V i)) (fun _ z => z.rank)
      init v.count (v.initial_code hp hu) (fun _ => le_rfl) space ?_
    intro Y y arg z hx hz
    obtain ⟨l,hc,hw⟩ := (c.pull arg hx).round (l := fun j => (z j).steps)
      (k := fun j => (z j).rank) (U := fun j => U (arg j)) (P := fun j => P (arg j))
      (Q := fun j => P (arg j) ∪ U (arg j)) hz (fun j => (z j).valid)
    exact ⟨fun j => ⟨_,l j,hw j⟩,hc,fun _ => le_rfl⟩
  obtain ⟨z,hz,hk⟩ := solution
  refine ⟨fun i => (z i).steps,hz,?_⟩
  intro i
  have := (z i).valid
  rw [hk i] at this
  exact this

theorem steps [∀ i, Nonempty (D i)] : PacketSteps a T := by
  intro Y y arg P U hx hp hu hl hr hs hm
  obtain ⟨l,hc,hw⟩ := (c.pull arg hx).expand (P := P) (U := U) hp hu hl hr hs
  exact ⟨l,hc,fun j => (hw j).complete (c.region (arg j)) (hm j)⟩

end SplitAccess

end Planar.Stack
end

-- Planar.PinFind
section
/-!
# Recovering a valid trial from any nontrivial pin row

The sampling algorithm can keep duplicate rows. During reconstruction
we require equality of the pin lists and validity, with no particular
preference among ties.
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

variable {r : ∀ i, List (Finset (V i))}

include a in
theorem height_code : Can x (fun i => unary (Packet.height (K i))) :=
  a.inc.capacity.divide 6000 (by decide)

omit [∀ i, DecidableEq (E i)] in
include s in
theorem execute_trial (ht : TrialAccess e a.inc.sites d t) :
    TrialRun e a.inc.sites d t B (fun i => Packet.height (K i)) :=
  ⟨ht,s.radial,height_code (a := a),fun i => Packet.height_pos (s.capacity i)⟩

def goodTrial (i : X) (r : List (Finset (V i))) (t : Trial (E i) (V i) (D i)) :=
  t.Valid (B i) (A i) (s.parent i) (Packet.height (K i)) (R i).site (W i) ∧
  t.pins (B i) (A i) (Packet.height (K i)) = r

theorem test_trial (ht : TrialAccess e a.inc.sites d t)
    (hr : Can x (fun i => pack (a.inc.sites.subsetCode i) (r i))) :
    Decides x (fun i => s.goodTrial i (r i) (t i)) := by
  have g := s.execute_trial ht
  have hv := g.valid s.ordinary s.access (Domain.fin a.inc.order)
    (r := fun i => (R i).site) (W := W) a.representatives a.inc.candidate
  exact hv.and (Decides.eq (repr := fun i => pack (a.inc.sites.subsetCode i))
    (fun i => Pack.injective (a.inc.sites.subsetCode_injective i)) (g.pins s.ordinary) hr)

theorem find_trial (hr : Can x (fun i => pack (a.inc.sites.subsetCode i) (r i)))
    (hm : ∀ i, r i ∈ s.rows i) (hn : ∀ i, r i ≠ [Finset.univ]) :
    ∃ t, TrialAccess e a.inc.sites d t ∧ ∀ i, s.goodTrial i (r i) (t i) := by
  let c := trialCode e a.inc.sites d
  let arg := fun u : Entry s.trials => u.arg
  have hx := Can.outer x c s.trials
  have h := (s.pull arg hx).test_trial (t := fun u : Entry s.trials => u.val)
    (r := fun u : Entry s.trials => r u.arg)
    (TrialAccess.of_code (t := fun u : Entry s.trials => u.val) (Can.item x c s.trials)) (hr.inEntry c s.trials)
  obtain ⟨t,ho,hc⟩ := s.listed.chooseEntry (fun i => s.goodTrial i (r i)) h
    (fun i => (Packet.mem_collect.mp (hm i)).resolve_left (hn i))
  exact ⟨t,TrialAccess.of_code hc,fun i => (ho i).2⟩

end PinSystem
end Planar.Stack
end

-- Planar.PinRecover
section
/-!
# Extracting the trial before reconstructing a passage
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

end PinSystem

namespace PacketSteps
variable {a : MedialAccess x M R K W} {r : ∀ i, List (Finset (V i))}

theorem trivial_row (h : ∀ i, r i = [Finset.univ]) :
    PacketSteps a (fun i => Row.free (r i)) := by
  intro Y y arg P U _ _ _ _ _ sub _
  refine ⟨fun _ => [],Can.const _ [],?_⟩
  intro j
  have hh : U j ⊆ P j := by
    intro w hw
    by_contra hn
    have := sub j (Finset.mem_sdiff.mpr ⟨hw,hn⟩)
    simp [h,Row.free,joinMasks] at this
  dsimp only
  rw [Finset.union_eq_left.mpr hh]
  exact ⟨.nil _,Sweep.Model.under_nil⟩

theorem cases_on {test : X → Prop} (ht : Decides x test)
    (yes : PacketSteps (a.pull (fun u : {i // test i} => u.val) (Can.refl _))
      (fun u => U u.val))
    (no : PacketSteps (a.pull (fun u : {i // ¬test i} => u.val) (Can.refl _))
      (fun u => U u.val)) : PacketSteps a U := by
  intro Y y arg P Z hx hp hz hl hr hs hm
  apply Produces.branch ((ht.reindex arg).after hx)
  · let f := fun u : {j // test (arg j)} => u.val
    exact yes (fun u => ⟨arg (f u),u.property⟩) (fun u => P (f u)) (fun u => Z (f u))
      (hx.reindex f) (hp.reindex f) (hz.reindex f)
      (fun u => hl (f u)) (fun u => hr (f u)) (fun u => hs (f u)) (fun u => hm (f u))
  · let f := fun u : {j // ¬test (arg j)} => u.val
    exact no (fun u => ⟨arg (f u),u.property⟩) (fun u => P (f u)) (fun u => Z (f u))
      (hx.reindex f) (hp.reindex f) (hz.reindex f)
      (fun u => hl (f u)) (fun u => hr (f u)) (fun u => hs (f u)) (fun u => hm (f u))

end PacketSteps

namespace PinSystem
variable {a : MedialAccess x M R K W} (s : PinSystem a e d A B)

def FromTrials : Prop :=
  ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (hx : Can y (fun j => x (arg j)))
    (t : ∀ j, Trial (E (arg j)) (V (arg j)) (D (arg j))),
    TrialAccess (e.pull arg hx) (a.inc.sites.pull arg hx) (d.pull arg hx) t →
    (∀ j, (t j).Valid (B (arg j)) (A (arg j)) (s.parent (arg j))
      (Packet.height (K (arg j))) (R (arg j)).site (W (arg j))) →
    PacketSteps (a.pull arg hx) (fun j =>
      (t j).free (B (arg j)) (A (arg j)) (Packet.height (K (arg j))))

theorem walks (h : s.FromTrials) : s.Walks := by
  intro Y y arg r hx hr hm
  let v := a.inc.sites.pull arg hx
  have he := Decides.eq (repr := fun j => pack (v.subsetCode j)) (a := r)
    (b := fun _ => [Finset.univ]) (fun j => Pack.injective (v.subsetCode_injective j))
    hr (v.univSet.pair (Can.const y []))
  apply PacketSteps.cases_on he
  · exact PacketSteps.trivial_row
      (a := (a.pull arg hx).pull (fun u : {j // r j = [Finset.univ]} => u.val) (Can.refl _))
      (r := fun u : {j // r j = [Finset.univ]} => r u.val)
      (fun u => u.property)
  let f := fun u : {j // ¬r j = [Finset.univ]} => u.val
  let g := arg ∘ f
  have hk := hx.reindex f
  obtain ⟨t,ht,ho⟩ := (s.pull g hk).find_trial (r := fun u => r (f u))
    (hr.reindex f) (fun u => hm (f u)) (fun u => u.property)
  have heq : (fun u => Row.free (r (f u))) =
      (fun u => (t u).free (B (g u)) (A (g u)) (Packet.height (K (g u)))) := by
    funext u
    rw [← (ho u).2,Packet.free_eq]
  change PacketSteps (a.pull g hk) (fun u => Row.free (r (f u)))
  rw [heq]
  exact h g hk t ht (fun u => (ho u).1)

end PinSystem
end Planar.Stack
end

-- Planar.PinSolver
section
/-!
# Passages for every row of the computed catalog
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

variable [∀ i, Nonempty (E i)] [∀ i, Nonempty (D i)] [∀ i, Nonempty (V i)]

theorem of_valid (ht : TrialAccess e a.inc.sites d t)
    (hv : ∀ i, (t i).Valid (B i) (A i) (s.parent i) (Packet.height (K i)) (R i).site (W i)) :
    PacketSteps a (fun i => (t i).free (B i) (A i) (Packet.height (K i))) := by
  let g := s.execute_trial ht
  have hc : SplitAccess a e d A B
      (fun i => (t i).forest (B i) (s.parent i) (Packet.height (K i)))
      (fun i => (t i).free (B i) (A i) (Packet.height (K i)))
      (fun i => Packet.budget (Packet.height (K i))) := by
    refine ⟨s.ordinary,s.radial,g.forest s.access,g.free s.ordinary,
      ((height_code (a := a)).scale 18).plus 2,?_⟩
    intro i
    exact ⟨_,_,Packet.construct (s.dual i) (s.localArcs i) (s.picks i)
      (s.order i) (s.capacity i) (s.size i) (hv i)⟩
  intro Y y arg
  exact hc.steps arg

theorem solve : s.Walks := by
  apply s.walks
  intro Y y arg hx t ht hv
  exact (s.pull arg hx).of_valid ht hv

end PinSystem

end Planar.Stack
end

-- Planar.TreeWalkerState
section
/-!
# Recording a witness during the bounded completion search

A successful gain adds the projected initialSegment to the running passage.
All movements remain permitted for the initial domain, even though
each new gain call has a smaller domain.
-/

namespace Planar.Tree.Medial.Completion
open Planar.Sweep
open scoped Classical

variable {α V : Type} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {es : Demand.Edges α} {ds : Demand.Charges α} {masks : Finset α → Prop}
    {c q : ℤ} {P T U Z : Finset α} {p : List (Step α)}

structure RunState (M : Medial I) (es : Demand.Edges α) (ds : Demand.Charges α)
    (masks : Finset α → Prop) (c q : ℤ) (P : Finset α) where
  pos : Finset α
  trace : List (Step α)
  path : (model es ds masks c P).Passage P pos trace
  cap : (model es ds masks c P).Under (· < Demand.cap q) trace
  connected : (M.graph.induce (pos : Set α)).Connected
  same : Possible es ds masks c q P ↔ Possible es ds masks c q pos

namespace RunState

variable (s : RunState M es ds masks c q P)

def Active : Prop := (model es ds masks c s.pos).Gain (· < Demand.cap q) s.pos Finset.univ

noncomputable def rank :=
  if s.Active then Fintype.card α - s.pos.card else 0

omit [DecidableEq V] in
lemma rank_le : s.rank ≤ Fintype.card α - s.pos.card := by
  unfold rank
  split <;> simp

omit [DecidableEq V] in
lemma rank_zero (h : s.pos = Finset.univ) : s.rank = 0 :=
  Nat.eq_zero_of_le_zero (by simpa only [h,Finset.card_univ,Nat.sub_self] using s.rank_le)

omit [DecidableEq V] in
lemma inactive (h : ¬s.Active) : s.rank = 0 := if_neg h

lemma result (hp : M.Pricing K es ds c q) (hm : M.Coherent) (h : s.rank = 0) :
    s.pos = Finset.univ ↔ Possible es ds masks c q P := by
  rw [s.same]
  constructor
  · intro heq
    rw [heq]
    exact .refl _
  · intro hr
    by_contra hn
    have hg : s.Active := hr.gain hp hm (SimpleGraph.induce_connected_iff_walks.mp s.connected).1 hn
    rw [rank,if_pos hg] at h
    exact hn (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ]; exact Nat.sub_eq_zero_iff_le.mp h))

lemma advance (hp : M.Pricing K es ds c q) (hm : M.Coherent)
    (hpath : (model es ds masks c s.pos).Passage s.pos U p)
    (hcap : (model es ds masks c s.pos).Under (· < Demand.cap q) p)
    (hlt : (model es ds masks c s.pos).price U < (model es ds masks c s.pos).price s.pos)
    (hmin : (model es ds masks c s.pos).MinOn s.pos U T) :
    ∃ t : RunState M es ds masks c q P,
      t.pos = T ∧ t.trace = s.trace ++ project (· ∩ T) p ∧ t.rank ≤ s.rank - 1 := by
  have hr : (model es ds masks c s.pos).Reaches (· < Demand.cap q) s.pos U :=
    ⟨p,hpath,hcap⟩
  have ha := Advance.of_minimum hr hlt hmin
  have hact : s.Active := ⟨U,Finset.subset_univ _,hr,hlt⟩
  have hl := laws es ds masks c s.pos
  have hh := hpath.meet hl T
  rw [Finset.inter_eq_left.mpr hmin.lower,Finset.inter_eq_right.mpr hmin.upper] at hh
  have hpass : (model es ds masks c P).Passage s.pos T (project (· ∩ T) p) := by
    refine Names.transfer_steps hh ?_
    intro e he
    exact Permitted.enlarge (hh.mem he).2.2.2 (compl_le_compl s.path.subset)
  have hc : (model es ds masks c P).Under (· < Demand.cap q) (project (· ∩ T) p) := by
    intro e he
    obtain ⟨a,ha,_,rfl⟩ := mem_project.mp he
    obtain ⟨_,hxy,hyt,_⟩ := hpath.mem ha
    exact lt_of_le_of_lt (hl.meet_le hxy.1 (hmin.le
      (hmin.lower.trans Finset.subset_union_right) (Finset.union_subset hyt hmin.upper))) (hcap _ ha)
  let t : RunState M es ds masks c q P := ⟨T,_,s.path.append hpass,
    Model.under_append.mpr ⟨s.cap,hc⟩,ha.connected hp hm s.connected,s.same.trans ha.iff⟩
  refine ⟨t,rfl,rfl,t.rank_le.trans ?_⟩
  change Fintype.card α - T.card ≤ s.rank - 1
  rw [rank,if_pos hact]
  have := Finset.card_lt_card ha.strict
  omega

private lemma reverse_under {B : Type} {m : Model α B} {cap : B → Prop}
    (hs : m.StepSymmetric) (hp : m.Passage Zᶜ Finset.univ p) (hc : m.Under cap p) :
    m.Passage ∅ Z (revPass p) ∧ m.Under cap (revPass p) := by
  have hr : m.Passage ∅ Z (revPass p) := by
    have hh := hp.reverse
    rw [Finset.compl_univ,compl_compl] at hh
    exact Names.transfer_steps hh (fun _ he => (hh.mem he).2.2.2)
  refine ⟨hr,?_⟩
  intro e he
  unfold Model.key
  rw [← hs (hr.mem he).2.1.1]
  exact hc _ (mem_revPass.mp he)

omit [DecidableEq V] in
lemma finish (t : RunState M es ds masks c q Zᶜ) (h : t.pos = Finset.univ) :
    (marked es ds masks c Z).Passage ∅ Z (revPass t.trace) ∧
      (marked es ds masks c Z).Under (· < Demand.cap q) (revPass t.trace) := by
  have hp := t.path
  have hc := t.cap
  unfold model at hp hc
  rw [compl_compl,h] at hp
  rw [compl_compl] at hc
  exact reverse_under (m := marked es ds masks c Z) (refined_symmetric _ _ _) hp hc

end RunState
end Planar.Tree.Medial.Completion
end

-- Planar.TreeWalkerCan
section
/-!
# Compiling the completion search

Each state stores the current shore and a passage from the initial
shore. The decreasing rank is a proof device. Its value need not be
encoded on the work tape.
-/

namespace Planar.Stack.NameAccess
open Planar.Tree Planar.Sweep Planar.Tree.Medial Planar.Tree.Medial.Completion

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {es : ∀ i, Demand.Edges (V i)}
    {ds : ∀ i, Demand.Charges (V i)} {c q : X → ℤ}
    {S : ∀ i, Finset (N i)} {U : ∀ i, Finset (V i)}

structure WalkerAccess (a : NameAccess x A P) (es : ∀ i, Demand.Edges (V i))
    (ds : ∀ i, Demand.Charges (V i)) (c q : X → ℤ) : Prop where
  gains : a.Gains es ds c q
  edges : Can x (fun i => pack (Cut.Hyper.edgeCode a.sites i) (es i))
  demands : Can x (fun i => pack (Cut.Hyper.demandCode a.sites i) (ds i))
  pricing : ∀ i, (M i).Pricing (K i) (es i) (ds i) (c i) (q i)

namespace WalkerAccess
variable (w : a.WalkerAccess es ds c q)
    {s : ∀ i, RunState (M i) (es i) (ds i) ((A i).masks (S i)) (c i) (q i) (U i)}

include w in
theorem pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    (a.pull arg hx).WalkerAccess (fun j => es (arg j)) (fun j => ds (arg j)) (c ∘ arg) (q ∘ arg) :=
  ⟨w.gains.pull arg hx,hx.trans (w.edges.reindex arg),hx.trans (w.demands.reindex arg),
    fun j => w.pricing (arg j)⟩

noncomputable def code (a : NameAccess x A P) (i : X)
    (s : RunState (M i) (es i) (ds i) ((A i).masks (S i)) (c i) (q i) (U i)) : Word :=
  pair (a.sites.subsetCode i s.pos) (pack (a.sites.stepCode i) s.trace)

open Planar.Stack.Bound in
theorem space :
    ∃ b : Bound, ∀ i (s : RunState (M i) (es i) (ds i) ((A i).masks (S i)) (c i) (q i) (U i)),
      (code a i s).length ≤ b (x i).length := by
  obtain ⟨p,hp⟩ := a.sites.subsetSpace
  obtain ⟨q,hq⟩ := a.sites.stepsSpace
  refine ⟨2 * p + q + 1,?_⟩
  intro i s
  have hf := s.path.length_le
  have h₁ := Finset.card_le_univ s.pos
  simp only [code,length_pair,eval_add,eval_num,eval_mul]
  exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _ (hp i _))
    (hq i s.trace (by omega)))

include w

theorem gainStep
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (ctx : ∀ i, (A i).Context (S i))
    (ht : Can x (fun i => code a i (s i)))
    (hn : ∀ i, (s i).pos ≠ Finset.univ) (hg : ∀ i, (s i).Active) :
    Produces x (code a (es := es) (ds := ds) (S := S) (c := c) (q := q) (U := U))
      (fun i t => t.rank ≤ (s i).rank - 1) := by
  unfold code at ht
  obtain ⟨zp,hw,ok⟩ := w.gains.trace id S (fun i => (s i).pos)
    (Can.refl _) hs ht.fst ctx (fun i => (s i).connected) hn hg
  have hw' : Can x (fun i => pair (a.sites.subsetCode i (zp i).1)
      (pack (a.sites.stepCode i) (zp i).2)) := hw
  obtain ⟨T,ht',hmin⟩ := Cut.Hyper.refinedMinimum a.sites
    (fun i => Permitted (es i) (ds i) ((A i).masks (S i)) (c i) (s i).posᶜ)
    ht.fst hw'.fst w.demands w.edges
  have ha (i : X) := (s i).advance (w.pricing i) (ctx i).coherent
    (ok i).1 (ok i).2.1 (ok i).2.2 (hmin i (ok i).1.subset)
  choose t h using ha
  refine ⟨t,?_,fun i => (h i).2.2⟩
  apply (ht'.pair (ht.snd.packAppend (a.sites.meetPass hw'.snd ht'))).congr
  intro i
  simp only [code,(h i).1,(h i).2.1]

theorem properStep
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (ctx : ∀ i, (A i).Context (S i))
    (ht : Can x (fun i => code a i (s i)))
    (hn : ∀ i, (s i).pos ≠ Finset.univ) :
    Produces x (code a (es := es) (ds := ds) (S := S) (c := c) (q := q) (U := U))
      (fun i t => t.rank ≤ (s i).rank - 1) := by
  have hv := ht
  unfold code at hv
  have h : Decides x (fun i => (s i).Active) := w.gains.test id S (fun i => (s i).pos)
    (Can.refl _) hs hv.fst ctx (fun i => (s i).connected) hn
  apply Produces.branch h
  · let arg := fun i : {j // (s j).Active} => i.val
    exact (w.pull arg (Can.refl _)).gainStep (s := fun j => s (arg j))
      (hs.reindex arg) (fun j => ctx (arg j)) (ht.reindex arg) (fun j => hn (arg j))
      (fun j => j.property)
  · exact ⟨fun i => s i,ht.reindex Subtype.val,fun i => by simp [(s i).inactive i.property]⟩

theorem step
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (ctx : ∀ i, (A i).Context (S i))
    (ht : Can x (fun i => code a i (s i))) :
    Produces x (code a (es := es) (ds := ds) (S := S) (c := c) (q := q) (U := U))
      (fun i t => t.rank ≤ (s i).rank - 1) := by
  have hv := ht
  unfold code at hv
  apply Produces.branch (a.sites.eqSet hv.fst a.sites.univSet)
  · exact ⟨fun i => s i,ht.reindex Subtype.val,fun i => by simp [(s i).rank_zero i.property]⟩
  · let arg := fun i : {j // (s j).pos ≠ Finset.univ} => i.val
    exact (w.pull arg (Can.refl _)).properStep (s := fun j => s (arg j))
      (hs.reindex arg) (fun j => ctx (arg j)) (ht.reindex arg) (fun j => j.property)

theorem run
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (ctx : ∀ i, (A i).Context (S i))
    (hu : Can x (fun i => a.sites.subsetCode i (U i)))
    (hc : ∀ i, ((M i).graph.induce (U i : Set (V i))).Connected) :
    Produces x (code a (es := es) (ds := ds) (S := S) (c := c) (q := q) (U := U))
      (fun _ s => s.rank = 0) := by
  let init := fun i => (⟨U i,[],.nil _,Model.under_nil,hc i,Iff.rfl⟩ :
    RunState (M i) (es i) (ds i) ((A i).masks (S i)) (c i) (q i) (U i))
  have ht : Can x (fun i => code a i (init i)) := hu.pair (Can.const _ [])
  refine Produces.descend _ (fun i => Fintype.card (V i)) (fun _ s => s.rank) init
    a.sites.count ht (fun i => (init i).rank_le.trans (Nat.sub_le _ _)) space ?_
  intro Y y arg t hx ht
  exact (w.pull arg hx).step (s := t) (hx.trans (hs.reindex arg)) (fun j => ctx (arg j)) ht

end WalkerAccess
end Planar.Stack.NameAccess
end

-- Planar.TreeMedialComponent
section
/-!
# Connected components for the ordinary edge lists

Both the terminal test and the conversion from marked passages to
single-cover passages use this reachability computation.
-/

namespace Planar.Stack
open Planar.Tree Planar.Sweep

variable {X : Type} {x : X → Word} {V : X → Type}
    {U : ∀ i, Finset (V i)} {es : ∀ i, Demand.Edges (V i)}

namespace Domain
variable (d : Domain x V) {H : ∀ i, SimpleGraph (V i)}
    {s : ∀ i, V i} [∀ i, DecidableEq (V i)]

omit [∀ i, DecidableEq (V i)] in
theorem withinEdges (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hen : ∀ i, Demand.Enumerates (H i) (es i))
    (hu : Can x (fun i => d.subsetCode i (U i))) :
    Decides (d.product d).bind (fun u => (H u.1).Adj u.2.1 u.2.2 ∧ u.2.2 ∈ U u.1) := by
  let e := d.product d
  let Y := Σ i, V i × V i
  have hv : Can e.bind (fun u => pair (d.code u.1 u.2.1) (d.code u.1 u.2.2)) := e.var
  have ha := Decides.mem (repr := fun u : Y => Cut.Hyper.edgeCode d u.1)
    (a := fun u => u.2) (l := fun u => es u.1) (fun u => e.inj u.1) e.var (e.lift he)
  have hb := Decides.mem (repr := fun u : Y => Cut.Hyper.edgeCode d u.1)
    (a := fun u => (u.2.2,u.2.1)) (l := fun u => es u.1) (fun u => e.inj u.1)
    (hv.snd.pair hv.fst) (e.lift he)
  have hc := d.memberOf Sigma.fst (S := fun u : Y => U u.1)
    (a := fun u : Y => u.2.2) (e.lift hu) hv.snd
  exact ((ha.or hb).congr (fun u => (hen u.1 _ _).symm)).and hc

theorem region [∀ i, DecidableRel (H i).Adj]
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hen : ∀ i, Demand.Enumerates (H i) (es i))
    (hu : Can x (fun i => d.subsetCode i (U i)))
    (hs : Can x (fun i => d.code i (s i))) (hsu : ∀ i, s i ∈ U i) :
    Can x (fun i => d.subsetCode i (componentFrom (H i) (U i) (s i))) := by
  apply (d.reach (fun i v w => (H i).Adj v w ∧ w ∈ U i) s hs (d.withinEdges he hen hu)).congr
  intro i
  apply congrArg (d.table i)
  funext v
  apply propext
  constructor
  · intro h
    exact (Travel.iff_component.mp (show Travel (H i) (U i) (s i) v from ⟨hsu i,h⟩)).2
  · intro h
    exact (Travel.iff_component.mpr ⟨hsu i,h⟩).steps

theorem pickComponent
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hen : ∀ i, Demand.Enumerates (H i) (es i))
    (hu : Can x (fun i => d.subsetCode i (U i))) (hn : ∀ i, (U i).Nonempty) :
    Produces x d.subsetCode (fun i => Tree.Component (H i) (U i)) := by
  classical
  obtain ⟨v,hv,hc⟩ := d.pick (fun i v => v ∈ U i) (d.has hu) hn
  exact ⟨_,d.region he hen hu hc hv,fun i => componentFrom_spec _ (hv i)⟩

theorem connectedInduced
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hen : ∀ i, Demand.Enumerates (H i) (es i))
    (hu : Can x (fun i => d.subsetCode i (U i))) :
    Decides x (fun i => ((H i).induce (U i : Set (V i))).Connected) := by
  apply Decides.branch (d.ex (fun i v => v ∈ U i) (d.has hu))
  · let arg := fun i : {i // ∃ v, v ∈ U i} => i.val
    let a := d.pull arg (Can.refl _)
    obtain ⟨C,hc,h⟩ := a.pickComponent (H := fun j => H (arg j))
      (es := fun j => es (arg j)) (U := fun j => U (arg j))
      (he.reindex arg) (fun j => hen (arg j)) (hu.reindex arg) (fun j => j.property)
    apply (a.eqSet (S := C) (T := fun j => U (arg j)) hc (hu.reindex arg)).congr
    intro j
    constructor
    · intro heq
      rw [← heq]
      exact (h j).connected
    · intro hcon
      obtain ⟨v,hv⟩ := (h j).nonempty
      exact Finset.Subset.antisymm (h j).subset
        ((h j).contains (Finset.Subset.refl _) hcon ((h j).subset hv) hv)
  · apply (Decides.const _ False).congr
    intro j
    exact ⟨False.elim,fun h => j.property (SimpleGraph.induce_connected_iff_walks.mp h).1⟩

end Domain
end Planar.Stack
end

-- Planar.TreeSplitPassage
section
/-!
# Splitting the movements of a marked passage

Between two positions, take one whole ordinary component of the
remaining movement. A demand contained in that movement cannot meet
two of its components. Thus both resulting steps respect the original
cap. Continuing gives a passage where each step has a single direct
cover, as required for propagating the partial decompositions.
-/

namespace Planar.Tree.Medial.Names
open Planar.Sweep

variable {α V N : Type} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I} {K : ℕ}
    {R : I.Representatives} {W : Finset V} {A : M.Names R K W N} {S : Finset N}
    {es : Demand.Edges α} {ds : Demand.Charges α} {c q : ℤ} {Z : Finset α}

structure SplitState (A : M.Names R K W N) (S : Finset N) (es : Demand.Edges α)
    (ds : Demand.Charges α) (c q : ℤ) (Z : Finset α) where
  pos : Finset α
  done : List (Step α)
  rest : List (Step α)
  front : (M.progressModel K (A.Direct S) Z).Passage ∅ pos done
  direct : (M.progressModel K (A.Direct S) Z).Under id done
  back : (marked es ds (A.masks S) c Z).Passage pos Z rest
  cap : (marked es ds (A.masks S) c Z).Under (· < Demand.cap q) rest

namespace SplitState

omit [Fintype α] in
private lemma tail_of_cons {B : Type} {m : Model α B} {U Y T : Finset α} {l : List (Step α)}
    (h : m.Passage U T ((U,Y) :: l)) : m.Passage Y T l := by
  cases h with | cons _ _ ht => exact ht

variable (s : A.SplitState S es ds c q Z)

def rank := Z.card - s.pos.card

lemma done_iff : s.rank = 0 ↔ s.pos = Z :=
  ⟨fun h => Finset.eq_of_subset_of_card_le s.back.subset (Nat.sub_eq_zero_iff_le.mp h),
    fun h => by simp [rank,h]⟩

lemma finish (h : s.rank = 0) :
    (M.progressModel K (A.Direct S) Z).Passage ∅ Z s.done ∧
      (M.progressModel K (A.Direct S) Z).Under id s.done :=
  ⟨by simpa only [s.done_iff.mp h] using s.front,s.direct⟩

lemma rank_zero (h : s.rest = []) : s.rank = 0 := by
  apply s.done_iff.mpr
  have hl := (Stack.Passage.linked s.back).1
  rw [h] at hl
  exact hl.symm

lemma active (h : s.rest ≠ []) :
    s.rest = (s.pos,(s.rest.head h).2) :: s.rest.tail ∧ s.pos ⊂ (s.rest.head h).2 := by
  have he := s.back.mem (List.head_mem h)
  have heq : (s.rest.head h).1 = s.pos := by
    have hl := (Stack.Passage.linked s.back).1
    rw [← List.cons_head_tail h] at hl
    exact hl
  exact ⟨by rw [← heq,Prod.mk.eta,List.cons_head_tail],by rw [← heq]; exact he.2.1⟩

lemma advance {Y C : Finset α} {r : List (Step α)}
    (hp : M.Pricing K es ds c q) (h : s.rest = (s.pos,Y) :: r)
    (hc : Planar.Tree.Component M.graph (Y \ s.pos) C) :
    ∃ t : A.SplitState S es ds c q Z,
      t.pos = s.pos ∪ C ∧ t.done = s.done ++ [(s.pos,s.pos ∪ C)] ∧
      t.rest = (if s.pos ∪ C = Y then r else (s.pos ∪ C,Y) :: r) ∧
      t.rank ≤ s.rank - 1 := by
  let m := marked es ds (A.masks S) c Z
  let b := M.progressModel K (A.Direct S) Z
  have hb : m.Passage s.pos Z ((s.pos,Y) :: r) := h ▸ s.back
  have hu : m.Under (· < Demand.cap q) ((s.pos,Y) :: r) := h ▸ s.cap
  obtain ⟨hl,hr⟩ := Model.under_cons.mp hu
  have hc' := hp.component.mp hc
  have h₁ : s.pos ⊂ s.pos ∪ C := by
    obtain ⟨a,ha⟩ := hc.nonempty
    exact ⟨Finset.subset_union_left,fun hs =>
      (Finset.mem_sdiff.mp (hc.subset ha)).2 (hs (Finset.mem_union_right _ ha))⟩
  have h₂ : s.pos ∪ C ⊆ Y :=
    Finset.union_subset (hb.mem List.mem_cons_self).2.1.1 (hc.subset.trans Finset.sdiff_subset)
  have he := refined_no_split (Sweep.Permitted es ds (A.masks S) c Z)
    hc.subset hp.spans (by
      rintro ⟨e,he,hsub,hs⟩
      exact hc'.closed (Links.of_split he hsub hs))
  have hl' : m.step s.pos (s.pos ∪ C) < Demand.cap q := lt_of_le_of_lt he.1 hl
  have hr' : m.step (s.pos ∪ C) Y < Demand.cap q := lt_of_le_of_lt he.2 hl
  have hdir : b.step s.pos (s.pos ∪ C) := (hp.movement _ _ h₁.1).mp
    ((Demand.refined_step_lt ..).mp hl')
  have ht : Sweep.Permitted es ds (A.masks S) c Z (Y \ s.pos) :=
    (hb.mem List.mem_cons_self).2.2.2
  obtain ⟨D,hcd,hdz,hd⟩ := ht hc'
  have ha : b.permit ((s.pos ∪ C) \ s.pos) := by
    refine ⟨D,?_,hdz,(direct_iff hp).mpr hd⟩
    intro x hx
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    exact hcd ((Finset.mem_union.mp hx).resolve_left hn)
  have tail : m.Passage Y Z r := tail_of_cons hb
  let l := if s.pos ∪ C = Y then r else (s.pos ∪ C,Y) :: r
  have hh : m.Passage (s.pos ∪ C) Z l ∧ m.Under (· < Demand.cap q) l := by
    unfold l
    split
    next hy => exact ⟨hy.symm ▸ tail,hr⟩
    next hy =>
      exact ⟨.cons (Finset.ssubset_iff_subset_ne.mpr ⟨h₂,hy⟩)
        (ht.hered (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h₁.1)) tail,
        Model.under_cons.mpr ⟨hr',hr⟩⟩
  let t : A.SplitState S es ds c q Z := ⟨s.pos ∪ C,s.done ++ [(s.pos,s.pos ∪ C)],l,
    s.front.append (.single h₁ ha),
    Model.under_append.mpr ⟨s.direct,Model.under_cons.mpr ⟨hdir,Model.under_nil⟩⟩,
    hh.1,hh.2⟩
  refine ⟨t,rfl,rfl,rfl,?_⟩
  change Z.card - (s.pos ∪ C).card ≤ Z.card - s.pos.card - 1
  have hh' := Finset.card_lt_card h₁
  omega

end SplitState
end Planar.Tree.Medial.Names
end

-- Planar.TreeSingleCoverCan
section
/-!
# Polynomial conversion to passages with single direct covers
-/

namespace Planar.Stack
open Planar.Tree Planar.Sweep Planar.Tree.Medial

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)}
    {S : ∀ i, Finset (N i)} {Z : ∀ i, Finset (V i)}
    {es : ∀ i, Demand.Edges (V i)} {ds : ∀ i, Demand.Charges (V i)} {c q : X → ℤ}

namespace Domain
variable (d : Domain x V)

noncomputable def splitCode (i : X)
    (s : (A i).SplitState (S i) (es i) (ds i) (c i) (q i) (Z i)) : Word :=
  pair (d.subsetCode i s.pos)
    (pair (pack (d.stepCode i) s.done) (pack (d.stepCode i) s.rest))

open Planar.Stack.Bound in
theorem splitSpace :
    ∃ b : Bound, ∀ i (s : (A i).SplitState (S i) (es i) (ds i) (c i) (q i) (Z i)),
      (d.splitCode i s).length ≤ b (x i).length := by
  obtain ⟨p,hp⟩ := d.subsetSpace
  obtain ⟨q,hq⟩ := d.stepsSpace
  refine ⟨2 * p + (2 * q + q + 1) + 1,?_⟩
  intro i s
  have hf := s.front.length_le
  have hb := s.back.length_le
  have h₁ := Finset.card_le_univ s.pos
  have h₂ := Finset.card_le_univ (Z i)
  simp only [splitCode,length_pair,eval_add,eval_num,eval_mul]
  exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _ (hp i _))
    (Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _ (hq i s.done (by omega)))
      (hq i s.rest (by omega)))))

variable {s : ∀ i, (A i).SplitState (S i) (es i) (ds i) (c i) (q i) (Z i)}

theorem splitMove
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hp : ∀ i, (M i).Pricing (K i) (es i) (ds i) (c i) (q i))
    (hs : Can x (fun i => d.splitCode i (s i))) (hn : ∀ i, (s i).rest ≠ []) :
    Produces x (fun i => d.splitCode i (A := A) (S := S) (es := es)
        (ds := ds) (c := c) (q := q) (Z := Z))
      (fun i t => t.rank ≤ (s i).rank - 1) := by
  let U := fun i => (s i).pos
  let Y := fun i => ((s i).rest.head (hn i)).2
  let r := fun i => (s i).rest.tail
  have ha (i : X) : (s i).rest = (U i,Y i) :: r i ∧ U i ⊂ Y i := (s i).active (hn i)
  unfold splitCode at hs
  have hh : Can x (fun i => pair (pair (d.subsetCode i (U i)) (d.subsetCode i (Y i)))
      (pack (d.stepCode i) (r i))) := by
    apply hs.snd.snd.congr
    intro i
    exact congrArg (pack (d.stepCode i)) (ha i).1
  obtain ⟨C,hc,hcom⟩ := d.pickComponent (H := fun i => (M i).graph) he (fun i => (hp i).edges)
    (d.diff hh.fst.snd hh.fst.fst) (fun i => Finset.sdiff_nonempty.mpr (ha i).2.2)
  choose t ht using fun i => (s i).advance (hp i) (ha i).1 (hcom i)
  refine ⟨t,?_,fun i => (ht i).2.2.2⟩
  have hu := d.union hh.fst.fst hc
  have more : Can x (fun i => pack (d.stepCode i) [(U i,U i ∪ C i)]) :=
    (hh.fst.fst.pair hu).pair (Can.const _ [])
  have front := hs.snd.fst.packAppend more
  have rest := (d.eqSet hu hh.fst.snd).ite hh.snd ((hu.pair hh.fst.snd).pair hh.snd)
  apply (hu.pair (front.pair rest)).congr
  intro i
  simp only [splitCode,(ht i).1,(ht i).2.1,(ht i).2.2.1]
  split <;> rfl

theorem splitStep
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hp : ∀ i, (M i).Pricing (K i) (es i) (ds i) (c i) (q i))
    (hs : Can x (fun i => d.splitCode i (s i))) :
    Produces x (fun i => d.splitCode i (A := A) (S := S) (es := es)
        (ds := ds) (c := c) (q := q) (Z := Z))
      (fun i t => t.rank ≤ (s i).rank - 1) := by
  have ht := hs
  unfold splitCode at ht
  apply Produces.branch ht.snd.snd.nilList
  · exact ⟨fun i => s i,hs.reindex Subtype.val,fun i => by simp [(s i).rank_zero i.property]⟩
  · let arg := fun i : {j // (s j).rest ≠ []} => i.val
    exact (d.pull arg (Can.refl _)).splitMove (s := fun j => s (arg j))
      (he.reindex arg) (fun j => hp (arg j)) (hs.reindex arg) (fun j => j.property)

theorem splitPassage {p : ∀ i, List (Step (V i))}
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hp : ∀ i, (M i).Pricing (K i) (es i) (ds i) (c i) (q i))
    (hl : Can x (fun i => pack (d.stepCode i) (p i)))
    (path : ∀ i, (marked (es i) (ds i) ((A i).masks (S i)) (c i) (Z i)).Passage ∅ (Z i) (p i))
    (cap : ∀ i, (marked (es i) (ds i) ((A i).masks (S i)) (c i) (Z i)).Under
      (· < Demand.cap (q i)) (p i)) :
    Produces x (fun i => pack (d.stepCode i)) (fun i l =>
      let m := (M i).progressModel (K i) ((A i).Direct (S i)) (Z i)
      m.Passage ∅ (Z i) l ∧ m.Under id l) := by
  let init := fun i => (⟨∅,[],p i,.nil _,Model.under_nil,path i,cap i⟩ :
    (A i).SplitState (S i) (es i) (ds i) (c i) (q i) (Z i))
  have hs : Can x (fun i => d.splitCode i (init i)) :=
    d.emptySet.pair ((Can.const _ []).pair hl)
  have hh : Produces x (fun i => d.splitCode i (A := A) (S := S) (es := es)
        (ds := ds) (c := c) (q := q) (Z := Z)) (fun _ s => s.rank = 0) := by
    refine Produces.descend _ (fun i => Fintype.card (V i)) (fun _ s => s.rank) init
      d.count hs (fun i => (Nat.sub_le _ _).trans (Finset.card_le_univ (Z i))) d.splitSpace ?_
    intro Y y arg t hx ht
    exact (d.pull arg hx).splitStep (s := t) (hx.trans (he.reindex arg)) (fun j => hp (arg j)) ht
  obtain ⟨t,ht,valid⟩ := hh
  unfold splitCode at ht
  exact ⟨fun i => (t i).done,ht.snd.fst,fun i => (t i).finish (valid i)⟩

end Domain
end Planar.Stack
end

-- Planar.TreeProbes
section
/-!
# Terminal probes with positive witnesses

First test membership, the forbidden mask and both sides of the disk.
On eligible names the completion search decides reachability. Reversing
its recorded passage and splitting the movements returns a witness
suitable for the certificate propagation routine.
-/

namespace Planar.Stack.NameAccess
open Planar.Tree Planar.Sweep Planar.Tree.Medial Planar.Tree.Medial.Completion

variable {X : Type} {x : X → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {es : ∀ i, Demand.Edges (V i)}
    {ds : ∀ i, Demand.Charges (V i)} {c q : X → ℤ}
    {S : ∀ i, Finset (N i)} {v : ∀ i, N i}

namespace WalkerAccess
variable (w : a.WalkerAccess es ds c q)
include w

theorem terminal
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i))) :
    Decides x (fun i => (A i).Terminal (S i) (v i)) := by
  have hu := a.upper.call id v (Can.refl x) hv
  have hr := a.rep.call id v (Can.refl x) hv
  have h₁ := (a.names.member hs hv).neg
  have h₂ := (a.sites.eqSet hu a.sites.univSet).neg
  have h₃ := a.sites.connectedInduced (H := fun i => (M i).graph) w.edges
    (fun i => (w.pricing i).edges) hr
  have h₄ := a.sites.connectedInduced (H := fun i => (M i).graph) w.edges
    (fun i => (w.pricing i).edges) (a.sites.compl hr)
  exact (h₁.and (h₂.and (h₃.and h₄))).congr (fun _ =>
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.unmarked,h.forbidden,h.disk⟩⟩)

theorem eligible
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i)))
    (ctx : ∀ i, (A i).Context (S i)) (ht : ∀ i, (A i).Terminal (S i) (v i)) :
    Decides x (fun i => Success (A i) (S i) (v i)) := by
  have hr := a.rep.call id v (Can.refl x) hv
  obtain ⟨s,h,done⟩ := w.run hs ctx (a.sites.compl hr) (fun i => (ht i).disk.2)
  unfold code at h
  apply (a.sites.eqSet h.fst a.sites.univSet).congr
  intro i
  rw [Success,and_iff_right (ht i),Names.built_iff_marked (w.pricing i),← possible_iff]
  exact (s i).result (w.pricing i) (ctx i).coherent (done i)

theorem test
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i)))
    (ctx : ∀ i, (A i).Context (S i)) :
    Decides x (fun i => Success (A i) (S i) (v i)) := by
  apply Decides.branch (w.terminal hs hv)
  · let arg := fun i : {j // (A j).Terminal (S j) (v j)} => i.val
    exact (w.pull arg (Can.refl _)).eligible (S := fun j => S (arg j)) (v := fun j => v (arg j))
      (hs.reindex arg) (hv.reindex arg) (fun j => ctx (arg j)) (fun j => j.property)
  · exact (Decides.const _ False).congr (fun i => ⟨False.elim,fun h => i.property h.1⟩)

theorem trace
    (hs : Can x (fun i => a.names.subsetCode i (S i)))
    (hv : Can x (fun i => a.names.code i (v i)))
    (ctx : ∀ i, (A i).Context (S i)) (ht : ∀ i, Success (A i) (S i) (v i)) :
    Produces x (fun i => pack (a.sites.stepCode i)) (fun i => Route (A i) (S i) (v i)) := by
  have hr := a.rep.call id v (Can.refl x) hv
  obtain ⟨s,h,done⟩ := w.run hs ctx (a.sites.compl hr) (fun i => (ht i).1.disk.2)
  have he (i : X) : (s i).pos = Finset.univ :=
    ((s i).result (w.pricing i) (ctx i).coherent (done i)).mpr
      (possible_iff.mpr (Names.marked_of_built (w.pricing i) (ht i).2))
  have ok (i : X) := RunState.finish (s i) (he i)
  unfold code at h
  exact a.sites.splitPassage (A := A) (S := S) (Z := fun i => (A i).rep (v i))
    w.edges w.pricing (a.sites.reversePass h.snd) (fun i => (ok i).1) (fun i => (ok i).2)

end WalkerAccess

theorem Gains.probes (g : a.Gains es ds c q)
    (he : Can x (fun i => pack (Cut.Hyper.edgeCode a.sites i) (es i)))
    (hd : Can x (fun i => pack (Cut.Hyper.demandCode a.sites i) (ds i)))
    (hp : ∀ i, (M i).Pricing (K i) (es i) (ds i) (c i) (q i)) :
    a.Probes := by
  have w : a.WalkerAccess es ds c q := ⟨g,he,hd,hp⟩
  constructor
  · intro Y y arg T z hx
    exact (w.pull arg hx).test (S := T) (v := z)
  · intro Y y arg T z hx
    exact (w.pull arg hx).trace (S := T) (v := z)

end Planar.Stack.NameAccess
end

-- Planar.MachineSearchState
section
/-!
# State of the candidate search

A live state carries a certificate table. A completed state additionally
carries the answer and, on success, its bounded partial decomposition.
-/

namespace Planar.Stack
open Planar.Tree

section
variable {m k : ℕ} {α T : Type} [DecidableEq α] [Fintype α]
    {g : SimpleGraph (Fin m)} {J : Incidence g α} {M : Medial J}
    {R : J.Representatives} {w : Finset (Fin m)} {A : M.Names R k w T}

structure SearchState (A : M.Names R k w T) where
  table : Marks A
  done : Bool
  output : Bool × Fragment g k
  valid : done = true → (Small g k → output.1 = true) ∧ (output.1 = true → w ⊆ output.2.covered)

namespace SearchState

def live (b : Marks A) : SearchState A :=
  ⟨b,false,(false,Fragment.star g ∅ (Nat.zero_le k)),by simp⟩

def rank [Fintype T] (s : SearchState A) : ℕ :=
  if s.done then 0 else Fintype.card T + 1 - s.table.marked.card

theorem done_of_zero [Fintype T] {s : SearchState A} (hz : s.rank = 0) : s.done = true := by
  by_contra hn
  rw [rank,if_neg hn] at hz
  have := Finset.card_le_univ s.table.marked
  omega

end SearchState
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
    {b : ∀ i, Marks (A i)} {s : ∀ i, SearchState (A i)}

noncomputable def stateCode (a : NameAccess x A P) (i : X) (s : SearchState (A i)) :=
  pair (a.markCode i s.table) (s.done :: checkCode s.output)

theorem table (hs : Can x (fun i => a.stateCode i (s i))) :
    Can x (fun i => a.markCode i (s i).table) := by
  unfold stateCode at hs
  exact hs.fst

theorem done (hs : Can x (fun i => a.stateCode i (s i))) :
    Decides x (fun i => (s i).done = true) := by
  unfold stateCode at hs
  exact (hs.snd.test (fun b => b.getD false)).decides (fun _ => Iff.rfl)

theorem live (hb : Can x (fun i => a.markCode i (b i))) :
    Can x (fun i => a.stateCode i (SearchState.live (b i))) := by
  have hc := Fragment.start (x := x) G (K := K) (U := fun _ => ∅) (fun _ => Nat.zero_le _)
    (Can.emptySet n)
  exact hb.pair ((hc.cons false).cons false)

open Planar.Stack.Bound in
theorem stateSpace (g : a.Bridges) :
    ∃ q : Bound, ∀ i s, (a.stateCode i s).length ≤ q (x i).length := by
  obtain ⟨p,hp⟩ := markSpace g
  obtain ⟨q,hq⟩ := Fragment.space G K g.inc.order
  refine ⟨2 * p + (q + 2) + 1,?_⟩
  intro i s
  simp only [stateCode,length_pair,checkCode,List.length_cons,eval_add,eval_num,eval_mul]
  have := hp i s.table
  have := hq i s.output.2
  omega

theorem finish [∀ i, Fintype (N i)] {bound : X → ℕ}
    (hb : Can x (fun i => a.markCode i (b i))) (h : Certifies x G K W) :
    Produces x a.stateCode (fun i s => s.rank ≤ bound i) := by
  obtain ⟨q,hq,ok⟩ := h
  let t := fun i => (⟨b i,true,q i,fun _ => ok i⟩ : SearchState (A i))
  exact ⟨t,hb.pair (hq.cons true),fun i => by simp [t,SearchState.rank]⟩

theorem result [∀ i, Fintype (N i)]
    (h : Produces x a.stateCode (fun _ s => s.rank = 0)) : Certifies x G K W := by
  obtain ⟨s,hs,valid⟩ := h
  unfold stateCode at hs
  exact ⟨fun i => (s i).output,hs.snd.tail,fun i =>
    (s i).valid (SearchState.done_of_zero (valid i))⟩

end NameAccess
end Planar.Stack
end

-- Planar.MachineSearchInsert
section
/-!
# Installing a newly reached representative in the certificate table
-/

namespace Planar.Stack.NameAccess
open Planar.Tree

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {v : ∀ i, N i} {U : ∀ i, Finset (V i)}
    {S : ∀ i, Finset (N i)}
    [∀ i, DecidableEq (N i)] {r : a.Rules} {b : ∀ i, Marks (A i)}

theorem Proofs.insert (h : a.Proofs S) (hv : Can x (fun i => a.names.code i (v i)))
    (fresh : Clear x I K W (fun i => (A i).rep (v i))) :
    a.Proofs (fun i => Insert.insert (v i) (S i)) := by
  intro Y y arg u hx hu mem
  let p := fun j => u j = v (arg j)
  apply Witness.branch (a.names.eq arg hu (hx.trans (hv.reindex arg)))
  · let f := fun j : {i // p i} => arg j.val
    have hc := fresh.pull f (hx.reindex Subtype.val)
    have eq (j : {i // p i}) : (A (f j)).rep (v (f j)) = (A (f j)).rep (u j.val) :=
      congrArg (A (f j)).rep j.property.symm
    rw [funext eq] at hc
    exact hc
  · let f := fun j : {i // ¬p i} => arg j.val
    exact h f (fun j => u j.val) (hx.reindex Subtype.val) (hu.reindex Subtype.val)
      (fun j => (Finset.mem_insert.mp (mem j.val)).resolve_left j.property)

namespace Search
variable [∀ i, Fintype (N i)]

theorem more (h : Search r) (hb : Can x (fun i => a.markCode i (b i)))
    (ctx : ∀ i, (A i).Context (b i).marked)
    (yes : ∀ i, ∃ v, Success (A i) (b i).marked v) :
    Produces x a.stateCode (fun i s =>
      s.rank ≤ Fintype.card (N i) - (b i).marked.card) := by
  have hs := marked hb
  obtain ⟨v,ok,hv⟩ := h.probes.pick hs ctx yes
  have proofs : a.Proofs (fun i => (b i).marked) := lookup hb
  have hc := h.clear hs proofs hv ctx ok
  have ins := a.names.insert hv hs
  obtain ⟨c,hc',eq⟩ := Proofs.encode (proofs.insert hv hc) ins
  refine ⟨fun i => SearchState.live (c i),live hc',?_⟩
  intro i
  have he : (c i).marked = insert (v i) (b i).marked := eq i
  simp only [SearchState.live,SearchState.rank,Bool.false_eq_true,if_false,he,
    Finset.card_insert_of_notMem (ok i).1.unmarked]
  omega

theorem consistent (h : Search r) (hb : Can x (fun i => a.markCode i (b i)))
    (ctx : ∀ i, (A i).Context (b i).marked) :
    Produces x a.stateCode (fun i s =>
      s.rank ≤ Fintype.card (N i) - (b i).marked.card) := by
  let p := fun i => ∃ v, Success (A i) (b i).marked v
  apply Produces.branch (h.probes.any (marked hb) ctx)
  · let f := fun i : {j // p j} => i.val
    exact (h.pull f (Can.refl _)).more (b := fun i => b (f i)) (hb.reindex f)
      (fun i => ctx (f i)) (fun i => i.property)
  · let f := fun i : {j // ¬p j} => i.val
    refine finish (a := a.pull f (Can.refl _)) (b := fun i => b (f i))
      (hb.reindex f) (Certifies.reject ?_)
    exact fun i hg => i.property (h.complete (f i) _ (ctx (f i)) hg)

end Search
end Planar.Stack.NameAccess
end

-- Planar.MachineSearch
section
/-!
# Physical candidate search from the fork and terminal routines

Every round saturates the marked set with actual certificates. A
conflict constructs a local decomposition. If there is no conflict,
the terminal scan either rejects or supplies an additional marked name.
The remaining number of unmarked names bounds the number of such scans.
-/

namespace Planar.Stack.NameAccess.Search
open Planar.Tree

variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ} {V N : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {M : ∀ i, Medial (I i)} {R : ∀ i, (I i).Representatives}
    {W : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, (M i).Names (R i) (K i) (W i) (N i)} {P : ∀ i, (A i).Pins}
    {a : NameAccess x A P} {v : ∀ i, N i} {U : ∀ i, Finset (V i)}
    {S : ∀ i, Finset (N i)}
    [∀ i, DecidableEq (N i)] [∀ i, Fintype (N i)]
    {r : a.Rules} {b : ∀ i, Marks (A i)} {s : ∀ i, SearchState (A i)}

theorem saturated (h : Search r) (hb : Can x (fun i => a.markCode i (b i)))
    (closed : ∀ i, (A i).Closed (b i).marked) :
    Produces x a.stateCode (fun i s =>
      s.rank ≤ Fintype.card (N i) - (b i).marked.card) := by
  let p := fun i => (A i).Conflict (b i).marked
  apply Produces.branch (a.conflict (marked hb))
  · let f := fun i : {j // p j} => i.val
    let d := a.pull f (Can.refl _)
    have ht : Can (fun i => x (f i)) (fun i => d.markCode i (b (f i))) := hb.reindex f
    have hc := Proofs.conflict (lookup ht) (h.bridges.pull f (Can.refl _))
      (marked ht) (fun i => i.property)
    exact finish ht (Certifies.accept hc)
  · let f := fun i : {j // ¬p j} => i.val
    exact (h.pull f (Can.refl _)).consistent (b := fun i => b (f i)) (hb.reindex f)
      (fun i => ⟨h.ordinary (f i),h.large (f i),h.balanced (f i),closed (f i),i.property⟩)

theorem round (h : Search r) (hb : Can x (fun i => a.markCode i (b i))) :
    Produces x a.stateCode (fun i s =>
      s.rank ≤ Fintype.card (N i) - (b i).marked.card) := by
  obtain ⟨c,hc,ok⟩ := Rules.closureState (r := r) h.forks h.bridges (marked hb) (lookup hb)
  have he (i : X) : (c i).marked = Marking.close (r.test i) (b i).marked := ok i
  have closed (i : X) : (A i).Closed (c i).marked := by
    rw [he]
    exact (r.tests i).closed (h.ordinary i).toCoherent _
  refine (h.saturated hc closed).mono ?_
  intro i s hs
  have sub : (b i).marked ⊆ (c i).marked := by
    rw [he]
    exact Marking.le_rounds _ _ _
  exact hs.trans (Nat.sub_le_sub_left (Finset.card_le_card sub) _)

theorem advance (h : Search r) (hs : Can x (fun i => a.stateCode i (s i))) :
    Produces x a.stateCode (fun i t => t.rank ≤ (s i).rank - 1) := by
  apply Produces.branch (done hs)
  · exact ⟨fun i => s i,hs.reindex Subtype.val,fun i => by
      simp [SearchState.rank,i.property]⟩
  · let f := fun i : {j // (s j).done ≠ true} => i.val
    have hc := (h.pull f (Can.refl _)).round (b := fun i => (s (f i)).table)
      ((table hs).reindex f)
    refine hc.mono ?_
    intro i t ht
    have he : (s i).done ≠ true := i.property
    have hz : (s i).rank = Fintype.card (N i.val) + 1 - (s i).table.marked.card :=
      if_neg he
    rw [hz]
    change t.rank ≤ Fintype.card (N i.val) - (s i).table.marked.card at ht
    omega

theorem certifies (h : Search r) : Certifies x G K W := by
  obtain ⟨b,hb,_⟩ := Proofs.encode (Proofs.empty a) a.names.emptySet
  apply result (a := a)
  refine Produces.descend a.stateCode (fun i => Fintype.card (N i) + 1)
    (fun _ s => s.rank) (fun i => SearchState.live (b i)) (a.names.count.plus 1)
    (live hb) (fun i => Nat.sub_le _ _) (stateSpace h.bridges) ?_
  intro Y y arg t hx ht
  exact (h.pull arg hx).advance (s := t) ht

end Planar.Stack.NameAccess.Search
end

-- Planar.TreeRadialCertifies
section
/-!
# Local certification from radial and gain routines

This combines all the finite scans, terminal probes and certificate
updates needed by the balanced branch of the local test.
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

    [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (N i)] [∀ i, Fintype (N i)]
    {ds : ∀ i, Demand.Charges (V i)} {c q : X → ℤ}

theorem NameAccess.radialCertifies (a : NameAccess x F P)
    (m : MedialAccess x M R K W) (same : a.sites = m.inc.sites)
    (oa : ArcAccess e m.inc.sites A) (rb : ArcAccess e t B)
    (hd : ∀ i, (A i).Dual (B i)) (hc : ∀ i, Contacts (M i) (A i))
    (bridges : a.Bridges) (gains : a.Gains m.edges ds c q)
    (demands : Can x (fun i => pack (Cut.Hyper.demandCode m.inc.sites i) (ds i)))
    (ordinary : ∀ i, (M i).Ordinary) (large : ∀ i, 2040 ≤ K i)
    (balanced : ∀ i, (R i).Balanced (M i).order (K i / 2) (W i))
    (pricing : ∀ i, (M i).Pricing (K i) (m.edges i) (ds i) (c i) (q i))
    (prepared : ∀ i, (F i).Prepared (ds i))
    (tree : ∀ i, Small (G i) (K i) → (M i).ExistenceTree (R i) (K i) (W i)) :
    Certifies x G K W := by
  obtain ⟨r,hf⟩ := a.radialRules m same oa rb hd hc
  have he := m.listed
  rw [← same] at he demands
  have probes := gains.probes he demands pricing
  have hb (i : X) : (R i).Balanced (M i).order (pinLimit (K i)) (W i) := by
    intro U hu
    apply balanced i U
    have := large i
    unfold pinLimit lowLimit at hu
    omega
  exact (NameAccess.Search.ofData bridges hf probes ordinary large hb pricing prepared tree).certifies

end Planar.Stack
end

-- Planar.PlaneReduction
section
/-!
# Two concrete routines suffice for the exact target

The first routine recovers the packet passage for a listed pin row.
The second finds or rules out a gain, returning its actual steps in the
positive case. All other hypotheses of the machine search are supplied
by the prepared plane case and the computed catalog.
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

theorem certify (hb : ∀ i, p.good i) (hs : StepSolver) (hg : GainSolver) :
    Certifies x G K W := by
  let _ := p.vertices_nonempty
  let _ := p.sites_nonempty
  obtain ⟨s⟩ := p.pins
  obtain ⟨C,z,hm,hc⟩ := p.catalog s
  let a := z.toNames hc
  have hw : a.Bridges := s.bridges (hs p s) z hm hc
  have hgain := hg p hb a rfl (fun i => (hc i).prepared)
  exact a.radialCertifies p.data rfl s.ordinary s.radial s.dual p.meets hw hgain
    p.data.charges_code p.standard (fun i => (by decide : 2040 ≤ 6000).trans (p.high i)) hb
    p.pricing (fun i => (hc i).prepared) (fun i => p.existence i (hb i))

theorem reduction (hs : StepSolver) (hg : GainSolver) : Planar.Target :=
  target (fun q hb => q.certify hb hs hg)

end PlaneCase
end Planar.Stack
end

-- Planar.PlaneSolver
section
/-!
# Packet steps discharge the first machine obligation
-/

namespace Planar.Stack
open Equiv OMA.S_b2_tcs_0771 Planar.Tree Tree.Medial Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))} {σ : ∀ i, Perm (G i).Dart}
    {u v w : ∀ i, Fin (n i)} {a b : ∀ i, (G i).Dart} {r : ∀ i, Edge (G i)}
    {W : ∀ i, Finset (Fin (n i))}

open scoped Classical
namespace PlaneCase

theorem solveSteps : StepSolver := by
  intro X x n K G W p s
  let _ := p.darts_nonempty
  let _ := p.vertices_nonempty
  let _ := p.sites_nonempty
  intro Y y arg
  exact s.solve arg

theorem of_gains (hg : GainSolver) : Planar.Target :=
  reduction solveSteps hg

end PlaneCase

end Planar.Stack
end

-- Planar.MachineScreenTarget
section
/-!
# The remaining screening lemma suffices for the stated target
-/

namespace Planar.Stack.PlaneCall

theorem target_of_screening (h : Screening) : Planar.Target :=
  PlaneCase.of_gains (gain_of_screening h)

end Planar.Stack.PlaneCall
end

-- Planar.SweepBoundaryLetters
section
/-!
# Recovering ordinary slots from directed letters

Every marked edge contributes exactly one direction. Agreement of
the directed letters determines the marked darts and the labels at
both ends of each marked edge.
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local
open scoped Classical

variable {V D ι : Type} [DecidableEq V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V} {r t : Shape V D}
  {B : Finset (Face (σ * τ))} {q : Face (σ * τ)} {p : ι → Finset V}
  {S T : Source V ι} {b c : Boundary ι V} {k m : ℕ} {d : D} {i : ι}

def Shape.sameLetters (r t : Shape V D) (v : D → V) :=
  ∀ d, Letter (fun x => v x ∈ r.L) r.marks d ↔ Letter (fun x => v x ∈ t.L) t.marks d

theorem SoundShape.pathTest (h : SoundShape σ τ v p B k S) (hi : Function.Involutive τ) :
    (S.shape τ v p).PathTest (σ * τ) τ v B k :=
  ⟨S.stable hi v p,h.1,h.2.1⟩

theorem splitSlots_eq {E U W : Finset V} {a b : Prop} (he : a ↔ b)
    (hu : a → ∀ x ∈ E, x ∈ U ↔ x ∈ W) :
    splitSlots E U a = splitSlots E W b := by
  by_cases ha : a
  · have h₁ : E \ U = E \ W := by
      ext x
      rw [mem_sdiff,mem_sdiff]
      exact and_congr_right (fun hx => not_congr (hu ha x hx))
    have h₂ : E ∩ U = E ∩ W := by
      ext x
      rw [mem_inter,mem_inter]
      exact and_congr_right (fun hx => hu ha x hx)
    rw [splitSlots,splitSlots,if_pos ha,if_pos (he.mp ha),h₁,h₂]
  rw [splitSlots,splitSlots,if_neg ha,if_neg (mt he.mpr ha)]

namespace Shape.sameLetters
variable (h : r.sameLetters t v)
include h

omit [DecidableEq V] in
theorem marks (hr : r.PathTest (σ * τ) τ v B k) (ht : t.PathTest (σ * τ) τ v B k) :
    r.marks = t.marks := by
  ext d
  rw [hr.marks_iff,ht.marks_iff,h d,h (τ d)]

omit [Fintype D] [DecidableEq V] in
theorem label (hm : r.marks = t.marks) (hd : d ∈ r.marks) :
    v d ∈ r.L ↔ v d ∈ t.L := by
  have ht : d ∈ t.marks := hm ▸ hd
  exact not_iff_not.mp ⟨fun hn => ((h d).mp ⟨hd,hn⟩).2,
    fun hn => ((h d).mpr ⟨ht,hn⟩).2⟩

omit [Fintype D] in
theorem edge (hm : r.marks = t.marks) (hs : Stable τ r.marks) (d : D) :
    r.edgeSlots τ v d = t.edgeSlots τ v d := by
  apply splitSlots_eq (by rw [hm])
  intro hd x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact h.label hm hd
  rw [mem_singleton] at hx
  subst x
  exact h.label hm ((hs d).mpr hd)

end Shape.sameLetters
end Planar.Sweep.Filter
end

-- Planar.SweepBoundaryRim
section
/-!
# Recovering slots on a charged rim

An active binary rim has a marked corner with a known label. Along
its orbit all unmarked steps preserve each label, even if this face
was one of the chosen breaks.
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local
open scoped Classical

variable {V D ι : Type} [DecidableEq V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V} {r t : Shape V D}
  {B : Finset (Face (σ * τ))} {q : Face (σ * τ)} {p : ι → Finset V}
  {S T : Source V ι} {b c : Boundary ι V} {k m : ℕ} {d : D} {i : ι}

def Shape.constantOffMarks (r : Shape V D) (φ : Perm D) (v : D → V) (q : Face φ) :=
  ∀ d, face φ d = q → d ∉ r.marks → (v d ∈ r.L ↔ v (φ d) ∈ r.L)

theorem Format.constantOffMarks (h : Format σ τ v p B r b)
    (hp : p i = rim v q) (hi : (b i).1 = false) (hl : r.live (σ * τ) q) :
    r.constantOffMarks (σ * τ) v q :=
  fun d hd hn => not_not.mp fun he => hn (h.exact_marks i q hp hi hl d hd he)

namespace Shape.sameLetters
variable (h : r.sameLetters t v)
include h

theorem on_rim (ha : RotationMap es σ τ v) (hm : r.marks = t.marks)
    (hs : Stable τ r.marks) (hl : r.live (σ * τ) q)
    (hr : r.constantOffMarks (σ * τ) v q) (ht : t.constantOffMarks (σ * τ) v q) :
    ∀ x ∈ rim v q, x ∈ r.L ↔ x ∈ t.L := by
  obtain ⟨a,ha',hq⟩ := hl
  let f := fun z => v z ∈ r.L ↔ v z ∈ t.L
  have hc : ∀ z, orb (σ * τ) z a → f ((σ * τ) z) = f z := by
    intro z hz
    have he : face (σ * τ) z = q := (Quotient.sound hz).trans hq
    by_cases hm' : z ∈ r.marks
    · have h₁ : f z := h.label hm hm'
      have h₂ : f ((σ * τ) z) := by
        unfold f
        rw [ha.next]
        exact h.label hm ((hs z).mpr hm')
      exact propext (iff_of_true h₂ h₁)
    have hn : z ∉ t.marks := hm ▸ hm'
    unfold f
    rw [← hr z he hm',← ht z he hn]
  intro x hx
  obtain ⟨d,hd,rfl⟩ := mem_rim.mp hx
  exact (orb_const_at f (σ * τ) hc (Quotient.exact (hd.trans hq.symm))).mpr (h.label hm ha')

theorem rim_slots (ha : RotationMap es σ τ v) (hm : r.marks = t.marks)
    (hs : Stable τ r.marks) (hr : Format σ τ v p B r b) (ht : Format σ τ v p B t c)
    (hp : p i = rim v q) (hb : (b i).1 = false) (hc : (c i).1 = false) :
    r.slots (σ * τ) v q = t.slots (σ * τ) v q := by
  have he : r.live (σ * τ) q ↔ t.live (σ * τ) q := by rw [live,live,hm]
  exact splitSlots_eq he (fun hl => h.on_rim ha hm hs hl
    (hr.constantOffMarks hp hb hl) (ht.constantOffMarks hp hc (he.mp hl)))

end Shape.sameLetters
end Planar.Sweep.Filter
end

-- Planar.SweepBoundary
section
/-!
# Recovering the complete boundary

A flag is stored once per tricolor face. Repeated demands with the
same support have the same flag, so the set of flagged break faces
determines every tricolor bit.
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local
open scoped Classical

variable {V D ι : Type} [DecidableEq V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V} {r t : Shape V D}
  {B : Finset (Face (σ * τ))} {q : Face (σ * τ)} {p : ι → Finset V}
  {S T : Source V ι} {b c : Boundary ι V} {k m : ℕ} {d : D} {i : ι}

noncomputable def flags (φ : Perm D) (v : D → V) (p : ι → Finset V)
    (B : Finset (Face φ)) (b : Boundary ι V) :=
  B.filter (fun q => ∃ j, p j = rim v q ∧ (b j).1 = true)

theorem Format.flag (h : Format σ τ v p B r b) (hp : p i = rim v q) :
    q ∈ flags (σ * τ) v p B b ↔ (b i).1 = true := by
  constructor
  · intro hq
    obtain ⟨_,j,hj,hj'⟩ := mem_filter.mp hq
    exact (h.same _ _ (hp.trans hj.symm)).trans hj'
  exact fun hi => mem_filter.mpr ⟨(h.tri _ _ hp hi).1,i,hp,hi⟩

theorem Format.boundary_eq (hr : Format σ τ v p B r b) (ht : Format σ τ v p B t c)
    (ha : RotationMap es σ τ v) (hs : Supports σ τ v p)
    (hm : r.marks = t.marks) (hv : Stable τ r.marks) (he : r.sameLetters t v)
    (hf : flags (σ * τ) v p B b = flags (σ * τ) v p B c) :
    b = c := by
  funext i
  rcases hs.all i with ⟨d,hd⟩|⟨q,hq⟩
  · rw [hr.edge i d hd,ht.edge i d hd,he.edge hm hv]
  have hi : (b i).1 = true ↔ (c i).1 = true := by rw [← hr.flag hq,← ht.flag hq,hf]
  by_cases hb : (b i).1 = true
  · have hc := hi.mp hb
    exact Prod.ext (hb.trans hc.symm) ((hr.tri _ _ hq hb).2.trans (ht.tri _ _ hq hc).2.symm)
  have hc := Bool.eq_false_iff.mpr (mt hi.mpr hb)
  have hb' := Bool.eq_false_iff.mpr hb
  apply Prod.ext (hb'.trans hc.symm)
  rw [hr.binary _ _ hq hb',ht.binary _ _ hq hc]
  exact he.rim_slots ha hm hv hr ht hq hb' hc

theorem SoundShape.boundary_eq (hS : SoundShape σ τ v p B k S)
    (hT : SoundShape σ τ v p B k T) (ha : RotationMap es σ τ v) (hs : Supports σ τ v p)
    (he : (S.shape τ v p).sameLetters (T.shape τ v p) v)
    (hf : flags (σ * τ) v p B S.boundary = flags (σ * τ) v p B T.boundary) :
    S.boundary = T.boundary :=
  hS.2.2.boundary_eq hT.2.2 ha hs (he.marks (hS.pathTest ha.inv) (hT.pathTest ha.inv))
    (S.stable ha.inv v p) he hf

end Planar.Sweep.Filter
end

-- Planar.SweepPathsFibers
section
/-!
# Counting distinct marked sets

A number of proposed orders can have the same marked darts. Comparing
one representative of each set suffices, and no diagonal comparison is
needed. The remaining multiplicity can be bounded independently.
-/

namespace Planar.Sweep.Filter.Shape
open Finset Equiv Rotation Paths Interface Words
open scoped Classical

variable {V D I : Type} [Fintype D] [DecidableEq D] {φ τ : Perm D}
  {v : D → V} {B : Finset (Face φ)} {k m n : ℕ}

theorem no_self_clashes (φ τ : Perm D) (P : D → Prop) : clashes φ τ P P = ∅ := by
  apply eq_empty_of_forall_notMem
  intro d hd
  obtain ⟨hn,hp⟩ := mem_clashes.mp hd
  cases hn with
  | start h _ => exact h.inner.left hp
  | follow h _ => exact h.inner.left hp

theorem path_marks (A : Finset I) (r : I → Shape V D)
    (hi : Function.Involutive τ) (ht : ∀ d, v (φ d) = v (τ d))
    (hv : ∀ i ∈ A, (r i).PathTest φ τ v B k)
    (hh : ∀ i ∈ A, ∀ j ∈ A, (r i).marks ≠ (r j).marks →
      (clashes φ τ ((r i).future φ v B) ((r j).future φ v B)).card ≤ m) :
    (A.image (fun i => (r i).marks)).card ≤ familyBound (Fintype.card D) k m := by
  let S := A.image (fun i => (r i).marks)
  have he (u : S) : ∃ i ∈ A, (r i).marks = u.val := mem_image.mp u.property
  choose t ha ht' using he
  have inj (u z : S) (h : (r (t u)).marks = (r (t z)).marks) : u = z :=
    Subtype.ext ((ht' u).symm.trans (h.trans (ht' z)))
  have hb : (univ : Finset S).card ≤ familyBound (Fintype.card D) k m := by
    refine path_count univ (fun u => r (t u)) hi ht (fun u _ => hv _ (ha u)) ?_
      (fun u _ z _ => inj u z)
    intro u _ z _
    by_cases h : u = z
    · subst z
      rw [no_self_clashes,card_empty]
      exact Nat.zero_le _
    exact hh _ (ha u) _ (ha z) (mt (inj u z) h)
  simpa only [card_univ,Fintype.card_coe] using hb

theorem path_fibers (A : Finset I) (r : I → Shape V D)
    (hi : Function.Involutive τ) (ht : ∀ d, v (φ d) = v (τ d))
    (hv : ∀ i ∈ A, (r i).PathTest φ τ v B k)
    (hh : ∀ i ∈ A, ∀ j ∈ A, (r i).marks ≠ (r j).marks →
      (clashes φ τ ((r i).future φ v B) ((r j).future φ v B)).card ≤ m)
    (hf : ∀ s ∈ A.image (fun i => (r i).marks), (A.filter (fun i => (r i).marks = s)).card ≤ n) :
    A.card ≤ familyBound (Fintype.card D) k m * n := by
  let g := fun i => (r i).marks
  let S := A.image g
  rw [card_eq_sum_card_fiberwise (s := A) (t := S) (f := g) (fun _ h => mem_image_of_mem g h)]
  refine (sum_le_sum (g := fun _ => n) hf).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (path_marks A r hi ht hv hh)

end Planar.Sweep.Filter.Shape
end

-- Planar.SweepBoundaryCount
section
/-!
# Counting complete boundaries in a fixed comparison group

There are at most two choices per break for the tricolor flags.
Within each resulting class the directed letters determine all
boundary data, and the clash bound controls the number of choices
for those letters.
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local
open scoped Classical

variable {V D ι : Type} [DecidableEq V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V} {r t : Shape V D}
  {B : Finset (Face (σ * τ))} {q : Face (σ * τ)} {p : ι → Finset V}
  {S T : Source V ι} {b c : Boundary ι V} {k m : ℕ} {d : D} {i : ι}
open Words
variable {I : Type} [DecidableEq D]

def boundaryBound (n k m : ℕ) := 2^k * familyBound n k m

theorem boundary_count (A : Finset I) (S : I → Source V ι)
    (ha : RotationMap es σ τ v) (hs : Supports σ τ v p) (hb : B.card ≤ k)
    (hv : ∀ i ∈ A, SoundShape σ τ v p B k (S i))
    (hh : ∀ i ∈ A, ∀ j ∈ A,
      (clashes (σ * τ) τ (((S i).shape τ v p).future (σ * τ) v B)
        (((S j).shape τ v p).future (σ * τ) v B)).card ≤ m)
    (hinj : ∀ i ∈ A, ∀ j ∈ A, (S i).boundary = (S j).boundary → i = j) :
    A.card ≤ boundaryBound (Fintype.card D) k m := by
  let f := fun i => flags (σ * τ) v p B (S i).boundary
  let U := fun E => A.filter (fun i => f i = E)
  have he : A ⊆ B.powerset.biUnion U := by
    intro i hi
    have h : f i ⊆ B := filter_subset _ _
    exact mem_biUnion.mpr ⟨_,mem_powerset.mpr h,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hc (E) : (U E).card ≤ familyBound (Fintype.card D) k m := by
    have hu : U E ⊆ A := filter_subset _ _
    let r := fun i => (S i).shape τ v p
    refine Paths.count (U E) (σ * τ) τ B k m (fun i d => v d ∈ (r i).L)
      (fun i => (r i).marks) ha.inv (fun i _ => (S i).stable ha.inv v p)
      (fun _ _ d => by rw [ha.next]) (fun i h => (hv i (hu h)).1)
      (fun i h => (hv i (hu h)).2.1) (fun i h j h' => hh i (hu h) j (hu h')) ?_
    intro i hi j hj h
    apply hinj _ (hu hi) _ (hu hj)
    exact (hv _ (hu hi)).boundary_eq (hv _ (hu hj)) ha hs h
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  refine ((card_le_card he).trans (card_biUnion_le_card_mul B.powerset U _
    (fun E _ => hc E))).trans ?_
  rw [card_powerset]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hb)

theorem boundary_count_off (A : Finset I) (S : I → Source V ι)
    (ha : RotationMap es σ τ v) (hs : Supports σ τ v p) (hb : B.card ≤ k)
    (hv : ∀ i ∈ A, SoundShape σ τ v p B k (S i))
    (hh : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      (clashes (σ * τ) τ (((S i).shape τ v p).future (σ * τ) v B)
        (((S j).shape τ v p).future (σ * τ) v B)).card ≤ m)
    (hinj : ∀ i ∈ A, ∀ j ∈ A, (S i).boundary = (S j).boundary → i = j) :
    A.card ≤ boundaryBound (Fintype.card D) k m := by
  refine boundary_count A S ha hs hb hv ?_ hinj
  intro i hi j hj
  by_cases he : i = j
  · subst j
    rw [Shape.no_self_clashes,card_empty]
    exact Nat.zero_le _
  exact hh _ hi _ hj he

end Planar.Sweep.Filter
end

-- Planar.SweepPathsPolynomial
section
/-!
# Polynomial clocks for the word bound

Both exponents are constants independent of the slot domain. The size
of the word alphabet and the count of families can themselves be
written in unary by polynomial programs.
-/

namespace Planar.Stack.Can
open Sweep.Paths

variable {X : Type} {x : X → Word} {n : X → ℕ}

theorem unaryPower (h : Can x (fun i => unary (n i))) (k : ℕ) :
    Can x (fun i => unary (n i ^ k)) := by
  induction k with
  | zero => simpa only [pow_zero] using Can.const x (unary 1)
  | succ k ih => simpa only [pow_succ] using ih.unary_mul h

theorem pathWords (h : Can x (fun i => unary (n i))) (m : ℕ) :
    Can x (fun i => unary (wordBound (n i) m)) :=
  (h.unaryPower 2).unary_mul ((h.plus 1).unaryPower (2*m+1))

theorem pathFamilies (h : Can x (fun i => unary (n i))) (k m : ℕ) :
    Can x (fun i => unary (familyBound (n i) k m)) :=
  ((h.pathWords m).plus 1).unaryPower (3*k)

theorem pathBound (h : Can x (fun i => unary (n i))) (k m : ℕ) :
    ∃ p : Bound, ∀ i, familyBound (n i) k m ≤ p (x i).length :=
  (h.pathFamilies k m).unary_bound

end Planar.Stack.Can
end

-- Planar.SweepBoundaryCost
section
/-!
# A polynomial clock for the number of boundary descriptions

The clock is a polynomial in the number of darts. Its constants and
exponents depend only on the two comparison budgets. An input bound
on the number of darts can be substituted by composition.
-/

namespace Planar.Stack
open Sweep.Paths Sweep.Filter

namespace Bound

def pathPower (p : Bound) : ℕ → Bound
  | 0 => 1
  | k + 1 => pathPower p k * p

@[simp] theorem eval_pathPower (p : Bound) (k n : ℕ) :
    p.pathPower k n = p n ^ k := by
  induction k with
  | zero => simp [pathPower]
  | succ k h => rw [pathPower,eval_mul,h,pow_succ]

def boundaries (k m : ℕ) : Bound :=
  const (2^k) * ((size.pathPower 2 * (size + 1).pathPower (2*m+1)) + 1).pathPower (3*k)

@[simp] theorem eval_boundaries (k m n : ℕ) :
    boundaries k m n = boundaryBound n k m := by
  simp only [boundaries,eval_mul,eval_const,eval_pathPower,eval_add,eval_size,eval_num]
  rfl

theorem boundaries_comp {n a : ℕ} (p : Bound) (h : a ≤ p n) (k m : ℕ) :
    boundaryBound a k m ≤ ((boundaries k m).comp p) n := by
  rw [eval_comp,← eval_boundaries]
  exact (boundaries k m).mono h

end Bound

namespace Can
variable {X : Type} {x : X → Word} {n : X → ℕ}

theorem boundaries (h : Can x (fun i => unary (n i))) (k m : ℕ) :
    Can x (fun i => unary (boundaryBound (n i) k m)) :=
  (Can.const x (unary (2^k))).unary_mul (h.pathFamilies k m)

theorem boundary_bound (h : Can x (fun i => unary (n i))) (k m : ℕ) :
    ∃ p : Bound, ∀ i, boundaryBound (n i) k m ≤ p (x i).length := by
  obtain ⟨p,hp⟩ := h.unary_bound
  exact ⟨(Bound.boundaries k m).comp p,fun i => Bound.boundaries_comp p (hp i) k m⟩

end Can
end Planar.Stack
end

-- Planar.SweepBoundaryGroups
section
/-!
# The boundary clock for a group of retained proposals
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local
open scoped Classical

variable {V D ι : Type} [DecidableEq V] [Fintype D]
  {σ τ : Perm D} {v : D → V} {es : Edges V} {r t : Shape V D}
  {B : Finset (Face (σ * τ))} {q : Face (σ * τ)} {p : ι → Finset V}
  {S T : Source V ι} {b c : Boundary ι V} {k m : ℕ} {d : D} {i : ι}

theorem bounded (ha : RotationMap es σ τ v) (hs : Supports σ τ v p) :
    Bounded σ τ v p (boundaryBound (Fintype.card D) cutBudget clashBudget) := by
  intro I A S B hb hv hh hinj
  exact boundary_count A S ha hs hb hv hh hinj

theorem bounded_by (ha : RotationMap es σ τ v) (hs : Supports σ τ v p)
    {n : ℕ} (u : Stack.Bound) (hu : Fintype.card D ≤ u n) :
    Bounded σ τ v p ((Stack.Bound.boundaries cutBudget clashBudget).comp u n) := by
  intro I A S B hb hv hh hinj
  exact (bounded ha hs A S B hb hv hh hinj).trans (Stack.Bound.boundaries_comp u hu _ _)

end Planar.Sweep.Filter
end

-- Planar.FilterCapacity
section
/-!
# Counting one group of retained boundaries for the indexed plane case
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Sweep.Medial Sweep.Filter

noncomputable def boundaryCapacity (i : X) :=
  boundaryBound (Fintype.card ((G i).Dart × Bool)) cutBudget clashBudget

include u in
theorem boundaryClock :
    Can x (fun i => unary (boundaryCapacity (G := G) i)) := by
  let d := u.filterAccess.darts
  have hn : Can x (fun i => unary (Fintype.card ((G i).Dart × Bool))) := by
    simpa only [Finset.card_univ] using d.card d.univSet
  exact hn.boundaries cutBudget clashBudget

theorem boundedBoundaries (i : X) :
    Sweep.Filter.Bounded (around (Rotation.reverse (G i))) (turn (u.plane.rotation i))
      (fun p => site p.1) (u.localInput i).d (boundaryCapacity (G := G) i) :=
  Sweep.Filter.bounded (u.rotationMap i) (u.drawn i)

end Planar.Stack.PlaneCall
end

-- Planar.Solution
section
/-!
# Exact polynomial-time planar treewidth

Every genuine proposal survives. The counted families give a
uniform polynomial bound for each round of every plane call.
Combining these rounds with the packet passages closes the
capacity decision and the all-input machine construction.
-/

namespace Planar.Stack.PlaneCall

theorem screening : Screening := by
  intro X x n K G W u _ _ _
  exact u.screens_of_bounded u.boundaryClock u.boundedBoundaries

theorem solveGains : PlaneCase.GainSolver :=
  gain_of_screening screening

end Planar.Stack.PlaneCall

namespace Planar

theorem planar_treewidth : Target :=
  Stack.PlaneCase.of_gains Stack.PlaneCall.solveGains

end Planar
end
