import PlanarTreewidth.Part28

/-!
# Uniform access to the medial graph
-/

set_option linter.unusedSectionVars false

-- Planar.SweepPureZero
section
/-!
# Single-step fixedness forces zero correction

A nonzero correction lowers the optimum strictly by uniqueness.
The arc inequalities would then make it a forbidden gain at the shore.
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
variable {θ : Refined}

theorem Minimum.improves (h : Minimum d w v P z) (hc : Priced es ds ord d w)
    (hp : P.Nonempty) (hz : z ≠ 0) : phi d w (v + lift z) < phi d w v := by
  apply lt_of_not_ge
  intro he
  apply hz
  have hh : (lift (0 : α → ℤ) : ι → α → ℤ) = 0 := rfl
  have hu : Minimum d w v P 0 := by
    refine ⟨fun _ _ => rfl,fun x hx => ?_⟩
    rw [hh,add_zero]
    exact he.trans (h.le x hx)
  exact h.unique hu hc.expansion.nonneg hc.detects hp

variable [Fintype α]

theorem Minimum.fixed_shore (h : Minimum d w (labels T R) P z) (hc : Priced es ds ord d w)
    (hp : P.Nonempty) (hd : Disjoint B T) (hr : ∀ i, R i → Across B T (d i))
    (hB : Confines es ds P B m) (hb : length ord d (labels T R) ≤ m)
    (hperm : ∀ A ⊆ B, perm A) (hθ : phi d w (labels T R) ≤ θ)
    (hf : (refined ds es perm).Fixed ((refined ds es perm).relative T θ) T (B ∪ T)) : z = 0 := by
  obtain ⟨A,ha,_,rfl,_⟩ := h.confined hc hp (labels_outer hd hr) hB hb
  by_contra hn
  have hi := h.improves hc hp hn
  obtain ⟨hc₁,hc₂⟩ := arc_step hc.expansion hd hr ha perm
  rw [add_comm (phi _ _ (_ + _))] at hc₁
  apply hf
  refine ⟨T ∪ A,union_subset subset_union_right (ha.trans subset_union_left),
    .one subset_union_left (fun _ => ⟨hperm _ ?_,hc₂.trans_lt (hi.trans_le hθ)⟩),
    Model.cancel_lt hc₁ hi⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  exact ha ((mem_union.mp h₁).resolve_left h₂)

end Planar.Sweep.Incidence
end

-- Planar.SweepPureAnswer
section
/-!
# Short contact answers

Confinement applies directly to the representative output of the
machine. With a fixed shore or a second true group, the output
recovers every incidence difference of the original labels.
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

def ContactFixed (es : Edges α) (ds : Charges α) (d : ι → Finset α)
    (w : ι → Refined) (B T : Finset α) : Prop :=
  ∃ (p : Finset α → Prop) (θ : Refined), (∀ A ⊆ B, p A) ∧
    (refined ds es p).Fixed ((refined ds es p).relative T θ) T (B ∪ T) ∧
    ∀ R, (∀ i, R i → Across B T (d i)) → phi d w (labels T R) ≤ θ

theorem ContactFixed.zero [Fintype α] (hf : ContactFixed es ds d w B T)
    (h : Minimum d w (labels T R) P z) (hc : Priced es ds ord d w)
    (hp : P.Nonempty) (hd : Disjoint B T) (hr : ∀ i, R i → Across B T (d i))
    (hB : Confines es ds P B m) (hb : length ord d (labels T R) ≤ m) : z = 0 := by
  obtain ⟨_,_,hperm,hfixed,hθ⟩ := hf
  exact h.fixed_shore hc hp hd hr hB hb hperm (hθ R hr) hfixed

variable [Fintype α] [DecidableEq ι]

theorem Answer.confined
    (h : Answer d w P (fun i => if i ∈ L then ind T else 0) v)
    (hc : Priced es ds ord d w) (hp : P.Nonempty) (hd : Disjoint B T)
    (hr : ∀ i ∈ L, Across B T (d i)) (hB : Confines es ds P B m)
    (hb : length ord d (fun i => if i ∈ L then ind T else 0) ≤ m) :
    ∃ A, A ⊆ B ∧ Disjoint A P ∧
      Minimum d w (labels T (fun i => i ∈ L)) P (ind A) ∧
      Equivalent d v (labels T (fun i => i ∈ L) + lift (ind A)) ∧
      length ord d v ≤ length ord d (labels T (fun i => i ∈ L)) ∧
      cutSize es A ≤ 2 * length ord d (labels T (fun i => i ∈ L)) := by
  rw [← labels_vector] at h hb
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨A,ha,ha',rfl,hb,hc⟩ := hz.confined hc hp (labels_outer hd hr) hB hb
  rw [he.length_eq]
  exact ⟨A,ha,ha',hz,he,hb,hc⟩

theorem Answer.exact
    (h : Answer d w P (fun i => if i ∈ L then ind T else 0) v)
    (hc : Priced es ds ord d w) (hp : P.Nonempty) (hd : Disjoint B T)
    (hr : ∀ i ∈ L, Across B T (d i)) (hB : Confines es ds P B m)
    (hb : length ord d (fun i => if i ∈ L then ind T else 0) ≤ m)
    (ht : Confines es ds P T m ∨ ContactFixed es ds d w B T) :
    Equivalent d v (fun i => if i ∈ L then ind T else 0) := by
  rw [← labels_vector] at h hb ⊢
  obtain ⟨z,hz,he⟩ := h
  have hh : z = 0 := by
    rcases ht with hT | hf
    · exact hz.two_groups hc hp hd hr hB hT hb
    · exact hf.zero hz hc hp hd hr hB hb
  have hu : (lift (0 : α → ℤ) : ι → α → ℤ) = 0 := rfl
  rwa [hh,hu,add_zero] at he

end Planar.Sweep.Incidence
end

-- Planar.MachinePlaneExact
section
/-!
# When the projected ordinary contact is exact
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

def Minimal (i : X) (A : Finset (Edge (G i))) :=
  Sweep.MinimalGroup (u.plane.data.edges i) (u.plane.data.charges i)
    (u.masks i) (lowPrice K n i) (u.shore i)ᶜ A

def Fixed (i : X) (A H : Finset (Edge (G i))) :=
  Sweep.Incidence.ContactFixed (u.plane.data.edges i) (u.plane.data.charges i)
    (u.plane.supports i) (u.plane.costs i) A H

variable {u : PlaneCall x G K W}

theorem confined {Q P : Finset (Edge (G i))} (h : u.Minimal i A)
    (hp : u.shore i ⊆ P) (hq : Q ⊆ P) (hg : u.Guarded i Q) :
    Sweep.Incidence.Confines (u.plane.data.edges i) (u.plane.data.charges i)
      P A ((K i/5 : ℕ) : ℤ) := by
  have hc := u.plane.pricing i
  exact Sweep.Incidence.confines h ((u.ctx i).joining hc) hc.orderRule
    (by unfold lowLimit; omega) (by unfold lowLimit; omega) hp hq (fun _ => hg _)

theorem exactness (hs : Disjoint A H) (h : u.Minimal i A)
    (hh : u.Minimal i H ∨ u.Fixed i A H) : u.NoCorrection i A H := by
  intro L Q z hl hb hg hz
  have hp := (u.spans i).1.mono (show u.shore i ⊆ u.shore i ∪ Q from subset_union_left)
  have hc := confined h subset_union_left subset_union_right hg
  exact Sweep.Incidence.Answer.exact (L := L) (T := H) hz (u.plane.priced i) hp hs hl hc hb
    (hh.imp (fun hm => confined hm subset_union_left subset_union_right hg) id)

end Planar.Stack.PlaneCall
end

-- Planar.SweepShortGroup
section
/-!
# Semantic inputs for short contacts

A connected, minimal group and its chosen shore have a bounded
number of monochromatic components in the three-part partition.
Exact recovery additionally uses a second minimal group or a
fixedness threshold on the chosen shore.
-/

namespace Planar.Sweep.Short

open Finset Demand Incidence

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z A B : Finset V} {p q r u v : List (Step V)}
  {β : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  [Fintype ι] {d : ι → Finset V} {w : ι → Refined}

structure Group (n K : ℕ) (es : Edges V) (ds : Charges V) (masks : Finset V → Prop)
    (c : ℤ) (P A H : Finset V) : Prop where
  disjoint : Disjoint A H
  free : Disjoint A P
  cut : cutSize es A ≤ 4 * ((K : ℤ) + 1)
  cells : (Short.cells es A H).card ≤ n
  minimal : MinimalGroup es ds masks c Pᶜ A

structure Exact (n K : ℕ) (es : Edges V) (ds : Charges V)
    (d : ι → Finset V) (w : ι → Refined) (masks : Finset V → Prop)
    (c : ℤ) (P A H : Finset V) : Prop extends Group n K es ds masks c P A H where
  other : MinimalGroup es ds masks c Pᶜ H ∨ Incidence.ContactFixed es ds d w A H

theorem Group.weaken (h : Group n K es ds masks c P A H) {m : ℕ} (hm : n ≤ m) :
    Group m K es ds masks c P A H := {h with cells := h.cells.trans hm}

theorem Exact.weaken (h : Exact n K es ds d w masks c P A H) {m : ℕ} (hm : n ≤ m) :
    Exact m K es ds d w masks c P A H := ⟨h.toGroup.weaken hm,h.other⟩

end Planar.Sweep.Short
end

-- Planar.MachinePlaneGroups
section
/-!
# Exact contacts at all required pairs of shores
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

abbrev ShortGroup (i : X) (r : ℕ) :=
  Sweep.Short.Group r (K i) (u.plane.data.edges i) (u.plane.data.charges i)
    (u.masks i) (lowPrice K n i) (u.shore i)

abbrev ShortExact (i : X) (r : ℕ) :=
  Sweep.Short.Exact r (K i) (u.plane.data.edges i) (u.plane.data.charges i)
    (u.plane.supports i) (u.plane.costs i) (u.masks i) (lowPrice K n i) (u.shore i)

theorem bounded (h : u.ShortGroup i r A H) : u.Bounded i r A H :=
  ⟨h.disjoint,h.free,h.cut,h.cells⟩

theorem need (h : u.ShortExact i r A H) : u.Need i r A H :=
  ⟨u.bounded h.toGroup,exactness h.disjoint h.minimal h.other⟩

def ContactList (i : X) (r : ℕ) (C : Sweep.Table.Contacts (Edge (G i))) :=
  ∀ A H, u.ShortExact i r A H → Sweep.Table.pairs (u.plane.data.edges i) A H ∈ C

theorem contacts (r : ℕ) :
    Produces x (fun i => pack (u.a.sites.contactCode i)) (fun i => u.ContactList i r) := by
  obtain ⟨C,hC,ok⟩ := u.pairsList r
  exact ⟨C,hC,fun i A H h => ok i A H (u.need h)⟩

end Planar.Stack.PlaneCall
end

-- Planar.MachinePlaneLocal
section
/-!
# The shared model for the ordinary and held comparisons
-/

namespace Planar.Stack.PlaneCase
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open PlaneAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (p : PlaneCase x G K W)
open Sweep.Incidence.Indexed

theorem support_ne (i : X) (j : DemandIndex (G := G) i) : (p.supports i j).Nonempty := by
  rcases j with a|v
  · exact Finset.insert_nonempty _ _
  · exact p.survey.ne i v

theorem support_spans (i : X) (j : DemandIndex (G := G) i) :
    Sweep.Spans (p.data.edges i) (p.supports i j) := by
  rcases j with a|v
  · apply (p.pricing i).spans (p.supports i (.inl a),scaleAt K n i)
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(Sweep.Medial.rims (p.plane i)).edge a,
      List.mem_map.mpr ⟨a,(darts G p.graph).covers i _,rfl⟩,rfl⟩
  · apply (p.pricing i).spans (p.supports i (.inr v),1)
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩,rfl⟩

noncomputable def corner (i : X) (j : DemandIndex (G := G) i) :=
  (p.box.sites.selected i (fun a => a ∈ p.supports i j)).headD (Classical.choice (p.sites_nonempty i))

theorem selected_ne (i : X) (j : DemandIndex (G := G) i) :
    p.box.sites.selected i (fun a => a ∈ p.supports i j) ≠ [] := by
  obtain ⟨a,ha⟩ := p.support_ne i j
  have he := (p.box.sites.mem_selected i (fun b => b ∈ p.supports i j) a).mpr ha
  exact List.ne_nil_of_mem he

theorem corner_mem (i : X) (j : DemandIndex (G := G) i) : p.corner i j ∈ p.supports i j := by
  apply (p.box.sites.mem_selected i (fun b => b ∈ p.supports i j) _).mp
  unfold corner
  have he := p.selected_ne i j
  cases h : p.box.sites.selected i (fun a => a ∈ p.supports i j) with
  | nil => exact False.elim (he h)
  | cons => exact List.mem_cons_self

theorem corner_code :
    Uniform x p.box.labels.code (fun i j => p.box.sites.code i (p.corner i j)) := by
  let d := p.box.labels
  have h : Can d.bind (fun u =>
      pack (p.box.sites.code u.1) (p.box.sites.selected u.1 (fun a => a ∈ p.supports u.1 u.2))) :=
    p.box.support
  exact h.firstD (fun u => Classical.choice (p.sites_nonempty u.1)) (fun _ => p.selected_ne _ _)

end Planar.Stack.PlaneCase
namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)

noncomputable def localInput (i : X) :
    Sweep.Local.Input (PlaneCase.DemandIndex (G := G) i) (Edge (G i)) where
  sites := u.a.sites.rows i
  available := (u.shore i)ᶜ
  permit := Sweep.Permitted (u.plane.data.edges i) (u.plane.data.charges i)
    (u.masks i) (lowPrice K n i) (u.shore i)ᶜ
  demands := u.plane.data.charges i
  edges := u.plane.data.edges i
  d := u.plane.supports i
  w := u.plane.costs i
  ord := u.plane.ordinals i
  edge := u.plane.ends i
  corner := u.plane.corner i

theorem validInput (i : X) : (u.localInput i).Valid where
  listed := u.a.sites.covers i
  laws := Demand.refined_laws _ _ (Sweep.Permitted.hereditary ..)
  expansion := u.plane.expansion i
  ordinary := u.plane.ordinary_data i
  order := (u.plane.ends_eq i).symm
  spans := by
    intro j
    change Sweep.Spans ((u.plane.ordinals i).map (u.plane.ends i)) _
    rw [u.plane.ends_eq]
    exact u.plane.support_spans i j
  anchored := fun j _ => u.plane.corner_mem i j

noncomputable def localAccess : LocalAccess x u.localInput where
  sites := u.plane.box.sites
  labels := u.plane.box.labels
  support := u.plane.box.support
  ordinary := u.plane.box.ordinary
  listing := by
    have hh := u.a.sites.listed
    rw [u.sites] at hh
    change Can x (fun i => pack _ (u.a.sites.rows i))
    rw [u.sites]
    exact hh
  weights := u.plane.box.weights
  corner := u.plane.corner_code
  available := by
    have hh := u.a.sites.compl u.lower
    rw [u.sites] at hh
    exact hh
  permit := by
    apply Uniform.of_call
    intro Y y arg T hx ht
    have hh : Can y (fun j => u.a.sites.subsetCode (arg j) (T j)) := by
      rw [u.sites]
      exact ht
    exact ((u.input.pull arg hx).permitted
      (A := fun j => (u.shore (arg j))ᶜ) (B := T)
      (hx.trans ((u.a.sites.compl u.lower).reindex arg)) hh).decide

end Planar.Stack.PlaneCall
end

-- Planar.SweepMedialRotation
section
/-!
# Vertex and edge cycles of the medial map

Each dart of the original rotation gives an ordinary medial edge. Its
two end darts are kept in separate copies, so loops and multiplicities
are retained. The rotation at one medial vertex alternates between the
two copies.
-/

namespace Planar.Sweep.Medial

open Equiv Rotation

variable {D : Type}

/-- Turn around the site belonging to one original edge. -/
def around (α : Perm D) : Perm (D × Bool) where
  toFun p := if p.2 then (α p.1,false) else (p.1,true)
  invFun p := if p.2 then (p.1,false) else (α⁻¹ p.1,true)
  left_inv := by rintro ⟨x,b⟩; cases b <;> simp [perm_inv_apply_self]
  right_inv := by rintro ⟨x,b⟩; cases b <;> simp

/-- Cross the medial edge between successive sites at an original vertex. -/
def turn (σ : Perm D) : Perm (D × Bool) where
  toFun p := if p.2 then (σ p.1,false) else (σ⁻¹ p.1,true)
  invFun p := if p.2 then (σ p.1,false) else (σ⁻¹ p.1,true)
  left_inv := by rintro ⟨x,b⟩; cases b <;> simp [perm_inv_apply_self]
  right_inv := by rintro ⟨x,b⟩; cases b <;> simp [perm_inv_apply_self]

theorem turn_inv (σ : Perm D) : Function.Involutive (turn σ) :=
  (turn σ).left_inv

theorem orb_around (α : Perm D) (p q : D × Bool) :
    orb (around α) p q ↔ orb α p.1 q.1 := by
  constructor
  · refine orb_le (t := Setoid.comap Prod.fst (orb α)) ?_ p q
    rintro ⟨d,b⟩
    cases b
    · exact (orb α).refl d
    · exact orb_apply α d
  let R := orb (around α)
  have he (d : D) (b : Bool) : R (d,true) (d,b) := by
    cases b
    · exact orb_apply (around α) (d,false)
    · exact R.refl _
  have hh (d : D) : R (α d,true) (d,true) :=
    R.trans (he _ false) (orb_apply (around α) (d,true))
  intro h
  have hc : R (p.1,true) (q.1,true) :=
    orb_le (t := Setoid.comap (fun d => (d,true)) R) hh _ _ h
  exact R.trans (R.symm (he _ p.2)) (R.trans hc (he _ q.2))

theorem around_count (α : Perm D) : cyc (around α) = cyc α := by
  apply count_labels (r := orb (around α)) (fun p => Quotient.mk (orb α) p.1)
  · intro q
    induction q using Quotient.inductionOn with
    | _ d => exact ⟨(d,true),rfl⟩
  · exact fun p q => (orb_around α p q).trans ⟨Quotient.sound,Quotient.exact⟩

def edgeLabel (σ : Perm D) (p : D × Bool) : D :=
  if p.2 then p.1 else σ⁻¹ p.1

theorem turn_count [Fintype D] (σ : Perm D) : cyc (turn σ) = Fintype.card D := by
  rw [← Nat.card_eq_fintype_card]
  let R := orb (turn σ)
  have h (p : D × Bool) : R (edgeLabel σ p,true) p := by
    rcases p with ⟨d,b⟩
    cases b
    · exact orb_apply (turn σ) (d,false)
    · exact R.refl _
  apply cyc_labels (edgeLabel σ) (fun d => ⟨(d,true),rfl⟩)
  · rintro ⟨d,b⟩
    cases b
    · rfl
    · exact perm_inv_apply_self σ d
  · intro p q he
    have hh := h p
    rw [he] at hh
    exact R.trans (R.symm hh) (h q)

theorem conn_around (σ α : Perm D) (p q : D × Bool) :
    conn (around α) (turn σ) p q ↔ conn σ α p.1 q.1 := by
  constructor
  · refine closure_orbit_le (t := Setoid.comap Prod.fst (conn σ α)) ?_ p q
    rintro g (rfl|rfl) ⟨d,b⟩
    · cases b
      · exact (conn σ α).refl d
      · exact edge_in_conn σ α d
    · cases b
      · have hv := vert_in_conn σ α (σ⁻¹ d)
        rw [perm_apply_inv_self] at hv
        exact (conn σ α).symm hv
      · exact vert_in_conn σ α d
  let R := conn (around α) (turn σ)
  have he (d : D) (b : Bool) : R (d,true) (d,b) :=
    orb_in_conn _ _ _ _ ((orb_around α _ _).mpr ((orb α).refl _))
  intro h
  have hc : R (p.1,true) (q.1,true) := by
    refine closure_orbit_le (t := Setoid.comap (fun d => (d,true)) R) ?_ _ _ h
    rintro g (rfl|rfl) d
    · exact R.trans (he _ false) (edge_in_conn _ _ (d,true))
    · exact orb_in_conn _ _ _ _ ((orb_around _ _ _).mpr (orb_apply _ d))
  exact R.trans (R.symm (he _ p.2)) (R.trans hc (he _ q.2))

theorem conn_count (σ α : Perm D) : comps (around α) (turn σ) = comps σ α := by
  apply count_labels (r := conn (around α) (turn σ)) (fun p => Quotient.mk (conn σ α) p.1)
  · intro q
    induction q using Quotient.inductionOn with
    | _ d => exact ⟨(d,true),rfl⟩
  · exact fun p q => (conn_around σ α p q).trans ⟨Quotient.sound,Quotient.exact⟩

end Planar.Sweep.Medial
end

-- Planar.SweepMedialFace
section
/-!
# Faces and Euler equality in the medial map

One family of medial faces consists of the stars at vertices. The
other family traverses the old face cycles in reverse. This construction
does not require a separate connectedness assumption.
-/

namespace Planar.Sweep.Medial

open Equiv Rotation

variable {D : Type}

/-- Retain both kinds of faces, including uncharged faces. -/
def faceLabel (σ α : Perm D) (p : D × Bool) :
    Quotient (orb σ) ⊕ Quotient (orb (α * σ⁻¹)) :=
  if p.2 then .inl (Quotient.mk _ p.1) else .inr (Quotient.mk _ p.1)

theorem face_onto (σ α : Perm D) : Function.Surjective (faceLabel σ α) := by
  rintro (q|q)
  · induction q using Quotient.inductionOn with
    | _ d => exact ⟨(d,true),rfl⟩
  · induction q using Quotient.inductionOn with
    | _ d => exact ⟨(d,false),rfl⟩

theorem orb_face (σ α : Perm D) (p q : D × Bool) :
    orb (around α * turn σ) p q ↔ faceLabel σ α p = faceLabel σ α q := by
  constructor
  · refine orb_const ?_ p q
    rintro ⟨d,b⟩
    cases b
    · exact congrArg Sum.inr (Quotient.sound (orb_apply (α * σ⁻¹) d))
    · exact congrArg Sum.inl (Quotient.sound (orb_apply σ d))
  let R := orb (around α * turn σ)
  rcases p with ⟨d,b⟩
  rcases q with ⟨e,c⟩
  cases b <;> cases c
  · intro h
    have hh : orb (α * σ⁻¹) d e := Quotient.exact (Sum.inr.inj h)
    exact orb_le (t := Setoid.comap (fun x => (x,false)) R)
      (fun x => orb_apply _ (x,false)) _ _ hh
  · simp [faceLabel]
  · simp [faceLabel]
  · intro h
    have hh : orb σ d e := Quotient.exact (Sum.inl.inj h)
    exact orb_le (t := Setoid.comap (fun x => (x,true)) R)
      (fun x => orb_apply _ (x,true)) _ _ hh

theorem face_count [Fintype D] (σ : Perm D) {α : Perm D} (hi : Function.Involutive α) :
    cyc (around α * turn σ) = cyc σ + cyc (σ * α) := by
  have he : α * σ⁻¹ = (σ * α)⁻¹ := by
    apply Perm.ext
    intro x
    apply (σ * α).injective
    rw [perm_apply_inv_self,Perm.mul_apply,Perm.mul_apply,hi,perm_apply_inv_self]
  have hc := (count_labels (faceLabel σ α) (face_onto σ α) (orb_face σ α)).trans
    Nat.card_sum
  change cyc (around α * turn σ) = cyc σ + cyc (α * σ⁻¹) at hc
  rwa [he,cyc_inverse] at hc

theorem flat [Fintype D] {σ α : Perm D} (hf : Flat σ α) (hi : Function.Involutive α) :
    Flat (around α) (turn σ) := by
  unfold Flat at *
  rw [around_count,turn_count,face_count σ hi,Fintype.card_prod,Fintype.card_bool,
    conn_count]
  omega

end Planar.Sweep.Medial
end

-- Planar.SweepMedialDrawing
section
/-!
# Plane presentation of the ordinary medial graph

All original edge labels occur, and their rotations are precisely the
cycles of the medial vertex permutation. This verifies the three-part
bound on ordinary connected sets in the sweep domain.
-/

namespace Planar.Sweep.Medial

open Finset Demand Rotation OMA.S_b2_tcs_0771

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem site_orbit (d e : G.Dart) :
    orb (reverse G) d e ↔ site d = site e := by
  constructor
  · exact orb_const (σ := reverse G) (f := site) site_symm d e
  intro he
  have hh (a : G.Dart) : orb (reverse G) a (dart (site a)) := by
    rcases dart_of_site a with h|h
    · rw [← h]
    · exact (show orb (reverse G) a (dart (site a)) from
        (congrArg (fun x => orb (reverse G) x (dart (site a))) h).mpr
          (orb_apply (reverse G) (dart (site a))))
  have hd := hh d
  rw [he] at hd
  exact (orb (reverse G)).trans hd ((orb (reverse G)).symm (hh e))

variable [Fintype G.Dart] {σ : Equiv.Perm G.Dart}

theorem ordinary_drawing (h : Plane σ) :
    Presentation (ordinaryGraph (rims h).edges)
      (around (reverse G)) (turn σ) (fun p => site p.1) := by
  refine ⟨flat h.flat SimpleGraph.Dart.symm_symm,turn_inv σ,
    fun x => ⟨(dart x,true),site_dart x⟩,?_,?_⟩
  · intro p q
    exact (orb_around ..).trans (site_orbit _ _)
  · rintro x y ⟨_,he|he⟩
    · obtain ⟨d,_,hd⟩ := List.mem_map.mp he
      obtain ⟨hx,hy⟩ := Prod.mk.inj hd
      exact ⟨(d,true),hx,hy⟩
    · obtain ⟨d,_,hd⟩ := List.mem_map.mp he
      obtain ⟨hy,hx⟩ := Prod.mk.inj hd
      exact ⟨(σ d,false),hx,show site (σ⁻¹ (σ d)) = y by
        rw [perm_inv_apply_self]
        exact hy⟩

theorem three_part (h : Plane σ) : ThreePartBound (rims h).edges :=
  three_part_of_presentation (ordinary_drawing h)

end Planar.Sweep.Medial
end

-- Planar.SweepMedialCenters
section
/-!
# A simultaneous plane drawing for weighted medial demands

The original stars are precisely the medial faces traversed on the
positive copy of the darts. A center is still available on every
other face. The weights and multiplicities of demands do not affect
the drawing.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation OMA.S_b2_tcs_0771

theorem billed_weighted {V : Type} [DecidableEq V] {es : Edges V}
    {fs : List (Finset V)} {D : Finset V} {t : ℕ}
    (h : Billed es (weighted es fs t) D) :
    (∃ e ∈ es, {e.1,e.2} = D) ∨ D ∈ fs := by
  rcases h with ⟨d,hd,rfl⟩ | he
  · rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      exact .inl ⟨e,he,rfl⟩
    · obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hd
      exact .inr hF
  · exact .inl he

namespace Medial

variable {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Perm G.Dart}

abbrev Center (σ : Perm G.Dart) := Stellation.Face (around (reverse G)) (turn σ)

abbrev incident (e : Edge G) (q : Center σ) :=
  Stellation.OnFace (around (reverse G)) (turn σ) (fun p => site p.1) e q

variable [Fintype G.Dart]

theorem center_star (h : Plane σ) (d : G.Dart) (e : Edge G) :
    incident e (σ := σ) (Quotient.mk _ (d,true)) ↔ e ∈ (rims h).star d.toProd.1 := by
  rw [(rims h).mem_star]
  constructor
  · rintro ⟨⟨a,b⟩,ha,hq⟩
    have hh := (orb_face σ (reverse G) _ _).mp (Quotient.exact hq)
    cases b
    · simp [faceLabel] at hh
    · exact ⟨a,(h.order a d).mp (Quotient.exact (Sum.inl.inj hh)),ha⟩
  · rintro ⟨a,ha,ha'⟩
    exact ⟨(a,true),ha',Quotient.sound ((orb_face ..).mpr
      (congrArg Sum.inl (Quotient.sound ((h.order a d).mpr ha))))⟩

variable [DecidableRel G.Adj]

noncomputable def rim (q : Center σ) : Finset (Edge G) := by
  classical
  exact univ.filter (fun e => incident e q)

omit [Fintype G.Dart] in
theorem mem_rim (q : Center σ) (e : Edge G) : e ∈ rim q ↔ incident e q := by
  classical
  simp [rim]

theorem star_rim (h : Plane σ) (hn : ∀ x, ∃ y, G.Adj x y) (x : Fin n) :
    ∃ q : Center σ, rim q = (rims h).star x := by
  obtain ⟨y,hxy⟩ := hn x
  let d : G.Dart := ⟨(x,y),hxy⟩
  exact ⟨Quotient.mk _ (d,true),Finset.ext fun e => (mem_rim _ e).trans (center_star h d e)⟩

noncomputable def drawing (h : Plane σ) (hn : ∀ x, ∃ y, G.Adj x y) (t : ℕ) :
    RimDrawing (rims h).edges (weighted (rims h).edges (rims h).stars t) (Center σ) where
  graph := Stellation.graph (around (reverse G)) (turn σ)
    (ordinaryGraph (rims h).edges) (fun p => site p.1)
  rim := rim
  ordinary := fun _ _ he => he
  spoke := fun q e => (mem_rim q e).mp
  supports := by
    intro D hd
    rcases billed_weighted hd with he | hf
    · exact .inl he
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
      exact .inr (star_rim h hn v)
  plane := ⟨_,_,_,_,_,Stellation.drawing (ordinary_drawing h)⟩

end Medial

end Planar.Sweep
end

-- Planar.SweepMedialInterface
section
/-!
# Dual interfaces of the medial graph

Every crossing occurrence in the list of ordinary edges has two
oriented darts in the dual interface. This verifies the incidence
counts on the very edge labels and orders used in the sweep.
-/

namespace Planar.Sweep.Medial

open Finset Demand Rotation Equiv Interface OMA.S_b2_tcs_0771

variable {D C : Type} [Fintype D]

noncomputable def cutEdges (σ : Perm D) (c : D → C) : Finset D := by
  classical
  exact univ.filter (fun d => c d ≠ c (σ d))

theorem mem_cutEdges {σ : Perm D} {c : D → C} {d : D} :
    d ∈ cutEdges σ c ↔ c d ≠ c (σ d) := by
  classical
  simp [cutEdges]

theorem cut_count (σ : Perm D) (c : D → C) :
    edgeCount (Interface.dual (turn_inv σ) (c ∘ Prod.fst)) = (cutEdges σ c).card := by
  classical
  let f (p : D × Bool) := if p.2 then p else (σ p.1,false)
  let A := cutEdges σ c ×ˢ (univ : Finset Bool)
  have hi : Function.Injective f := by
    rintro ⟨x,b⟩ ⟨y,d⟩
    cases b <;> cases d <;> simp [f]
  have he : moved (Interface.dual (turn_inv σ) (c ∘ Prod.fst)) = A.image f := by
    ext p
    rw [moved_dual,mem_image]
    constructor
    · rcases p with ⟨x,b⟩
      cases b
      · intro hh
        refine ⟨(σ⁻¹ x,false),mem_product.mpr ⟨mem_cutEdges.mpr ?_,mem_univ _⟩,?_⟩
        · rw [perm_apply_inv_self]
          exact Ne.symm hh
        · simp [f]
      · intro hh
        exact ⟨(x,true),mem_product.mpr ⟨mem_cutEdges.mpr hh,mem_univ _⟩,rfl⟩
    · rintro ⟨⟨x,b⟩,hx,rfl⟩
      have hh := mem_cutEdges.mp (mem_product.mp hx).1
      cases b
      · change c (σ x) ≠ c (σ⁻¹ (σ x))
        rw [perm_inv_apply_self]
        exact Ne.symm hh
      · exact hh
  rw [edgeCount,he,card_image_of_injective _ hi]
  unfold A
  rw [card_product,card_univ,Fintype.card_bool]
  omega

variable {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart] {σ : Perm G.Dart}

theorem rotationMap (h : Plane σ) :
    RotationMap (rims h).edges (around (reverse G)) (turn σ) (fun p => site p.1) := by
  refine ⟨ordinary_drawing h,?_⟩
  rintro ⟨d,b⟩ hn
  refine ⟨hn,?_⟩
  cases b
  · right
    have hh := (rims h).edge_mem (σ⁻¹ d)
    change (site (σ⁻¹ d),site (σ (σ⁻¹ d))) ∈ _ at hh
    rw [perm_apply_inv_self] at hh
    exact hh
  · exact .inl ((rims h).edge_mem d)

theorem dual_count (h : Plane σ) (X : Finset (Edge G)) :
    let β := Interface.dual (turn_inv σ) (fun p => site p.1 ∈ X)
    edgeCount β = 2 * (rims h).order X := by
  let c (d : G.Dart) := site d ∈ X
  have he : (↑(cutEdges σ c).card : ℤ) = cutSize (rims h).edges X := by
    rw [(rims h).cut_sum]
    classical
    simp [cutEdges,edgeFee,Rims.edge,split_pair,bit,c,rims,ne_eq,eq_iff_iff]
    rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
    apply sum_congr rfl
    intro d _
    split <;> simp_all
  change edgeCount (Interface.dual (turn_inv σ) (c ∘ Prod.fst)) = _
  rw [cut_count]
  have hh := (rims h).twice_order X
  omega

end Planar.Sweep.Medial
end

-- Planar.SweepMedialCenterCount
section
/-!
# The center bound for weighted medial sweeps

The same dart map supplies both the all-center drawing and the
binary interfaces. The hypotheses on retained terminals refer only
to the original ordinary graph and the original weighted charges.
-/

namespace Planar.Sweep.Medial

open Finset Demand Rotation Equiv OMA.S_b2_tcs_0771

variable {n : ℕ} {G : SimpleGraph (Fin n)} [Fintype G.Dart] [DecidableRel G.Adj]
  {σ : Perm G.Dart} {U H J A B : Finset (Edge G)} {a b k : ℕ}

theorem interface_rim (q : Center σ) :
    Interface.rim (fun p => site p.1) q = rim q := by
  ext e
  rw [Interface.mem_rim,mem_rim]
  constructor
  · rintro ⟨d,hq,he⟩
    exact ⟨d,he,hq⟩
  · rintro ⟨d,he,hq⟩
    exact ⟨d,hq,he⟩

theorem facial (h : Plane σ) (hn : ∀ x, ∃ y, G.Adj x y) (t : ℕ) :
    Facial (rims h).edges (weighted (rims h).edges (rims h).stars t)
      (around (reverse G) * turn σ) (fun p => site p.1) := by
  intro E he
  rcases billed_weighted he with ⟨e,he',rfl⟩ | hf
  · exact ⟨Spans.edge he',.inl ⟨e,he',rfl⟩⟩
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨q,hq⟩ := star_rim h hn x
    exact ⟨(rims h).star_spans x,.inr ⟨q,(interface_rim q).trans hq⟩⟩

theorem center_count (h : Plane σ) (hn : ∀ x, ∃ y, G.Adj x y) (hc : G.Preconnected) (t : ℕ)
    (hj : Disjoint H J) (hg : Spans (rims h).edges J) (hu : U ⊆ H)
    (hh : Contacts (rims h).edges (weighted (rims h).edges (rims h).stars t) U H J)
    (ha : Retained (rims h).edges (weighted (rims h).edges (rims h).stars t) (H \ U) U A)
    (hb : Retained (rims h).edges (weighted (rims h).edges (rims h).stars t) (H \ U)
      (H ∪ J)ᶜ B)
    (ha' : (components (rims h).edges A).card ≤ a)
    (hb' : (components (rims h).edges B).card ≤ b)
    (hf : Few (rims h).edges (H \ U) (fun C => ¬ Links (rims h).edges C U) k) :
    (components (rims h).edges (H \ U)).card ≤ centerBudget a b k :=
  hh.center_count (drawing h hn t) (rotationMap h) (facial h hn t) (connected h hc)
    hj hg hu ha hb ha' hb' hf

end Planar.Sweep.Medial
end

-- Planar.SweepPlanePerm
section
/-!
# Reordering an ordinary and facial drawing

Changing enumeration orders preserves the actual graph underlying a
rotation, its billed supports and its facial representation. This does
not assume that the refined numerical prices are unchanged.
-/

namespace Planar.Sweep

open Finset Demand Equiv Rotation

variable {V D Q : Type} {es fs : Edges V} {ds gs : Charges V}
  {σ τ : Perm D} {v : D → V} {A : Finset V}

theorem graph_perm (he : es.Perm fs) : ordinaryGraph es = ordinaryGraph fs := by
  apply SimpleGraph.ext
  funext a b
  simp only [ordinaryGraph,he.mem_iff]

variable [Fintype D]

theorem Interface.RotationMap.perm (h : Interface.RotationMap es σ τ v) (he : es.Perm fs) :
    Interface.RotationMap fs σ τ v := by
  refine ⟨?_,?_⟩
  · rw [← graph_perm he]
    exact h.toPresentation
  rw [← graph_perm he]
  exact h.actual

variable [DecidableEq V]

omit [Fintype D] in
theorem Billed.perm (h : Billed es ds A) (he : es.Perm fs) (hd : ds.Perm gs) :
    Billed fs gs A := by
  rcases h with ⟨e,hm,rfl⟩|⟨e,hm,rfl⟩
  · exact .inl ⟨e,hd.mem_iff.mp hm,rfl⟩
  exact .inr ⟨e,he.mem_iff.mp hm,rfl⟩

omit [Fintype D] in
def RimDrawing.perm (R : RimDrawing es ds Q) (he : es.Perm fs) (hd : ds.Perm gs) :
    RimDrawing fs gs Q where
  graph := R.graph
  rim := R.rim
  ordinary := by rw [← graph_perm he]; exact R.ordinary
  spoke := R.spoke
  plane := R.plane
  supports := by
    intro A ha
    exact (R.supports A (ha.perm he.symm hd.symm)).imp_left
      (fun ⟨e,hm,hh⟩ => ⟨e,he.mem_iff.mp hm,hh⟩)

theorem Facial.perm (h : Facial es ds σ v) (he : es.Perm fs) (hd : ds.Perm gs) :
    Facial fs gs σ v := by
  intro A ha
  obtain ⟨hs,hh⟩ := h A (ha.perm he.symm hd.symm)
  refine ⟨?_,hh.imp_left (fun ⟨e,hm,hh⟩ => ⟨e,he.mem_iff.mp hm,hh⟩)⟩
  rw [spans_ordinary,← graph_perm he]
  exact spans_ordinary.mp hs

end Planar.Sweep
end

-- Planar.SweepPlaneConditions
section
/-!
# Sweep hypotheses for the indexed plane calls

The machine orders of darts and stars give permutations of the lists
of the canonical medial drawing. Thus the same drawing supplies the
topological hypotheses for the actual charged search.
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)

open Sweep.Medial

theorem edges_perm (i : X) :
    (u.plane.data.edges i).Perm (rims (u.plane.plane i)).edges :=
  (PlaneAccess.rows_perm (PlaneAccess.darts G u.plane.graph) i).map _

theorem charges_perm (i : X) :
    (u.plane.data.charges i).Perm
      (Sweep.weighted (rims (u.plane.plane i)).edges (rims (u.plane.plane i)).stars
        (scaleAt K n i)) := by
  apply List.Perm.append
  · exact (u.edges_perm i).map _
  exact (PlaneAccess.stars_perm u.plane.neighbor u.plane.plane i).map _

theorem rotationMap (i : X) :
    Sweep.Interface.RotationMap (u.plane.data.edges i)
      (around (Rotation.reverse (G i))) (turn (u.plane.rotation i)) (fun p => site p.1) :=
  (Sweep.Medial.rotationMap (u.plane.plane i)).perm (u.edges_perm i).symm

theorem facial (i : X) :
    Sweep.Facial (u.plane.data.edges i) (u.plane.data.charges i)
      (around (Rotation.reverse (G i)) * turn (u.plane.rotation i)) (fun p => site p.1) :=
  (Sweep.Medial.facial (u.plane.plane i) (u.plane.neighbor i) (scaleAt K n i)).perm
    (u.edges_perm i).symm (u.charges_perm i).symm

noncomputable def drawing (i : X) :
    Sweep.RimDrawing (u.plane.data.edges i) (u.plane.data.charges i)
      (Center (u.plane.rotation i)) :=
  (Sweep.Medial.drawing (u.plane.plane i) (u.plane.neighbor i) (scaleAt K n i)).perm
    (u.edges_perm i).symm (u.charges_perm i).symm

theorem conditions (i : X) :
    Sweep.Conditions (u.plane.data.edges i) (u.plane.data.charges i) (u.masks i)
      (lowPrice K n i) (u.a.sites.rows i) (K i) (u.shore i) := by
  have hp := u.plane.pricing i
  exact Sweep.Conditions.ofDrawing (u.marking i) (u.smallFree i) (u.spans i).2
    (u.spans i).1 (fun a ha => (u.direct_singleton i a).permits
      (Finset.singleton_subset_iff.mpr ha) (Finset.Subset.refl _)) hp.priority hp.orderRule
    ((u.ctx i).attachment hp) ((u.ctx i).small_direct hp)
    (u.drawing i) (u.rotationMap i) (u.facial i)

end Planar.Stack.PlaneCall
end

-- Planar.MachineFilterPlane
section
/-!
# Accessing both sides of each plane dart
-/

namespace Planar.Stack.Domain
open Equiv
variable {X Y : Type} {x : X → Word} {y : Y → Word} {D : X → Type}
    {σ : ∀ i, Perm (D i)} (d : Domain x D)

theorem inverseAt (hu : Uniform x d.code (fun i a => d.code i (σ i a)))
    {a : ∀ i, D i} (ha : Can x (fun i => d.code i (a i))) :
    Can x (fun i => d.code i ((σ i)⁻¹ (a i))) := by
  have he := d.eq Sigma.fst (a := fun u : Σ i, D i => σ u.1 u.2)
    (b := fun u => a u.1) hu (d.lift ha)
  obtain ⟨b,hb,hc⟩ := d.pick (fun i b => σ i b = a i) he (fun i => (σ i).surjective (a i))
  apply hc.congr
  intro i
  rw [← hb i]
  exact congrArg (d.code i) ((σ i).left_inv (b i)).symm

theorem inverseUniform (hu : Uniform x d.code (fun i a => d.code i (σ i a))) :
    Uniform x d.code (fun i a => d.code i ((σ i)⁻¹ a)) :=
  Domain.inverseAt (d.pull Sigma.fst d.outer) (σ := fun u : Σ i, D i => σ u.1) (a := Sigma.snd)
    (hu.pull Sigma.fst d.outer) d.var

end Planar.Stack.Domain

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Equiv Sweep.Medial

noncomputable def filterAccess : FilterAccess x
    (fun i => around (Rotation.reverse (G i))) (fun i => turn (u.plane.rotation i))
    (fun _ p => site p.1) := by
  let d := PlaneAccess.darts G u.plane.graph
  let e := d.product (Domain.bool x)
  have hc : Can e.bind (fun a => pair (d.code a.1 a.2.1) [a.2.2]) := e.var
  have hσ := PlaneAccess.rotation u.plane.graph u.plane.plane u.plane.table
  let j := fun a : Σ i, (G i).Dart × Bool => a.2.1
  refine ⟨u.localAccess.sites,e,?_,?_,?_⟩
  · have hr := PlaneAccess.reverse (G := fun a : Σ i, (G i).Dart × Bool => G a.1) (a := j) hc.fst
    apply Can.congr (hc.snd.ite (hr.pair (Can.const _ [false]))
      (hc.fst.pair (Can.const _ [true])))
    rintro ⟨i,a,b⟩
    cases b <;> rfl
  · have hf := hσ.call Sigma.fst j e.outer hc.fst
    have hg := (d.inverseUniform (σ := u.plane.rotation) hσ).call Sigma.fst j e.outer hc.fst
    apply Can.congr (hc.snd.ite (hf.pair (Can.const _ [false]))
      (hg.pair (Can.const _ [true])))
    rintro ⟨i,a,b⟩
    cases b <;> rfl
  · exact PlaneAccess.site_of (G := fun a : Σ i, (G i).Dart × Bool => G a.1) (a := j) hc.fst

end Planar.Stack.PlaneCall
end

-- Planar.MachineThreeColors
section
/-!
# Charged faces seeing three colors

Every such face contributes at least one incident dart at a radial
vertex of degree greater than two in the three-color interface.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open Stack.Integrate Incidence Incidence.Indexed
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {star : I → Finset V} {rim : I → Finset E}
    {owner : E → I} {j : I} {z : R}

def Three (X Y S : Finset V) :=
  ¬Disjoint S X ∧ ¬Disjoint S Y ∧ ¬Disjoint S (X ∪ Y)ᶜ

theorem Three.split {U : Finset V} (h : Three X Y U) (hd : Disjoint X Y) :
    Demand.Split U X ∧ Demand.Split U Y ∧ Demand.Split U (X ∪ Y) := by
  obtain ⟨a,ha,hx⟩ := not_disjoint_iff.mp h.1
  obtain ⟨b,hb,hy⟩ := not_disjoint_iff.mp h.2.1
  obtain ⟨c,hc,hz⟩ := not_disjoint_iff.mp h.2.2
  exact ⟨⟨⟨a,ha,hx⟩,b,hb,disjoint_right.mp hd hy⟩,
    ⟨⟨b,hb,hy⟩,a,ha,disjoint_left.mp hd hx⟩,
    ⟨⟨a,ha,mem_union_left _ hx⟩,c,hc,mem_compl.mp hz⟩⟩

theorem edge_not_three (hd : Disjoint X Y) (a : E) (P : Arcs E V) :
    ¬Three X Y {P.tail a,P.head a} := by
  intro h
  obtain ⟨h₁,h₂,h₃⟩ := h.split hd
  have ha : a ∈ contact P X Y := mem_inter.mpr
    ⟨mem_border.mpr ((Demand.split_pair ..).mp h₁),mem_border.mpr ((Demand.split_pair ..).mp h₂)⟩
  obtain ⟨_,hm,hn⟩ := h₃.2
  exact hn ((edge_pure hd ha).1 hm)

theorem split_rim {U : Finset V} (hp : Part P (star j) (rim j))
    (h : Demand.Split (star j) U) : ∃ a ∈ rim j, a ∈ P.border U := by
  by_contra hn
  have hh : Level (star j) (Arcs.bit U) := by
    apply hp.even
    intro a ha
    have hu := out_border.mp (show a ∉ P.border U from fun he => hn ⟨a,ha,he⟩)
    simp [Arcs.bit,hu]
  obtain ⟨⟨u,hu,hu'⟩,v,hv,hv'⟩ := h
  have he := hh u hu v hv
  simp [Arcs.bit,hu',hv'] at he

theorem three_rim (h : P.Dual D) (hd : regular D) (hxy : Disjoint X Y)
    (hr : Rims P D star rim owner) (hh : Three X Y (star j)) :
    ∃ a ∈ rim j, a ∈ boundary P X Y ∧ 2 < (sectionAt D (boundary P X Y) (D.tail a)).card := by
  obtain ⟨h₁,h₂,h₃⟩ := hh.split hxy
  obtain ⟨a,ha,ha'⟩ := split_rim (hr.part j) h₃
  have he : a ∈ boundary P X Y := P.border_union_sub X Y ha'
  refine ⟨a,ha,he,?_⟩
  by_contra! hle
  have hc {U : Finset V} (hs : P.border U ⊆ boundary P X Y) (hu : Demand.Split (star j) U) :
      a ∈ P.border U := by
    obtain ⟨e,he',he''⟩ := split_rim (hr.part j) hu
    have hh := section_tight hd hs (div_zero h (Subset.refl _) (D.tail a))
      (fun _ h => cut_one h) ⟨e,he'',Or.inl (hr.same _ _ ha _ he')⟩ hle
    have hm : a ∈ sectionAt D (P.border U) (D.tail a) := by
      rw [hh]
      exact mem_section.mpr ⟨he,Or.inl rfl⟩
    exact (mem_section.mp hm).1
  have hp := (edge_pure hxy (P := P) (a := a) (mem_inter.mpr
    ⟨hc subset_union_left h₁,hc subset_union_right h₂⟩)).1
  exact mem_border.mp ha' ⟨fun _ => hp (mem_insert_of_mem (mem_singleton_self _)),
    fun _ => hp (mem_insert_self ..)⟩

end Planar.Sweep.Short
end

-- Planar.MachineFewColors
section
/-!
# Index bounds for the held flags and the tricolor bits
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open Stack.Integrate Incidence Incidence.Indexed
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {star : I → Finset V} {rim : I → Finset E}
    {owner : E → I} {j : I} {z : R}
open Local

theorem three_bound [Nonempty V] [Nonempty R] (h : P.Dual D) (hd : regular D)
    (hxy : Disjoint X Y) (hr : Rims P D star rim owner)
    (hc : FewCuts P (boundary P X Y) (2^r)) {M : Finset (E ⊕ I)}
    (hm : ∀ i ∈ M, Three X Y (support (ends P) star i)) : M.card ≤ errors r := by
  obtain ⟨F,_,_,hf,hh⟩ := forest h hc
  obtain ⟨x⟩ := ‹Nonempty R›
  let L := univ.biUnion (stops D (boundary P X Y) x x)
  have he : M ⊆ L.image (fun a => (Sum.inr (owner a) : E ⊕ I)) := by
    rintro (a|j) hi
    · exact False.elim (edge_not_three hxy a P (hm _ hi))
    obtain ⟨a,ha,ha',hs⟩ := three_rim h hd hxy hr (j := j) (hm _ hi)
    refine mem_image.mpr ⟨a,mem_biUnion.mpr ⟨D.tail a,mem_univ _,?_⟩,?_⟩
    · rw [stops,if_pos (Or.inl hs)]
      exact mem_section.mpr ⟨ha',Or.inl rfl⟩
    · exact congrArg Sum.inr ((hr.charged j a).mp ha)
  exact (card_le_card he).trans (card_image_le.trans
    ((stops_bound D (boundary P X Y) x x).trans (Nat.add_le_add_right (extras_bound h hd hf hh) 4)))

theorem flag_three {c : Colors V} {U : Finset V} (h : c.flag U) : Three c.G c.U U := by
  obtain ⟨v,hv,ht⟩ := not_disjoint_iff.mp h.2.2.2
  have hh : v ∈ (c.G ∪ c.U)ᶜ := mem_compl.mpr (notMem_union.mpr
    ⟨disjoint_right.mp c.gt ht,disjoint_right.mp c.ut ht⟩)
  exact ⟨h.2.2.1,h.1,fun hd => disjoint_left.mp hd hv hh⟩

theorem tri_three {c : Colors V} {U : Finset V} (h : c.tri U) : Three c.U c.J U := by
  obtain ⟨v,hv,ht⟩ := not_disjoint_iff.mp h.2.2
  have hh : v ∈ (c.U ∪ c.J)ᶜ := mem_compl.mpr (disjoint_right.mp c.ujo ht)
  exact ⟨h.1,h.2.1,fun hd => disjoint_left.mp hd hv hh⟩

end Planar.Sweep.Short
end

-- Planar.MachineExitExpose
section
/-!
# Exterior witnesses on demands meeting the known center

On a two-color rim all exterior sites of the selected color are
available. On a three-color rim a single representative suffices.
-/

namespace Planar.Sweep.Short
open Finset Demand
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {d : I → Finset V} {X Y J Z R B : Finset V} {M : Finset I}
    {es : Demand.Edges V} {ds : Demand.Charges V}

structure Exposes (d : I → Finset V) (J X Z : Finset V) : Prop where
  subset : Z ⊆ X
  visible : ∀ i, ¬Disjoint (d i) J → ¬Disjoint (d i) X → ¬Disjoint (d i) Z
  contains : ∀ i, ¬Disjoint (d i) J → d i ⊆ X ∪ J → d i \ J ⊆ Z

structure Endpoints (d : I → Finset V) (J X B : Finset V) : Prop where
  subset : B ⊆ X
  present : ∀ i, ¬Disjoint (d i) J → ¬Disjoint (d i) X → d i ⊆ X ∪ J → ¬Disjoint (d i) B

noncomputable def marking (d : I → Finset V) (X J : Finset V) :=
  univ.filter (fun i => Three X J (d i))

noncomputable def expose (d : I → Finset V) (J B : Finset V) (M : Finset I) (R : Finset V) :=
  R ∪ ((univ.filter (fun i => i ∉ M ∧ ¬Disjoint (d i) J ∧ ¬Disjoint (d i) B)).biUnion d \ J)

theorem mem_expose {a : V} :
    a ∈ expose d J B M R ↔ a ∈ R ∨ (∃ i, (i ∉ M ∧ ¬Disjoint (d i) J ∧
      ¬Disjoint (d i) B) ∧ a ∈ d i) ∧ a ∉ J := by
  simp [expose]

theorem outside_meets {S A : Finset V} (h : ¬Disjoint S Aᶜ) : ¬S ⊆ A :=
  fun hs => h (disjoint_compl_right.mono_left hs)

theorem inside_of_miss {S A : Finset V} (h : Disjoint S Aᶜ) : S ⊆ A :=
  fun _ ha => not_not.mp (fun hn => disjoint_left.mp h ha (mem_compl.mpr hn))

theorem Endpoints.mark [Nonempty V] (h : Endpoints d J X B) (hxy : Disjoint X J) :
    ∃ R : Finset V, R.card ≤ (marking d X J).card ∧
      Exposes d J X (expose d J B (marking d X J) R) := by
  let M := marking d X J
  have rep (i : I) (hi : i ∈ M) : ∃ a ∈ d i, a ∈ X :=
    not_disjoint_iff.mp (mem_filter.mp hi).2.1
  choose! f hf hx using rep
  let R := M.image f
  have hc (i : I) (hj : ¬Disjoint (d i) J) (hi : d i ⊆ X ∪ J) :
      d i \ J ⊆ expose d J B M R := by
    intro a ha
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    have hu : ¬ Disjoint (d i) X := fun hd =>
      disjoint_left.mp hd ha ((mem_union.mp (hi ha)).resolve_right hn)
    have hm : i ∉ M := fun he => outside_meets (mem_filter.mp he).2.2.2 hi
    exact mem_expose.mpr (Or.inr ⟨⟨i,⟨hm,hj,h.present i hj hu hi⟩,ha⟩,hn⟩)
  have he (i : I) (hm : i ∉ M) (hj : ¬Disjoint (d i) J) (hh : ¬Disjoint (d i) X) :
      d i ⊆ X ∪ J :=
    inside_of_miss (not_not.mp (fun h => hm (mem_filter.mpr ⟨mem_univ _,hh,hj,h⟩)))
  refine ⟨R,card_image_le,⟨?_,?_,hc⟩⟩
  · intro a ha
    rcases mem_expose.mp ha with ha|⟨⟨i,⟨hm,hj,hb⟩,hi⟩,hn⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact hx i hi
    · have hh : ¬Disjoint (d i) X := fun hh => hb (hh.mono_right h.subset)
      exact (mem_union.mp (he i hm hj hh hi)).resolve_right hn
  · intro i hj hh hd
    by_cases hm : i ∈ M
    · exact disjoint_left.mp hd (hf i hm) (mem_expose.mpr (Or.inl (mem_image_of_mem _ hm)))
    obtain ⟨a,ha,hu⟩ := not_disjoint_iff.mp hh
    exact disjoint_left.mp hd ha (hc i hj (he i hm hj hh)
      (mem_sdiff.mpr ⟨ha,disjoint_left.mp hxy hu⟩))

theorem Exposes.independent (h : Exposes d J X Z) (hxy : Disjoint X J)
    (hd : ∀ D, Billed es ds D → ∃ j, D = d j) (hy : Y = (X ∪ J)ᶜ) :
    Independent es ds Y J (X \ Z) := by
  intro D hb hj hh
  obtain ⟨i,rfl⟩ := hd _ hb
  obtain ⟨a,ha,hm⟩ := not_disjoint_iff.mp hh
  obtain ⟨hx,hz⟩ := mem_sdiff.mp hm
  constructor
  · intro hn
    rw [hy] at hn
    exact hz (h.contains i hj (inside_of_miss hn) (mem_sdiff.mpr ⟨ha,disjoint_left.mp hxy hx⟩))
  · have he := h.visible i hj (fun h => disjoint_left.mp h ha hx)
    obtain ⟨b,hb,hb'⟩ := not_disjoint_iff.mp he
    have hu := h.subset hb'
    apply not_disjoint_iff.mpr
    refine ⟨b,hb,mem_compl.mpr ?_⟩
    rw [hy]
    exact notMem_union.mpr ⟨notMem_union.mpr ⟨fun h => mem_compl.mp h (mem_union_left _ hu),
      disjoint_left.mp hxy hu⟩,fun h => (mem_sdiff.mp h).2 hb'⟩

end Planar.Sweep.Short
end

-- Planar.MachineExitSelect
section
/-!
# Computing the exposed subset of an exterior shore
-/

namespace Planar.Stack.Domain
open Planar.Sweep Planar.Sweep.Short
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V I : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    (v : Domain x V) (e : Domain x I)
    {d : ∀ i, I i → Finset (V i)} {M : ∀ i, Finset (I i)}
    {A B R J : ∀ i, Finset (V i)}

theorem canExpose (hd : Uniform x e.code (fun i j => v.subsetCode i (d i j)))
    (hj : Can x (fun i => v.subsetCode i (J i))) (hb : Can x (fun i => v.subsetCode i (B i)))
    (hm : Can x (fun i => e.subsetCode i (M i))) (hr : Can x (fun i => v.subsetCode i (R i))) :
    Can x (fun i => v.subsetCode i (expose (d i) (J i) (B i) (M i) (R i))) := by
  let w := v.pull Sigma.fst e.outer
  have hd' : Can e.bind (fun t => w.subsetCode t (d t.1 t.2)) := hd
  have h₁ := w.disjoint (S := fun t : Σ i, I i => d t.1 t.2) (T := fun t : Σ i, I i => J t.1) hd' (e.lift hj)
  have h₂ := w.disjoint (S := fun t : Σ i, I i => d t.1 t.2) (T := fun t : Σ i, I i => B t.1) hd' (e.lift hb)
  have hh := (e.has hm).neg.and (h₁.neg.and h₂.neg)
  unfold expose
  apply v.union hr
  apply v.diff _ hj
  apply e.biUnion v (g := d) hd
  apply e.collectSet
  exact hh.congr (by intro t; simp)

end Planar.Stack.Domain
end

-- Planar.MachineExitSeeds
section
/-!
# Seeding the remaining exits of a known cut

Remove the exceptional darts of an interface. Every component left
on the boundary of the known center which contains an edge must
either touch a removed dart or use an edge outside the chosen forest.
The assertion also covers a one-edge cycle.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open scoped Classical
variable {C W : Finset E} {U : Finset R} {z : R}

noncomputable def points (D : Arcs E R) (S : Finset E) :=
  S.image D.tail ∪ S.image D.head

theorem mem_points : x ∈ points D S ↔ D.Active S x := by
  simp only [points,mem_union,mem_image,Active,Touch]
  constructor
  · rintro (⟨a,ha,hh⟩|⟨a,ha,hh⟩)
    · exact ⟨a,ha,Or.inl hh⟩
    · exact ⟨a,ha,Or.inr hh⟩
  rintro ⟨a,ha,h|h⟩
  · exact Or.inl ⟨a,ha,h⟩
  · exact Or.inr ⟨a,ha,h⟩

theorem points_le (D : Arcs E R) (S : Finset E) : (points D S).card ≤ 2 * S.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem slice_even (h : D.LoopSet T) (hc : ∀ a ∈ T, D.tail a ∈ U ↔ D.head a ∈ U) :
    D.LoopSet (T.filter (fun a => D.tail a ∈ U)) := by
  intro p
  let f (z : R) := if z ∈ U then p z else 0
  have hh : ∑ a ∈ T.filter (fun a => D.tail a ∈ U), D.gradient p a =
      ∑ a ∈ T, D.gradient f a := by
    rw [sum_filter]
    refine sum_congr rfl (fun a ha => ?_)
    by_cases hm : D.tail a ∈ U
    · simp [f,gradient,hm,(hc a ha).mp hm]
    · simp [f,gradient,hm,mt (hc a ha).mpr hm]
  rw [hh]
  exact h f

theorem hits_point (h : D.LoopSet T) (ht : T ⊆ H) (hf : D.EdgeForest F)
    (hx : D.Active (T \ C) x) :
    ∃ y ∈ points D (C ∪ (H \ F)), D.Linked (T \ C) x y := by
  by_contra hn
  let U := D.piece (T \ C) x
  have hh (e : E) (he : e ∈ C ∪ (H \ F)) (z : R) (hz : D.Touch z e) : z ∉ U :=
    fun hu => hn ⟨z,mem_points.mpr ⟨e,he,hz⟩,mem_piece.mp hu⟩
  have hc : ∀ a ∈ T, D.tail a ∈ U ↔ D.head a ∈ U := by
    intro a ha
    by_cases h : a ∈ C
    · exact iff_of_false (hh a (mem_union_left _ h) _ (Or.inl rfl))
        (hh a (mem_union_left _ h) _ (Or.inr rfl))
    exact piece_step D x (mem_sdiff.mpr ⟨ha,h⟩)
  have he : T.filter (fun a => D.tail a ∈ U) ⊆ F := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    by_contra hm
    exact hh a (mem_union_right _ (mem_sdiff.mpr ⟨ht h₁,hm⟩)) _ (Or.inl rfl) h₂
  have hu := hf _ he (slice_even h hc)
  obtain ⟨a,ha,hm⟩ := hx
  have hb := (mem_sdiff.mp ha).1
  have h₁ : D.tail a ∈ U := by
    rcases hm with rfl|rfl
    · exact mem_own ..
    · exact (hc a hb).mpr (mem_own ..)
  exact (show (T.filter (fun a => D.tail a ∈ U)).Nonempty from
    ⟨a,mem_filter.mpr ⟨hb,h₁⟩⟩).ne_empty hu

end Planar.Sweep.Short
end

-- Planar.MachineExitEdge
section
/-!
# Ordinary exits expose all two-color demand shores
-/

namespace Planar.Sweep.Short
open Finset Demand
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {d : I → Finset V} {X Y J Z R B : Finset V} {M : Finset I}
    {es : Demand.Edges V} {ds : Demand.Charges V}

open Stack.Integrate Tree.Radial Tree.Radial.Arcs
variable {E : Type} [DecidableEq E] [Fintype E] {P : Arcs E V}
    {l : List E} {T : Finset E}

noncomputable def exterior (P : Arcs E V) (J : Finset V) (T : Finset E) :=
  points P T \ J

theorem mem_exterior {v : V} :
    v ∈ exterior P J T ↔ (∃ e ∈ T, P.Touch v e) ∧ v ∉ J := by
  rw [exterior,mem_sdiff,mem_points]
  rfl

theorem endpoints (h : Disjoint X J) (hs : ∀ i, Spans (l.map (ends P)) (d i)) :
    Endpoints d J X (exterior P J (contact P X J)) := by
  constructor
  · intro v hv
    obtain ⟨⟨a,ha,hh⟩,hn⟩ := mem_exterior.mp hv
    rcases (mem_contact h).mp ha with he|he <;> rcases hh with rfl|rfl <;> tauto
  intro i hj hx hd
  obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp hj
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hx
  obtain ⟨e,he,hp,hh⟩ := (hs i).split_edge (X := J)
    ⟨⟨u,hu,hu'⟩,v,hv,disjoint_left.mp h hv'⟩
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  have ht : P.tail a ∈ d i := hp (mem_insert_self ..)
  have hc : P.head a ∈ d i := hp (mem_insert_of_mem (mem_singleton_self _))
  have hm : ¬ (P.tail a ∈ J ↔ P.head a ∈ J) := (split_pair ..).mp hh
  have hx : a ∈ contact P X J := by
    rw [mem_contact h]
    have h₁ := mem_union.mp (hd ht)
    have h₂ := mem_union.mp (hd hc)
    tauto
  apply not_disjoint_iff.mpr
  by_cases hu : P.tail a ∈ J
  · exact ⟨_,hc,mem_exterior.mpr ⟨⟨a,hx,Or.inr rfl⟩,fun h => hm (iff_of_true hu h)⟩⟩
  · exact ⟨_,ht,mem_exterior.mpr ⟨⟨a,hx,Or.inl rfl⟩,hu⟩⟩

end Planar.Sweep.Short
end

-- Planar.MachineExitKnown
section
/-!
# Recovering exterior labels by radial connectivity

A retained crossing of the center belongs to the chosen side if and
only if either of its incident vertices sees that side. At the few
exceptional vertices the edge labels can be recorded individually.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open scoped Classical
variable {C W : Finset E} {U : Finset R} {z : R}

noncomputable def exceptional (D : Arcs E R) (H : Finset E) :=
  univ.biUnion (fun x => if 2 < (sectionAt D H x).card then sectionAt D H x else ∅)

theorem exceptional_le (D : Arcs E R) (H : Finset E) :
    (exceptional D H).card ≤ ∑ z, extras D H z := by
  apply le_trans card_biUnion_le
  apply sum_le_sum
  intro z _
  unfold extras
  split <;> simp

theorem retained (ha : a ∈ H) (hc : a ∉ exceptional D H) (hx : D.Touch x a) :
    (sectionAt D H x).card ≤ 2 := by
  by_contra! h
  apply hc
  refine mem_biUnion.mpr ⟨x,mem_univ _,?_⟩
  rw [if_pos h]
  exact mem_section.mpr ⟨ha,hx⟩

theorem exit_active (h : P.Dual D) (hd : regular D)
    (hc : C = exceptional D (boundary P X Y)) (ha : a ∈ P.border Y \ C)
    (hx : D.Touch x a) : D.Active (contact P X Y \ C) x ↔ a ∈ contact P X Y := by
  subst C
  obtain ⟨ha,hc⟩ := mem_sdiff.mp ha
  refine ⟨?_,fun hm => ⟨a,mem_sdiff.mpr ⟨hm,hc⟩,hx⟩⟩
  intro hh
  have he : a ∈ boundary P X Y := mem_union_right _ ha
  have ht := contact_tight h hd (active_mono sdiff_subset hh) (retained he hc hx)
  have hh : a ∈ sectionAt D (contact P X Y) x := by
    rw [ht]
    exact mem_section.mpr ⟨he,hx⟩
  exact (mem_section.mp hh).1

noncomputable def decode (D : Arcs E R) (T C W : Finset E) (U : Finset R) : Finset E :=
  W ∪ (T \ C).filter (fun a => D.tail a ∈ U.biUnion (D.piece (T \ C)))

noncomputable def seeds (D : Arcs E R) (H F C W : Finset E) :=
  (points D (C ∪ (H \ F))).filter (D.Active (W \ C))

theorem decode_eq (h : P.Dual D) (hd : regular D)
    (hc : C = exceptional D (boundary P X Y)) (hf : D.EdgeForest F) :
    decode D (P.border Y) C (contact P X Y ∩ C)
      (seeds D (boundary P X Y) F C (contact P X Y)) = contact P X Y := by
  let f := D.Active (contact P X Y \ C)
  have he (e : E) (ha : e ∈ P.border Y \ C) : f (D.tail e) ↔ f (D.head e) :=
    (exit_active h hd hc ha (.inl rfl)).trans (exit_active h hd hc ha (.inr rfl)).symm
  ext a
  rw [decode,mem_union,mem_inter,mem_filter,mem_biUnion]
  constructor
  · rintro (⟨ha,_⟩|⟨ha,z,hz,hl⟩)
    · exact ha
    exact (exit_active h hd hc ha (.inl rfl)).mp
      (((mem_piece.mp hl) f he).mp (mem_filter.mp hz).2)
  intro ha
  by_cases hm : a ∈ C
  · exact Or.inl ⟨ha,hm⟩
  have ht := mem_sdiff.mpr ⟨(mem_inter.mp ha).2,hm⟩
  obtain ⟨y,hy,hw⟩ := hits_point (h.even Y)
    (show P.border Y ⊆ boundary P X Y from subset_union_right) hf (Active.tail D ht)
  have hh : f (D.tail a) := (exit_active h hd hc ht (.inl rfl)).mpr ha
  exact Or.inr ⟨ht,y,mem_filter.mpr ⟨hy,(hw f he).mp hh⟩,mem_piece.mpr hw.symm⟩

theorem exit_seeds [Nonempty V] [Nonempty R] (h : P.Dual D) (hd : regular D)
    (hk : FewCuts P (boundary P X Y) (2^r)) :
    ∃ (C W : Finset E) (U : Finset R), C.card ≤ 6*2^r ∧ W.card ≤ 6*2^r ∧ U.card ≤ 14*2^r ∧
      decode D (P.border Y) C W U = contact P X Y := by
  obtain ⟨F,_,tree,hf,hr⟩ := forest h hk
  let H := boundary P X Y
  let C := exceptional D H
  have hh : C.card ≤ 6*2^r := (exceptional_le D H).trans (extras_bound h hd hf hr)
  refine ⟨C,contact P X Y ∩ C,seeds D H F C (contact P X Y),hh,
    (card_le_card inter_subset_right).trans hh,?_,decode_eq h hd rfl tree⟩
  apply le_trans (card_le_card (filter_subset _ _))
  apply le_trans (points_le D _)
  have ht := card_union_le C (H \ F)
  change (H \ F).card ≤ _ at hr
  omega

end Planar.Sweep.Short
end

-- Planar.MachineExitProgram
section
/-!
# Listing the possible subdivisions of a known ordinary cut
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
open Sweep.Short
variable (s : Survey x A B star rim)
    {J : ∀ i, Finset (V i)} {C W : ∀ i, Finset (E i)} {U : ∀ i, Finset (R i)}

theorem canDecode (hj : Can x (fun i => s.sites.subsetCode i (J i)))
    (hc : Can x (fun i => s.darts.subsetCode i (C i)))
    (hw : Can x (fun i => s.darts.subsetCode i (W i)))
    (hu : Can x (fun i => s.radial.subsetCode i (U i))) :
    Can x (fun i => s.darts.subsetCode i
      (Sweep.Short.decode (B i) ((A i).border (J i)) (C i) (W i) (U i))) := by
  let T := fun i => (A i).border (J i) \ C i
  have ht := s.darts.diff (s.primal.border_code hj) hc
  have hh : Uniform x s.radial.code (fun i z =>
      s.radial.subsetCode i ((B i).piece (T i) z)) := by
    apply Uniform.of_call
    intro Y y arg z hx hz
    exact (s.dual.pull arg hx).piece_code (F := fun j => T (arg j)) (a := z)
      (hx.trans (ht.reindex arg)) hz
  have hb := s.radial.biUnion s.radial (g := fun i => (B i).piece (T i)) hh hu
  have hd := s.radial.memberOf (fun a : Σ i, E i => a.1)
    (a := fun a => (B a.1).tail a.2) (S := fun a => (U a.1).biUnion ((B a.1).piece (T a.1)))
    (s.darts.lift hb) s.dual.tail
  unfold Sweep.Short.decode
  apply s.darts.union hw
  apply s.darts.collectSet
  exact ((s.darts.has ht).and hd).congr (by intro a; rw [Finset.mem_filter])

theorem exitList [∀ i, Nonempty (V i)] [∀ i, Nonempty (R i)]
    (hd : ∀ i, regular (B i)) (hj : Can x (fun i => s.sites.subsetCode i (J i))) (r : ℕ) :
    Produces x (fun i => pack (s.darts.subsetCode i)) (fun i l =>
      ∀ X, Disjoint X (J i) → (cells ((s.darts.rows i).map (ends (A i))) X (J i)).card ≤ r →
        contact (A i) X (J i) ∈ l) := by
  obtain ⟨L,hL,hk⟩ := s.darts.shortSets (6 * 2^r)
  obtain ⟨M,hM,hm⟩ := s.radial.shortSets (14 * 2^r)
  let src := fun i => L i ×ˢ (L i ×ˢ M i)
  let g := fun i => prodCode (s.darts.subsetCode i)
    (prodCode (s.darts.subsetCode i) (s.radial.subsetCode i))
  let f := fun i (p : Finset (E i) × Finset (E i) × Finset (R i)) =>
    Sweep.Short.decode (B i) ((A i).border (J i)) p.1 p.2.1 p.2.2
  have hp : Can x (fun i => pack (g i) (src i)) := hL.product (hL.product hM)
  have he : Uniform x g (fun i p => s.darts.subsetCode i (f i p)) := by
    apply Uniform.of_call
    intro Y y arg p hx h
    unfold g prodCode at h
    exact (s.pull arg hx).canDecode (J := fun j => J (arg j))
      (C := fun j => (p j).1) (W := fun j => (p j).2.1) (U := fun j => (p j).2.2)
      (hx.trans (hj.reindex arg)) h.fst h.snd.fst h.snd.snd
  refine ⟨_,he.map (b := s.darts.subsetCode) (f := f) hp,?_⟩
  intro i X h hh
  obtain ⟨C,W,U,hc,hw,hu,ho⟩ := exit_seeds (s.pairing i) (hd i) (cells_bound h hh)
  exact List.mem_map.mpr ⟨(C,W,U),List.mem_product.mpr ⟨(hk _ _).mpr hc,
    List.mem_product.mpr ⟨(hk _ _).mpr hw,(hm _ _).mpr hu⟩⟩,ho⟩

end Survey
end Planar.Stack.Integrate
end

-- Planar.MachinePlaneFlags
section
/-!
# Listing the hidden flags and all tricolor bits

One list covers every choice supported on the tricolor faces,
including either bit needed to finish a held comparison.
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

def ThreeList (i : X) (r : ℕ) (l : List (Finset (PlaneCase.DemandIndex (G := G) i))) :=
  ∀ c : Sweep.Local.Colors (Edge (G i)), (cells (u.plane.data.edges i) c.U c.J).card ≤ r →
    u.ShortGroup i r c.G c.U → ∀ p : PlaneCase.DemandIndex (G := G) i → Prop,
      ((∀ j, p j → c.tri (u.plane.supports i j)) ∨
       (∀ j, p j → c.flag (u.plane.supports i j))) →
      ∃ S ∈ l, ∀ j, j ∈ S ↔ p j

theorem flagList (r : ℕ) :
    Produces x (fun i => pack (u.plane.survey.indices.subsetCode i)) (fun i => u.ThreeList i r) := by
  obtain ⟨l,hl,ok⟩ := u.plane.survey.indices.shortSets (errors r)
  refine ⟨l,hl,?_⟩
  intro i c hc h p hp
  let M := univ.filter p
  refine ⟨M,(ok i M).mpr ?_,fun j => by simp [M]⟩
  let _ := u.plane.sites_nonempty i
  let _ := u.plane.vertices_nonempty i
  have hh (A B : Finset (Edge (G i))) (hs : Disjoint A B)
      (he : (cells (u.plane.data.edges i) A B).card ≤ r)
      (hm : ∀ j, p j → Three A B (u.plane.supports i j)) : M.card ≤ errors r := by
    rw [u.supports_eq] at hm
    exact three_bound (u.plane.survey.pairing i) (u.radial_regular i) hs (u.charged_rims i)
      (cells_bound (L := (darts G u.plane.graph).rows i) hs he)
      (fun j hj => hm j (mem_filter.mp hj).2)
  rcases hp with hp|hp
  · exact hh _ _ c.uj hc (fun j hj => tri_three (hp j hj))
  · exact hh _ _ c.ug.symm h.cells (fun j hj => flag_three (hp j hj))

end Planar.Stack.PlaneCall
end

-- Planar.MachinePlaneExits
section
/-!
# Exit data for an arbitrary known center in the plane case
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
open Sweep.Short
variable (s : Survey x A B star rim)
    {J : ∀ i, Finset (V i)} {C W : ∀ i, Finset (E i)} {U : ∀ i, Finset (R i)}

theorem canExterior (hj : Can x (fun i => s.sites.subsetCode i (J i)))
    (hw : Can x (fun i => s.darts.subsetCode i (W i))) :
    Can x (fun i => s.sites.subsetCode i (exterior (A i) (J i) (W i))) := by
  have ht := s.darts.imageSet s.sites (f := fun i => (A i).tail) s.primal.tail hw
  have hh := s.darts.imageSet s.sites (f := fun i => (A i).head) s.primal.head hw
  exact s.sites.diff (s.sites.union ht hh) hj

end Survey
end Planar.Stack.Integrate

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
variable {J : ∀ i, Finset (Edge (G i))}

theorem marking_le (hd : Disjoint A H)
    (hc : (cells (u.plane.data.edges i) A H).card ≤ r) :
    (Sweep.Short.marking (u.plane.supports i) A H).card ≤ errors r := by
  let _ := u.plane.sites_nonempty i
  let _ := u.plane.vertices_nonempty i
  rw [u.supports_eq]
  exact three_bound (u.plane.survey.pairing i) (u.radial_regular i) hd (u.charged_rims i)
    (cells_bound (L := (darts G u.plane.graph).rows i) hd hc)
    (fun _ hm => (mem_filter.mp hm).2)

def Exits (i : X) (r : ℕ) (J : Finset (Edge (G i))) (l : List (Finset (Edge (G i)))) :=
  ∀ X, Disjoint X J → (cells (u.plane.data.edges i) X J).card ≤ r →
    ∃ Z ∈ l, Exposes (u.plane.supports i) J X Z

theorem exitChoices (hj : Can x (fun i => u.a.sites.subsetCode i (J i))) (r : ℕ) :
    Produces x u.a.sites.orderCode (fun i => u.Exits i r (J i)) := by
  let _ := u.plane.sites_nonempty
  let _ := u.plane.vertices_nonempty
  let s := u.plane.survey
  let d := s.sites
  let e := s.indices
  rw [u.sites] at hj ⊢
  obtain ⟨L,hL,ok⟩ := s.exitList (J := J) u.radial_regular hj r
  obtain ⟨M,hM,hm⟩ := e.shortSets (errors r)
  obtain ⟨V,hV,hv⟩ := d.shortSets (errors r)
  let src := fun i => L i ×ˢ (M i ×ˢ V i)
  let f := fun i => prodCode (s.darts.subsetCode i) (prodCode (e.subsetCode i) (d.subsetCode i))
  let g := fun i (p : Finset (G i).Dart × Finset (PlaneCase.DemandIndex (G := G) i) ×
      Finset (Edge (G i))) => expose (u.plane.supports i) (J i)
        (exterior (ordinary (u.plane.rotation i)) (J i) p.1) p.2.1 p.2.2
  have hh : Uniform x f (fun i p => d.subsetCode i (g i p)) := by
    apply Uniform.of_call
    intro Y y arg p hx h
    unfold f prodCode at h
    have hj' := hx.trans (hj.reindex arg)
    have he := (s.pull arg hx).canExterior (J := fun j => J (arg j)) (W := fun j => (p j).1)
      hj' h.fst
    exact (d.pull arg hx).canExpose (e.pull arg hx) (d := fun j => u.plane.supports (arg j))
      (J := fun j => J (arg j)) (M := fun j => (p j).2.1) (R := fun j => (p j).2.2)
      (u.plane.box.support.pull arg hx) hj' he h.snd.fst h.snd.snd
  have hs : Can x (fun i => pack (f i) (src i)) := hL.product (hM.product hV)
  refine ⟨_,hh.map (b := d.subsetCode) (f := g) hs,?_⟩
  intro i X hd hc
  have he := endpoints (l := (darts G u.plane.graph).rows i)
    (P := ordinary (u.plane.rotation i)) hd (u.plane.support_spans i)
  obtain ⟨R,hr,ho⟩ := he.mark hd
  refine ⟨_,List.mem_map.mpr ⟨(_,_,R),List.mem_product.mpr ⟨ok i X hd hc,?_⟩,rfl⟩,ho⟩
  have ht := u.marking_le hd hc
  exact List.mem_product.mpr ⟨(hm i _).mpr ht,(hv i R).mpr (hr.trans ht)⟩

end Planar.Stack.PlaneCall
end

-- Planar.MachineExitBoundary
section
/-!
# Reading a local boundary from two exterior masks

Once the first auxiliary run is read, the low slots are precisely
the center together with the movements of that run. To distinguish
the monitored rims it suffices to know which demands at the center
meet each exterior shore.
-/

namespace Planar.Sweep.Short
open Finset Demand
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {d : I → Finset V} {X Y J Z R B : Finset V} {M : Finset I}
    {es : Demand.Edges V} {ds : Demand.Charges V}

open Local
variable {c : Colors V}

def Tricolor (J X Y S : Finset V) :=
  ¬Disjoint S X ∧ ¬Disjoint S J ∧ ¬Disjoint S Y

def Slot (R J Y S : Finset V) :=
  ¬Disjoint S (R ∪ J)ᶜ ∧ ¬Disjoint S (R ∪ J) ∧ (Disjoint S J ∨ Disjoint S Y)

noncomputable def reveal (d : I → Finset V) (R J X Y : Finset V) : Boundary I V :=
  fun i => (decide (Tricolor J X Y (d i)),
    if Slot R J Y (d i) then some (d i ∩ (R ∪ J)ᶜ,d i ∩ (R ∪ J)) else none)

theorem Exposes.side (h : Exposes d J X Z) {i : I} (hi : ¬ Disjoint (d i) J) :
    Disjoint (d i) Z ↔ Disjoint (d i) X :=
  ⟨fun hz => not_not.mp (fun hx => h.visible i hi hx hz),fun hx => hx.mono_right h.subset⟩

theorem Exposes.tri (h : Exposes d c.J c.U X) (g : Exposes d c.J c.O Y) (i : I) :
    Tricolor c.J X Y (d i) ↔ c.tri (d i) := by
  by_cases hj : Disjoint (d i) c.J
  · simp [Tricolor,Colors.tri,hj]
  · simp only [Tricolor,Colors.tri,h.side hj,g.side hj]

theorem low_compl (c : Colors V) : (c.R ∪ c.J)ᶜ = c.P ∪ c.O := by
  ext a
  change a ∈ c.Lᶜ ↔ _
  rw [mem_compl]
  have hp := fun h : a ∈ c.P => disjoint_left.mp c.pl h
  have ho := fun h : a ∈ c.O => disjoint_right.mp c.lo h
  have hh := c.sides a
  rw [mem_union]
  tauto

theorem Exposes.slot (g : Exposes d c.J c.O Y) (i : I) :
    Slot c.R c.J Y (d i) ↔ c.omega (d i) := by
  unfold Slot Colors.omega Colors.L
  rw [low_compl]
  by_cases hj : Disjoint (d i) c.J
  · simp [hj]
  · rw [g.side hj]

theorem reveal_eq (h : Exposes d c.J c.U X) (g : Exposes d c.J c.O Y) :
    reveal d c.R c.J X Y = c.boundary d := by
  funext i
  simp only [reveal,Colors.boundary,h.tri g,g.slot,low_compl,Colors.L]

end Planar.Sweep.Short
end

-- Planar.MachineExitReveal
section
/-!
# Computing a complete local boundary without the exterior shores
-/

namespace Planar.Stack.Domain
open Planar.Sweep Planar.Sweep.Short
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V I : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    (v : Domain x V) (e : Domain x I)
    {d : ∀ i, I i → Finset (V i)} {M : ∀ i, Finset (I i)}
    {A B R J : ∀ i, Finset (V i)}

theorem canReveal (hd : Uniform x e.code (fun i j => v.subsetCode i (d i j)))
    (hr : Can x (fun i => v.subsetCode i (R i))) (hj : Can x (fun i => v.subsetCode i (J i)))
    (ha : Can x (fun i => v.subsetCode i (A i))) (hb : Can x (fun i => v.subsetCode i (B i))) :
    Can x (fun i => v.boundaryCode e i (reveal (d i) (R i) (J i) (A i) (B i))) := by
  let w := v.pull Sigma.fst e.outer
  have hd' : Can e.bind (fun t => w.subsetCode t (d t.1 t.2)) := hd
  let D := fun t : Σ i, I i => d t.1 t.2
  have hh (T : ∀ i, Finset (V i)) (ht : Can x (fun i => v.subsetCode i (T i))) :=
    w.disjoint (S := D) (T := fun t => T t.1) hd' (e.lift ht)
  let L := fun i => R i ∪ J i
  have hl := v.union hr hj
  have hc := v.compl hl
  have ht := (hh A ha).neg.and ((hh J hj).neg.and (hh B hb).neg)
  have he := (hh (fun i => (L i)ᶜ) hc).neg.and
    ((hh L hl).neg.and ((hh J hj).or (hh B hb)))
  have hp := w.inter (S := D) (T := fun t => (L t.1)ᶜ) hd' (e.lift hc)
  have hq := w.inter (S := D) (T := fun t => L t.1) hd' (e.lift hl)
  apply (v.boundary_iff e).mpr
  refine ⟨?_,?_,?_,?_⟩
  · exact ht.bit (fun _ => decide_eq_true_iff)
  · apply he.bit
    intro t
    simp [reveal,Slot,D,L]
  · apply (he.ite hp w.emptySet).congr
    intro t
    simp only [reveal,Slot,D,L]
    split <;> rename_i hh' <;> simp only [hh', if_false] <;> rfl
  · apply (he.ite hq w.emptySet).congr
    intro t
    simp only [reveal,Slot,D,L]
    split <;> rename_i hh' <;> simp only [hh', if_false] <;> rfl

end Planar.Stack.Domain
end

-- Planar.MachineSort
section
/-!
# Sorting and comparison-based pruning

A comparison can use the original input alongside any two records
drawn from the list. We implement stable insertion sort and the operation
that discards a record if another record dominates it. The latter keeps
ties when the supplied domination relation is strict.
-/

namespace Planar.Stack
variable {X α : Type} {x : X → Word} {A : X → Type}
  {repr : ∀ i, A i → Word} {l : ∀ i, List (A i)}

theorem Pack.perm (f : α → Word) {l r : List α} (h : List.Perm l r) :
    (pack f l).length = (pack f r).length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [Pack.cons, length_pair, ih]
  | swap => simp only [Pack.cons, length_pair]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

structure Comparison (l : ∀ i, List (A i)) where
  arg : X
  left : A arg
  right : A arg
  left_mem : left ∈ l arg
  right_mem : right ∈ l arg

def compareWord (x : X → Word) (repr : ∀ i, A i → Word) (l : ∀ i, List (A i))
    (e : Comparison l) := pair (x e.arg) (pair (repr e.arg e.left) (repr e.arg e.right))

namespace Can

theorem takeWhileList (h : Can x (fun i => pack (repr i) (l i))) (p : ∀ i, A i → Bool)
    (test : Can (entryWord x repr l) (fun e => [p e.arg e.val])) :
    Can x (fun i => pack (repr i) ((l i).takeWhile (p i))) := by
  let f := fun i (r : List (A i)) => pack (repr i) (r.takeWhile (p i))
  refine h.foldRight f (const _ []) ?_ ?_
  · let arg := fun e : FoldInput l => (⟨e.arg, e.val, e.mem⟩ : Entry l)
    have h₀ := Can.refl (foldWord x repr l f)
    have ht := (h₀.fst.pair h₀.snd.fst).trans (test.reindex arg)
    apply (ht.ite h₀.snd (const _ [])).congr
    intro e
    simp only [arg, f, List.takeWhile_cons]
    split <;> rfl
  · obtain ⟨q, hq⟩ := h.length
    exact ⟨q, fun i r hs => (Pack.sublist (repr i)
      ((List.takeWhile_sublist (p i)).trans hs)).trans (hq i)⟩

theorem dropWhileList (h : Can x (fun i => pack (repr i) (l i))) (p : ∀ i, A i → Bool)
    (test : Can (entryWord x repr l) (fun e => [p e.arg e.val])) :
    Can x (fun i => pack (repr i) ((l i).dropWhile (p i))) := by
  apply (h.drop (h.takeWhileList p test).unary_length).congr
  intro i
  have he := Pack.append (repr i) ((l i).takeWhile (p i)) ((l i).dropWhile (p i))
  rw [List.takeWhile_append_dropWhile] at he
  rw [he, List.drop_left]

theorem orderedInsert (h : Can x (fun i => pack (repr i) (l i)))
    (r : ∀ i, A i → A i → Prop) [∀ i, DecidableRel (r i)]
    (a : ∀ i, A i) (ha : Can x (fun i => repr i (a i)))
    (test : Decides (entryWord x repr l) (fun e => r e.arg (a e.arg) e.val)) :
    Can x (fun i => pack (repr i) ((l i).orderedInsert (r i) (a i))) := by
  let p := fun i b => decide (¬r i (a i) b)
  have ht : Can (entryWord x repr l) (fun e => [p e.arg e.val]) :=
    test.neg.bit (by intro e; simp [p])
  apply ((h.takeWhileList p ht).append (ha.pair (h.dropWhileList p ht))).congr
  intro i
  rw [List.orderedInsert_eq_take_drop, Pack.append, Pack.cons]

theorem insertionSort (h : Can x (fun i => pack (repr i) (l i)))
    (r : ∀ i, A i → A i → Prop) [∀ i, DecidableRel (r i)]
    (test : Decides (compareWord x repr l) (fun e => r e.arg e.left e.right)) :
    Can x (fun i => pack (repr i) ((l i).insertionSort (r i))) := by
  let f := fun i (u : List (A i)) => pack (repr i) (u.insertionSort (r i))
  refine h.foldRight f (const _ []) ?_ ?_
  · let src := foldWord x repr l f
    let arg := fun e : FoldInput l => e.arg
    let code := fun e : FoldInput l => repr e.arg
    let prev := fun e : FoldInput l => e.rest.insertionSort (r e.arg)
    have h₀ := Can.refl (foldWord x repr l f)
    have hl : Can src (fun e => pack (code e) (prev e)) := h₀.snd.snd
    let toCmp := fun e : Entry prev =>
      (⟨e.arg.arg, e.arg.val, e.val, e.arg.mem,
        e.arg.sub.subset ((List.mem_insertionSort _).mp e.mem)⟩ : Comparison l)
    have hout := outer src code prev
    have hc := (hout.trans (h₀.fst.reindex Entry.arg)).pair
      ((hout.trans (h₀.snd.fst.reindex Entry.arg)).pair (item src code prev))
    exact hl.orderedInsert (fun e => r (arg e)) (fun e => e.val) h₀.snd.fst
      ((test.reindex toCmp).after hc)
  · obtain ⟨q, hq⟩ := h.length
    refine ⟨q, ?_⟩
    intro i u hs
    unfold f
    rw [Pack.perm _ (List.perm_insertionSort _ _)]
    exact (Pack.sublist _ hs).trans (hq i)

end Can

open scoped Classical

noncomputable def survivors (r : α → α → Prop) (l : List α) : List α :=
  l.filter fun a => decide (¬ ∃ b ∈ l, r b a)

@[simp] theorem mem_survivors {r : α → α → Prop} {l : List α} {a : α} :
    a ∈ survivors r l ↔ a ∈ l ∧ ∀ b ∈ l, ¬r b a := by
  simp [survivors]

theorem Can.prune (h : Can x (fun i => pack (repr i) (l i)))
    (r : ∀ i, A i → A i → Prop)
    (test : Decides (compareWord x repr l) (fun e => r e.arg e.left e.right)) :
    Can x (fun i => pack (repr i) (survivors (r i) (l i))) := by
  let src := entryWord x repr l
  let code := fun e : Entry l => repr e.arg
  let prev := fun e : Entry l => l e.arg
  have hl : Can src (fun e => pack (code e) (prev e)) :=
    (Can.outer x repr l).trans (h.reindex Entry.arg)
  have he : Decides src (fun e => ∃ b ∈ l e.arg, r e.arg b e.val) := by
    apply Decides.exists_mem hl (fun e b => r e.arg b e.val)
    let toCmp := fun e : Entry prev =>
      (⟨e.arg.arg, e.val, e.arg.val, e.mem, e.arg.mem⟩ : Comparison l)
    have hout := Can.outer src code prev
    have hc := (hout.trans ((Can.outer x repr l).reindex Entry.arg)).pair
      ((Can.item src code prev).pair (hout.trans ((Can.item x repr l).reindex Entry.arg)))
    exact (test.reindex toCmp).after hc
  exact h.filterList (fun i a => decide (¬ ∃ b ∈ l i, r i b a)) (he.neg.bit (by intro e; simp))

end Planar.Stack
end

-- Planar.MachineReadLeast
section
/-!
# Choosing the least passing gain in a initialSegment table

A genuine least gain, when supplied, survives every comparison and is
the only resulting passage. The input list may contain invalid trials
and several encodings of the winning passage.
-/

namespace Planar.Stack.Auxiliary
open Planar.Sweep Planar.Sweep.Table
open scoped Classical
variable {V K : Type} [DecidableEq V] [LinearOrder K]
    {M : Model V K} {L N T U : Finset V} {p q : List (Step V)} {B : Entries V}

noncomputable def passing (M : Model V K) (L N : Finset V) (B : Entries V) :=
  B.filter (fun l => decide (Movement.Success M (fun _ => True) L N l))

noncomputable def retained (M : Model V K) (L N : Finset V) (B : Entries V) :=
  survivors (fun u v => M.Better (Movement.read L u).2 (Movement.read L v).2)
    (passing M L N B)

noncomputable def choice (M : Model V K) (L N : Finset V) (B : Entries V) :=
  Movement.read L ((retained M L N B).headD [])

theorem mem_passing {l : Order V} :
    l ∈ passing M L N B ↔ l ∈ B ∧ (Movement.read L l).1 ⊆ N ∧
      M.Passage L (Movement.read L l).1 (Movement.read L l).2 ∧
      M.price (Movement.read L l).1 < M.price L := by
  simp [passing,Movement.Success,Model.Under]

theorem choice_valid (M : Model V K) (L N : Finset V) (B : Entries V) :
    M.Passage L (choice M L N B).1 (choice M L N B).2 := by
  unfold choice
  cases h : retained M L N B with
  | nil => exact .nil _
  | cons l s =>
    have hm : l ∈ retained M L N B := h.symm ▸ List.mem_cons_self
    exact (mem_passing.mp (mem_survivors.mp hm).1).2.2.1

theorem choice_eq (h : M.LeastGain L N T p) (hk : M.SeparateKeys L N)
    (hp : movements p ∈ B) : choice M L N B = (T,p) := by
  have he : Movement.read L (movements p) = (T,p) := Movement.read_moves h.passage
  have ht : movements p ∈ passing M L N B := by
    rw [mem_passing,he]
    exact ⟨hp,h.upper,h.passage,h.target⟩
  have hu : movements p ∈ retained M L N B := by
    apply mem_survivors.mpr
    refine ⟨ht,?_⟩
    intro l hl
    obtain ⟨_,hs,hq,hc⟩ := mem_passing.mp hl
    rw [he]
    exact h.best hs hc hq
  let l := (retained M L N B).headD []
  have hl : l ∈ retained M L N B := by
    unfold l
    cases t : retained M L N B with
    | nil => simp [t] at hu
    | cons => exact List.mem_cons_self
  obtain ⟨hm,hb⟩ := mem_survivors.mp hl
  obtain ⟨_,hs,hq,hc⟩ := mem_passing.mp hm
  have hno := hb _ ht
  rw [he] at hno
  have e : p = (Movement.read L l).2 :=
    (h.passage.compare hq hk h.upper hs).resolve_right (not_or.mpr ⟨hno,h.best hs hc hq⟩)
  have he' : M.Passage L T (Movement.read L l).2 := e ▸ h.passage
  exact Prod.ext (hq.endpoint he') e.symm

end Planar.Stack.Auxiliary
end

-- Planar.MachineReadChain
section
/-!
# Reading a chain of auxiliary departures

Each table read chooses the least passing gain, and stays in place if
there is none. At most one read per site is needed to pass the end of
any requested chain. Emitting the prefixes also permits stopping early.
-/

namespace Planar.Stack.Auxiliary
open Planar.Sweep Planar.Sweep.Table
open scoped Classical
variable {V K : Type} [DecidableEq V] [LinearOrder K]
    {M : Model V K} {L N T U : Finset V} {p q : List (Step V)} {B : Entries V}
    {f : Finset V → Entries V}

noncomputable def run (M : Model V K) (N : Finset V) (f : Finset V → Entries V) :
    ℕ → Finset V → Finset V × List (Step V)
  | 0, L => (L,[])
  | k+1, L =>
    let t := choice M L N (f L)
    let r := run M N f k t.1
    (r.1,t.2 ++ r.2)

theorem execute_snoc (M : Model V K) (L N : Finset V) (f : Finset V → Entries V) (k : ℕ) :
    run M N f (k+1) L =
      let r := run M N f k L
      let t := choice M r.1 N (f r.1)
      (t.1,r.2 ++ t.2) := by
  induction k generalizing L with
  | zero => simp [run]
  | succ k ih =>
    rw [run,ih]
    simp only [run,List.append_assoc]

theorem valid (M : Model V K) (L N : Finset V) (f : Finset V → Entries V) (k : ℕ) :
    M.Passage L (run M N f k L).1 (run M N f k L).2 := by
  induction k generalizing L with
  | zero => exact .nil _
  | succ k ih => exact (choice_valid M L N (f L)).append (ih _)

inductive Readable (M : Model V K) (N : Finset V) (f : Finset V → Entries V) :
    Finset V → Finset V → List (Step V) → Prop
  | nil (S : Finset V) : Readable M N f S S []
  | cons {S U T : Finset V} {p q : List (Step V)} :
      M.LeastGain S N U p → movements p ∈ f S → Readable M N f U T q →
      Readable M N f S T (p ++ q)

theorem Readable.passage (h : Readable M N f L T p) : M.Passage L T p := by
  induction h with
  | nil => exact .nil _
  | cons h _ _ ih => exact h.passage.append ih

theorem Readable.prefixOf (h : Readable M N f L T p)
    (hk : M.SeparateKeys L N) (k : ℕ) (hl : p.length ≤ k) :
    p <+: (run M N f k L).2 := by
  induction h generalizing k with
  | nil => exact List.nil_prefix
  | @cons S U T p q hg hm hq ih =>
    have hp : 0 < p.length := by
      cases h : p with
      | nil =>
        have ht := hg.passage
        rw [h] at ht
        cases ht
        exact (lt_irrefl _ hg.target).elim
      | cons => exact Nat.succ_pos _
    rw [List.length_append] at hl
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨r,hr⟩ := ih (hk.restrict hg.passage.subset (Finset.Subset.refl _)) k (by omega)
      refine ⟨r,?_⟩
      simp only [run,choice_eq hg hk hm,List.append_assoc,hr]

theorem Readable.prefix_full [Fintype V] (h : Readable M N f L T p)
    (hk : M.SeparateKeys L N) :
    p <+: (run M N f (Fintype.card V) L).2 :=
  h.prefixOf hk _ ((Nat.le_add_left _ _).trans
    (h.passage.length_le.trans (Finset.card_le_univ _)))

end Planar.Stack.Auxiliary
end

-- Planar.MachineReadCheck
section
/-!
# Comparing eligible auxiliary gains
-/

namespace Planar.Stack
open Planar.Sweep Planar.Sweep.Table
open scoped Classical

theorem Can.headOr {X : Type} {x : X → Word} {A : X → Type}
    {f : ∀ i, A i → Word} {l : ∀ i, List (A i)} {a : ∀ i, A i}
    (h : Can x (fun i => pack (f i) (l i))) (ha : Can x (fun i => f i (a i))) :
    Can x (fun i => f i ((l i).headD (a i))) := by
  have he : Can x (fun i => pack (f i) (l i ++ [a i])) :=
    (h.append (ha.pair (Can.const _ []))).congr (by intro i; simp [Pack.append])
  apply (he.firstD a (by simp)).congr
  intro i
  cases l i <;> rfl

variable {X Y K : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [LinearOrder K]
    {d : Domain x V} {M : ∀ i, Model (V i) K} {cap : X → K → Prop}
    {L N : ∀ i, Finset (V i)} {p : ∀ i, List (Step (V i))}
    {l : ∀ i, List (Finset (V i))} {B : ∀ i, List (List (Finset (V i)))}

structure LeastTest (d : Domain x V) (M : ∀ i, Model (V i) K) : Prop where
  sweep : SweepTest d M (fun _ _ => True)
  better : ∀ {Y : Type} {y : Y → Word} (arg : Y → X)
    (p q : ∀ j, List (Step (V (arg j)))),
    Can y (fun j => x (arg j)) → Can y (fun j => pack (d.stepCode (arg j)) (p j)) →
    Can y (fun j => pack (d.stepCode (arg j)) (q j)) →
    Decides y (fun j => (M (arg j)).Better (p j) (q j))

namespace LeastTest
variable (h : LeastTest d M)
include h

omit [∀ i, DecidableEq (V i)] in
theorem pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    LeastTest (d.pull arg hx) (fun j => M (arg j)) where
  sweep := h.sweep.pull arg hx
  better := by
    intro Z z f p q hy
    exact h.better (arg ∘ f) p q (hy.trans (hx.reindex f))

theorem compare (hl : Can x (fun i => d.subsetCode i (L i)))
    (B : ∀ i, Entries (V i)) :
    Decides (compareWord x d.orderCode B) (fun u =>
      (M u.arg).Better (Movement.read (L u.arg) u.left).2 (Movement.read (L u.arg) u.right).2) := by
  let a := fun u : Comparison B => u.arg
  have hc := Can.refl (compareWord x d.orderCode B)
  unfold compareWord at hc
  let b := d.pull a hc.fst
  have h₀ := hc.fst.trans (hl.reindex a)
  have hp := b.readMovements (L := fun u : Comparison B => L u.arg)
    (l := Comparison.left) h₀ hc.snd.fst
  have hq := b.readMovements (L := fun u : Comparison B => L u.arg)
    (l := Comparison.right) h₀ hc.snd.snd
  unfold Domain.traceCode prodCode at hp hq
  exact h.better a _ _ hc.fst hp.snd hq.snd

theorem choice (hl : Can x (fun i => d.subsetCode i (L i)))
    (hn : Can x (fun i => d.subsetCode i (N i)))
    (hb : Can x (fun i => d.prefixCode i (B i))) :
    Can x (fun i => d.traceCode i (Auxiliary.choice (M i) (L i) (N i) (B i))) := by
  let p := fun i => Auxiliary.passing (M i) (L i) (N i) (B i)
  unfold Domain.prefixCode at hb
  have hp : Can x (fun i => pack (d.orderCode i) (p i)) :=
    hb.filterList (fun i l => decide (Movement.Success (M i) (fun _ => True) (L i) (N i) l))
      (h.sweep.trial hl hn B).decide
  have hr := hp.prune (fun i u v =>
    (M i).Better (Movement.read (L i) u).2 (Movement.read (L i) v).2) (h.compare hl p)
  have ht := hr.headOr (a := fun _ => []) (Can.const _ [])
  exact d.readMovements hl ht

end LeastTest
end Planar.Stack
end

-- Planar.TreeLocalAccess
section
/-!
# Uniform key access and comparison of local offers

The comparison checks the largest differing step directly. This
requires only membership in two lists and comparison of their keys.
-/

namespace Planar.Stack
open Planar.Sweep Planar.Sweep.Local Planar.Demand

variable {X Y : Type} {x : X → Word} {y : Y → Word} {V K : X → Type}

theorem Can.initialSegments {l : ∀ i, List (V i)} {f : ∀ i, V i → Word}
    (h : Can x (fun i => pack (f i) (l i))) :
    Can x (fun i => pack (pack (f i)) (cuts (l i))) := by
  let r := fun i => List.range ((l i).length + 1)
  refine (h.listLength.plus 1).range.mapList (fun i => pack (f i)) (fun i n => (l i).take n) ?_
  exact (h.inEntry (fun _ => unary) r).takeList (Can.item x (fun _ => unary) r)
    (fun u => Nat.le_of_lt_succ (List.mem_range.mp u.mem))

theorem Can.windows {l : ∀ i, List (V i)} {f : ∀ i, V i → Word}
    (h : Can x (fun i => pack (f i) (l i))) :
    Can x (fun i => pack (pack (f i)) (Local.windows (l i))) := by
  let r := fun i => cuts (l i)
  let g := fun i => pack (f i)
  refine h.initialSegments.flatMapList g (fun _ t =>
    cuts t.reverse ++ (cuts t.reverse).map List.reverse) ?_
  have h₀ := Can.item x g r
  unfold g at h₀
  have hh := h₀.reverseList.initialSegments
  have hr := hh.mapList (fun u : Entry r => pack (f u.arg)) (fun _ => List.reverse)
    (Can.item _ _ _).reverseList
  exact hh.packAppend hr

structure OfferAccess (x : X → Word) {V K : X → Type}
    (M : ∀ i, K i → Model (V i) Signed) where
  sites : Domain x V
  cls : ∀ i, K i → Word
  inj : ∀ i, Function.Injective (cls i)
  price : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (k : ∀ j, K (arg j))
    (S T : ∀ j, Finset (V (arg j))),
    Can y (fun j => x (arg j)) → Can y (fun j => cls (arg j) (k j)) →
    Can y (fun j => sites.subsetCode (arg j) (S j)) →
    Can y (fun j => sites.subsetCode (arg j) (T j)) →
    Can y (fun j => signCode ((M (arg j) (k j)).step (S j) (T j)))

namespace OfferAccess
variable {M : ∀ i, K i → Model (V i) Signed} (a : OfferAccess x M)
    {k : ∀ i, K i} {p q : ∀ i, List (Step (V i))} {e : ∀ i, Step (V i)}

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    OfferAccess y (fun j => M (arg j)) where
  sites := a.sites.pull arg hx
  cls := fun j => a.cls (arg j)
  inj := fun j => a.inj (arg j)
  price := by
    intro Z z f k S T hy
    exact a.price (arg ∘ f) k S T (hy.trans (hx.reindex f))

noncomputable def code (i : X) := prodCode (a.cls i) (a.sites.orderCode i)

theorem codeInj (i : X) : Function.Injective (a.code i) :=
  prodCode_injective (a.inj i) (Pack.injective (a.sites.subsetCode_injective i))

theorem stepInj (i : X) : Function.Injective (a.sites.stepCode i) :=
  prodCode_injective (a.sites.subsetCode_injective i) (a.sites.subsetCode_injective i)

theorem key (hk : Can x (fun i => a.cls i (k i)))
    (he : Can x (fun i => a.sites.stepCode i (e i))) :
    Can x (fun i => signCode ((M i (k i)).key (e i))) := by
  unfold Domain.stepCode prodCode at he
  exact a.price id k (fun i => (e i).1) (fun i => (e i).2) (Can.refl _) hk he.fst he.snd

theorem betterAt (hk : Can x (fun i => a.cls i (k i)))
    (hp : Can x (fun i => pack (a.sites.stepCode i) (p i)))
    (hq : Can x (fun i => pack (a.sites.stepCode i) (q i)))
    (he : Can x (fun i => a.sites.stepCode i (e i))) :
    Decides x (fun i => e i ∉ p i ∧
      ∀ b ∈ p i, b ∉ q i → (M i (k i)).key b < (M i (k i)).key (e i)) := by
  let f := a.sites.stepCode
  have hn := (Decides.mem a.stepInj he hp).neg
  have hu := Can.item x f p
  have hb := Decides.mem (repr := fun u : Entry p => f u.arg) (a := Entry.val)
    (l := fun u => q u.arg) (fun u => a.stepInj u.arg) hu (hq.inEntry f p)
  let d := a.pull (fun u : Entry p => u.arg) (Can.outer x f p)
  have ht := d.key (k := fun u : Entry p => k u.arg) (e := Entry.val) (hk.inEntry f p) hu
  exact hn.and (Decides.forall_mem hp (fun i b =>
    b ∉ q i → (M i (k i)).key b < (M i (k i)).key (e i))
    (hb.neg.imp (ht.signLt ((a.key hk he).inEntry f p))))

theorem better (hk : Can x (fun i => a.cls i (k i)))
    (hp : Can x (fun i => pack (a.sites.stepCode i) (p i)))
    (hq : Can x (fun i => pack (a.sites.stepCode i) (q i))) :
    Decides x (fun i => (M i (k i)).Better (p i) (q i)) := by
  let f := a.sites.stepCode
  let d := a.pull (fun u : Entry q => u.arg) (Can.outer x f q)
  refine Decides.exists_mem hq (fun i e => e ∉ p i ∧
    ∀ b ∈ p i, b ∉ q i → (M i (k i)).key b < (M i (k i)).key e) ?_
  exact d.betterAt (k := fun u : Entry q => k u.arg)
    (p := fun u : Entry q => p u.arg) (q := fun u : Entry q => q u.arg) (e := Entry.val)
    (hk.inEntry f q) (hp.inEntry f q) (hq.inEntry f q) (Can.item x f q)

end OfferAccess
end Planar.Stack
end

-- Planar.MachineReadRun
section
/-!
# Polynomial iteration of the auxiliary reader
-/

namespace Planar.Stack
open Planar.Sweep Planar.Sweep.Table
variable {X Y K : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [LinearOrder K]
    {d : Domain x V} {M : ∀ i, Model (V i) K} {cap : X → K → Prop}
    {L N : ∀ i, Finset (V i)} {p : ∀ i, List (Step (V i))}
    {l : ∀ i, List (Finset (V i))} {B : ∀ i, List (List (Finset (V i)))}
    [∀ i, Fintype (V i)] {f : ∀ i, Finset (V i) → Entries (V i)}

namespace LeastTest
open Planar.Stack.Bound
variable (h : LeastTest d M)
include h

theorem run (hl : Can x (fun i => d.subsetCode i (L i)))
    (hn : Can x (fun i => d.subsetCode i (N i)))
    (hf : Uniform x d.subsetCode (fun i S => d.prefixCode i (f i S))) :
    Can x (fun i => d.traceCode i
      (Auxiliary.run (M i) (N i) (f i) (Fintype.card (V i)) (L i))) := by
  let k := fun i => Fintype.card (V i)
  let r := fun i t => Auxiliary.run (M i) (N i) (f i) t (L i)
  let s := fun i t => pair (x i) (d.traceCode i (r i t))
  have he : Can x (fun i => s i (k i)) := by
    refine Can.repeatN k s d.count ((Can.refl x).pair (hl.pair (Can.const _ []))) ?_ ?_
    · let a := fun u : Tick k => u.arg
      have ht := Can.refl (fun u : Tick k => s u.arg u.time)
      unfold s Domain.traceCode prodCode at ht
      let S := fun u : Tick k => (r u.arg u.time).1
      have hb := hf.call a S ht.fst ht.snd.fst
      let g := h.pull a ht.fst
      have hc := g.choice (L := S) (N := fun u : Tick k => N u.arg)
        (B := fun u : Tick k => f u.arg (S u)) ht.snd.fst (ht.fst.trans (hn.reindex a)) hb
      unfold Domain.traceCode prodCode at hc
      apply (ht.fst.pair (hc.fst.pair (ht.snd.snd.append hc.snd))).congr
      intro u
      simp only [s,Domain.traceCode,prodCode,r,Auxiliary.execute_snoc,Pack.append]
      rfl

    · obtain ⟨p,hp⟩ := d.listed.length
      obtain ⟨q,hq⟩ := d.stepsSpace
      refine ⟨2 * size + (2 * p + q + 1) + 1,?_⟩
      intro i t _
      have hr : (M i).Passage (L i) (r i t).1 (r i t).2 := Auxiliary.valid ..
      have hm := (Nat.le_add_left _ _).trans (hr.length_le.trans (Finset.card_le_univ _))
      have hs := (d.table_le i (· ∈ (r i t).1)).trans (hp i)
      simp only [s,Domain.traceCode,prodCode,length_pair,eval_size,eval_add,eval_num,eval_mul]
      exact Nat.succ_le_succ (Nat.add_le_add_left (Nat.succ_le_succ
        (Nat.add_le_add (Nat.mul_le_mul_left _ hs) (hq i _ hm))) _)
  unfold s at he
  exact he.snd

theorem stops (hl : Can x (fun i => d.subsetCode i (L i)))
    (hn : Can x (fun i => d.subsetCode i (N i)))
    (hf : Uniform x d.subsetCode (fun i S => d.prefixCode i (f i S))) :
    Can x (fun i => pack (pack (d.stepCode i))
      (Local.cuts (Auxiliary.run (M i) (N i) (f i) (Fintype.card (V i)) (L i)).2)) := by
  have ht := h.run hl hn hf
  unfold Domain.traceCode prodCode at ht
  exact ht.snd.initialSegments

end LeastTest

namespace Auxiliary
variable {U : ∀ i, Finset (V i)}

theorem stop_mem (i : X) (h : Readable (M i) (N i) (f i) (L i) (U i) (p i))
    (hk : (M i).SeparateKeys (L i) (N i)) :
    p i ∈ Local.cuts (run (M i) (N i) (f i) (Fintype.card (V i)) (L i)).2 :=
  Local.mem_cuts.mpr (h.prefix_full hk)

end Auxiliary
end Planar.Stack
end

-- Planar.MachineReadSigned
section
/-!
# Signed auxiliary records

Try every completed order on the enlarged interval. The machine retains
the least gain by signed list comparison, with no cap test. The uniform
family of trials is recomputed at the current start of each departure.
-/

namespace Planar.Stack.MarkedInput
open Planar.Demand Planar.Sweep Planar.Sweep.Table
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {es : ∀ i, Edges (V i)} {ds : ∀ i, Charges (V i)}
    {masks : ∀ i, Finset (V i) → Prop} {c q : X → ℤ}
    {L N A B D S T : ∀ i, Finset (V i)}
    {s : X → Bool} {l : ∀ i, List (V i)} (m : MarkedInput x es ds masks c)
    {B₀ : ∀ i, Entries (V i)} {C : ∀ i, Contacts (V i)}

theorem least (ha : Can x (fun i => m.sites.subsetCode i (A i)))
    (hl : Can x (fun i => pack (m.sites.code i) (l i))) (hs : Can x (fun i => [s i])) :
    LeastTest m.sites (fun i => chronology (es i) (ds i) (masks i) (c i) (A i) (l i) (s i)) := by
  let M := fun i => chronology (es i) (ds i) (masks i) (c i) (A i) (l i) (s i)
  let a : OfferAccess x (V := V) (K := fun _ => Unit) (fun i _ => M i) :=
    { sites := m.sites
      cls := fun _ _ => []
      inj := fun _ _ _ _ => Subsingleton.elim _ _
      price := by
        intro Y y arg k S T hx _ hu hv
        exact (m.pull arg hx).signed (S := S) (T := T)
          (hx.trans (hl.reindex arg)) (hx.trans (hs.reindex arg)) hu hv (fun j => A (arg j)) }
  have h := m.signedCheck ha (β := fun _ => 0) (Can.const _ _) hl hs
  refine ⟨⟨h.permit,?_,h.cheaper⟩,?_⟩
  · intro Y y arg S T _ _ _
    exact Decides.const _ True
  · intro Y y arg p q hx hp hq
    exact (a.pull arg hx).better (k := fun _ => ()) (p := p) (q := q) (Can.const _ []) hp hq

theorem stoppingPoints (ha : Can x (fun i => m.sites.subsetCode i (A i)))
    (hl : Can x (fun i => pack (m.sites.code i) (l i))) (hs : Can x (fun i => [s i]))
    (hu : Can x (fun i => m.sites.subsetCode i (L i)))
    (hn : Can x (fun i => m.sites.subsetCode i (N i)))
    (hb : Can x (fun i => m.sites.prefixCode i (B₀ i)))
    (hc : Can x (fun i => pack (m.sites.contactCode i) (C i))) :
    Can x (fun i => pack (pack (m.sites.stepCode i))
      (Local.cuts (Auxiliary.run
        (chronology (es i) (ds i) (masks i) (c i) (A i) (l i) (s i)) (N i)
        (fun S => readings (es i) S (N i) (B₀ i) (C i) (m.sites.rows i))
        (Fintype.card (V i)) (L i)).2)) := by
  apply (m.least ha hl hs).stops (f := fun i S =>
    readings (es i) S (N i) (B₀ i) (C i) (m.sites.rows i)) hu hn
  apply Uniform.of_call
  intro Y y arg D hx hd
  exact (m.sites.pull arg hx).readings (es := fun j => es (arg j))
    (L := D) (N := fun j => N (arg j)) (B := fun j => B₀ (arg j)) (C := fun j => C (arg j))
    (hx.trans (m.edges.reindex arg)) hd (hx.trans (hn.reindex arg))
      (hx.trans (hb.reindex arg)) (hx.trans (hc.reindex arg))

end Planar.Stack.MarkedInput
end

-- Planar.MachineReadDemand
section
/-!
# Reading a true signed departure

The signed optimum guarantees that the last movement is connected.
Only the existence of its contact with the remaining sites is required
from the contact enumeration.
-/

namespace Planar.Sweep.Table
open Planar.Demand Finset
variable {V K : Type} [DecidableEq V] [Fintype V] [LinearOrder K]
    {es : Edges V} {ds : Charges V} {l : List V} {s : Bool}
    {L N T : Finset V} {q : List (Step V)} {C : Contacts V}
    {p : Finset V → Prop}

theorem last_contact (h : (make ds es p l s).LeastGain L N T q)
    (hp : ∀ ⦃B D⦄, B ⊆ D → p D → p B) (hl : ∀ a, a ∈ l)
    (hd : ∀ d ∈ ds, Spans es d.1)
    (hc : ∀ r X, q = r ++ [(X,T)] → pairs es (T \ X) Tᶜ ∈ C) :
    LastContact (make ds es p l s) es L N C q := by
  induction q using List.reverseRecOn with
  | nil =>
    have ha := h.passage
    cases ha
    exact (lt_irrefl _ h.target).elim
  | append_singleton r e _ =>
    obtain ⟨X,hx,he⟩ := h.passage.split
    have hh := signed_group_spans h.fixedEnds (List.mem_append_right r (List.mem_singleton_self e))
      hp hl hd
    cases he with
    | cons hX _ he =>
      cases he
      exact ⟨r,X,T,rfl,hx,hX,h.upper,hh,hc r X rfl⟩

end Planar.Sweep.Table
end

-- Planar.SweepReadPilot
section
/-!
# The required prefixes on the chosen sides

Each initialSegment is recovered under any exit markings satisfying the
independence condition. In the full case this includes the opposite
departure that first crosses the chosen threshold.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

variable {T Y V R : Finset α} {θ : Refined}

abbrev Recovered (es : Edges α) (ds : Charges α) (perm : Finset α → Prop)
    (P : Finset α) (l : List α) (t : Bool) (U O X : Finset α) (e : Step α)
    (S : Finset α) (p : List (Step α)) :=
  ∀ Z, Z ⊆ O → Independent es ds U (child O U) (O \ Z) →
    Table.Recovery (make ds es perm l t) (auxTest (refined ds es perm) U O e)
      (child O U) (child O X) (Pᶜ \ Z) (child O U) S p

namespace ReadPair

variable (h : ReadPair es ds perm P l s L N U T X Y e β D θ)
include h

theorem full_recovery (hp : FullRead es ds perm l s U T X Y e θ S W p q) :
    Recovered es ds perm P l (!s) U T X e S p ∧
      Recovered es ds perm P l s T U Y (revStep e) W q := by
  obtain ⟨_,hr⟩ := hp.first
  exact ⟨fun _ => h.left.terminal hr h.base h.right.shore h.peak hp.covered,
    fun _ => h.right.preserve hp.opposite h.base.reverse h.left.shore h.reverse.peak
      (fun a ha => hp.covered.trans (hp.before a ha))⟩

theorem held_recovery (h₀ : ReadSide es ds perm P l s L N U O X e)
    (ht : T ⊆ O) (hp : HeldRead es ds perm l s U O T X e θ S p) :
    Recovered es ds perm P l (!s) U O X e S p := by
  obtain ⟨_,hr⟩ := hp.first
  exact fun _ => h₀.terminal hr h.base (h.right.shore.trans ht) h.peak hp.covered

end ReadPair

end Planar.Sweep
end
