import Hobbs.R2.VerifiedMiddle
import Hobbs.R2.VerifiedRim
import Hobbs.Middle

set_option Elab.async false

-- Hobbs.R2.DStagger
section FileDStagger
/-! Two-colouring detours over a longest path. The positions are weighted
prefix lengths. A staggered pair of detours can be used in succession
by reversing the intervening part of the path. -/

namespace Hobbs.Line
open scoped Classical
universe u
variable {ι : Type u} {p L : ℕ}

structure Detour where
  a : ℕ
  b : ℕ
  len : ℕ

namespace Detour
variable {A B C D : Detour}

def before (A B : Detour) : Prop :=
  A.a < B.a ∧ B.a < A.b ∧ A.b < B.b

def inside (A B : Detour) : Prop :=
  A.a < B.a ∧ B.b < A.b

def cost (A : Detour) := (A.b - A.a) + A.len

structure Valid (p L : ℕ) (A : Detour) : Prop where
  start : A.a < A.b
  stop : A.b ≤ L
  short : A.len ≤ A.b - A.a
  high : p < A.cost
  gap : A.cost ≤ 2*p → 3*A.cost < 4*p

structure Cross (p : ℕ) (A B : Detour) : Prop where
  walk : A.len + B.len ≤ (B.a - A.a) + (B.b - A.b)
  cycle : p < A.len + B.len + (B.a - A.a) + (B.b - A.b)

/-- The four triangles in the subdivision of K4 are the two end
detours and the first and last staggered pairs. The three Hamilton
cycles below each avoid the forbidden interval. The three route bounds
refer to the paths using all three detours, the last two, and the
first two, respectively. -/
structure Trio (p : ℕ) (A B C : Detour) : Prop where
  gap₁ : let q := A.len+C.len+(C.a-A.a)+(C.b-A.b)
         q ≤ 2*p → 3*q < 4*p
  high₂ : p < A.len+B.len+C.len+(B.a-A.a)+(A.b-C.a)+(C.b-B.b)
  gap₂ : let q := A.len+B.len+C.len+(B.a-A.a)+(A.b-C.a)+(C.b-B.b)
         q ≤ 2*p → 3*q < 4*p
  all : A.len+B.len+C.len+(C.a-B.a)+(B.b-A.b) ≤ C.b-A.a
  tail : (B.a-A.a)+B.len+(B.b-C.a)+C.len ≤ C.b-A.a
  head : A.len+(A.b-B.a)+B.len+(C.b-B.b) ≤ C.b-A.a


end Detour

open Detour
variable {I : ι → Detour}

structure Data (p L : ℕ) (I : ι → Detour) : Prop where
  cap : 3*L < 4*p
  separate : ∀ i j, (I i).a = (I j).a → i = j
  ends : ∀ i j, (I i).b = (I j).b → i = j
  good : ∀ i, Valid p L (I i)
  cross : ∀ i j, before (I i) (I j) → Cross p (I i) (I j)
  nest : ∀ i j, inside (I i) (I j) →
    p < (I i).len+(I j).len+((I j).a-(I i).a)+((I i).b-(I j).b)
  trio : ∀ i j k, before (I i) (I j) → before (I j) (I k) →
    before (I i) (I k) → Trio p (I i) (I j) (I k)

end Hobbs.Line
end FileDStagger

-- Hobbs.R2.JBase
section FileJBase
/-! Detours through components obtained by deleting the edges of a path.
The coordinates on the path are cumulative weights. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {P : G.Walk x y} {w : V → V → ℕ}

def spare (P : G.Walk x y) := G.deleteEdges {e | e ∈ P.edges}
abbrev Index (P : G.Walk x y) := Fin (P.length + 1)
def coord (P : G.Walk x y) (w : V → V → ℕ) (i : Index P) := route w (P.take i.val)

structure Choice (P : G.Walk x y) where
  a : Index P
  b : Index P
  lt : a < b
  walk : (spare P).Walk (P.getVert a.val) (P.getVert b.val)
  simple : walk.IsPath

def Choice.owner (A : Choice P) := (spare P).connectedComponentMk (P.getVert A.a.val)
def Choice.item (A : Choice P) (w : V → V → ℕ) : Detour :=
  ⟨coord P w A.a,coord P w A.b,route w A.walk⟩

theorem spare_le (P : G.Walk x y) : spare P ≤ G := fun _ _ e => e.1

theorem spare_step {i : ℕ} (hi : i < P.length) :
    ¬ (spare P).Adj (P.getVert i) (P.getVert (i+1)) := by
  intro e
  have mem : s(P.getVert i,P.getVert (i+1)) ∈ (spare P).edgeSet := e
  rw [spare,edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_ofPred_eq] at mem
  exact mem.2 ((P.mk_mem_edges_iff_exists).mpr ⟨i,hi,rfl⟩)

theorem injective (path : P.IsPath) :
    Function.Injective (fun i : Index P => P.getVert i.val) :=
  fun _ _ eq => Fin.ext (path.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
    (by simp only [Set.mem_ofPred_eq]; omega) eq)

theorem coord_start (P : G.Walk x y) (w : V → V → ℕ) : coord P w 0 = 0 := by
  simp [coord,route_darts]

theorem coord_end (P : G.Walk x y) (w : V → V → ℕ) :
    coord P w (Fin.last _) = route w P := by
  unfold coord
  rw [Fin.val_last,Walk.take_of_length_le le_rfl,route_copy]

theorem segment_cost (i j : Index P) (h : i ≤ j) (w : V → V → ℕ) :
    coord P w i + route w ((P.drop i.val).take (j.val-i.val)) = coord P w j := by
  have t := P.take_add_eq i.val (j.val-i.val)
  have u := congrArg (fun Q => route w Q) t
  rw [route_copy,route_append] at u
  have endpoint (r : ℕ) (e : r = j.val) : route w (P.take r) = coord P w j := by
    subst r
    rfl
  exact u.symm.trans (endpoint _ (Nat.add_sub_of_le h))

theorem segment_length (i j : Index P) :
    ((P.drop i.val).take (j.val-i.val)).length = j.val-i.val := by
  rw [Walk.take_length,Walk.drop_length]
  exact min_eq_left (by omega)

theorem coord_strict (P : G.Walk x y) (hw : Weights w) : StrictMono (coord P w) := by
  intro i j lt
  have lo := (route_bounds hw ((P.drop i.val).take (j.val-i.val))).1
  rw [segment_length] at lo
  rw [← segment_cost i j lt.le w]
  exact Nat.lt_add_of_pos_right ((Nat.sub_pos_of_lt (show i.val < j.val from lt)).trans_le lo)

theorem coord_le (i : Index P) (hw : Weights w) : coord P w i ≤ route w P := by
  rw [← coord_end P w]
  exact (coord_strict P hw).monotone (Fin.le_last i)

theorem Choice.end_owner (A : Choice P) :
    (spare P).connectedComponentMk (P.getVert A.b.val) = A.owner :=
  ConnectedComponent.sound A.walk.reachable.symm

end Hobbs.Line
end FileJBase

-- Hobbs.R2.KBase
section FileKBase
/-! A terminal set for path deletion. A component may consist of one
terminal vertex. Each nontrivial component still contains a terminal
after any single edge deletion. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y z : V} {w : V → V → ℕ}
variable {p : ℕ}

structure Rules (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (T : Set V) (w : V → V → ℕ) (p : ℕ) : Prop where
  sub : ∀ v, G.degree v ≤ 3
  leaf : ∀ v ∈ T, G.degree v ≤ 1
  secure : ∀ (v : V) (e : Sym2 V), ∃ t ∈ T, (G.deleteEdges {e}).Reachable v t
  bound : ∀ ⦃a b⦄, a ∈ T → b ∈ T → ∀ (Q : G.Walk a b), Q.IsPath → 3 * route w Q < 4*p
  triple : ∀ ⦃a b c⦄, a ∈ T → b ∈ T → c ∈ T → a ≠ b → b ≠ c → c ≠ a →
    ∀ (Q : G.Walk a b) (R : G.Walk b c) (S : G.Walk c a), Q.IsPath → R.IsPath → S.IsPath →
    3 * (route w Q + route w R + route w S) < 8*p
  hw : Weights w
  hg : High G w p
  first : ∀ ⦃n⦄ (Y : Ring G n), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p

def Long (T : Set V) (w : V → V → ℕ) (P : G.Walk x y) : Prop :=
  ∀ ⦃a b⦄, a ∈ T → b ∈ T → ∀ (Q : G.Walk a b), Q.IsPath → route w Q ≤ route w P

theorem incident_of_ne (P : G.Walk x y) (ne : x ≠ y) :
    ∃ b, G.Adj x b ∧ s(x,b) ∈ P.edges := by
  cases P with
  | nil => exact (ne rfl).elim
  | @cons _ b _ e Q => exact ⟨b,e,by simp⟩

namespace Rules
variable [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
include h

theorem incident_unique (hx : x ∈ T) (e : G.Adj x y) (f : G.Adj x z) : y = z :=
  Finset.card_le_one.mp (h.leaf x hx) _ ((mem_neighborFinset ..).mpr e)
    _ ((mem_neighborFinset ..).mpr f)

theorem isolate_start (P : G.Walk x y) (hx : x ∈ T) (ne : x ≠ y) (v : V) :
    ¬(spare P).Adj x v := by
  intro e
  obtain ⟨a,f,m⟩ := incident_of_ne P ne
  have eq := h.incident_unique hx e.1 f
  exact (deleteEdges_adj.mp e).2 (eq.symm ▸ m)

theorem isolate_end (P : G.Walk x y) (hy : y ∈ T) (ne : x ≠ y) (v : V) :
    ¬(spare P).Adj y v := by
  intro e
  obtain ⟨a,f,m⟩ := incident_of_ne P.reverse ne.symm
  rw [Walk.edges_reverse,List.mem_reverse] at m
  have eq := h.incident_unique hy e.1 f
  exact (deleteEdges_adj.mp e).2 (eq.symm ▸ m)

theorem terminals (e : ∃ a b, G.Adj a b) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ G.Reachable a b := by
  obtain ⟨a,b,ab⟩ := e
  obtain ⟨x,hx,r⟩ := h.secure a s(a,b)
  have near : ∃ v, G.Adj x v := by
    by_cases eq : x = a
    · exact ⟨b,eq.symm ▸ ab⟩
    obtain ⟨Q⟩ := r.symm.mono (G.deleteEdges_le _)
    obtain ⟨v,g,_⟩ := incident_of_ne Q eq
    exact ⟨v,g⟩
  obtain ⟨v,g⟩ := near
  obtain ⟨y,hy,u⟩ := h.secure v s(x,v)
  refine ⟨x,hx,y,hy,?_,g.reachable.trans (u.mono (G.deleteEdges_le _))⟩
  rintro rfl
  obtain ⟨Q⟩ := u.symm
  obtain ⟨a,xa,_⟩ := incident_of_ne Q g.ne
  have eq := h.incident_unique hx xa.1 g
  subst a
  exact (deleteEdges_adj.mp xa).2 rfl

theorem longest (e : ∃ a b, G.Adj a b) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ∃ P : G.Walk x y, P.IsPath ∧ Long T w P := by
  obtain ⟨a,ha,b,hb,ne,r⟩ := h.terminals e
  obtain ⟨Q,q⟩ := r.exists_isPath
  let pred := fun d => ∃ x ∈ T, ∃ y ∈ T, ∃ P : G.Walk x y, P.IsPath ∧ route w P = d
  have pos : 0 < route w Q := by
    have len : 0 < Q.length := by
      by_contra! bad
      exact ne (by simpa using Q.getVert_of_length_le bad)
    exact len.trans_le (route_bounds h.hw Q).1
  have low : pred (route w Q) := ⟨a,ha,b,hb,Q,q,rfl⟩
  have le : route w Q ≤ 4*p := by have := h.bound ha hb Q q; omega
  obtain ⟨x,hx,y,hy,P,path,big⟩ := Nat.findGreatest_spec (P:=pred) le low
  have gt : 0 < route w P := by
    rw [big]
    exact pos.trans_le (Nat.le_findGreatest le low)
  refine ⟨x,hx,y,hy,?_,P,path,?_⟩
  · rintro rfl
    have len := path.getVert_injOn (show 0 ≤ P.length by omega)
      (show P.length ≤ P.length by omega) (by simp)
    have := (route_bounds h.hw P).2
    omega
  · intro i j hi hj R hR
    rw [big]
    exact Nat.le_findGreatest (by have := h.bound hi hj R hR; omega) ⟨i,hi,j,hj,R,hR,rfl⟩

end Rules
end Hobbs.Line
end FileKBase

-- Hobbs.R2.KSecure
section FileKSecure
/-! Cutting a walk at the first removed edge preserves access to
the enlarged terminal set after an arbitrary edge deletion. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y z : V} {w : V → V → ℕ}
variable {p : ℕ}

variable {J : SimpleGraph V} {U : Set V}

theorem truncate (safe : ∀ ⦃a b⦄, G.Adj a b → ¬ J.Adj a b → a ∈ U)
    {e : Sym2 V} (P : (G.deleteEdges {e}).Walk x y) (hy : y ∈ U) :
    ∃ z ∈ U, (J.deleteEdges {e}).Reachable x z := by
  induction P with
  | nil => exact ⟨_,hy,.refl _⟩
  | @cons a b c f Q ih =>
    obtain ⟨edge,avoid⟩ := deleteEdges_adj.mp f
    by_cases adj : J.Adj a b
    · have step : (J.deleteEdges {e}).Adj a b := deleteEdges_adj.mpr ⟨adj,avoid⟩
      obtain ⟨z,hz,r⟩ := ih hy
      exact ⟨z,hz,step.reachable.trans r⟩
    · exact ⟨_,safe edge adj,.refl _⟩

theorem secure_restrict (secure : ∀ (v : V) (e : Sym2 V), ∃ t ∈ T, (G.deleteEdges {e}).Reachable v t)
    (sub : T ⊆ U) (safe : ∀ ⦃a b⦄, G.Adj a b → ¬ J.Adj a b → a ∈ U)
    (v : V) (e : Sym2 V) : ∃ t ∈ U, (J.deleteEdges {e}).Reachable v t := by
  obtain ⟨a,ha,⟨P⟩⟩ := secure v e
  exact truncate safe P (sub ha)

namespace Rules
variable [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
include h

theorem child_secure (P : G.Walk x y) (v : V) (e : Sym2 V) :
    ∃ t ∈ T ∪ {a | a ∈ P.support}, ((spare P).deleteEdges {e}).Reachable v t := by
  refine secure_restrict h.secure Set.subset_union_left ?_ v e
  intro a b adj stop
  have mem : s(a,b) ∈ P.edges := by
    by_contra no
    exact stop (deleteEdges_adj.mpr ⟨adj,no⟩)
  exact Or.inr (P.fst_mem_support_of_mem_edges mem)

end Rules
end Hobbs.Line
end FileKSecure

-- Hobbs.R2.URoot
section FileURoot
/-! The graph obtained by deleting the rim edges has access to the
rim even after any further single edge deletion. Its terminal paths
inherit the two- and three-terminal bounds from the longest rim. -/
open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n k p : ℕ} {C : Ring G n} {t : C.off.ConnectedComponent}

theorem not_cut {m} (Y : Ring G m) (i : Fin m) :
    ¬ G.IsBridge s(Y.v i,Y.v (nxt i)) := by
  let E := s(Y.v i,Y.v (nxt i))
  let J := G.deleteEdges {E}
  have visit (j) : J.Reachable (Y.v (nxt i)) (Y.v j) := by
    apply cyclic_induction (fun a => J.Reachable (Y.v (nxt i)) (Y.v a)) (i := nxt i) .rfl
    intro a h
    by_cases eq : a = i
    · subst a
      exact .rfl
    refine h.trans (Adj.reachable (deleteEdges_adj.mpr ⟨Y.adj a,?_⟩))
    rw [Set.mem_singleton_iff,show E = s(Y.v i,Y.v (nxt i)) from rfl,Sym2.eq_iff]
    rintro (⟨u,_⟩|⟨u,v⟩)
    · exact eq (Y.inj u)
    · have ua := Y.inj u
      have ub := Y.inj v
      have q := congrArg prv ub
      rw [prv_nxt] at q
      exact prv_ne_nxt Y.three i (q.symm.trans ua)
  exact fun b => isBridge_iff.mp b (visit i).symm

namespace RimRules
variable [Fintype V] [DecidableRel G.Adj] (H : C.RimRules w p)
include H

theorem resilient (e : Sym2 V) : (G.deleteEdges {e}).Connected := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    apply H.con.connected_delete_edge_of_not_isBridge
    intro cut
    have adj := cut.reachable_iff_adj.mp (H.con.preconnected a b)
    obtain ⟨_,Y,i,_,q⟩ := H.cover adj
    rcases q with ⟨u,v⟩|⟨u,v⟩
    · exact Y.not_cut i (by rw [u,v]; exact cut)
    · exact Y.not_cut i (by rw [u,v,Sym2.eq_swap]; exact cut)

theorem line_rules : Line.Rules C.off C.vertices w p := by
  refine ⟨?_,?_,?_,?_,?_,H.hw,?_,?_⟩
  · intro x
    refine le_trans ?_ (H.sub x)
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro y e
    exact (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp e).1
  · rintro _ ⟨i,rfl⟩
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_one.mpr (fun _ ha _ hb =>
      off_unique H.sub ((mem_neighborFinset ..).mp ha) ((mem_neighborFinset ..).mp hb))
  · intro x e
    let i : Fin n := ⟨0,by have := C.three; omega⟩
    obtain ⟨P⟩ := (H.resilient e).preconnected x (C.v i)
    exact Line.truncate (fun _ _ h q => Classical.byContradiction (fun a => q (off_of_external h a))) P (C.vertex i)
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ P hp
    have cap := H.cap
    by_cases ne : a = b
    · subst b
      have len := hp.getVert_injOn (show 0 ≤ P.length by omega)
        (show P.length ≤ P.length by omega) (by simp)
      have := (route_bounds H.hw P).2
      omega
    have := (H.long.off_bounds H.sub H.hw H.hg ne P hp le_rfl).2.2
    omega
  · rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ab bc ca P Q R hp hq hr
    have u := (H.long.off_bounds H.sub H.hw H.hg (fun e => ab (congrArg C.v e)) P hp le_rfl).2.1
    have v := (H.long.off_bounds H.sub H.hw H.hg (fun e => bc (congrArg C.v e)) Q hq le_rfl).2.1
    have t := (H.long.off_bounds H.sub H.hw H.hg (fun e => ca (congrArg C.v e)) R hr le_rfl).2.1
    have cap := H.cap
    rcases le_total (gap a b) (gap a c) with e|e
    · have := C.arc_concat w e
      have := C.arc_add w (show c ≠ a from fun q => ca (congrArg C.v q))
      omega
    · have := C.arc_concat w e
      have := C.arc_add w (show a ≠ b from fun q => ab (congrArg C.v q))
      omega
  · intro m Y
    exact H.hg (show Ring G m from ⟨Y.three,Y.v,Y.inj,fun i => C.off_le (Y.adj i)⟩)
  · intro m Y
    exact H.first (show Ring G m from ⟨Y.three,Y.v,Y.inj,fun i => C.off_le (Y.adj i)⟩)
end RimRules
end
end Hobbs.Ring
end FileURoot

-- Hobbs.R2.DContacts
section FileDContacts
/-! The attachment indices of one connected component of the graph
obtained by deleting path edges. Isolated vertices are included. -/

open SimpleGraph
namespace Hobbs.Line
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {P : G.Walk x y}

def contacts (P : G.Walk x y) (t : (spare P).ConnectedComponent) : Finset (Index P) :=
  Finset.univ.filter (fun i => P.getVert i.val ∈ t.supp)

theorem mem_contacts {t : (spare P).ConnectedComponent} {i : Index P} :
    i ∈ contacts P t ↔ P.getVert i.val ∈ t.supp := by
  rw [contacts,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

theorem unique_contact {s t : (spare P).ConnectedComponent} {i : Index P}
    (a : i ∈ contacts P s) (b : i ∈ contacts P t) : s = t :=
  ((s.mem_supp_iff _).mp (mem_contacts.mp a)).symm.trans
    ((t.mem_supp_iff _).mp (mem_contacts.mp b))

theorem contacts_nonempty (con : G.Connected) (P : G.Walk x y)
    (t : (spare P).ConnectedComponent) : (contacts P t).Nonempty := by
  obtain ⟨z,hz⟩ := t.nonempty_supp
  have vertex (a) (ha : a ∈ t.supp) (h : a ∈ P.support) : (contacts P t).Nonempty := by
    obtain ⟨i,eq,le⟩ := Walk.mem_support_iff_exists_getVert.mp h
    exact ⟨⟨i,by omega⟩,mem_contacts.mpr (by change P.getVert i ∈ t.supp; rwa [eq])⟩
  obtain ⟨W⟩ := con.preconnected z x
  clear con
  suffices step : ∀ {a b}, G.Walk a b → a ∈ t.supp → b ∈ P.support →
      (contacts P t).Nonempty from step W hz P.start_mem_support
  intro a b Q
  induction Q with
  | nil => exact vertex _
  | @cons a b c edge Q ih =>
    intro ha hc
    by_cases h : s(a,b) ∈ P.edges
    · exact vertex a ha (P.fst_mem_support_of_mem_edges h)
    have e : (spare P).Adj a b := deleteEdges_adj.mpr ⟨edge,h⟩
    exact ih (t.mem_supp_of_adj_mem_supp ha e) hc

def extraSet (T : Set V) (P : G.Walk x y) (t : (spare P).ConnectedComponent) : Set t.supp :=
  {z | z.val ∈ T ∧ z.val ∉ P.support}

def mark (T : Set V) (P : G.Walk x y) (t : (spare P).ConnectedComponent) : Prop :=
  (extraSet T P t).Nonempty

end
end Hobbs.Line
end FileDContacts

-- Hobbs.R2.DStaggerPairs
section FileDStaggerPairs
namespace Hobbs.Line.Detour
variable {p L : ℕ} {A B C : Detour}

theorem Valid.eq_cost (h : Valid p L A) : A.cost + A.a = A.b + A.len := by
  unfold cost
  have := h.start
  omega

theorem Valid.short_end (h : Valid p L A) : A.len + A.a ≤ A.b := by
  have := h.short
  have := h.start
  omega

theorem Valid.wide (h : Valid p L A) : p < 2*(A.b-A.a) := by
  have := h.high
  have := h.short_end
  have := h.eq_cost
  omega

theorem Cross.linear (h : before A B) (s : Cross p A B) :
    A.len+B.len+A.a+A.b ≤ B.a+B.b := by
  have := s.walk
  unfold before at h
  omega

theorem Cross.wide (h : before A B) (u : Valid p L A) (v : Valid p L B)
    (s : Cross p A B) : p < B.b-A.a := by
  have := u.high
  have := v.high
  have := u.eq_cost
  have := v.eq_cost
  have := s.linear h
  omega

theorem Cross.short (h : before A B) (u : Valid p L A) (v : Valid p L B)
    (s : Cross p A B) (cap : 3*L < 4*p) :
    3*A.cost < 4*p ∧ 3*B.cost < 4*p := by
  have := u.high
  have := v.high
  have := u.short_end
  have := v.short_end
  have := u.eq_cost
  have := v.eq_cost
  have := v.stop
  have := s.linear h
  exact ⟨u.gap (by omega),v.gap (by omega)⟩

theorem Cross.middle (h : before A B) (k : before B C)
    (u : Valid p L A) (v : Valid p L B) (w : Valid p L C)
    (s : Cross p A B) (t : Cross p B C) (cap : 3*L < 4*p) :
    p < 3*(B.b-B.a-B.len) := by
  have v₁ : B.len + p < L := by
    have := u.high
    have := w.high
    have := u.eq_cost
    have := w.eq_cost
    have := s.linear h
    have := t.linear k
    have := w.stop
    omega
  have := v.high
  have := v.eq_cost
  omega

end Hobbs.Line.Detour
end FileDStaggerPairs

-- Hobbs.R2.JTrack
section FileJTrack
/-! Composing pieces of a path while tracking their locations on and
off the spine. A spine vertex is known by its index. Other vertices
are identified only up to their component after edge deletion. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {P : G.Walk x y} {w : V → V → ℕ}

def Mark (P : G.Walk x y) (S : Index P → Prop) (T : (spare P).ConnectedComponent → Prop)
    (v : V) : Prop :=
  (∀ i : Index P, P.getVert i.val = v → S i) ∧
  ((∀ i : Index P, P.getVert i.val ≠ v) → T ((spare P).connectedComponentMk v))

def Track (P : G.Walk x y) (w : V → V → ℕ) (i j : Index P) (d n : ℕ)
    (S : Index P → Prop) (T : (spare P).ConnectedComponent → Prop) : Prop :=
  ∃ Q : G.Walk (P.getVert i.val) (P.getVert j.val),
    Q.IsPath ∧ route w Q = d ∧ Q.length = n ∧ ∀ v ∈ Q.support, Mark P S T v

variable {i j k : Index P} {d e n m : ℕ}
variable {S S' U : Index P → Prop} {T T' : (spare P).ConnectedComponent → Prop}

theorem Mark.meet {v : V} (a : Mark P S T v) (b : Mark P S' T' v)
    (indices : ∀ l, S l → S' l → U l) (apart : ∀ t, T t → T' t → False) :
    ∃ l : Index P, U l ∧ P.getVert l.val = v := by
  by_cases hit : ∃ i : Index P, P.getVert i.val = v
  · obtain ⟨i,hi⟩ := hit
    exact ⟨i,indices _ (a.1 _ hi) (b.1 _ hi),hi⟩
  have miss := not_exists.mp hit
  exact (apart _ (a.2 miss) (b.2 miss)).elim

namespace Track

theorem reverse (A : Track P w i j d n S T) (hw : Weights w) : Track P w j i d n S T := by
  obtain ⟨Q,hQ,c,l,m⟩ := A
  exact ⟨Q.reverse,hQ.reverse,(route_reverse hw _).trans c,(Walk.length_reverse Q).trans l,
    by simpa using m⟩

theorem append (A : Track P w i j d n S T) (B : Track P w j k e m S' T')
    (cross : ∀ l, S l → S' l → l = j) (apart : ∀ t, T t → T' t → False) :
    Track P w i k (d+e) (n+m) (fun l => S l ∨ S' l) (fun t => T t ∨ T' t) := by
  obtain ⟨Q,hQ,cq,lq,mq⟩ := A
  obtain ⟨R,hR,cr,lr,mr⟩ := B
  refine ⟨Q.append R,?_,by rw [route_append,cq,cr],by rw [Walk.length_append,lq,lr],?_⟩
  · apply Walk.IsPath.mk'
    rw [Walk.support_append_eq_support_dropLast_append,List.nodup_append']
    have nd := hQ.support_nodup
    rw [← Q.dropLast_support_concat,List.nodup_append'] at nd
    refine ⟨nd.1,hR.support_nodup,?_⟩
    intro v hv gv
    obtain ⟨mem,ne⟩ := drop_mem hQ hv
    obtain ⟨l,hl,eq⟩ := (mq _ mem).meet (U := fun l => l = j) (mr _ gv) cross apart
    subst l
    exact ne eq.symm
  · intro v mv
    rcases (Walk.mem_support_append_iff ..).mp mv with hv|hv
    · exact ⟨fun l f => .inl ((mq _ hv).1 l f),fun off => .inl ((mq _ hv).2 off)⟩
    · exact ⟨fun l f => .inr ((mr _ hv).1 l f),fun off => .inr ((mr _ hv).2 off)⟩

end Track

theorem tail_mem {a b v : V} {Q : G.Walk a b} (path : Q.IsPath) (hv : v ∈ Q.support.tail) :
    v ∈ Q.support ∧ v ≠ a := by
  have nd := path.support_nodup
  have st : Q.support = a :: Q.support.tail := by cases Q <;> rfl
  rw [st,List.nodup_cons] at nd
  exact ⟨by rw [st]; exact List.mem_cons_of_mem _ hv,fun e => nd.1 (e ▸ hv)⟩

theorem Track.cycle (A : Track P w i j d n S T) (B : Track P w j i e m S' T')
    (cross : ∀ l, S l → S' l → l = i ∨ l = j) (apart : ∀ t, T t → T' t → False)
    (long : 1 < n ∨ 1 < m) :
    ∃ r, ∃ Y : Ring G r, Y.mass w = d+e := by
  obtain ⟨Q,hQ,cq,lq,mq⟩ := A
  obtain ⟨R,hR,cr,lr,mr⟩ := B
  have dis : Q.support.tail.Disjoint R.support.tail := by
    intro v hv gv
    obtain ⟨a,ai⟩ := tail_mem hQ hv
    obtain ⟨b,bj⟩ := tail_mem hR gv
    obtain ⟨l,hl,eq⟩ := (mq _ a).meet (U := fun l => l = i ∨ l = j) (mr _ b) cross apart
    rcases hl with rfl|rfl
    · exact ai eq.symm
    · exact bj eq.symm
  have ring := hQ.isCycle_append hR dis (by rwa [lq,lr])
  exact ⟨_,Ring.ofWalk ring,by rw [route_cycle,route_append,cq,cr]⟩

end Hobbs.Line
end FileJTrack

-- Hobbs.R2.JLine
section FileJLine
/-! A replacement spanning a subinterval cannot exceed its length on a
longest path when all its spine vertices are in that subinterval. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {P : G.Walk x y} {w : V → V → ℕ}
variable {i j : Index P} {d n : ℕ}
variable {S : Index P → Prop} {T : (spare P).ConnectedComponent → Prop}

theorem line_track (path : P.IsPath) (w : V → V → ℕ) (ij : i ≤ j) :
    Track P w i j (coord P w j - coord P w i) (j.val - i.val)
      (fun l => i ≤ l ∧ l ≤ j) (fun _ => False) := by
  have stop : (P.drop i.val).getVert (j.val-i.val) = P.getVert j.val := by
    rw [Walk.drop_getVert,Nat.add_sub_of_le ij]
  let U := (P.drop i.val).take (j.val-i.val)
  refine ⟨U.copy rfl stop,?_,?_,by rw [Walk.length_copy]; exact segment_length i j,?_⟩
  · simpa [Walk.isPath_def,U] using (path.drop i.val).take (j.val-i.val)
  · rw [route_copy]
    have := segment_cost i j ij w
    unfold U
    omega
  · intro v mv
    rw [Walk.support_copy] at mv
    obtain ⟨l,e,b⟩ := Walk.mem_support_iff_exists_getVert.mp mv
    have lim : l ≤ j.val - i.val := b.trans (segment_length i j).le
    unfold U at e
    rw [Walk.take_getVert,inf_eq_right.mpr lim,Walk.drop_getVert] at e
    let s : Index P := ⟨i.val+l,by omega⟩
    have eq : P.getVert s.val = v := e
    refine ⟨?_,fun off => off _ eq⟩
    intro r hr
    have same : r = s := injective path (hr.trans eq.symm)
    subst r
    simp only [s,Fin.le_def]
    have ij' : i.val ≤ j.val := ij
    omega

theorem Track.bound (A : Track P w i j d n S T) (path : P.IsPath)
    (long : ∀ Q : G.Walk x y, Q.IsPath → route w Q ≤ route w P)
    (hw : Weights w) (ij : i ≤ j) (sub : ∀ l, S l → i ≤ l ∧ l ≤ j) :
    d ≤ coord P w j - coord P w i := by
  have front := line_track path w (Fin.zero_le i)
  have back := line_track path w (Fin.le_last j)
  have middle := front.append A (fun l hl h => le_antisymm hl.2 (sub l h).1)
    (fun _ no _ => no)
  have full := middle.append back (by
    intro l hl h
    rcases hl with l0|l1
    · exact le_antisymm (l0.2.trans ij) h.1
    · exact le_antisymm (sub l l1).2 h.1) (fun _ _ no => no)
  obtain ⟨Q,hQ,cq,_,_⟩ := full
  have cost := long (Q.copy (by simp) (by simp)) (Walk.IsPath.mk' (by rw [Walk.support_copy]; exact hQ.support_nodup))
  rw [route_copy,cq,coord_start,coord_end] at cost
  have := coord_le j hw
  omega

end Hobbs.Line
end FileJLine

-- Hobbs.R2.JOff
section FileJOff
/-! Interior vertices of a detour cannot lie on the chosen path.
At an interior path vertex there is at most one spare edge. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {P : G.Walk x y} {w : V → V → ℕ}

theorem Choice.positive (A : Choice P) (path : P.IsPath) : 0 < A.walk.length := by
  by_contra! h
  have same := A.walk.getVert_of_length_le h
  rw [Walk.getVert_zero] at same
  exact A.lt.ne (injective path same)

theorem Choice.long_enough (A : Choice P) (path : P.IsPath) :
    1 < A.walk.length ∨ 1 < A.b.val - A.a.val := by
  have := A.positive path
  have lt : A.a.val < A.b.val := A.lt
  by_contra! short
  have len : A.walk.length = 1 := by omega
  have b : A.b.val = A.a.val+1 := by omega
  have a := A.walk.adj_getVert_succ (show 0 < A.walk.length by omega)
  have e := A.walk.getVert_of_length_le (show A.walk.length ≤ 1 by omega)
  rw [Walk.getVert_zero,show 0+1 = 1 from rfl,e] at a
  exact spare_step (show A.a.val < P.length by omega) (by rwa [← b])

variable [Fintype V] [DecidableRel G.Adj]
variable (path : P.IsPath) (sub : ∀ v, G.degree v ≤ 3)
  (leafX : G.degree x ≤ 1) (leafY : G.degree y ≤ 1)
include path sub leafX leafY

theorem spare_unique (i : Index P) {a b : V} (ea : (spare P).Adj (P.getVert i.val) a)
    (eb : (spare P).Adj (P.getVert i.val) b) : a = b := by
  have ma : a ∈ G.neighborFinset (P.getVert i.val) := (mem_neighborFinset ..).mpr ea.1
  have mb : b ∈ G.neighborFinset (P.getVert i.val) := (mem_neighborFinset ..).mpr eb.1
  by_cases first : i.val = 0
  · have bound : G.degree (P.getVert i.val) ≤ 1 := by rw [first,Walk.getVert_zero]; exact leafX
    exact Finset.card_le_one.mp bound _ ma _ mb
  by_cases last : i.val = P.length
  · have bound : G.degree (P.getVert i.val) ≤ 1 := by rw [last,Walk.getVert_length]; exact leafY
    exact Finset.card_le_one.mp bound _ ma _ mb
  let l := i.val-1
  have succ : l+1 = i.val := by unfold l; omega
  have lo : l < P.length := by omega
  have hi : i.val < P.length := by omega
  have back := (P.adj_getVert_succ lo).symm
  rw [succ] at back
  have dis : P.getVert l ≠ P.getVert (i.val+1) := by
    intro eq
    have := path.getVert_injOn (show l ≤ P.length by omega)
      (show i.val+1 ≤ P.length by omega) eq
    omega
  have left {v} (e : (spare P).Adj (P.getVert i.val) v) : P.getVert l ≠ v := by
    rintro rfl
    exact spare_step lo (by rw [succ]; exact e.symm)
  have right {v} (e : (spare P).Adj (P.getVert i.val) v) : P.getVert (i.val+1) ≠ v := by
    rintro rfl
    exact spare_step hi e
  by_contra ne
  have big : 3 < (G.neighborFinset (P.getVert i.val)).card :=
    Finset.three_lt_card_iff.mpr ⟨P.getVert l,P.getVert (i.val+1),a,b,
      (mem_neighborFinset ..).mpr back,(mem_neighborFinset ..).mpr (P.adj_getVert_succ hi),
      ma,mb,dis,left ea,left eb,right ea,right eb,ne⟩
  exact big.not_ge (sub _)

theorem Choice.on_spine (A : Choice P) (i : Index P)
    (m : P.getVert i.val ∈ A.walk.support) : i = A.a ∨ i = A.b := by
  obtain ⟨l,e,b⟩ := Walk.mem_support_iff_exists_getVert.mp m
  by_cases first : l = 0
  · rw [first,Walk.getVert_zero] at e
    exact .inl (injective path e.symm)
  by_cases last : l = A.walk.length
  · rw [last,Walk.getVert_length] at e
    exact .inr (injective path e.symm)
  have left := (A.walk.adj_getVert_succ (show l-1 < A.walk.length by omega)).symm
  have right := A.walk.adj_getVert_succ (show l < A.walk.length by omega)
  rw [show l-1+1=l by omega,e] at left
  rw [e] at right
  have eq := spare_unique path sub leafX leafY i left right
  have bad := A.simple.getVert_injOn (show l-1 ≤ A.walk.length by omega)
    (show l+1 ≤ A.walk.length by omega) eq
  omega

theorem Choice.track (A : Choice P) (w : V → V → ℕ) :
    Track P w A.a A.b (route w A.walk) A.walk.length
      (fun i => i = A.a ∨ i = A.b) (fun t => t = A.owner) := by
  refine ⟨A.walk.mapLe (spare_le P),Walk.IsPath.map Function.injective_id A.simple,
    route_mono _ _ _,Walk.length_map _ _,?_⟩
  intro v mv
  have m : v ∈ A.walk.support := by simpa [Walk.mapLe,Walk.support_map] using mv
  constructor
  · intro i e
    exact A.on_spine path sub leafX leafY i (e.symm ▸ m)
  · intro _
    obtain ⟨U,_,_⟩ := A.walk.mem_support_iff_exists_append.mp m
    exact ConnectedComponent.sound U.reachable.symm

end Hobbs.Line
end FileJOff

-- Hobbs.R2.JPair
section FileJPair
/-! Single detours and the two possible orders of a pair. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
open Detour
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {P : G.Walk x y} {w : V → V → ℕ}
variable {p : ℕ} {A B : Choice P}
variable [Fintype V] [DecidableRel G.Adj]

structure Setting (P : G.Walk x y) (w : V → V → ℕ) (p : ℕ) : Prop where
  path : P.IsPath
  long : ∀ Q : G.Walk x y, Q.IsPath → route w Q ≤ route w P
  sub : ∀ v, G.degree v ≤ 3
  leafX : G.degree x ≤ 1
  leafY : G.degree y ≤ 1
  hw : Weights w
  hg : High G w p
  first : ∀ ⦃n⦄ (Y : Ring G n), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p

namespace Setting
variable (H : Setting P w p)
include H

theorem detour (A : Choice P) :
    Track P w A.a A.b (route w A.walk) A.walk.length
      (fun i => i = A.a ∨ i = A.b) (fun t => t = A.owner) :=
  A.track H.path H.sub H.leafX H.leafY w

theorem valid (A : Choice P) : Valid p (route w P) (A.item w) := by
  have t := H.detour A
  have r := line_track H.path w A.lt.le
  have s := t.bound H.path H.long H.hw A.lt.le (by
    rintro i (rfl|rfl)
    · exact ⟨le_rfl,A.lt.le⟩
    · exact ⟨A.lt.le,le_rfl⟩)
  obtain ⟨m,Y,cost⟩ := t.cycle (r.reverse H.hw) (fun _ e _ => e) (fun _ _ e => e)
    (A.long_enough H.path)
  have eq : Y.mass w = (A.item w).cost := cost.trans (Nat.add_comm ..)
  have high := H.hg Y
  have gap := H.first Y
  rw [eq] at high gap
  exact ⟨coord_strict P H.hw A.lt,coord_le A.b H.hw,s,high,gap⟩

theorem pair_ring (sep : A.owner ≠ B.owner) (left : A.a < B.a)
    {S : Index P → Prop} {d n : ℕ}
    (tip : Track P w A.b B.b d n S (fun _ => False)) (after : ∀ l, S l → B.a < l) :
    ∃ m, ∃ Y : Ring G m, Y.mass w =
      route w A.walk + route w B.walk + (coord P w B.a-coord P w A.a) + d := by
  have L := (H.detour A).append tip (by
    rintro i (e|e) m
    · exact ((after i m).not_ge (e.le.trans left.le)).elim
    · exact e) (fun _ _ h => h)
  have R := ((H.detour B).reverse H.hw).append
    ((line_track H.path w left.le).reverse H.hw) (by
      rintro i (e|e) m
      · exact e
      · exact (B.lt.not_ge (e.ge.trans m.2)).elim) (fun _ _ h => h)
  have cross : ∀ l, ((l = A.a ∨ l = A.b) ∨ S l) →
      ((l = B.a ∨ l = B.b) ∨ (A.a ≤ l ∧ l ≤ B.a)) → l = A.a ∨ l = B.b := by
    have bound : B.a < A.b := by
      obtain ⟨Q,_,_,_,mem⟩ := tip
      exact after _ ((mem _ Q.start_mem_support).1 _ rfl)
    intro l a b
    have out : A.a = l ∨ B.a < l := by
      rcases a with (e|e)|m
      · exact .inl e.symm
      · exact .inr (bound.trans_eq e.symm)
      · exact .inr (after l m)
    rcases out with e|lt
    · exact .inl e.symm
    rcases b with (e|e)|m
    · exact (lt.ne e.symm).elim
    · exact .inr e
    · exact (lt.not_ge m.2).elim
  have away : ∀ t, (t = A.owner ∨ False) → (t = B.owner ∨ False) → False := by
    rintro t (rfl|h) (e|g) <;> contradiction
  have long : 1 < B.walk.length + (B.a.val-A.a.val) := by
    have := B.positive H.path
    have x : A.a.val < B.a.val := left
    omega
  obtain ⟨m,Y,hY⟩ := L.cycle R cross away (.inr long)
  exact ⟨m,Y,by rw [hY]; omega⟩

theorem ix {i j : Index P} (h : coord P w i < coord P w j) : i < j :=
  (coord_strict P H.hw).lt_iff_lt.mp h

theorem staggered (sep : A.owner ≠ B.owner) (h : before (A.item w) (B.item w)) :
    ∃ m, ∃ Y : Ring G m, Y.mass w = (A.item w).len + (B.item w).len +
      ((B.item w).a-(A.item w).a) + ((B.item w).b-(A.item w).b) := by
  have i : A.a < B.a := H.ix h.1
  have j : B.a < A.b := H.ix h.2.1
  have k : A.b < B.b := H.ix h.2.2
  exact H.pair_ring sep i (line_track H.path w k.le) (fun _ e => j.trans_le e.1)

theorem nested (sep : A.owner ≠ B.owner) (h : inside (A.item w) (B.item w)) :
    p < (A.item w).len + (B.item w).len + ((B.item w).a-(A.item w).a) +
      ((A.item w).b-(B.item w).b) := by
  have i : A.a < B.a := H.ix h.1
  have k : B.b < A.b := H.ix h.2
  obtain ⟨m,Y,v⟩ := H.pair_ring sep i ((line_track H.path w k.le).reverse H.hw)
    (fun _ e => B.lt.trans_le e.1)
  exact (H.hg Y).trans_eq v

end Setting
end Hobbs.Line
end FileJPair

-- Hobbs.R2.JCross
section FileJCross
/-! Reversing the overlap realizes a path using both detours. -/
open SimpleGraph
namespace Hobbs.Line.Setting
open scoped Classical
open Detour
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {P : G.Walk x y} {w : V → V → ℕ}
variable {p : ℕ} {A B C : Choice P}
variable [Fintype V] [DecidableRel G.Adj]
variable (H : Setting P w p)
include H

theorem cross_walk (sep : A.owner ≠ B.owner) (h : before (A.item w) (B.item w)) :
    (A.item w).len + ((A.item w).b-(B.item w).a) + (B.item w).len ≤
      (B.item w).b-(A.item w).a := by
  have i : A.a < B.a := H.ix h.1
  have j : B.a < A.b := H.ix h.2.1
  have k : A.b < B.b := H.ix h.2.2
  have run := (H.detour A).append ((line_track H.path w j.le).reverse H.hw) (by
    rintro l (e|e) m
    · exact (i.not_ge (m.1.trans e.le)).elim
    · exact e) (fun _ _ f => f)
  have both := run.append (H.detour B) (by
    rintro l a (e|e)
    · exact e
    · have bound : l ≤ A.b := by
        rcases a with (rfl|rfl)|g
        · exact A.lt.le
        · exact le_rfl
        · exact g.2
      exact (k.not_ge (e.ge.trans bound)).elim) (by
        rintro t (rfl|f) e <;> contradiction)
  apply both.bound H.path H.long H.hw (i.trans B.lt).le
  rintro l ((ha|hl)|hb)
  · rcases ha with rfl|rfl
    · exact ⟨le_rfl,(i.trans B.lt).le⟩
    · exact ⟨A.lt.le,k.le⟩
  · exact ⟨i.le.trans hl.1,hl.2.trans k.le⟩
  · rcases hb with rfl|rfl
    · exact ⟨i.le,B.lt.le⟩
    · exact ⟨(i.trans B.lt).le,le_rfl⟩

theorem cross (sep : A.owner ≠ B.owner) (h : before (A.item w) (B.item w)) :
    Cross p (A.item w) (B.item w) := by
  obtain ⟨m,Y,hY⟩ := H.staggered sep h
  refine ⟨?_,(H.hg Y).trans_eq hY⟩
  have := H.cross_walk sep h
  unfold before at h
  omega

theorem six (ab : before (A.item w) (B.item w)) (bc : before (B.item w) (C.item w))
    (ac : before (A.item w) (C.item w)) :
    A.a.val < B.a.val ∧ B.a.val < C.a.val ∧ C.a.val < A.b.val ∧
      A.b.val < B.b.val ∧ B.b.val < C.b.val :=
  ⟨H.ix ab.1,H.ix bc.1,H.ix ac.2.1,H.ix ab.2.2,H.ix bc.2.2⟩

end Hobbs.Line.Setting
end FileJCross

-- Hobbs.R2.JThree
section FileJThree
/-! If three intervals cross pairwise, there are two relevant ways of
visiting all three detours. One gives a replacement path and another
gives a closed traversal of the six distinct endpoints. -/
open SimpleGraph
namespace Hobbs.Line.Setting
open scoped Classical
open Detour
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {P : G.Walk x y} {w : V → V → ℕ}
variable {p : ℕ} {A B C : Choice P}
variable [Fintype V] [DecidableRel G.Adj]
variable (H : Setting P w p)
variable (ab : A.owner ≠ B.owner) (bc : B.owner ≠ C.owner) (ac : A.owner ≠ C.owner)
  (i : before (A.item w) (B.item w)) (j : before (B.item w) (C.item w))
  (k : before (A.item w) (C.item w))
include H ab bc ac i j k

theorem three_walk :
    (A.item w).len + (B.item w).len + (C.item w).len +
      ((C.item w).a-(B.item w).a) + ((B.item w).b-(A.item w).b) ≤
        (C.item w).b-(A.item w).a := by
  obtain ⟨x₁,x₂,x₃,x₄,x₅⟩ := H.six i j k
  have left := (H.detour A).append (line_track H.path w (H.ix i.2.2).le) (by
    intro t e g
    simp only [Fin.ext_iff,Fin.le_def] at e g ⊢
    omega) (fun _ _ h => h)
  have step := ((H.detour B).reverse H.hw).append (line_track H.path w (H.ix j.1).le) (by
    intro t e g
    simp only [Fin.ext_iff,Fin.le_def] at e g ⊢
    omega) (fun _ _ h => h)
  have right := step.append (H.detour C) (by
    intro t e g
    simp only [Fin.ext_iff,Fin.le_def] at e g ⊢
    omega) (by rintro t (rfl|f) e <;> contradiction)
  have whole := left.append right (by
    intro t e g
    simp only [Fin.ext_iff,Fin.le_def] at e g ⊢
    omega) (by rintro t (rfl|f) ((e|g)|u) <;> contradiction)
  have bound := whole.bound H.path H.long H.hw ((H.ix k.1).trans C.lt).le (by
    intro t e
    simp only [Fin.ext_iff,Fin.le_def] at e ⊢
    omega)
  simp only [Choice.item]
  exact le_trans (le_of_eq (by ac_rfl)) bound

theorem three_cycle :
    ∃ m, ∃ Y : Ring G m, Y.mass w = (A.item w).len+(B.item w).len+(C.item w).len+
      ((B.item w).a-(A.item w).a)+((A.item w).b-(C.item w).a)+((C.item w).b-(B.item w).b) := by
  obtain ⟨x₁,x₂,x₃,x₄,x₅⟩ := H.six i j k
  have middle := (H.detour A).append ((line_track H.path w (H.ix k.2.1).le).reverse H.hw) (by
    intro t e g
    simp only [Fin.ext_iff,Fin.le_def] at e g ⊢
    omega) (fun _ _ h => h)
  have inner := middle.append (H.detour C) (by
    intro t e g
    simp only [Fin.ext_iff,Fin.le_def] at e g ⊢
    omega) (by rintro t (rfl|f) e <;> contradiction)
  have head := (line_track H.path w (H.ix i.1).le).append (H.detour B) (by
    intro t e g
    simp only [Fin.ext_iff,Fin.le_def] at e g ⊢
    omega) (fun _ h _ => h)
  have outer := head.append (line_track H.path w (H.ix j.2.2).le) (by
    intro t e g
    simp only [Fin.ext_iff,Fin.le_def] at e g ⊢
    omega) (fun _ _ h => h)
  obtain ⟨m,Y,cost⟩ := inner.cycle (outer.reverse H.hw) (by
    intro t e g
    simp only [Fin.ext_iff,Fin.le_def] at e g ⊢
    omega) (by
      rintro t ((a|f)|c) ((g|b)|u) <;> first | contradiction | exact ab (a.symm.trans b) |
        exact bc (b.symm.trans c)) (.inl (by
          have := A.positive H.path
          have := C.positive H.path
          omega))
  refine ⟨m,Y,?_⟩
  rw [cost]
  simp only [Choice.item]
  ac_rfl

end Hobbs.Line.Setting
end FileJThree

-- Hobbs.R2.JData
section FileJData
/-! All the numerical constraints for the interval colouring are
realized by paths and cycles of the original graph. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
open Detour
universe u v
variable {V : Type u} {G : SimpleGraph V} {x y : V} {P : G.Walk x y} {w : V → V → ℕ}
variable {p : ℕ} {A B C : Choice P}
variable [Fintype V] [DecidableRel G.Adj]

theorem Setting.trio (H : Setting P w p)
    (ab : A.owner ≠ B.owner) (bc : B.owner ≠ C.owner) (ac : A.owner ≠ C.owner)
    (i : before (A.item w) (B.item w)) (j : before (B.item w) (C.item w))
    (k : before (A.item w) (C.item w)) : Trio p (A.item w) (B.item w) (C.item w) := by
  obtain ⟨_,Q,hQ⟩ := H.staggered ac k
  obtain ⟨_,Y,hY⟩ := H.three_cycle ab bc ac i j k
  have q := H.first Q
  have h := H.first Y
  rw [hQ] at q
  rw [hY] at h
  refine ⟨q,(H.hg Y).trans_eq hY,h,H.three_walk ab bc ac i j k,?_,?_⟩
  · have := H.cross_walk bc j
    unfold before at i j k
    omega
  · have := H.cross_walk ab i
    unfold before at i j k
    omega

theorem path_data (P : G.Walk x y) (path : P.IsPath)
    (long : ∀ Q : G.Walk x y, Q.IsPath → route w Q ≤ route w P)
    (sub : ∀ v, G.degree v ≤ 3) (leafX : G.degree x ≤ 1) (leafY : G.degree y ≤ 1)
    (hw : Weights w) (hg : High G w p)
    (first : ∀ ⦃n⦄ (Y : Ring G n), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p)
    (cap : 3 * route w P < 4*p) {ι : Type v} (A : ι → Choice P)
    (distinct : Function.Injective (fun i => (A i).owner)) :
    Data p (route w P) (fun i => (A i).item w) := by
  have H : Setting P w p := ⟨path,long,sub,leafX,leafY,hw,hg,first⟩
  have start (i j) (eq : ((A i).item w).a = ((A j).item w).a) : i = j := by
    have same : (A i).a = (A j).a := (coord_strict P hw).injective eq
    apply distinct
    change (A i).owner = (A j).owner
    unfold Choice.owner
    rw [same]
  have stop (i j) (eq : ((A i).item w).b = ((A j).item w).b) : i = j := by
    have same : (A i).b = (A j).b := (coord_strict P hw).injective eq
    apply distinct
    change (A i).owner = (A j).owner
    rw [← Choice.end_owner,← Choice.end_owner,same]
  have sep {i j} (h : ((A i).item w).a < ((A j).item w).a) : (A i).owner ≠ (A j).owner :=
    distinct.ne (fun e => h.ne (congrArg (fun a => ((A a).item w).a) e))
  exact ⟨cap,start,stop,fun i => H.valid (A i),
    fun _ _ h => H.cross (sep h.1) h,
    fun _ _ h => H.nested (sep h.1) h,
    fun _ _ _ ab bc ac => H.trio (sep ab.1) (sep bc.1) (sep ac.1) ab bc ac⟩

#print axioms path_data
end Hobbs.Line
end FileJData

-- Hobbs.R2.KExtend
section FileKExtend
/-! Every path from a surviving old terminal to the spine extends
towards either end of that spine without repeating a vertex. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y z : V} {w : V → V → ℕ}
variable {p : ℕ}

variable {P : G.Walk x y}

theorem on_index {a : V} (ha : a ∈ P.support) : ∃ i : Index P, P.getVert i.val = a := by
  obtain ⟨l,e,b⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  exact ⟨⟨l,Nat.lt_succ_of_le b⟩,e⟩

theorem in_index (P : G.Walk x y) (i : Index P) : P.getVert i.val ∈ P.support :=
  Walk.mem_support_iff_exists_getVert.mpr ⟨i.val,rfl,Nat.le_of_lt_succ i.isLt⟩

theorem end_of_unique {H : SimpleGraph V} {a b c : V}
    (Q : H.Walk a b) (hq : Q.IsPath) (mem : c ∈ Q.support)
    (one : ∀ u v, H.Adj c u → H.Adj c v → u = v) : c = a ∨ c = b := by
  obtain ⟨l,e,b⟩ := Walk.mem_support_iff_exists_getVert.mp mem
  by_cases first : l = 0
  · exact .inl (by simpa [first] using e.symm)
  by_cases last : l = Q.length
  · exact .inr (by simpa [last] using e.symm)
  have left := (Q.adj_getVert_succ (show l-1 < Q.length by omega)).symm
  have right := Q.adj_getVert_succ (show l < Q.length by omega)
  rw [show l-1+1=l by omega,e] at left
  rw [e] at right
  have eq := one _ _ left right
  have bad := hq.getVert_injOn (show l-1 ≤ Q.length by omega)
    (show l+1 ≤ Q.length by omega) eq
  omega

theorem safe_append {a b c : V} {Q : G.Walk a b} {R : G.Walk b c}
    (hq : Q.IsPath) (hr : R.IsPath) (sep : ∀ v ∈ Q.support, v ∈ R.support → v = b) :
    (Q.append R).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append_eq_support_dropLast_append,List.nodup_append']
  have nd := hq.support_nodup
  rw [← Q.dropLast_support_concat,List.nodup_append'] at nd
  refine ⟨nd.1,hr.support_nodup,?_⟩
  intro v hv gv
  obtain ⟨mem,ne⟩ := drop_mem hq hv
  exact ne (sep v mem gv)

namespace Rules
variable [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
include h

theorem extends_spine (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T)
    (out : z ∉ P.support) {i : Index P}
    (Q : (spare P).Walk z (P.getVert i.val)) (hq : Q.IsPath) :
    (∃ A : G.Walk z x, A.IsPath ∧ route w A = route w Q + coord P w i) ∧
    (∃ B : G.Walk z y, B.IsPath ∧ route w B = route w Q + (route w P - coord P w i)) := by
  let R := Q.mapLe (spare_le P)
  have hr : R.IsPath := Walk.IsPath.mapLe _ hq
  have eq : route w R = route w Q := route_mono (spare_le P) w Q
  have near (v) (a : v ∈ R.support) (b : v ∈ P.support) : v = P.getVert i.val := by
    obtain ⟨l,rfl⟩ := on_index b
    have m : P.getVert l.val ∈ Q.support := by simpa [R,Walk.mapLe,Walk.support_map] using a
    have step := end_of_unique Q hq m (fun _ _ => spare_unique path h.sub
      (h.leaf x hx) (h.leaf y hy) l)
    exact step.resolve_left (fun e => out (e ▸ b))
  have contact (v) :
      v ∈ (P.take i.val).support ∨ v ∈ (P.drop i.val).support ↔ v ∈ P.support := by
    rw [← Walk.mem_support_append_iff,Walk.append_take_drop_eq]
  constructor
  · refine ⟨R.append (P.take i.val).reverse, safe_append hr (path.take _).reverse ?_,?_⟩
    · intro v a b
      apply near v a
      rw [Walk.support_reverse,List.mem_reverse] at b
      exact (contact v).mp (.inl b)
    · rw [route_append,eq,route_reverse h.hw]; rfl
  · refine ⟨R.append (P.drop i.val),safe_append hr (path.drop _) ?_,?_⟩
    · exact fun v a b => near v a ((contact v).mp (.inr b))
    · have tot := congrArg (fun W => route w W) (P.append_take_drop_eq i.val)
      rw [route_append] at tot
      rw [route_append,eq,coord]
      omega

theorem mixed_bound (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T) (long : Long T w P)
    (hz : z ∈ T) (out : z ∉ P.support) {i : Index P}
    (Q : (spare P).Walk z (P.getVert i.val)) (hq : Q.IsPath) :
    2 * route w Q ≤ route w P := by
  obtain ⟨⟨A,a,la⟩,⟨B,b,lb⟩⟩ := h.extends_spine path hx hy out Q hq
  have := long hz hx A a
  have := long hz hy B b
  omega

theorem both_bound (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T) (long : Long T w P)
    {i j : Index P} (lt : i < j)
    (Q : (spare P).Walk (P.getVert i.val) (P.getVert j.val)) (hq : Q.IsPath) :
    route w Q ≤ coord P w j - coord P w i := by
  let A : Choice P := ⟨i,j,lt,Q,hq⟩
  have ta := A.track path h.sub (h.leaf x hx) (h.leaf y hy) w
  exact ta.bound path (long hx hy) h.hw lt.le (by
    intro l hl
    rcases hl with rfl|rfl
    · exact ⟨le_rfl,lt.le⟩
    · exact ⟨lt.le,le_rfl⟩)

end Rules
end Hobbs.Line
end FileKExtend

-- Hobbs.R2.KLimit
section FileKLimit
/-! A surviving old terminal on a side component with two attachment
points forces a stronger bound on the entire longest path. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y z : V} {w : V → V → ℕ}
variable {p : ℕ}

namespace Rules
variable [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
include h

theorem crossing_lower (P : G.Walk x y) (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T)
    {i j : Index P} (lt : i < j)
    (Q : (spare P).Walk (P.getVert i.val) (P.getVert j.val)) :
    p < route w Q + (coord P w j - coord P w i) := by
  let A : Choice P := ⟨i,j,lt,Q.bypass,Q.bypass_isPath⟩
  have ta := A.track path h.sub (h.leaf x hx) (h.leaf y hy) w
  have tb := (line_track path w lt.le).reverse h.hw
  obtain ⟨_,Y,cost⟩ := ta.cycle tb (fun _ hs _ => hs) (fun _ _ no => no)
    (A.long_enough path)
  have lo := h.hg Y
  rw [cost] at lo
  exact lo.trans_le (Nat.add_le_add_right (route_bypass w Q) _)

theorem side_limit (P : G.Walk x y) (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T)
    (_long : Long T w P) (z : V) (hz : z ∈ T) (out : z ∉ P.support) (i j : Index P)
    (lt : i < j) (ri : (spare P).Reachable z (P.getVert i.val))
    (rj : (spare P).Reachable z (P.getVert j.val)) : 6 * route w P < 5*p := by
  obtain ⟨U,hu⟩ := ri.exists_isPath
  obtain ⟨V',hv⟩ := rj.exists_isPath
  obtain ⟨A,ha,la⟩ := (h.extends_spine path hx hy out U hu).2
  obtain ⟨B,hb,lb⟩ := (h.extends_spine path hx hy out V' hv).1
  have ne : x ≠ y := by
    rintro rfl
    have len := path.getVert_injOn (show 0 ≤ P.length by omega)
      (show P.length ≤ P.length by omega) (by simp)
    have := j.isLt
    have : i.val < j.val := lt
    omega
  have yz : y ≠ z := fun e => out (e ▸ P.end_mem_support)
  have zx : z ≠ x := fun e => out (e.symm ▸ P.start_mem_support)
  have total := h.triple hx hy hz ne yz zx P A.reverse B path ha.reverse hb
  rw [route_reverse h.hw,la,lb] at total
  have lower := h.crossing_lower P path hx hy lt (U.reverse.append V')
  rw [route_append,route_reverse h.hw] at lower
  have := coord_strict P h.hw lt
  omega

end Rules
end Hobbs.Line
end FileKLimit

-- Hobbs.R2.DFibres
section FileDFibres
/-! Bounds on path contacts and a choice of an actual detour between
any two of them. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y : V} {P : G.Walk x y}
variable {w : V → V → ℕ} {p : ℕ} {t : (spare P).ConnectedComponent} {i j : Index P}

theorem contact_choice (a : i ∈ contacts P t) (b : j ∈ contacts P t) (lt : i < j) :
    ∃ A : Choice P, A.a = i ∧ A.b = j ∧ A.owner = t := by
  obtain ⟨W,s⟩ := (t.reachable_of_mem_supp (mem_contacts.mp a)
    (mem_contacts.mp b)).exists_isPath
  exact ⟨⟨i,j,lt,W,s⟩,rfl,rfl,(t.mem_supp_iff _).mp (mem_contacts.mp a)⟩

theorem mark_reach (z : t.supp) (a : i ∈ contacts P t) :
    (spare P).Reachable z.val (P.getVert i.val) :=
  t.reachable_of_mem_supp z.property (mem_contacts.mp a)

variable [Fintype V] [DecidableRel G.Adj]

structure Step (T : Set V) (P : G.Walk x y) (w : V → V → ℕ) (p : ℕ) : Prop where
  rules : Rules G T w p
  path : P.IsPath
  hx : x ∈ T
  hy : y ∈ T
  ne : x ≠ y
  long : Long T w P

namespace Step
variable (H : Step T P w p)
include H

theorem setting : Setting P w p :=
  ⟨H.path,H.long H.hx H.hy,H.rules.sub,H.rules.leaf _ H.hx,H.rules.leaf _ H.hy,
   H.rules.hw,H.rules.hg,H.rules.first⟩

theorem cap : 3*route w P < 4*p := H.rules.bound H.hx H.hy P H.path

theorem spacing (a : i ∈ contacts P t) (b : j ∈ contacts P t) (lt : i < j) :
    p + 2*coord P w i < 2*coord P w j := by
  obtain ⟨A,rfl,rfl,_⟩ := contact_choice a b lt
  have h := (H.setting.valid A).wide
  change p < 2*(coord P w A.b-coord P w A.a) at h
  omega

theorem contact_bound (t : (spare P).ConnectedComponent) :
    (contacts P t).card ≤ 3 ∧ (mark T P t → (contacts P t).card ≤ 2) := by
  have span (S : Finset (Index P)) (sub : S ⊆ contacts P t) (ne : S.Nonempty) :
      2*coord P w (S.min' ne) + (S.card-1)*(p+1) ≤ 2*route w P := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      let a := S.min' ne
      have ma : a ∈ S := S.min'_mem ne
      have pos := Finset.card_pos.mpr ne
      by_cases more : (S.erase a).Nonempty
      · let b := (S.erase a).min' more
        have mb : b ∈ S.erase a := (S.erase a).min'_mem more
        obtain ⟨diff,mem⟩ := Finset.mem_erase.mp mb
        have ab : a < b := lt_of_le_of_ne (S.min'_le b mem) diff.symm
        have step := H.spacing (sub ma) (sub mem) ab
        have k := ih (S.erase a) (Finset.erase_ssubset ma)
          ((Finset.erase_subset ..).trans sub) more
        have card := Finset.card_erase_add_one ma
        have n := Finset.card_pos.mpr more
        have eq : S.card-1 = (S.erase a).card-1+1 := by omega
        rw [eq,Nat.succ_mul ((S.erase a).card-1) (p+1)]
        change 2*coord P w b + _ ≤ _ at k
        change 2*coord P w a + _ ≤ _
        omega
      · have zero := Finset.not_nonempty_iff_eq_empty.mp more
        have card := Finset.card_erase_add_one ma
        rw [zero,Finset.card_empty] at card
        rw [← card]
        have := coord_le a H.rules.hw
        change 2*coord P w a + _ ≤ _
        simp
        exact this
  by_cases non : (contacts P t).Nonempty
  · have s := span _ (Finset.Subset.refl _) non
    have aux : ((contacts P t).card - 1) * (p+1) ≤ 2*route w P := by omega
    constructor
    · by_contra! bad
      have := Nat.mul_le_mul_right (p+1) (show 3 ≤ (contacts P t).card-1 by omega)
      have := H.cap
      omega
    rintro ⟨z,hz,out⟩
    by_contra! bad
    obtain ⟨a,ma,b,mb,ab⟩ := Finset.one_lt_card.mp (show 1 < (contacts P t).card by omega)
    have short : 6*route w P < 5*p := by
      rcases lt_or_gt_of_ne ab with u|u
      · exact H.rules.side_limit P H.path H.hx H.hy H.long z.val hz out _ _ u
          (mark_reach z ma) (mark_reach z mb)
      exact H.rules.side_limit P H.path H.hx H.hy H.long z.val hz out _ _ u
        (mark_reach z mb) (mark_reach z ma)
    have := Nat.mul_le_mul_right (p+1) (show 2 ≤ (contacts P t).card-1 by omega)
    omega
  simp [Finset.not_nonempty_iff_eq_empty.mp non]

end Step
end Hobbs.Line
end FileDFibres

-- Hobbs.R2.KMetric
section FileKMetric
/-! Each new terminal carries its spine coordinate. Distances along
paths between two new terminals are at most the coordinate difference.
A path from an old off-spine terminal to a new one has length at most
half the diameter. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y z : V} {w : V → V → ℕ}
variable {p : ℕ}

variable {P : G.Walk x y} {a b c : V}

def New (P : G.Walk x y) (a : V) := ∃ i : Index P, P.getVert i.val = a
def Old (P : G.Walk x y) (T : Set V) (a : V) := a ∈ T ∧ a ∉ P.support

theorem classify (m : a ∈ T ∪ {v | v ∈ P.support}) : New P a ∨ Old P T a := by
  by_cases q : a ∈ P.support
  · exact .inl (on_index q)
  exact .inr ⟨Or.resolve_right m q,q⟩

namespace Rules
variable [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
include h

variable (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T) (long : Long T w P)
include path hx hy long

theorem on_pair {i j : Index P}
    (Q : (spare P).Walk (P.getVert i.val) (P.getVert j.val)) (hq : Q.IsPath) :
    route w Q ≤ (coord P w j - coord P w i) + (coord P w i - coord P w j) := by
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (h.both_bound path hx hy long lt Q hq).trans (Nat.le_add_right ..)
  · subst j
    have := hq.getVert_injOn (show 0 ≤ Q.length by omega)
      (show Q.length ≤ Q.length by omega) (by simp)
    have := (route_bounds h.hw Q).2
    omega
  · rw [← route_reverse h.hw]
    exact (h.both_bound path hx hy long lt Q.reverse hq.reverse).trans (Nat.le_add_left ..)

theorem side_pair (ha : Old P T a) (hb : New P b)
    (Q : (spare P).Walk a b) (hq : Q.IsPath) : 2 * route w Q ≤ route w P := by
  obtain ⟨i,rfl⟩ := hb
  exact h.mixed_bound path hx hy long ha.1 ha.2 Q hq

theorem side_pair' (ha : New P a) (hb : Old P T b)
    (Q : (spare P).Walk a b) (hq : Q.IsPath) : 2 * route w Q ≤ route w P := by
  rw [← route_reverse h.hw Q]
  exact h.side_pair path hx hy long hb ha Q.reverse hq.reverse

omit h path hx hy [Fintype V] [DecidableRel G.Adj] in
theorem old_pair (ha : Old P T a) (hb : Old P T b)
    (Q : (spare P).Walk a b) (hq : Q.IsPath) : route w Q ≤ route w P := by
  rw [← route_mono (spare_le P) w Q]
  exact long ha.1 hb.1 (Q.mapLe _) (Walk.IsPath.mapLe _ hq)

theorem new_pair (ha : New P a) (hb : New P b)
    (Q : (spare P).Walk a b) (hq : Q.IsPath) : route w Q ≤ route w P := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have := h.on_pair path hx hy long Q hq
  have := coord_le i h.hw
  have := coord_le j h.hw
  omega

theorem child_bound (ha : a ∈ T ∪ {v | v ∈ P.support}) (hb : b ∈ T ∪ {v | v ∈ P.support})
    (Q : (spare P).Walk a b) (hq : Q.IsPath) : 3 * route w Q < 4*p := by
  have := h.bound hx hy P path
  rcases classify ha with u|u <;> rcases classify hb with v|v
  · have := h.new_pair path hx hy long u v Q hq; omega
  · have := h.side_pair' path hx hy long u v Q hq; omega
  · have := h.side_pair path hx hy long u v Q hq; omega
  · have := old_pair long u v Q hq; omega

theorem new_three (ha : New P a) (hb : New P b) (hc : New P c)
    (Q : (spare P).Walk a b) (R : (spare P).Walk b c) (S : (spare P).Walk c a)
    (hq : Q.IsPath) (hr : R.IsPath) (hs : S.IsPath) :
    route w Q + route w R + route w S ≤ 2 * route w P := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨k,rfl⟩ := hc
  have := h.on_pair path hx hy long Q hq
  have := h.on_pair path hx hy long R hr
  have := h.on_pair path hx hy long S hs
  have := coord_le i h.hw
  have := coord_le j h.hw
  have := coord_le k h.hw
  omega

theorem child_triple (ha : a ∈ T ∪ {v | v ∈ P.support}) (hb : b ∈ T ∪ {v | v ∈ P.support})
    (hc : c ∈ T ∪ {v | v ∈ P.support}) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (Q : (spare P).Walk a b) (R : (spare P).Walk b c) (S : (spare P).Walk c a)
    (hq : Q.IsPath) (hr : R.IsPath) (hs : S.IsPath) :
    3 * (route w Q + route w R + route w S) < 8*p := by
  have := h.bound hx hy P path
  rcases classify ha with u|u <;> rcases classify hb with v|v <;> rcases classify hc with s|s
  · have := h.new_three path hx hy long u v s Q R S hq hr hs; omega
  · have := h.new_pair path hx hy long u v Q hq
    have := h.side_pair' path hx hy long v s R hr
    have := h.side_pair path hx hy long s u S hs
    omega
  · have := h.side_pair' path hx hy long u v Q hq
    have := h.side_pair path hx hy long v s R hr
    have := h.new_pair path hx hy long s u S hs
    omega
  · have := h.side_pair' path hx hy long u v Q hq
    have := old_pair long v s R hr
    have := h.side_pair path hx hy long s u S hs
    omega
  · have := h.side_pair path hx hy long u v Q hq
    have := h.new_pair path hx hy long v s R hr
    have := h.side_pair' path hx hy long s u S hs
    omega
  · have := h.side_pair path hx hy long u v Q hq
    have := h.side_pair' path hx hy long v s R hr
    have := old_pair long s u S hs
    omega
  · have := old_pair long u v Q hq
    have := h.side_pair path hx hy long v s R hr
    have := h.side_pair' path hx hy long s u S hs
    omega
  · rw [← route_mono (spare_le P) w Q,← route_mono (spare_le P) w R,
      ← route_mono (spare_le P) w S]
    exact h.triple u.1 v.1 s.1 ab bc ca (Q.mapLe _) (R.mapLe _) (S.mapLe _)
      (Walk.IsPath.mapLe _ hq) (Walk.IsPath.mapLe _ hr) (Walk.IsPath.mapLe _ hs)

end Rules
end Hobbs.Line
end FileKMetric

-- Hobbs.R2.KPeel
section FileKPeel
/-! The terminal path assumptions are invariant under removing all
edges of a longest terminal path. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y z : V} {w : V → V → ℕ}
variable {p : ℕ}

namespace Rules
variable [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
include h

theorem peel (P : G.Walk x y) (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T)
    (long : Long T w P) : Rules (spare P) (T ∪ {v | v ∈ P.support}) w p := by
  refine ⟨fun _ => (degree_le_of_le (spare_le P)).trans (h.sub _),?_,h.child_secure P,
    fun _ _ => h.child_bound path hx hy long,fun _ _ _ => h.child_triple path hx hy long,
    h.hw,?_,?_⟩
  · intro v hv
    rcases hv with old | on'
    · exact (degree_le_of_le (spare_le P)).trans (h.leaf _ old)
    obtain ⟨i,rfl⟩ := on_index on'
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    exact spare_unique path h.sub (h.leaf x hx) (h.leaf y hy) i
      ((mem_neighborFinset ..).mp ha) ((mem_neighborFinset ..).mp hb)
  · intro m Y
    exact h.hg (show Ring G m from
      ⟨Y.three,Y.v,Y.inj,fun i => spare_le P (Y.adj i)⟩)
  · intro m Y
    exact h.first (show Ring G m from
      ⟨Y.three,Y.v,Y.inj,fun i => spare_le P (Y.adj i)⟩)

end Rules
end Hobbs.Line
end FileKPeel

-- Hobbs.R2.KComponent
section FileKComponent
/-! Restricting the recursive path hypotheses to one component. The
single-edge access condition also descends through the subtype map. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y z : V} {w : V → V → ℕ}
variable {p : ℕ}

theorem access (t : G.ConnectedComponent) (e : Sym2 t.supp)
    (P : (G.deleteEdges {e.map Subtype.val}).Walk x y) (hx : x ∈ t.supp) :
    ∃ hy : y ∈ t.supp, (t.toSimpleGraph.deleteEdges {e}).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction P with
  | nil => exact ⟨hx,.refl _⟩
  | @cons a b c h Q ih =>
    obtain ⟨edge,avoid⟩ := deleteEdges_adj.mp h
    have hb := t.mem_supp_of_adj_mem_supp hx edge
    obtain ⟨hc,r⟩ := ih hb
    have step : (t.toSimpleGraph.deleteEdges {e}).Adj ⟨a,hx⟩ ⟨b,hb⟩ := by
      refine deleteEdges_adj.mpr ⟨edge,?_⟩
      intro bad
      exact avoid (congrArg (Sym2.map Subtype.val) (Set.mem_singleton_iff.mp bad))
    exact ⟨hc,step.reachable.trans r⟩

theorem component_cost (t : G.ConnectedComponent) (w : V → V → ℕ) {a b : t.supp}
    (P : t.toSimpleGraph.Walk a b) :
    route w (P.map t.toSimpleGraph_hom) = route (fun x y : t.supp => w x.val y.val) P := by
  simp [route,Walk.getVert_map]
  rw [Walk.length_map]
  rfl

namespace Rules
variable [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
include h

theorem component (t : G.ConnectedComponent) :
    Rules t.toSimpleGraph (Subtype.val ⁻¹' T) (fun a b => w a.val b.val) p := by
  have degree (v : t.supp) : t.toSimpleGraph.degree v ≤ G.degree v.val := by
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro a ha
    exact (mem_neighborFinset ..).mpr ((mem_neighborFinset t.toSimpleGraph v a).mp ha)
  refine ⟨fun v => (degree v).trans (h.sub _),
    fun v hv => (degree v).trans (h.leaf _ hv),?_,?_,?_,
    ⟨fun _ _ => h.hw.symm _ _,fun _ _ => h.hw.cases _ _⟩,?_,?_⟩
  · intro a e
    obtain ⟨b,hb,⟨Q⟩⟩ := h.secure a.val (e.map Subtype.val)
    obtain ⟨mem,r⟩ := access t e Q a.property
    exact ⟨⟨b,mem⟩,hb,r⟩
  · intro a b ha hb Q hq
    have u := h.bound (a:=a.val) (b:=b.val) ha hb (Q.map t.toSimpleGraph_hom)
      (Walk.IsPath.map Subtype.val_injective hq)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 (component_cost t w Q).ge) u
  · intro a b c ha hb hc ab bc ca Q R S hq hr hs
    have u := h.triple (a:=a.val) (b:=b.val) (c:=c.val) ha hb hc
      (Subtype.val_injective.ne ab) (Subtype.val_injective.ne bc) (Subtype.val_injective.ne ca)
      (Q.map t.toSimpleGraph_hom) (R.map t.toSimpleGraph_hom) (S.map t.toSimpleGraph_hom)
      (Walk.IsPath.map Subtype.val_injective hq) (Walk.IsPath.map Subtype.val_injective hr)
      (Walk.IsPath.map Subtype.val_injective hs)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.add_le_add
      (Nat.add_le_add (component_cost t w Q).ge (component_cost t w R).ge)
      (component_cost t w S).ge)) u
  · intro m Y
    exact h.hg (show Ring G m from
      ⟨Y.three,fun i => (Y.v i).val,fun _ _ eq => Y.inj (Subtype.ext eq),fun i => Y.adj i⟩)
  · intro m Y
    exact h.first (show Ring G m from
      ⟨Y.three,fun i => (Y.v i).val,fun _ _ eq => Y.inj (Subtype.ext eq),fun i => Y.adj i⟩)

end Rules
end Hobbs.Line
end FileKComponent

-- Hobbs.R2.UChildren
section FileUChildren
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {T : Set V}

variable [Fintype V]

theorem extra_small (P : G.Walk x y) (ne : x ≠ y) (hx : x ∈ T) (hy : y ∈ T)
    (small : T.toFinset.card ≤ 4) (t : (spare P).ConnectedComponent) :
    (extraSet T P t).toFinset.card ≤ 2 := by
  let S := ({x,y} : Finset V)
  have Ssub : S ⊆ T.toFinset := by simp only [S,Finset.insert_subset_iff,Finset.singleton_subset_iff,Set.mem_toFinset,hx,hy,and_self]
  have s := Finset.card_sdiff_add_card_eq_card Ssub
  rw [show S.card = 2 from Finset.card_pair ne] at s
  have h : (extraSet T P t).toFinset.image Subtype.val ⊆ T.toFinset \ S := by
    intro a m
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp m
    have q := Set.mem_toFinset.mp hb
    refine Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr q.1,?_⟩
    intro bad
    apply q.2
    rcases Finset.mem_insert.mp bad with e|m
    · rw [e]
      exact P.start_mem_support
    · rw [Finset.mem_singleton.mp m]
      exact P.end_mem_support
  have u := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at u
  omega

theorem extra_pair (P : G.Walk x y) (ne : x ≠ y) (hx : x ∈ T) (hy : y ∈ T)
    (small : T.toFinset.card ≤ 4) (t : (spare P).ConnectedComponent) :
    ∀ i ∈ extraSet T P t, ∀ j ∈ extraSet T P t, ∀ k ∈ extraSet T P t, i = j ∨ i = k ∨ j = k := by
  intro i hi j hj k hk
  by_contra! no
  have sub : ({i,j,k} : Finset t.supp) ⊆ (extraSet T P t).toFinset := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Set.mem_toFinset,hi,hj,hk,and_self]
  have lt := (Finset.card_le_card sub).trans (extra_small P ne hx hy small t)
  rw [Finset.card_insert_of_notMem (by simp [no]),Finset.card_pair no.2.2] at lt
  omega

theorem child_small (P : G.Walk x y) (ne : x ≠ y) (hx : x ∈ T) (hy : y ∈ T)
    (small : T.toFinset.card ≤ 4) (t : (spare P).ConnectedComponent)
    (few : (contacts P t).card ≤ 3) (thin : mark T P t → (contacts P t).card ≤ 2) :
    ((Subtype.val ⁻¹' (T ∪ {v | v ∈ P.support}) : Set t.supp).toFinset.card ≤ 4) := by
  let A := (Subtype.val ⁻¹' (T ∪ {v | v ∈ P.support}) : Set t.supp).toFinset
  let E := (extraSet T P t).toFinset
  let I := (contacts P t).image (fun i => P.getVert i.val)
  have sub : A.image Subtype.val ⊆ E.image Subtype.val ∪ I := by
    intro a h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    by_cases m : z.val ∈ P.support
    · obtain ⟨i,e,le⟩ := Walk.mem_support_iff_exists_getVert.mp m
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i,by omega⟩,
        mem_contacts.mpr (by change P.getVert i ∈ t.supp; rw [e]; exact z.property),e⟩)
    · have v : z.val ∈ T ∨ z.val ∈ P.support := by
        simpa only [A,Set.mem_toFinset,Set.mem_preimage,Set.mem_union,Set.mem_ofPred_eq] using hz
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,
        Set.mem_toFinset.mpr ⟨v.resolve_right m,m⟩,rfl⟩)
  have cost := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ Subtype.val_injective] at cost
  have hi : I.card ≤ (contacts P t).card := Finset.card_image_le
  change A.card ≤ 4
  by_cases markT : mark T P t
  · have c := thin markT
    have b : E.card ≤ 2 := extra_small P ne hx hy small t
    omega
  · have b : E = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      exact fun z hz => markT ⟨z,Set.mem_toFinset.mp hz⟩
    rw [b,Finset.card_empty] at cost
    omega

end
end Hobbs.Line
end FileUChildren

-- Hobbs.R2.UBase
section FileUBase
/-! Closed walk length with the circuit rank counted exactly. -/
open SimpleGraph
namespace Hobbs.Line
universe u
def Budget {V : Type u} (G : SimpleGraph V) (T : Set V) (p : ℕ) : Prop :=
  ∃ x, ∃ Q : G.Walk x x, (∀ i ∈ T, i ∈ Q.support) ∧
    2*Q.length + (p+2)*(size G+1-Nat.card V) ≤ 4*size G
end Hobbs.Line
end FileUBase

-- Hobbs.R2.UPath
section FileUPath
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {T : Set V}

theorem count_contacts (P : G.Walk x y) [Fintype (spare P).ConnectedComponent] :
    ∑ t, (contacts P t).card = P.length+1 := by
  simp only [contacts,Finset.card_filter,ConnectedComponent.mem_supp_iff]
  rw [Finset.sum_comm]
  simp [Index]

variable [Fintype V]
theorem path_edges (P : G.Walk x y) [Fintype (spare P).ConnectedComponent] (path : P.IsPath) :
    size G = P.length + ∑ t : (spare P).ConnectedComponent, Parts.edges t := by
  rw [Parts.count_edges,size_eq,size_eq]
  have d : (spare P).edgeFinset = G.edgeFinset \ P.edges.toFinset := by
    ext e
    rw [mem_edgeFinset,Finset.mem_sdiff,mem_edgeFinset,List.mem_toFinset,spare,
      edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_ofPred_eq]
  have sub : P.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (P.edges_subset_edgeSet (List.mem_toFinset.mp he))
  rw [d,add_comm,← Walk.length_edges,← List.toFinset_card_of_nodup path.edges_nodup,
    Finset.card_sdiff_add_card_eq_card sub]

theorem smaller (P : G.Walk x y) (path : P.IsPath) (ne : x ≠ y)
    (t : (spare P).ConnectedComponent) : Parts.edges t < size G := by
  let _ := Fintype.ofFinite (spare P).ConnectedComponent
  have a := Finset.single_le_sum (f := fun t : (spare P).ConnectedComponent => Parts.edges t)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  have b : 0 < P.length := by
    by_contra! h
    exact ne (by simpa using P.getVert_of_length_le h)
  have := path_edges P path
  omega

theorem path_rank (con : G.Connected) (P : G.Walk x y)
    [Fintype (spare P).ConnectedComponent] (path : P.IsPath) :
    size G + 1 - Nat.card V =
      ∑ t : (spare P).ConnectedComponent, (Parts.rank t + ((contacts P t).card - 1)) := by
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun t : (spare P).ConnectedComponent => fun _ => Parts.relation t)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Parts.count_vertices,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one] at eq
  have pos (t : (spare P).ConnectedComponent) (_ : t ∈ Finset.univ) :
      1 ≤ (contacts P t).card := Finset.card_pos.mpr (contacts_nonempty con P t)
  have le := Finset.sum_le_sum pos
  rw [count_contacts,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one] at le
  rw [Finset.sum_add_distrib,Finset.sum_tsub_distrib _ pos,count_contacts,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one,Nat.card_eq_fintype_card]
  have := path_edges P path
  omega

end
end Hobbs.Line
end FileUPath

-- Hobbs.R2.UInduction
section FileUInduction
/-! The induction is on the number of edges, across all finite vertex
types in a fixed universe. Every child uses a component subtype. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {T : Set V}

def Assemble : Prop :=
  ∀ {X : Type u} [Fintype X] {F : SimpleGraph X} [DecidableRel F.Adj] {A : Set X}
    {a b : X} {P : F.Walk a b} {f : X → X → ℕ} {p : ℕ}, Step A P f p →
    F.Connected → A.toFinset.card ≤ 4 → 2 ∣ p →
    (∀ t : (spare P).ConnectedComponent,
      Budget t.toSimpleGraph (Subtype.val ⁻¹' (A ∪ {v | v ∈ P.support})) p) → Budget F A p

theorem Assemble.budget (join : Assemble.{u}) {p : ℕ} (even : 2 ∣ p)
    [Fintype V] [DecidableRel G.Adj] {w : V → V → ℕ} (h : Rules G T w p)
    (con : G.Connected) (small : T.toFinset.card ≤ 4) : Budget G T p := by
  suffices claim : ∀ d, ∀ {X : Type u} [Fintype X] {F : SimpleGraph X} [DecidableRel F.Adj]
      {A : Set X} {f : X → X → ℕ}, size F < d → Rules F A f p →
      F.Connected → A.toFinset.card ≤ 4 → Budget F A p from
    claim (size G + 1) (by omega) h con small
  intro d
  induction d with
  | zero => intro X _ F _ A f bound; omega
  | succ d ih =>
    intro X _ F _ A f bound rules connected cap
    by_cases existsEdge : ∃ a b, F.Adj a b
    · obtain ⟨a,ha,b,hb,ne,P,path,long⟩ := rules.longest existsEdge
      have step : Step A P f p := ⟨rules,path,ha,hb,ne,long⟩
      apply join step connected cap even
      intro t
      have lim := step.contact_bound t
      have dec : size t.toSimpleGraph < d := by
        have lt := smaller P path ne t
        change size t.toSimpleGraph < size F at lt
        omega
      exact ih dec ((rules.peel P path ha hb long).component t) t.connected_toSimpleGraph
        (child_small P ne ha hb cap t lim.1 lim.2)
    obtain ⟨z⟩ := connected.nonempty
    have empty : size F = 0 := by
      rw [size_eq,Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      induction e using Sym2.inductionOn with
      | _ a b => exact existsEdge ⟨a,b,mem_edgeFinset.mp he⟩
    refine ⟨z,.nil,?_,?_⟩
    · intro a _
      obtain ⟨Q⟩ := connected.preconnected a z
      have eq : a = z := by
        by_contra diff
        obtain ⟨b,e,_⟩ := incident_of_ne Q diff
        exact existsEdge ⟨a,b,e⟩
      simp [eq]
    · have : Nonempty X := ⟨z⟩
      have lo : 0 < Nat.card X := Nat.card_pos
      rw [empty,show (0:ℕ)+1-Nat.card X = 0 by omega]
      simp

#print axioms Assemble.budget
end
end Hobbs.Line
end FileUInduction

-- Hobbs.R2.UApply
section FileUApply
open SimpleGraph
namespace Hobbs.Ring
open scoped Classical
open Parts
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n k p : ℕ} {C : Ring G n} {t : C.off.ConnectedComponent}

variable [Fintype V] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem terminals_card (t : C.off.ConnectedComponent) :
    ((Subtype.val ⁻¹' C.vertices : Set t.supp).toFinset.card) ≤ (C.attachments t).card := by
  have cover : (Subtype.val ⁻¹' C.vertices : Set t.supp).toFinset ⊆
      Finset.univ.image (atPort t) := by
    rintro ⟨a,ha⟩ h
    rw [Set.mem_toFinset,Set.mem_preimage] at h
    obtain ⟨i,hi⟩ := (show a ∈ C.vertices from h)
    exact Finset.mem_image.mpr ⟨⟨i,mem_attachments.mpr (hi.symm ▸ ha)⟩,
      Finset.mem_univ _,Subtype.ext hi⟩
  exact (Finset.card_le_card cover).trans
    (Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_coe]))

theorem RimRules.higher_tours (H : C.RimRules w p) (join : Line.Assemble.{u}) :
    C.HigherTours p := by
  intro t _ _ _ _ four _
  have h := H.line_rules.component t
  have ev := dvd_trans (by decide : 2 ∣ 4) H.four
  obtain ⟨x,Q,visit,bill⟩ := join.budget ev h t.connected_toSimpleGraph
    ((terminals_card t).trans four)
  exact ⟨x,Q,fun i => visit _ (C.vertex i.val : (atPort t i).val ∈ C.vertices),bill⟩

#print axioms RimRules.higher_tours
end
end Hobbs.Ring
end FileUApply

-- Hobbs.R2.UClose
section FileUClose
namespace Hobbs.Local
universe u

theorem of_assembly (join : Line.Assemble.{u}) : Statement.{u} := by
  apply of_tours
  intro X _ F _ w k hk H n C longest
  have four : 4 ∣ (2:ℕ)^k := pow_dvd_pow 2 (show 2 ≤ k by omega)
  exact (H.rim four longest).higher_tours join

#print axioms of_assembly
end Hobbs.Local
end FileUClose

-- Hobbs.R2.DConflict
section FileDConflict
/-! Shrink the contact sets of the components one by one. On a cycle
of conflicts, each component has two neighbours that have to be
retained. A pair of points suffices to distinguish both. -/

namespace Hobbs.Line
open scoped Classical
variable {S T U : Set ℕ} {x y a b : ℕ}

def Alternate (a b x y : ℕ) : Prop :=
  (a < x ∧ x < b ∧ b < y) ∨ (x < a ∧ a < y ∧ y < b)

def Conflict (S T : Set ℕ) : Prop := ∃ a ∈ S, ∃ b ∈ S, ∃ x ∈ T, ∃ y ∈ T, Alternate a b x y

theorem Conflict.flip (h : Conflict S T) : Conflict T S := by
  obtain ⟨a,ha,b,hb,x,hx,y,hy,k⟩ := h
  exact ⟨x,hx,y,hy,a,ha,b,hb,k.symm⟩

def Same (S : Set ℕ) (a b : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (x < a ∧ a < y ↔ x < b ∧ b < y)

theorem Same.refl (S : Set ℕ) (a : ℕ) : Same S a a := fun _ _ _ _ => Iff.rfl

theorem Same.symm (h : Same S a b) : Same S b a :=
  fun _ hx _ hy => (h _ hx _ hy).symm

theorem Same.trans {c : ℕ} (h : Same S a b) (k : Same S b c) : Same S a c :=
  fun _ hx _ hy => (h _ hx _ hy).trans (k _ hx _ hy)

theorem Conflict.split (h : Conflict S T) : ∃ a ∈ S, ∃ b ∈ S, ¬Same T a b := by
  obtain ⟨a,ha,b,hb,x,hx,y,hy,k⟩ := h
  refine ⟨a,ha,b,hb,fun eq => ?_⟩
  have := eq _ hx _ hy
  unfold Alternate at k
  omega

theorem split_conflict (lt : a < b) (ha : a ∉ T) (hb : b ∉ T) (h : ¬ Same T a b) :
    Conflict {a,b} T := by
  by_contra no
  apply h
  intro x hx y hy
  have miss : ¬ Alternate a b x y := fun alt => no ⟨a,by simp,b,by simp,x,hx,y,hy,alt⟩
  have xa : x ≠ a := fun e => ha (e ▸ hx)
  have xb : x ≠ b := fun e => hb (e ▸ hx)
  have ya : y ≠ a := fun e => ha (e ▸ hy)
  have yb : y ≠ b := fun e => hb (e ▸ hy)
  unfold Alternate at miss
  omega

theorem Conflict.double (h : Conflict S T) (k : Conflict S U) :
    ∃ a ∈ S, ∃ b ∈ S, ¬Same T a b ∧ ¬Same U a b := by
  obtain ⟨a,ha,b,hb,t⟩ := h.split
  obtain ⟨x,hx,y,hy,u⟩ := k.split
  by_cases ok : Same U a b
  · have r : ∃ c ∈ S, ¬Same U a c := by
      by_cases hx' : Same U a x
      · exact ⟨y,hy,fun hy' => u (hx'.symm.trans hy')⟩
      exact ⟨x,hx,hx'⟩
    obtain ⟨c,hc,d⟩ := r
    by_cases m : Same T a c
    · exact ⟨b,hb,c,hc,fun n => t (m.trans n.symm),fun n => d (ok.trans n)⟩
    exact ⟨a,ha,c,hc,m,d⟩
  exact ⟨a,ha,b,hb,t,ok⟩

theorem Conflict.shrink (h : Conflict S T) (k : Conflict S U)
    (d : ∀ a ∈ S, a ∉ T) (e : ∀ a ∈ S, a ∉ U) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ Conflict {a,b} T ∧ Conflict {a,b} U := by
  obtain ⟨a,ha,b,hb,t,u⟩ := h.double k
  rcases lt_trichotomy a b with ab|ab|ab
  · exact ⟨a,ha,b,hb,ab,split_conflict ab (d _ ha) (d _ hb) t,
      split_conflict ab (e _ ha) (e _ hb) u⟩
  · subst b
    exact (t (Same.refl T a)).elim
  · exact ⟨b,hb,a,ha,ab,split_conflict ab (d _ hb) (d _ ha) (fun m => t m.symm),
      split_conflict ab (e _ hb) (e _ ha) (fun m => u m.symm)⟩

theorem Conflict.pair {a b x y : ℕ} (h : Conflict {a,b} {x,y}) (ab : a < b) (xy : x < y) :
    Alternate a b x y := by
  obtain ⟨u,i,v,j,r,k,s,l,f⟩ := h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at i j k l
  unfold Alternate at f ⊢
  omega

theorem thin_cycle {n : ℕ} (A : Fin n → Set ℕ)
    (dis : ∀ i j, i ≠ j → ∀ x ∈ A i, x ∉ A j)
    (ne : ∀ i : Fin n, i ≠ nxt i) (link : ∀ i, Conflict (A i) (A (nxt i))) (K : Finset (Fin n)) :
    ∃ B : Fin n → Set ℕ, (∀ i, B i ⊆ A i) ∧ (∀ i, Conflict (B i) (B (nxt i))) ∧
      ∀ i ∈ K, ∃ a b, a < b ∧ B i = {a,b} := by
  induction K using Finset.induction_on with
  | empty => exact ⟨A,fun _ => Set.Subset.rfl,link,by simp⟩
  | @insert i K fresh ih =>
    obtain ⟨B,sub,h,thin⟩ := ih
    have before : i ≠ prv i := by
      intro eq
      exact ne i ((nxt_prv i).symm.trans (congrArg nxt eq.symm))
    have l : Conflict (B i) (B (prv i)) := by simpa using (h (prv i)).flip
    obtain ⟨a,ha,b,hb,ab,u,v⟩ := l.shrink (h i)
      (fun x h₁ h₂ => dis _ _ before x (sub _ h₁) (sub _ h₂))
      (fun x h₁ h₂ => dis _ _ (ne i) x (sub _ h₁) (sub _ h₂))
    let C := Function.update B i ({a,b} : Set ℕ)
    refine ⟨C,?_,?_,?_⟩
    · intro j
      by_cases e : j = i
      · subst j
        rw [show C _ = _ from Function.update_self ..]
        intro x hx
        rcases hx with rfl|rfl
        · exact sub _ ha
        exact sub _ hb
      · simpa [C,e] using sub j
    · intro j
      by_cases e : j = i
      · subst j
        simpa [C,(ne i).symm] using v
      by_cases f : nxt j = i
      · have r : j = prv i := by rw [← f,prv_nxt]
        rw [f]
        simp [C,r,before.symm,u.flip]
      simpa [C,e,f] using h j
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | k
      · exact ⟨a,b,ab,Function.update_self ..⟩
      have diff : j ≠ i := fun eq => fresh (eq ▸ k)
      simpa [C,diff] using thin j k

end Hobbs.Line
end FileDConflict

-- Hobbs.R2.DStaggerTrio
section FileDStaggerTrio
namespace Hobbs.Line.Detour
variable {p L : ℕ} {A B C : Detour}

set_option maxHeartbeats 150000 in
theorem Trio.impossible (ab : before A B) (bc : before B C) (ac : before A C)
    (u : Valid p L A) (v : Valid p L B) (w : Valid p L C)
    (s : Cross p A B) (t : Cross p B C) (r : Cross p A C)
    (h : Trio p A B C) (cap : 3*L < 4*p) : False := by
  let a := B.a-A.a
  let b := C.a-B.a
  let c := A.b-C.a
  let d := B.b-A.b
  let e := C.b-B.b
  have pos : A.a < B.a ∧ B.a < C.a ∧ C.a < A.b ∧ A.b < B.b ∧ B.b < C.b :=
    ⟨ab.1,bc.1,ac.2.1,ab.2.2,bc.2.2⟩
  have y : C.a-A.a = a+b := by unfold a b; omega
  have z : C.b-A.b = d+e := by unfold d e; omega
  have l : C.b-A.a = a+b+c+d+e := by unfold a b c d e; omega
  have m : B.b-C.a = c+d := by unfold c d; omega
  have n : A.b-B.a = b+c := by unfold b c; omega
  have x₁ : A.cost = a+b+c+A.len := by unfold cost a b c; omega
  have x₂ : B.cost = b+c+d+B.len := by unfold cost b c d; omega
  have x₃ : C.cost = c+d+e+C.len := by unfold cost c d e; omega
  let q := A.len+C.len+(C.a-A.a)+(C.b-A.b)
  let r' := A.len+B.len+C.len+a+c+e
  have ab1 : p < A.len+B.len+a+d := s.cycle
  have bc1 : p < B.len+C.len+b+e := t.cycle
  have all : A.len+B.len+C.len+b+d ≤ a+b+c+d+e := l ▸ h.all
  have tail : a+B.len+(c+d)+C.len ≤ a+b+c+d+e := by rw [← m,← l]; exact h.tail
  have head : A.len+(b+c)+B.len+e ≤ a+b+c+d+e := by rw [← n,← l]; exact h.head
  have cap' : 3*(a+b+c+d+e) < 4*p := by rw [← l]; have := w.stop; omega
  have qval : q = A.len+C.len+(a+b)+(d+e) := by rw [← y,← z]
  have rv : r' = A.len+B.len+C.len+a+c+e := rfl
  have hi := v.high
  have hq : p < q := r.cycle
  have hr : p < r' := h.high₂
  have tot : 4*p < B.cost+q+r' := by
    have hi1 := u.high
    have hi3 := w.high
    clear* - x₁ x₂ x₃ qval rv ab1 bc1 hi1 hi3
    omega
  have qlim : 3*(B.cost+q) < 8*p := by
    clear* - x₂ qval all cap'
    omega
  have rlim : 3*(B.cost+r') < 8*p := by
    clear* - x₂ rv tail head cap'
    omega
  have bsmall := v.gap (by omega)
  have qgap : q ≤ 2*p → 3*q < 4*p := h.gap₁
  have rgap : r' ≤ 2*p → 3*r' < 4*p := h.gap₂
  have sq := qgap (by omega)
  have sr := rgap (by omega)
  omega

end Hobbs.Line.Detour
end FileDStaggerTrio

-- Hobbs.R2.DColour
section FileDColour
namespace Hobbs.Line
open Detour
open scoped Classical
universe u
variable {ι : Type u} {p L : ℕ} {I : ι → Detour}

namespace Data
variable (D : Data p L I)
include D

theorem clear {i j k} (u : before (I i) (I j)) (v : before (I j) (I k)) :
    ¬ before (I i) (I k) := fun w => (D.trio i j k u v w).impossible u v w
  (D.good i) (D.good j) (D.good k) (D.cross i j u) (D.cross j k v) (D.cross i k w) D.cap

theorem inner {a b i j k} (act : before (I a) (I b)) (lt : inside (I a) (I j))
    (u : before (I i) (I j)) (v : before (I j) (I k)) : False := by
  have h := ((D.cross a b act).short act (D.good a) (D.good b) D.cap).1
  have := ((D.cross i j u).middle u v (D.good i) (D.good j) (D.good k)
    (D.cross j k v) D.cap)
  have := D.nest a j lt
  have := (D.good j).start
  have := (D.good a).eq_cost
  unfold inside at lt
  omega

noncomputable def side (I : ι → Detour) (a x : ι) : Bool :=
  decide (before (I a) (I x) ∨ (inside (I a) (I x) ∧ ∃ y, before (I y) (I x)))

theorem colours {a b i j} (act : before (I a) (I b))
    (least : ∀ x, (I a).a ≤ (I x).a) (h : before (I i) (I j)) :
    side I a i ≠ side I a j := by
  have l := least i
  have m := least j
  have := (D.good a).wide
  have := (D.good j).stop
  have := (D.cross i j h).wide h (D.good i) (D.good j)
  have cap := D.cap
  have key : (I i).a < (I a).b := by omega
  have other : (I j).a ≠ (I a).a := by unfold before at h; omega
  have distinct : (I j).b ≠ (I a).b := fun e => other (congrArg (fun x => (I x).a) (D.ends j a e))
  by_cases cross : before (I a) (I i)
  · have no := D.clear cross h
    have notin : ¬inside (I a) (I j) := by
      unfold before at h cross
      unfold inside
      omega
    simp [side,cross,no,notin]
  have no : ¬inside (I a) (I i) ∨ ¬∃ y, before (I y) (I i) := by
    by_cases r : inside (I a) (I i)
    · exact .inr (fun ⟨y,q⟩ => D.inner act r q h)
    exact .inl r
  have stop : (I i).b ≤ (I a).b := by
    by_cases e : (I i).a = (I a).a
    · rw [D.separate i a e]
    unfold before at cross
    omega
  have yes : before (I a) (I j) ∨ (inside (I a) (I j) ∧ ∃ y, before (I y) (I j)) := by
    rcases lt_or_gt_of_ne distinct with c | c
    · exact .inr ⟨⟨by omega,c⟩,i,h⟩
    · unfold before at h ⊢
      omega
  have neg : ¬ (before (I a) (I i) ∨ (inside (I a) (I i) ∧ ∃ y, before (I y) (I i))) :=
    fun r => (no.elim (fun u => u (r.resolve_left cross).1) (fun u => u (r.resolve_left cross).2))
  unfold side
  rw [decide_eq_true yes,decide_eq_false neg]
  decide

theorem colouring [Fintype ι] (next : ∀ i, ∃ j, before (I i) (I j) ∨ before (I j) (I i)) :
    ∃ c : ι → Bool, ∀ i j, before (I i) (I j) → c i ≠ c j := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨fun _ => false,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨a,_,least⟩ := Finset.exists_min_image Finset.univ (fun i => (I i).a)
      Finset.univ_nonempty
    have low := fun i => least i (Finset.mem_univ i)
    obtain ⟨b,h | h⟩ := next a
    · exact ⟨side I a,fun _ _ q => D.colours h low q⟩
    · exact (not_lt_of_ge (low b) h.1).elim

end Data
end Hobbs.Line
end FileDColour

-- Hobbs.R2.DSign
section FileDSign
/-! A cyclic two-colouring on each simple ring suffices. The rings need
not use compatible colours. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {ι : Type u} {G : SimpleGraph ι} {n : ℕ}

theorem even_of_paint (c : Fin n → Bool) (h : ∀ i, c i ≠ c (nxt i)) : n%2 = 0 := by
  let d := fun i => (c i).toNat
  have sum : (∑ i, (d i + d (nxt i))) = n := by
    have one (i) : d i + d (nxt i) = 1 := by
      unfold d
      have := h i
      cases a : c i <;> cases b : c (nxt i) <;> simp_all
    simp [one]
  rw [Finset.sum_add_distrib] at sum
  let perm : Equiv.Perm (Fin n) := ⟨nxt,prv,prv_nxt,nxt_prv⟩
  have eq : (∑ i, d (nxt i)) = ∑ i, d i := Equiv.sum_comp perm d
  rw [eq] at sum
  omega

theorem paint_of_rings (paint : ∀ {n}, (Y : Ring G n) →
    ∃ c : Fin n → Bool, ∀ i, c i ≠ c (nxt i)) :
    ∃ c : ι → Bool, ∀ ⦃i j⦄, G.Adj i j → c i ≠ c j := by
  have good (x) (P : G.Walk x x) : P.length % 2 = 0 := by
    by_contra bad
    have odd : P.length%2 = 1 := by omega
    let unit := fun (_ _ : ι) => 1
    have alt : route unit P % 2 = 1 := by simpa [route,unit] using odd
    obtain ⟨m,Y,_,_,bad⟩ := Chop.odd_ring unit (fun _ _ => rfl) P alt
    obtain ⟨c,h⟩ := paint Y
    have zero := even_of_paint c h
    simp [Ring.mass,unit,zero] at bad
  choose root hr using fun t : G.ConnectedComponent => t.nonempty_supp
  have ex (x : ι) : G.Reachable (root (G.connectedComponentMk x)) x :=
    ConnectedComponent.exact (hr _)
  let path := fun x => (ex x).some
  refine ⟨fun i => decide ((path i).length%2 = 1),fun i j adj eq => ?_⟩
  have same := ConnectedComponent.sound adj.reachable
  let P := ((path i).concat adj).copy (congrArg root same) rfl
  have ev := good _ (P.append (path j).reverse)
  unfold P at ev
  rw [Walk.length_append,Walk.length_copy,Walk.length_concat,Walk.length_reverse] at ev
  simp at eq
  omega

end Hobbs.Line
end FileDSign

-- Hobbs.R2.DAssign
section FileDAssign
/-! Colour the complete family of connected components. Each ring in
the conflict graph can use its own pair of contact points at each vertex. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
open Detour
universe u
variable {ι : Type u} {p L : ℕ}

def conflictGraph (A : ι → Set ℕ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ Conflict (A i) (A j)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.flip⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Admissible (p L : ℕ) (A : ι → Set ℕ) : Prop :=
  ∀ {n : ℕ} (t : Fin n → ι), Function.Injective t →
  ∀ a b : Fin n → ℕ, (∀ i, a i ∈ A (t i)) → (∀ i, b i ∈ A (t i)) → (∀ i, a i < b i) →
    ∃ I : Fin n → Detour, Data p L I ∧ ∀ i, (I i).a = a i ∧ (I i).b = b i

theorem Admissible.paint {A : ι → Set ℕ} (h : Admissible p L A)
    (dis : ∀ i j, i ≠ j → ∀ x ∈ A i, x ∉ A j) :
    ∃ c : ι → Bool, ∀ i j, i ≠ j → Conflict (A i) (A j) → c i ≠ c j := by
  suffices ∃ c : ι → Bool, ∀ ⦃i j⦄, (conflictGraph A).Adj i j → c i ≠ c j by
    obtain ⟨c,g⟩ := this
    exact ⟨c,fun _ _ ne f => g ⟨ne,f⟩⟩
  apply paint_of_rings
  intro n Y
  have ne : ∀ i : Fin n, i ≠ nxt i := fun i e => (Y.adj i).ne (congrArg Y.v e)
  obtain ⟨B,sub,links,thin⟩ := thin_cycle (A ∘ Y.v)
    (fun i j ne => dis _ _ (Y.inj.ne ne)) ne (fun i => (Y.adj i).2) Finset.univ
  choose a b lt eq using fun i => thin i (Finset.mem_univ i)
  have sel (i) : a i ∈ A (Y.v i) ∧ b i ∈ A (Y.v i) := by
    have u := sub i
    rw [eq] at u
    exact ⟨u (by simp),u (by simp)⟩
  obtain ⟨I,D,item⟩ := h Y.v Y.inj a b (fun i => (sel i).1) (fun i => (sel i).2) lt
  have step (i) : before (I i) (I (nxt i)) ∨ before (I (nxt i)) (I i) := by
    have u := links i
    rw [eq,eq] at u
    unfold before
    rw [(item i).1,(item i).2,(item (nxt i)).1,(item (nxt i)).2]
    exact u.pair (lt i) (lt _)
  obtain ⟨c,paint⟩ := D.colouring (fun i => ⟨_,step i⟩)
  refine ⟨c,fun i => ?_⟩
  rcases step i with left | right
  · exact paint _ _ left
  exact (paint _ _ right).symm

end Hobbs.Line
end FileDAssign

-- Hobbs.R2.DPlain
section FileDPlain
/-! The conflict relation on actual components has a two-colouring. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y : V} {P : G.Walk x y}
variable {w : V → V → ℕ} {p : ℕ} {s t : (spare P).ConnectedComponent} {i j : Index P}

def points (P : G.Walk x y) (w : V → V → ℕ) (t : (spare P).ConnectedComponent) : Set ℕ :=
  {z | ∃ i ∈ contacts P t, coord P w i = z}

def Cuts (P : G.Walk x y) (s t : (spare P).ConnectedComponent) : Prop :=
  ∃ i ∈ contacts P s, ∃ j ∈ contacts P s, ∃ a ∈ contacts P t, ∃ b ∈ contacts P t,
     i < a ∧ a < j ∧ j < b

def Apart (P : G.Walk x y) (s t : (spare P).ConnectedComponent) : Prop :=
  ¬ Cuts P s t ∧ ¬ Cuts P t s

def Surrounded (P : G.Walk x y) (s t : (spare P).ConnectedComponent) : Prop :=
  s ≠ t ∧ ∃ i ∈ contacts P s, ∃ j ∈ contacts P s, ∀ k ∈ contacts P t, i < k ∧ k < j

theorem Cuts.choices (h : Cuts P s t) :
    ∃ A B : Choice P, A.owner = s ∧ B.owner = t ∧ A.a < B.a ∧ B.a < A.b ∧ A.b < B.b := by
  obtain ⟨i,m,j,n,a,u,b,v,l,d,r⟩ := h
  obtain ⟨A,e,f,ha⟩ := contact_choice m n (l.trans d)
  obtain ⟨B,g,k,hb⟩ := contact_choice u v (d.trans r)
  exact ⟨A,B,ha,hb,by rw [e,f,g,k]; exact ⟨l,d,r⟩⟩

theorem Cuts.conflict (h : Cuts P s t) (hw : Weights w) :
    Conflict (points P w s) (points P w t) := by
  obtain ⟨i,m,j,n,a,u,b,v,l,d,r⟩ := h
  let f := coord_strict P hw
  exact ⟨_,⟨i,m,rfl⟩,_,⟨j,n,rfl⟩,_,⟨a,u,rfl⟩,_,⟨b,v,rfl⟩,.inl ⟨f l,f d,f r⟩⟩

variable [Fintype V] [DecidableRel G.Adj] (H : Step T P w p)
include H

theorem Step.admissible : Admissible p (route w P) (points P w) := by
  intro n t inj a b ha hb lt
  have pick (i) : ∃ A : Choice P, A.owner = t i ∧ coord P w A.a = a i ∧
      coord P w A.b = b i := by
    obtain ⟨x,u,hx⟩ := ha i
    obtain ⟨y,v,hy⟩ := hb i
    have d : x < y := (coord_strict P H.rules.hw).lt_iff_lt.mp (hx ▸ hy ▸ lt i)
    obtain ⟨A,e,f,r⟩ := contact_choice u v d
    exact ⟨A,r,by rw [e,hx],by rw [f,hy]⟩
  choose A owner eq using pick
  refine ⟨_,path_data P H.path (H.long H.hx H.hy) H.rules.sub (H.rules.leaf _ H.hx)
    (H.rules.leaf _ H.hy) H.rules.hw H.rules.hg H.rules.first H.cap A ?_,eq⟩
  exact fun i j e => inj (by rw [← owner,← owner]; exact e)

theorem Step.plain : ∃ c : (spare P).ConnectedComponent → Bool,
    ∀ s t, s ≠ t → c s = c t → Apart P s t := by
  have dis : ∀ s t, s ≠ t → ∀ a ∈ points P w s, a ∉ points P w t := by
    rintro s t ne _ ⟨i,m,rfl⟩ ⟨j,n,e⟩
    have := (coord_strict P H.rules.hw).injective e
    subst j
    exact ne (unique_contact m n)
  obtain ⟨c,g⟩ := Admissible.paint (Step.admissible H) dis
  exact ⟨c,fun s t ne e => ⟨fun h => g s t ne (h.conflict H.rules.hw) e,
    fun h => g t s ne.symm (h.conflict H.rules.hw) e.symm⟩⟩

theorem Step.cuts_long (ne : s ≠ t) (h : Cuts P s t) : p < route w P := by
  obtain ⟨A,B,ha,hb,u,v,z⟩ := h.choices
  have d : A.owner ≠ B.owner := by rw [ha,hb]; exact ne
  have h : Detour.before (A.item w) (B.item w) := by
    exact ⟨coord_strict P H.rules.hw u,coord_strict P H.rules.hw v,coord_strict P H.rules.hw z⟩
  have wide := (H.setting.cross d h).wide h (H.setting.valid A) (H.setting.valid B)
  change p < coord P w B.b - coord P w A.a at wide
  have := coord_le B.b H.rules.hw
  omega

end Hobbs.Line
end FileDPlain

-- Hobbs.R2.DFamily
section FileDFamily
/-! A single colour class is cut at contacts of the component with
leftmost endpoint. No other component can straddle a cut, and no
component in an inner gap has an extra terminal. -/

open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y : V}
  {P : G.Walk x y} {i j a b : Index P} {t : (spare P).ConnectedComponent}
  {S R : Finset (spare P).ConnectedComponent}

def Family (P : G.Walk x y) (T : Set V) (S : Finset (spare P).ConnectedComponent) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Apart P s t ∧ (Surrounded P s t → ¬mark T P t)

def Within (P : G.Walk x y) (S : Finset (spare P).ConnectedComponent) (i j : Index P) : Prop :=
  ∀ t ∈ S, ∀ k ∈ contacts P t, i ≤ k ∧ k ≤ j

theorem Family.subset (h : Family P T S) (sub : R ⊆ S) : Family P T R :=
  fun _ u _ v => h _ (sub u) _ (sub v)

theorem leftmost (con : G.Connected) (n : S.Nonempty) :
    ∃ t ∈ S, ∀ a, a ∈ contacts P t → (∀ b ∈ contacts P t, a ≤ b) →
      ∀ s ∈ S.erase t, ∀ k ∈ contacts P s, a < k := by
  let l := fun t => (contacts P t).min' (contacts_nonempty con P t)
  obtain ⟨t,m,low⟩ := Finset.exists_min_image S l n
  refine ⟨t,m,?_⟩
  intro a ha h s hs k hk
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hs
  have e : a ≤ l t := h _ ((contacts P t).min'_mem _)
  have f : l s ≤ k := (contacts P s).min'_le _ hk
  apply lt_of_le_of_ne (e.trans ((low s mem).trans f))
  exact fun eq => ne (unique_contact hk (eq ▸ ha))

theorem Family.divide (h : Family P T S) (ht : t ∈ S)
    (sub : R ⊆ S.erase t) (ha : a ∈ contacts P t) (hb : b ∈ contacts P t)
    (after : ∀ s ∈ R, ∀ k ∈ contacts P s, a < k) :
    ∃ L U : Finset (spare P).ConnectedComponent, L ⊆ R ∧ U ⊆ R ∧
      (∀ f : (spare P).ConnectedComponent → ℕ,
        (∑ s ∈ R, f s) = (∑ s ∈ L, f s) + ∑ s ∈ U, f s) ∧
      Within P L a b ∧ (∀ s ∈ L, ¬mark T P s) ∧
      (∀ s ∈ R, mark T P s → s ∈ U) ∧
      (∀ s ∈ U, ∀ k ∈ contacts P s, b < k) := by
  let below (s) := ∃ k ∈ contacts P s, k < b
  let L := R.filter below
  let U := R.filter (fun s => ¬below s)
  have low (s) (hs : s ∈ L) (k) (hk : k ∈ contacts P s) : a < k ∧ k < b := by
    obtain ⟨sr,q,hq,lt⟩ := Finset.mem_filter.mp hs
    obtain ⟨ne,ms⟩ := Finset.mem_erase.mp (sub sr)
    have nk : k ≠ b := fun eq => ne (unique_contact hk (eq.symm ▸ hb))
    refine ⟨after s sr k hk,lt_of_not_ge ?_⟩
    intro ge
    exact (h t ht s ms ne.symm).1.1
      ⟨a,ha,b,hb,q,hq,k,hk,after s sr q hq,lt,lt_of_le_of_ne ge nk.symm⟩
  have clear (s) (hs : s ∈ L) : ¬mark T P s := by
    obtain ⟨ne,ms⟩ := Finset.mem_erase.mp (sub (Finset.mem_filter.mp hs).1)
    exact (h t ht s ms ne.symm).2 ⟨ne.symm,a,ha,b,hb,low s hs⟩
  refine ⟨L,U,Finset.filter_subset _ _,Finset.filter_subset _ _,?_,?_,clear,?_,?_⟩
  · intro f
    exact (Finset.sum_filter_add_sum_filter_not R below f).symm
  · intro s hs k hk
    exact ⟨(low s hs k hk).1.le,(low s hs k hk).2.le⟩
  · intro s hs m
    exact Finset.mem_filter.mpr ⟨hs,fun e => clear s (Finset.mem_filter.mpr ⟨hs,e⟩) m⟩
  · intro s hs k hk
    obtain ⟨sr,no⟩ := Finset.mem_filter.mp hs
    have ne := (Finset.mem_erase.mp (sub sr)).1
    exact lt_of_le_of_ne (le_of_not_gt (fun lt => no ⟨k,hk,lt⟩))
      (fun eq => ne (unique_contact hk (eq ▸ hb)))

theorem Within.restrict (h : Within P S i j) (sub : R ⊆ S)
    (after : ∀ s ∈ R, ∀ k ∈ contacts P s, b < k) : Within P R b j :=
  fun s hs k hk => ⟨(after s hs k hk).le,(h s (sub hs) k hk).2⟩

end Hobbs.Line
end FileDFamily

-- Hobbs.R2.DUnit
section FileDUnit
/-! A component bill separates a walk used on the exterior from the
simple paths used on the adjacent inner gaps of the spine. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {P : G.Walk x y}

abbrev pt (P : G.Walk x y) (i : Index P) := P.getVert i.val

def Visits (P : G.Walk x y) (T : Set V) (t : (spare P).ConnectedComponent)
    {a b : V} (U : (spare P).Walk a b) : Prop :=
  ∀ z ∈ extraSet T P t, z.val ∈ U.support

noncomputable def due (P : G.Walk x y) (p : ℕ) (t : (spare P).ConnectedComponent) :=
  (p+2) * (Parts.rank t + ((contacts P t).card - 1))

noncomputable def credit (P : G.Walk x y) (t : (spare P).ConnectedComponent) := 4*Parts.edges t

inductive Ticket (P : G.Walk x y) (T : Set V) (p : ℕ)
    (t : (spare P).ConnectedComponent) : Prop
  | one (a : Index P) (eq : contacts P t = {a})
      (U : (spare P).Walk (pt P a) (pt P a)) (cover : Visits P T t U)
      (bill : 2*U.length + (p+2)*Parts.rank t ≤ 4*Parts.edges t)
  | two (a b : Index P) (eq : contacts P t = {a,b}) (lt : a < b)
      (U A : (spare P).Walk (pt P a) (pt P b)) (cover : Visits P T t U)
      (path : A.IsPath)
      (bill : 2*(U.length+A.length) + (p+2)*Parts.rank t ≤ 4*Parts.edges t)
  | three (a m b : Index P) (eq : contacts P t = {a,m,b}) (l : a < m) (r : m < b)
      (U : (spare P).Walk (pt P a) (pt P b))
      (A : (spare P).Walk (pt P a) (pt P m)) (B : (spare P).Walk (pt P m) (pt P b))
      (cover : Visits P T t U) (left : A.IsPath) (right : B.IsPath)
      (bill : 2*(U.length+A.length+B.length) + (p+2)*Parts.rank t ≤ 4*Parts.edges t)

end Hobbs.Line
end FileDUnit

-- Hobbs.R2.DWalkBill
section FileDWalkBill
/-! Walks on one side of the spine use only their allotted components.
A simple path in a different component pays for one inner gap, since a
closed walk with any simple edge occurrence contains a genuine ring. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y a b c : V}
  {P : G.Walk x y} {w : V → V → ℕ} {p : ℕ}
  {i j k : Index P} {s t : (spare P).ConnectedComponent}
  {S R : Finset (spare P).ConnectedComponent}

def Uses (P : G.Walk x y) (S : Finset (spare P).ConnectedComponent)
    {a b} (W : G.Walk a b) : Prop :=
  ∀ u v, s(u,v) ∈ W.edges → (spare P).Adj u v → (spare P).connectedComponentMk u ∈ S

theorem Uses.mono {W : G.Walk a b} (h : Uses P S W) (sub : S ⊆ R) : Uses P R W :=
  fun _ _ e adj => sub (h _ _ e adj)

theorem Uses.append {W : G.Walk a b} {Q : G.Walk b c} (h : Uses P S W) (k : Uses P S Q) :
    Uses P S (W.append Q) := by
  intro u v e f
  rw [Walk.edges_append,List.mem_append] at e
  exact e.elim (fun m => h _ _ m f) (fun m => k _ _ m f)

theorem component_uses (hi : i ∈ contacts P t) (ts : t ∈ S)
    (U : (spare P).Walk (pt P i) b) : Uses P S (U.mapLe (spare_le P)) := by
  intro u v e _
  rw [Walk.edges_mapLe_eq_edges] at e
  obtain ⟨W,_⟩ := U.mem_support_iff_exists_append.mp (U.fst_mem_support_of_mem_edges e)
  have eq := ConnectedComponent.sound W.reachable.symm
  rw [eq,(t.mem_supp_iff _).mp (mem_contacts.mp hi)]
  exact ts

theorem direct (P : G.Walk x y) {i j : Index P} (ij : i ≤ j)
    (S : Finset (spare P).ConnectedComponent) :
    ∃ W : G.Walk (pt P i) (pt P j), Uses P S W ∧ W.length = j.val - i.val := by
  have stop : (P.drop i.val).getVert (j.val-i.val) = P.getVert j.val := by
    rw [Walk.drop_getVert,Nat.add_sub_of_le ij]
  let U := (P.drop i.val).take (j.val-i.val)
  refine ⟨U.copy rfl stop,?_,by rw [Walk.length_copy]; exact segment_length i j⟩
  intro u v e f
  rw [Walk.edges_copy] at e
  unfold U at e
  rw [Walk.edges_take,Walk.edges_drop] at e
  exact ((deleteEdges_adj.mp f).2 (List.mem_of_mem_drop (List.mem_of_mem_take e))).elim

theorem Uses.girth {W : G.Walk (pt P i) (pt P j)} (h : Uses P S W)
    (path : P.IsPath) (hw : Weights w) (hg : High G w p) (even : 2 ∣ p)
    (hi : i ∈ contacts P t) (lt : i < j) (no : t ∉ S)
    (A : (spare P).Walk (pt P i) (pt P j)) (simple : A.IsPath) :
    p+2 ≤ 2*(W.length + A.length) := by
  have ne : pt P i ≠ pt P j := fun eq => lt.ne (injective path eq)
  obtain ⟨u,adj,mem⟩ : ∃ u, (spare P).Adj (pt P i) u ∧ s(pt P i,u) ∈ A.edges := by
    have first {a b} (L : (spare P).Walk a b) (d : a ≠ b) :
        ∃ u, (spare P).Adj a u ∧ s(a,u) ∈ L.edges := by
      cases L with
      | nil => exact (d rfl).elim
      | cons e _ => exact ⟨_,e,by simp⟩
    exact first A ne
  let f := s(pt P i,u)
  have missing : f ∉ W.edges := fun e => no (by
    rw [← (t.mem_supp_iff _).mp (mem_contacts.mp hi)]
    exact h _ _ e adj)
  have once : A.edges.count f = 1 := by
    have := List.count_pos_iff.mpr (show f ∈ A.edges from mem)
    have := List.nodup_iff_count_le_one.mp simple.edges_nodup f
    omega
  let L : Boundary.Loop G := ⟨_,W.append (A.mapLe (spare_le P)).reverse⟩
  have one : Boundary.mult L f = 1 := by
    dsimp [Boundary.mult,L]
    rw [Walk.edges_append,List.count_append,Walk.edges_reverse,Walk.edges_mapLe_eq_edges,
      List.count_reverse,List.count_eq_zero.mpr missing,once]
  obtain ⟨m,Y,lim⟩ := Boundary.ring_of_once L f one
  change m ≤ (W.append _).length at lim
  rw [Walk.length_append,Walk.length_reverse] at lim
  have len : (A.mapLe (spare_le P)).length = A.length := Walk.length_map _ _
  have := hg Y
  have := (Y.mass_bounds w hw).2
  omega

def Journey (P : G.Walk x y) (T : Set V) (p : ℕ)
    (S : Finset (spare P).ConnectedComponent) (i j : Index P) : Prop :=
  ∃ W : G.Walk (pt P i) (pt P j), Uses P S W ∧
    (∀ t ∈ S, ∀ z ∈ extraSet T P t, z.val ∈ W.support) ∧
    2*W.length + (∑ t ∈ S, due P p t) ≤ 2*(j.val-i.val) + ∑ t ∈ S, credit P t

theorem Journey.nil (P : G.Walk x y) (T : Set V) (p : ℕ) {i j : Index P} (le : i ≤ j) :
    Journey P T p ∅ i j := by
  obtain ⟨W,u,r⟩ := direct P le ∅
  exact ⟨W,u,by simp,by simp [r]⟩

theorem Journey.gap (h : Journey P T p S i j)
    (path : P.IsPath) (hw : Weights w) (hg : High G w p) (even : 2 ∣ p)
    (hi : i ∈ contacts P t) (lt : i < j) (no : t ∉ S)
    (A : (spare P).Walk (pt P i) (pt P j)) (simple : A.IsPath) :
    p + 2 + (∑ t ∈ S, due P p t) ≤
      2*(j.val-i.val)+2*A.length + ∑ t ∈ S, credit P t := by
  obtain ⟨W,u,_,bill⟩ := h
  have := u.girth path hw hg even hi lt no A simple
  omega

end Hobbs.Line
end FileDWalkBill

-- Hobbs.R2.DExtend
section FileDExtend
/-! Extending an exterior walk by a component and an initial segment
of the spine. Components omitted during this step have no terminals
away from the spine. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y : V}
  {P : G.Walk x y} {w : V → V → ℕ} {p : ℕ}
  {i j a b : Index P} {t : (spare P).ConnectedComponent}
  {S R : Finset (spare P).ConnectedComponent}

theorem Journey.enter (tail : Journey P T p R b j)
    (ts : t ∈ S) (sub : R ⊆ S) (ia : i ≤ a) (ab : a ≤ b) (bj : b ≤ j)
    (ha : a ∈ contacts P t)
    (U : (spare P).Walk (pt P a) (pt P b)) (cover : Visits P T t U)
    (keep : ∀ s ∈ S, mark T P s → s = t ∨ s ∈ R)
    (bill : 2*U.length + (∑ s ∈ S, due P p s) + (∑ s ∈ R, credit P s) ≤
      2*(b.val-a.val) + (∑ s ∈ S, credit P s) + ∑ s ∈ R, due P p s) :
    Journey P T p S i j := by
  obtain ⟨X,free,len⟩ := direct P ia S
  obtain ⟨Y,uses,vis,bound⟩ := tail
  let W := U.mapLe (spare_le P)
  refine ⟨X.append (W.append Y),free.append ((component_uses ha ts U).append (uses.mono sub)),
    ?_,?_⟩
  · intro s hs z hz
    rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    apply Or.inr
    rcases keep s hs ⟨z,hz⟩ with rfl | mem
    · left
      unfold W
      rw [Walk.support_mapLe_eq_support]
      exact cover z hz
    · exact .inr (vis s mem z hz)
  · have eq : W.length = U.length := Walk.length_map _ _
    rw [Walk.length_append,Walk.length_append,eq,len]
    have l : i.val ≤ a.val := ia
    have u : a.val ≤ b.val := ab
    have r : b.val ≤ j.val := bj
    omega

end Hobbs.Line
end FileDExtend

-- Hobbs.R2.DSide
section FileDSide
/-! Induction for one side of the spine. The induction hypotheses are
used on the inner gaps and again on the remaining suffix. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y : V}
  {P : G.Walk x y} {w : V → V → ℕ} {p : ℕ}
  {i j a b m : Index P} {t : (spare P).ConnectedComponent}
  {S R : Finset (spare P).ConnectedComponent}

theorem drop_subset {α : Type*} [DecidableEq α] {S R : Finset α} {t : α}
    (sub : R ⊆ S.erase t) : R ⊆ S := sub.trans (Finset.erase_subset ..)

theorem drop_excludes {α : Type*} [DecidableEq α] {S R : Finset α} {t : α}
    (sub : R ⊆ S.erase t) : t ∉ R :=
  fun ht => (Finset.mem_erase.mp (sub ht)).1 rfl

theorem keep_tail (S : Finset (spare P).ConnectedComponent)
    (keep : ∀ s ∈ S.erase t, mark T P s → s ∈ R) :
    ∀ s ∈ S, mark T P s → s = t ∨ s ∈ R := by
  intro s hs m
  by_cases e : s = t
  · exact .inl e
  exact .inr (keep s (Finset.mem_erase.mpr ⟨e,hs⟩) m)

theorem sum_head (ht : t ∈ S) (f : (spare P).ConnectedComponent → ℕ) :
    (∑ s ∈ S, f s) = f t + ∑ s ∈ S.erase t, f s :=
  (Finset.add_sum_erase _ _ ht).symm

variable [Fintype V] [DecidableRel G.Adj]

structure Side (T : Set V) (P : G.Walk x y) (w : V → V → ℕ) (p : ℕ)
    (S : Finset (spare P).ConnectedComponent) (t : (spare P).ConnectedComponent)
    (i j : Index P) : Prop where
  step : Step T P w p
  even : 2 ∣ p
  family : Family P T S
  range : Within P S i j
  member : t ∈ S
  least : ∀ a, a ∈ contacts P t → (∀ b ∈ contacts P t, a ≤ b) →
      ∀ s ∈ S.erase t, ∀ k ∈ contacts P s, a < k
  recurse : ∀ R ⊆ S.erase t, ∀ a b, a ≤ b → Within P R a b → Journey P T p R a b

namespace Side
variable (H : Side T P w p S t i j)
include H

theorem suffix (sub : R ⊆ S.erase t) (hb : b ∈ contacts P t)
    (after : ∀ s ∈ R, ∀ k ∈ contacts P s, b < k) : Journey P T p R b j :=
  H.recurse R sub b j (H.range t H.member b hb).2 (H.range.restrict (drop_subset sub) after)

theorem gap (sub : R ⊆ S.erase t) (ha : a ∈ contacts P t)
    (ab : a < b) (span : Within P R a b)
    (A : (spare P).Walk (pt P a) (pt P b)) (simple : A.IsPath) :
    p + 2 + (∑ s ∈ R, due P p s) ≤
      2*(b.val-a.val)+2*A.length + ∑ s ∈ R, credit P s := by
  have h := H.step
  exact (H.recurse R sub a b ab.le span).gap h.path h.rules.hw h.rules.hg H.even
    ha ab (drop_excludes sub) A simple

theorem one (eq : contacts P t = {a})
    (U : (spare P).Walk (pt P a) (pt P a)) (cover : Visits P T t U)
    (bill : 2*U.length + (p+2)*Parts.rank t ≤ 4*Parts.edges t) : Journey P T p S i j := by
  have ha : a ∈ contacts P t := by simp [eq]
  have first : ∀ b ∈ contacts P t, a ≤ b := by simp [eq]
  have tail := H.suffix (Finset.Subset.refl _) ha (H.least a ha first)
  have range := H.range t H.member a ha
  refine tail.enter H.member (Finset.erase_subset ..) range.1 le_rfl range.2 ha U cover
    (keep_tail _ (fun _ hs _ => hs)) ?_
  rw [sum_head H.member (due P p),sum_head H.member (credit P)]
  have d : due P p t = (p+2)*Parts.rank t := by simp [due,eq]
  have c : credit P t = 4*Parts.edges t := rfl
  omega

theorem two (eq : contacts P t = {a,b}) (lt : a < b)
    (U A : (spare P).Walk (pt P a) (pt P b)) (cover : Visits P T t U) (path : A.IsPath)
    (bill : 2*(U.length+A.length) + (p+2)*Parts.rank t ≤ 4*Parts.edges t) :
    Journey P T p S i j := by
  have ha : a ∈ contacts P t := by simp [eq]
  have hb : b ∈ contacts P t := by simp [eq]
  have first : ∀ k ∈ contacts P t, a ≤ k := by simp [eq,lt.le]
  obtain ⟨L,R,ls,rs,sum,span,_,vis,after⟩ := H.family.divide H.member
    (Finset.Subset.refl _) ha hb (H.least a ha first)
  have tail := H.suffix rs hb after
  have inner := H.gap ls ha lt span A path
  refine tail.enter H.member (drop_subset rs) (H.range _ H.member _ ha).1 lt.le
    (H.range _ H.member _ hb).2 ha U cover (keep_tail _ vis) ?_
  rw [sum_head H.member (due P p),sum_head H.member (credit P),sum,sum]
  have c : credit P t = 4*Parts.edges t := rfl
  have d : due P p t = (p+2)*Parts.rank t + (p+2) := by
    rw [due,eq,Finset.card_pair lt.ne,Nat.mul_add]
    simp
  omega

end Side
end Hobbs.Line
end FileDSide

-- Hobbs.R2.DThird
section FileDThird
/-! There are two inner intervals at a component with three contacts.
Each is paid independently. The walk on the exterior passes straight
between the extreme contacts. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y : V}
  {P : G.Walk x y} {w : V → V → ℕ} {p : ℕ}
  {i j a b m : Index P} {t : (spare P).ConnectedComponent}
  {S : Finset (spare P).ConnectedComponent}
variable [Fintype V] [DecidableRel G.Adj]

theorem Side.three (H : Side T P w p S t i j)
    (eq : contacts P t = {a,m,b}) (l : a < m) (r : m < b)
    (U : (spare P).Walk (pt P a) (pt P b))
    (A : (spare P).Walk (pt P a) (pt P m)) (B : (spare P).Walk (pt P m) (pt P b))
    (cover : Visits P T t U) (left : A.IsPath) (right : B.IsPath)
    (bill : 2*(U.length+A.length+B.length) + (p+2)*Parts.rank t ≤ 4*Parts.edges t) :
    Journey P T p S i j := by
  have ha : a ∈ contacts P t := by simp [eq]
  have hm : m ∈ contacts P t := by simp [eq]
  have hb : b ∈ contacts P t := by simp [eq]
  have ab := l.trans r
  have first : ∀ k ∈ contacts P t, a ≤ k := by simp [eq,l.le,ab.le]
  obtain ⟨L,R,ls,rs,sum,span,_,vis,after⟩ := H.family.divide H.member
    (Finset.Subset.refl _) ha hm (H.least a ha first)
  obtain ⟨M,N,mr,nr,total,range,_,pass,last⟩ := H.family.divide H.member rs hm hb after
  have tail := H.suffix (nr.trans rs) hb last
  have leftgap := H.gap ls ha l span A left
  have rightgap := H.gap (mr.trans rs) hm r range B right
  refine tail.enter H.member (drop_subset (nr.trans rs)) (H.range _ H.member _ ha).1 ab.le
    (H.range _ H.member _ hb).2 ha U cover
    (keep_tail _ (fun s hs mark => pass _ (vis s hs mark) mark)) ?_
  rw [sum_head H.member (due P p),sum_head H.member (credit P),sum,sum,total,total]
  have c : credit P t = 4*Parts.edges t := rfl
  have d : due P p t = (p+2)*Parts.rank t + (p+2)*2 := by
    rw [due,eq,Finset.card_insert_of_notMem (by simp [l.ne,ab.ne]),Finset.card_pair r.ne,Nat.mul_add]
  have h₁ : a.val < m.val := l
  have h₂ : m.val < b.val := r
  omega

theorem Step.journey (H : Step T P w p) (con : G.Connected) (even : 2 ∣ p)
    (units : ∀ t, Ticket P T p t) (family : Family P T S) (le : i ≤ j)
    (range : Within P S i j) : Journey P T p S i j := by
  induction S using Finset.strongInductionOn generalizing i j with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|non
    · subst S
      exact Journey.nil _ _ _ le
    obtain ⟨t,ht,first⟩ := leftmost con non
    have D : Side T P w p S t i j := by
      refine ⟨H,even,family,range,ht,first,?_⟩
      intro R sub a b ab arr
      exact ih R (Finset.ssubset_of_subset_of_ssubset sub (Finset.erase_ssubset ht))
        (family.subset (drop_subset sub)) ab arr
    cases units t with
    | one a eq U cover bill => exact D.one eq U cover bill
    | two a b eq lt U A cover path bill => exact D.two eq lt U A cover path bill
    | three a m b eq l r U A B cover left right bill =>
      exact D.three eq l r U A B cover left right bill

end Hobbs.Line
end FileDThird

-- Hobbs.R2.KMark
section FileKMark
/-! Extending a track on the spine to a marked terminal. The last
part lies in a component disjoint from every detour used by the track. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y z : V} {w : V → V → ℕ}
variable {p : ℕ}

variable {P : G.Walk x y} {i t : Index P} {d n : ℕ}
variable {S : Index P → Prop} {R : (spare P).ConnectedComponent → Prop}

theorem avoid_track [Fintype V] [DecidableRel G.Adj] (H : Setting P w p)
    (out : z ∉ P.support) (rt : (spare P).Reachable z (P.getVert t.val))
    (A : Track P w i t d n S R) (avoid : ¬ R ((spare P).connectedComponentMk z)) :
    ∃ W : G.Walk (P.getVert i.val) z, W.IsPath ∧ d ≤ route w W := by
  obtain ⟨U,hu,cu,_,ms⟩ := A
  obtain ⟨Q,hq⟩ := rt.symm.exists_isPath
  let V' := Q.mapLe (spare_le P)
  have hv : V'.IsPath := Walk.IsPath.mapLe _ hq
  refine ⟨U.append V',safe_append hu hv ?_,?_⟩
  · intro v u m
    have q : v ∈ Q.support := by simpa [V',Walk.mapLe,Walk.support_map] using m
    by_cases on' : ∃ i : Index P, P.getVert i.val = v
    · obtain ⟨l,rfl⟩ := on'
      have step := end_of_unique Q hq q (fun _ _ => spare_unique H.path H.sub H.leafX H.leafY l)
      exact step.resolve_right (fun e => out (e ▸ in_index P l))
    · obtain ⟨_,B,_⟩ := Q.mem_support_iff_exists_append.mp q
      have r := (ms _ u).2 (not_exists.mp on')
      exact (avoid ((ConnectedComponent.sound B.reachable) ▸ r)).elim
  · rw [route_append,cu]
    omega

variable [Fintype V] [DecidableRel G.Adj]

namespace Setting
variable (H : Setting P w p)
include H

theorem start_track (A : Choice P) :
    Track P w 0 A.b (coord P w A.a + route w A.walk) (A.a.val + A.walk.length)
      (fun i => i ≤ A.a ∨ i = A.b) (fun t => t = A.owner) := by
  have tr := (line_track H.path w (Fin.zero_le A.a)).append (H.detour A)
    (by rintro i l (rfl|rfl); exact rfl; exact (A.lt.not_ge l.2).elim)
    (fun _ bad _ => bad)
  simp only [coord_start,Nat.sub_zero,Fin.val_zero] at tr
  obtain ⟨Q,hq,eq,len,mark⟩ := tr
  refine ⟨Q,hq,eq,len,fun v hv => ⟨?_,?_⟩⟩
  · intro i e
    rcases (mark _ hv).1 i e with ok|(eq|eq)
    · exact .inl ok.2
    · exact .inl eq.le
    · exact .inr eq
  · exact fun m => ((mark _ hv).2 m).resolve_left id

theorem end_track (A : Choice P) :
    Track P w (Fin.last _) A.a
      ((route w P - coord P w A.b) + route w A.walk)
      ((P.length - A.b.val) + A.walk.length)
      (fun i => A.b ≤ i ∨ i = A.a) (fun t => t = A.owner) := by
  have tr := ((line_track H.path w (Fin.le_last A.b)).reverse H.hw).append
    ((H.detour A).reverse H.hw)
    (by rintro i l (rfl|rfl); exact (A.lt.not_ge l.1).elim; exact rfl)
    (fun _ bad _ => bad)
  simp only [coord_end,Fin.val_last] at tr
  obtain ⟨Q,hq,eq,len,mark⟩ := tr
  refine ⟨Q,hq,eq,len,fun v hv => ⟨?_,?_⟩⟩
  · intro i e
    rcases (mark _ hv).1 i e with ok|(eq|eq)
    · exact .inl ok.1
    · exact .inr eq
    · exact .inl eq.ge
  · exact fun m => ((mark _ hv).2 m).resolve_left id

end Setting

namespace Rules
variable (h : Rules G T w p)
include h

theorem setting (P : G.Walk x y) (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T)
    (long : Long T w P) : Setting P w p :=
  ⟨path,long hx hy,h.sub,h.leaf x hx,h.leaf y hy,h.hw,h.hg,h.first⟩

omit h in
theorem marked_route (H : Setting P w p) (hx : x ∈ T) (long : Long T w P) (hz : z ∈ T)
    (out : z ∉ P.support) (rt : (spare P).Reachable z (P.getVert t.val))
    (A : Track P w 0 t d n S R) (avoid : ¬ R ((spare P).connectedComponentMk z)) :
    d ≤ route w P := by
  obtain ⟨Q,q,b⟩ := avoid_track H out rt A avoid
  have v := long hx hz (Q.copy (by simp) rfl) (Walk.IsPath.mk' (by
    rw [Walk.support_copy]; exact q.support_nodup))
  rw [route_copy] at v
  exact b.trans v

theorem marked_pair (H : Setting P w p) (ne : x ≠ y) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (out : z ∉ P.support) (rt : (spare P).Reachable z (P.getVert t.val))
    {e m : ℕ} {U : Index P → Prop} {W : (spare P).ConnectedComponent → Prop}
    (A : Track P w 0 t d n S R) (B : Track P w (Fin.last _) t e m U W)
    (avoid : ¬ R ((spare P).connectedComponentMk z))
    (miss : ¬ W ((spare P).connectedComponentMk z)) :
    3 * (route w P + d + e) < 8*p := by
  obtain ⟨Q,q,b⟩ := avoid_track H out rt A avoid
  obtain ⟨L,l,c⟩ := avoid_track H out rt B miss
  have yz : y ≠ z := fun eq => out (eq ▸ P.end_mem_support)
  have zx : z ≠ x := fun eq => out (eq.symm ▸ P.start_mem_support)
  have q' : (Q.copy (show P.getVert (0 : Index P).val = x by simp) rfl).IsPath :=
    Walk.IsPath.mk' (by rw [Walk.support_copy]; exact q.support_nodup)
  have l' : (L.copy (show P.getVert (Fin.last P.length).val = y by simp) rfl).IsPath :=
    Walk.IsPath.mk' (by rw [Walk.support_copy]; exact l.support_nodup)
  have total := h.triple hx hy hz ne yz zx P _ _ H.path l' q'.reverse
  rw [route_reverse h.hw,route_copy,route_copy] at total
  omega

end Rules
end Hobbs.Line
end FileKMark

-- Hobbs.R2.KGap
section FileKGap
/-! Numerical consequences of the staggered detours at a marked
terminal. Adding the two separate cycle inequalities and the crossed
one gives the bound needed on either outside interval. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y z : V} {w : V → V → ℕ}
variable {p : ℕ}

structure Gap (a b c d u v p L : ℕ) : Prop where
  ab : a < b
  bc : b < c
  cd : c < d
  le : d ≤ L
  highA : p < c-a+u
  highB : p < d-b+v
  high : p < u+v+(b-a)+(d-c)
  step : u+v ≤ (b-a)+(d-c)

namespace Gap
variable {a b c d u v p L t : ℕ} (h : Gap a b c d u v p L)
include h

theorem beyond : p < L := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := h
  omega

theorem outside : 3*p < 2*(L+u+v) := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := h
  omega

theorem middle (lo : b < t) (hi : t < c)
    (bad : 3 * (L + (b + v + (d-t)) + (L-c + u + (t-a))) < 8*p) : False := by
  linarith only [bad,h.beyond,h.high,Nat.sub_add_cancel h.ab.le,
    Nat.sub_add_cancel h.cd.le,Nat.sub_add_cancel (hi.trans h.cd).le,
    Nat.sub_add_cancel (h.ab.trans lo).le,Nat.sub_add_cancel (h.cd.le.trans h.le)]

theorem left (lo : a < t) (hi : t < b)
    (bad : 3 * (L + (a + u + (d-c) + v + (b-t)) +
      (L-d + v + (c-b) + u + (t-a))) < 8*p) : False := by
  linarith only [bad,h.outside,Nat.sub_add_cancel h.cd.le,
    Nat.sub_add_cancel h.bc.le,Nat.sub_add_cancel lo.le,Nat.sub_add_cancel hi.le,
    Nat.sub_add_cancel h.le]

theorem right (lo : c < t) (hi : t < d)
    (bad : 3 * (L + (a + u + (c-b) + v + (d-t)) +
      (L-d + v + (b-a) + u + (t-c))) < 8*p) : False := by
  linarith only [bad,h.outside,Nat.sub_add_cancel h.bc.le,
    Nat.sub_add_cancel h.ab.le,Nat.sub_add_cancel lo.le,Nat.sub_add_cancel hi.le,
    Nat.sub_add_cancel h.le]
end Gap

theorem Choice.distinct (P : G.Walk x y) (path : P.IsPath) (A : Choice P) : x ≠ y := by
  intro eq
  have len := path.getVert_injOn (show 0 ≤ P.length by omega)
    (show P.length ≤ P.length by omega) (by simp [eq])
  have lt : A.a.val < A.b.val := A.lt
  have := A.b.isLt
  omega

theorem Setting.gap [Fintype V] [DecidableRel G.Adj] {P : G.Walk x y}
    (H : Setting P w p) {A B : Choice P}
    (ab : A.owner ≠ B.owner) (alt : A.a < B.a ∧ B.a < A.b ∧ A.b < B.b) :
    Gap (coord P w A.a) (coord P w B.a) (coord P w A.b) (coord P w B.b)
      (route w A.walk) (route w B.walk) p (route w P) := by
  have i := coord_strict P H.hw alt.1
  have j := coord_strict P H.hw alt.2.1
  have k := coord_strict P H.hw alt.2.2
  have both := H.cross ab ⟨i,j,k⟩
  exact ⟨i,j,k,coord_le B.b H.hw,(H.valid A).high,(H.valid B).high,both.cycle,both.walk⟩

end Hobbs.Line
end FileKGap

-- Hobbs.R2.KCross
section FileKCross
/-! A terminal outside the spine cannot attach inside the union of
two staggered detours belonging to distinct other components. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y z : V} {w : V → V → ℕ}
variable {p : ℕ}

namespace Rules
variable [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
include h

variable {P : G.Walk x y} {A B : Choice P} {t : Index P}
variable (H : Setting P w p) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (out : z ∉ P.support) (rt : (spare P).Reachable z (P.getVert t.val))
    (ab : A.owner ≠ B.owner)
    (az : A.owner ≠ (spare P).connectedComponentMk z)
    (bz : B.owner ≠ (spare P).connectedComponentMk z)
    (alt : A.a < B.a ∧ B.a < A.b ∧ A.b < B.b)
include H hx hy hz out rt ab az bz alt

theorem mark_middle (lo : B.a < t) (hi : t < A.b) : False := by
  have a : A.a.val < B.a.val := alt.1
  have b : B.a.val < t.val := lo
  have c : t.val < A.b.val := hi
  have d : A.b.val < B.b.val := alt.2.2
  have left := (H.start_track B).append
    ((line_track H.path w (hi.trans alt.2.2).le).reverse H.hw) (by
      intro i u v
      simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
      omega) (fun _ _ bad => bad)
  have right := (H.end_track A).append
    (line_track H.path w (alt.1.trans lo).le) (by
      intro i u v
      simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
      omega) (fun _ _ bad => bad)
  have cap := h.marked_pair H (A.distinct P H.path) hx hy hz out rt left right
    (fun v => bz (v.resolve_right id).symm) (fun v => az (v.resolve_right id).symm)
  exact (H.gap ab alt).middle (coord_strict P h.hw lo) (coord_strict P h.hw hi) cap

theorem mark_left (lo : A.a < t) (hi : t < B.a) : False := by
  have a : A.a.val < t.val := lo
  have b : t.val < B.a.val := hi
  have c : B.a.val < A.b.val := alt.2.1
  have d : A.b.val < B.b.val := alt.2.2
  have L₁ := (H.start_track A).append (line_track H.path w alt.2.2.le) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (fun _ _ bad => bad)
  have L₂ := L₁.append ((H.detour B).reverse H.hw) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (by rintro i (rfl|f) q <;> contradiction)
  have left := L₂.append ((line_track H.path w hi.le).reverse H.hw) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (fun _ _ bad => bad)
  have R₁ := (H.end_track B).append (line_track H.path w alt.2.1.le) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (fun _ _ bad => bad)
  have R₂ := R₁.append ((H.detour A).reverse H.hw) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (by rintro i (rfl|f) q <;> first | contradiction | exact ab q.symm)
  have right := R₂.append (line_track H.path w lo.le) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (fun _ _ bad => bad)
  have cap := h.marked_pair H (A.distinct P H.path) hx hy hz out rt left right
    (by simp [Ne.symm az,Ne.symm bz]) (by simp [Ne.symm az,Ne.symm bz])
  exact (H.gap ab alt).left (coord_strict P h.hw lo) (coord_strict P h.hw hi) cap

theorem mark_right (lo : A.b < t) (hi : t < B.b) : False := by
  have a : A.a.val < B.a.val := alt.1
  have b : B.a.val < A.b.val := alt.2.1
  have c : A.b.val < t.val := lo
  have d : t.val < B.b.val := hi
  have L₁ := (H.start_track A).append ((line_track H.path w alt.2.1.le).reverse H.hw) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (fun _ _ bad => bad)
  have L₂ := L₁.append (H.detour B) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (by rintro i (rfl|f) q <;> contradiction)
  have left := L₂.append ((line_track H.path w hi.le).reverse H.hw) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (fun _ _ bad => bad)
  have R₁ := (H.end_track B).append ((line_track H.path w alt.1.le).reverse H.hw) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (fun _ _ bad => bad)
  have R₂ := R₁.append (H.detour A) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (by rintro i (rfl|f) q <;> first | contradiction | exact ab q.symm)
  have right := R₂.append (line_track H.path w lo.le) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (fun _ _ bad => bad)
  have cap := h.marked_pair H (A.distinct P H.path) hx hy hz out rt left right
    (by simp [Ne.symm az,Ne.symm bz]) (by simp [Ne.symm az,Ne.symm bz])
  exact (H.gap ab alt).right (coord_strict P h.hw lo) (coord_strict P h.hw hi) cap

omit H hx hy hz out rt ab az bz alt in
theorem no_mark_cross (P : G.Walk x y) (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T)
    (long : Long T w P) (z : V) (hz : z ∈ T) (out : z ∉ P.support)
    (t : Index P) (rt : (spare P).Reachable z (P.getVert t.val))
    (A B : Choice P) (ab : A.owner ≠ B.owner)
    (az : A.owner ≠ (spare P).connectedComponentMk z)
    (bz : B.owner ≠ (spare P).connectedComponentMk z)
    (alt : A.a < B.a ∧ B.a < A.b ∧ A.b < B.b) (lo : A.a < t) (hi : t < B.b) : False := by
  have H := h.setting P path hx hy long
  rcases lt_trichotomy t B.a with l|e|g
  · exact h.mark_left H hx hy hz out rt ab az bz alt lo l
  · subst t
    exact bz (ConnectedComponent.sound rt.symm)
  rcases lt_trichotomy t A.b with l|e|q
  · exact h.mark_middle H hx hy hz out rt ab az bz alt g l
  · subst t
    exact az (A.end_owner.symm.trans (ConnectedComponent.sound rt.symm))
  exact h.mark_right H hx hy hz out rt ab az bz alt q hi

end Rules
end Hobbs.Line
end FileKCross

-- Hobbs.R2.KNest
section FileKNest
/-! If the longest path has weight at most p, a marked point is not
strictly inside a nested pair of other components. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y z : V} {w : V → V → ℕ}
variable {p : ℕ}

namespace Rules
variable [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
include h

theorem no_mark_nest (P : G.Walk x y) (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T)
    (long : Long T w P) (z : V) (hz : z ∈ T) (out : z ∉ P.support)
    (t : Index P) (rt : (spare P).Reachable z (P.getVert t.val))
    (A B : Choice P) (ab : A.owner ≠ B.owner)
    (az : A.owner ≠ (spare P).connectedComponentMk z)
    (bz : B.owner ≠ (spare P).connectedComponentMk z)
    (alt : A.a < B.a ∧ B.b < A.b) (lo : B.a < t) (hi : t < B.b)
    (short : route w P ≤ p) : False := by
  have H := h.setting P path hx hy long
  have a : A.a.val < B.a.val := alt.1
  have b : B.a.val < t.val := lo
  have c : t.val < B.b.val := hi
  have d : B.b.val < A.b.val := alt.2
  have left := (H.start_track B).append ((line_track H.path w hi.le).reverse h.hw) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (fun _ _ bad => bad)
  have R₁ := (H.start_track A).append ((line_track H.path w alt.2.le).reverse h.hw) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (fun _ _ bad => bad)
  have R₂ := R₁.append ((H.detour B).reverse H.hw) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (by rintro i (rfl|f) q <;> contradiction)
  have right := R₂.append (line_track H.path w lo.le) (by
    intro i u v
    simp only [Fin.ext_iff,Fin.le_def] at u v ⊢
    omega) (fun _ _ bad => bad)
  have cap₁ := marked_route H hx long hz out rt left (by simp [Ne.symm bz])
  have cap₂ := marked_route H hx long hz out rt right (by simp [Ne.symm az,Ne.symm bz])
  have a' := coord_strict P h.hw alt.1
  have b' := coord_strict P h.hw lo
  have c' := coord_strict P h.hw hi
  have d' := coord_strict P h.hw alt.2
  have s := (H.valid B).high
  have u := H.nested ab ⟨a',d'⟩
  simp only [Detour.cost,Choice.item] at s u
  linarith only [s,u,short,cap₁,cap₂,Nat.sub_add_cancel a'.le,Nat.sub_add_cancel b'.le,
    Nat.sub_add_cancel c'.le,Nat.sub_add_cancel (b'.trans c').le,Nat.zero_le (coord P w A.a)]

end Rules
end Hobbs.Line
end FileKNest

-- Hobbs.R2.JMarker
section FileJMarker
/-! A point attached to an old terminal cannot be in the interior of
the combined interval of a staggered pair. Either extremity of that
interval can be extended to another contact on the same side. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {p : ℕ}
  {x y : V} {T : Set V} {P : G.Walk x y}
  {s t r : (spare P).ConnectedComponent} {i j a b k : Index P}

theorem Surrounded.no_chain_back (h : Surrounded P s t) (g : Surrounded P t r) : s ≠ r := by
  rintro rfl
  obtain ⟨_,i,hi,j,hj,bound⟩ := h
  obtain ⟨_,a,ha,b,hb,inner⟩ := g
  exact (bound a ha).1.not_gt (inner i hi).1

namespace Step
variable [Fintype V] [DecidableRel G.Adj] (H : Step T P w p)
include H

theorem no_two_layers (short : route w P ≤ p) (con : G.Connected)
    (h : Surrounded P s t) (g : Surrounded P t r) (mr : mark T P r) : False := by
  have sr := h.no_chain_back g
  obtain ⟨z,hz,out⟩ := mr
  obtain ⟨k,hk⟩ := contacts_nonempty con P r
  obtain ⟨st,i,hi,j,hj,bound⟩ := h
  obtain ⟨tr,a,ha,b,hb,inner⟩ := g
  have l := (bound a ha).1
  have u := (bound b hb).2
  obtain ⟨ak,kb⟩ := inner k hk
  obtain ⟨A,aa,ab,ao⟩ := contact_choice hi hj (l.trans (bound a ha).2)
  obtain ⟨B,ba,bb,bo⟩ := contact_choice ha hb (ak.trans kb)
  have zr := (r.mem_supp_iff z.val).mp z.property
  exact H.rules.no_mark_nest P H.path H.hx H.hy H.long z.val hz out k (mark_reach z hk)
    A B (by rw [ao,bo];exact st) (by rw [ao,zr];exact sr) (by rw [bo,zr];exact tr)
    (by rw [aa,ba,bb,ab];exact ⟨l,u⟩) (by rwa [ba]) (by rwa [bb]) short

theorem unmarked (long : p < route w P) (hi : i ∈ contacts P s)
    (hj : j ∈ contacts P s) (ij : i < j) : ¬ mark T P s := by
  rintro ⟨z,hz,out⟩
  have := H.rules.side_limit P H.path H.hx H.hy H.long z.val hz out i j ij
    (mark_reach z hi) (mark_reach z hj)
  omega

theorem no_cut_at (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r)
    (hi : i ∈ contacts P s) (hj : j ∈ contacts P s) (ha : a ∈ contacts P t)
    (hb : b ∈ contacts P t) (ia : i < a) (aj : a < j) (jb : j < b)
    (mr : mark T P r) (hk : k ∈ contacts P r) (ik : i < k) (kb : k < b) : False := by
  obtain ⟨z,hz,out⟩ := mr
  obtain ⟨A,aa,ab,ao⟩ := contact_choice hi hj (ia.trans aj)
  obtain ⟨B,ba,bb,bo⟩ := contact_choice ha hb (aj.trans jb)
  have zr := (r.mem_supp_iff z.val).mp z.property
  exact H.rules.no_mark_cross P H.path H.hx H.hy H.long z.val hz out k (mark_reach z hk)
    A B (by rw [ao,bo];exact st) (by rw [ao,zr];exact sr) (by rw [bo,zr];exact tr)
    (by rw [aa,ba,bb,ab];exact ⟨ia,aj,jb⟩) (by rwa [aa]) (by rwa [bb])

theorem no_extended_cut (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r)
    (cut : Cuts P s t) (mr : mark T P r) (hk : k ∈ contacts P r)
    (lower : ∃ q, (q ∈ contacts P s ∨ q ∈ contacts P t) ∧ q < k)
    (upper : ∃ q, (q ∈ contacts P s ∨ q ∈ contacts P t) ∧ k < q) : False := by
  obtain ⟨i,hi,j,hj,a,ha,b,hb,ia,aj,jb⟩ := cut
  have ib := ia.trans (aj.trans jb)
  rcases lt_or_gt_of_ne (show i ≠ k by rintro rfl;exact sr (unique_contact hi hk)) with ik|ki
  · rcases lt_or_gt_of_ne (show k ≠ b by rintro rfl;exact tr (unique_contact hb hk)) with kb|bk
    · exact H.no_cut_at st sr tr hi hj ha hb ia aj jb mr hk ik kb
    obtain ⟨q,hq|hq,kq⟩ := upper
    · exact H.no_cut_at st.symm tr sr ha hb hj hq aj jb (bk.trans kq) mr hk
        (aj.trans (jb.trans bk)) kq
    · exact H.no_cut_at st sr tr hi hj ha hq ia aj (jb.trans (bk.trans kq)) mr hk ik kq
  obtain ⟨q,hq|hq,qk⟩ := lower
  · exact H.no_cut_at st sr tr hq hj ha hb (qk.trans (ki.trans ia)) aj jb mr hk qk (ki.trans ib)
  · exact H.no_cut_at st.symm tr sr hq ha hi hj (qk.trans ki) ia aj mr hk qk
      (ki.trans (ia.trans aj))

end Step
end Hobbs.Line
end FileJMarker

-- Hobbs.R2.JColours
section FileJColours
/-! Two sides for path components including those with marked vertices.
On a short spine every crossing is excluded. On a long spine only
components isolated in the conflict graph are recoloured. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {p : ℕ}
  {x y : V} {T : Set V} {P : G.Walk x y}
  {s t : (spare P).ConnectedComponent}

def CoversMark (T : Set V) (P : G.Walk x y) (s : (spare P).ConnectedComponent) : Prop :=
  ∃ r, Surrounded P s r ∧ mark T P r

namespace Step
variable [Fintype V] [DecidableRel G.Adj] (H : Step T P w p)
include H

theorem protected_cut (con : G.Connected) (st : s ≠ t) (cut : Cuts P s t) :
    ¬ mark T P s ∧ ¬ mark T P t ∧ ¬ CoversMark T P s ∧ ¬ CoversMark T P t := by
  have long := H.cuts_long st cut
  obtain ⟨i,hi,j,hj,a,ha,b,hb,ia,aj,jb⟩ := id cut
  have ns := H.unmarked long hi hj (ia.trans aj)
  have nt := H.unmarked long ha hb (aj.trans jb)
  refine ⟨ns,nt,?_,?_⟩
  · rintro ⟨r,⟨sr,l,hl,u,hu,box⟩,mr⟩
    have tr : t ≠ r := by rintro rfl;exact nt mr
    obtain ⟨k,hk⟩ := contacts_nonempty con P r
    exact H.no_extended_cut st sr tr cut mr hk
      ⟨l,.inl hl,(box k hk).1⟩ ⟨u,.inl hu,(box k hk).2⟩
  · rintro ⟨r,⟨tr,l,hl,u,hu,box⟩,mr⟩
    have sr : s ≠ r := by rintro rfl;exact ns mr
    obtain ⟨k,hk⟩ := contacts_nonempty con P r
    exact H.no_extended_cut st sr tr cut mr hk
      ⟨l,.inr hl,(box k hk).1⟩ ⟨u,.inr hu,(box k hk).2⟩

theorem colours (con : G.Connected) :
    ∃ c : (spare P).ConnectedComponent → Bool,
      ∀ s t, s ≠ t → c s = c t → Apart P s t ∧ (Surrounded P s t → ¬mark T P t) := by
  rcases le_or_gt (route w P) p with short|long
  · let buried := fun s => mark T P s ∧ ∃ u, Surrounded P u s
    refine ⟨fun s => decide (buried s),?_⟩
    intro s t ne same
    refine ⟨⟨fun h => short.not_gt (H.cuts_long ne h),
      fun h => short.not_gt (H.cuts_long ne.symm h)⟩,?_⟩
    intro surround mt
    have bt : buried t := ⟨mt,s,surround⟩
    have bs : buried s := of_decide_eq_true (same.trans (decide_eq_true bt))
    obtain ⟨_,u,su⟩ := bs
    exact H.no_two_layers short con su surround mt
  obtain ⟨old,safe⟩ := H.plain
  let c := fun s => if mark T P s then true else if CoversMark T P s then false else old s
  have proper (s t) (ne : s ≠ t) (cut : Cuts P s t) : c s ≠ c t := by
    obtain ⟨ns,nt,cs,ct⟩ := H.protected_cut con ne cut
    simp only [c,ns,nt,cs,ct,↓reduceIte]
    exact fun eq => (safe s t ne eq).1 cut
  refine ⟨c,fun s t ne same => ⟨⟨fun h => proper s t ne h same,
    fun h => proper t s ne.symm h same.symm⟩,?_⟩⟩
  intro surround mt
  have cs : CoversMark T P s := ⟨t,surround,mt⟩
  obtain ⟨_,i,hi,j,hj,box⟩ := surround
  obtain ⟨k,hk⟩ := contacts_nonempty con P t
  have ns := H.unmarked long hi hj ((box k hk).1.trans (box k hk).2)
  simp [c,ns,cs,mt] at same

end Step
#print axioms Step.colours
end Hobbs.Line
end FileJColours

-- Hobbs.R2.JForest
section FileJForest
/-! The support of a walk whose weight is below girth is a forest.
Exchange in that forest is then applied to the unweighted lengths. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {p : ℕ}
  {a b z r x y : V}

private def fee (hw : Weights w) := Sym2.lift ⟨w,hw.symm⟩

private theorem total_fee (hw : Weights w) (Q : G.Walk a b) :
    route w Q = (Q.edges.map (fee hw)).sum := by
  induction Q with
  | nil => simp [route_darts]
  | cons e Q ih =>
    rw [route_cons,ih,Walk.edges_cons,List.map_cons,List.sum_cons]
    rfl

def supportGraph (Q : G.Walk x y) := G.deleteEdges {e | e ∉ Q.edges}

theorem edge_supportGraph (Q : G.Walk x y) (e : Sym2 V) :
    e ∈ (supportGraph Q).edgeSet ↔ e ∈ Q.edges := by
  rw [supportGraph,edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_ofPred_eq,not_not]
  exact ⟨And.right,fun h => ⟨Q.edges_subset_edgeSet h,h⟩⟩

theorem forest_of_short (hw : Weights w) (hg : High G w p) (Q : G.Walk x y)
    (small : route w Q ≤ p) : (supportGraph Q).IsAcyclic := by
  intro c P cyc
  have sub : P.edges ⊆ Q.edges :=
    fun e h => (edge_supportGraph Q e).mp (P.edges_subset_edgeSet h)
  have lift : ∀ e ∈ P.edges, e ∈ G.edgeSet := fun _ h => Q.edges_subset_edgeSet (sub h)
  have high := hg (Ring.ofWalk (cyc.transfer lift))
  rw [route_cycle,total_fee hw,Walk.edges_transfer] at high
  rw [total_fee hw] at small
  obtain ⟨l,perm,part⟩ := cyc.edges_nodup.subperm sub
  rw [← (perm.map (fee hw)).sum_eq] at high
  exact high.not_ge (((part.map _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans small)

private theorem unit_cost (A : G.Walk a b) :
    route (fun _ _ => 1) A = A.length := by simp [route]

theorem forest_diagonals (hw : Weights w) (hg : High G w p)
    (A : G.Walk a z) (B : G.Walk z b) (C : G.Walk b r) (D : G.Walk r a) (simple : D.IsPath)
    (cap : route w A + route w B + route w C + route w D ≤ p) :
    ∃ U : G.Walk a b, ∃ W : G.Walk z r,
      U.length + W.length ≤ max (A.length + C.length) (D.length + B.length) := by
  let Q := ((A.append B).append C).append D
  have small : route w Q ≤ p := by simpa only [Q,route_append] using cap
  let T := supportGraph Q
  have forest : T.IsAcyclic := forest_of_short hw hg Q small
  have a' : ∀ e ∈ A.edges, e ∈ T.edgeSet := by
    intro e m
    rw [edge_supportGraph]
    simp [Q,m]
  have b' : ∀ e ∈ B.edges, e ∈ T.edgeSet := by
    intro e m
    rw [edge_supportGraph]
    simp [Q,m]
  have c' : ∀ e ∈ C.edges, e ∈ T.edgeSet := by
    intro e m
    rw [edge_supportGraph]
    simp [Q,m]
  have d' : ∀ e ∈ D.edges, e ∈ T.edgeSet := by
    intro e m
    rw [edge_supportGraph]
    simp [Q,m]
  let X := A.transfer T a'
  let Y := B.transfer T b'
  let Z := C.transfer T c'
  let R := D.transfer T d'
  obtain ⟨U,hU⟩ := (X.reachable.trans Y.reachable).exists_isPath
  obtain ⟨W,hW⟩ := (Y.reachable.trans Z.reachable).exists_isPath
  have one : Weights (fun (_ _ : V) => 1) := ⟨fun _ _ => rfl,fun _ _ => .inl rfl⟩
  have cost := forest_four_point one forest hU hW X Z
    (show R.reverse.IsPath from (simple.transfer d').reverse) Y.reverse
  have le : T ≤ G := G.deleteEdges_le _
  refine ⟨U.mapLe le,W.mapLe le,?_⟩
  simpa only [Walk.mapLe,Walk.length_map,unit_cost,X,Y,Z,R,Walk.length_reverse,
    Walk.length_transfer] using cost

end Hobbs.Line
end FileJForest

-- Hobbs.R2.JSplit
section FileJSplit
/-! Splitting a closed walk at up to three contacts of a component
with the longest path. The cuts can be based at any vertex. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {v a b m z t : V}
  {w : V → V → ℕ} {p : ℕ}

theorem halves (Q : G.Walk v v) (ha : a ∈ Q.support) (hb : b ∈ Q.support) :
    ∃ U V : G.Walk a b, U.length + V.length = Q.length ∧
      ∀ y ∈ Q.support, y ∈ U.support ∨ y ∈ V.support := by
  obtain ⟨X,Y,eq⟩ := Walk.mem_support_iff_exists_append.mp ha
  have visit (y) (h : y ∈ Q.support) : y ∈ (Y.append X).support := by
    rw [eq,Walk.mem_support_append_iff] at h
    exact (Walk.mem_support_append_iff ..).mpr h.symm
  obtain ⟨U,R,hR⟩ := Walk.mem_support_iff_exists_append.mp (visit b hb)
  refine ⟨U,R.reverse,?_,?_⟩
  · rw [Walk.length_reverse,← Walk.length_append,← hR,eq,Walk.length_append,
      Walk.length_append,Nat.add_comm]
  · intro y h
    simpa only [hR,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse]
      using visit y h

private theorem cut_three (U V : G.Walk a b) (hm : m ∈ U.support) :
    ∃ A : G.Walk a m, ∃ B : G.Walk m b, ∃ C : G.Walk a b,
      A.IsPath ∧ B.IsPath ∧ C.IsPath ∧ A.length+B.length+C.length ≤ U.length+V.length := by
  obtain ⟨A,B,rfl⟩ := Walk.mem_support_iff_exists_append.mp hm
  refine ⟨A.bypass,B.bypass,V.bypass,A.bypass_isPath,B.bypass_isPath,V.bypass_isPath,?_⟩
  rw [Walk.length_append]
  exact Nat.add_le_add (Nat.add_le_add A.length_bypass_le_length B.length_bypass_le_length) V.length_bypass_le_length

theorem split_three (Q : G.Walk v v) (ha : a ∈ Q.support) (hm : m ∈ Q.support)
    (hb : b ∈ Q.support) :
    ∃ A : G.Walk a m, ∃ B : G.Walk m b, ∃ C : G.Walk a b,
      A.IsPath ∧ B.IsPath ∧ C.IsPath ∧ A.length+B.length+C.length ≤ Q.length := by
  obtain ⟨U,V,cost,hit⟩ := halves Q ha hb
  rw [← cost]
  rcases hit m hm with h|h
  · exact cut_three U V h
  · rw [Nat.add_comm U.length]
    exact cut_three V U h

theorem split_one (Q : G.Walk v v) (ha : a ∈ Q.support) (hb : b ∈ Q.support) (z : V)
    (hz : z ∈ Q.support) :
    ∃ U V : G.Walk a b, z ∈ U.support ∧ V.IsPath ∧ U.length + V.length ≤ Q.length := by
  obtain ⟨U,V,cost,hit⟩ := halves Q ha hb
  rcases hit z hz with h|h
  · exact ⟨U,V.bypass,h,V.bypass_isPath,by have := V.length_bypass_le_length;omega⟩
  · exact ⟨V,U.bypass,h,U.bypass_isPath,by have := U.length_bypass_le_length;omega⟩

def FourShort (G : SimpleGraph V) (w : V → V → ℕ) (p : ℕ) (a b z t : V) : Prop :=
  ∀ A : G.Walk a z, ∀ B : G.Walk z b, ∀ C : G.Walk b t, ∀ D : G.Walk t a,
    A.IsPath → B.IsPath → C.IsPath → D.IsPath →
    route w A + route w B + route w C + route w D ≤ p

private theorem exchange (hw : Weights w) (hg : High G w p) (U V : G.Walk a b)
    (hz : z ∈ U.support) (ht : t ∈ V.support) (cap : FourShort G w p a b z t) :
    ∃ L R : G.Walk a b, z ∈ L.support ∧ t ∈ L.support ∧ R.IsPath ∧
      L.length+R.length ≤ U.length+V.length := by
  obtain ⟨A,B,rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
  obtain ⟨D,C,rfl⟩ := Walk.mem_support_iff_exists_append.mp ht
  have low := cap A.bypass B.bypass C.bypass.reverse D.bypass.reverse A.bypass_isPath
    B.bypass_isPath C.bypass_isPath.reverse D.bypass_isPath.reverse
  obtain ⟨X,Y,ineq⟩ := forest_diagonals hw hg _ _ _ _ D.bypass_isPath.reverse low
  rw [Walk.length_reverse,Walk.length_reverse] at ineq
  have cut : X.length + Y.length ≤ max (A.length+C.length) (D.length+B.length) :=
    ineq.trans (max_le_max (Nat.add_le_add A.length_bypass_le_length C.length_bypass_le_length)
      (Nat.add_le_add D.length_bypass_le_length B.length_bypass_le_length))
  have len := X.length_bypass_le_length
  rw [Walk.length_append,Walk.length_append]
  rcases le_max_iff.mp cut with l|l
  · refine ⟨(D.append Y.reverse).append B,X.bypass,?_,?_,X.bypass_isPath,?_⟩
    · exact (Walk.mem_support_append_iff ..).mpr (.inr B.start_mem_support)
    · exact (Walk.mem_support_append_iff ..).mpr (.inl
        ((Walk.mem_support_append_iff ..).mpr (.inl D.end_mem_support)))
    · rw [Walk.length_append,Walk.length_append,Walk.length_reverse]
      omega
  · refine ⟨(A.append Y).append C,X.bypass,?_,?_,X.bypass_isPath,?_⟩
    · exact (Walk.mem_support_append_iff ..).mpr (.inl
        ((Walk.mem_support_append_iff ..).mpr (.inl A.end_mem_support)))
    · exact (Walk.mem_support_append_iff ..).mpr (.inr C.start_mem_support)
    · rw [Walk.length_append,Walk.length_append]
      omega

theorem split_two (hw : Weights w) (hg : High G w p)
    (Q : G.Walk v v) (ha : a ∈ Q.support) (hb : b ∈ Q.support) (z t : V)
    (hz : z ∈ Q.support) (ht : t ∈ Q.support) (cap : FourShort G w p a b z t) :
    ∃ U V : G.Walk a b, z ∈ U.support ∧ t ∈ U.support ∧ V.IsPath ∧ U.length+V.length ≤ Q.length := by
  obtain ⟨U,V,cost,hit⟩ := halves Q ha hb
  rw [← cost]
  rcases hit z hz with a|a <;> rcases hit t ht with b|b
  · exact ⟨U,V.bypass,a,b,V.bypass_isPath,Nat.add_le_add_left V.length_bypass_le_length _⟩
  · exact exchange hw hg U V a b cap
  · rw [Nat.add_comm U.length]
    exact exchange hw hg V U a b cap
  · exact ⟨V,U.bypass,a,b,U.bypass_isPath,by have := U.length_bypass_le_length; omega⟩

end Hobbs.Line
end FileJSplit

-- Hobbs.R2.JSide
section FileJSide
/-! A component attached in two places and containing an old terminal
has little total weight available for the four connecting paths. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {p : ℕ}
  {x y z : V} {T : Set V} {P : G.Walk x y}

def extra (P : G.Walk x y) (T : Set V) (t : (spare P).ConnectedComponent) : Set t.supp :=
  {v | v.val ∈ T ∧ v.val ∉ P.support}

namespace Rules
variable [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
include h

theorem terminal_reach (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T) (long : Long T w P)
    (hz : z ∈ T) (out : z ∉ P.support) {i : Index P}
    (Q : (spare P).Walk z (P.getVert i.val)) (hq : Q.IsPath) :
    route w Q ≤ coord P w i ∧ route w Q ≤ route w P - coord P w i := by
  obtain ⟨⟨A,a,la⟩,⟨B,b,lb⟩⟩ := h.extends_spine path hx hy out Q hq
  have := long hz hx A a
  have := long hz hy B b
  omega

theorem four_short (P : G.Walk x y) (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T)
    (long : Long T w P) (t : (spare P).ConnectedComponent)
    (i j : Index P) (lt : i < j) (hi : P.getVert i.val ∈ t.supp) (hj : P.getVert j.val ∈ t.supp)
    {z r : t.supp} (hz : z ∈ extra P T t) (hr : r ∈ extra P T t) :
    FourShort t.toSimpleGraph (fun a b => w a.val b.val) p ⟨_,hi⟩ ⟨_,hj⟩ z r := by
  intro A B C D ha hb hc hd
  let X : (spare P).Walk (P.getVert i.val) z.val := A.map t.toSimpleGraph_hom
  let Y : (spare P).Walk z.val (P.getVert j.val) := B.map t.toSimpleGraph_hom
  let Z : (spare P).Walk (P.getVert j.val) r.val := C.map t.toSimpleGraph_hom
  let W : (spare P).Walk r.val (P.getVert i.val) := D.map t.toSimpleGraph_hom
  have small := h.side_limit P path hx hy long z.val hz.1 hz.2 i j lt X.reachable.symm Y.reachable
  obtain ⟨S,s⟩ := (X.reachable.trans Y.reachable).exists_isPath
  have lower := h.crossing_lower P path hx hy lt S
  have upper := h.both_bound path hx hy long lt S s
  have xa := (h.terminal_reach path hx hy long hz.1 hz.2 X.reverse
    (show X.IsPath from Walk.IsPath.map Subtype.val_injective ha).reverse).1
  have yb := (h.terminal_reach path hx hy long hz.1 hz.2 Y
    (Walk.IsPath.map Subtype.val_injective hb)).2
  have zc := (h.terminal_reach path hx hy long hr.1 hr.2 Z.reverse
    (show Z.IsPath from Walk.IsPath.map Subtype.val_injective hc).reverse).2
  have wd := (h.terminal_reach path hx hy long hr.1 hr.2 W
    (Walk.IsPath.map Subtype.val_injective hd)).1
  rw [route_reverse h.hw] at xa zc
  erw [← component_cost t w A,← component_cost t w B,← component_cost t w C,← component_cost t w D]
  change route w X + route w Y + route w Z + route w W ≤ p
  have := coord_le j h.hw
  omega

end Rules
end Hobbs.Line
end FileJSide

-- Hobbs.R2.JChild
section FileJChild
/-! The two-contact splitting lemma with the recursive terminal set. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {p : ℕ}
  {x y : V} {T : Set V} {P : G.Walk x y}

private theorem select_two {S : Set V} (non : S.Nonempty)
    (small : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i = j ∨ i = k ∨ j = k) :
    ∃ i ∈ S, ∃ j ∈ S, ∀ k ∈ S, k = i ∨ k = j := by
  obtain ⟨i,hi⟩ := non
  by_cases two : ∃ j ∈ S, i ≠ j
  · obtain ⟨j,hj,ne⟩ := two
    exact ⟨i,hi,j,hj,fun k hk => ((small i hi j hj k hk).resolve_left ne).imp Eq.symm Eq.symm⟩
  exact ⟨i,hi,i,hi,fun k hk => .inl (by_contra (fun n => two ⟨k,hk,Ne.symm n⟩))⟩

namespace Rules
variable [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
include h

theorem split_two (P : G.Walk x y) (path : P.IsPath) (hx : x ∈ T) (hy : y ∈ T)
    (_ne : x ≠ y) (long : Long T w P) (t : (spare P).ConnectedComponent)
    (i j : Index P) (lt : i < j) (hi : P.getVert i.val ∈ t.supp) (hj : P.getVert j.val ∈ t.supp)
    {v : t.supp} (Q : t.toSimpleGraph.Walk v v)
    (cover : ∀ z ∈ (Subtype.val ⁻¹' (T ∪ {v | v ∈ P.support}) : Set t.supp), z ∈ Q.support)
    (small : ∀ i ∈ extra P T t, ∀ j ∈ extra P T t, ∀ k ∈ extra P T t,
      i = j ∨ i = k ∨ j = k) :
    ∃ U W : t.toSimpleGraph.Walk ⟨_,hi⟩ ⟨_,hj⟩,
      (∀ z ∈ extra P T t, z ∈ U.support) ∧ W.IsPath ∧ U.length+W.length ≤ Q.length := by
  have ha : (⟨_,hi⟩ : t.supp) ∈ Q.support := cover _ (.inr (in_index P i))
  have hb : (⟨_,hj⟩ : t.supp) ∈ Q.support := cover _ (.inr (in_index P j))
  by_cases non : (extra P T t).Nonempty
  · obtain ⟨z,hz,r,hr,all⟩ := select_two non small
    let u := fun (a b : t.supp) => w a.val b.val
    have hw : Weights u := ⟨fun _ _ => h.hw.symm _ _,fun _ _ => h.hw.cases _ _⟩
    have hg : High t.toSimpleGraph u p := by
      intro m Y
      exact h.hg (show Ring G m from
        ⟨Y.three,fun i => (Y.v i).val,fun _ _ e => Y.inj (Subtype.ext e),
         fun i => spare_le P (Y.adj i)⟩)
    have cap := h.four_short P path hx hy long t i j lt hi hj hz hr
    obtain ⟨U,W,a,b,s,l⟩ := Line.split_two hw hg Q ha hb z r
      (cover z (.inl hz.1)) (cover r (.inl hr.1)) cap
    refine ⟨U,W,?_,s,l⟩
    intro v hv
    rcases all v hv with rfl|rfl
    · exact a
    · exact b
  · obtain ⟨U,W,_,s,l⟩ := split_one Q ha hb _ ha
    exact ⟨U,W,fun z hz => (non ⟨z,hz⟩).elim,s,l⟩

end Rules
end Hobbs.Line
end FileJChild

-- Hobbs.R2.JTicket
section FileJTicket
/-! Passing the bound of one child to the pieces used in the parent
walk. The first contact fixes the base point also for a single contact. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {p : ℕ}
  {x y : V} {T : Set V} {P : G.Walk x y}

theorem finite_cases {α : Type*} [LinearOrder α] (S : Finset α)
    (non : S.Nonempty) (small : S.card ≤ 3) :
    (∃ a, S = {a}) ∨ (∃ a b, S = {a,b} ∧ a < b) ∨ (∃ a m b, S = {a,m,b} ∧ a < m ∧ m < b) := by
  let a := S.min' non
  let b := S.max' non
  have ma : a ∈ S := S.min'_mem non
  have mb : b ∈ S := S.max'_mem non
  have left : ∀ z ∈ S, a ≤ z := fun z m => S.min'_le _ m
  have right : ∀ z ∈ S, z ≤ b := fun z m => S.le_max' _ m
  rcases (left _ mb).eq_or_lt with eq|lt
  · refine .inl ⟨a,Finset.ext fun v => ?_⟩
    rw [Finset.mem_singleton]
    exact ⟨fun m => le_antisymm ((right _ m).trans eq.ge) (left _ m),by rintro rfl; exact ma⟩
  right
  by_cases middle : ∃ m ∈ S, m ≠ a ∧ m ≠ b
  · obtain ⟨m,mm,na,nb⟩ := middle
    have l := lt_of_le_of_ne (left _ mm) na.symm
    have r := lt_of_le_of_ne (right _ mm) nb
    refine .inr ⟨a,m,b,?_,l,r⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,ma,mb,mm]
    · rw [Finset.card_insert_of_notMem (by simp [l.ne,lt.ne]),Finset.card_pair nb]
      exact small
  refine .inl ⟨a,b,Finset.ext fun v => ?_,lt⟩
  rw [Finset.mem_insert,Finset.mem_singleton]
  exact ⟨fun m => by_contra (fun h => middle ⟨v,m,not_or.mp h⟩),
    by rintro (rfl|rfl) <;> assumption⟩

theorem map_visit {t : (spare P).ConnectedComponent} {a b : t.supp}
    {U : t.toSimpleGraph.Walk a b} (cover : ∀ z ∈ extraSet T P t, z ∈ U.support) :
    Visits P T t (U.map t.toSimpleGraph_hom) := by
  intro z hz
  rw [Walk.support_map]
  exact List.mem_map.mpr ⟨z,cover z hz,rfl⟩

theorem Step.ticket [Fintype V] [DecidableRel G.Adj] (H : Step T P w p)
    (con : G.Connected) (small : T.toFinset.card ≤ 4) (t : (spare P).ConnectedComponent)
    (ih : Budget t.toSimpleGraph (Subtype.val ⁻¹' (T ∪ {v | v ∈ P.support})) p) : Ticket P T p t := by
  obtain ⟨v,Q,cover,bill⟩ := ih
  change 2*Q.length + (p+2)*Parts.rank t ≤ 4*Parts.edges t at bill
  have hit (i : Index P) (hi : i ∈ contacts P t) :
      (⟨_,mem_contacts.mp hi⟩ : t.supp) ∈ Q.support :=
    cover _ (.inr (in_index P i))
  obtain ⟨few,thin⟩ := H.contact_bound t
  rcases finite_cases _ (contacts_nonempty con P t) few with ⟨a,eq⟩|⟨a,b,eq,lt⟩|⟨a,m,b,eq,l,r⟩
  · obtain ⟨X,Y,pack⟩ := Walk.mem_support_iff_exists_append.mp (hit a (by simp [eq]))
    have all : ∀ z ∈ extraSet T P t, z ∈ (Y.append X).support := by
      intro z hz
      have vz := cover z (.inl hz.1)
      rw [pack,Walk.mem_support_append_iff] at vz
      exact (Walk.mem_support_append_iff ..).mpr vz.symm
    refine .one a eq ((Y.append X).map t.toSimpleGraph_hom) (map_visit all) ?_
    erw [Walk.length_map,Walk.length_append,Nat.add_comm Y.length]
    rwa [pack,Walk.length_append] at bill
  · have ha : a ∈ contacts P t := by simp [eq]
    have hb : b ∈ contacts P t := by simp [eq]
    obtain ⟨U,A,vis,path,cost⟩ := H.rules.split_two P H.path H.hx H.hy H.ne H.long t
      a b lt (mem_contacts.mp ha) (mem_contacts.mp hb) Q cover
      (extra_pair P H.ne H.hx H.hy small t)
    refine .two a b eq lt (U.map t.toSimpleGraph_hom) (A.map t.toSimpleGraph_hom)
      (map_visit vis) (Walk.IsPath.map Subtype.val_injective path) ?_
    erw [Walk.length_map,Walk.length_map]
    omega
  · have empty : ¬mark T P t := by
      intro ht
      have f := thin ht
      rw [eq,Finset.card_insert_of_notMem (by simp [l.ne,(l.trans r).ne]),Finset.card_pair r.ne] at f
      omega
    obtain ⟨A,B,U,sa,sb,_,cost⟩ := split_three Q (hit a (by simp [eq]))
      (hit m (by simp [eq])) (hit b (by simp [eq]))
    refine .three a m b eq l r (U.map t.toSimpleGraph_hom) (A.map t.toSimpleGraph_hom)
      (B.map t.toSimpleGraph_hom) (fun z hz => (empty ⟨z,hz⟩).elim)
      (Walk.IsPath.map Subtype.val_injective sa) (Walk.IsPath.map Subtype.val_injective sb) ?_
    erw [Walk.length_map,Walk.length_map,Walk.length_map]
    omega

#print axioms Step.ticket
end Hobbs.Line
end FileJTicket

-- Hobbs.R2.UJoin
section FileUJoin
/-! Combine the two side walks. A terminal lying on the chosen path
must be an endpoint, because the terminals are leaves. -/
open SimpleGraph
namespace Hobbs.Line
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V} {T : Set V}

variable [Fintype V] [DecidableRel G.Adj]
variable {P : G.Walk x y} {w : V → V → ℕ} {p : ℕ}
variable (H : Step T P w p)
include H

theorem Step.at_end {a : V} (ha : a ∈ T) (on : a ∈ P.support) : a = x ∨ a = y := by
  obtain ⟨i,eq,le⟩ := Walk.mem_support_iff_exists_getVert.mp on
  subst a
  by_cases start : i = 0
  · exact .inl (by rw [start,Walk.getVert_zero])
  by_cases stop : i = P.length
  · exact .inr (by rw [stop,Walk.getVert_length])
  have back := (P.adj_getVert_succ (show i-1 < P.length by omega)).symm
  rw [show i-1+1 = i by omega] at back
  have eq := H.rules.incident_unique ha back (P.adj_getVert_succ (show i < P.length by omega))
  have := H.path.getVert_injOn (show i-1 ≤ P.length by omega)
    (show i+1 ≤ P.length by omega) eq
  omega

theorem Step.unite [Fintype (spare P).ConnectedComponent] (con : G.Connected)
    (S : Finset (spare P).ConnectedComponent)
    (a : Journey P T p S 0 (Fin.last _))
    (b : Journey P T p (Finset.univ \ S) 0 (Fin.last _)) : Budget G T p := by
  obtain ⟨A,_,visitA,billA⟩ := a
  obtain ⟨B,_,visitB,billB⟩ := b
  refine ⟨_,A.append B.reverse,?_,?_⟩
  · intro z hz
    rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse]
    by_cases hit : z ∈ P.support
    · rcases H.at_end hz hit with rfl|rfl
      · exact .inl (by simpa [pt] using A.start_mem_support)
      · exact .inl (by simpa [pt] using A.end_mem_support)
    let t := (spare P).connectedComponentMk z
    let v : t.supp := ⟨z,rfl⟩
    have mem : v ∈ extraSet T P t := ⟨hz,hit⟩
    by_cases side : t ∈ S
    · exact .inl (visitA t side v mem)
    · exact .inr (visitB t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,side⟩) v mem)
  · have all := Nat.add_le_add billB billA
    have d := Finset.sum_sdiff (f := due P p) (Finset.subset_univ S)
    have c := Finset.sum_sdiff (f := credit P) (Finset.subset_univ S)
    have dc : (∑ t, due P p t) = (p+2)*(size G+1-Nat.card V) := by
      rw [path_rank con P H.path,Finset.mul_sum]
      rfl
    have cc : (∑ t, credit P t) = 4*(∑ t : (spare P).ConnectedComponent, Parts.edges t) := by
      rw [Finset.mul_sum]
      rfl
    rw [dc] at d
    rw [cc] at c
    have := path_edges P H.path
    rw [Walk.length_append,Walk.length_reverse]
    simp only [Fin.val_last,Fin.val_zero,Nat.sub_zero] at all
    omega

#print axioms Step.unite
end
end Hobbs.Line
end FileUJoin

-- Hobbs.R2.DBudget
section FileDBudget
/-! A direct combinatorial replacement for the face inequality. No
planarity or embedding theorem is used. The terminal walk is assembled
from two journeys with disjoint sets of components. -/

open SimpleGraph
namespace Hobbs.Line
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {T : Set V} {x y : V}
  {P : G.Walk x y} {w : V → V → ℕ} {p : ℕ}

theorem Step.budget [Fintype V] [DecidableRel G.Adj] (H : Step T P w p)
    (con : G.Connected) (small : T.toFinset.card ≤ 4) (even : 2 ∣ p)
    (ih : ∀ t : (spare P).ConnectedComponent,
        Budget t.toSimpleGraph (Subtype.val ⁻¹' (T ∪ {v | v ∈ P.support})) p) :
    Budget G T p := by
  let _ := Fintype.ofFinite (spare P).ConnectedComponent
  obtain ⟨c,good⟩ := H.colours con
  let S := Finset.univ.filter (fun t => c t = true)
  have units (t) := H.ticket con small t (ih t)
  have one (R : Finset (spare P).ConnectedComponent) (b : Bool)
      (side : ∀ t ∈ R, c t = b) : Journey P T p R 0 (Fin.last _) := by
    refine H.journey con even units ?_ (Fin.zero_le _) ?_
    · intro s hs t ht ne
      exact good s t ne ((side s hs).trans (side t ht).symm)
    · intro t _ k _
      exact ⟨Fin.zero_le _,Fin.le_last _⟩
  exact H.unite con S (one S true (fun _ h => (Finset.mem_filter.mp h).2))
    (one _ false (by simp [S]))

theorem assemble : Assemble.{u} := by
  intro X _ F _ A a b P f p H
  exact H.budget

theorem Rules.budget [Fintype V] [DecidableRel G.Adj] (h : Rules G T w p)
    (con : G.Connected) (small : T.toFinset.card ≤ 4) (even : 2 ∣ p) : Budget G T p :=
  assemble.budget even h con small

#print axioms Hobbs.Line.Rules.budget
end Hobbs.Line
end FileDBudget
