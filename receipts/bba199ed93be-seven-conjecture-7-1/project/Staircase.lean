import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

/-! The labelled model from Lyudogovskiy Lemma 3.1. Each of the four diagrams
    is an order ideal of Nat × Nat. The first Boolean indicates the component
    of the bipartition and the second selects the upper or lower addition.
    Row and column coordinates of Ferrers diagrams start at zero. -/
namespace Stair
set_option maxHeartbeats 3000000
abbrev Mark := Bool × Bool × Nat × Nat
abbrev Cell := Bool × Nat × Nat
abbrev Quad := Finset Mark
abbrev Pair := Finset Cell
abbrev Profile := Bool → Nat

def Young (X : Quad) : Prop :=
  ∀ c b i j i' j', (c,b,i,j) ∈ X → i' ≤ i → j' ≤ j → (c,b,i',j') ∈ X

def atCell (s : Profile) : Mark → Cell
  | (c,false,i,j) => (c,i,s c - i + j)
  | (c,true,i,j) => (c,s c - i + j,i)

def extra (s : Profile) (X : Quad) := X.image (atCell s)

def diagonal (s : Profile) (c : Bool) : Pair :=
  (range (s c + 1)).image (fun i => (c,i,s c-i))

variable {s : Profile} {X Y : Quad} {c b : Bool} {i j : Nat}

theorem young_union (hx : Young X) (hy : Young Y) : Young (X ∪ Y) := by
  intro c b i j u v he hu hv
  simp only [mem_union] at he ⊢
  exact he.imp (fun h => hx _ _ _ _ _ _ h hu hv) (fun h => hy _ _ _ _ _ _ h hu hv)

theorem width (hx : Young X) (h : (c,b,i,j) ∈ X) : i < X.card := by
  let f := fun k : Nat => ((c,b,k,0) : Mark)
  have hi : Function.Injective f := by
    intro a d e
    simpa [f] using e
  have hs : (range (i+1)).image f ⊆ X := by
    intro x he
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    exact hx _ _ _ _ _ _ h (by simp at hk; omega) (by omega)
  have H := card_le_card hs
  rw [card_image_of_injective _ hi,card_range] at H
  omega

theorem diag_size (s : Profile) (c : Bool) : (diagonal s c).card = s c + 1 := by
  unfold diagonal
  rw [card_image_of_injective,card_range]
  intro a b h
  simp at h
  exact h.1

theorem diag_mem (s : Profile) (c c' : Bool) (u v : Nat) :
    (c',u,v) ∈ diagonal s c ↔ c'=c ∧ u+v=s c := by
  simp only [diagonal,mem_image,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨k,hk,hc,rfl,rfl⟩; exact ⟨hc.symm,by omega⟩
  · rintro ⟨rfl,he⟩; exact ⟨u,by omega,rfl,rfl,by omega⟩

theorem collision_fills (hx : Young X) {i j k l : Nat}
    (ha : (c,false,i,j) ∈ X) (hb : (c,true,k,l) ∈ X)
    (hc : atCell s (c,false,i,j) = atCell s (c,true,k,l)) :
    diagonal s c ⊆ extra s X := by
  simp [atCell] at hc
  intro z hz
  obtain ⟨d,u,v⟩ := z
  obtain ⟨rfl,he⟩ := (diag_mem _ _ _ _ _).mp hz
  by_cases h : u ≤ i
  · apply mem_image.mpr
    refine ⟨(d,false,u,0),hx _ _ _ _ _ _ ha h (by omega),?_⟩
    simp [atCell]; omega
  · apply mem_image.mpr
    refine ⟨(d,true,v,0),hx _ _ _ _ _ _ hb (by omega) (by omega),?_⟩
    simp [atCell]; omega

theorem collision_or_inj (s : Profile) (hx : Young X) :
    Set.InjOn (atCell s) X ∨ ∃ c, diagonal s c ⊆ extra s X := by
  by_cases h : ∃ c, diagonal s c ⊆ extra s X
  · exact Or.inr h
  left
  rintro ⟨c,b,i,j⟩ ha ⟨d,e,k,l⟩ hb he
  change (c,b,i,j) ∈ X at ha
  change (d,e,k,l) ∈ X at hb
  have eq : c=d := by
    have t := congrArg Prod.fst he
    cases b <;> cases e <;> exact t
  subst d
  cases b <;> cases e
  · simp [atCell] at he; simp; omega
  · exact False.elim (h ⟨c,collision_fills hx ha hb he⟩)
  · exact False.elim (h ⟨c,collision_fills hx hb ha he.symm⟩)
  · simp [atCell] at he; simp; omega

theorem extra_small (s : Profile) (hx : Young X)
    (h : ∀ c, (extra s X).card ≤ s c) : (extra s X).card = X.card := by
  rcases collision_or_inj s hx with hi | ⟨d,hd⟩
  · exact card_image_of_injOn hi
  · have ht := card_le_card hd
    rw [diag_size] at ht
    have := h d
    omega

theorem extra_size (s : Profile) (hx : Young X)
    (h : ∀ c, X.card ≤ s c) : (extra s X).card = X.card :=
  extra_small s hx (fun c => Nat.le_trans card_image_le (h c))

theorem extra_ne (s : Profile) (hx : Young X) (hy : Young Y)
    (h : ∀ c, X.card ≤ s c) (he : X.card=Y.card) (hne : X ≠ Y) :
    X.card < (extra s (X ∪ Y)).card := by
  by_contra! ht
  have hu := extra_small s (young_union hx hy) (fun c => Nat.le_trans ht (h c))
  rw [hu] at ht
  apply hne
  exact (eq_of_subset_of_card_le (subset_union_left (s₂:=Y)) ht).trans
    (eq_of_subset_of_card_le subset_union_right (by omega)).symm

/-- Same-profile adjacency splits into ordinary moves in four labelled
    partitions, and the completion of the first outside diagonal. -/
theorem same_profile (s : Profile) (hx : Young X) (hy : Young Y)
    (h : ∀ c, X.card ≤ s c) (he : X.card=Y.card) (hne : X ≠ Y) :
    (extra s X ∪ extra s Y).card = X.card + 1 ↔
    (X ∪ Y).card = X.card+1 ∨
      ∃ c, X.card = s c ∧ extra s X ∪ extra s Y = diagonal s c := by
  have hj : extra s X ∪ extra s Y = extra s (X ∪ Y) := by
    simp [extra,image_union]
  rw [hj]
  constructor
  · intro ha
    rcases collision_or_inj s (young_union hx hy) with hi | ⟨d,hd⟩
    · left; unfold extra at ha; rw [card_image_of_injOn hi] at ha; exact ha
    · have ho := card_le_card hd
      rw [diag_size] at ho
      have hh := h d
      refine Or.inr ⟨d,by omega,?_⟩
      exact (eq_of_subset_of_card_le hd (by rw [diag_size]; omega)).symm
  · rintro (ho | ⟨d,hd,hd'⟩)
    · have hlo := extra_ne s hx hy h he hne
      have hhi : (extra s (X ∪ Y)).card ≤ (X∪Y).card := card_image_le
      omega
    · rw [hd',diag_size,hd]

theorem stable_same_profile (s : Profile) (hx : Young X) (hy : Young Y)
    (h : ∀ c, X.card < s c) (he : X.card=Y.card) (hne : X ≠ Y) :
    (extra s X ∪ extra s Y).card = X.card+1 ↔ (X ∪ Y).card = X.card+1 := by
  rw [same_profile s hx hy (fun c => (h c).le) he hne]
  constructor
  · rintro (ho | ⟨c,hc,_⟩)
    · exact ho
    · have := h c; omega
  · exact Or.inl

#print axioms same_profile
#print axioms stable_same_profile

end Stair

namespace Stair
set_option maxHeartbeats 4000000
open Finset

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

def corners (s : Profile) := s false + s true
def bill (s : Profile) := tri (s false) + tri (s true)

def triangle (c : Bool) : Nat → Pair
  | 0 => ∅
  | n+1 => triangle c n ∪ diagonal (fun _ => n) c

def core (s : Profile) := triangle false (s false) ∪ triangle true (s true)
def shape (s : Profile) (X : Quad) := core s ∪ extra s X

def bump (s : Profile) (c : Bool) : Profile :=
  fun d => if d=c then s d +1 else s d

/-- A valid quadruple in the profile table of the source. -/
structure Label (q r : Nat) (s : Profile) (X : Quad) : Prop where
  young : Young X
  fits : ∀ c, X.card ≤ s c
  size : bill s + X.card = q
  rank : corners s = r

theorem triangle_mem (c d n i j) :
    (d,i,j) ∈ triangle c n ↔ d=c ∧ i+j<n := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    rw [triangle,mem_union,ih,diag_mem]
    by_cases h : d=c <;> simp [h]
    omega

theorem triangle_size (c n) : (triangle c n).card = tri n := by
  induction n with
  | zero => simp [triangle,tri]
  | succ n ih =>
    rw [triangle,card_union_of_disjoint,ih,diag_size,tri]
    apply disjoint_left.mpr
    rintro ⟨a,i,j⟩ hx hy
    rw [triangle_mem] at hx
    rw [diag_mem] at hy
    omega

theorem core_size (s) : (core s).card = bill s := by
  unfold core bill
  rw [card_union_of_disjoint,triangle_size,triangle_size]
  apply disjoint_left.mpr
  rintro ⟨a,i,j⟩ hx hy
  rw [triangle_mem] at hx hy
  exact Bool.false_ne_true (hx.1.symm.trans hy.1)

theorem core_mem (s c i j) : (c,i,j) ∈ core s ↔ i+j<s c := by
  cases c <;> simp [core,triangle_mem]

theorem bump_size (s c) : bill (bump s c) = bill s + (s c+1) := by
  cases c <;> simp [bill,bump,tri] <;> omega

theorem bump_rank (s c) : corners (bump s c) = corners s + 1 := by
  cases c <;> simp [corners,bump] <;> omega

theorem core_bump (s c) : core (bump s c) = core s ∪ diagonal s c := by
  ext ⟨d,i,j⟩
  rw [core_mem,mem_union,core_mem,diag_mem]
  by_cases h : d=c <;> simp [bump,h]
  omega

theorem separate (s X) : Disjoint (core s) (extra s X) := by
  apply disjoint_left.mpr
  intro v hv he
  obtain ⟨⟨c,b,i,j⟩,hm,rfl⟩ := mem_image.mp he
  cases b <;> simp [atCell,core_mem] at hv <;> omega

theorem shape_size {q r s X} (h : Label q r s X) : (shape s X).card=q := by
  rw [shape,card_union_of_disjoint (separate s X),core_size,
    extra_size _ h.young h.fits,h.size]

theorem shape_union (s X Y) :
    shape s X ∪ shape s Y = core s ∪ extra s (X ∪ Y) := by
  ext z
  simp only [shape,extra,image_union,mem_union]
  tauto

theorem shape_union_size (s X Y) :
    (shape s X ∪ shape s Y).card = bill s + (extra s X ∪ extra s Y).card := by
  rw [shape_union,card_union_of_disjoint (separate s (X ∪ Y)),core_size]
  simp [extra,image_union]

theorem larger_diagram {s t : Profile} {X Y : Quad} {c : Bool}
    (hc : s c < t c) : core (bump s c) ⊆ shape s X ∪ shape t Y := by
  rintro ⟨b,i,j⟩ hm
  rw [core_bump,mem_union,diag_mem] at hm
  simp only [shape,mem_union,core_mem] at hm ⊢
  rcases hm with h | ⟨rfl,h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl (by omega))

theorem same_rank_increase {s t : Profile} (hr : corners s=corners t) (hne : s≠t) :
    ∃ c, s c < t c := by
  by_contra! h
  have hf := h false
  have ht := h true
  unfold corners at hr
  apply hne
  funext b
  cases b <;> omega

theorem shape_injective {q r s X t Y}
    (hx : Label q r s X) (hy : Label q r t Y) (h : shape s X = shape t Y) :
    s=t ∧ X=Y := by
  have hq := hx.size
  have ht : s=t := by
    by_contra hn
    obtain ⟨c,hc⟩ := same_rank_increase (hx.rank.trans hy.rank.symm) hn
    have hsub := card_le_card (larger_diagram (X:=X) (Y:=Y) hc)
    rw [h,union_idempotent,shape_size hy,core_size,bump_size] at hsub
    have := hx.fits c
    omega
  subst t
  refine ⟨rfl, ?_⟩
  by_contra hn
  have he : X.card=Y.card := by have := hy.size; omega
  have hlo := extra_ne s hx.young hy.young hx.fits he hn
  have hs := shape_union_size s X Y
  rw [h,union_idempotent,shape_size hy] at hs
  unfold extra at hlo hs
  rw [image_union] at hlo
  omega

/-- Single-cell edges on bipartitions decoded from the four diagrams.
    A union of q+1 cells means the symmetric difference is exactly two. -/
def Adj (q : Nat) (s : Profile) (X : Quad) (t : Profile) (Y : Quad) :=
  (shape s X ∪ shape t Y).card = q+1

def Ordinary (s : Profile) (X : Quad) (t : Profile) (Y : Quad) :=
  s=t ∧ (X∪Y).card = X.card+1

def FromStaircases (q r : Nat) (s : Profile) (X : Quad) (t : Profile) (Y : Quad) :=
  ∃ a : Profile, corners a = r+1 ∧ bill a = q+1 ∧ shape s X ∪ shape t Y = core a

theorem edge_classification {q r s X t Y}
    (hx : Label q r s X) (hy : Label q r t Y) :
    Adj q s X t Y ↔ Ordinary s X t Y ∨ FromStaircases q r s X t Y := by
  have hq := hx.size
  constructor
  · intro ha
    unfold Adj at ha
    by_cases hh : s=t
    · subst t
      have he : X.card=Y.card := by have := hy.size; omega
      have hn : X ≠ Y := by
        intro e
        subst Y
        rw [union_idempotent,shape_size hx] at ha
        omega
      rw [shape_union_size] at ha
      have hh := (same_profile s hx.young hy.young hx.fits he hn).mp (by omega)
      rcases hh with ho | ⟨c,hc,hc'⟩
      · exact Or.inl ⟨rfl,ho⟩
      · right
        refine ⟨bump s c,by rw [bump_rank,hx.rank],by rw [bump_size]; omega,?_⟩
        rw [shape_union,core_bump,←hc']
        simp [extra,image_union]
    · obtain ⟨c,hc⟩ := same_rank_increase (hx.rank.trans hy.rank.symm) hh
      have hs := larger_diagram (X:=X) (Y:=Y) hc
      have hsize := card_le_card hs
      rw [core_size,bump_size] at hsize
      have hf := hx.fits c
      right
      refine ⟨bump s c,by rw [bump_rank,hx.rank],by rw [bump_size]; omega,?_⟩
      exact (eq_of_subset_of_card_le hs (by rw [core_size,bump_size]; omega)).symm
  · rintro (⟨rfl,ho⟩ | ⟨a,_,hb,hu⟩)
    · have he : X.card=Y.card := by have := hy.size; omega
      have hn : X≠Y := by
        intro e
        subst Y
        rw [union_idempotent] at ho
        omega
      have hh := (same_profile s hx.young hy.young hx.fits he hn).mpr (Or.inl ho)
      unfold Adj
      rw [shape_union_size,hh]
      omega
    · unfold Adj; rw [hu,core_size,hb]

theorem stable {q r s X t Y} (hx : Label q r s X) (hy : Label q r t Y)
    (h : ∀ a : Profile, corners a = r+1 → q+1 < bill a) :
    Adj q s X t Y ↔ Ordinary s X t Y := by
  rw [edge_classification hx hy]
  constructor
  · rintro (ho | ⟨a,hr,hb,_⟩)
    · exact ho
    · have := h a hr; omega
  · exact Or.inl

#print axioms shape_injective
#print axioms edge_classification
#print axioms stable
end Stair

namespace Stair
set_option maxHeartbeats 4000000

def Gap (q r : Nat) := ∀ a : Profile, corners a = r+1 → q+1 < bill a

def raiseBoth (s : Profile) : Profile := fun c => s c + 1
def lowerBoth (s : Profile) : Profile := fun c => s c - 1

theorem bill_raise (s) : bill (raiseBoth s) = bill s + corners s + 2 := by
  simp only [bill,corners,raiseBoth,tri]
  omega

theorem rank_raise (s) : corners (raiseBoth s) = corners s + 2 := by
  simp only [corners,raiseBoth]
  omega

theorem labels_raise {q r s X} (h : Label q r s X) :
    Label (q+r+2) (r+2) (raiseBoth s) X := by
  refine ⟨h.young,fun c => Nat.le_succ_of_le (h.fits c),?_, by rw [rank_raise,h.rank]⟩
  rw [bill_raise,h.rank]
  have := h.size
  omega

theorem all_positive {q r s X} (hg : Gap q r) (h : Label (q+r+2) (r+2) s X) :
    ∀ c, 0 < s c := by
  let a : Profile := fun c => if c then 0 else r+1
  have hh := hg a (by simp [a,corners])
  simp [bill,a,tri] at hh
  have hs := h.size
  have hc := h.rank
  unfold corners at hc
  unfold bill at hs
  intro c
  cases c
  · by_contra! hf
    have ht : s true=r+2 := by omega
    rw [ht,tri,tri] at hs
    omega
  · by_contra! ht
    have hf : s false=r+2 := by omega
    rw [hf,tri,tri] at hs
    omega

theorem raise_lower {q r s X} (hg : Gap q r) (h : Label (q+r+2) (r+2) s X) :
    raiseBoth (lowerBoth s) = s := by
  funext c
  have := all_positive hg h c
  simp only [raiseBoth,lowerBoth]; omega

theorem labels_lower {q r s X} (hg : Gap q r) (h : Label (q+r+2) (r+2) s X) :
    Label q r (lowerBoth s) X := by
  have he := raise_lower hg h
  have ht := rank_raise (lowerBoth s)
  rw [he,h.rank] at ht
  have hb := bill_raise (lowerBoth s)
  rw [he] at hb
  have hm := h.size
  refine ⟨h.young,?_,by omega, by omega⟩
  intro c
  have hb' := hg (bump (lowerBoth s) c) (by rw [bump_rank]; omega)
  rw [bump_size] at hb'
  omega

abbrev Vertex (q r : Nat) := { u : Profile × Quad // Label q r u.1 u.2 }

def graph {q r : Nat} (x y : Vertex q r) := Adj q x.val.1 x.val.2 y.val.1 y.val.2

def nextOrder {q r : Nat} (hg : Gap q r) : Vertex q r ≃ Vertex (q+r+2) (r+2) where
  toFun x := ⟨(raiseBoth x.val.1,x.val.2),labels_raise x.property⟩
  invFun x := ⟨(lowerBoth x.val.1,x.val.2),labels_lower hg x.property⟩
  left_inv := by
    intro x
    apply Subtype.ext
    change (lowerBoth (raiseBoth x.val.1),x.val.2) = (x.val.1,x.val.2)
    have h : lowerBoth (raiseBoth x.val.1) = x.val.1 := by
      funext c
      simp [lowerBoth,raiseBoth]
    rw [h]
  right_inv := by
    intro x
    apply Subtype.ext
    change (raiseBoth (lowerBoth x.val.1),x.val.2) = (x.val.1,x.val.2)
    rw [raise_lower hg x.property]

theorem graph_iso {q r : Nat} (hg : Gap q r) (hg' : Gap (q+r+2) (r+2))
    (x y : Vertex q r) :
    graph (nextOrder hg x) (nextOrder hg y) ↔ graph x y := by
  change Adj (q+r+2) (raiseBoth x.val.1) x.val.2 (raiseBoth y.val.1) y.val.2 ↔
    Adj q x.val.1 x.val.2 y.val.1 y.val.2
  rw [stable (labels_raise x.property) (labels_raise y.property) hg',
    stable x.property y.property hg]
  simp only [Ordinary]
  have he : ∀ a b, raiseBoth a = raiseBoth b ↔ a=b := by
    intro a b
    constructor
    · intro h
      funext c
      have := congrFun h c
      simpa [raiseBoth] using this
    · intro h; rw [h]
  rw [he]

theorem double_tri (n : Nat) : 2*tri n = n*(n+1) := by
  induction n with
  | zero => simp [tri]
  | succ n ih => rw [tri]; nlinarith

theorem even_budget {s : Profile} {k : Nat} (hr : corners s=2*k) :
    k*(k+1) ≤ bill s := by
  unfold corners at hr
  unfold bill
  have h1 := double_tri (s false)
  have h2 := double_tri (s true)
  have h3 := congrArg (fun x : Nat => x*x) hr
  simp only at h3
  rcases Nat.le_total (s false) (s true) with h|h
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd] at h2 h3 hr ⊢
    nlinarith
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd] at h1 h3 hr ⊢
    nlinarith

theorem odd_budget {s : Profile} {k : Nat} (hr : corners s=2*k+1) :
    (k+1)*(k+1) ≤ bill s := by
  unfold corners at hr
  unfold bill
  have h1 := double_tri (s false)
  have h2 := double_tri (s true)
  have h3 := congrArg (fun x : Nat => x*x) hr
  simp only at h3
  rcases Nat.lt_or_ge (s false) (s true) with h|h
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd] at h2 h3 hr ⊢
    nlinarith
  · have h' : s true < s false := by omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h'
    rw [hd] at h1 h3 hr ⊢
    nlinarith

theorem square_gap {k h : Nat} (hk : h+2 ≤ k) : Gap (k*k+h) (2*k-1) := by
  intro a hr
  have hh := even_budget (s:=a) (k:=k) (by omega)
  nlinarith

theorem product_gap {k h : Nat} (hk : h+1 ≤ k) : Gap (k*(k+1)+h) (2*k) := by
  intro a hr
  have hh := odd_budget hr
  nlinarith

theorem square_iso {k h : Nat} (hk : h+2 ≤ k) :
    ∃ e : Vertex (k*k+h) (2*k-1) ≃ Vertex ((k+1)*(k+1)+h) (2*(k+1)-1),
    ∀ x y, graph (e x) (e y) ↔ graph x y := by
  have he : (k+1)*(k+1)+h = k*k+h+(2*k-1)+2 := by
    have hh : 2*k-1+1=2*k := by omega
    nlinarith
  have hr : 2*(k+1)-1 = 2*k-1+2 := by omega
  have hg := square_gap (k:=k+1) (h:=h) (by omega)
  rw [he,hr] at hg ⊢
  exact ⟨nextOrder (square_gap hk), graph_iso _ hg⟩

theorem product_iso {k h : Nat} (hk : h+1 ≤ k) :
    ∃ e : Vertex (k*(k+1)+h) (2*k) ≃ Vertex ((k+1)*(k+1+1)+h) (2*(k+1)),
    ∀ x y, graph (e x) (e y) ↔ graph x y := by
  have he : (k+1)*(k+1+1)+h = k*(k+1)+h+2*k+2 := by ring
  have hr : 2*(k+1) = 2*k+2 := by omega
  have hg := product_gap (k:=k+1) (h:=h) (by omega)
  rw [he,hr] at hg ⊢
  exact ⟨nextOrder (product_gap hk), graph_iso _ hg⟩

#print axioms square_iso
#print axioms product_iso
end Stair


namespace Stair
open Finset
set_option maxHeartbeats 5000000
set_option linter.unnecessarySeqFocus false

def side (c b : Bool) (n : Nat) : Quad :=
  (range n).image (fun i => (c,b,i,0))

theorem side_mem (c b d e : Bool) (n i j : Nat) :
    (d,e,i,j) ∈ side c b n ↔ d=c ∧ e=b ∧ i<n ∧ j=0 := by
  simp [side]; tauto

theorem side_size (c b n) : (side c b n).card = n := by
  unfold side
  rw [card_image_of_injective,card_range]
  intro a b he
  simpa using he

theorem side_disjoint (c i j) : Disjoint (side c false i) (side c true j) := by
  apply disjoint_left.mpr
  rintro ⟨d,e,k,l⟩ ha hb
  simp [side_mem] at ha hb
  exact Bool.false_ne_true (ha.2.1.symm.trans hb.2.1)

theorem side_young (c b n) : Young (side c b n) := by
  intro d e i j i' j' he hx hy
  simp only [side_mem] at he ⊢
  exact ⟨he.1,he.2.1,by omega,by omega⟩

def cut (c : Bool) (s i : Nat) : Quad := side c false i ∪ side c true (s-i)

theorem cut_size (c s i) (hi : i ≤ s) : (cut c s i).card = s := by
  rw [cut,card_union_of_disjoint (side_disjoint _ _ _),side_size,side_size]
  omega

theorem side_sup (c b i j) (h : i ≤ j) : side c b i ⊆ side c b j := by
  rintro ⟨d,e,k,l⟩ he
  simp only [side_mem] at he ⊢
  exact ⟨he.1,he.2.1,by omega,he.2.2.2⟩

theorem cut_union (c s i j) (hij : i ≤ j) (hj : j ≤ s) :
    (cut c s i ∪ cut c s j).card = s+(j-i) := by
  have he : cut c s i ∪ cut c s j = side c false j ∪ side c true (s-i) := by
    ext ⟨d,e,k,l⟩
    simp only [cut,mem_union,side_mem]
    by_cases hd : d=c <;> cases e <;> simp [hd] <;> omega
  rw [he,card_union_of_disjoint (side_disjoint _ _ _),side_size,side_size]
  omega

theorem cut_ordinary (s : Profile) (c : Bool) (i j : Nat)
    (hij : i < j) (hj : j ≤ s c) :
    Ordinary s (cut c (s c) i) s (cut c (s c) j) ↔ j=i+1 := by
  rw [Ordinary,cut_union c (s c) i j hij.le hj,cut_size c (s c) i (hij.le.trans hj),and_iff_right rfl]
  omega

theorem cut_extra (s : Profile) (c : Bool) (i : Nat) (hi : i ≤ s c) :
    extra s (cut c (s c) i) = (diagonal s c).erase (c,i,s c-i) := by
  ext ⟨d,k,l⟩
  rw [mem_erase,diag_mem]
  constructor
  · intro h
    obtain ⟨⟨b,e,r,t⟩,he,eq⟩ := mem_image.mp h
    simp only [cut,mem_union,side_mem] at he
    rcases he with ⟨rfl,rfl,hlt,rfl⟩ | ⟨rfl,rfl,hlt,rfl⟩
    all_goals simp [atCell] at eq
    all_goals obtain ⟨rfl,rfl,rfl⟩ := eq
    all_goals simp <;> omega
  · rintro ⟨hne,rfl,hk⟩
    simp at hne
    by_cases h : k<i
    · refine mem_image.mpr ⟨(d,false,k,0),?_,?_⟩
      · simp [cut,side_mem,h]
      · simp [atCell]; omega
    · refine mem_image.mpr ⟨(d,true,l,0),?_,?_⟩
      · simp [cut,side_mem]; omega
      · simp [atCell]; omega

theorem cut_shape (s : Profile) (c : Bool) (i : Nat) (hi : i ≤ s c) :
    shape s (cut c (s c) i) = (core (bump s c)).erase (c,i,s c-i) := by
  rw [shape,cut_extra _ _ _ hi,core_bump]
  have hn : (c,i,s c-i) ∉ core s := by rw [core_mem]; omega
  ext x
  by_cases he : x=(c,i,s c-i)
  · simp [he,hn]
  · simp [he]

theorem cut_label (s : Profile) (c : Bool) (i : Nat) (hi : i ≤ s c)
    (hm : ∀ d, s c ≤ s d) :
    Label (bill s + s c) (corners s) s (cut c (s c) i) := by
  constructor
  · exact young_union (side_young _ _ _) (side_young _ _ _)
  · intro d; rw [cut_size _ _ _ hi]; exact hm d
  · rw [cut_size _ _ _ hi]
  · rfl

theorem across_deletions (s t : Profile) (i j : Nat)
    (h : bump s false = bump t true) (hi : i ≤ s false) (hj : j ≤ t true) :
    Adj (bill s+s false) s (cut false (s false) i) t (cut true (t true) j) ∧
    ¬Ordinary s (cut false (s false) i) t (cut true (t true) j) := by
  constructor
  · unfold Adj
    rw [cut_shape s false _ hi,cut_shape t true _ hj,←h]
    have hh : ∀ (X : Pair) (a b : Cell), a ≠ b → X.erase a ∪ X.erase b = X := by
      intro X a b hn
      ext z
      simp only [mem_union,mem_erase]
      by_cases h : z=a
      · subst z; simp [hn]
      · tauto
    rw [hh _ _ _ (by simp),core_size,bump_size]
    omega
  · intro he
    have heq := he.1
    have hf := congrFun h false
    simp [heq,bump] at hf

theorem staircase_deletions (s : Profile) (c : Bool) (i j : Nat)
    (hij : i < j) (hj : j ≤ s c) :
    Adj (bill s+s c) s (cut c (s c) i) s (cut c (s c) j) ∧
    (¬Ordinary s (cut c (s c) i) s (cut c (s c) j) ↔ i+1<j) := by
  constructor
  · unfold Adj
    rw [cut_shape s c _ (hij.le.trans hj),cut_shape s c _ hj]
    have hh : ∀ (X : Pair) (a b : Cell), a ≠ b → X.erase a ∪ X.erase b = X := by
      intro X a b hn
      ext z
      simp only [mem_union,mem_erase]
      by_cases h : z=a
      · subst z; simp [hn]
      · tauto
    rw [hh _ _ _ (by simp; omega), core_size, bump_size]
    omega
  · rw [cut_ordinary _ _ _ _ hij hj]
    omega

def innerRows : Nat → Finset (Nat × Nat)
  | 0 => ∅
  | n+1 => innerRows n ∪ (range (n-1)).image (fun i => (i,n))

theorem inner_mem (n i j) : (i,j) ∈ innerRows n ↔ j<n ∧ i+1<j := by
  induction n with
  | zero => simp [innerRows]
  | succ n ih =>
    rw [innerRows,mem_union,ih]
    simp; omega

theorem inner_size (n) : 2*(innerRows n).card + 3*n = n*n + 2 ∨ n=0 := by
  induction n with
  | zero => right; rfl
  | succ n ih =>
    left
    rw [innerRows,card_union_of_disjoint,card_image_of_injective,card_range]
    · rcases ih with h | rfl
      · by_cases hn : n=0
        · subst n; simp [innerRows]
        · have : n-1+1=n := by omega
          nlinarith
      · simp [innerRows]
    · intro a b he; simpa using he
    · apply disjoint_left.mpr
      rintro ⟨i,j⟩ ha hb
      rw [inner_mem] at ha
      simp at hb
      omega

/-- The three parts of the unordered extra-edge index set. -/
def extraPairs (a b : Nat) : Finset (Nat × Nat × Nat) :=
  (innerRows a).image (fun t => (0,t)) ∪
  (innerRows b).image (fun t => (1,t)) ∪
  (range a ×ˢ range b).image (fun t => (2,t))

theorem extra_pairs_mem (a b tag i j : Nat) :
    (tag,i,j) ∈ extraPairs a b ↔
    (tag=0 ∧ j<a ∧ i+1<j) ∨ (tag=1 ∧ j<b ∧ i+1<j) ∨ (tag=2 ∧ i<a ∧ j<b) := by
  simp only [extraPairs,mem_union,mem_image,Prod.mk.injEq,mem_product,mem_range]
  simp only [exists_eq_right_right,inner_mem]
  grind

theorem extra_pairs_size (a b : Nat) (ha : 0<a) (hb : 0<b) :
    2*(extraPairs a b).card + 3*(a+b) = (a+b)*(a+b)+4 := by
  have hu : ∀ i j (A B : Finset (Nat × Nat)), i ≠ j →
      Disjoint (A.image (fun t => ((i:Nat),t))) (B.image (fun t => (j,t))) := by
    intro i j A B h
    apply disjoint_left.mpr
    rintro ⟨t,x⟩ ht hx; simp at ht hx; grind
  have hc : ∀ i (A : Finset (Nat × Nat)), (A.image (fun t => ((i:Nat),t))).card = A.card := by
    intro i A
    apply card_image_of_injective
    intro x y h; simpa using h
  rw [extraPairs,card_union_of_disjoint,card_union_of_disjoint (hu _ _ _ _ (by decide)),hc,hc,hc,card_product,card_range,card_range]
  · have hh := (inner_size a).resolve_right (by omega)
    have hg := (inner_size b).resolve_right (by omega)
    nlinarith
  · exact disjoint_union_left.mpr ⟨hu _ _ _ _ (by decide),hu _ _ _ _ (by decide)⟩

theorem square_extra (h : Nat) : (extraPairs (h+1) (h+1)).card = 2*h*h+h+1 := by
  have := extra_pairs_size (h+1) (h+1) (by omega) (by omega)
  nlinarith

theorem product_extra (h : Nat) (hpos : 1≤h) :
    (extraPairs h (h+1)).card + (extraPairs (h+1) h).card +2*h = 4*h*h+2 := by
  have := extra_pairs_size h (h+1) (by omega) (by omega)
  have hh := extra_pairs_size (h+1) h (by omega) (by omega)
  nlinarith

#print axioms staircase_deletions
#print axioms square_extra
#print axioms product_extra
end Stair

#print axioms Stair.across_deletions
