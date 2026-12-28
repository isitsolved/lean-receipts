import StairPack
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace Stair
open Finset
set_option maxHeartbeats 4000000
variable {P : Pair} {X : Quad} {s : Profile} {q r k h : ℕ}

def distinctSum (P : Pair) := (partSizes P false).card + (partSizes P true).card

theorem distinct_eq (hp : Ferrers P) : distinctSum P = corners (profile P) := by
  simp only [distinctSum,corners,sizes_count hp]

def Maximizes (q : ℕ) (P : Pair) :=
  Ferrers P ∧ P.card = q ∧ ∀ Q : Pair, Ferrers Q → Q.card = q → distinctSum Q ≤ distinctSum P

abbrev MaxPair (q : ℕ) := {P : Pair // Maximizes q P}

def difference {α : Type} [DecidableEq α] (X Y : Finset α) := ((X \ Y) ∪ (Y \ X)).card

theorem difference_two {α : Type} [DecidableEq α] (X Y : Finset α) (he : X.card=Y.card) :
    difference X Y = 2 ↔ (X ∪ Y).card = X.card + 1 := by
  have h₁ := card_sdiff_add_card X Y
  have h₂ := card_sdiff_add_card Y X
  rw [union_comm] at h₂
  have hd : Disjoint (X \ Y) (Y \ X) := disjoint_left.mpr
    (fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
  rw [difference,card_union_of_disjoint hd]
  omega

def HAdj (x y : MaxPair q) := difference x.val y.val = 2

def Budget (q r : ℕ) := ∀ t : Profile, corners t = r+1 → q < bill t

theorem budget_upper (hb : Budget q r) (hp : Ferrers P) (hq : P.card=q) :
    distinctSum P ≤ r := by
  rw [distinct_eq hp]
  by_contra! h
  let a := min (r+1) (profile P false)
  let s : Profile := fun c => if c then r+1-a else a
  have h₁ : corners s = r+1 := by simp [corners,s,a]
  have h₂ : ∀ c, s c ≤ profile P c := by
    intro c
    unfold corners at h
    cases c <;> simp [s,a]
    omega
  have ht : core s ⊆ core (profile P) := by
    rintro ⟨c,i,j⟩ hx
    rw [core_mem] at hx ⊢
    exact lt_of_lt_of_le hx (h₂ c)
  have hm := card_le_card (ht.trans (core_sub hp))
  rw [core_size,hq] at hm
  exact Nat.not_le.mpr (hb s h₁) hm

theorem budget_fits (hb : Budget q r) (hr : corners s = r) (c : Bool) : q ≤ bill s + s c := by
  have h := hb (bump s c) (by rw [bump_rank,hr])
  rw [bump_size] at h
  omega

theorem labels_maximize (hb : Budget q r) (h : Label q r s X) :
    Maximizes q (shape s X) := by
  refine ⟨ferrers_shape h,shape_size h,?_⟩
  rw [distinct_eq (ferrers_shape h),profile_shape h,h.rank]
  exact fun _ => budget_upper hb

def display (hb : Budget q r) (x : Vertex q r) : MaxPair q :=
  ⟨shape x.val.1 x.val.2,labels_maximize hb x.property⟩

theorem max_rank (hb : Budget q r) (hv : Nonempty (Vertex q r)) (hp : Maximizes q P) :
    distinctSum P=r := by
  obtain ⟨x⟩ := hv
  have h := hp.2.2 _ (ferrers_shape x.property) (shape_size x.property)
  rw [distinct_eq (ferrers_shape x.property),profile_shape x.property,x.property.rank] at h
  exact le_antisymm (budget_upper hb hp.1 hp.2.1) h

theorem display_bijective (hb : Budget q r) (hv : Nonempty (Vertex q r)) :
    Function.Bijective (display hb) := by
  constructor
  · intro x y h
    have hh : shape x.val.1 x.val.2 = shape y.val.1 y.val.2 := congrArg Subtype.val h
    obtain ⟨hs,hx⟩ := shape_injective x.property y.property hh
    exact Subtype.ext (Prod.ext hs hx)
  · intro p
    have he := max_rank hb hv p.property
    rw [distinct_eq p.property.1] at he
    have hq := p.property.2.1
    obtain ⟨X,hx,h⟩ := unpack_label p.property.1
      (by rw [hq];exact budget_fits hb he)
    rw [hq,he] at hx
    exact ⟨⟨(profile p.val,X),hx⟩,Subtype.ext h⟩

noncomputable def ferrersEquiv (hb : Budget q r) (hv : Nonempty (Vertex q r)) :
    Vertex q r ≃ MaxPair q := Equiv.ofBijective _ (display_bijective hb hv)

theorem ferrers_graph (hb : Budget q r) (hv : Nonempty (Vertex q r)) (x y : Vertex q r) :
    HAdj (ferrersEquiv hb hv x) (ferrersEquiv hb hv y) ↔ graph x y := by
  change difference (shape x.val.1 x.val.2) (shape y.val.1 y.val.2) = 2 ↔ _
  rw [difference_two _ _ ((shape_size x.property).trans (shape_size y.property).symm),
    shape_size x.property]
  rfl

theorem square_budget (hk : h < k) : Budget (k*k+h) (2*k-1) := by
  intro a hr
  have := even_budget (s:=a) (k:=k) (by omega)
  nlinarith

theorem product_budget (hk : h ≤ k) : Budget (k*(k+1)+h) (2*k) := by
  intro a hr
  have := odd_budget hr
  nlinarith

theorem tri_base_square (hk : 0 < k) : tri k + tri (k-1) = k*k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_sub_one,tri]
  nlinarith [double_tri l]

theorem square_vertex (hk : h < k) : Nonempty (Vertex (k*k+h) (2*k-1)) := by
  let s : Profile := fun c => if c then k-1 else k
  refine ⟨⟨(s,side false false h),⟨side_young _ _ _,?_,?_,?_⟩⟩⟩
  · intro c
    rw [side_size]
    cases c <;> simp [s] <;> omega
  · simp [bill,s,side_size,tri_base_square (show 0 < k by omega)]
  · simp [corners,s]
    omega

theorem product_vertex (hk : h ≤ k) : Nonempty (Vertex (k*(k+1)+h) (2*k)) := by
  let s : Profile := fun _ => k
  refine ⟨⟨(s,side false false h),⟨side_young _ _ _,?_,?_,?_⟩⟩⟩
  · intro c;rw [side_size];exact hk
  · simp only [bill,s,side_size]
    nlinarith [double_tri k]
  · simp [corners,s];omega

#print axioms ferrers_graph
#print axioms display_bijective
#print axioms max_rank
end Stair

