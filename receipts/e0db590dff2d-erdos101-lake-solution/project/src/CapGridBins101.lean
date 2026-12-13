import CapGridCount101
import Mathlib.Order.Interval.Finset.Nat
namespace CapGridBins101
open Filter Classical
noncomputable section

open Finset CapGridCount101 CapGridPoly101 CapImplicit101
variable {S:Finset ℝ} {m n:ℕ}
def rank (S:Finset ℝ) (x:ℝ) := (S.filter (· < x)).card
def key (S:Finset ℝ) (m:ℕ) (x:ℝ) := rank S x/m

theorem strict {x y:ℝ} (hx:x∈S) (hy:x<y) : rank S x<rank S y := by
  apply card_lt_card
  constructor
  · intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨a,b.trans hy⟩
  intro h
  exact (lt_irrefl x) (mem_filter.mp (h (mem_filter.mpr ⟨hx,hy⟩))).2

theorem inj (S:Finset ℝ) : Set.InjOn (rank S) S := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact ((strict hx h).ne he).elim
  · exact h
  exact ((strict hy h).ne he.symm).elim

theorem capacity (S:Finset ℝ) (hm:0<m) (i:ℕ) :
    (group S (key S m) i).card≤m := by
  have h : (group S (key S m) i).card≤(Ico (i*m) ((i+1)*m)).card := by
    apply card_le_card_of_injOn (rank S)
    · intro x hx
      have he : rank S x/m=i := (in_group.mp hx).2
      apply mem_Ico.mpr
      exact ⟨(Nat.le_div_iff_mul_le hm).mp he.ge,(Nat.div_lt_iff_lt_mul hm).mp (by omega)⟩
    exact fun a ha b hb => inj S (in_group.mp ha).1 (in_group.mp hb).1
  rwa [Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left] at h

theorem width (S:Finset ℝ) (m:ℕ) : (S.image (key S m)).card≤S.card/m+1 := by
  have h : S.image (key S m)⊆range (S.card/m+1) := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le _ _)))
  simpa using card_le_card h

theorem precedes {x y:ℝ} (_hx:x∈S) (hy:y∈S) (h:key S m x<key S m y) : x<y := by
  by_contra! e
  apply h.not_ge
  apply Nat.div_le_div_right
  rcases e.eq_or_lt with he|he
  · rw [he]
  exact (strict hy he).le

theorem axis (S:Finset ℝ) (m:ℕ) :
    ∃ A:Axis, A.s.card≤S.card/m+1 ∧ ∀x∈S, key S m x∈A.s ∧ x∈box A (key S m x) := by
  let f := key S m
  let J := S.image f
  have endpoints (i:ℕ) : ∃l r:ℝ, i∈J → l∈S ∧ r∈S ∧ f l=i ∧ f r=i ∧ l≤r ∧
      ∀x∈S,f x=i → x∈Set.Icc l r := by
    by_cases h:i∈J
    · obtain ⟨x,hx,he⟩ := mem_image.mp h
      let T := group S f i
      have ne:T.Nonempty := ⟨x,in_group.mpr ⟨hx,he⟩⟩
      have l := in_group.mp (T.min'_mem ne)
      have r := in_group.mp (T.max'_mem ne)
      exact ⟨_,_,fun _ => ⟨l.1,r.1,l.2,r.2,T.min'_le _ (T.max'_mem ne),
        fun y hy h' => ⟨T.min'_le _ (in_group.mpr ⟨hy,h'⟩),T.le_max' _ (in_group.mpr ⟨hy,h'⟩)⟩⟩⟩
    exact ⟨0,0,fun hi => (h hi).elim⟩
  choose l r H using endpoints
  have sep (i) (hi:i∈J) (j) (hj:j∈J) (h:i<j) : r i<l j := by
    obtain ⟨_,ri,_,hr,_⟩ := H i hi
    obtain ⟨lj,_,hl,_⟩ := H j hj
    apply precedes (m:=m) ri lj
    change f (r i)<f (l j)
    rwa [hr,hl]
  have ne (i) (hi:i∈J) (j) (hj:j∈J) (x:ℝ) (hx:x∈Set.Icc (l i) (r i))
      (hy:x∈Set.Icc (l j) (r j)) : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · exact ((sep i hi j hj h).not_ge (hy.1.trans hx.2)).elim
    · exact h
    exact ((sep j hj i hi h).not_ge (hx.1.trans hy.2)).elim
  refine ⟨⟨J,l,r,fun i hi => (H i hi).2.2.2.2.1,ne⟩,width S m,?_⟩
  intro x hx
  have hi : f x∈J := mem_image_of_mem f hx
  exact ⟨hi,(H _ hi).2.2.2.2.2 x hx rfl⟩

theorem grid {ι:Type} {E:Finset ι} {X Y:ι→ℝ} {T:Finset ℝ}
    (hs:S.card≤n) (ht:T.card≤n) (hx:∀i∈E,X i∈S) (hy:∀i∈E,Y i∈T)
    (m:ℕ) {f:Poly} {D:ℕ} (hd:f.totalDegree≤D) (hn:f≠0)
    (he:∀i∈E, ev f (X i) (Y i)=0) :
    (E.image fun i => (key S m (X i),key T m (Y i))).card ≤ factor D*(n/m+1) := by
  obtain ⟨A,ha,a⟩ := axis S m
  obtain ⟨B,hb,b⟩ := axis T m
  apply le_trans _ (poly A B (ha.trans (Nat.add_le_add_right (Nat.div_le_div_right hs) _))
    (hb.trans (Nat.add_le_add_right (Nat.div_le_div_right ht) _)) hd hn)
  apply card_le_card
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨ma,ax⟩ := a _ (hx i hi)
  obtain ⟨mb,by'⟩ := b _ (hy i hi)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,_,ax,_,by',he i hi⟩

def link (S:Finset ℝ) (m:ℕ) (x:ℝ) :=
  if x∈S then group S (key S m) (key S m x) else ∅

theorem link_size (S:Finset ℝ) (hm:0<m) (x:ℝ) : (link S m x).card≤m := by
  unfold link;split
  · exact capacity _ hm _
  simp

theorem linked {x y:ℝ} : y∈link S m x ↔ x∈S ∧ y∈S ∧ key S m y=key S m x := by
  unfold link;split <;> simp_all

theorem symmetric {x y:ℝ} (h:y∈link S m x) : x∈link S m y := by
  obtain ⟨a,b,c⟩ := linked.mp h
  exact linked.mpr ⟨b,a,c.symm⟩


end
end CapGridBins101
#print axioms CapGridBins101.capacity
#print axioms CapGridBins101.width
#print axioms CapGridBins101.axis
#print axioms CapGridBins101.grid
#print axioms CapGridBins101.link_size
#print axioms CapGridBins101.linked
#print axioms CapGridBins101.symmetric
