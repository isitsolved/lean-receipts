import Staircase
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

/-!
# Recovering the maximizing bipartitions from Ferrers diagrams

A corner is a cell with neither an eastern nor a southern neighbor.
Cutting at a missing cell (a,b) assigns each corner to one of the first
a rows or first b columns. At equality every one of these lines has a corner.
This is the geometric form of the staircase splitting lemma.
-/

namespace Stair
set_option maxHeartbeats 3000000
open Finset

variable {P Q : Pair} {c b : Bool} {i j a d : ℕ} {s : Profile} {X : Quad}

def Ferrers (P : Pair) : Prop :=
  ∀ c i j k l, (c,i,j) ∈ P → k ≤ i → l ≤ j → (c,k,l) ∈ P

def tips (P : Pair) (c : Bool) : Pair :=
  P.filter (fun t => t.1 = c ∧ (c,t.2.1+1,t.2.2) ∉ P ∧ (c,t.2.1,t.2.2+1) ∉ P)

def profile (P : Pair) : Profile := fun c => (tips P c).card

def pt (c b : Bool) (i j : ℕ) : Cell := if b then (c,j,i) else (c,i,j)
def row (b : Bool) (t : Cell) := if b then t.2.2 else t.2.1
def col (b : Bool) (t : Cell) := if b then t.2.1 else t.2.2

@[simp] theorem row_pt (c b i j) : row b (pt c b i j) = i := by cases b <;> rfl
@[simp] theorem col_pt (c b i j) : col b (pt c b i j) = j := by cases b <;> rfl
@[simp] theorem pt_flip (c b i j) : pt c (!b) i j = pt c b j i := by cases b <;> rfl

theorem pt_row_col (b : Bool) (t : Cell) : pt t.1 b (row b t) (col b t) = t := by
  cases b <;> rfl

theorem pt_mem (s c b i j) : pt c b i j ∈ core s ↔ i+j<s c := by
  cases b <;> simp [pt,core_mem,Nat.add_comm]

theorem pt_at (s : Profile) (c b i j) :
    atCell s (c,b,i,j) = pt c b i (s c - i + j) := by cases b <;> rfl

theorem tip_iff (P c b i j) : pt c b i j ∈ tips P c ↔
    pt c b i j ∈ P ∧ pt c b (i+1) j ∉ P ∧ pt c b i (j+1) ∉ P := by
  cases b <;> simp [tips,pt,and_comm]

theorem Ferrers.down (h : Ferrers P) {k l : ℕ}
    (hp : pt c b i j ∈ P) (hk : k ≤ i) (hl : l ≤ j) : pt c b k l ∈ P := by
  cases b
  · exact h _ _ _ _ _ hp hk hl
  · exact h _ _ _ _ _ hp hl hk

theorem tip_col_unique (h : Ferrers P) (t u : Cell) (ht : t ∈ tips P c)
    (hu : u ∈ tips P c) (b : Bool) (he : row b t = row b u) : t=u := by
  have h₁ : t = pt c b (row b t) (col b t) := by
    rw [←(mem_filter.mp ht).2.1,pt_row_col]
  have h₂ : u = pt c b (row b u) (col b u) := by
    rw [←(mem_filter.mp hu).2.1,pt_row_col]
  have h₃ : pt c b (row b u) (col b t) ∈ tips P c := by rw [←he,←h₁]; exact ht
  have h₄ : pt c b (row b u) (col b u) ∈ tips P c := by rw [←h₂]; exact hu
  rw [tip_iff] at h₃ h₄
  have eq : col b t = col b u := by
    by_cases e : col b t < col b u
    · exact False.elim (h₃.2.2 (h.down h₄.1 (by omega) e))
    by_cases f : col b u < col b t
    · exact False.elim (h₄.2.2 (h.down h₃.1 (by omega) f))
    omega
  rw [he,eq] at h₁
  exact h₁.trans h₂.symm

/-- The final column of a corner plus one is exactly a distinct positive row length. -/
def partSizes (P : Pair) (c : Bool) := (tips P c).image (fun t => t.2.2+1)

theorem sizes_iff (h : Ferrers P) (c : Bool) (n : ℕ) :
    n ∈ partSizes P c ↔ 0<n ∧ ∃ i, ∀ j, (c,i,j) ∈ P ↔ j<n := by
  constructor
  · intro hn
    obtain ⟨⟨d,i,j⟩,ht,rfl⟩ := mem_image.mp hn
    have hd : d=c := (mem_filter.mp ht).2.1
    subst d
    have ht' := (tip_iff P c false i j).mp ht
    refine ⟨by simp,i,?_⟩
    intro k
    constructor
    · intro hk
      by_contra! hk'
      exact ht'.2.2 (h c i k i _ hk (by omega) hk')
    · exact fun hk => h c i j i k ht'.1 (by omega) (by simp at hk; omega)
  · rintro ⟨hn,i,hi⟩
    let s := (P.filter (fun t => t.1 = c ∧ t.2.2 = n-1)).image (fun t => t.2.1)
    have hs : s.Nonempty := ⟨i,mem_image.mpr ⟨(c,i,n-1),
      mem_filter.mpr ⟨(hi _).mpr (by omega),rfl,rfl⟩,rfl⟩⟩
    let k := s.max' hs
    obtain ⟨⟨d,k',l⟩,ht,he⟩ := mem_image.mp (max'_mem s hs)
    obtain ⟨ht,hc,hl⟩ := mem_filter.mp ht
    change d=c at hc
    change k'=k at he
    change l=n-1 at hl
    subst d k' l
    refine mem_image.mpr ⟨(c,k,n-1),(tip_iff P c false k _).mpr ⟨ht,?_,?_⟩,by simp; omega⟩
    · intro hf
      have : k+1 ≤ k := le_max' s (k+1) (mem_image.mpr ⟨(c,k+1,n-1),
        mem_filter.mpr ⟨hf,rfl,rfl⟩,rfl⟩)
      omega
    · intro hf
      have hk : i ≤ k := le_max' s i (mem_image.mpr
        ⟨(c,i,n-1),mem_filter.mpr ⟨(hi _).mpr (by omega),rfl,rfl⟩,rfl⟩)
      have := (hi n).mp (h c k (n-1+1) i n hf hk (by omega))
      omega

theorem sizes_count (h : Ferrers P) (c : Bool) : (partSizes P c).card = profile P c := by
  unfold partSizes profile
  rw [card_image_of_injOn]
  intro t ht u hu he
  exact tip_col_unique h t u ht hu true (Nat.add_right_cancel he)

def address (b : Bool) (a : ℕ) (t : Cell) :=
  if row b t < a then row b t else a + col b t

theorem addresses_exact (h : Ferrers P) (b : Bool) (a : ℕ) :
    ((tips P c).image (address b a)).card = profile P c := by
  unfold profile
  rw [card_image_of_injOn]
  intro t ht u hu he
  unfold address at he
  split_ifs at he
  · exact tip_col_unique h _ _ ht hu b he
  · omega
  · omega
  · apply tip_col_unique h _ _ ht hu (!b)
    have hh := Nat.add_left_cancel he
    cases b <;> exact hh

theorem gap_bound (h : Ferrers P) (gap : pt c b a d ∉ P) :
    (tips P c).image (address b a) ⊆ range (a+d) := by
  intro k hk
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
  have ht' : pt c b (row b t) (col b t) ∈ P := by
    rw [←(mem_filter.mp ht).2.1,pt_row_col]
    exact (mem_filter.mp ht).1
  rw [mem_range,address]
  split
  · omega
  · have : col b t < d := by
      by_contra! h'
      exact gap (h.down ht' (by omega) h')
    omega

theorem gap_budget (h : Ferrers P) (gap : pt c b a d ∉ P) : profile P c ≤ a+d := by
  have h' := card_le_card (gap_bound h gap)
  rw [addresses_exact h,card_range] at h'
  exact h'

theorem core_sub (h : Ferrers P) : core (profile P) ⊆ P := by
  rintro ⟨c,i,j⟩ hx
  rw [core_mem] at hx
  by_contra h'
  exact Nat.not_le.mpr hx (gap_budget (b:=false) (a:=i) (d:=j) (c:=c) h h')

theorem full_row_tip (h : Ferrers P) (gap : pt c b a d ∉ P)
    (eq : profile P c = a+d) (hi : i<a) : ∃ j, pt c b i j ∈ tips P c := by
  have H := eq_of_subset_of_card_le (gap_bound h gap)
    (by rw [card_range,addresses_exact h,eq])
  have hi' : i ∈ (tips P c).image (address b a) := by rw [H,mem_range]; omega
  obtain ⟨t,ht,he⟩ := mem_image.mp hi'
  have hr : row b t = i := by unfold address at he; split at he <;> omega
  exact ⟨col b t,by rw [←hr,←(mem_filter.mp ht).2.1,pt_row_col]; simpa [(mem_filter.mp ht).2.1]⟩

theorem push_step (h : Ferrers P) (gap : pt c b a d ∉ P)
    (eq : profile P c = a+d) (hi : i<a) (hp : pt c b (i+1) j ∈ P) :
    pt c b i (j+1) ∈ P := by
  obtain ⟨k,hk⟩ := full_row_tip h gap eq hi
  rw [tip_iff] at hk
  have hkj : j<k := by
    by_contra! h'
    exact hk.2.1 (h.down hp (le_refl _) h')
  exact h.down hk.1 (le_refl _) hkj

theorem push_cell {u v : ℕ} (h : Ferrers P) (gap : pt c b a d ∉ P)
    (eq : profile P c = a+d) (hi : i<a) (hp : pt c b i j ∈ P)
    (hu : u ≤ i) (hv : u+v ≤ i+j) : pt c b u v ∈ P := by
  induction i generalizing j with
  | zero =>
    have e : u=0 := by omega
    subst u
    exact h.down hp (le_refl _) (by omega)
  | succ i ih =>
    by_cases e : u=i+1
    · subst u
      exact h.down hp (le_refl _) (by omega)
    · exact ih (by omega) (push_step h gap eq (by omega) hp) (by omega) (by omega)

#print axioms sizes_iff
#print axioms sizes_count
#print axioms core_sub
#print axioms push_cell
end Stair

