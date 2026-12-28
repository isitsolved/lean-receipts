import StairHeight

namespace Stair
open Finset
set_option maxHeartbeats 3400000

variable {X Y : Quad} {u v : Key} {i j n : ℕ}

def choices (X : Quad) :=
  (univ.image (fun a : Pigment => ((a,0):Key))) ∪
    ((support X).image (fun u => (u.1,u.2+1)))

theorem choice_mem (X : Quad) (a : Pigment) (j : ℕ) :
    (a,j) ∈ choices X ↔ j=0 ∨ ∃ l, j=l+1 ∧ (a,l) ∈ support X := by
  simp only [choices,mem_union,mem_image,mem_univ,Prod.mk.injEq,true_and]
  constructor
  · rintro (⟨_,_,e⟩|⟨⟨c,k⟩,hk,e,he⟩)
    · exact Or.inl e.symm
    · change c=a at e
      subst c
      exact Or.inr ⟨k,he.symm,hk⟩
  · rintro (rfl|⟨l,rfl,h⟩)
    · exact Or.inl ⟨a,rfl,rfl⟩
    · exact Or.inr ⟨(a,l),h,rfl,rfl⟩

theorem choices_size (X : Quad) : (choices X).card = (support X).card + 4 := by
  have h : Function.Injective (fun u : Key => (u.1,u.2+1)) := by
    intro x y e
    exact Prod.ext (Prod.mk.inj e).1 (Nat.add_right_cancel (Prod.mk.inj e).2)
  rw [choices,card_union_of_disjoint,card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).1),
    card_image_of_injective _ h,card_univ]
  · simp [Pigment];omega
  · apply disjoint_left.mpr
    intro t h₁ h₂
    obtain ⟨a,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨u,_,he⟩ := mem_image.mp h₂
    have := (Prod.mk.inj he).2
    omega

def addCell (X : Quad) (u : Key) := tile u.1 (height X u.1 u.2) u.2
def child (X : Quad) (u : Key) := insert (addCell X u) X
def children (X : Quad) := (choices X).image (child X)

theorem new_cell (h : Young X) (u : Key) : addCell X u ∉ X := by
  rw [addCell,height_iff h]
  exact lt_irrefl _

theorem child_young (h : Young X) (hu : u ∈ choices X) : Young (child X u) := by
  intro c b i j k l hh hk hl
  rcases mem_insert.mp hh with he|he
  · obtain ⟨a,j'⟩ := u
    change tile (c,b) i j = tile a (height X a j') j' at he
    obtain ⟨ha,e,e'⟩ := tile_inj.mp he
    subst a i j'
    by_cases hx : l=j
    · subst l
      by_cases hy : k=height X (c,b) j
      · subst k;exact mem_insert_self _ _
      · exact mem_insert_of_mem ((height_iff h (c,b) k j).mpr (by omega))
    · rw [choice_mem] at hu
      rcases hu with hz|⟨r,hr,hs⟩
      · omega
      rw [key_mem h] at hs
      simp only at hs
      have := height_mono h (c,b) (show l≤r by omega)
      subst j
      exact mem_insert_of_mem ((height_iff h (c,b) k l).mpr (by omega))
  · exact mem_insert_of_mem (h _ _ _ _ _ _ he hk hl)

theorem children_size (h : Young X) : (children X).card = (support X).card + 4 := by
  have hi : Function.Injective (child X) := by
    intro u v he
    have hm : addCell X u ∈ child X v := by rw [←he];exact mem_insert_self _ _
    have h' := (mem_insert.mp hm).resolve_right (new_cell h _)
    obtain ⟨e,_,e'⟩ := tile_inj.mp h'
    exact Prod.ext e e'
  rw [children,card_image_of_injective _ hi,choices_size]

theorem children_iff (h : Young X) :
    Y ∈ children X ↔ Young Y ∧ X ⊆ Y ∧ Y.card = X.card + 1 := by
  constructor
  · intro hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact ⟨child_young h hu,subset_insert _ _,card_insert_of_notMem (new_cell h _)⟩
  rintro ⟨hy,hs,hc⟩
  have hh := card_sdiff_add_card_eq_card hs
  obtain ⟨⟨c,b,i,j⟩,he⟩ := card_eq_one.mp (show (Y\X).card=1 by omega)
  let a : Pigment := (c,b)
  have hx : tile a i j ∈ Y \ X := by rw [he];exact mem_singleton_self _
  obtain ⟨hey,hnot⟩ := mem_sdiff.mp hx
  have old (k l : ℕ) (hk : k ≤ i) (hl : l≤j) (hn : k < i ∨ l<j) : tile a k l ∈ X := by
    by_contra hn'
    have hm := mem_sdiff.mpr ⟨hy.close hey hk hl,hn'⟩
    rw [he,mem_singleton] at hm
    change tile a k l = tile a i j at hm
    have := tile_inj.mp hm
    omega
  have hi : i = height X a j := by
    rw [height_iff h] at hnot
    by_contra hn
    have ho := old (height X a j) j (by omega) le_rfl (Or.inl (by omega))
    rw [height_iff h] at ho
    omega
  have hchoice : (a,j) ∈ choices X := by
    rw [choice_mem]
    cases j with
    | zero => exact Or.inl rfl
    | succ j =>
      right
      refine ⟨j,rfl,(key_mem h _).mpr ?_⟩
      have ho := old i j le_rfl (by omega) (Or.inr (by omega))
      rw [height_iff h] at ho
      simp only
      omega
  refine mem_image.mpr ⟨(a,j),hchoice,?_⟩
  have h' : addCell X (a,j) = (c,b,i,j) := by rw [hi];rfl
  rw [child,h',←singleton_union,←he,sdiff_union_of_subset hs]

#print axioms children_iff
#print axioms children_size
end Stair

