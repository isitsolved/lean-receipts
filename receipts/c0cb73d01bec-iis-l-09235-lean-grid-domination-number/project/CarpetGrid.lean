import CarpetGeometry

namespace Carpet

/-- Coordinates in the 3 by 3 cell with its center deleted. -/
def offset : Loc → Block
  | .mid s => ![(0,1),(1,2),(2,1),(1,0)] s
  | .corner s => ![(0,0),(0,2),(2,2),(2,0)] s

def cell (v : Vertex) : Block :=
  (3*v.1.1+(offset v.2).1, 3*v.1.2+(offset v.2).2)

theorem offset_range (l : Loc) :
    0 ≤ (offset l).1 ∧ (offset l).1 ≤ 2 ∧ 0 ≤ (offset l).2 ∧ (offset l).2 ≤ 2 ∧
    offset l ≠ (1,1) := by
  cases l with
  | mid s => fin_cases s <;> decide
  | corner s => fin_cases s <;> decide

theorem offset_injective : Function.Injective offset := by
  intro x y
  cases x with
  | mid a | corner a =>
    cases y with
    | mid b | corner b => fin_cases a <;> fin_cases b <;> decide

theorem cell_injective : Function.Injective cell := by
  rintro ⟨⟨a,b⟩,l⟩ ⟨⟨c,d⟩,s⟩ h
  have hl := offset_range l
  have hs := offset_range s
  simp only [cell,Prod.mk.injEq] at h
  have ha : a=c := by omega
  have hb : b=d := by omega
  subst c; subst d
  congr 1
  exact offset_injective (Prod.ext (by omega) (by omega))

theorem cells_eq_blocks (k : ℕ) :
    ((blocks k ×ˢ (Finset.univ : Finset Loc)).image cell) = blocks (k+1) := by
  ext p
  obtain ⟨x,y⟩ := p
  rw [mem_blocks_succ_iff]
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,l⟩,hm,he⟩ := Finset.mem_image.mp h
    have hab := (Finset.mem_product.mp hm).1
    have hl := offset_range l
    simp only [cell,Prod.mk.injEq] at he
    have e1 : x/3=a := by omega
    have e2 : y/3=b := by omega
    rw [e1,e2]
    refine ⟨hab, ?_⟩
    intro h
    apply hl.2.2.2.2
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨hp,hm⟩
    have hres : ∃ l, offset l = (x%3,y%3) := by
      have g : ∀ i j : Fin 3, ¬(i.val=1 ∧ j.val=1) → ∃ l, offset l = (↑i.val,↑j.val) := by decide
      obtain ⟨l,hl⟩ := g ⟨(x%3).toNat,by omega⟩ ⟨(y%3).toNat,by omega⟩ (by simp; omega)
      exact ⟨l,by simpa [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3:ℤ) ≠ 0))] using hl⟩
    obtain ⟨l,hl⟩ := hres
    refine Finset.mem_image.mpr ⟨((x/3,y/3),l),Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩,?_⟩
    simp [cell,hl] <;> omega

def gridClosed (a b : Block) : Prop :=
  (a.1=b.1 ∧ (a.2=b.2 ∨ a.2+1=b.2 ∨ b.2+1=a.2)) ∨
  (a.2=b.2 ∧ (a.1+1=b.1 ∨ b.1+1=a.1))

set_option maxHeartbeats 4000000 in
/-- Physical adjacency is the closed four-neighbor square-grid relation. -/
theorem mem_closed_iff_grid (v w : Vertex) :
    w ∈ closed v ↔ gridClosed (cell v) (cell w) := by
  obtain ⟨⟨x,y⟩,l⟩ := v
  obtain ⟨⟨a,b⟩,t⟩ := w
  cases l with
  | mid i | corner i =>
    cases t with
    | mid j | corner j =>
      fin_cases i <;> fin_cases j <;> simp [closed,cell,gridClosed,offset,nbr] <;> omega

end Carpet
