import CarpetGrid
import CarpetStatement

namespace Carpet

/-- Domination written directly on integer grid cells of the level-n carpet. -/
def gridDominates (n : ℕ) (P : Finset Block) : Prop :=
  P ⊆ blocks n ∧ ∀ p ∈ blocks n, ∃ q ∈ P, gridClosed p q

private theorem dominates_image {k : ℕ} {D : Finset Vertex}
    (h : Dominates (blocks k) D) : gridDominates (k+1) (D.image cell) := by
  constructor
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    rw [← cells_eq_blocks]
    exact Finset.mem_image.mpr ⟨v, Finset.mem_product.mpr ⟨h.1 v hv, Finset.mem_univ _⟩, rfl⟩
  · intro p hp
    rw [← cells_eq_blocks] at hp
    obtain ⟨⟨b,l⟩,hv,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w,hw⟩ := h.2 b (Finset.mem_product.mp hv).1 l
    obtain ⟨hc,hd⟩ := Finset.mem_inter.mp hw
    exact ⟨cell w,Finset.mem_image_of_mem _ hd,(mem_closed_iff_grid _ _).mp hc⟩

private theorem dominates_lift {k : ℕ} {P : Finset Block} (h : gridDominates (k+1) P) :
    ∃ D : Finset Vertex, Dominates (blocks k) D ∧ D.card=P.card := by
  let D := (blocks k ×ˢ (Finset.univ : Finset Loc)).filter fun v => cell v ∈ P
  have himg : D.image cell = P := by
    ext p
    constructor
    · intro hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hv).2
    · intro hp
      have hp' := h.1 hp
      rw [← cells_eq_blocks] at hp'
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp'
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hp⟩,rfl⟩
  refine ⟨D, ⟨fun v hv => (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1, ?_⟩,?_⟩
  · intro b hb l
    have hp : cell (b,l) ∈ blocks (k+1) := by
      rw [← cells_eq_blocks]
      exact Finset.mem_image.mpr ⟨(b,l),Finset.mem_product.mpr ⟨hb,Finset.mem_univ _⟩,rfl⟩
    obtain ⟨q,hq,hc⟩ := h.2 _ hp
    rw [← himg] at hq
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨w,Finset.mem_inter.mpr ⟨(mem_closed_iff_grid _ _).mpr hc,hw⟩⟩
  · rw [← himg,Finset.card_image_of_injective _ cell_injective]

/-- Bickle's conjecture for the ordinary grid graph on recursively retained cells. -/
theorem grid_domination_number (n : ℕ) (hn : 2≤n) :
    IsLeast {m : ℕ | ∃ P : Finset Block, gridDominates n P ∧ P.card=m} (2^(3*n-2)+2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have h := sierpinski_carpet_domination (k+1) hn
  simp only [Nat.add_sub_cancel] at h
  constructor
  · obtain ⟨D,hd,hc⟩ := h.1
    exact ⟨D.image cell,dominates_image hd,(Finset.card_image_of_injective _ cell_injective).trans hc⟩
  · rintro m ⟨P,hP,rfl⟩
    obtain ⟨D,hD,hcard⟩ := dominates_lift hP
    exact h.2 ⟨D,hD,hcard⟩

#print axioms grid_domination_number
end Carpet
