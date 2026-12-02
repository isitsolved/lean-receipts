import PolySeedData
import PolySeedCore

namespace CubeCells.Seeds

/-- Six backbone orbits, optional center and diagonals, and an axial arm.
The first three bits choose the number of successive axial orbits. -/
def pick (t : Fin 48) : Finset (Fin 16) := Finset.univ.filter fun i =>
  i.val < 6 ∨ (i.val=6 ∧ (t.val/8)%2=1) ∨
  (7 ≤ i.val ∧ i.val < 7+t.val/16) ∨ (9 ≤ i.val ∧ i.val < 9+t.val%8)

def shape (t : Fin 48) : Finset Pt := (pick t).biUnion fun i => images (rep i)

theorem shape_card (t : Fin 48) : (shape t).card=∑ i∈pick t,weights i := by
  rw [shape,Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ _ => orbit_weights _
  · intro _ _ _ _ hij; exact disjoint_images hij

private theorem shape_full (t : Fin 48) : Full (shape t) := by
  intro g x h
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp h
  rw [images_orbit] at hx
  exact Finset.mem_biUnion.mpr ⟨i,hi,by rw [images_orbit]; exact act_orbit_mem g hx⟩

private theorem within {t : Fin 48} {i : Fin 16} (h : i∈pick t) (g : Sym) :
    act g (rep i) ∈ shape t :=
  Finset.mem_biUnion.mpr ⟨i,h,by rw [images_orbit]; exact mem_orbit.mpr ⟨g,rfl⟩⟩

private theorem small_mem (t : Fin 48) {i : Fin 16} (h : i.val < 6) : i∈pick t := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h⟩

private theorem from_core (t : Fin 48) : core ⊆ shape t := by
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · exact Finset.mem_biUnion.mpr ⟨0,small_mem _ (by decide),h⟩
  · exact Finset.mem_biUnion.mpr ⟨1,small_mem _ (by decide),h⟩

private theorem connected (t : Fin 48) : Polycube (shape t) := by
  have along : ∀ u : Fin 48, ∀ i∈pick u, 2 ≤ i.val →
      ∃ j∈pick u, j < i ∧ Adj (rep j) (rep i) := by decide +kernel
  obtain ⟨root,hr,connect⟩ := core_connected
  refine ⟨root,from_core t hr,?_⟩
  intro x hx
  obtain ⟨i,hi,hh⟩ := Finset.mem_biUnion.mp hx
  rw [images_orbit] at hh
  obtain ⟨g,rfl⟩ := mem_orbit.mp hh
  clear hx hh
  revert g
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro g
    by_cases hs : i.val < 2
    · have inCore : act g (rep i) ∈ core := by
        have h : i=0 ∨ i=1 := by apply Or.imp Fin.ext Fin.ext; omega
        rcases h with rfl|rfl
        · apply Finset.mem_union_left
          rw [images_orbit]
          exact mem_orbit.mpr ⟨g,rfl⟩
        · apply Finset.mem_union_right
          rw [images_orbit]
          exact mem_orbit.mpr ⟨g,rfl⟩
      exact (connect _ inCore).mono (from_core t)
    obtain ⟨j,hj,lt,adj⟩ := along t i hi (by omega)
    exact .step (ih j lt hj g) (within hi g) (adj_act g adj)

theorem exhibits (t : Fin 48) : ∃x∈shape t, Free x :=
  ⟨rep 5,Finset.mem_biUnion.mpr ⟨5,small_mem _ (by decide),by rw [images_orbit]; exact self_mem_orbit _⟩,free123⟩

end CubeCells.Seeds

namespace CubeCells
theorem seeds (r : Fin 48) : ∃ S : Finset Pt, Polycube S ∧ Full S ∧ (∃x∈S, Free x) ∧
    S.card%48=r.val := by
  have all : ∀ a : Fin 48, ∃ t : Fin 48, (∑ i∈Seeds.pick t,Seeds.weights i)%48=a.val := by
    decide +kernel
  obtain ⟨t,ht⟩ := all r
  refine ⟨Seeds.shape t,Seeds.connected t,Seeds.shape_full t,Seeds.exhibits t,?_⟩
  rwa [Seeds.shape_card]

#print axioms seeds
end CubeCells
