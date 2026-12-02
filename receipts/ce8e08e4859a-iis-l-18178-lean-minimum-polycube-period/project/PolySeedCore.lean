import PolySeedOrbit
namespace CubeCells.Seeds

instance adjDec (x y : Pt) : Decidable (Adj x y) := by unfold Adj; infer_instance

def core : Finset Pt := images (pt 1 0 0) ∪ images (pt 1 1 0)
private def catalog : Fin 18 → Pt := ![pt 1 0 0, pt 1 (-1) 0, pt 1 0 (-1), pt 1 0 1, pt 1 1 0, pt 0 (-1) 0, pt 0 0 (-1), pt 0 0 1, pt 0 1 0, pt (-1) (-1) 0, pt 0 (-1) (-1), pt 0 (-1) 1, pt (-1) 0 (-1), pt 0 1 (-1), pt (-1) 0 1, pt 0 1 1, pt (-1) 1 0, pt (-1) 0 0]

theorem core_connected : Polycube core := by
  have every : ∀ x ∈ core, ∃i : Fin 18, catalog i=x := by decide +kernel
  have within : ∀ i : Fin 18, catalog i∈core := by decide +kernel
  have parents : ∀ i : Fin 18, i≠0 → ∃j : Fin 18, j < i ∧ Adj (catalog j) (catalog i) := by decide +kernel
  refine ⟨catalog 0,within 0,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := every x hx
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i=0
    · subst i; exact .same
    obtain ⟨j,hj,adj⟩ := parents i hi
    exact .step (ih j hj (within j)) (within i) adj

end CubeCells.Seeds
