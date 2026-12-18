import Std
set_option autoImplicit false
namespace FewExceptions
universe u v
variable {G : Type u} {K : Type v} [Zero K]

def allBad (s : List G) (bad : G → List (Fin 47)) := s.flatMap bad
theorem size (bad : G → List (Fin 47)) (b : ∀ t, (bad t).length ≤ 2) (s : List G) :
    (allBad s bad).length ≤ 2*s.length := by
  induction s with
  | nil => simp [allBad]
  | cons a s ih =>
    have h := b a
    unfold allBad at *
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem spare (l : List (Fin 47)) (h : l.length < 47) : ∃ i : Fin 47, i ∉ l := by
  apply Classical.byContradiction
  intro neg
  have sub : ∀ x ∈ List.finRange 47, x ∈ l := by
    intro x _
    exact Classical.byContradiction fun no => neg ⟨x,no⟩
  have nd : (List.finRange 47).Nodup := by decide +kernel
  have u := List.Nodup.length_le_of_subset nd sub
  simp at u
  omega

theorem vanish (f : G → K) (shift : G → G → G)
    (trans : ∀ x y, ∃ t, shift t x = y)
    (basis : List G) (dim : basis.length ≤ 18)
    (spans : ∀ x, (∀ t ∈ basis, f (shift t x) = 0) → ∀ t, f (shift t x) = 0)
    (p : Fin 47 → G) (bad : G → List (Fin 47)) (small : ∀ t, (bad t).length ≤ 2)
    (avoid : ∀ t i, i ∉ bad t → f (shift t (p i)) = 0) (y : G) : f y = 0 := by
  have h := size bad small basis
  obtain ⟨i,hi⟩ := spare (allBad basis bad) (by omega)
  obtain ⟨a,ha⟩ := trans (p i) y
  rw [← ha]
  apply spans
  intro t ht
  apply avoid
  intro e
  exact hi (List.mem_flatMap.mpr ⟨t,ht,e⟩)

#print axioms size
#print axioms spare
#print axioms vanish
end FewExceptions
