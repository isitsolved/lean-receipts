import HeZhangSphere.Branch600Six
import HeZhangSphere.Branch411FaceCut

namespace HeZhang.FacialMap.Sphere.Branch330
open TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G)

/-- A positively occupied far face contains a strictly high vertex if all of
its vertices are at or above the cut level. Conversely any face incident to a
strictly high far vertex belongs to the far side. -/
theorem adjacent_high_faces_hit {f : Fin n → ℚ} {L : Fin n → ℕ} {s : Face G → Bool}
    {c : Bool} {k : ℕ} (cut : BoundaryAt s L k)
    (values : ∀ g : Face G, s g = c → ∀ x ∈ g.val, f x = (L x : ℚ))
    (ge : ∀ g : Face G, s g = c → ∀ x ∈ g.val, k ≤ L x)
    (occ : ∀ g : Face G, s g = c → occupancyQ P f g ≠ 0)
    (g : Face G) : s g = c ↔ ∃ v ∈ g.val, highPart L s c k v = true := by
  classical
  constructor
  · intro sg
    by_contra! no
    have constant (v : Fin n) (vg : v ∈ g.val) : f v = (k : ℚ) := by
      rw [values g sg v vg]
      have notHigh : ¬k < L v := fun hi =>
        no v vg (decide_eq_true ⟨hi,sg ▸ strict_off_level cut hi.ne' vg⟩)
      rw [le_antisymm (Nat.le_of_not_gt notHigh) (ge g sg v vg)]
    exact occ g sg (flat_occupancy P g f k constant)
  · rintro ⟨v,vg,rv⟩
    exact (of_decide_eq_true rv).2 g vg

#print axioms adjacent_high_faces_hit
end HeZhang.FacialMap.Sphere.Branch330
