import HuberTranslate
import HuberVolumes

namespace HuberDisk

/-- The free center at (1/2,1/2) strictly improves on every integral
center at the same positive integer radius. -/
theorem free_center_beats_all_grid_centers (a b : ℤ) :
    hullArea ((a:ℝ),(b:ℝ)) 8 < hullArea (1/2,1/2) 8 := by
  rw [integer_center_area]
  exact strict_increase

/-- Refutation of the universal assertion for integer disk radii. -/
theorem refutes_center_conjecture :
    ¬ ∀ n : ℕ, 0 < n → ∀ c : Plane, ∃ a b : ℤ, hullArea c n ≤ hullArea ((a:ℝ),(b:ℝ)) n := by
  intro h
  obtain ⟨a,b,hab⟩ := h 8 (by decide) (1/2,1/2)
  exact (not_le_of_gt (free_center_beats_all_grid_centers a b)) hab

#print axioms refutes_center_conjecture
end HuberDisk
