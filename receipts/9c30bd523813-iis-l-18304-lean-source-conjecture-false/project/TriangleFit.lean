import Mathlib

namespace TriangleFit

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The filled right triangle with legs a and b on the positive axes. -/
def triangle (a b : ℝ) : Set Plane :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ b*p 0 + a*p 1 ≤ a*b}

/-- The two triangles can be positioned with even the boundary of the first
strictly inside the second. Distances use the Euclidean metric. -/
def fits (a b u v : ℝ) : Prop :=
  ∃ f : Plane → Plane, Isometry f ∧ Set.MapsTo f (triangle a b) (interior (triangle u v))

private noncomputable def turn (p : Plane) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![
    (70690376*p 0-1462593*p 1+9226036644)/70705505+1/10,
    (1462593*p 0+70690376*p 1)/70705505+1/10]

private theorem isometric_turn : Isometry turn := by
  apply Isometry.of_dist_eq
  intro p q
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two,Real.dist_eq,sq_abs]
  change ((70690376*p 0-1462593*p 1+9226036644)/70705505+1/10-
      ((70690376*q 0-1462593*q 1+9226036644)/70705505+1/10))^2 +
    ((1462593*p 0+70690376*p 1)/70705505+1/10-
      ((1462593*q 0+70690376*q 1)/70705505+1/10))^2 = _
  ring

private theorem mem_interior {p : Plane} {u v : ℝ}
    (hx : 0<p 0) (hy : 0<p 1) (hl : v*p 0+u*p 1<u*v) :
    p ∈ interior (triangle u v) := by
  let S : Set Plane := {z | 0<z 0} ∩ {z | 0<z 1} ∩ {z | v*z 0+u*z 1<u*v}
  have op : IsOpen S := by
    apply IsOpen.inter
    · apply IsOpen.inter
      · exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous
      · exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜:=ℝ) 1).continuous
    · apply isOpen_lt _ continuous_const
      exact (continuous_const.mul (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous).add
        (continuous_const.mul (EuclideanSpace.proj (𝕜:=ℝ) 1).continuous)
  have sub : S ⊆ triangle u v := fun z hz => ⟨hz.1.1.le,hz.1.2.le,hz.2.le⟩
  exact (interior_maximal sub op) ⟨⟨hx,hy⟩,hl⟩

theorem pythagorean_triangle_fits : fits 5445 6308 5676 6307 := by
  refine ⟨turn,isometric_turn,?_⟩
  intro p hp
  rcases hp with ⟨hx,hy,hh⟩
  apply mem_interior
  · change 0 < (70690376*p 0-1462593*p 1+9226036644)/70705505+1/10
    linarith
  · change 0 < (1462593*p 0+70690376*p 1)/70705505+1/10
    linarith
  · change 6307*((70690376*p 0-1462593*p 1+9226036644)/70705505+1/10) +
      5676*((1462593*p 0+70690376*p 1)/70705505+1/10) < 5676*6307
    linarith

#print axioms pythagorean_triangle_fits
end TriangleFit
