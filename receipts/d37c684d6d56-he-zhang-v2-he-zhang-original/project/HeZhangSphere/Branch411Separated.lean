import HeZhangSphere.Branch411Seam
import HeZhangSphere.Branch600FourGeneral

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- An actual square source with no integer saddle reaches the requested
forcing size or exhibits two actual incident square faces. -/
theorem regular_or_adjacent (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ g : Face G, arity P r g < 2) :
    cfSize G (2*A.length+B.length) ∨ Disk.AdjacentSquares G := by
  rcases regular_or_seam P r part ac bc cc qa qb qc ra sq none with forced|⟨_,seam⟩
  · exact Or.inl forced
  · exact Or.inr (Disk.adjacent_squares_of_four_seam part ac bc cc seam)

theorem regular_separated (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ g : Face G, arity P r g < 2) (separate : ¬Disk.AdjacentSquares G) :
    cfSize G (2*A.length+B.length) :=
  (regular_or_adjacent P r part ac bc cc qa qb qc ra sq none).resolve_right separate

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.regular_or_adjacent
#print axioms HeZhang.FacialMap.Sphere.Branch411.regular_separated
