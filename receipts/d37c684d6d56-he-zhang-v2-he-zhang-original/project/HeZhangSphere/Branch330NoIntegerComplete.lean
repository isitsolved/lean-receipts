import HeZhangSphere.Branch330BlackJunction
import HeZhangSphere.Branch330SaddleFreeComplete

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}

/-- A point source without an integer saddle suffices for the exact
(3,3,0) count, including either number of fractional saddles. -/
theorem no_integer_complete (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (regular : ∀ g : Face G, arity P r g < 2) :
    cfSize G (2*A.length+B.length) := by
  classical
  by_cases adjacent : Disk.AdjacentSquares G
  · exact adjacent_complete part ac bc cc qa qb qc adjacent
  by_cases frac : ∃ w : Fin n, Critical P r (center w)
  · obtain ⟨w,hit⟩ := frac
    exact regular_fractional_separated P r part ac bc cc qa qb qc ra sq regular adjacent hit
  have free : ∀ z : Site G, ¬Critical P r z := by
    intro z
    cases z with
    | corner q => exact Nat.not_le_of_gt (regular q)
    | center w => exact fun hit => frac ⟨w,hit⟩
  exact saddle_free_separated P r part ac bc cc qa qb qc ra sq free adjacent

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_integer_complete
