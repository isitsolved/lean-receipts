import Bounds
import HeZhangSphere
import ExampleLeft
import ExampleRight

open HeZhang.FacialMap

namespace Ver6

/-- Theorem 1 for any ordered face partition, with denominators cleared. -/
theorem explicit_formula {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ab : B.length ≤ A.length) (bc' : C.length ≤ B.length) :
    ∃ k, leastSize (cfSize G) k ∧ k = 2*A.length+B.length ∧
      k + C.length = G.faces.length + A.length ∧
      6*k + 2*squares C = 3*n + 12 + 2*squares A :=
  formula_from_classes Sphere.he_zhang_all_classes part ac bc cc ab bc'


/-- The numbered left map in Example 17. No conjectural hypothesis remains. -/
theorem example17_left :
    leastSize (cfSize ExampleLeft.G) 15 ∧
    greatestSize (faceSize ExampleLeft.G true) 5 ∧
    greatestSize (faceSize ExampleLeft.G false) 10 :=
  ExampleLeft.result Sphere.he_zhang_all_classes

/-- The numbered right map in Example 17. -/
theorem example17_right :
    leastSize (cfSize ExampleRight.G) 16 ∧
    greatestSize (faceSize ExampleRight.G true) 6 ∧
    greatestSize (faceSize ExampleRight.G false) 10 :=
  ExampleRight.result Sphere.he_zhang_all_classes

end Ver6
#print axioms Ver6.example17_left
#print axioms Ver6.example17_right
#print axioms Ver6.explicit_formula
