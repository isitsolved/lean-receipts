import HeZhangSphere.Branch411Routing
import HeZhangSphere.Branch411UpForcing

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- The integer routing alternatives are exhaustive for each actual
square root. All configurations with upward return routes are solved
after separating incident square faces. The remaining integer saddle
has both incoming rays and no upward return to an integer peak. -/
theorem point_or_double (ra : r.val ∈ A) (sq : r.val.length = 4) :
    cfSize G (2*A.length+B.length) ∨ Disk.AdjacentSquares G ∨
    ∃ (t : Face G) (z w : Fin n), 2 ≤ arity P r t ∧ z ≠ w ∧
      LowWedge P r t z ∧ LowWedge P r t w ∧
      (∀ b p v, ¬Lands P r t b (.integer p v)) := by
  classical
  by_cases exits : ∀ q, 2 ≤ arity P r q → ∃ b p w, Lands P r q b (.integer p w)
  · rcases upward_or_adjacent P r part ac bc cc qa qb qc ra sq exits with solved|adj
    · exact Or.inl solved
    · exact Or.inr (Or.inl adj)
  · push_neg at exits
    obtain ⟨t,ht,none⟩ := exits
    rcases integer_exit_or_double P r part ac bc cc qa qb qc ra sq ht with ⟨b,p,v,hit⟩|⟨z,w,zw,l,d⟩
    · exact False.elim (none b p v hit)
    · exact Or.inr (Or.inr ⟨t,z,w,ht,zw,l,d,none⟩)

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.point_or_double
