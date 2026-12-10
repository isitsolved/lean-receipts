import HeZhangSphere.Branch600Endpoint
import HeZhangSphere.Branch600Exclude

namespace HeZhang.FacialMap.Sphere.Branch600

/-- The very support obtained by both anchor updates is complete forcing. -/
theorem Anchored.forces {n : Nat} {G : Map n} {A B C : List (List (Fin n))}
    {P : Bipartition G} {r p : Face G} {f : Fin n → ℚ} {x y : Fin n}
    (a : Anchored P r p f x y)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) :
    forcing G (primalEdges G (supp P (anchoredPotential P f x y))) := by
  by_contra failure
  obtain ⟨s,k,h⟩ := a.failure_level P r failure
  exact no_bicolored_four part ac bc cc qb qc _ (seal_forces_four P r part ac bc cc qa qb qc ra sq a h)

/-- The structural upper bound for six squares in the first actual face
class. The proof constructs the support at the two-anchor cost and excludes
the only possible obstruction by descent on the size of the four-edge shore. -/
theorem complete {n : Nat} {G : Map n} {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0) :
    cfSize G (2 * A.length + B.length) := by
  rcases forcing_or_bicolored_four part ac bc cc qa qb qc with done|⟨S,cut⟩
  · exact done
  · exact False.elim (no_bicolored_four part ac bc cc qb qc S cut)

end HeZhang.FacialMap.Sphere.Branch600

#print axioms HeZhang.FacialMap.Sphere.Branch600.Anchored.forces
#print axioms HeZhang.FacialMap.Sphere.Branch600.complete
