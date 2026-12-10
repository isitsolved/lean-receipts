import HeZhangSphere.Parallel222DoubleLowSaddle

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem isolated_unique_integer_upper
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {t : Face G} (sd : 2 ≤ arity P r t) (unique : ∀ g, 2 ≤ arity P r g → g = t) :
    cfSize G (2*A.length+B.length) := by
  rcases isolated_integer_only_nine P r part ac bc cc qa qb qc ra sq separated sd unique with
    exactBound|⟨_,_,_,_,_,_,_,_,rep,cut,late,qh,_,_,opp,_,_,zero,_,neg,nine,_⟩
  · exact exactBound
  exact False.elim (no_negative_restored_nine P r part ac bc cc ra sq separated
    rep cut qh opp late (zero _) (by simpa using neg) nine)

#print axioms isolated_unique_integer_upper

end HeZhang.FacialMap.Sphere.Branch222
