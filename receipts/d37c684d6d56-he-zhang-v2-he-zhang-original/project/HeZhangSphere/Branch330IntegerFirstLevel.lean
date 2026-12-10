import HeZhangSphere.Branch330
import HeZhangSphere.Parallel330IntegerEars

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

/-- For the separated `(3,3,0)` quotas the pure integer saddle
cannot occur on the first positive layer. -/
theorem pure_integer_saddle_after_first
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G)
    (none : ∀ v : Fin n, ¬Critical P r (center v))
    {q : Face G} (saddle : 2 ≤ arity P r q) :
    6 < height P r (corner q) := by
  obtain ⟨x,y,xy,wx,wy,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v) := by
    rintro ⟨R,cut,inside,outside⟩
    exact no_three_seam part ac bc cc qa qb qc R cut ⟨inside,outside⟩
  exact double_integer_after_first P r sq separate noThree saddle xy wx wy

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_saddle_after_first
