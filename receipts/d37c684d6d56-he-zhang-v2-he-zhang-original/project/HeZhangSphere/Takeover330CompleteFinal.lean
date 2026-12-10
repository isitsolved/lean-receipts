import HeZhangSphere.Takeover330Complete
import HeZhangSphere.Takeover330MixedAnchorClose

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600

variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

/-- The complete forcing construction for the (3,3,0) quota. -/
theorem complete
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0) :
    cfSize G (2*A.length+B.length) := by
  rcases exact_or_black_anchor_omission part ac bc cc qa qb qc with
    done|⟨P,r,s,v,ra,sq,_,saddle,critical,cut⟩
  · exact done
  obtain ⟨x,c,u,f,h,z,F,M,d,k,cC,xc,rep,ended,anchor,wBand,ur,_,_,join,bin,_,full,occ,
    _,_,_,_,boundary,_,_,_,pos,levelEq,near,rollback⟩ := cut
  subst k
  exact (no_mixed_negative_black_anchor P r part ac bc cc qa qb qc ra sq rep saddle critical
    anchor ur wBand ended join cC xc bin full occ pos near boundary rollback).elim

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.complete
