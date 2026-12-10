import HeZhangSphere.Assembly222OrderedWindows
import HeZhangSphere.Takeover222CompleteSameMixedFinal

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n}

/-- Every balanced square quota attains the original complete-forcing
budget on the given graph. -/
theorem complete {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2) :
    cfSize G (2*A.length+B.length) := by
  apply (balanced_quota_exact_or_ordered_saddles part ac bc cc qa qb qc).resolve_right
  rintro ⟨_,noThree,P,r,ra,sq,none,u,v,w,p,t,different,pb,tc,first,second,cases⟩
  have exclude {B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
      (bc : CoversOnce B) (cc : CoversOnce C) (qb : squares B = 2) (qc : squares C = 2)
      {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
      (first : MixedExit P r u p w) (second : MixedExit P r v t w)
      (omission : FirstSaddleOmission P r (A := A) (B := B) (C := C) u v w p t) : False := by
    obtain ⟨_,_,cut,⟨source⟩,_,_,origins,⟨_,_,_,_,trace,startP,startT,starts,_,seedV⟩,
      firstAt,⟨_,firstOn,firstCross,firstOld,firstLayer⟩,same,black,white,
      ⟨_,nextCross,nextOld,nextLayer⟩⟩ := omission
    have third : ∃ q : Face G, Third P r q u := by
      cases first.port with
      | third _ _ _ _ h _ _ _ _ => exact ⟨_,h⟩
      | twoThirds two _ _ _ _ _ _ _ =>
        have opposite := P.cross _ _ two.across
        simp [black,two.fan.1] at opposite
    obtain ⟨_,third⟩ := third
    exact cut.no_spanning_same_first_third_white_source_cut P r part ac bc cc qa qb qc ra sq none
      noThree different pb tc first second source origins trace startP startT starts seedV third
      firstAt (firstAt.trans same) white firstOn firstOld firstCross firstLayer nextCross nextOld nextLayer
  rcases cases with ordered|swapped
  · exact exclude part bc cc qb qc different pb tc first second ordered
  · have perm : (A ++ C ++ B).Perm G.faces := by
      simpa only [List.append_assoc] using
        ((List.perm_append_comm : (C ++ B).Perm (B ++ C)).append_left A).trans
          (by simpa only [List.append_assoc] using part)
    exact exclude perm cc bc qc qb different.symm tc pb second first swapped

#print axioms complete

end HeZhang.FacialMap.Sphere.Branch222
