import HeZhangSphere.FourDescent
import HeZhangSphere.Branch600Endpoint

namespace HeZhang.FacialMap.Sphere
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

theorem forcing_size_uniform (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0) :
    cfSize G (2*A.length+B.length) := by
  rcases Branch600.forcing_or_bicolored_four part ac bc cc qa qb qc with h|⟨R,seam⟩
  · exact h
  · rcases Disk.uniform_four_cap part ac bc cc qb qc R seam.four seam.bc with a|a
    · exact False.elim (not_le_of_gt seam.inside a)
    · exact False.elim (not_le_of_gt seam.outside a)

/-- Entire r=2 class, with the original attained complete forcing, Clar
and Fries extrema. -/
theorem original_extrema_r_two (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ab : B.length ≤ A.length) (cb : C.length ≤ B.length) (rTwo : A.length-C.length = 2) :
    ∃ cf clar fries, leastSize (cfSize G) cf ∧ greatestSize (faceSize G true) clar ∧
      greatestSize (faceSize G false) fries ∧ cf = clar + fries := by
  rcases ordered_face_quotas G A B C part ac bc cc ab cb with
    ⟨_,_,_,r⟩|⟨_,_,_,r⟩|⟨_,_,_,r⟩|⟨qa,qb,qc,_⟩
  · omega
  · omega
  · omega
  · exact original_extrema_of_construction part ac bc cc ab cb (forcing_size_uniform part ac bc cc qa qb qc)

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.forcing_size_uniform
#print axioms HeZhang.FacialMap.Sphere.original_extrema_r_two
