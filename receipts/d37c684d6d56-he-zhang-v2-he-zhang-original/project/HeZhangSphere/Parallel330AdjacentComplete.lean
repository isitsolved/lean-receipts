import HeZhangSphere.Parallel330Adjacent
import HeZhangSphere.Parallel330AdjacentOneThird
import HeZhangSphere.Parallel330AdjacentTwoThirds

namespace HeZhang.FacialMap.Sphere.Branch330
open TriangleRoot Branch411
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
include part ac bc cc qa qb qc

/-- The (3,3,0) forcing budget is attained at any white root incident to
two square faces. -/
theorem adjacent_white_root_complete (P : Bipartition G) (o : Fin n) (white : P.part o = true)
    {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4) : cfSize G (2*A.length+B.length) := by
  rcases adjacent_root_forcing_or_disjoint_flats part ac bc cc qa qb qc P o white oi oj ij si sj with
    done|⟨reg,a,b,aa,bb,holes,_⟩
  · exact done
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have ab : a ≠ b := fun e => (List.pairwise_append.mp nd.1).2.2 _ aa _ bb (congrArg Subtype.val e)
  have size := adjacent_regular_two_flats_size P o white oi oj ij si sj ab reg holes
  obtain ⟨x,defect,stop⟩ := (adjacent_deficit_two_centroid_index P o white oi oj ij si sj size).1
  rcases stop with black|light
  · exact adjacent_black_stop_forcing part ac bc cc qa qb qc P o white oi oj ij si sj defect black aa bb reg holes
  · exact adjacent_white_stop_forcing part ac bc cc qa qb qc P o white oi oj ij si sj light aa bb reg holes

/-- Actual adjacent square faces suffice for the exact (3,3,0) forcing size. -/
theorem adjacent_complete (near : Disk.AdjacentSquares G) : cfSize G (2*A.length+B.length) := by
  obtain ⟨i,j,o,ij,si,sj,oi,oj⟩ := near
  obtain ⟨P⟩ := bipartition G
  cases col : P.part o
  · let Q : Bipartition G := ⟨fun x => !P.part x,fun u v adj => by simp [P.cross _ _ adj]⟩
    exact adjacent_white_root_complete part ac bc cc qa qb qc Q o (by simp [Q,col]) oi oj ij si sj
  · exact adjacent_white_root_complete part ac bc cc qa qb qc P o col oi oj ij si sj

#print axioms adjacent_white_root_complete
#print axioms adjacent_complete
end HeZhang.FacialMap.Sphere.Branch330
