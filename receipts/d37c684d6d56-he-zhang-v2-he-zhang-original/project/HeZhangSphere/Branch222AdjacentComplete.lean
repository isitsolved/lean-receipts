import HeZhangSphere.Branch222AdjacentForce
import HeZhangSphere.Branch411FaceRepair
import HeZhangSphere.Branch600ShortCut

namespace HeZhang.FacialMap.Sphere.Branch222
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- The balanced upper bound for two incident squares, including the
single face-root saddle. The vacancy is reached by an actual inward
strand and the only possible remaining cut is an already solved seam. -/
theorem adjacent_with_white_root (P : Bipartition G) (o : Fin n) (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4) :
    cfSize G (2*A.length+B.length) := by
  classical
  rcases adjacent_exact_profile P o part ac bc cc qa qb qc white oi oj ij si sj with done|⟨q,p,qp,_,_,size,profile⟩
  · exact done
  have faceSize := (balanced_sizes part ac bc cc qa qb qc).2.2
  have qVal : faceValue P o q.val = 2 := by norm_num [profile q,qp]
  have qDegree := degree_signed P o white q
  change (faceDegree P o q : ℤ) = 2*faceValue P o q.val at qDegree
  have saddle : 2 < faceDegree P o q := by omega
  obtain ⟨t,strand⟩ := adjacent_integral_strand P o white oi oj ij si sj saddle (size.trans faceSize.symm)
  obtain ⟨flat,_⟩ := strand.endpoint P o (classColor A B) (classColor_proper part ac bc cc)
  have val := (flat_value P o white t).mp flat
  have tp : t = p := by
    apply Classical.byContradiction
    intro diff
    have v := profile t
    rw [if_neg diff] at v
    split at v <;> omega
  subst t
  have pos : 0 < dist P o (corner q) := by
    apply Nat.pos_of_ne_zero
    intro z
    have rd := root_corner_degree P o white ((triangle_corner_zero P o q).mp z)
    omega
  obtain ⟨f,rep⟩ := strand.repair P o white pos
  have unit (g : Face G) : occupancyQ P f g = 1 := by
    rw [rep.occupancy]
    have val : (faceValue P o g.val : ℚ) = 1 + (if g = q then 1 else 0) - (if g = p then 1 else 0) := by
      exact_mod_cast profile g
    rw [val]
    ring
  rcases triangle_unit_forcing_or_seam P o white oi oj ij si sj saddle rep.cuts unit with forcing'|⟨R,three,large,other⟩
  · let U := Branch222.support P f
    refine ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),?_,?_,forcing'⟩
    · simpa [primalEdges,U] using rep.card.trans size
    · intro e mem
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨d.property,adjacent G d.val⟩
  · exact nontrivial_three_cut part ac bc cc qa qb qc R three large other

theorem adjacent_squares (adj : Disk.AdjacentSquares G) : cfSize G (2*A.length+B.length) := by
  obtain ⟨i,j,o,ij,si,sj,oi,oj⟩ := adj
  obtain ⟨P⟩ := bipartition G
  cases wo : P.part o
  · let Q : Bipartition G := ⟨fun v => !P.part v,fun x y edge => by simp [P.cross _ _ edge]⟩
    exact adjacent_with_white_root part ac bc cc qa qb qc Q o (by simp [Q,wo]) oi oj ij si sj
  · exact adjacent_with_white_root part ac bc cc qa qb qc P o wo oi oj ij si sj

#print axioms adjacent_with_white_root
#print axioms adjacent_squares
end HeZhang.FacialMap.Sphere.Branch222
