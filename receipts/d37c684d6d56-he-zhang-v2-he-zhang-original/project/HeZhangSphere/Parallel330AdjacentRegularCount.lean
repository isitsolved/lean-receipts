import HeZhangSphere.Branch330AdjacentTouch
import HeZhangSphere.Branch411TriangleExact

namespace HeZhang.FacialMap.Sphere.Branch330
open TriangleRoot Branch411

variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)
variable (white : P.part o = true) {i j : Face G}
variable (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
variable (si : i.val.length = 4) (sj : j.val.length = 4)
include white oi oj ij si sj

/-- The single possible local defect bounds the number of flat faces by two
when the triangle-root profile has no integer saddle. -/
theorem adjacent_regular_holes_le_two (reg : ∀ g : Face G, faceDegree P o g ≤ 2) :
    faceHoles P o G.faces ≤ 2 := by
  classical
  have tally := face_hole_tally P o white oi oj ij si sj
  have empty : (Finset.univ.filter (fun q : Face G => 2 < faceDegree P o q)) = ∅ := by
    ext q
    simp [not_lt_of_ge (reg q)]
  rw [empty,Finset.card_empty,add_zero] at tally
  have low := face_root_support_lower P o white oi oj ij si sj
  have defects := one_face_defect P o white oi oj ij si sj
  omega

/-- The only regular adjacent-root case outside the existing exact construction
has two flat faces of distinct large colors with disjoint vertex lists. -/
theorem adjacent_regular_disjoint_or_forcing {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (reg : ∀ g, faceDegree P o g ≤ 2) :
    cfSize G (2*A.length+B.length) ∨
      ∃ a b : Face G, a.val ∈ A ∧ b.val ∈ B ∧
        (∀ g, flatFace P o g ↔ g = a ∨ g = b) ∧ ¬∃ x : Fin n, x ∈ a.val ∧ x ∈ b.val := by
  rcases adjacent_regular_alternative P o part ac bc cc qa qb qc white oi oj ij si sj reg with
    done | many | disjoint
  · exact .inl done
  · have cap := adjacent_regular_holes_le_two P o white oi oj ij si sj reg
    omega
  · exact .inr disjoint

#print axioms adjacent_regular_holes_le_two
#print axioms adjacent_regular_disjoint_or_forcing
end HeZhang.FacialMap.Sphere.Branch330
