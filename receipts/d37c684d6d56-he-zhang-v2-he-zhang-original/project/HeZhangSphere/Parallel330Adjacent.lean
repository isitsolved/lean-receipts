import HeZhangSphere.Parallel330AdjacentSaddle
import HeZhangSphere.Parallel330AdjacentRegularCount
import HeZhangSphere.Branch330Prism
import HeZhangSphere.Branch600ShortCut

namespace HeZhang.FacialMap.Sphere.Branch330
open TriangleRoot Branch411

variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
include part ac bc cc qa qb qc

/-- The only profile still requiring a repair at a specified white adjacent
root is two vertex-disjoint flat faces, one from each large class. -/
theorem adjacent_root_forcing_or_disjoint_flats (P : Bipartition G) (o : Fin n)
    (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4) :
    cfSize G (2*A.length+B.length) ∨
      ((∀ g, faceDegree P o g ≤ 2) ∧ ∃ a b : Face G, a.val ∈ A ∧ b.val ∈ B ∧
        (∀ g, flatFace P o g ↔ g = a ∨ g = b) ∧ ¬∃ x : Fin n, x ∈ a.val ∧ x ∈ b.val) := by
  by_cases reg : ∀ g, faceDegree P o g ≤ 2
  · rcases adjacent_regular_disjoint_or_forcing P o white oi oj ij si sj part ac bc cc qa qb qc reg with
      done | flats
    · exact .inl done
    · exact .inr ⟨reg,flats⟩
  · push_neg at reg
    obtain ⟨q,saddle⟩ := reg
    exact .inl (adjacent_integer_saddle part ac bc cc qa qb qc P o white oi oj ij si sj saddle)

/-- Given actual adjacent square faces, either the target forcing set exists
or every white adjacent root has the explicit disjoint-vacancy profile. -/
theorem adjacent_squares_forcing_or_disjoint_flats (near : Disk.AdjacentSquares G) :
    cfSize G (2*A.length+B.length) ∨
      (¬cfSize G (2*A.length+B.length) ∧ 18 ≤ n ∧
        (∃ (o : Fin n) (P : Bipartition G), P.part o = true ∧
          ∃ i j : Face G, o ∈ i.val ∧ o ∈ j.val ∧ i ≠ j ∧ i.val.length = 4 ∧ j.val.length = 4) ∧
        ∀ (P : Bipartition G) (o : Fin n), P.part o = true →
          ∀ (i j : Face G), o ∈ i.val → o ∈ j.val → i ≠ j → i.val.length = 4 → j.val.length = 4 →
          (∀ g, faceDegree P o g ≤ 2) ∧ ∃ a b : Face G, a.val ∈ A ∧ b.val ∈ B ∧
            (∀ g, flatFace P o g ↔ g = a ∨ g = b) ∧ ¬∃ x : Fin n, x ∈ a.val ∧ x ∈ b.val) := by
  classical
  by_cases done : cfSize G (2*A.length+B.length)
  · exact .inl done
  · refine .inr ⟨done,?_,?_,?_⟩
    · by_contra! small
      have count := color_incidence G A (fun l h => part.mem_iff.mp (by simp [h])) ac
      have enough : squares A ≤ A.length := List.countP_le_length
      have order : n = 12 := by omega
      exact done (twelve_vertices part ac bc cc qa qb qc order)
    · obtain ⟨i,j,o,ij,si,sj,oi,oj⟩ := near
      obtain ⟨P⟩ := bipartition G
      cases co : P.part o
      · let Q : Bipartition G := ⟨fun v => !P.part v,fun x y edge => by simp [P.cross _ _ edge]⟩
        exact ⟨o,Q,by simp [Q,co],i,j,oi,oj,ij,si,sj⟩
      · exact ⟨o,P,co,i,j,oi,oj,ij,si,sj⟩
    · intro P o white i j oi oj ij si sj
      exact (adjacent_root_forcing_or_disjoint_flats part ac bc cc qa qb qc P o white oi oj ij si sj).resolve_left done

#print axioms adjacent_root_forcing_or_disjoint_flats
#print axioms adjacent_squares_forcing_or_disjoint_flats
end HeZhang.FacialMap.Sphere.Branch330
