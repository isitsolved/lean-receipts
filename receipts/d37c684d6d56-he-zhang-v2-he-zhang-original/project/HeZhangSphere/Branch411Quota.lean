import HeZhangSphere.FoldSaddle
import HeZhangSphere.SquareAnchor
import HeZhang.FaceQuotas

namespace HeZhang.FacialMap.Sphere.Branch411

variable {n : Nat} (G : Map n)

/-- The actual face classes in the (4,1,1) quota have the precise size
relation used by the upper-bound budget. -/
theorem quota_lengths (A B C : List (List (Fin n)))
    (partition : (A ++ B ++ C).Perm G.faces)
    (aCover : CoversOnce A) (bCover : CoversOnce B) (cCover : CoversOnce C)
    (a4 : squares A = 4) (b1 : squares B = 1) (c1 : squares C = 1) :
    A.length = B.length + 1 ∧ B.length = C.length ∧
      2 * A.length + B.length = G.faces.length + 1 := by
  have a := color_incidence G A (fun f hf => partition.mem_iff.mp (by simp [hf])) aCover
  have b := color_incidence G B (fun f hf => partition.mem_iff.mp (by simp [hf])) bCover
  have c := color_incidence G C (fun f hf => partition.mem_iff.mp (by simp [hf])) cCover
  have p := partition.length_eq
  simp only [List.length_append] at p
  rw [a4] at a
  rw [b1] at b
  rw [c1] at c
  omega

/-- A square root is drawn from the actual large color class, rather than
postulated as an additional geometric certificate. -/
theorem square_root (A B C : List (List (Fin n)))
    (partition : (A ++ B ++ C).Perm G.faces) (a4 : squares A = 4) :
    ∃ r : Face G, r.val ∈ A ∧ r.val.length = 4 := by
  have positive : 0 < squares A := by omega
  unfold squares at positive
  obtain ⟨f, hf, hs⟩ := List.countP_pos_iff.mp positive
  exact ⟨⟨f,List.mem_toFinset.mpr (partition.mem_iff.mp (by simp [hf]))⟩,hf,by simpa using hs⟩

/-- For this actual square root, the formal distance has at most two
integer saddles, each of degree at most four; a real triangular anchor can
be attached with precisely two additional graph edges. -/
theorem root_geometry (A B C : List (List (Fin n)))
    (partition : (A ++ B ++ C).Perm G.faces) (a4 : squares A = 4)
    (P : Bipartition G) :
    ∃ r : Face G, r.val ∈ A ∧ r.val.length = 4 ∧
      (Finset.univ.filter (fun q : Face G => 2 ≤ Fold.arity P r q)).card ≤ 2 ∧
      (∀ q : Face G, Fold.arity P r q ≤ 2) ∧
      (let old := Finset.univ.filter (selected P r)
       ∃ x : Fin n, ∃ a b base : Edge G, x ∈ r.val ∧ P.part x = true ∧
         atVertex x a ∧ atVertex x b ∧ atVertex x base ∧ base ∈ old ∧
         a ∉ old ∧ b ∉ old ∧ a ≠ b ∧ (insert a (insert b old)).card = old.card + 2) := by
  obtain ⟨r,ar,sq⟩ := square_root G A B C partition a4
  exact ⟨r,ar,sq,Fold.saddle_faces_budget P r sq,Fold.arity_le_two P r sq,
    square_anchor P r sq⟩

end HeZhang.FacialMap.Sphere.Branch411

#print axioms HeZhang.FacialMap.Sphere.Branch411.quota_lengths
#print axioms HeZhang.FacialMap.Sphere.Branch411.square_root
#print axioms HeZhang.FacialMap.Sphere.Branch411.root_geometry
