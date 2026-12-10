import HeZhangSphere.Branch222Profile
import HeZhangSphere.Branch411FaceQuota
import HeZhangSphere.TriangleCovered

namespace HeZhang.FacialMap.Sphere.Branch222
open TriangleRoot
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- Two adjacent square faces suffice unless the triangle-source distance
has an overfull face or has an actual flat face in each of the three
covers. Both alternatives concern only the intrinsic distance. -/
theorem adjacent_alternative (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4) :
    cfSize G (2*A.length+B.length) ∨ (∃ g : Face G, 4 ≤ Branch411.faceDegree P o g) ∨
    (∃ a : Face G, a.val ∈ A ∧ Branch411.flatFace P o a) ∧
    (∃ b : Face G, b.val ∈ B ∧ Branch411.flatFace P o b) ∧
    (∃ c : Face G, c.val ∈ C ∧ Branch411.flatFace P o c) := by
  classical
  by_cases over : ∃ g : Face G, 4 ≤ Branch411.faceDegree P o g
  · exact Or.inr (.inl over)
  let val := Branch411.faceValue P o
  have de (g : Face G) : (Branch411.faceDegree P o g : ℤ) = 2*val g.val := Branch411.degree_signed P o white g
  have lim (g : Face G) : val g.val = 0 ∨ val g.val = 1 := by
    have := de g; have h : ¬4 ≤ Branch411.faceDegree P o g := fun gt => over ⟨g,gt⟩; omega
  let mass := ((List.finRange n).map (Branch411.faceSigned P o)).sum
  have tally (X : List (List (Fin n))) (cv : CoversOnce X) (inside : ∀ l ∈ X, l ∈ G.faces) :
      mass + Branch411.faceHoles P o X = (X.length : ℤ) := by
    have summ (Y : List (List (Fin n))) :
        (Y.map val).sum = (Y.flatten.map (Branch411.faceSigned P o)).sum := by
      induction Y with
      | nil => rfl
      | cons f ls ih => simp [val,Branch411.faceValue] at ih ⊢; exact ih
    have agree : (X.map val).sum = mass := (summ X).trans ((cv.map _).sum_eq)
    rw [←agree]
    have local' (Y : List (List (Fin n))) (sub : ∀ l ∈ Y, l ∈ G.faces) :
        (Y.map val).sum + Branch411.faceHoles P o Y = (Y.length : ℤ) := by
      induction Y with
      | nil => simp [Branch411.faceHoles]
      | cons l rest step =>
        let g : Face G := ⟨l,List.mem_toFinset.mpr (sub l (by simp))⟩
        have tail := step (fun q h => sub q (by simp [h]))
        have bit : val l = 0 ∨ val l = 1 := lim g
        rcases bit with z|z <;> simp [Branch411.faceHoles,List.countP_cons,val] at z tail ⊢ <;> simp [z] <;> omega
    exact local' X inside
  have a := tally A ac (fun l h => part.mem_iff.mp (by simp [h]))
  have b := tally B bc (fun l h => part.mem_iff.mp (by simp [h]))
  have c := tally C cc (fun l h => part.mem_iff.mp (by simp [h]))
  have sz := balanced_sizes part ac bc cc qa qb qc
  have total : Branch411.faceHoles P o G.faces = Branch411.faceHoles P o A + Branch411.faceHoles P o B + Branch411.faceHoles P o C := by
    unfold Branch411.faceHoles; rw [←List.Perm.countP_eq _ part,List.countP_append,List.countP_append]
  have witness (X : List (List (Fin n))) (inside : ∀ l ∈ X, l ∈ G.faces) (h : 0 < Branch411.faceHoles P o X) :
      ∃ f : Face G, f.val ∈ X ∧ Branch411.flatFace P o f := by
    obtain ⟨l,lx,z⟩ := List.countP_pos_iff.mp h
    let f : Face G := ⟨l,List.mem_toFinset.mpr (inside l lx)⟩
    exact ⟨f,lx,(Branch411.flat_value P o white f).mpr (by simpa [f] using z)⟩
  by_cases holes : 0 < Branch411.faceHoles P o G.faces
  · exact Or.inr (.inr ⟨witness A (fun l h => part.mem_iff.mp (by simp [h])) (by omega),
      witness B (fun l h => part.mem_iff.mp (by simp [h])) (by omega),
      witness C (fun l h => part.mem_iff.mp (by simp [h])) (by omega)⟩)
  have two (g : Face G) : Branch411.faceDegree P o g = 2 := by
    rcases lim g with h|h
    · have pos : 0 < Branch411.faceHoles P o G.faces := List.countP_pos_iff.mpr
        ⟨g.val,List.mem_toFinset.mp g.property,by simpa [val] using h⟩
      exact False.elim (holes pos)
    · have := de g; omega
  have cover (g : Face G) : ∃ e ∈ TriangleRoot.support P o, g ∈ sides e := by
    have twoMem := Finset.card_pos.mp (show 0 < Branch411.faceDegree P o g by rw [two]; decide)
    obtain ⟨e,sel⟩ := twoMem
    exact ⟨e,(Finset.mem_filter.mp sel).1,(Finset.mem_filter.mp sel).2⟩
  left
  rcases feasible_of_covered_triangle P o white oi oj ij si sj cover with feasible|seam
  · have count : ∑ g : Face G, Branch411.faceDegree P o g = 2*(TriangleRoot.support P o).card := by
      have fac (g : Face G) : Branch411.faceDegree P o g = ∑ e ∈ TriangleRoot.support P o, if g ∈ sides e then 1 else 0 := by simp [Branch411.faceDegree]
      simp_rw [fac]; rw [Finset.sum_comm]
      obtain ⟨col,proper⟩ := face_three_color G
      have each (e : Edge G) : (∑ g : Face G, if g ∈ sides e then 1 else 0) = 2 := by
        have ne : left G e ≠ right G e := fun h => proper e (congrArg col h)
        rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]; simp [sides,ne]
      simp_rw [each]; simp [Nat.mul_comm]
    have card : Fintype.card (Face G) = G.faces.length :=
      (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
    simp_rw [two] at count
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,card] at count
    rwa [show 2*A.length+B.length = (TriangleRoot.support P o).card by omega]
  · rwa [←sz.2.2]

#print axioms adjacent_alternative
end HeZhang.FacialMap.Sphere.Branch222
