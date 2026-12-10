import HeZhangSphere.Branch411FaceQuota
import HeZhangSphere.Branch222Residue
import HeZhangSphere.TriangleCovered

namespace HeZhang.FacialMap.Sphere.Branch330
open TriangleRoot Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- The actual face-root support has three times the integral signed mass of
any one of the three covers. Flat faces and excess are counted with multiplicity. -/
theorem triangle_mass (white : P.part o = true) (X : List (List (Fin n))) (cv : CoversOnce X)
    (inside : ∀ l ∈ X, l ∈ G.faces) :
    ((TriangleRoot.support P o).card : ℤ) =
      3 * ((X.length : ℤ) + faceExcess P o X - faceHoles P o X) := by
  classical
  let z := faceSigned P o
  let f := fun x => (triangleLevel P o x : ℚ)
  have wt (e : Edge G) : load P f e = if e ∈ TriangleRoot.support P o then 1 else 0 := by
    simp only [f,TriangleRoot.support,Finset.mem_filter,Finset.mem_univ,true_and,unit_load P o white]
    split_ifs <;> norm_num at *
  have mass := Branch222.total_load P f
  simp_rw [wt] at mass
  simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter] at mass
  have val (x : Fin n) : signed P x * f x = (z x : ℚ) := by
    cases c : P.part x <;> simp [z,f,signed,faceSigned,c]
  simp_rw [val] at mass
  rw [←Int.cast_sum] at mass
  have eq : ((TriangleRoot.support P o).card : ℤ) = 3 * ∑ x, z x := by exact_mod_cast mass
  have flatten (ls : List (List (Fin n))) :
      (ls.map (faceValue P o)).sum = (ls.flatten.map z).sum := by
    induction ls with
    | nil => rfl
    | cons l ls ih => simp [z,faceValue] at ih ⊢; exact ih
  have cover := (flatten X).trans ((cv.map z).sum_eq)
  rw [←List.sum_toFinset _ (List.nodup_finRange n),
    show (List.finRange n).toFinset = Finset.univ from by ext; simp] at cover
  have tally (ls : List (List (Fin n))) (sub : ∀ l ∈ ls, l ∈ G.faces) :
      (ls.map (faceValue P o)).sum + faceHoles P o ls = ls.length + faceExcess P o ls := by
    induction ls with
    | nil => simp [faceHoles,faceExcess]
    | cons l rest step =>
      let g : Face G := ⟨l,List.mem_toFinset.mpr (sub l (by simp))⟩
      have nonneg := degree_signed P o white g
      change (faceDegree P o g : ℤ) = 2*faceValue P o l at nonneg
      have tail := step (fun q h => sub q (by simp [h]))
      unfold faceHoles faceExcess at *
      by_cases empty : faceValue P o l = 0 <;>
        simp only [List.map_cons,List.sum_cons,List.countP_cons,List.length_cons,Nat.cast_add,Nat.cast_one] <;>
        simp [empty] <;> omega
  rw [←cover] at eq
  linarith [tally X inside]

/-- Without a flat face, an oversized triangle-root support entails at least
one excess in each large class and at least two in the small class. -/
theorem adjacent_alternative {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val)
    (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4) :
    cfSize G (2*A.length+B.length) ∨ (∃ g : Face G, flatFace P o g) ∨
      1 ≤ faceExcess P o A ∧ 1 ≤ faceExcess P o B ∧ 2 ≤ faceExcess P o C := by
  classical
  by_cases flat : ∃ g : Face G, flatFace P o g
  · exact .inr (.inl flat)
  have cover (g : Face G) : ∃ e ∈ TriangleRoot.support P o, g ∈ sides e := by
    have ne : faceDegree P o g ≠ 0 := fun h => flat ⟨g,(degree_zero_iff P o white g).mp h⟩
    obtain ⟨e,m⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
    exact ⟨e,(Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2⟩
  have account (X : List (List (Fin n))) (cx : CoversOnce X) (sub : ∀ l ∈ X, l ∈ G.faces) :
      ((TriangleRoot.support P o).card : ℤ) = 3 * (X.length + faceExcess P o X) := by
    have zero : faceHoles P o X = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨l,lx,z⟩ := List.countP_pos_iff.mp h
      let g : Face G := ⟨l,List.mem_toFinset.mpr (sub l lx)⟩
      exact flat ⟨g,(flat_value P o white g).mpr (by simpa [g] using z)⟩
    simpa [zero] using triangle_mass P o white X cx sub
  have a := account A ac (fun l h => part.mem_iff.mp (by simp [h]))
  have b := account B bc (fun l h => part.mem_iff.mp (by simp [h]))
  have c := account C cc (fun l h => part.mem_iff.mp (by simp [h]))
  have ia := color_incidence G A (fun l h => part.mem_iff.mp (by simp [h])) ac
  have ib := color_incidence G B (fun l h => part.mem_iff.mp (by simp [h])) bc
  have ic := color_incidence G C (fun l h => part.mem_iff.mp (by simp [h])) cc
  have len := part.length_eq
  simp only [List.length_append] at len
  rcases feasible_of_covered_triangle P o white oi oj ij si sj cover with feas|seam
  · have low := forcing_budget_lower part ac bc cc feas
    by_cases eq : (TriangleRoot.support P o).card = 2*A.length+B.length
    · exact .inl (eq ▸ feas)
    · exact .inr (.inr ⟨by omega,by omega,by omega⟩)
  · have low := forcing_budget_lower part ac bc cc seam
    omega

/-- In particular the adjacent case with no flat face and at most one
excess in the small color has the specified forcing size. -/
theorem adjacent_single_excess {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val)
    (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    (covered : ∀ g, ¬flatFace P o g) (small : faceExcess P o C ≤ 1) :
    cfSize G (2*A.length+B.length) := by
  rcases adjacent_alternative P o part ac bc cc qa qb qc white oi oj ij si sj with h|⟨g,h⟩|⟨_,_,h⟩
  · exact h
  · exact False.elim (covered g h)
  · omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.triangle_mass
#print axioms HeZhang.FacialMap.Sphere.Branch330.adjacent_alternative
#print axioms HeZhang.FacialMap.Sphere.Branch330.adjacent_single_excess
