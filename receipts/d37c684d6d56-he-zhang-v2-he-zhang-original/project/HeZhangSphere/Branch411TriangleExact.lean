import HeZhangSphere.Branch411TriangleBudget

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)
variable (white : P.part o = true) {i j : Face G}
variable (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
include white oi oj ij si sj

set_option maxHeartbeats 1000000 in
theorem face_hole_tally :
    faceHoles P o G.faces + (TriangleRoot.support P o).card =
      G.faces.length + (Finset.univ.filter (fun q : Face G => 2 < faceDegree P o q)).card := by
  classical
  let S := Finset.univ.filter (fun q : Face G => 2 < faceDegree P o q)
  let hole (q : Face G) : ℕ := if faceValue P o q.val = 0 then 1 else 0
  have localEq (q : Face G) : faceDegree P o q + 2*hole q = 2 + 2*(if q ∈ S then 1 else 0) := by
    have cap := face_degree_at_most_four P o white oi oj ij si sj q
    have parity := degree_signed P o white q
    have z : faceDegree P o q = 0 ↔ faceValue P o q.val = 0 :=
      (degree_zero_iff P o white q).trans (flat_value P o white q)
    have values : faceDegree P o q = 0 ∨ faceDegree P o q = 2 ∨ faceDegree P o q = 4 := by omega
    rcases values with h|h|h
    · simp [S,h,hole,z.mp h]
    · have pos : faceValue P o q.val ≠ 0 := fun bad => by have e := z.mpr bad; omega
      simp [S,h,hole,pos]
    · have pos : faceValue P o q.val ≠ 0 := fun bad => by have e := z.mpr bad; omega
      simp [S,h,hole,pos]
  have mass := Finset.sum_congr rfl (fun q (_ : q ∈ (Finset.univ : Finset (Face G))) => localEq q)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,count_degrees P o,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter] at mass
  have total : Fintype.card (Face G) = G.faces.length :=
    (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
  have holes : (∑ q : Face G, hole q) = faceHoles P o G.faces := by
    let f (l : List (Fin n)) : ℕ := if faceValue P o l = 0 then 1 else 0
    have sum (xs : List (List (Fin n))) : (xs.map f).sum = faceHoles P o xs := by
      induction xs with
      | nil => simp [faceHoles]
      | cons a l ih =>
        change f a + (l.map f).sum = faceHoles P o (a :: l)
        rw [ih]
        unfold faceHoles
        rw [List.countP_cons]
        by_cases h : faceValue P o a = 0 <;> simp [f,h,Nat.add_comm]
    change (∑ q : ↥G.faces.toFinset, f q.val) = _
    rw [Finset.sum_coe_sort G.faces.toFinset f,List.sum_toFinset _ (faces_nodup G)]
    exact sum _
  rw [holes,total] at mass
  change 2*(TriangleRoot.support P o).card + 2*faceHoles P o G.faces =
    G.faces.length*2 + 2*S.card at mass
  change faceHoles P o G.faces + (TriangleRoot.support P o).card = G.faces.length + S.card
  omega

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- The sole possible convex fold gives a bound on the initial support
and closes the entire regular adjacent-square face-root case. -/
theorem adjacent_without_saddle (regular : ∀ q : Face G, faceDegree P o q ≤ 2) :
    cfSize G (2*A.length+B.length) := by
  have holes := face_hole_tally P o white oi oj ij si sj
  have empty : (Finset.univ.filter (fun q : Face G => 2 < faceDegree P o q)) = ∅ := by ext q; simp [not_lt_of_ge (regular q)]
  rw [empty,Finset.card_empty,add_zero] at holes
  have cap := one_face_defect P o white oi oj ij si sj
  have lower := face_root_support_lower P o white oi oj ij si sj
  rcases regular_adjacent_or_four P o part ac bc cc qa qb qc white oi oj ij si sj regular with done|large
  · exact done
  · omega


omit oi oj ij si sj part ac bc cc qa qb qc in
theorem face_root_support_sum :
    ((TriangleRoot.support P o).card : ℤ) = (G.faces.map (faceValue P o)).sum := by
  classical
  have mass := count_degrees P o
  have intMass : (∑ q : Face G, (faceDegree P o q : ℤ)) = 2*((TriangleRoot.support P o).card : ℤ) := by
    exact_mod_cast mass
  have each (q : Face G) : (faceDegree P o q : ℤ) = 2*faceValue P o q.val := degree_signed P o white q
  simp_rw [each] at intMass
  rw [←Finset.mul_sum,Finset.sum_coe_sort G.faces.toFinset (faceValue P o),
    List.sum_toFinset _ (faces_nodup G)] at intMass
  linarith

/-- With the unique integer saddle, the original support is one below
the number of faces and the two holes are the only empty faces. -/
theorem adjacent_saddle_budget {q : Face G} (saddle : 2 < faceDegree P o q) :
    (TriangleRoot.support P o).card + 1 = G.faces.length ∧ faceHoles P o G.faces = 2 := by
  classical
  have noDefects := face_saddle_no_defects P o white oi oj ij si sj saddle
  have lower := face_root_support_lower P o white oi oj ij si sj
  rw [noDefects,Finset.card_empty,add_zero] at lower
  have one : (Finset.univ.filter (fun t : Face G => 2 < faceDegree P o t)) = {q} := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun ts => only_one_face_saddle P o white oi oj ij si sj ts saddle,fun e => e.symm ▸ saddle⟩
  have tally := face_hole_tally P o white oi oj ij si sj
  rw [one,Finset.card_singleton] at tally
  have mass := face_root_support_sum P o white
  rw [←(part.map (faceValue P o)).sum_eq,List.map_append,List.map_append,List.sum_append,List.sum_append,
    conservation P o A ac,conservation P o B bc,conservation P o C cc] at mass
  have quota := quota_lengths G A B C part ac bc cc qa qb qc
  have counts := part.length_eq
  simp only [List.length_append] at counts
  have exactLen : G.faces.length = 3*B.length+1 := by omega
  have room : (TriangleRoot.support P o).card + 1 = G.faces.length := by omega
  exact ⟨room,by omega⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_hole_tally
#print axioms HeZhang.FacialMap.Sphere.Branch411.adjacent_without_saddle

#print axioms HeZhang.FacialMap.Sphere.Branch411.adjacent_saddle_budget
