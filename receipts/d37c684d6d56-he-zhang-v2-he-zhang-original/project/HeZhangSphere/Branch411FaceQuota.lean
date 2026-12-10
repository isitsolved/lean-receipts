import HeZhangSphere.Branch411FaceBalance

namespace HeZhang.FacialMap.Sphere.Branch411
open TriangleRoot Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

noncomputable def faceValue (l : List (Fin n)) : ℤ := (l.map (faceSigned P o)).sum
noncomputable def faceHoles (X : List (List (Fin n))) := X.countP (fun l => faceValue P o l == 0)
noncomputable def faceExcess (X : List (List (Fin n))) : ℤ :=
  (X.map (fun l => max 0 (faceValue P o l - 1))).sum

theorem conservation (X : List (List (Fin n))) (cov : CoversOnce X) :
    (X.map (faceValue P o)).sum = ((List.finRange n).map (faceSigned P o)).sum := by
  have add (ls : List (List (Fin n))) : (ls.map (faceValue P o)).sum = (ls.flatten.map (faceSigned P o)).sum := by
    induction ls with
    | nil => rfl
    | cons l ls ih => simp [faceValue] at ih ⊢; exact ih
  exact (add X).trans ((cov.map _).sum_eq)

theorem holes_excess (X : List (List (Fin n))) (white : P.part o = true)
    (inside : ∀ l ∈ X, l ∈ G.faces) :
    (X.map (faceValue P o)).sum + faceHoles P o X = X.length + faceExcess P o X := by
  induction X with
  | nil => simp [faceHoles,faceExcess]
  | cons l ls ih =>
    have m := inside l (by simp)
    let q : Face G := ⟨l,List.mem_toFinset.mpr m⟩
    have val := degree_signed P o white q
    change (faceDegree P o q : ℤ) = 2*faceValue P o l at val
    have rest := ih (fun x hx => inside _ (by simp [hx]))
    unfold faceHoles faceExcess at *
    by_cases empty : faceValue P o l = 0 <;> simp only [List.map_cons,List.sum_cons,List.countP_cons,List.length_cons,Nat.cast_add,Nat.cast_one] <;> simp [empty] <;> omega

/-- Exact face-root accounting, for the actual three covers. A hole
equals a flat face and the excess counts all face occupancies above one. -/
theorem face_root_profile {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1) (white : P.part o = true) :
    (faceHoles P o A : ℤ) + faceExcess P o B = faceHoles P o B + 1 + faceExcess P o A ∧
    (faceHoles P o B : ℤ) + faceExcess P o C = faceHoles P o C + faceExcess P o B := by
  have a := holes_excess P o A white (fun f hf => part.mem_iff.mp (by simp [hf]))
  have b := holes_excess P o B white (fun f hf => part.mem_iff.mp (by simp [hf]))
  have c := holes_excess P o C white (fun f hf => part.mem_iff.mp (by simp [hf]))
  rw [conservation P o A ac] at a
  rw [conservation P o B bc] at b
  rw [conservation P o C cc] at c
  obtain ⟨ab,bc',_⟩ := quota_lengths G A B C part ac bc cc qa qb qc
  constructor <;> omega

theorem flat_value (white : P.part o = true) (q : Face G) :
    flatFace P o q ↔ faceValue P o q.val = 0 := by
  rw [←degree_zero_iff P o white]
  have eq := degree_signed P o white q
  change (faceDegree P o q : ℤ) = 2*faceValue P o q.val at eq
  omega

/-- In the regular face-root case at most three holes already force a
unique hole in A. No fiber cardinality needs to be assumed separately. -/
theorem regular_adjacent_or_four {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val)
    (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    (reg : ∀ q, faceDegree P o q ≤ 2) :
    cfSize G (2*A.length+B.length) ∨ 4 ≤ faceHoles P o G.faces := by
  classical
  by_cases many : 4 ≤ faceHoles P o G.faces
  · exact Or.inr many
  left
  have noEx {X : List (List (Fin n))} (inside : ∀ f ∈ X, f ∈ G.faces) : faceExcess P o X = 0 := by
    have vals (f) (hf : f ∈ X) : max 0 (faceValue P o f - 1) = 0 := by
      let q : Face G := ⟨f,List.mem_toFinset.mpr (inside f hf)⟩
      have eq := degree_signed P o white q
      change (faceDegree P o q : ℤ) = 2*faceValue P o f at eq
      have lim := reg q
      omega
    unfold faceExcess
    rw [List.map_congr_left (g := fun _ => (0 : ℤ)) vals]
    simp [List.map_const']
  have tally := face_root_profile P o part ac bc cc qa qb qc white
  rw [noEx (X := A) (fun f hf => part.mem_iff.mp (by simp [hf])),
    noEx (X := B) (fun f hf => part.mem_iff.mp (by simp [hf])),
    noEx (X := C) (fun f hf => part.mem_iff.mp (by simp [hf]))] at tally
  have tot : faceHoles P o G.faces = faceHoles P o A + faceHoles P o B + faceHoles P o C := by
    unfold faceHoles
    rw [←List.Perm.countP_eq _ part,List.countP_append,List.countP_append]
  have one : faceHoles P o G.faces = 1 := by omega
  refine exact_regular_adjacent P o part ac bc cc qa qb qc white oi oj ij si sj reg ?_
  intro g h fg fh
  unfold faceHoles at one
  rw [List.countP_eq_length_filter] at one
  obtain ⟨l,eq⟩ := List.length_eq_one_iff.mp one
  have test {a : Face G} (fa : flatFace P o a) : a.val = l := by
    have z := (flat_value P o white a).mp fa
    have hit : a.val ∈ G.faces.filter (fun l => faceValue P o l == 0) := by simp [z,List.mem_toFinset.mp a.property]
    simpa [eq] using hit
  exact Subtype.ext ((test fg).trans (test fh).symm)

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_root_profile
#print axioms HeZhang.FacialMap.Sphere.Branch411.regular_adjacent_or_four
