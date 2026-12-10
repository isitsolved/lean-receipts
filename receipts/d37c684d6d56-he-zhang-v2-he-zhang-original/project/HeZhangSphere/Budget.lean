import HeZhangSphere.FacePartition

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} (G : Map n)

theorem ordered_classes : ∃ A B C : List (List (Fin n)),
    (A ++ B ++ C).Perm G.faces ∧ CoversOnce A ∧ CoversOnce B ∧ CoversOnce C ∧
    B.length ≤ A.length ∧ C.length ≤ B.length := by
  obtain ⟨X,Y,Z,hp,hx,hy,hz⟩ := color_classes G
  let classes := [X,Y,Z]
  let cmp (a b : List (List (Fin n))) := decide (b.length ≤ a.length)
  have perm := List.mergeSort_perm classes cmp
  have sorted := List.sorted_mergeSort (le := cmp) (by simp [cmp]; omega)
    (by simp [cmp]; omega) classes
  obtain ⟨a,b,c,eq⟩ := List.length_eq_three.mp (perm.length_eq.trans rfl)
  rw [eq] at perm sorted
  have get {s} (h : s ∈ [a,b,c]) : CoversOnce s := by
    have mem := perm.mem_iff.mp h
    change s ∈ [X,Y,Z] at mem
    simp at mem
    rcases mem with rfl|rfl|rfl <;> assumption
  have joined := perm.flatten
  simp [classes] at joined
  simp [cmp] at sorted
  exact ⟨a,b,c,(by simpa [List.append_assoc] using joined.trans (by simpa [List.append_assoc] using hp)),
    get (by simp),get (by simp),get (by simp),sorted.1.1,sorted.2⟩

/-- On every map the two original maxima exist with the exact budget and
the four square-quota alternatives. -/
theorem clar_fries_budget :
    ∃ A B C : List (List (Fin n)), (A ++ B ++ C).Perm G.faces ∧
    greatestSize (faceSize G true) A.length ∧
    greatestSize (faceSize G false) (A.length + B.length) ∧
    A.length + (A.length + B.length) = G.faces.length + (A.length - C.length) ∧
    ((squares A = 2 ∧ squares B = 2 ∧ squares C = 2 ∧ A.length - C.length = 0) ∨
     (squares A = 3 ∧ squares B = 3 ∧ squares C = 0 ∧ A.length - C.length = 1) ∨
     (squares A = 4 ∧ squares B = 1 ∧ squares C = 1 ∧ A.length - C.length = 1) ∨
     (squares A = 6 ∧ squares B = 0 ∧ squares C = 0 ∧ A.length - C.length = 2)) := by
  obtain ⟨a,b,c,p,ac,bc,cc,ab,cb⟩ := ordered_classes G
  obtain ⟨clar,fries⟩ := exact_colored_face_numbers p ac bc cc ab cb
  have eql := p.length_eq
  simp only [List.length_append] at eql
  exact ⟨a,b,c,p,clar,fries,by omega,ordered_face_quotas G a b c p ac bc cc ab cb⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.clar_fries_budget
