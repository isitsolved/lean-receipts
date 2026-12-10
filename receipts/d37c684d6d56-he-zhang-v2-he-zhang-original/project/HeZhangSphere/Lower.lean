import HeZhangSphere.Budget
import HeZhang.FacialLower

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} (G : Map n)

private theorem cf_exists : ∃ k, cfSize G k := by
  let es := (G.faces.flatMap darts).filter (fun d => d.1 < d.2)
  refine ⟨es.length,es,(darts_nodup G).filter _,rfl,?_,?_⟩
  · intro d hd
    obtain ⟨mem,lt⟩ := List.mem_filter.mp hd
    exact ⟨of_decide_eq_true lt,dart_iff.mpr (List.mem_flatMap.mp mem)⟩
  · intro M N agree x
    apply agree x
    have h := M.adjacent x
    have ne : M.mate x ≠ x := fun eq => (G.simple x).2 (by rwa [eq] at h)
    unfold edge
    split
    · rename_i le
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr (dart_iff.mp h),decide_eq_true (lt_of_le_of_ne le ne.symm)⟩
    · rename_i ng
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr (dart_iff.mp (G.symmetric _ _ h)),
        decide_eq_true (lt_of_not_ge ng)⟩

/-- The lower bound in the original three extremal definitions on every input map. -/
theorem he_zhang_lower :
    ∃ cf clar fries, leastSize (cfSize G) cf ∧ greatestSize (faceSize G true) clar ∧
    greatestSize (faceSize G false) fries ∧ clar + fries ≤ cf := by
  classical
  have ex := cf_exists G
  let k := Nat.find ex
  have feas : cfSize G k := Nat.find_spec ex
  obtain ⟨A,B,C,p,ac,bc,cc,ab,cb⟩ := ordered_classes G
  obtain ⟨clar,fries⟩ := exact_colored_face_numbers p ac bc cc ab cb
  have lower := forcing_budget_lower p ac bc cc feas
  exact ⟨k,_,_,⟨feas,fun _ hk => Nat.find_min' ex hk⟩,clar,fries,by omega⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.he_zhang_lower
