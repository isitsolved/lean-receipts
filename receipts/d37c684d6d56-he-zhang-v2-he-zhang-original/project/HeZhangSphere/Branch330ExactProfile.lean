import HeZhangSphere.Branch330Profile
import HeZhangSphere.Branch600Morse

namespace HeZhang.FacialMap.Sphere.Branch330
open Fold Site
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The point source has exactly one zero-arity B face and no zero-arity C
face. The unmodified support is exactly three edges below the target. -/
theorem exact_profile {A B C : List (List (Fin n))} (p : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ar : r.val ∈ A) (sq : r.val.length = 4) :
    let v := valence P r
    (C.map v).count 0 = 0 ∧ (B.map v).count 0 = 1 ∧
    (A.map v).count 0 = (A.map v).count 2 + 1 ∧
    (Finset.univ.filter (selected P r)).card + 3 = 2*A.length+B.length := by
  let v := valence P r
  have am (f) (hf : f ∈ A) := p.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have bm (f) (hf : f ∈ B) := p.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have cm (f) (hf : f ∈ C) := p.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have a := sum_valence P r A am ac
  have b := sum_valence P r B bm bc
  have c := sum_valence P r C cm cc
  change ((A.map v).sum : ℤ) = _ at a
  change ((B.map v).sum : ℤ) = _ at b
  change ((C.map v).sum : ℤ) = _ at c
  have prof := profile p ac bc cc qa qb qc P r ar sq
  change (A.map v).count 0 = (C.map v).count 0 + (A.map v).count 2 + 1 ∧
    (B.map v).count 0 = (C.map v).count 0 + 1 ∧ (B.map v).count 2 = 0 ∧ (C.map v).count 2 = 0 at prof
  have no2 : ∀ f ∈ C, v f ≠ 2 := by
    intro f hf e
    exact (List.count_eq_zero.mp prof.2.2.2) (List.mem_map.mpr ⟨f,hf,e⟩)
  have unit : ∀ x ∈ C.map v, x ≤ 1 := by
    intro x hx; obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    have cap : v f ≤ 2 := by simpa [v,valence,cm _ hf] using arity_le_two P r sq ⟨f,List.mem_toFinset.mpr (cm _ hf)⟩
    have := no2 f hf; omega
  have count (xs : List ℕ) (cap : ∀ x ∈ xs, x ≤ 1) : xs.sum + xs.count 0 = xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h := ih (fun y hy => cap y (by simp [hy]))
      have lim := cap x (by simp)
      interval_cases x <;> simp [List.count_cons] <;> omega
  have occ := count _ unit
  rw [List.length_map] at occ
  have h := Branch222.support_card_eq_sum P r
  have same (q : Face G) : arity P r q = v q.val := by simp [v,valence,List.mem_toFinset.mp q.property]
  simp_rw [same] at h
  rw [Finset.sum_coe_sort G.faces.toFinset v,List.sum_toFinset _ (faces_nodup G),
    ← (p.map v).sum_eq,List.map_append,List.map_append,List.sum_append,List.sum_append] at h
  have low := Branch600.center_index_bound P r sq
  have ia := color_incidence G A am ac
  have ib := color_incidence G B bm bc
  have ic := color_incidence G C cm cc
  change (C.map v).count 0 = 0 ∧ (B.map v).count 0 = 1 ∧ (A.map v).count 0 = (A.map v).count 2 + 1 ∧ _
  exact ⟨by omega,by omega,by omega,by omega⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.exact_profile
