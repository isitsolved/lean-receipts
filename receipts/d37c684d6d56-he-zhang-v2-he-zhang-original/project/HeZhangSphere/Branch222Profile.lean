import HeZhangSphere.Branch600Quota
import HeZhangSphere.Branch222Layers

namespace HeZhang.FacialMap.Sphere.Branch222
open Branch600 Fold
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)

include part ac bc cc qa qb qc in
theorem balanced_sizes :
    A.length = B.length ∧ B.length = C.length ∧ G.faces.length = 2*A.length+B.length := by
  have count {X} (h : ∀ f ∈ X, f ∈ G.faces) (c : CoversOnce X) := color_incidence G X h c
  have a := count (X := A) (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have b := count (X := B) (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  have c := count (X := C) (fun f hf => part.mem_iff.mp (by simp [hf])) cc
  have h := part.length_eq
  simp only [List.length_append] at h
  omega

include part in
theorem a_source (q : squares A = 2) : ∃ r : Face G, r.val ∈ A ∧ r.val.length = 4 := by
  obtain ⟨f,h,s⟩ := List.countP_pos_iff.mp (show 0 < squares A by omega)
  exact ⟨⟨f,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [h]))⟩,h,by simpa using s⟩

private theorem occupied (P : Bipartition G) (r : Face G) (sq : r.val.length = 4)
    (X : List (List (Fin n))) :
    (X.map (faceArity P r)).sum + slots P r 0 X = X.length + slots P r 2 X := by
  induction X with
  | nil => rfl
  | cons f rest ih =>
    have cap : faceArity P r f ≤ 2 := by
      unfold faceArity
      split
      · exact arity_le_two P r sq _
      · decide
    unfold slots at *
    interval_cases h : faceArity P r f <;> simp [List.countP_cons,h] <;> omega

include part ac bc cc qa qb qc in
/-- The still-undetermined number of zero-load corners in C gives the
exact edge deficit before any modification. The root is counted among the
zero-load corners in A. -/
theorem point_profile (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4) :
    slots P r 2 B = 0 ∧ slots P r 2 C = 0 ∧
    slots P r 0 B = slots P r 0 C ∧ slots P r 0 A = slots P r 2 A + slots P r 0 C ∧
    (Finset.univ.filter (selected P r)).card + 3*slots P r 0 C = 2*A.length+B.length := by
  have am (f) (hf : f ∈ A) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have bm (f) (hf : f ∈ B) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have cm (f) (hf : f ∈ C) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  obtain ⟨ab,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have off {X} (inside : ∀ f ∈ X, f ∈ G.faces) (outside : ∀ f ∈ X, f ∉ A) : slots P r 2 X = 0 := by
    apply List.countP_eq_zero.mpr
    intro f hf
    let g : Face G := ⟨f,List.mem_toFinset.mpr (inside _ hf)⟩
    have ne : arity P r g ≠ 2 := by
      intro h
      have col := saddle_root_color P r _ (classColor_proper part ac bc cc) h.ge
      by_cases b : f ∈ B <;> simp [classColor,g,outside _ hf,b,ra] at col
      all_goals revert col; decide
    simpa [faceArity,inside _ hf,g] using ne
  have b0 := off bm (fun f hb ha => (List.pairwise_append.mp ab).2.2 f ha f hb rfl)
  have c0 := off cm (fun f hc ha => sep f (List.mem_append_left _ ha) f hc rfl)
  have a := cover_arity P r am ac
  have b := cover_arity P r bm bc
  have c := cover_arity P r cm cc
  have oa := occupied P r sq A
  have ob := occupied P r sq B
  have oc := occupied P r sq C
  have sizes := balanced_sizes part ac bc cc qa qb qc
  have old := support_card_eq_sum P r
  have sum : (∑ q : Face G, arity P r q) = (G.faces.map (faceArity P r)).sum := by
    have eq (q : Face G) : arity P r q = faceArity P r q.val := by simp [faceArity,List.mem_toFinset.mp q.property]
    simp_rw [eq]
    rw [Finset.sum_coe_sort G.faces.toFinset (faceArity P r),List.sum_toFinset _ (faces_nodup G)]
  rw [sum,←(part.map (faceArity P r)).sum_eq,List.map_append,List.map_append,List.sum_append,List.sum_append] at old
  exact ⟨b0,c0,by omega,by omega,by omega⟩

#print axioms point_profile
end HeZhang.FacialMap.Sphere.Branch222
