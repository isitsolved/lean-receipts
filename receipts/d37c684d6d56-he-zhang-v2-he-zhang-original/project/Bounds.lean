import HeZhangSphere.Branch222PeakQuota
import HeZhangSphere.Budget
import HeZhang.FacialLower

/-! The count below adapts the occupancy argument of Branch222Profile
without imposing any square allocation. All counts are natural numbers. -/
open HeZhang.FacialMap HeZhang.FacialMap.Sphere
open Site Fold Branch600 Branch330

namespace Ver6
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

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

/-- Lemma 10, valid even without ordering the colour classes. -/
theorem unified_bound (P : Bipartition G) (r : Face G)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) :
    (Finset.univ.filter (selected P r)).card + 3 * slots P r 0 C = 3 * C.length ∧
    3 * slots P r 0 C + (saddles P r).card + (fractionalPeaks P r).card ≤ squares C + 2 := by
  have am (f) (hf : f ∈ A) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have bm (f) (hf : f ∈ B) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have cm (f) (hf : f ∈ C) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  obtain ⟨_,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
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
  have c0 := off cm (fun f hc ha => sep f (List.mem_append_left _ ha) f hc rfl)
  have a := cover_arity P r am ac
  have b := cover_arity P r bm bc
  have c := cover_arity P r cm cc
  have oc := occupied P r sq C
  have old := Branch222.support_card_eq_sum P r
  have sum : (∑ q : Face G, arity P r q) = (G.faces.map (faceArity P r)).sum := by
    have eq (q : Face G) : arity P r q = faceArity P r q.val := by simp [faceArity,List.mem_toFinset.mp q.property]
    simp_rw [eq]
    rw [Finset.sum_coe_sort G.faces.toFinset (faceArity P r),List.sum_toFinset _ (faces_nodup G)]
  rw [sum,←(part.map (faceArity P r)).sum_eq,List.map_append,List.map_append,List.sum_append,List.sum_append] at old
  have inc := color_incidence G C cm cc
  have bound := Branch222.support_peak_inequality P r sq
  constructor <;> omega

/-- Clear denominators in Theorem 1 to avoid truncated subtraction. -/
theorem formula_from_classes (allMaps : AllClasses)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ab : B.length ≤ A.length) (bc' : C.length ≤ B.length) :
    ∃ k, leastSize (cfSize G) k ∧ k = 2*A.length+B.length ∧
      k + C.length = G.faces.length + A.length ∧
      6*k + 2*squares C = 3*n + 12 + 2*squares A := by
  obtain ⟨k,x,y,hk,hx,hy,ke⟩ := allMaps n G
  obtain ⟨ha,hb⟩ := exact_colored_face_numbers part ac bc cc ab bc'
  have ex := Nat.le_antisymm (ha.2 _ hx.1) (hx.2 _ ha.1)
  have ey := Nat.le_antisymm (hb.2 _ hy.1) (hy.2 _ hb.1)
  have ai := color_incidence G A (fun f h => part.mem_iff.mp (by simp [h])) ac
  have ci := color_incidence G C (fun f h => part.mem_iff.mp (by simp [h])) cc
  have len := part.length_eq
  simp only [List.length_append] at len
  have eu := G.sphere
  have dc := dart_count G
  exact ⟨k,hk,by omega,by omega,by omega⟩

end Ver6
#print axioms Ver6.unified_bound
