import HeZhangSphere.Branch222Residue

namespace HeZhang.FacialMap.Sphere.Branch222
open Site
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

noncomputable def cornerLevel (q : Face G) := height P r (corner q) / 6

/-- The center index in terms of its three neighboring centers and its
incident corners. The slope normalizations give constants -2 and +1. -/
noncomputable def centerIndex (x : Fin n) : ℚ :=
  (∑ y ∈ (G.neighbors x).toFinset, signed P y * (level P r y : ℚ)) +
  (∑ q : Face G, if x ∈ q.val then signed P x * (cornerLevel P r q : ℚ) else 0) +
  (if P.part x then 1 else -2)

private theorem neighbor_sum (w : Fin n → ℚ) :
    (∑ x, ∑ y ∈ (G.neighbors x).toFinset, w y) = 3 * ∑ y, w y := by
  classical
  have localEq (x) : (∑ y ∈ (G.neighbors x).toFinset, w y) =
      ∑ y : Fin n, if x ∈ G.neighbors y then w y else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext y; simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨G.symmetric _ _,G.symmetric _ _⟩
  simp_rw [localEq]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [←Finset.sum_filter,Finset.sum_const]
  have eq : Finset.univ.filter (· ∈ G.neighbors y) = (G.neighbors y).toFinset := by ext; simp
  rw [eq,List.toFinset_card_of_nodup (G.simple y).1,G.cubic,nsmul_eq_mul]
  norm_num

private theorem face_signed_sum (q : Face G) :
    (∑ x : Fin n, if x ∈ q.val then (signed P x : ℚ) else 0) = 0 := by
  classical
  rw [← Finset.sum_filter]
  have eq : Finset.univ.filter (· ∈ q.val) = q.val.toFinset := by ext; simp
  rw [eq,List.sum_toFinset _ (G.facial _ (List.mem_toFinset.mp q.property)).1]
  have weigh (xs : List (Fin n)) : (xs.map (fun x => (signed P x : ℚ))).sum =
      (xs.length : ℚ) - 2 * (xs.filter P.part).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases b : P.part x <;> simp [signed,b,List.filter_cons,ih] at * <;> linarith
  rw [weigh]
  have h := Fold.face_whites P q
  have eq : (2 : ℚ) * (q.val.filter P.part).length = q.val.length := by exact_mod_cast h
  linarith

theorem index_sum :
    (∑ x, centerIndex P r x) +
      (∑ q : Face G, (1 - (Fold.arity P r q : ℚ))) = 2 := by
  classical
  let p (x : Fin n) : ℚ := level P r x
  have selectedCount : (∑ e : Edge G, load P p e) =
      ((Finset.univ.filter (selected P r)).card : ℚ) := by
    simp only [p,height_load,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [total_load,support_card_eq_sum,Nat.cast_sum] at selectedCount
  have faceCancel : (∑ x : Fin n, ∑ q : Face G,
      if x ∈ q.val then (signed P x : ℚ) * cornerLevel P r q else 0) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro q _
    have h := congrArg (· * (cornerLevel P r q : ℚ)) (face_signed_sum P q)
    simpa [Finset.sum_mul,ite_mul] using h
  have signs := total_load P (fun _ => 1)
  have zero (e : Edge G) : load P (fun _ => 1) e = 0 := by simp [load]
  simp only [zero,Finset.sum_const_zero,mul_one] at signs
  have offset (x : Fin n) : (if P.part x then (1 : ℚ) else -2) =
      (-1 - 3 * signed P x)/2 := by cases b : P.part x <;> norm_num [signed,b]
  have chi := G.sphere
  rw [dart_count] at chi
  have fn : 2*G.faces.length = n+4 := by omega
  have fq : (2 : ℚ)*G.faces.length = n+4 := by exact_mod_cast fn
  have faceCard : Fintype.card (Face G) = G.faces.length :=
    (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
  simp only [centerIndex,Finset.sum_add_distrib,neighbor_sum,faceCancel,offset,div_eq_mul_inv,←Finset.sum_mul,
    Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,faceCard,
    Fintype.card_fin,nsmul_eq_mul,mul_one,mul_neg,add_zero]
  dsimp only [p] at selectedCount
  linarith

#print axioms index_sum
end HeZhang.FacialMap.Sphere.Branch222
