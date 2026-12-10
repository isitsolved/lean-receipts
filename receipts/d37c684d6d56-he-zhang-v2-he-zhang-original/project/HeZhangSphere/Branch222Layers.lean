import HeZhangSphere.FoldSaddle
import HeZhangSphere.RootAnchor

namespace HeZhang.FacialMap.Sphere.Branch222
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private noncomputable def mark (d : Dart G) : ℕ :=
  if level P r d.val.1 ≠ level P r d.val.2 then 1 else 0

/-- Counting selected boundary darts face by face or by their underlying edges
identifies the support cardinality with the sum of the integer arities. -/
theorem support_card_eq_sum :
    (Finset.univ.filter (selected P r)).card = ∑ q : Face G, Fold.arity P r q := by
  classical
  let val (d : Fin n × Fin n) := decide (level P r d.1 ≠ level P r d.2)
  have face (q : Face G) : (∑ d : Dart G, if faceOf G d = q then mark P r d else 0) =
      2 * Fold.arity P r q := by
    rw [← Fold.degree_eq_twice_arity]
    have eq (d : Dart G) : (if faceOf G d = q then mark P r d else 0) =
        (if d.val ∈ (darts q.val).filter val then 1 else 0) := by
      simp only [←faceOf_eq,List.mem_filter,val,decide_eq_true_eq,mark]
      split_ifs <;> tauto
    simp_rw [eq]
    rw [Finset.sum_coe_sort _ (fun d => if d ∈ (darts q.val).filter val then 1 else 0),
      ← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    have eqSets : ((G.faces.flatMap darts).toFinset.filter (· ∈ (darts q.val).filter val)) =
        ((darts q.val).filter val).toFinset := by
      ext d
      simp only [Finset.mem_filter,List.mem_toFinset,and_iff_right_iff_imp]
      exact fun h => List.mem_flatMap.mpr ⟨q.val,List.mem_toFinset.mp q.property,(List.mem_filter.mp h).1⟩
    rw [eqSets,List.toFinset_card_of_nodup]
    exact ((List.pairwise_flatMap.mp (darts_nodup G)).1 _ (List.mem_toFinset.mp q.property)).filter _
  have both := congrArg (fun a : Face G → ℕ => ∑ q, a q) (funext face)
  dsimp only at both
  rw [Finset.sum_comm] at both
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,←Finset.mul_sum] at both
  rw [←(orientations G).sum_comp (mark P r),Fintype.sum_sum_type] at both
  have plus (e : Edge G) : mark P r ((orientations G) (.inl e)) =
      if selected P r e then 1 else 0 := rfl
  have minus (e : Edge G) : mark P r ((orientations G) (.inr e)) =
      if selected P r e then 1 else 0 := by
    dsimp [mark,selected,orientations,reverseDart,src,dst]
    by_cases eq : level P r e.val.val.2 = level P r e.val.val.1
    · simp only [eq,not_true_eq_false,if_false]
    · simp only [eq,Ne.symm eq,not_false_eq_true,if_true]
  simp_rw [plus,minus] at both
  simpa only [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,←two_mul,
    Nat.mul_right_inj (by decide : 2 ≠ 0)] using both

/-- All zero-load corners except the root are counted once in the deficit.
This identity works for both the single- and double-saddle alternatives. -/
theorem support_balance (sq : r.val.length = 4) :
    (Finset.univ.filter (selected P r)).card + 1 +
      (Finset.univ.filter (fun q : Face G => q ≠ r ∧ Fold.arity P r q = 0)).card =
    G.faces.length + (Finset.univ.filter (fun q : Face G => Fold.arity P r q = 2)).card := by
  classical
  have root : Fold.arity P r r = 0 := by
    have all (w : Bool) : Fold.lows P r r w = [] := by
      simp [Fold.lows,Fold.below,root_height]
    simp [Fold.arity,all]
  have point (q : Face G) :
      Fold.arity P r q + (if q = r then 1 else 0) +
        (if q ≠ r ∧ Fold.arity P r q = 0 then 1 else 0) =
      1 + (if Fold.arity P r q = 2 then 1 else 0) := by
    by_cases eq : q = r
    · simp [eq,root]
    · have cap := Fold.arity_le_two P r sq q
      have cases : Fold.arity P r q = 0 ∨ Fold.arity P r q = 1 ∨ Fold.arity P r q = 2 := by omega
      rcases cases with h|h|h <;> simp [eq,h]
  have total := congrArg (fun a : Face G → ℕ => ∑ q, a q) (funext point)
  dsimp only at total
  have count : Fintype.card (Face G) = G.faces.length :=
    (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
  rw [support_card_eq_sum]
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,←Finset.sum_filter,
    Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,count] using total

#print axioms support_card_eq_sum
#print axioms support_balance
end HeZhang.FacialMap.Sphere.Branch222
