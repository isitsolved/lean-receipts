import HeZhangSphere.Branch222Profile
import HeZhangSphere.Branch600Peaks

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Combining the local center index estimates with the shared two-ray
budget retains both fractional peaks and integer saddles in the bound.
The source may lie in any face class. -/
theorem support_peak_inequality (sq : r.val.length = 4) :
    n + 2*(fractionalPeaks P r).card + 2*(saddles P r).card ≤
      2*(Finset.univ.filter (selected P r)).card + 4 := by
  classical
  let D := Finset.univ.filter (fun v : Fin n => selectedDegree P r v + 1 < markedCount P r v)
  let F := fractionalPeaks P r
  let S := saddles P r
  have localI (v : Fin n) := (show markedCount P r v ≤ selectedDegree P r v + 1 ∨
      markedCount P r v ≤ selectedDegree P r v + 2 ∧ Critical P r (center v) from by
    cases e : P.part v with
    | false => exact black_local_index P r e
    | true => exact white_local_index P r sq e)
  let T := D.image (Site.center (G := G)) ∪ S.image Site.corner
  have crit : ∀ v ∈ T, Critical P r v := by
    intro t ht
    rcases Finset.mem_union.mp ht with a|a
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp a
      exact ((localI v).resolve_left (Nat.not_le.mpr (Finset.mem_filter.mp hv).2)).2
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp a
      exact (Finset.mem_filter.mp hq).2
  have d := joint_budget P r sq crit
  have disj : Disjoint (D.image (Site.center (G := G))) (S.image Site.corner) := by
    apply Finset.disjoint_left.mpr
    intro v a b
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨_,_,e⟩ := Finset.mem_image.mp b
    cases e
  unfold T at d
  rw [Finset.card_union_of_disjoint disj,Finset.card_image_of_injective _ (fun _ _ e => Site.center.inj e),
    Finset.card_image_of_injective _ (fun _ _ e => Site.corner.inj e)] at d
  have per (v : Fin n) : markedCount P r v + (if v ∈ F then 1 else 0) ≤
      selectedDegree P r v + 1 + (if v ∈ D then 1 else 0) := by
    by_cases a : v ∈ F
    · have le := strict_peak_index P r (Finset.mem_filter.mp a).2
      split_ifs <;> omega
    · by_cases b : v ∈ D
      · simp [a,b]
        have := localI v
        omega
      · have le : markedCount P r v ≤ selectedDegree P r v + 1 := by simpa [D] using b
        simpa [a,b] using le
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => per x)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_selectedDegree,Nat.cast_id] at sum
  have eu := marked_euler P r
  change n + 2*F.card + 2*S.card ≤ _
  omega

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

theorem balanced_peak_inequality (ra : r.val ∈ A) (sq : r.val.length = 4) :
    3*slots P r 0 C + (fractionalPeaks P r).card + (saddles P r).card ≤ 4 := by
  have bound := support_peak_inequality P r sq
  have used := (point_profile part ac bc cc qa qb qc P r ra sq).2.2.2.2
  have a := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have sizes := balanced_sizes part ac bc cc qa qb qc
  omega

theorem no_integer_saddle_profile (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) :
    slots P r 0 A = 1 ∧ slots P r 0 B = 1 ∧ slots P r 0 C = 1 ∧
      (fractionalPeaks P r).card ≤ 1 ∧
      (Finset.univ.filter (selected P r)).card + 3 = 2*A.length+B.length := by
  have bound := balanced_peak_inequality P r part ac bc cc qa qb qc ra sq
  obtain ⟨_,_,bcEq,aEq,cost⟩ := point_profile part ac bc cc qa qb qc P r ra sq
  have sA : slots P r 2 A = 0 := by
    apply List.countP_eq_zero.mpr
    intro f hf
    have mem := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
    let g : Face G := ⟨f,List.mem_toFinset.mpr mem⟩
    have no : g ∉ saddles P r := by simp [none]
    have ar : ¬ 2 ≤ arity P r g := fun h => no (Finset.mem_filter.mpr ⟨by simp,h⟩)
    have ne : arity P r g ≠ 2 := by omega
    simpa [faceArity,g,mem] using ne
  have root : arity P r r = 0 := by simp [arity,lows,below,root_height]
  have z : 0 < slots P r 0 A := List.countP_pos_iff.mpr
    ⟨r.val,ra,by simp [faceArity,List.mem_toFinset.mp r.property,root]⟩
  omega

theorem two_integer_saddle_profile (ra : r.val ∈ A) (sq : r.val.length = 4)
    (two : (saddles P r).card = 2) :
    slots P r 0 B = 0 ∧ slots P r 0 C = 0 ∧
      (Finset.univ.filter (selected P r)).card = 2*A.length+B.length := by
  have bound := balanced_peak_inequality P r part ac bc cc qa qb qc ra sq
  obtain ⟨_,_,bcEq,_,cost⟩ := point_profile part ac bc cc qa qb qc P r ra sq
  omega

/-- With a single fractional critical site and no integer saddles, every
ascent strand reaching a maximum ends at a corner. -/
theorem no_fractional_peak_of_single_stop (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {w : Fin n}
    (single : ∀ v : Fin n, Critical P r (center v) → v = w) :
    ∀ v : Fin n, ¬CenterPeak P r v := by
  classical
  intro v peak
  have localB (x : Fin n) : markedCount P r x + (if x = v then 1 else 0) ≤
      selectedDegree P r x + 1 + (if x = w then 1 else 0) := by
    by_cases eq : x = v
    · subst x
      have le := strict_peak_index P r peak
      split_ifs <;> omega
    have idx := (show markedCount P r x ≤ selectedDegree P r x + 1 ∨
        markedCount P r x ≤ selectedDegree P r x + 2 ∧ Critical P r (center x) from by
      cases h : P.part x with
      | false => exact black_local_index P r h
      | true => exact white_local_index P r sq h)
    rcases idx with h|⟨h,crit⟩
    · split_ifs <;> omega
    · have wx := single x crit; subst w; simp [eq]; omega
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun x _ => localB x)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_selectedDegree,Nat.cast_id] at tot
  have e := marked_euler P r
  have cost := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.2
  have a := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have sizes := balanced_sizes part ac bc cc qa qb qc
  omega

#print axioms no_fractional_peak_of_single_stop
#print axioms balanced_peak_inequality
#print axioms no_integer_saddle_profile
#print axioms two_integer_saddle_profile
end HeZhang.FacialMap.Sphere.Branch222
