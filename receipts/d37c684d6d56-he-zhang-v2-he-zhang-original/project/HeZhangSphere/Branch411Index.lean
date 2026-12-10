import HeZhangSphere.Branch411Obstruction
import HeZhangSphere.Branch600Peaks
import HeZhangSphere.Branch222ThreeCut

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site Branch600 Branch330
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem joint_peak_and_critical {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (ra : r.val ∈ A) (sq : r.val.length = 4) :
    3 * slots P r 0 B + (fractionalPeaks P r).card + (saddles P r).card ≤ 3 ∧
    (2 ≤ (fractionalPeaks P r).card → ∃ v, Critical P r (center v)) := by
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
  have size := Branch411.raw_budget part ac bc cc qa qb qc P r ra sq
  have b := color_incidence G B (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  obtain ⟨ab,_,_⟩ := quota_lengths G A B C part ac bc cc qa qb qc
  constructor
  · change 3 * slots P r 0 B + F.card + S.card ≤ 3
    omega
  · intro two
    change 2 ≤ F.card at two
    have pos : 0 < D.card := by omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
    exact ⟨v,((localI v).resolve_left (Nat.not_le.mpr (Finset.mem_filter.mp hv).2)).2⟩

theorem joint_peak_quota {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (ra : r.val ∈ A) (sq : r.val.length = 4) :
    3 * slots P r 0 B + (fractionalPeaks P r).card + (saddles P r).card ≤ 3 :=
  (joint_peak_and_critical P r part ac bc cc qa qb qc ra sq).1

theorem two_fractional_peaks_have_critical {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (two : 2 ≤ (fractionalPeaks P r).card) : ∃ v, Critical P r (center v) :=
  (joint_peak_and_critical P r part ac bc cc qa qb qc ra sq).2 two


variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- Every incoming wedge of an integer saddle yields a candidate at the
exact requested budget, with a full transferred ray and a remaining peak
anchor. Failure would require a nontrivial balanced bond of width ≤ 9. -/
theorem exact_saddle_candidate (ra : r.val ∈ A) (sq : r.val.length = 4) {t z}
    (saddle : 2 ≤ arity P r t) (wedge : LowWedge P r t z) :
    ∃ (k : Nat) (f : Fin n → ℚ) (q : Face G) (x : Fin n), Repaired P r k t f ∧
      q.val ∈ A ∧ q ≠ r ∧ arity P r q = 0 ∧ x ∈ q.val ∧
      let U := support P (anchorPotential P f x)
      U.card = 2*A.length+B.length ∧
      (¬forcing G (primalEdges G U) → ∃ (s : Face G → Bool) (h : ℕ),
        (∃ g, s g = true) ∧ (∃ g, s g = false) ∧ ConnectedSide (fun g => s g = true) ∧
        ConnectedSide (fun g => s g = false) ∧
        (∀ e ∈ U, s (left G e) = s (right G e)) ∧
        (∀ e : Edge G, s (left G e) ≠ s (right G e) →
          f (src G e) = (h : ℚ) ∧ f (dst G e) = (h : ℚ)) ∧
        boundaryLength (G := G) (highShore P r s h) ≤ 9 ∧ ∀ b, charge P s b = 0) := by
  have cap := joint_peak_quota P r part ac bc cc qa qb qc ra sq
  have sp := Finset.card_pos.mpr (show (saddles P r).Nonempty from
    ⟨t,Finset.mem_filter.mpr ⟨by simp,saddle⟩⟩)
  obtain ⟨k,f,q,x,ray,inA,ne,zero,xq,sz,_⟩ :=
    saddle_construction P r part ac bc cc qa qb qc ra sq saddle wedge
  exact ⟨k,f,q,x,ray,inA,ne,zero,xq,by omega,ray.anchored_obstruction P r x sq⟩

/-- A separating dual triangle would give a forcing set below the
already proved lower bound for this quota. -/
theorem three_boundary_small (R : Fin n → Bool) (three : boundaryLength (G := G) R = 3) :
    ¬(largeShore R ∧ largeShore (fun v => !R v)) := by
  rintro ⟨l,h⟩
  have card := Branch222.three_cut_face_size R three l h
  have low := forcing_budget_lower part ac bc cc card
  have size := (quota_lengths G A B C part ac bc cc qa qb qc).2.2
  omega

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.joint_peak_quota
#print axioms HeZhang.FacialMap.Sphere.Branch411.exact_saddle_candidate
#print axioms HeZhang.FacialMap.Sphere.Branch411.three_boundary_small

#print axioms HeZhang.FacialMap.Sphere.Branch411.two_fractional_peaks_have_critical
