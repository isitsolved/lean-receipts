import Frankl78.ActualWeightV50
import Frankl78.CrownBudget

/-! For a root of span at most eight, the actual crown is upward closed
inside the family. Hence a fibre whose top lies outside that crown can
be counted with the same three-point estimate as the ordinary fibres. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 1800000

theorem actual_residual_rank_v50 (R : Root F) {A : Finset α}
    (hA : A ∈ actualResidualV25 F) : A.card+2 ≤ (activeGround F).card := by
  obtain ⟨hf,hc⟩ := Finset.mem_sdiff.mp hA
  have he : ∃ v∈activeGround F, v∉A := by
    by_contra! hn
    have h : A=activeGround F := Finset.Subset.antisymm (crown_member_ground hf) (fun v hv=>hn v hv)
    exact hc (Finset.mem_insert.mpr (Or.inl h))
  obtain ⟨v,hv,hvA⟩ := he
  obtain ⟨ht,hvt,hsub⟩ := root_absence_threshold_v23 R hv
  have hlt : A.card < (absenceV23 F v).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub A hf hvA,?_⟩
    intro h
    exact hc (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨v,hv,h.symm⟩)))
  have hlt' : (absenceV23 F v).card < (activeGround F).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨crown_member_ground ht,?_⟩
    intro h
    exact hvt (h.symm ▸ hv)
  omega

theorem actual_crown_upward_v50 (R : Root F) (hspan : R.k ≤ R.h+8)
    {A B : Finset α} (ha : A ∈ actualCrownV23 F) (hb : B∈F) (hsub : A⊆B) :
    B ∈ actualCrownV23 F := by
  by_contra hn
  have hB := actual_residual_rank_v50 R (Finset.mem_sdiff.mpr ⟨hb,hn⟩)
  have hA : (activeGround F).card ≤ A.card+2 := by
    rcases Finset.mem_insert.mp ha with rfl | he
    · omega
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    have hm := (root_missing_rank_v23 R hspan v).2
    have hh := Finset.card_sdiff_add_card_eq_card (missing_subset_ground_v23 hv)
    unfold absenceV23
    omega
  have he : A=B := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact hn (he ▸ ha)

private theorem actual_exterior_union_v50 (A D : Finset α) : A \ D ∪ D = A ∪ D := by
  ext x
  simp

private theorem actual_low_fibre_v50 (R : Root F) (hspan : R.k ≤ R.h+8) {T : Finset α} (hT : T∈F)
    (ht : T.card=3) (O : Finset α) (hO : O ∈ (actualResidualV25 F).image (fun A=>A\T))
    (ho : O∪T ∉ actualCrownV23 F) :
    let J := (actualResidualV25 F).filter (fun A=>A\T=O)
    4 * J.card ≤ 3 * (∑ A∈J, (A∩T).card) := by
  let J := (actualResidualV25 F).filter (fun A=>A\T=O)
  let tr := fun A : Finset α => A∩T
  let K := J.image tr
  have hi : Set.InjOn tr (↑J : Set (Finset α)) := by
    intro A ha B hb he
    have h : A \ T = B \ T :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    calc
      A = (A \ T) ∪ tr A := (Finset.sdiff_union_inter _ _).symm
      _ = (B \ T) ∪ tr B := by rw [h,he]
      _ = B := Finset.sdiff_union_inter _ _
  have hJ : ∀ A∈F, A\T=O → A∈J := by
    intro A ha he
    have ho' := ho
    rw [←he,actual_exterior_union_v50] at ho'
    have hc : A∉actualCrownV23 F := fun h => ho'
      (actual_crown_upward_v50 R hspan h (R.minimal.1.1 A ha T hT) Finset.subset_union_left)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hc⟩,he⟩
  have hu : UC K := by
    intro X hx Y hy
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hfa,hoa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hfb,hob⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_image.mpr ⟨A ∪ B,hJ _ (R.minimal.1.1 A (Finset.mem_sdiff.mp hfa).1 B
      (Finset.mem_sdiff.mp hfb).1) ?_,Finset.union_inter_distrib_right _ _ _⟩
    rw [Finset.union_sdiff_distrib,hoa,hob,Finset.union_idempotent]
  have hs : ∀ X ∈ K, X ⊆ T := by
    intro X hx
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.inter_subset_right
  have top : T ∈ K := by
    obtain ⟨A,hf,he⟩ := Finset.mem_image.mp hO
    refine Finset.mem_image.mpr ⟨A∪T,hJ _ (R.minimal.1.1 A (Finset.mem_sdiff.mp hf).1 T hT) ?_,?_⟩
    · simp [Finset.union_sdiff_distrib,he]
    · exact Finset.inter_eq_right.mpr Finset.subset_union_right
  have h := triple_fibre_v50 ht hu hs top
  unfold crownRankSum K at h
  rw [Finset.card_image_of_injOn hi, Finset.sum_image hi] at h
  exact h


theorem actual_fibre_bound_v50 (R : Root F) (hspan : R.k ≤ R.h+8)
    {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    let G := actualResidualV25 F
    4*G.card ≤ 3*(∑ x∈T, freq G x) + ∑ A∈G,actualChargeV50 F T A := by
  classical
  let G := actualResidualV25 F
  let proj := fun A : Finset α => A\T

  let I := G.image proj
  have hproj : ∀ A ∈ G, proj A ∈ I := fun A ha => Finset.mem_image_of_mem _ ha
  have hf : ∀ O ∈ I, (∑ _A ∈ G.filter (fun A => proj A = O), (4 : ℕ)) ≤
      ∑ A ∈ G.filter (fun A => proj A = O), (3*(A∩T).card + actualChargeV50 F T A) := by
    intro O hO
    have hsame : ∀ A ∈ G.filter (fun A => proj A = O), A∪T=O∪T := by
      intro A hA
      have he : A\T=O := (Finset.mem_filter.mp hA).2
      rw [←he,actual_exterior_union_v50]
    by_cases h : O∪T ∈ actualCrownV23 F
    · apply Finset.sum_le_sum
      intro A hA
      have hh : A∪T ∈ actualCrownV23 F := by rw [hsame A hA]; exact h
      unfold actualChargeV50
      rw [if_pos hh]
      by_cases hd : Disjoint A T
      · rw [if_pos hd]; omega
      · have hpos : 0 < (A∩T).card := by
          by_contra! h0
          exact hd (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega)))
        rw [if_neg hd]
        omega
    · have hl := actual_low_fibre_v50 R hspan hT ht O hO h
      let J := G.filter (fun A => proj A = O)
      change 4*J.card ≤ 3*(∑ A∈J, (A∩T).card) at hl
      rw [Finset.sum_const_nat (m:=4) (fun _ _=>rfl),Nat.mul_comm]
      rw [Finset.mul_sum] at hl
      exact hl.trans (Finset.sum_le_sum (fun A _ => by omega))
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_fiberwise_of_maps_to hproj,Finset.sum_fiberwise_of_maps_to hproj,
      Finset.sum_const_nat (m := 4) (fun _ _ => rfl)] at hall
  have he : (∑ A∈G,(A∩T).card) = ∑ x∈T, freq G x := by
    calc
      _ = ∑ A ∈ G, ∑ x ∈ T, (if x ∈ A then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro A _
        have h : T.filter (fun x => x ∈ A) = A∩T := by ext; simp [and_comm]
        rw [Finset.sum_boole,Nat.cast_id,h]
      _ = ∑ x ∈ T, freq G x := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_boole,Nat.cast_id]
        rfl
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,he] at hall
  rw [Nat.mul_comm] at hall
  exact hall

theorem actual_charge_row_v50 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=31) (hspan : R.k ≤ R.h+8) {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    24 ≤ ∑ A∈actualResidualV25 F, actualChargeV50 F T A := by
  have hall := actual_fibre_bound_v50 R hspan hT ht
  dsimp only at hall
  have hc := actual_residual_card_v25 R
  have hf := R.size
  have hs : (∑ x∈T, freq (actualResidualV25 F) x) ≤ ∑ _x∈T,(20:ℕ) := by
    apply Finset.sum_le_sum
    intro x hx
    have := root_residual_column_cap_v25 R hspan (crown_member_ground hT hx)
    omega
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,ht] at hs
  omega

#print axioms actual_charge_row_v50
end Frankl78
