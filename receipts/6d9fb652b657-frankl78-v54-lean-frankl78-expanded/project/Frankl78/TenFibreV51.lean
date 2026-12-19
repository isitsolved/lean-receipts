import Frankl78.MainV50

/-! Keep only actual crown rows with at least eight points. This part of
the crown is upward closed inside F on ten points, with no assumption
on the span of the frequencies. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

noncomputable def trimmedCrownV51 (F : Family α) : Family α :=
  (actualCrownV23 F).filter (fun A=>8≤A.card)

noncomputable def trimmedResidualV51 (F : Family α) : Family α := F \ trimmedCrownV51 F

noncomputable def shortRowsV51 (F : Family α) : Family α := actualCrownV23 F \ trimmedCrownV51 F

noncomputable def eightRowsV51 (F : Family α) : Family α :=
  (actualCrownV23 F).filter (fun A=>A.card=8)

noncomputable def trimmedChargeV51 (F : Family α) (T A : Finset α) : ℕ :=
  if A∪T ∈ trimmedCrownV51 F then (if Disjoint A T then 4 else 1) else 0

theorem trimmed_upward_v51 (R : Root F) (hn : (activeGround F).card=10)
    {A B : Finset α} (ha : A∈trimmedCrownV51 F) (hb : B∈F) (hsub : A⊆B) :
    B∈trimmedCrownV51 F := by
  have h8 := (Finset.mem_filter.mp ha).2
  have hcard := Finset.card_le_card hsub
  by_cases hc : B∈actualCrownV23 F
  · exact Finset.mem_filter.mpr ⟨hc,by omega⟩
  have hB := actual_residual_rank_v50 R (Finset.mem_sdiff.mpr ⟨hb,hc⟩)
  have he : A=B := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact he ▸ ha

private theorem trimmed_exterior_union_v51 (A D : Finset α) : A \ D ∪ D = A ∪ D := by
  ext x
  simp

private theorem trimmed_low_fibre_v51 (R : Root F) (hn : (activeGround F).card=10) {T : Finset α} (hT : T∈F)
    (ht : T.card=3) (O : Finset α) (hO : O ∈ (trimmedResidualV51 F).image (fun A=>A\T))
    (ho : O∪T ∉ trimmedCrownV51 F) :
    let J := (trimmedResidualV51 F).filter (fun A=>A\T=O)
    4 * J.card ≤ 3 * (∑ A∈J, (A∩T).card) := by
  let J := (trimmedResidualV51 F).filter (fun A=>A\T=O)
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
    rw [←he,trimmed_exterior_union_v51] at ho'
    have hc : A∉trimmedCrownV51 F := fun h => ho'
      (trimmed_upward_v51 R hn h (R.minimal.1.1 A ha T hT) Finset.subset_union_left)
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


theorem trimmed_fibre_v51 (R : Root F) (hn : (activeGround F).card=10)
    {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    let G := trimmedResidualV51 F
    4*G.card ≤ 3*(∑ x∈T, freq G x) + ∑ A∈G,trimmedChargeV51 F T A := by
  classical
  let G := trimmedResidualV51 F
  let proj := fun A : Finset α => A\T

  let I := G.image proj
  have hproj : ∀ A ∈ G, proj A ∈ I := fun A ha => Finset.mem_image_of_mem _ ha
  have hf : ∀ O ∈ I, (∑ _A ∈ G.filter (fun A => proj A = O), (4 : ℕ)) ≤
      ∑ A ∈ G.filter (fun A => proj A = O), (3*(A∩T).card + trimmedChargeV51 F T A) := by
    intro O hO
    have hsame : ∀ A ∈ G.filter (fun A => proj A = O), A∪T=O∪T := by
      intro A hA
      have he : A\T=O := (Finset.mem_filter.mp hA).2
      rw [←he,trimmed_exterior_union_v51]
    by_cases h : O∪T ∈ trimmedCrownV51 F
    · apply Finset.sum_le_sum
      intro A hA
      have hh : A∪T ∈ trimmedCrownV51 F := by rw [hsame A hA]; exact h
      unfold trimmedChargeV51
      rw [if_pos hh]
      by_cases hd : Disjoint A T
      · rw [if_pos hd]; omega
      · have hpos : 0 < (A∩T).card := by
          by_contra! h0
          exact hd (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega)))
        rw [if_neg hd]
        omega
    · have hl := trimmed_low_fibre_v51 R hn hT ht O hO h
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

theorem trimmed_size_v51 (R : Root F) :
    (trimmedResidualV51 F).card = (actualResidualV25 F).card + (shortRowsV51 F).card := by
  have ht : trimmedCrownV51 F ⊆ actualCrownV23 F := Finset.filter_subset _ _
  have h := Finset.card_sdiff_add_card_eq_card ht
  have hc := Finset.card_sdiff_add_card_eq_card (root_actual_crown_subset_v23 R)
  have he := Finset.card_sdiff_add_card_eq_card (Finset.Subset.trans ht (root_actual_crown_subset_v23 R))
  unfold trimmedResidualV51 actualResidualV25 shortRowsV51
  omega

theorem trimmed_freq_v51 (R : Root F) (hn : (activeGround F).card=10)
    {x : α} (hx : x∈activeGround F) :
    freq (trimmedResidualV51 F) x + 10 ≤ R.k + (shortRowsV51 F).card := by
  have ht : trimmedCrownV51 F ⊆ actualCrownV23 F := Finset.filter_subset _ _
  have h := freq_sdiff_exact_v8 ht x
  have hc := freq_sdiff_exact_v8 (root_actual_crown_subset_v23 R) x
  have he := freq_sdiff_exact_v8 (Finset.Subset.trans ht (root_actual_crown_subset_v23 R)) x
  have hp := ten_local_three_v49 R hn hx
  have hf := root_crown_freq_v23 R hx
  have hu : freq (shortRowsV51 F) x ≤ (shortRowsV51 F).card := Finset.card_filter_le _ _
  unfold trimmedResidualV51 shortRowsV51 at *
  omega

theorem trimmed_row_v51 (R : Root F) (hn : (activeGround F).card=10) (hk : R.k=32)
    {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    18 ≤ 5*(shortRowsV51 F).card + ∑ A∈trimmedResidualV51 F,trimmedChargeV51 F T A := by
  have hall := trimmed_fibre_v51 R hn hT ht
  dsimp only at hall
  have hc := actual_residual_card_v25 R
  have hsize := trimmed_size_v51 R
  have hf := R.size
  have hs : (∑ x∈T, freq (trimmedResidualV51 F) x) ≤ ∑ _x∈T,(22+(shortRowsV51 F).card) := by
    apply Finset.sum_le_sum
    intro x hx
    have := trimmed_freq_v51 R hn (crown_member_ground hT hx)
    omega
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,ht] at hs
  omega

#print axioms trimmed_row_v51
end Frankl78
