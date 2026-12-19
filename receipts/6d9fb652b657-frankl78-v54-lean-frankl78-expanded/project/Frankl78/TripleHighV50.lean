import Frankl78.Boundary57V49

/-! A three-point fibre containing its top has mean size at least 4/3.
In the ordinary residual, the only fibres that can lose their top have
union with the chosen triple of size at least n−1. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 1800000

theorem triple_fibre_v50 {D : Finset α} (hd : D.card = 3)
    (hu : UC F) (hsub : ∀ X ∈ F, X ⊆ D) (htop : D ∈ F) :
    4 * F.card ≤ 3 * crownRankSum F := by
  let S := F.filter (fun X => X.card = 1)
  let P := F.filter (fun X => X.card = 2)
  have hs : S.card ≤ 3 := by
    have h : S ⊆ D.powersetCard 1 := by
      intro X hX
      obtain ⟨hx,hc⟩ := Finset.mem_filter.mp hX
      exact Finset.mem_powersetCard.mpr ⟨hsub X hx,hc⟩
    have he := Finset.card_le_card h
    rw [Finset.card_powersetCard,hd] at he
    exact he.trans (by decide)
  have hp : S.card ≤ 1 + 2 * P.card := by
    by_cases h : S.card ≤ 1
    · omega
    obtain ⟨A,hA,B,hB,hne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    obtain ⟨ha,ha1⟩ := Finset.mem_filter.mp hA
    obtain ⟨hb,hb1⟩ := Finset.mem_filter.mp hB
    have h2 : (A∪B).card = 2 := by
      have hle := Finset.card_union_le A B
      by_contra hn
      have haa : A=A∪B := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have hbb : B=A∪B := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact hne (haa.trans hbb.symm)
    have hpos : 0 < P.card :=
      Finset.card_pos.mpr ⟨A∪B,Finset.mem_filter.mpr ⟨hu A ha B hb,h2⟩⟩
    omega
  have hsum : (∑ X ∈ F, ((4 : ℕ) + (if X.card = 2 then 2 else 0) +
      (if D = X then 5 else 0))) ≤
      ∑ X ∈ F, (3*X.card + (if X.card = 1 then 1 else 0) +
      (if (∅ : Finset α) = X then 4 else 0)) := by
    apply Finset.sum_le_sum
    intro X hX
    have h0 : (∅ : Finset α) = X ↔ X.card = 0 :=
      eq_comm.trans Finset.card_eq_zero.symm
    simp only [h0]
    by_cases hD : D = X
    · subst X
      simp [hd]
    rw [if_neg hD]
    split_ifs <;> omega
  have hp2 : (∑ X ∈ F, (if X.card = 2 then 2 else 0 : ℕ)) = 2*P.card := by
    rw [←Finset.sum_filter]
    simp [P,Nat.mul_comm]
  simp only [Finset.sum_add_distrib, hp2, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_eq,if_pos htop,Finset.sum_boole,Nat.cast_id,←Finset.mul_sum] at hsum
  unfold S at hp
  unfold crownRankSum
  split at hsum <;> omega

private theorem residual_of_small_v50 {A : Finset α} (ha : A∈F)
    (hs : A.card + 1 < (activeGround F).card) : A ∈ ordinaryResidual F := by
  apply Finset.mem_sdiff.mpr
  refine ⟨ha,?_⟩
  intro hc
  rcases Finset.mem_insert.mp hc with rfl | he
  · omega
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    have := Finset.card_erase_add_one hx
    omega

private theorem exterior_union_v50 (A D : Finset α) : A \ D ∪ D = A ∪ D := by
  ext x
  simp

/-- An ordinary residual fibre that cannot reach a coatom is still
closed under unions in the fibre and contains its top. -/
private theorem low_fibre_v50 (R : Root F) {T : Finset α} (hT : T∈F)
    (ht : T.card=3) (O : Finset α) (hO : O ∈ (ordinaryResidual F).image (fun A=>A\T))
    (ho : (O∪T).card+1 < (activeGround F).card) :
    let J := (ordinaryResidual F).filter (fun A=>A\T=O)
    4 * J.card ≤ 3 * (∑ A∈J, (A∩T).card) := by
  let J := (ordinaryResidual F).filter (fun A=>A\T=O)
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
    rw [←he,exterior_union_v50] at ho'
    have hc := Finset.card_le_card (show A⊆A∪T from Finset.subset_union_left)
    exact Finset.mem_filter.mpr ⟨residual_of_small_v50 ha (by omega),he⟩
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

theorem triple_high_disjoint_v50 (R : Root F) {T : Finset α}
    (hT : T∈F) (ht : T.card=3) :
    let G := ordinaryResidual F
    4*G.card ≤ 3*(∑ x∈T, freq G x) +
      (G.filter (fun A => (activeGround F).card ≤ (A∪T).card+1)).card +
      3*(G.filter (fun A => (activeGround F).card ≤ (A∪T).card+1 ∧ Disjoint A T)).card := by
  classical
  let G := ordinaryResidual F
  let proj := fun A : Finset α => A\T

  let I := G.image proj
  have hproj : ∀ A ∈ G, proj A ∈ I := fun A ha => Finset.mem_image_of_mem _ ha
  have hf : ∀ O ∈ I, (∑ _A ∈ G.filter (fun A => proj A = O), (4 : ℕ)) ≤
      ∑ A ∈ G.filter (fun A => proj A = O), (3*(A∩T).card + (if (activeGround F).card ≤ (A∪T).card+1 then 1 else 0)
        + 3*(if (activeGround F).card ≤ (A∪T).card+1 ∧ Disjoint A T then 1 else 0)) := by
    intro O hO
    have hsame : ∀ A ∈ G.filter (fun A => proj A = O), A∪T=O∪T := by
      intro A hA
      have he : A\T=O := (Finset.mem_filter.mp hA).2
      rw [←he,exterior_union_v50]
    by_cases h : (activeGround F).card ≤ (O∪T).card+1
    · apply Finset.sum_le_sum
      intro A hA
      have hh : (activeGround F).card ≤ (A∪T).card+1 := by rw [hsame A hA]; exact h
      rw [if_pos hh]
      by_cases hd : Disjoint A T
      · rw [if_pos ⟨hh,hd⟩]; omega
      · have hpos : 0 < (A∩T).card := by
          by_contra! h0
          exact hd (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega)))
        omega
    · have hl := low_fibre_v50 R hT ht O hO (by omega)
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

theorem triple_high_v50 (R : Root F) {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    4*(ordinaryResidual F).card ≤ 3*(∑ x∈T, freq (ordinaryResidual F) x) +
      4*((ordinaryResidual F).filter (fun A => (activeGround F).card ≤ (A ∪ T).card+1)).card := by
  let G := ordinaryResidual F
  have h := triple_high_disjoint_v50 R hT ht
  have hs : G.filter (fun A => (activeGround F).card ≤ (A∪T).card+1 ∧ Disjoint A T) ⊆
      G.filter (fun A => (activeGround F).card ≤ (A∪T).card+1) := by
    intro A hA
    obtain ⟨hG,h1,_⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨hG,h1⟩
  have hi := Finset.card_le_card hs
  dsimp only [G] at hi h
  omega

theorem triple_seven_v50 (R : Root F) (hn : (activeGround F).card=11)
    {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    let G := ordinaryResidual F
    3*(G.filter (fun A => (activeGround F).card ≤ (A ∪ T).card+1)).card ≤
      (∑ A∈G, (A.card-5)) + (G.filter (fun A => A.card=7 ∧ Disjoint A T)).card := by
  let G := ordinaryResidual F
  have h : (∑ A∈G, 3*(if (activeGround F).card ≤ (A ∪ T).card+1 then 1 else 0)) ≤
      ∑ A∈G, ((A.card-5) + (if A.card=7 ∧ Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro A hA
    have hc := Finset.card_union_add_card_inter A T
    by_cases hhi : (activeGround F).card ≤ (A ∪ T).card+1
    · rw [if_pos hhi]
      by_cases h7 : A.card=7
      · have hd : Disjoint A T := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp (by omega))
        rw [if_pos ⟨h7,hd⟩]
        omega
      · omega
    · rw [if_neg hhi]; omega
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,
      Nat.cast_id,Nat.cast_id] at h
  exact h

#print axioms triple_high_disjoint_v50
#print axioms triple_high_v50
#print axioms triple_seven_v50
end Frankl78
