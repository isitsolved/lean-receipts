import Frankl78.Boundary57V49

/-! A four-point fibre containing its top has mean size at least 8/5.
In the ordinary residual, the only fibres that can lose their top have
union with the chosen four-set of size at least n−1. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 1800000


theorem quad_fibre_v50 {D : Finset α} (hd : D.card=4)
    (hu : UC F) (hsub : ∀ X∈F, X⊆D) (htop : D∈F) :
    8*F.card ≤ 5*crownRankSum F := by
  let S := F.filter (fun X => X.card = 1)
  let P := F.filter (fun X => X.card = 2)
  let L := D.filter (fun x => ({x}:Finset α) ∈ F)
  have h4 : L.card ≤ 4 := (Finset.card_filter_le _ _).trans hd.le
  have hs : S.card ≤ L.card := by
    have hsub' : S ⊆ L.image (fun x => ({x}:Finset α)) := by
      intro A ha
      obtain ⟨hf,h1⟩ := Finset.mem_filter.mp ha
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h1
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨hsub _ hf (Finset.mem_singleton_self _),hf⟩,rfl⟩
    exact (Finset.card_le_card hsub').trans Finset.card_image_le
  have hp : L.card.choose 2 ≤ P.card := by
    rw [←Finset.card_powersetCard]
    apply Finset.card_le_card
    intro A hA
    obtain ⟨ha,h2⟩ := Finset.mem_powersetCard.mp hA
    refine Finset.mem_filter.mpr ⟨?_,h2⟩
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h2
    have hx := (Finset.mem_filter.mp (ha (Finset.mem_insert_self x {y}))).2
    have hy := (Finset.mem_filter.mp (ha (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self y)))).2
    simpa using hu {x} hx {y} hy
  have hbal : 3*S.card ≤ 4 + 2*P.card := by
    have hc : ∀ l : ℕ, l ≤ 4 → 3*l ≤ 4+2*l.choose 2 := by
      intro l hl
      interval_cases l <;> decide
    have := hc _ h4
    omega
  have hsum : (∑ X ∈ F, ((8 : ℕ) + (if X.card = 2 then 2 else 0) +
      (if D = X then 12 else 0))) ≤
      ∑ X ∈ F, (5*X.card + 3*(if X.card = 1 then 1 else 0) +
      (if (∅ : Finset α) = X then 8 else 0)) := by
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
  unfold S at hbal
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
private theorem low_quad_fibre_v50 (R : Root F) {T : Finset α} (hT : T∈F)
    (ht : T.card=4) (O : Finset α) (hO : O ∈ (ordinaryResidual F).image (fun A=>A\T))
    (ho : (O∪T).card+1 < (activeGround F).card) :
    let J := (ordinaryResidual F).filter (fun A=>A\T=O)
    8 * J.card ≤ 5 * (∑ A∈J, (A∩T).card) := by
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
  have h := quad_fibre_v50 ht hu hs top
  unfold crownRankSum K at h
  rw [Finset.card_image_of_injOn hi, Finset.sum_image hi] at h
  exact h


/-- The fibre over the empty exterior contributes an additional four
units, since the original family has no singleton or pair. -/
private theorem quad_zero_v50 (R : Root F) (hn : 6≤(activeGround F).card)
    {T : Finset α} (hT : T∈F) (ht : T.card=4) :
    let J := (ordinaryResidual F).filter (fun A=>A\T=∅)
    (∑ A∈J, (8+(if (∅ : Finset α)=A then 4 else 0))) ≤
      ∑ A∈J, 5*(A∩T).card := by
  let J := (ordinaryResidual F).filter (fun A=>A\T=∅)
  have htop : T∈J := Finset.mem_filter.mpr ⟨residual_of_small_v50 hT (by omega),by simp⟩
  have h : (∑ A∈J, (8+(if (∅ : Finset α)=A then 4 else 0)+(if T=A then 12 else 0))) ≤
      ∑ A∈J, (5*(A∩T).card + (if (∅ : Finset α)=A then 12 else 0)) := by
    apply Finset.sum_le_sum
    intro A hA
    obtain ⟨hf,he⟩ := Finset.mem_filter.mp hA
    have hs : A⊆T := Finset.sdiff_eq_empty_iff_subset.mp he
    rw [Finset.inter_eq_left.mpr hs]
    by_cases hem : (∅ : Finset α) = A
    · have hne : T≠A := by intro he; rw [he,←hem,Finset.card_empty] at ht; omega
      rw [if_pos hem,if_pos hem,if_neg hne]
      omega
    have h3 := root_nonempty_rank_three R (Finset.mem_sdiff.mp hf).1 (Ne.symm hem)
    rw [if_neg hem,if_neg hem]
    by_cases hT' : T=A
    · rw [if_pos hT',←hT',ht]
    · rw [if_neg hT']; omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib (f:=fun A=>5*(A∩T).card),
    Finset.sum_ite_eq,Finset.sum_ite_eq,if_pos htop] at h
  change (∑ A∈J, (8+(if (∅ : Finset α)=A then 4 else 0))) ≤ ∑ A∈J, 5*(A∩T).card
  split at h <;> omega

theorem quad_high_exact_v50 (R : Root F) (hn : 6≤(activeGround F).card) {T : Finset α}
    (hT : T∈F) (ht : T.card=4) :
    let G := ordinaryResidual F
    8*G.card + 4 ≤ 5*(∑ x∈T, freq G x) +
      3*(G.filter (fun A => (activeGround F).card ≤ (A∪T).card+1 ∧ (A∩T).card≤1)).card +
      5*(G.filter (fun A => (activeGround F).card ≤ (A∪T).card+1 ∧ Disjoint A T)).card := by
  classical
  let G := ordinaryResidual F
  let proj := fun A : Finset α => A\T

  let I := G.image proj
  have hproj : ∀ A ∈ G, proj A ∈ I := fun A ha => Finset.mem_image_of_mem _ ha
  have hf : ∀ O ∈ I, (∑ A ∈ G.filter (fun A => proj A = O), (8+(if (∅ : Finset α)=A then 4 else 0 : ℕ))) ≤
      ∑ A ∈ G.filter (fun A => proj A = O), (5*(A∩T).card + 3*(if (activeGround F).card ≤ (A∪T).card+1 ∧ (A∩T).card≤1 then 1 else 0)
        + 5*(if (activeGround F).card ≤ (A∪T).card+1 ∧ Disjoint A T then 1 else 0)) := by
    intro O hO
    have hsame : ∀ A ∈ G.filter (fun A => proj A = O), A∪T=O∪T := by
      intro A hA
      have he : A\T=O := (Finset.mem_filter.mp hA).2
      rw [←he,exterior_union_v50]
    by_cases h : (activeGround F).card ≤ (O∪T).card+1
    · apply Finset.sum_le_sum
      intro A hA
      have hh : (activeGround F).card ≤ (A∪T).card+1 := by rw [hsame A hA]; exact h

      have hem : (∅ : Finset α)≠A := by
        intro he
        rw [←he,Finset.empty_union] at hh
        omega
      rw [if_neg hem]
      by_cases h0 : (A∩T).card=0
      · have hd := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
        rw [if_pos ⟨hh,by omega⟩,if_pos ⟨hh,hd⟩];omega
      by_cases h1 : (A∩T).card=1
      · rw [if_pos ⟨hh,h1.le⟩];omega
      omega
    · by_cases he : O=∅
      · subst O
        exact (quad_zero_v50 R hn hT ht).trans (Finset.sum_le_sum (fun A _ => by omega))
      have hl := low_quad_fibre_v50 R hT ht O hO (by omega)
      let J := G.filter (fun A => proj A = O)
      have hsum : (∑ A∈J,(8+(if (∅ : Finset α)=A then 4 else 0 : ℕ)))=8*J.card := by
        have hem : (∅ : Finset α)∉J := by
          intro h0
          have heq : (∅ : Finset α)\T=O := (Finset.mem_filter.mp h0).2
          exact he (by simpa using heq.symm)
        simp [Finset.sum_add_distrib,hem,Nat.mul_comm]
      change 8*J.card ≤ 5*(∑ A∈J, (A∩T).card) at hl
      rw [Finset.mul_sum] at hl
      exact hsum.le.trans (hl.trans (Finset.sum_le_sum (fun A _ => by omega)))
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_fiberwise_of_maps_to hproj,Finset.sum_fiberwise_of_maps_to hproj] at hall
  have hem : (∅ : Finset α)∈G := residual_of_small_v50 R.emptyMember (by simp; omega)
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

  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,he,
    Finset.sum_ite_eq,if_pos hem,Finset.sum_const,nsmul_eq_mul] at hall
  rw [Nat.mul_comm] at hall
  exact hall

theorem quad_high_disjoint_v50 (R : Root F) (hn : 6≤(activeGround F).card) {T : Finset α}
    (hT : T∈F) (ht : T.card=4) :
    let G := ordinaryResidual F
    8*G.card + 4 ≤ 5*(∑ x∈T, freq G x) +
      3*(G.filter (fun A => (activeGround F).card ≤ (A∪T).card+1)).card +
      5*(G.filter (fun A => (activeGround F).card ≤ (A∪T).card+1 ∧ Disjoint A T)).card := by

  have h := quad_high_exact_v50 R hn hT ht
  have hs : (ordinaryResidual F).filter (fun A => (activeGround F).card ≤ (A∪T).card+1 ∧ (A∩T).card≤1) ⊆
      (ordinaryResidual F).filter (fun A => (activeGround F).card ≤ (A∪T).card+1) := by
    intro A hA
    obtain ⟨hG,h1,_⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨hG,h1⟩
  have hi := Finset.card_le_card hs
  dsimp only at h ⊢
  omega

#print axioms quad_high_disjoint_v50
end Frankl78
