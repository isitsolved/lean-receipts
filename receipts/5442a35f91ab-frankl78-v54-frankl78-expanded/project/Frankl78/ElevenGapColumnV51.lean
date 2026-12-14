import Frankl78.WeightedFibreV51
import Frankl78.MainV50

/-! A six-set can leave the eleven-point residual with a triple only by
omitting a pair joined by a proper implication. The target of such a pair
cannot be a minimum-frequency element of the five-point complement.
The proof imposes no outdegree bound on the other sources. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2100000

theorem gap_six_exits_v51 (R : Root F) (hn : (activeGround F).card=11) (hj : R.j=1)
    (h9 : ∀ A∈actualCrownV23 F,9≤A.card) {C : Family α} (hs : C⊆crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) (ha : A.card=6) :
    (∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) ≤
      (if (crownSourcesV25 F).card≤1 then 4 else 16) := by
  classical
  let U := activeGround F
  let D := U \ A
  let V := D.filter (fun v=>∃ x∈D,ProperImpliesV23 F x v)
  let H := C.filter (fun T=>A∪T∈actualCrownV23 F)
  have hd : D.card=5 := by
    have hh : D.card + A.card=11 :=
      (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
    omega
  have hdu : D⊆U := Finset.sdiff_subset
  have hV : V.card≤4 := by
    obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image D (freq F)
      (Finset.card_pos.mp (by omega))
    have hnot : y∉V := by
      intro h
      obtain ⟨x,hx,hi⟩ := (Finset.mem_filter.mp h).2
      have := root_imp_gap_v23 R (mem_activeGround.mp (hdu hx)) hi
      have := hmin x hx
      omega
    have hlt : V.card < D.card :=
      Finset.card_lt_card ⟨Finset.filter_subset _ _,fun h=>hnot (h hy)⟩
    omega
  have hV1 : (crownSourcesV25 F).card≤1 → V.card≤1 := by
    intro h1
    have hz := (root_source_marked_v25 R).mpr (by omega)
    have hsub : V⊆impSuccV23 F R.z := by
      intro v hv
      obtain ⟨hv,x,hx,hi⟩ := Finset.mem_filter.mp hv
      have he : v∈impSuccV23 F x := mem_impSucc_v23.mpr ⟨hdu hv,hi⟩
      have hsx := mem_crown_source_v25.mpr ⟨hdu hx,⟨v,he⟩⟩
      have heq : x=R.z := Finset.card_le_one.mp h1 _ hsx _ hz
      exact heq ▸ he
    have hh := Finset.card_le_card hsub
    rw [source_common_eq_v23 R.zActive] at hh
    exact hh.trans hj.le
  have hsub : H⊆V.image (fun v=>absenceV23 F v \ A) := by
    intro T ht
    obtain ⟨htC,hmem⟩ := Finset.mem_filter.mp ht
    have ht3 := (Finset.mem_filter.mp (hs htC)).2
    have hu := Finset.card_union_add_card_inter A T
    have hsize := h9 _ hmem
    have hem : A∩T=∅ := Finset.card_eq_zero.mp (by omega)
    rcases Finset.mem_insert.mp hmem with eq|hi
    · rw [eq] at hu
      omega
    obtain ⟨v,hv,heq⟩ := Finset.mem_image.mp hi
    let B := missingV23 F v
    have hb : B⊆U := missing_subset_ground_v23 hv
    have hEq : U \ B=A∪T := heq
    have hh := Finset.card_sdiff_add_card_eq_card hb
    rw [hEq,show U.card=11 from hn] at hh
    have h2 : B.card=2 := by omega
    have hBD : B⊆D := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hb hx,fun hxa=>?_⟩
      have h : x∈U \ B := hEq.symm ▸ Finset.mem_union_left T hxa
      exact (Finset.mem_sdiff.mp h).2 hx
    have hvD : v∈D := hBD (Finset.mem_insert_self _ _)
    have hpos : 0<(impPredV23 F v).card := by
      have h : B.card≤(impPredV23 F v).card+1 := Finset.card_insert_le _ _
      omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
    have hvV : v∈V := Finset.mem_filter.mpr
      ⟨hvD,x,hBD (Finset.mem_insert_of_mem hx),(mem_impPred_v23.mp hx).2⟩
    refine Finset.mem_image.mpr ⟨v,hvV,?_⟩
    rw [heq]
    ext x
    have : x∈T → x∉A := fun h h' => (Finset.disjoint_left.mp
      (Finset.disjoint_iff_inter_eq_empty.mpr hem)) h' h
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  have hH : H.card≤V.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h : (∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) ≤
      ∑ T∈C, (if A∪T∈actualCrownV23 F then 4 else 0 : ℕ) := by
    apply Finset.sum_le_sum
    intro T _
    unfold cutChargeV51
    split_ifs <;> omega
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  change _ ≤ H.card*4 at h
  split <;> omega

#print axioms gap_six_exits_v51

theorem gap_charge_column_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hj : R.j=1) (h9 : ∀ A∈actualCrownV23 F,9≤A.card) {C : Family α} (hs : C ⊆ crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) :
    2*(∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) ≤ max (if (crownSourcesV25 F).card≤1 then 8 else 32) (C.card+6)*(A.card-5) := by
  by_cases hsmall : A.card≤5
  · have he : (∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) = 0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_le A T
      have hnot : A ∪ T ∉ actualCrownV23 F := by
        intro h
        have := h9 _ h
        omega
      unfold cutChargeV51
      rw [if_neg hnot]
    rw [he,mul_zero]
    exact Nat.zero_le _
  by_cases ha : A.card=6
  · have := gap_six_exits_v51 R hn hj h9 hs A hA ha
    rw [ha,show (6:ℕ)-5=1 from rfl,mul_one]
    split_ifs at * <;> omega
  have h2 := (disjoint_triple_count_v50 R hs A hA (by omega)).1
  have h : (∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) ≤ ∑ T∈C, (1 + 3*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold cutChargeV51
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  rw [Nat.mul_comm (max (if (crownSourcesV25 F).card≤1 then 8 else 32) (C.card+6))]
  exact Nat.mul_le_mul (by omega) (by omega)

#print axioms gap_charge_column_v51
end Frankl78
