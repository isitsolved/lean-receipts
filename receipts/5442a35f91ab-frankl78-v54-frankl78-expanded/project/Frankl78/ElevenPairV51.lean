import Frankl78.QuadWeightV51
import Frankl78.MainV50

/-! On eleven points a union of size nine in the actual crown omits a matching
edge. The omitted edge and the intersection with the fixed row determine the
other set. This simultaneously counts the exceptional triples and quads. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 1500000

theorem eleven_pair_count_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hspan : R.k ≤ R.h+8) {C : Family α} {r : ℕ}
    (hs : ∀ T∈C,T∈F ∧ T.card=r) (A : Finset α) (hA : A∈F) :
    (C.filter (fun T=>A∪T∈actualCrownV23 F ∧ (A∪T).card=9)).card ≤
      min (crownPairsActualV24 F).card ((11-A.card)/2) * A.card.choose (A.card+r-9) := by
  let U := activeGround F
  let D := U \ A
  let K := (crownPairsActualV24 F).filter (fun B => B ⊆ D)
  have hd : D.card+A.card=11 :=
    (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
  have hk : K.card ≤ min (crownPairsActualV24 F).card ((11-A.card)/2) := by
    have h := crown_matching_inside_v22 (D:=D) (root_crown_pairs_actual_v24 R hspan) (le_refl _)
    rw [show 11-A.card=D.card by omega]
    exact le_min (Finset.card_filter_le _ _) (h.trans (min_le_right _ _))
  apply le_trans _ (Nat.mul_le_mul_right _ hk)
  rw [←Finset.card_powersetCard,←Finset.card_product]
  let g : Finset α → Finset α × Finset α := fun T => (U \ (A∪T),T∩A)
  apply Finset.card_le_card_of_injOn g
  · intro T ht
    obtain ⟨htC,hmem,h9⟩ := Finset.mem_filter.mp ht
    have hr := (hs T htC).2
    apply Finset.mem_product.mpr
    constructor
    · change U \ (A ∪ T) ∈ K
      rcases Finset.mem_insert.mp hmem with eq|hi
      · rw [eq] at h9
        omega
      obtain ⟨v,hv,hvAT⟩ := Finset.mem_image.mp hi
      let B := missingV23 F v
      have hb : B ⊆ U := missing_subset_ground_v23 hv
      have hEq : U \ B = A ∪ T := hvAT
      have hh := Finset.card_sdiff_add_card_eq_card hb
      rw [hEq, show U.card=11 from hn] at hh
      have h2 : B.card=2 := by omega
      have he : U \ (A∪T) = B := by
        rw [←hEq]
        ext x
        have : x∈B → x∈U := fun h => hb h
        simp only [Finset.mem_sdiff]
        tauto
      have hBD : B ⊆ D := by
        rw [←he]
        exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
      rw [he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨v,Finset.mem_filter.mpr ⟨hv,h2⟩,rfl⟩,hBD⟩
    · change T∩A∈A.powersetCard (A.card+r-9)
      have hu := Finset.card_union_add_card_inter A T
      refine Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,?_⟩
      rw [Finset.inter_comm]
      omega
  · intro X hx Y hy he
    have h1 : U \ (A∪X) = U \ (A∪Y) := congrArg Prod.fst he
    have h2 : X∩A=Y∩A := congrArg Prod.snd he
    ext x
    have hxu : x∈X → x∈U := fun h=>crown_member_ground (hs X (Finset.mem_filter.mp hx).1).1 h
    have hyu : x∈Y → x∈U := fun h=>crown_member_ground (hs Y (Finset.mem_filter.mp hy).1).1 h
    have hh1 := Finset.ext_iff.mp h1 x
    have hh2 := Finset.ext_iff.mp h2 x
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter] at hh1 hh2
    tauto

#print axioms eleven_pair_count_v51
end Frankl78
