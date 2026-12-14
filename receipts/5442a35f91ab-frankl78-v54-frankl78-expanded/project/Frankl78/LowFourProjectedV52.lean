import Frankl78.LowFourSumV52

namespace Frankl78.Low52
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3500000

theorem proj_C (R : Root F) {C : Finset α} (hc : C⊆rootCommon F R.z)
    (T : Finset α) : (T \ rootVarying F R.z) ∩ C = T∩C := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_sdiff]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,fun hv=>(Finset.mem_sdiff.mp hv).2 (hc h.2)⟩,h.2⟩⟩

theorem broad_many (R : Root F) {C : Finset α} (hc : C⊆rootCommon F R.z) (h4 : C.card=4)
    (hs : C⊆Low51.singles (lower F R.z) C) :
    12 ≤ (broad C R.z (F.image (fun A=>A \ rootVarying F R.z))).card := by
  let V := rootVarying F R.z
  let I := F.image (fun T=>T \ V)
  let D := C.powerset \ C.powersetCard 1
  have hd : D.card=12 := by
    have hi : C.powersetCard 1 ⊆ C.powerset :=
      fun _ h=>Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
    have he := Finset.card_sdiff_add_card_eq_card hi
    rw [Finset.card_powersetCard,Finset.card_powerset,h4,Nat.choose_one_right] at he
    unfold D
    omega
  have hi : D⊆occupied (broad C R.z I) C := by
    intro U hU
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hU
    have hsub := Finset.mem_powerset.mp hu
    have h0 : ∅∈lower F R.z := Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩
    obtain ⟨T,hT,he⟩ := Finset.mem_image.mp
      (Low51.occ_pure (lower_UC R.minimal.1.1 R.z) h0 (Finset.Subset.trans hsub hs))
    have heq : (T\V)∩C=U := (proj_C R hc T).trans he
    obtain ⟨hf,hz⟩ := Finset.mem_filter.mp hT
    refine Finset.mem_image.mpr ⟨T\V,Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨T,hf,rfl⟩,fun h=>hz (Finset.mem_sdiff.mp h).1,?_⟩,heq⟩
    rw [heq]
    exact fun h=>hn (Finset.mem_powersetCard.mpr ⟨hsub,h⟩)
  exact hd.ge.trans ((Finset.card_le_card hi).trans Finset.card_image_le)

theorem four_conflict (R : Root F) (hk : R.k=38) (hh : R.h=13) (hj : R.j=6) (hd : R.d=4)
    (hz : 3≤(block F (rootVarying F R.z)).card) {C : Finset α}
    (hc : C⊆rootCommon F R.z) (h4 : C.card=4) (hs : C⊆Low51.singles (lower F R.z) C)
    {Y : Family α} (hy : Y⊆lower F R.z) (hyc : 38≤Y.card)
    (hys : ∀ T∈Y,(T∩C).card=1)
    (hbudget : ∀ x∈rootCommon F R.z,freq Y x≤15) : False := by
  let V := rootVarying F R.z
  let J := rootCommon F R.z
  let A := lower F R.z
  let X := A \ Y
  let I := F.image (fun T=>T\V)
  change J.card=6 at hj
  change C⊆J at hc
  obtain ⟨y,hyJ,hyC⟩ := pickOutsideV13 (S:=J) (P:=C) (by omega)
  have hyV : y∉V := fun h=>(Finset.mem_sdiff.mp h).2 hyJ
  have hzV : R.z∉V := fun h=>(Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hD : ((J\C).erase y).card=1 := by
    have hsd := Finset.card_sdiff_add_card_eq_card hc
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hyJ,hyC⟩)]
    omega
  have ho : ∀ O∈I, R.z∉O → (O∩C).card=1 → y∉O → O.card≤2 := by
    intro O hO hzO h1 hyO
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hO
    have hsub : T\V ⊆ ((T\V)∩C) ∪ (J\C).erase y := by
      intro i hi
      by_cases hic : i∈C
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi,hic⟩)
      have hij : i∈J := by
        by_contra h
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
          ⟨fun e=>hzO (e ▸ hi),crown_member_ground hT (Finset.mem_sdiff.mp hi).1⟩,h⟩)
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr
        ⟨fun e=>hyO (e ▸ hi),Finset.mem_sdiff.mpr ⟨hij,hic⟩⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hsum := four_upper R hd hz C R.z y ho
  have hm := broad_many R hc h4 hs
  have hpoint : ∀ T∈F, credit C R.z y (T\V) ≤
      (if T∈column F R.z then 1 else 0) + 3*(if T∈X then 1 else 0) +
      (if T∈column Y y then 1 else 0) := by
    intro T ht
    unfold credit
    by_cases hzt : R.z∈T
    · have hmem : T∈column F R.z := Finset.mem_filter.mpr ⟨ht,hzt⟩
      rw [if_pos (Finset.mem_sdiff.mpr ⟨hzt,hzV⟩),if_pos hmem]
      omega
    rw [if_neg (show R.z∉T\V from fun h=>hzt (Finset.mem_sdiff.mp h).1)]
    by_cases hty : T∈Y
    · have he : (T\V)∩C=T∩C := proj_C R hc T
      rw [he,hys T hty,if_pos rfl]
      by_cases hym : y∈T\V
      · rw [if_pos hym,if_pos (show T∈column Y y from
          Finset.mem_filter.mpr ⟨hty,(Finset.mem_sdiff.mp hym).1⟩)]
        omega
      rw [if_neg hym]
      omega
    have htx : T∈X := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ht,hzt⟩,hty⟩
    rw [if_pos htx]
    split_ifs <;> omega
  have htot := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_boole,Finset.sum_boole,Finset.sum_boole,Nat.cast_id,Nat.cast_id,Nat.cast_id] at htot
  have hbound : ∀ G : Family α,(F.filter (fun T=>T∈G)).card ≤ G.card :=
    fun _=>Finset.card_le_card (fun _ h=>(Finset.mem_filter.mp h).2)
  have hx := hbound X
  have hy' := (hbound (column Y y)).trans (hbudget _ hyJ)
  have hf := hbound (column F R.z)
  have hz' : (column F R.z).card=13 := (upper_card F R.z).symm.trans hh
  have hxa : X.card+Y.card=A.card := Finset.card_sdiff_add_card_eq_card hy
  have ha : A.card+R.h=2*R.k+1 := root_lower_card R
  have hsize := R.size
  change 12≤(broad C R.z I).card at hm
  change 6*F.card+9*(broad C R.z I).card≤12*R.k+(∑ T∈F,credit C R.z y (T\V)) at hsum
  omega
end Frankl78.Low52
