import Frankl78.OrdScalarV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 5000000

theorem root_twelve_ordinary_69_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hs : R.k≤R.h+4) (hk : 33≤R.k) (hk' : R.k≤34) : False := by
    have hspan := hs
    clear hs
    let U := activeGround F
    let B := ordinaryCrown U
    let G := (F.erase ∅) \ B
    let C := crownTriplesV22 G
    let L := max 11 (C.card+3)
    have h10 : 10 ≤ U.card := by unfold U; omega
    have hg : ordinaryResidual F ⊆ F := Finset.sdiff_subset
    have hs : C ⊆ crownTriplesV22 F := by
      intro T ht
      obtain ⟨hm,h3⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h3⟩

    have hl : C.card+3 ≤ L := le_max_right _ _
    have hp : (U.card-8)*8 ≤ L*(U.card-9) := by
      have h12 : U.card=12 := hn
      unfold L
      rw [h12]
      norm_num
      omega
    have hh := charge_sum_v50 R hs hg (n:=U.card) rfl h10 hl hp
      (fun _ ht=>charge_row_v50 R hspan (Finset.mem_filter.mp (hs ht)).1 (Finset.mem_filter.mp (hs ht)).2)
    have hdiff : (∑ A∈ordinaryResidual F,(A.card-5)) + (G.filter (fun A=>5≤A.card)).card =
        ∑ A∈G,(A.card-4) := by
      have heg : G=(ordinaryResidual F).erase ∅ := by
        ext A; simp [G,B,U,ordinaryResidual,and_assoc,and_comm,and_left_comm]
      have he : (∑ A∈ordinaryResidual F,(A.card-5)) = ∑ A∈G,(A.card-5) := by
        rw [heg]
        by_cases h0 : (∅ : Finset α)∈ordinaryResidual F
        · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
        · rw [Finset.erase_eq_of_not_mem h0]
      rw [he]
      have ht : (∑ A∈G, ((A.card-5) + (if 5≤A.card then 1 else 0))) =
          ∑ A∈G,(A.card-4) := by
        apply Finset.sum_congr rfl
        intro A _
        split <;> omega
      rwa [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at ht
    obtain ⟨hb,h9,hc,hr⟩ := ordinary_cut_large_v49 R h10 hspan
    let W := G.filter (fun T => T.card=4)
    have hw : ∀ T∈W,T∈F ∧ T.card=4 := by
      intro T hT
      obtain ⟨hm,h4⟩ := Finset.mem_filter.mp hT
      exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h4⟩
    have hu := ord_quad_bound_v51 R hspan h10 hw 7 35 (ord_weight_12_v51 hw hn)
    dsimp only [U,W,G,B] at hu
    rw [hn] at hu
    norm_num at hu
    obtain ⟨hs',he,hle,ht⟩ := cut_triple_v49 R _ hb
    have hz : (∑ A∈B,highFeeV49 A)=0 := by
      apply Finset.sum_eq_zero
      intro A ha
      have := h9 A ha
      unfold highFeeV49
      split <;> omega
    rw [hz,add_zero] at ht
    obtain ⟨hq,hq'⟩ := root_quad_cut_v49 R _ hb h9
    have hI : crownRankSum F ≤ U.card*R.k := by
      rw [crown_incidence_identity (U:=U) (fun _ ht=>crown_member_ground ht)]
      simpa using (Finset.sum_le_sum (s:=U) (fun x _=>root_cap R x))
    rw [show (∑ A∈ordinaryResidual F,(A.card-5)) =
        (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card by omega] at hh hu

    dsimp only [C,G,B,U,L] at hh hI
    rw [hn] at hh hc hr hI
    norm_num at hh hr
    exact twelve_arith_69_v51 R.k _ _ _ _ hk hk' (by omega) (by omega) hle ht hq hh hu

theorem root_thirteen_67_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hs : R.k≤R.h+4) (hk : R.k=33) : False := by
    have hspan := hs
    clear hs
    let U := activeGround F
    let B := ordinaryCrown U
    let G := (F.erase ∅) \ B
    let C := crownTriplesV22 G
    let L := max 10 (C.card+3)
    have h10 : 10 ≤ U.card := by unfold U; omega
    have hg : ordinaryResidual F ⊆ F := Finset.sdiff_subset
    have hs : C ⊆ crownTriplesV22 F := by
      intro T ht
      obtain ⟨hm,h3⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h3⟩

    have hl : C.card+3 ≤ L := le_max_right _ _
    have hp : (U.card-8)*8 ≤ L*(U.card-9) := by
      have h12 : U.card=13 := hn
      unfold L
      rw [h12]
      norm_num
      omega
    let W := G.filter (fun T => T.card=4)
    have hw : ∀ T∈W,T∈F ∧ T.card=4 := by
      intro T hT
      obtain ⟨hm,h4⟩ := Finset.mem_filter.mp hT
      exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h4⟩
    have hu := ord_quad_bound_v51 R hspan h10 hw 3 29 (ord_weight_13_v51 hw hn)
    have hv := fun h : W.card≤6 => ord_quad_bound_v51 R hspan h10 hw 0 16 (ord_weight_few_v51 hw hn h)
    dsimp only [U,W,G,B] at hu hv
    rw [hn,hk] at hu hv
    norm_num at hu hv
    have hh := charge_sum_v50 R hs hg (n:=U.card) rfl h10 hl hp
      (fun _ ht=>charge_row_v50 R hspan (Finset.mem_filter.mp (hs ht)).1 (Finset.mem_filter.mp (hs ht)).2)
    have hdiff : (∑ A∈ordinaryResidual F,(A.card-5)) + (G.filter (fun A=>5≤A.card)).card =
        ∑ A∈G,(A.card-4) := by
      have heg : G=(ordinaryResidual F).erase ∅ := by
        ext A; simp [G,B,U,ordinaryResidual,and_assoc,and_comm,and_left_comm]
      have he : (∑ A∈ordinaryResidual F,(A.card-5)) = ∑ A∈G,(A.card-5) := by
        rw [heg]
        by_cases h0 : (∅ : Finset α)∈ordinaryResidual F
        · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
        · rw [Finset.erase_eq_of_not_mem h0]
      rw [he]
      have ht : (∑ A∈G, ((A.card-5) + (if 5≤A.card then 1 else 0))) =
          ∑ A∈G,(A.card-4) := by
        apply Finset.sum_congr rfl
        intro A _
        split <;> omega
      rwa [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at ht
    obtain ⟨hb,h9,hc,hr⟩ := ordinary_cut_large_v49 R h10 hspan
    obtain ⟨hs',he,hle,_⟩ := cut_triple_v49 R _ hb
    have hI : crownRankSum F ≤ U.card*R.k := by
      rw [crown_incidence_identity (U:=U) (fun _ ht=>crown_member_ground ht)]
      simpa using (Finset.sum_le_sum (s:=U) (fun x _=>root_cap R x))
    have hDE : (∑ A∈ordinaryResidual F,(A.card-5)) =
        (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card := by omega
    rw [hDE] at hh hu hv

    dsimp only [C,G,B,U,L,W] at hh hI hu
    rw [hn] at hh hc hr hI
    norm_num at hh hr
    rw [hk] at hh
    obtain ⟨h0,h1,h2⟩ := thirteen_arith_67_v51 _ _ _ _ (by omega) (by omega) hle hh hu hv
    have hsize := R.size
    have hG : G.card+B.card = (F.erase ∅).card := Finset.card_sdiff_add_card_eq_card hb
    rw [Finset.card_erase_of_mem R.emptyMember] at hG
    dsimp only [G,B,U] at hG hDE
    exact no_flat_five_v51 R (by omega) (by omega) h0 h1 (by omega)

#print axioms root_twelve_ordinary_69_v51
#print axioms root_thirteen_67_v51
end Frankl78
