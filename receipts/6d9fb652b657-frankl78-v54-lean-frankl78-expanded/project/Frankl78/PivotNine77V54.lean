import Frankl78.PivotNineCapV54
import Frankl78.NineBalance77V54
import Frankl78.NineBalance75V53
import Frankl78.NineCap77V54
import Frankl78.NineTwo77V54
namespace Frankl78.Pivot52
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 7000000
theorem root_no_nine_77_v54 (R : Pivot52 F) (hk : R.base.k=38) (hd : R.d=9)
    (hj : 2≤R.j) (h29 : R.h=29) : False := by
  have hh : 26≤R.h ∧ R.h≤29 := by omega
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have ht2 := root_slack_two R t hj hs
  have ht4 : 4≤R.j → 4≤t := fun h => root_slack_four_v16 R t h hs
  have hg5 := root_g_ge_five R
  have hj3 : R.j≤4 := by omega
  let J := rootCommon F R.z
  let V := rootVarying F R.z
  let A := lower F R.z
  let G := fullTrace A J
  let Z := A.filter (fun B => ¬(B∩J).Nonempty)
  let Y := A \ Z
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.base.minimal.1.1 R.base.emptyMember R.z J
  let S := selected J Q
  let P := properUnselected A J Q
  have hu : UC A := lower_UC R.base.minimal.1.1 R.z
  have hc : ∀ q∈J, q≠R.z ∧ ∀ T∈upper F R.z, q∈T := by
    intro q hq
    exact ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
  have hbudget : ∀ q∈J, freq P q≤t := by
    intro q hq
    have h := actual_common_trace_budget R.base.minimal.1 R.base.supportMinimal R.zActive R.base.k R.base.size J hc Q hQ hq
    change R.h+R.j+R.g+freq P q≤R.base.k+1 at h
    omega
  have hp : P.card ≤ J.card*t := source_unselected_count_v23 hbudget
  have hp' : 2*P.card ≤ R.j*t+3*t := singleton_count_v50 hu hQ (by omega) hbudget
  have hcJ : J.card=R.j := rfl
  rw [hcJ] at hp
  have hG : G.card=R.g := rfl
  have hV : V.card = 9 := hd
  have hS : S.card = R.j := by
    have hi := common_threshold_injective R.base.minimal.1 R.base.supportMinimal R.zActive J hc Q hQ
    exact (Finset.card_image_iff.mpr (fun i hI q hq => hi i hI q hq)).trans rfl
  have hA : A.card+R.h=77 := by
    have h := root_lower_card R
    change A.card+R.h=2*R.base.k+1 at h
    omega
  have hYA : ∀ B∈Y, B∈A ∧ (B∩J).Nonempty := by
    intro B hb
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hb
    exact ⟨ha,Classical.byContradiction fun h=>hn (Finset.mem_filter.mpr ⟨ha,h⟩)⟩
  have hZA : Z ⊆ A := Finset.filter_subset _ _
  have hZY : Y.card + Z.card = A.card := Finset.card_sdiff_add_card_eq_card hZA
  let l := max R.g (t+1)
  have hbase : 38+t≤Z.card+P.card := by
    have hs : Y ⊆ G ∪ S ∪ P := by
      intro B hb
      obtain ⟨ha,hn⟩ := hYA B hb
      by_cases h : J⊆B
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,h⟩))
      by_cases h' : B∈S
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,hn,h,h'⟩)
    have h := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have := Finset.card_union_le G S
    omega
  have hl : l≤9 := by unfold l;omega
  have hZlo' : 28≤Z.card ∧ R.h<Z.card ∧ 2*R.h+2*R.g≤Z.card+34 := by
    interval_cases R.j <;> omega
  have hZlo := hZlo'.1
  have hgZ : 4*l≤Z.card := by
    unfold l
    interval_cases R.j <;> omega
  have htg : R.g+t+R.h≤37 := by omega
  clear hp hp' hbase ht4 hs hj3
  have hsub : Z ⊆ F := fun _ hb => (Finset.mem_filter.mp (hZA hb)).1
  have h0 : ∅∈Z := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨R.base.emptyMember,by simp⟩,by simp⟩
  have hZV : ∀ B∈Z, B⊆V := by
    intro B hb x hx
    have hz := (Finset.mem_filter.mp (hZA hb)).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨fun e=>hz (e ▸ hx),crown_member_ground (hsub hb) hx⟩,
      fun hj=>(Finset.mem_filter.mp hb).2 ⟨x,Finset.mem_inter.mpr ⟨hx,hj⟩⟩⟩
  have hZU : UC Z := by
    intro B hb C hc'
    refine Finset.mem_filter.mpr ⟨hu _ (hZA hb) _ (hZA hc'),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨hX,hj⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp hX with h|h
    · exact (Finset.mem_filter.mp hb).2 ⟨x,Finset.mem_inter.mpr ⟨h,hj⟩⟩
    · exact (Finset.mem_filter.mp hc').2 ⟨x,Finset.mem_inter.mpr ⟨h,hj⟩⟩
  have hr : ∀ B∈Z, B≠∅ → 3≤B.card := fun _ hb => root_nonempty_rank_three R.base (hsub hb)
  obtain ⟨M,hm,_,hmx⟩ := exists_join_bound hZU ∅ h0 Z (fun _ h=>h)
  have h6 := Rank50.tail_min_top R.base hsub hr hmx (by omega)
  have hMV := hZV M hm
  have h9 : M.card ≤ 9 := (Finset.card_le_card hMV).trans hV.le
  have h36 : Z.card ≤ 46 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
    have hGY : G ⊆ Y := by
      intro T hT
      obtain ⟨ha,hjT⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_sdiff.mpr ⟨ha,fun h => (Finset.mem_filter.mp h).2
        ⟨i,Finset.mem_inter.mpr ⟨hjT hi,hi⟩⟩⟩
    have := Finset.card_le_card hGY
    omega
  have hsumZ : M.card≠9 → 4*Z.card ≤ (∑ B∈Z,(B∩M).card) + (if M.card=8 then (if 38≤Z.card then 2 else 4) else 16-M.card) := by
    intro hm9
    have heq : (∑ B∈Z,(B∩M).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hmx B hb)]
    rw [heq]
    by_cases hm8 : M.card=8
    · rw [if_pos hm8]
      exact Nine51.z8_77 R.base hsub hZU h0 hm hm8 hZlo
    rw [if_neg hm8]
    obtain ⟨hcnt,he⟩ := Rank50.tail_stats h0 hr hm
    by_cases hm6 : M.card=6
    · have hs := tail_six_v50 R.base hsub hZU h0 hm hmx hm6
      omega
    have hpair := Rank50.tail_pair R.base hsub hZU hm (by omega)
    have hs := integer_tangent_v49 (crownTriplesV22 Z).card 8
    have hn : 0 < (Z.filter (fun A => 5≤A.card)).card :=
      Finset.card_pos.mpr ⟨M, Finset.mem_filter.mpr ⟨hm,by omega⟩⟩
    omega
  have hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y ∧ (B∪T)∩J=T∩J := by
    intro T hT B hB
    have h0B := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hB).2
    have he : (B∪T)∩J=T∩J := by rw [Finset.union_inter_distrib_right,h0B,Finset.empty_union]
    obtain ⟨ha,hn⟩ := hYA T hT
    exact ⟨Finset.mem_sdiff.mpr ⟨hu B (hZA hB) T ha,
      fun h => (Finset.mem_filter.mp h).2 (he.symm ▸ hn)⟩,he⟩
  have hcap : ∀ T∈Y,(Y.filter (fun D=>D∩J=T∩J)).card≤l := by
    intro T hT
    have hl : t+1≤l := le_max_right _ _
    have hg : R.g≤l := le_max_left _ _
    have ht := trace_fibre_capacity_v50 hQ (t:=l-1) (fun i hi => (hbudget i hi).trans (by omega))
      (by change G.card≤_; omega) (show Y⊆A from Finset.sdiff_subset) (hYA T hT).2
    omega
  let proj := fun T : Finset α => T ∩ J
  let I := Y.image proj
  have hYe : Y=A.filter (fun B => (B∩J).Nonempty) := by
    apply Finset.Subset.antisymm (fun B h=>Finset.mem_filter.mpr (hYA B h))
    intro B h
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp h
    exact Finset.mem_sdiff.mpr ⟨ha,fun hz=>(Finset.mem_filter.mp hz).2 hn⟩
  have hgap : R.g+5≤Y.card := by
    obtain ⟨i,hi,j,hj',hne⟩ := Finset.one_lt_card.mp (show 1<J.card by omega)
    have h5 : 5≤(physicalSources A i).card := common_five_sources R.base.minimal R.base.supportMinimal R.base.k R.base.size
      (root_common_mem.mp hi).2.1 (hc i hi).1 (hc i hi).2
    have hGY : G ⊆ Y := by
      intro T hT
      obtain ⟨hT,hJ⟩ := Finset.mem_filter.mp hT
      rw [hYe]
      exact Finset.mem_filter.mpr ⟨hT,⟨i,Finset.mem_inter.mpr ⟨hJ hi,hi⟩⟩⟩
    have hsub : physicalSources A i ⊆ (Y\G).image (fun T=>T.erase i) := by
      intro T hT
      obtain ⟨ha,hiT,hins⟩ := Finset.mem_filter.mp hT
      by_cases hn : (T∩J).Nonempty
      · have hY : T∈Y := by rw [hYe];exact Finset.mem_filter.mpr ⟨ha,hn⟩
        exact Finset.mem_image.mpr ⟨T,Finset.mem_sdiff.mpr ⟨hY,fun h=>hiT
          ((Finset.mem_filter.mp h).2 hi)⟩,Finset.erase_eq_of_not_mem hiT⟩
      have hY : insert i T∈Y := by
        rw [hYe]
        exact Finset.mem_filter.mpr ⟨hins,⟨i,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,hi⟩⟩⟩
      refine Finset.mem_image.mpr ⟨_,Finset.mem_sdiff.mpr ⟨hY,?_⟩,Finset.erase_insert hiT⟩
      intro h
      have hjT := (Finset.mem_filter.mp h).2 hj'
      exact hn ⟨j,Finset.mem_inter.mpr ⟨(Finset.mem_insert.mp hjT).resolve_left hne.symm,hj'⟩⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    have := Finset.card_sdiff_add_card_eq_card hGY
    omega
  have hI : 2≤I.card ∧ (Z.card≤29 → 4≤I.card) := by
    have hcard : Y.card≤I.card*l := by
      have hb : ∀ D∈I,(Y.filter (fun T=>proj T=D)).card≤l := by
        intro D hD
        obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hD
        exact hcap T hT
      have h:=Finset.sum_le_sum hb
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←Finset.card_eq_sum_card_fiberwise (show ∀ T∈Y,proj T∈I from fun _ h=>Finset.mem_image_of_mem proj h)] at h
      exact h
    have h2 : 2≤I.card := by
      by_contra! h
      have he := Nat.mul_le_mul_right l (show I.card≤1 by omega)
      omega
    refine ⟨h2,?_⟩
    intro h29
    by_contra! h
    have he := Nat.mul_le_mul_right l (show I.card≤3 by omega)

    omega
  have hproj : ∀ T∈Y, proj T∈I := fun _ h => Finset.mem_image_of_mem proj h
  have htwo : I.card=2 → R.g+5≤Y.card ∧ R.h+Y.card≤38 := by
    intro h2
    have hYe : Y=A.filter (fun B => (B∩J).Nonempty) := by
      apply Finset.Subset.antisymm (fun B h=>Finset.mem_filter.mpr (hYA B h))
      intro B h
      obtain ⟨ha,hn⟩ := Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨ha,fun hz=>(Finset.mem_filter.mp hz).2 hn⟩
    unfold I at h2
    rw [hYe] at h2 ⊢
    exact nine_two_trace_77_v54 R hk hj h2
  have hzc : ∀ x∈V,freq Z x+5≤Z.card ∧ freq Z x≤27 := by
    intro x hx
    by_cases hm' : x∈M
    · have hIle : I ⊆ (column Y x).image proj := by
        intro S hS
        obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨h,h'⟩ := hjoin T hT M hm
        exact Finset.mem_image.mpr ⟨M∪T,Finset.mem_filter.mpr ⟨h,Finset.mem_union_left _ hm'⟩,h'⟩
      have hle : I.card≤freq Y x := (Finset.card_le_card hIle).trans Finset.card_image_le
      have heq : freq Y x+freq Z x=freq A x := by
        have h : column Y x=column A x \ column Z x := by
          ext T
          simp only [Y,column,Finset.mem_sdiff,Finset.mem_filter]
          exact ⟨fun a=>⟨⟨a.1.1,a.2⟩,fun b=>a.1.2 b.1⟩,
            fun a=>⟨⟨a.1.1,fun b=>a.2 ⟨b,a.1.2⟩⟩,a.1.2⟩⟩
        unfold freq
        rw [h]
        exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hZA)
      obtain ⟨C⟩ := root_upper_data R
      have hcap' := basic_upper_frequency_budget (cut_absorbs R.base.minimal.1.1 R.z)
        C.sub C.threshold C.inj C.topMem C.topFull C.topNot C.selectedNot
        (fun _ hy=>root_varying_combined_cap R hy) hx
      change freq A x + freq C.K x + R.d ≤ R.base.k at hcap'
      omega
    have h0' : column Z x=∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨B,hB⟩
      exact hm' (hmx B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2)
    unfold freq
    rw [h0',Finset.card_empty]
    omega
  have he : (∑ B∈Y,(B∩M).card)+(∑ B∈Z,(B∩M).card) = ∑ B∈A,(B∩M).card :=
    Finset.sum_sdiff hZA
  have hlow := nine_rank_cap_77_v54 R hk hd hh hZA hMV hZV hr ⟨hZlo,hZlo'.2.1⟩ (fun x hx=>(hzc x hx).1)
  change (∑ B∈A,(B∩M).card)+3*(R.h-10) ≤ M.card*29+(9-M.card)*(R.h-10)+7+(R.h+5-Z.card) at hlow
  have hbig : M.card=9 → 4*Z.card≤(∑ B∈Z,(B∩M).card)+2 ∧
      (31≤Z.card → 4*Z.card≤(∑ B∈Z,(B∩M).card)+1) ∧ (37≤Z.card → 4*Z.card≤(∑ B∈Z,(B∩M).card)) := by
    intro hm9
    have heq : (∑ B∈Z,(B∩M).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hmx B hb)]
    rw [heq]
    obtain ⟨hz2,hde⟩:=Nine51.z77 R.base hsub hZU h0 hm hm9 hZlo
    exact ⟨hz2,nine_zero_rank_v51 R.base hsub hZU h0 hm hmx hm9,hde⟩
  rw [←he] at hlow
  have hcap77 := Nine51.capacity77 hh ⟨h6,h9⟩ hlow ⟨hbig,hsumZ⟩
  have hN := root_n_identity R
  have hn : 12≤(activeGround F).card := by omega
  have hG' : Y.filter (fun T=>T∩J=J)=G := by
    ext T
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
    constructor
    · intro h
      obtain ⟨hy,he⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(hYA T hy).1,Finset.inter_eq_right.mp he⟩
    intro h
    obtain ⟨ha,hjT⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,fun hb=>(Finset.mem_filter.mp hb).2
      ⟨i,Finset.mem_inter.mpr ⟨hjT hi,hi⟩⟩⟩,Finset.inter_eq_right.mpr hjT⟩
  have hav : ∀ x∈M, ∃ B∈Z, x∉B ∧ 5≤B.card ∧ (39≤Z.card → 6≤B.card) := by
    intro x hx
    let K := Z.filter (fun A=>x∉A)
    have hkZ : K⊆Z := Finset.filter_subset _ _
    have hU : UC K := by
      intro A hA B hB
      exact Finset.mem_filter.mpr ⟨hZU A (hkZ hA) B (hkZ hB),by
        simp [(Finset.mem_filter.mp hA).2,(Finset.mem_filter.mp hB).2]⟩
    obtain ⟨B,hB,_,hmax⟩ := exists_join_bound hU ∅ (Finset.mem_filter.mpr ⟨h0,by simp⟩) K (fun _ h=>h)
    have h : freq Z x + K.card=Z.card := Finset.card_filter_add_card_filter_not (s:=Z) (fun A=>x∈A)
    have hc' := hzc x (hMV hx)
    have hs : K⊆F := Finset.Subset.trans hkZ hsub
    exact ⟨B,hkZ hB,(Finset.mem_filter.mp hB).2,Nine51.top5 R.base hs hmax (by omega),
      fun _=>top6_77_v54 R.base hk hn hs hmax (by omega)⟩
  let W := fun S=>Y.filter (fun T=>proj T=S)
  let C := fun S=>(W S).card
  let N := fun S=>∑ T∈W S,(T∩M).card
  have hcJ : C J=R.g := by change (Y.filter (fun T=>T∩J=J)).card=R.g;rw [hG',hG]
  have hJI : J∈I := by
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<(W J).card by change 0<C J;omega)
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mp hT⟩
  have hprop : ∀ S∈I,S≠J → C S≤t+1 := by
    intro S hS hne
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    exact Nine51.proper75 hQ hbudget (show Y⊆A from Finset.sdiff_subset) (hYA T hT).2
      (fun h=>hne (Finset.inter_eq_right.mpr h))
  have hpay : ∀ S∈I,Nine51.Paid77 M.card (C S) Z.card (N S) := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    have hc : (W (proj T)).card≤l := hcap T hT
    apply Nine51.pay77 R.base (Y:=W (proj T)) hsub h6 ⟨T,Finset.mem_filter.mpr ⟨hT,rfl⟩⟩ (by omega)
      h0 hm hmx hr _ hav hZlo (by omega)
    intro U hU B hB
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp hU
    obtain ⟨hmem,heq⟩ := hjoin U hy B hB
    exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
  have hsize : ∑ S∈I,C S = Y.card := (Finset.card_eq_sum_card_fiberwise hproj).symm
  have hsum : ∑ S∈I,N S=∑ T∈Y,(T∩M).card :=
    Finset.sum_fiberwise_of_maps_to hproj _
  exact Nine51.low77 hh hg5 ht2 htg (by omega) ⟨h6,h9⟩ hcap77 hJI hcJ hprop hpay hsize hsum hI.1 htwo hZlo'.2.2 hgap


#print axioms root_no_nine_77_v54
end Frankl78.Pivot52
