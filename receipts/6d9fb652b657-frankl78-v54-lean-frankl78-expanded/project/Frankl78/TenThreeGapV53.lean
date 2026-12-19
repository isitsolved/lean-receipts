import Frankl78.TenFloorV53
import Frankl78.TenRewardV53
import Frankl78.TenZeroV53
import Frankl78.MinCoverV51

namespace Frankl78
open D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 6000000

theorem root_ten_three_gap10_v53 (R : Root F) (hk : R.k=38) (hd : R.d=10)
    (hj : R.j=3) (hh : R.h=28) : False := by
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have ht2 := root_slack_two R t (by omega) hs
  have hg5 := root_g_ge_five R
  have hg : R.g≤6 := by omega
  have ht : t≤3 := by omega
  let J := rootCommon F R.z
  let V := rootVarying F R.z
  let A := lower F R.z
  let G := fullTrace A J
  let Z := A.filter (fun B => ¬(B∩J).Nonempty)
  let Y := A \ Z
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
  let S := selected J Q
  let P := properUnselected A J Q
  have hu : UC A := lower_UC R.minimal.1.1 R.z
  have hc : ∀ q∈J, q≠R.z ∧ ∀ T∈upper F R.z, q∈T := by
    intro q hq
    exact ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
  have hbudget : ∀ q∈J, freq P q≤t := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hq
    change R.h+R.j+R.g+freq P q≤R.k+1 at h
    omega
  have hp : P.card ≤ J.card*t := source_unselected_count_v23 hbudget
  have hp' : 2*P.card ≤ R.j*t+3*t := singleton_count_v50 hu hQ (by omega) hbudget
  have hcJ : J.card=R.j := rfl
  rw [hcJ] at hp
  have hG : G.card=R.g := rfl
  have hV : V.card = 10 := hd
  have hS : S.card = R.j := by
    have hi := common_threshold_injective R.minimal.1 R.supportMinimal R.zActive J hc Q hQ
    exact (Finset.card_image_iff.mpr (fun i hI q hq => hi i hI q hq)).trans rfl
  have hA : A.card+R.h=2*R.k+1 := by
    have h := root_lower_card R
    change A.card+R.h=2*R.k+1 at h
    omega
  have hYA : ∀ B∈Y, B∈A ∧ (B∩J).Nonempty := by
    intro B hb
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hb
    exact ⟨ha,Classical.byContradiction fun h=>hn (Finset.mem_filter.mpr ⟨ha,h⟩)⟩
  have hZA : Z ⊆ A := Finset.filter_subset _ _
  have hZY : Y.card + Z.card = A.card := Finset.card_sdiff_add_card_eq_card hZA
  let l := max R.g (t+1)
  have hbase : R.k+t≤Z.card+P.card := by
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
  have hl : l≤6 := by unfold l;omega
  rw [hj] at hp
  have hZlo : 32≤Z.card := by omega
  have hsub : Z ⊆ F := fun _ hb => (Finset.mem_filter.mp (hZA hb)).1
  have h0 : ∅∈Z := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩,by simp⟩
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
  have hr : ∀ B∈Z, B≠∅ → 3≤B.card := fun _ hb => root_nonempty_rank_three R (hsub hb)
  obtain ⟨M,hm,_,hmx⟩ := exists_join_bound hZU ∅ h0 Z (fun _ h=>h)
  have h6 := Rank50.tail_min_top R hsub hr hmx (by omega)
  have hMV := hZV M hm
  have h9 : M.card ≤ 10 := (Finset.card_le_card hMV).trans hV.le
  let proj := fun T : Finset α => T ∩ J
  let I := Y.image proj
  have hIy : I.card≤Y.card := Finset.card_image_le
  have hsumZ : 4*Z.card ≤ (∑ B∈Z,(B∩M).card) +
      (if 9≤M.card then 1 else if M.card=8 then 5 else 19-M.card) := by
    have heq : (∑ B∈Z,(B∩M).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hmx B hb)]
    rw [heq]
    by_cases hhigh : 9≤M.card
    · rw [if_pos hhigh]
      by_cases hm9 : M.card=9
      · exact nine_zero_rank_v51 R hsub hZU h0 hm hmx hm9 (by omega)
      have := D10V53.zero_77 R hsub hZU h0 hm (by omega) hZlo
      omega
    rw [if_neg hhigh]
    by_cases hm8 : M.card=8
    · rw [if_pos hm8]
      exact eight_zero_rank_v51 R hsub hZU h0 hm hm8 (by omega)
    rw [if_neg hm8]
    obtain ⟨hcnt,he⟩ := Rank50.tail_stats h0 hr hm
    by_cases hm6 : M.card=6
    · have hs := tail_six_v50 R hsub hZU h0 hm hmx hm6
      omega
    have hpair := Rank50.tail_pair R hsub hZU hm (by omega)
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
  have hproj : ∀ T∈Y, proj T∈I := fun _ h=>Finset.mem_image_of_mem proj h
  have he : (∑ B∈Y,(B∩M).card)+(∑ B∈Z,(B∩M).card) = ∑ B∈A,(B∩M).card :=
    Finset.sum_sdiff hZA
  have hG' : Y.filter (fun T=>proj T=J)=G := by
    ext T
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
    constructor
    · intro h
      obtain ⟨hy,he⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(hYA _ hy).1,Finset.inter_eq_right.mp he⟩
    intro h
    obtain ⟨ha,hjT⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,fun h => (Finset.mem_filter.mp h).2
      ⟨i,Finset.mem_inter.mpr ⟨hjT hi,hi⟩⟩⟩,Finset.inter_eq_right.mpr hjT⟩
  have hJ : J∈I := by
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<(Y.filter (fun T=>proj T=J)).card by rw [hG'];omega)
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mp hT⟩

  have hy : Y=A.filter (fun T=>(T∩J).Nonempty) := by
    ext T
    constructor
    · exact fun h=>Finset.mem_filter.mpr (hYA T h)
    intro h
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp h
    exact Finset.mem_sdiff.mpr ⟨ha,fun h=>(Finset.mem_filter.mp h).2 hn⟩
  obtain ⟨U,hU,_⟩ := Finset.mem_image.mp hJ
  have hfreq : ∀ x∈V, freq Z x≤27 := by
    intro x hx
    by_cases hxm : x∈M
    · have hmY := (hjoin U hU M hm).1
      have hpos : 0<freq Y x := Finset.card_pos.mpr
        ⟨_,Finset.mem_filter.mpr ⟨hmY,Finset.mem_union_left _ hxm⟩⟩
      have hcut : freq Y x + freq Z x=freq A x := freq_sdiff_exact_v8 hZA x
      have hle : freq A x+R.d≤R.k := root_basic_lower_cap R hx
      omega
    have hzero : column Z x=∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨T,hT⟩
      obtain ⟨ht,hx⟩ := Finset.mem_filter.mp hT
      exact hxm (hmx _ ht hx)
    simp [freq,hzero]
  have hlow := ten_rank_cap77_v53 R (by omega) hd (by omega) hZA hMV hZV hr hZlo
    (fun x hx=>by have := hfreq x hx;omega)
  change (∑ B∈A,(B∩M).card)+3*(R.h-11) ≤
    M.card*(R.k-10)+(10-M.card)*(R.h-11)+8+(R.h+5-Z.card) at hlow
  rw [hk,hh] at hlow
  let C := fun S=>(part Y J S).card
  have hCG : C J=R.g := congrArg Finset.card hG'
  have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), (4:ℕ)) + reward M.card (C S) ≤
      ∑ T∈Y.filter (fun D=>proj D=S),(T∩M).card := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    let W := Y.filter (fun D=>proj D=proj T)
    have hw : Absorbs Z W := by
      intro B hb D hd
      obtain ⟨hy,he⟩ := Finset.mem_filter.mp hd
      obtain ⟨hmem,heq⟩ := hjoin D hy B hb
      exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
    have hw6 : W.card≤6 := (hcap T hT).trans hl
    have h := ten_fibre77_v53 R hsub hZU h0 hm hmx h6 hZlo (fun _ hx=>hfreq _ (hMV hx))
      (show W.Nonempty from ⟨T,Finset.mem_filter.mpr ⟨hT,rfl⟩⟩) hw6 hw
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    change W.card*4+reward M.card W.card≤∑ T∈W,(T∩M).card
    unfold reward
    split_ifs at h ⊢ <;> omega
  have hsum := Finset.sum_le_sum hf
  rw [Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to hproj,
    Finset.sum_fiberwise_of_maps_to hproj,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsum
  have hreward : 7*M.card+(33-Z.card)≤(∑ S∈I,reward M.card (C S))+28 := by
    by_cases hsi : ∀ p∈J,({p}:Finset α)∈I
    · have hI : 7≤I.card := by
        have hpure : J⊆Low51.singles A J := by
          intro p hp
          obtain ⟨T,hT,h⟩ := Finset.mem_image.mp (hsi p hp)
          exact Finset.mem_filter.mpr ⟨hp,Finset.mem_image.mpr ⟨T,(hYA T hT).1,h⟩⟩
        have hA0 : ∅∈A := Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩
        have hinc : J.powerset⊆insert ∅ I := by
          intro U hU
          by_cases he : U=∅
          · exact Finset.mem_insert.mpr (Or.inl he)
          obtain ⟨T,hT,heT⟩ := Finset.mem_image.mp
            (Low51.occ_pure hu hA0 (Finset.Subset.trans (Finset.mem_powerset.mp hU) hpure))
          have hn : (T∩J).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h=>he (heT.symm.trans h))
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨T,Finset.mem_sdiff.mpr ⟨hT,fun h=>(Finset.mem_filter.mp h).2 hn⟩,heT⟩)
        have hh := (Finset.card_le_card hinc).trans (Finset.card_insert_le _ _)
        rw [Finset.card_powerset,hcJ,hj] at hh
        omega
      have hh' : (∑ S∈I,((M.card-4)+(if J=S then 1 else 0)))≤
          ∑ S∈I,reward M.card (C S) := by
        apply Finset.sum_le_sum
        intro S _
        unfold reward
        by_cases h : J=S
        · subst S
          rw [hCG,if_pos rfl]
          split <;> omega
        rw [if_neg h];omega
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_ite_eq,if_pos hJ] at hh'
      have := Nat.mul_le_mul_right (M.card-4) hI
      omega
    push_neg at hsi
    obtain ⟨p,hp,hmiss⟩ := hsi
    have h2 := Finset.card_erase_add_one hp
    obtain ⟨q,r,hqr,heq⟩ := Finset.card_eq_two.mp (show (J.erase p).card=2 by omega)
    have hpq := (Finset.mem_erase.mp (show q∈J.erase p by rw [heq];simp)).1.symm
    have hpr := (Finset.mem_erase.mp (show r∈J.erase p by rw [heq];simp)).1.symm
    have heJ : J={p,q,r} := by rw [←heq,Finset.insert_erase hp]
    have hsrc : ∀ i∈J,5≤(physicalSources A i).card := by
      intro i hi
      exact common_five_sources R.minimal R.supportMinimal R.k R.size
        (root_common_mem.mp hi).2.1 (hc i hi).1 (hc i hi).2
    have hcol : ∀ i∈J,freq A i≤10 := by
      intro i hi
      have h : freq A i≤R.k-R.h := root_nonvarying_cap R (fun h=>(Finset.mem_sdiff.mp h).2 hi)
      omega
    obtain ⟨h,hh'⟩ := bonus_missing hy hpq hpr hqr heJ (show 5≤C J by omega) hsrc hcol hmiss h6
    change 6*M.card≤(∑ S∈I,reward M.card (C S))+18 at h
    omega
  have h10 : M.card=10 := by
    by_contra h
    have : M.card≤9 := by omega
    interval_cases M.card <;> norm_num at hsumZ hlow hreward <;> omega
  have hZ : 4*Z.card ≤ (∑ B∈Z,(B∩M).card) := by
    have h := D10V53.zero_77 R hsub hZU h0 hm h10 hZlo
    apply h.trans
    exact Finset.sum_le_sum (fun A ha=>by rw [Finset.inter_eq_left.mpr (hmx A ha)])
  rw [h10] at hlow
  norm_num at hlow
  omega
#print axioms root_ten_three_gap10_v53
end Frankl78
