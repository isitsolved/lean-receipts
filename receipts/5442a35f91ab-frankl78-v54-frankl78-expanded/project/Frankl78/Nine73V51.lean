import Frankl78.NineBalance73V51
import Frankl78.NineTwoV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem root_no_nine_73_v51 (R : Root F) (hk : R.k=36) (hd : R.d=9)
    (hj : 2≤R.j) (hh : 26≤R.h ∧ R.h≤27) : False := by
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have ht2 := root_slack_two R t hj hs
  have ht4 : 4≤R.j → 4≤t := fun h => root_slack_four_v16 R t h hs
  have hg5 := root_g_ge_five R
  have hj3 : R.j≤3 := by omega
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
  have hV : V.card = 9 := hd
  have hS : S.card = R.j := by
    have hi := common_threshold_injective R.minimal.1 R.supportMinimal R.zActive J hc Q hQ
    exact (Finset.card_image_iff.mpr (fun i hI q hq => hi i hI q hq)).trans rfl
  have hA : A.card+R.h=73 := by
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
  have hbase : 36+t≤Z.card+P.card := by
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
  have hl : l=R.g := by unfold l; omega
  have hg7 : R.g≤7 := by omega
  have hZlo' : 30≤Z.card ∧ 4*R.g+4*(R.h-25)+2≤Z.card ∧
      (Z.card≤31 → R.g=5 ∧ R.h=26) := by
    interval_cases R.j <;> omega
  obtain ⟨hZlo,hgZ,h31⟩ := hZlo'
  clear hp hp' hbase ht4 ht2 hs hj3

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
  have h9 : M.card ≤ 9 := (Finset.card_le_card hMV).trans hV.le
  have h36 : Z.card ≤ 42 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
    have hGY : G ⊆ Y := by
      intro T hT
      obtain ⟨ha,hjT⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_sdiff.mpr ⟨ha,fun h => (Finset.mem_filter.mp h).2
        ⟨i,Finset.mem_inter.mpr ⟨hjT hi,hi⟩⟩⟩
    have := Finset.card_le_card hGY
    omega
  have hsumZ : M.card≠9 → 4*Z.card ≤ (∑ B∈Z,(B∩M).card) + (if M.card=8 then (if 37≤Z.card then 4 else 5) else 16-M.card) := by
    intro hm9
    have heq : (∑ B∈Z,(B∩M).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hmx B hb)]
    rw [heq]
    by_cases hm8 : M.card=8
    · rw [if_pos hm8]
      split
      · exact Nine51.z8 R hsub hZU h0 hm hm8 (by omega)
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
  let proj := fun T : Finset α => T ∩ J
  let I := Y.image proj
  have hI : 2≤I.card ∧ (27≤R.h → 3≤I.card) := by
    have hYe : Y=A.filter (fun B => (B∩J).Nonempty) := by
      ext B; simp only [Y,Z,Finset.mem_sdiff,Finset.mem_filter]; tauto
    unfold I proj
    rw [hYe]
    constructor
    · have hGY : G ⊆ Y := by
        obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
        intro T hT
        obtain ⟨ha,hjT⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_sdiff.mpr ⟨ha,fun h => (Finset.mem_filter.mp h).2
          ⟨i,Finset.mem_inter.mpr ⟨hjT hi,hi⟩⟩⟩
      have ht' : ∃ T∈S, T∈Y := by
        by_contra! h
        have hs' : S ⊆ {M} := by
          intro T hT
          obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hT
          have hmT : T∈A := he ▸ (hQ i hi).1
          have hTz : T∈Z := by
            by_contra hn
            exact h T hT (Finset.mem_sdiff.mpr ⟨hmT,hn⟩)
          apply Finset.mem_singleton.mpr
          apply Finset.Subset.antisymm (hmx T hTz)
          rw [←he]
          exact (hQ i hi).2.2 M (hZA hm) (fun h' => (Finset.mem_filter.mp hm).2
              ⟨i,Finset.mem_inter.mpr ⟨h',hi⟩⟩)
        have := Finset.card_le_card hs'
        rw [Finset.card_singleton] at this
        omega
      obtain ⟨T,hT,hy⟩ := ht'
      obtain ⟨U,hu'⟩ := Finset.card_pos.mp (show 0<G.card by omega)
      have hne : T∩J≠U∩J := by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
        intro he'
        have hqi : i∈Q i ∩ J := he'.symm ▸ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu').2 hi,hi⟩
        exact (hQ i hi).2.1 (Finset.mem_inter.mp hqi).1
      rw [←hYe]
      exact Finset.one_lt_card.mpr ⟨_,Finset.mem_image.mpr ⟨T,hy,rfl⟩,_,
        Finset.mem_image.mpr ⟨U,hGY hu',rfl⟩,hne⟩
    intro hh23
    exact root_three_traces_v50 R (by omega) (by omega)
  have hproj : ∀ T∈Y, proj T∈I := fun _ h => Finset.mem_image_of_mem proj h
  have htwo : I.card=2 → Y.card=10 ∧ R.g=5 ∧ 37≤Z.card := by
    intro h2
    have hh26 : R.h=26 := by by_contra;have := hI.2 (by omega);omega
    have hYe : Y=A.filter (fun B => (B∩J).Nonempty) := by
      ext B; simp only [Y,Z,Finset.mem_sdiff,Finset.mem_filter]; tauto
    have h : Y.card=10 ∧ R.g=5 := by
      unfold I at h2
      rw [hYe] at h2 ⊢
      exact nine_two_trace_v51 R hk hh26 hj h2
    exact ⟨h.1,h.2,by omega⟩
  have h4I : Z.card≤31 → 4≤I.card := by
    intro h31'
    have he := h31 h31'
    have hsize : Y.card=∑ U∈I,(Y.filter (fun T=>proj T=U)).card := Finset.card_eq_sum_card_fiberwise hproj
    have hle : (∑ U∈I,(Y.filter (fun T=>proj T=U)).card) ≤ ∑ _U∈I,(5:ℕ) := by
      apply Finset.sum_le_sum
      intro U hU
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hU
      exact (hcap T hT).trans (by omega)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hle
    omega
  have he : (∑ B∈Y,(B∩M).card)+(∑ B∈Z,(B∩M).card) = ∑ B∈A,(B∩M).card :=
    Finset.sum_sdiff hZA
  have hlow := nine_rank_cap_73_v51 R hk hd hh hZA hMV hZV hr hZlo
  change (∑ B∈A,(B∩M).card)+3*(R.h-10) ≤ M.card*27+(9-M.card)*(R.h-10)+7+(R.h+5-Z.card) at hlow
  by_cases hm9 : M.card=9
  · rw [hm9] at hlow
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
    have hzc : ∀ x∈M, freq Z x≤24 := by
      obtain ⟨p,hp,δ,hδ,hmax,h2,_⟩ := root_residual_offsets R (s:=R.h-18) (by omega) (by omega) (by omega)
      intro x hx
      have hcap' := hmax x (hMV hx)
      have h25 : freq A x≤25 := by change freq A x ≤ _ at hcap';omega
      obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<(Y.filter (fun T=>T∩J=J)).card by rw [hG'];omega)
      have hy := (hjoin T (Finset.mem_filter.mp hT).1 M hm).1
      have hi : (M∪T)∈column A x :=
        Finset.mem_filter.mpr ⟨(hYA _ hy).1, Finset.mem_union_left _ hx⟩
      have hinc : column Z x ⊆ (column A x).erase (M∪T) := by
        intro D hD
        obtain ⟨hD,hx'⟩ := Finset.mem_filter.mp hD
        exact Finset.mem_erase.mpr ⟨fun he=>(Finset.mem_sdiff.mp hy).2 (he ▸ hD),
          Finset.mem_filter.mpr ⟨hZA hD,hx'⟩⟩
      have hs := Finset.card_le_card hinc
      have hs' := Finset.card_erase_add_one hi
      change (column A x).card≤25 at h25
      change (column Z x).card≤24
      omega
    have hav := Nine51.avoidance R hsub hZU h0 hmx hZlo hzc
    let b := if (∑ B∈Z,(B.card-5))≤10 then R.h-25 else 0
    have hbl : b≤R.h-25 := by unfold b;split <;> omega
    rw [hl] at hcap
    have hy := Nine51.balance hm9 h0 hm hmx hr hjoin hav hcap (by rw [hG',hG])
      hg5 hg7 (b:=b) (by omega) hZlo (by omega) (by omega) (by unfold b;split <;> omega) hI.1 htwo
    change 4*Y.card+5*I.card+(if I.card=2 then 6 else b) ≤ _ at hy
    have heq : (∑ B∈Z,(B∩M).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hmx B hb)]
    rw [heq] at he
    obtain ⟨hz2,hde⟩ := Nine51.zextra R hsub hZU h0 hm hm9 hZlo h36
    by_cases h31' : Z.card≤31
    · have := h4I h31'
      have := h31 h31'
      omega
    have hz1 := nine_zero_rank_v51 R hsub hZU h0 hm hmx hm9 (by omega)
    by_cases h2 : I.card=2
    · rw [if_pos h2] at hy
      have hh26 : R.h=26 := by by_contra;have := hI.2 (by omega);omega
      omega
    rw [if_neg h2] at hy
    unfold b at hy
    split at hy
    · omega
    have := hde (by omega)
    omega
  have hz := hsumZ hm9
  have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), (4:ℕ)) + M.card + 4 ≤
      (∑ T∈Y.filter (fun D=>proj D=S),(T∩M).card) + 8 := by
    intro S hS
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
    have hcap' : (Y.filter (fun D=>proj D=proj X)).card≤max R.g (t+1) := hcap X hX
    change (Y.filter (fun D=>proj D=proj X)).card≤l at hcap'
    have hnew : 4*(Y.filter (fun D=>proj D=proj X)).card+4*4≤Z.card+13 := by omega
    apply Eight51.improved_fibre h6 (e:=4) (by decide) hnew (by omega) (by omega) h0 hm hmx hr _
    · exact ⟨X,Finset.mem_filter.mpr ⟨hX,rfl⟩⟩
    intro T ht' B hb
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht'
    obtain ⟨hmem,heq⟩ := hjoin T hy B hb
    exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
  have hsumY := Finset.sum_le_sum hf
  simp only [Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to hproj] at hsumY
  simp only [
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsumY
  have h8 : M.card≤8 := by omega
  have h37 : I.card=2 → 37≤Z.card := fun h=>(htwo h).2.2
  interval_cases M.card <;> norm_num at hz hlow hsumY <;> first | omega | split at hz <;> omega

#print axioms root_no_nine_73_v51
end Frankl78
