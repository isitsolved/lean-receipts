import Frankl78.EightParametersV51
import Frankl78.EightUpperV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem root_no_eight_71_v51 (R : Root F) (hk : R.k=35) (hd : R.d=8)
    (hj : 2≤R.j) : False := by
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have hh := root_near_saturation_v13 R (by omega)
  have ht2 := root_slack_two R t hj hs
  have ht4 : 4≤R.j → 4≤t := fun h => root_slack_four_v16 R t h hs
  have hg5 := root_g_ge_five R
  have hh25 : R.h≤27 := by omega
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
  have hV : V.card = 8 := hd
  have hS : S.card = R.j := by
    have hi := common_threshold_injective R.minimal.1 R.supportMinimal R.zActive J hc Q hQ
    exact (Finset.card_image_iff.mpr (fun i hI q hq => hi i hI q hq)).trans rfl
  have hA : A.card+R.h=71 := by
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
  have hbase : 35+t≤Z.card+P.card := by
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
  have hl : l≤10 := by unfold l; omega
  have hZlo : 23≤Z.card := by
    have hj5 : R.j≤5 := by omega
    interval_cases R.j <;> omega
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
  have h8 : M.card ≤ 8 := (Finset.card_le_card hMV).trans hV.le
  have h36 : Z.card ≤ 44 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
    have hGY : G ⊆ Y := by
      intro T hT
      obtain ⟨ha,hjT⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_sdiff.mpr ⟨ha,fun h => (Finset.mem_filter.mp h).2
        ⟨i,Finset.mem_inter.mpr ⟨hjT hi,hi⟩⟩⟩
    have := Finset.card_le_card hGY
    omega
  have hsumZ : 4*Z.card ≤ (∑ B∈Z,(B∩M).card) + 8 + (8-M.card) := by
    have heq : (∑ B∈Z,(B∩M).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hmx B hb)]
    rw [heq]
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
  have hI : 2≤I.card ∧ (26≤R.h → 3≤I.card) := by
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
  have hthree : 26≤R.h ∨ Z.card=23 → 3≤I.card := by
    rintro (h|h)
    · exact hI.2 h
    have hsum : ∀ S∈I, (Y.filter (fun D=>proj D=S)).card≤10 := by
      intro S hS
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
      exact (hcap T hT).trans hl
    have hle := Finset.sum_le_sum hsum
    rw [←Finset.card_eq_sum_card_fiberwise hproj,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hle
    omega
  have hsmall : R.j=2 → I.card≤4 := by
    intro hj2
    have hs : I⊆J.powerset := by
      intro S hS
      obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    have h := Finset.card_le_card hs
    rw [Finset.card_powerset,hcJ,hj2] at h
    exact h
  obtain ⟨e,u,he4,hu5,huZ,hZhi,hZ23,hlz,hlz',hcases,h25,h24,h3Z⟩ :=
    Eight51.parameters (h:=R.h) (j:=R.j) (g:=R.g) (t:=t) (z:=Z.card) (p:=P.card) (by omega) hj hg5 ht2 ht4 (by omega) hp hp' hbase
  clear hs ht4 ht2 hp hp' hbase
  have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), (4:ℕ)) + M.card + e ≤
      (∑ T∈Y.filter (fun D=>proj D=S),(T∩M).card) + 8 := by
    intro S hS
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
    have hcap' : (Y.filter (fun D=>proj D=proj X)).card≤max R.g (t+1) := hcap X hX
    have hnew : 4*(Y.filter (fun D=>proj D=proj X)).card+4*e≤Z.card+13 := by omega
    have hnew' : Z.card+2 < 4*(Y.filter (fun D=>proj D=proj X)).card →
        6*(Y.filter (fun D=>proj D=proj X)).card+3*e≤Z.card+13+2*((Z.card+2)/4) := by
      intro h
      have := hlz' (by omega)
      omega
    apply Eight51.flexible_fibre h6 he4 hnew hZ23 hnew' h0 hm hmx hr _
    · exact ⟨X,Finset.mem_filter.mpr ⟨hX,rfl⟩⟩
    intro T ht' B hb
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht'
    obtain ⟨hmem,heq⟩ := hjoin T hy B hb
    exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
  have hsumY := Finset.sum_le_sum hf
  simp only [Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to hproj] at hsumY
  simp only [
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsumY
  have he : (∑ B∈Y,(B∩M).card)+(∑ B∈Z,(B∩M).card) = ∑ B∈A,(B∩M).card :=
    Finset.sum_sdiff hZA
  clear hlz hlz' hl
  by_cases hm8 : M.card=8
  · clear hsmall hcases h25
    have hbudget' := Eight51.upper_bound R u hu5 hd hh25 (by omega) hZA hZV hr hZhi huZ
    change (∑ B∈A,(B∩V).card) + 2*(R.h-R.d-1)+R.d*R.d+u ≤ _ at hbudget'
    rw [hd,hk,←Finset.eq_of_subset_of_card_le hMV (by omega)] at hbudget'
    rw [hm8] at hsumY
    by_cases h : 26≤R.h ∨ Z.card=23
    · have := Nat.mul_le_mul_right e (hthree h)
      omega
    have := Nat.mul_le_mul_right e hI.1
    have := h24 (by omega)
    omega
  clear h24 h3Z hu5 huZ
  have hlow := projected_cap_v51 R hMV
  change (∑ B∈A,(B∩M).card)+(R.h-R.d-1)+M.card*R.d ≤ _ at hlow
  rw [hk,hd] at hlow
  have hm67 : M.card=6 ∨ M.card=7 := by omega
  rcases hcases with ⟨he0,hh22,hj2⟩|he2
  · have := hsmall hj2
    rcases hm67 with hm'|hm' <;> rw [hm',he0,mul_zero] at hsumY <;> rw [hm'] at hlow <;> omega
  have h2e := Nat.mul_le_mul_left I.card he2
  rcases hm67 with hm'|hm'
  · rw [hm'] at hlow hsumY
    omega
  rw [hm'] at hlow hsumY
  by_cases hh' : 25≤R.h
  · rw [h25 hh'] at hsumY
    by_cases h26 : 26≤R.h
    · have := hthree (Or.inl h26)
      omega
    omega
  omega

#print axioms root_no_eight_71_v51
end Frankl78
