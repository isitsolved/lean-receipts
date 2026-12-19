import Frankl78.UpperCapV51
import Frankl78.FibreWeightV51

/-! Weighted incidence on six and seven varying labels. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4500000

theorem tail_min_top_v51 {T : Family α} (R : Root F) (hsub : T ⊆ F)
    (hr : ∀ A ∈ T, A≠∅ → 3≤A.card)
    {M : Finset α} (hmax : ∀ A ∈ T, A ⊆ M) (hB : 13 ≤ T.card) : 6 ≤ M.card := by
  by_contra! hn
  by_cases h5 : M.card=5
  · have hc : (crownTriplesV22 T).filter (fun A => A ⊆ M) = crownTriplesV22 T :=
      Finset.filter_true_of_mem (fun A hA => hmax A (Finset.mem_filter.mp hA).1)
    have ht := triple_four_incidence_v49 (Rank50.inherited_four R hsub) M
    rw [hc,h5] at ht
    change (crownTriplesV22 T).card * 2 ≤ 10 at ht
    have hs : T ⊆ insert ∅ (crownTriplesV22 T ∪ M.powersetCard 4 ∪ M.powersetCard 5) := by
      intro A hA
      by_cases emp : A=∅
      · simp [emp]
      refine Finset.mem_insert.mpr (Or.inr ?_)
      have hm := hmax A hA
      have hcard := Finset.card_le_card hm
      have h3 := hr A hA emp
      have hp : A.card=3 ∨ A.card=4 ∨ A.card=5 := by omega
      rcases hp with h|h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA,h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hm,h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hm,h⟩)
    have hl := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    have hu := Finset.card_union_le (crownTriplesV22 T ∪ M.powersetCard 4) (M.powersetCard 5)
    have hv := Finset.card_union_le (crownTriplesV22 T) (M.powersetCard 4)
    rw [Finset.card_powersetCard,h5] at hu hv
    norm_num only [Nat.choose] at hu hv
    omega
  have h4 : M.card ≤ 4 := by omega
  have hs : T ⊆ insert ∅ (M.powersetCard 3 ∪ M.powersetCard 4) := by
    intro A hA
    by_cases emp : A=∅
    · simp [emp]
    refine Finset.mem_insert.mpr (Or.inr ?_)
    have hm := hmax A hA
    have hcard := Finset.card_le_card hm
    have h3 := hr A hA emp
    by_cases he : A.card=3
    · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hm,he⟩)
    exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hm,by omega⟩)
  have hl := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  have hu := Finset.card_union_le (M.powersetCard 3) (M.powersetCard 4)
  rw [Finset.card_powersetCard,Finset.card_powersetCard] at hu
  interval_cases M.card <;> norm_num only [Nat.choose] at hu <;> omega

theorem root_six_seven_67_v51 (R : Root F) (hk : R.k=33)
    (hd : R.d=6 ∨ R.d=7) (hj : 10≤R.d+R.j) : False := by
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have hh := root_near_saturation_v13 R (by omega)
  have hg5 := root_g_ge_five R
  have ht2 := root_slack_two R t (by omega) hs
  have ht4 : 4≤R.j → 4≤t := fun h => root_slack_four_v16 R t h hs
  have ht7 : t≤7 := by omega
  have hj3 : 3≤R.j := by omega
  have hj7 : R.j≤7 := by omega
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
  have hp : 2*P.card ≤ R.j*t+3*t :=
    singleton_count_v50 hu hQ (by omega) hbudget
  have hG : G.card = R.g := rfl
  have hS : S.card = R.j := by
    have hi := common_threshold_injective R.minimal.1 R.supportMinimal R.zActive J hc Q hQ
    exact (Finset.card_image_iff.mpr (fun i hI q hq => hi i hI q hq)).trans rfl
  have hA : A.card+R.h=2*R.k+1 := root_lower_card R
  have hYA : ∀ B∈Y, B∈A ∧ (B∩J).Nonempty := by
    intro B hb
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hb
    exact ⟨ha,Classical.byContradiction fun h=>hn (Finset.mem_filter.mpr ⟨ha,h⟩)⟩
  have hZA : Z ⊆ A := Finset.filter_subset _ _
  have hZY : Y.card + Z.card = A.card := Finset.card_sdiff_add_card_eq_card hZA
  let l := max R.g (t+1)
  have hZcard : 15≤Z.card ∧ 2*l≤Z.card ∧ l≤9 ∧ (R.d=6 → l≤8) ∧
      (R.d=7 → 2*R.h≤Z.card+19 ∧ 4*l≤Z.card+10) := by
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
    unfold l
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
  have h6 := tail_min_top_v51 R hsub hr hmx (by omega)
  have hMV := hZV M hm
  have hmd : M.card ≤ R.d := Finset.card_le_card hMV
  have heq : (∑ B∈Z,(B∩M).card) = crownRankSum Z := by
    apply Finset.sum_congr rfl
    intro B hb
    rw [Finset.inter_eq_left.mpr (hmx B hb)]
  obtain ⟨hcnt,hstat⟩ := Rank50.tail_stats h0 hr hm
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
  have he : (∑ B∈Y,(B∩M).card)+(∑ B∈Z,(B∩M).card) = ∑ B∈A,(B∩M).card :=
    Finset.sum_sdiff hZA
  have hcomp : (∑ B∈A,(B∩M).card) ≤ ∑ B∈A,(B∩V).card :=
    Finset.sum_le_sum (fun B _ => Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl B) hMV))
  have hupper : ∀ e, (R.h < Z.card ∨ 5≤e) → 2*R.d+8≤Z.card+e →
      (∑ B∈A,(B∩V).card)+2*(R.h-R.d-1)+R.d*R.d ≤ R.d*R.k+1+e :=
    fun e => upper_cap_slack_v51 R e (by omega) hZA hZV hr
  rcases hd with hd|hd
  · have hsix := tail_six_v50 R hsub hZU h0 hm hmx (by omega)
    have hsumY := weighted_balance_v51 h6 (w:=25) h0 hm hmx hr hjoin (by
      intro T hT
      have := hcap T hT
      dsimp only
      omega)
    have hlow := hupper 5 (by omega) (by omega)
    rw [hd,hk] at hlow
    omega
  have hlow := hupper 1 (by omega) (by omega)
  rw [hd,hk] at hlow
  by_cases hm6 : M.card=6
  · have hsix := tail_six_v50 R hsub hZU h0 hm hmx hm6
    have hsumY := weighted_balance_v51 h6 (w:=28) h0 hm hmx hr hjoin (by
      intro T hT
      have := hcap T hT
      dsimp only
      omega)
    have hf : ∀ x∈M, freq A x≤26 := by
      intro x hx
      have h := root_basic_lower_cap R (hMV hx)
      unfold A
      omega
    have hl := Finset.sum_le_sum hf
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hm6,←trace_incidence_v50] at hl
    omega
  have hpair := Rank50.tail_pair R hsub hZU hm (by omega)
  have hs6 := integer_tangent_v49 (crownTriplesV22 Z).card 6
  have h1 : 1≤(Z.filter (fun B=>5≤B.card)).card :=
    Finset.card_pos.mpr ⟨M,Finset.mem_filter.mpr ⟨hm,by omega⟩⟩
  have hsumY := weighted_balance_v51 h6 (w:=29) h0 hm hmx hr hjoin (by
    intro T hT
    have := hcap T hT
    dsimp only
    omega)
  omega

theorem root_no_six_67_v51 (R : Root F) (hk : R.k=33) (hd : R.d=6) (hj : 4≤R.j) : False :=
  root_six_seven_67_v51 R hk (Or.inl hd) (by omega)

theorem root_no_seven_67_v51 (R : Root F) (hk : R.k=33) (hd : R.d=7) (hj : 3≤R.j) : False :=
  root_six_seven_67_v51 R hk (Or.inr hd) (by omega)

#print axioms root_six_seven_67_v51
end Frankl78
