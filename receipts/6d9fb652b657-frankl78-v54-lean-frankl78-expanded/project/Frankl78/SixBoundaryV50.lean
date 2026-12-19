import Frankl78.Boundary63V50
import Frankl78.SixBalanceV50

/-! The two six-dimensional boundary keys both have a large empty
common trace and at most six rows in each other trace fibre. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

/-- A fibre over a nonempty proper trace has at most one selected
threshold, and its other rows all use one fixed trace coordinate. -/
theorem trace_fibre_capacity_v50 {A Y : Family α} {J : Finset α} {Q : α → Finset α}
    (hQ : ∀ i∈J, Threshold A i (Q i))
    {t : ℕ} (hc : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hg : (fullTrace A J).card ≤ t+1) (hy : Y ⊆ A)
    {T : Finset α} (hne : (T∩J).Nonempty) :
    (Y.filter (fun D => D∩J=T∩J)).card ≤ t+1 := by
  have ht : ∀ D∈Y.filter (fun B => B∩J=T∩J), ∀ i∈J, i∈D ↔ i∈T := by
    intro D hD i hi
    have he := congrArg (fun E : Finset α => i ∈ E) (Finset.mem_filter.mp hD).2
    simpa only [Finset.mem_inter,hi,and_true] using (Iff.of_eq he)
  by_cases hfull : J ⊆ T
  · refine (Finset.card_le_card ?_).trans hg
    intro D hD
    exact Finset.mem_filter.mpr ⟨hy (Finset.mem_filter.mp hD).1,
      fun i hi => (ht D hD i hi).mpr (hfull hi)⟩
  obtain ⟨q,hq,hqt⟩ := Finset.not_subset.mp hfull
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hxt,hxj⟩ := Finset.mem_inter.mp hx
  let P := properUnselected A J Q
  let S := (selected J Q).filter (fun C => ∀ i ∈ J, i ∈ C ↔ i ∈ T)
  have hS : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro B hb C hh
    obtain ⟨hB,hbt⟩ := Finset.mem_filter.mp hb
    obtain ⟨hC,hct⟩ := Finset.mem_filter.mp hh
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hC
    exact Finset.Subset.antisymm
      ((hQ j hj).2.2 _ (hQ i hi).1 (fun h=>(hQ j hj).2.1 ((hct j hj).mpr ((hbt j hj).mp h))))
      ((hQ i hi).2.2 _ (hQ j hj).1 (fun h=>(hQ i hi).2.1 ((hbt i hi).mpr ((hct i hi).mp h))))
  have sub : Y.filter (fun D => D∩J=T∩J) ⊆ S ∪ column P x := by
    intro D hD
    by_cases hs : D∈selected J Q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,ht D hD⟩)
    have hx' := (ht D hD x hxj).mpr hxt
    have hn : ¬ J ⊆ D := fun h => hqt ((ht D hD q hq).mp (h hq))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hy (Finset.mem_filter.mp hD).1,⟨x,Finset.mem_inter.mpr ⟨hx',hxj⟩⟩,hn,hs⟩,hx'⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hf : (column P x).card ≤ t := hc x hxj
  omega

theorem root_six_balance_budget_v50 (R : Root F) (hd : R.d=6)
    (t L : ℕ) (ht : R.h+R.j+R.g+t=R.k+1)
    (ht5 : t≤5) (hg : R.g≤6)
    (hl : 2*(R.h+R.j+R.g+L)+R.j*t+3*t≤4*R.k+3)
    (hL : 19≤L) (hpay : R.h+11 < L+3*R.j) : False := by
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
  have hV : V.card = 6 := hd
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
  have hZcard : L≤Z.card := by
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
  have hVZ : V∈Z := by
    obtain ⟨M,hm,_,hmx⟩ := exists_join_bound hZU ∅ h0 Z (fun _ h=>h)
    have h6 := Rank50.tail_min_top R hsub hr hmx (by omega)
    have he := Finset.eq_of_subset_of_card_le (hZV M hm) (by omega)
    exact he ▸ hm
  have hsumZ : 4*Z.card ≤ (∑ B∈Z,(B∩V).card)+6 := by
    have hs := tail_six_v50 R hsub hZU h0 hVZ hZV hV
    obtain ⟨_,he⟩ := Rank50.tail_stats h0 hr hVZ
    have heq : (∑ B∈Z,(B∩V).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hZV B hb)]
    omega
  have hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y ∧ (B∪T)∩J=T∩J := by
    intro T hT B hB
    have h0B := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hB).2
    have he : (B∪T)∩J=T∩J := by rw [Finset.union_inter_distrib_right,h0B,Finset.empty_union]
    obtain ⟨ha,hn⟩ := hYA T hT
    exact ⟨Finset.mem_sdiff.mpr ⟨hu B (hZA hB) T ha,
      fun h => (Finset.mem_filter.mp h).2 (he.symm ▸ hn)⟩,he⟩
  have hcap : ∀ T∈Y,(Y.filter (fun D=>D∩J=T∩J)).card≤6 := by
    intro T hT
    exact trace_fibre_capacity_v50 hQ (t:=5) (fun i hi => (hbudget i hi).trans ht5)
      hg Finset.sdiff_subset (hYA T hT).2
  let W := Y.filter (fun T => V ⊆ T)
  have hw : R.j ≤ W.card := by
    have := root_g_ge_five R
    obtain ⟨U,hU⟩ := Finset.card_pos.mp (show 0<G.card by omega)
    obtain ⟨ha,hjU⟩ := Finset.mem_filter.mp hU
    have h' : U∪V∈G := Finset.mem_filter.mpr
      ⟨hu U ha V (hZA hVZ),Finset.Subset.trans hjU Finset.subset_union_left⟩
    have hn : U∪V ∉ S := fun h => Finset.disjoint_left.mp (selected_full_disjoint hQ) h h'
    have hs : insert (U∪V) S ⊆ insert V W := by
      intro B hb
      have hb' : B∈A ∧ V⊆B := by
        rcases Finset.mem_insert.mp hb with rfl|h
        · exact ⟨(Finset.mem_filter.mp h').1,Finset.subset_union_right⟩
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
        exact ⟨(hQ q hq).1,(hQ q hq).2.2 V (hZA hVZ)
          (fun h => (Finset.mem_filter.mp hVZ).2 ⟨q,Finset.mem_inter.mpr ⟨h,hq⟩⟩)⟩
      by_cases hz : B∈Z
      · exact Finset.mem_insert.mpr (Or.inl (Finset.Subset.antisymm (hZV B hz) hb'.2))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hb'.1,hz⟩,hb'.2⟩))
    have hh := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    rw [Finset.card_insert_of_not_mem hn] at hh
    omega
  have hsumY := six_balance_v50 hV (show 19≤Z.card by omega) h0 hVZ hZV hr hjoin hcap
  unfold W at hw
  have he : (∑ B∈Y,(B∩V).card)+(∑ B∈Z,(B∩V).card) = ∑ B∈A,(B∩V).card :=
    Finset.sum_sdiff hZA
  have hlow := low_varying_budget_v50 R
  change (∑ B∈A,(B∩V).card)+2*R.h ≤ R.d*R.k+R.d+2 at hlow
  rw [hd] at hlow
  omega

#print axioms root_six_balance_budget_v50

/-- The estimate applies uniformly to all roots with six varying
labels, four common labels, full trace size ≤ 6 and slack ≤ 5. -/
theorem root_six_four_small_trace_v50 (R : Root F) (hj : R.j=4)
    (hd : R.d=6) (hg : R.g≤6) (t : ℕ) (ht5 : t≤5)
    (ht : R.h+R.j+R.g+t=R.k+1) : False := by
  have h5 := root_g_ge_five R
  have hh := root_near_saturation_v13 R (by omega)
  apply root_six_balance_budget_v50 R hd t (R.h+1) ht ht5 hg
  · rw [hj]
    omega
  · omega
  · omega

theorem root_no_four_63_v50 (R : Root F) (hk : R.k=31) (hj : R.j=4)
    (hd : R.d=6) (hh : R.h=18) (hg : R.g=5 ∨ R.g=6) : False :=
  root_six_four_small_trace_v50 R hj hd (by omega) (10-R.g) (by omega) (by omega)

#print axioms root_no_four_63_v50
end Frankl78
