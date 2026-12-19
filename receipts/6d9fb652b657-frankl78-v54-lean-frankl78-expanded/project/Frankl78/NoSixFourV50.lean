import Frankl78.TraceSixV50
import Frankl78.VaryingBudgetV50
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

/-- A dimension-six exclusion criterion using the bound on singleton
fibres and the incidence cost of maximal varying projections. -/
theorem root_six_budget_v50 (R : Root F) (hd : R.d=6)
    (t L : ℕ) (ht : R.h+R.j+R.g+t=R.k+1)
    (ht7 : t≤7) (hg : R.g≤t+1)
    (hl : 2*(R.h+R.j+R.g+L)+R.j*t+3*t≤4*R.k+2)
    (h17 : 17≤L) (hC : 4*t+2≤L)
    (hpay : R.h+11 < L+3*R.j) : False := by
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
    singleton_count_v50 hu hQ ht7 hbudget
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
  have h20 : L≤Z.card := by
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
  have h3 : ∀ T∈Y, 3≤(T∩V).card := by
    intro T ht
    obtain ⟨ha,hn⟩ := hYA T ht
    exact small_join_rank_bound_v50 h0 hZV hr (t:=t) (by omega)
      (trace_join_capacity_bound_v50 hu hQ hbudget hg (fun _ h=>Finset.mem_filter.mp h) ha hn)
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
  have hsumY : 3*Y.card + 3*R.j ≤ ∑ T∈Y,(T∩V).card := by
    have hp : ∀ T∈Y, 3 + (if V ⊆ T then 3 else 0) ≤ (T∩V).card := by
      intro T ht
      split
      · next h => rw [Finset.inter_eq_right.mpr h,hV]
      simpa using h3 T ht
    have hs := Finset.sum_le_sum hp
    rw [Finset.sum_add_distrib,←Finset.sum_filter] at hs
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hs
    unfold W at hw
    omega
  have he : (∑ B∈Y,(B∩V).card)+(∑ B∈Z,(B∩V).card) = ∑ B∈A,(B∩V).card :=
    Finset.sum_sdiff hZA
  have hlow := low_varying_budget_v50 R
  change (∑ B∈A,(B∩V).card)+2*R.h ≤ R.d*R.k+R.d+2 at hlow
  rw [hd] at hlow
  omega
#print axioms root_six_budget_v50

/-- Every middle branch at six varying labels excludes t=4,g=5. -/
theorem root_six_tight_v50 (R : Root F) (hd : R.d=6)
    (hj : 4≤R.j) (hj' : R.j≤6) (hg : R.g=5)
    (ht : R.h+R.j+R.g+4=R.k+1) : False := by
  have hh := root_near_saturation_v13 R (by omega)
  exact root_six_budget_v50 R hd 4 (R.h+6-R.j) ht (by decide) (by omega)
    (by omega) (by omega) (by omega) (by omega)
#print axioms root_six_tight_v50

theorem root_no_six_four_v50 (R : Root F) (hk : R.k=30) (hj : R.j=4)
    (hd : R.d=6) (hh : R.h=18) (hg : R.g=5) : False :=
  root_six_tight_v50 R hd (by omega) (by omega) hg (by omega)
#print axioms root_no_six_four_v50
end Frankl78
