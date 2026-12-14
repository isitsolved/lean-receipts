import Frankl78.TraceSevenV50
import Frankl78.Small29V50
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

/-- A large empty trace forces excess incidence. The largest empty-trace
member also belongs to every selected threshold after taking its union. -/
theorem root_no_seven_63_v50 (R : Root F) (hk : R.k=31) (hj : R.j=3)
    (hd : R.d=7) (hh : 20≤R.h) (hh' : R.h≤21) (hg : R.h+R.g≤27) : False := by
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
  have hg5 := root_g_ge_five R
  have hbudget : ∀ q∈J, freq P q≤29-R.h-R.g := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hq
    change R.h+R.j+R.g+freq P q≤R.k+1 at h
    omega
  have hp : P.card ≤ J.card*(29-R.h-R.g) := source_unselected_count_v23 hbudget
  have hcJ : J.card=3 := hj
  rw [hcJ] at hp
  have hG : G.card=R.g := rfl
  have hV : V.card = 7 := hd
  have hS : S.card = 3 := by
    have hi := common_threshold_injective R.minimal.1 R.supportMinimal R.zActive J hc Q hQ
    exact (Finset.card_image_iff.mpr (fun i hI q hq => hi i hI q hq)).trans hj
  have hA : A.card+R.h=63 := by
    have h := root_lower_card R
    change A.card+R.h=2*R.k+1 at h
    omega
  have hYA : ∀ B∈Y, B∈A ∧ (B∩J).Nonempty := by
    intro B hb
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hb
    exact ⟨ha,Classical.byContradiction fun h=>hn (Finset.mem_filter.mpr ⟨ha,h⟩)⟩
  have hZA : Z ⊆ A := Finset.filter_subset _ _
  have hZY : Y.card + Z.card = A.card := Finset.card_sdiff_add_card_eq_card hZA
  have h20 : 23≤Z.card ∧ (R.h=21 → 25≤Z.card) ∧ (R.g=7 → 27≤Z.card) := by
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
  obtain ⟨M,hm,_,hmx⟩ := exists_join_bound hZU ∅ h0 Z (fun _ h=>h)
  have h6 := Rank50.tail_min_top R hsub hr hmx (by omega)
  have hMV := hZV M hm
  have hsumZ : (7 ≤ M.card → 3*Z.card+16 ≤ (∑ B∈Z,(B∩V).card) ∧ (R.h=21 → 3*Z.card+17 ≤ (∑ B∈Z,(B∩V).card))) ∧
      (M.card=6 → 4*Z.card ≤ (∑ B∈Z,(B∩V).card)+6) := by
    have heq : (∑ B∈Z,(B∩V).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hZV B hb)]
    rw [heq]
    obtain ⟨hcnt,he⟩ := Rank50.tail_stats h0 hr hm
    by_cases hm6 : M.card=6
    · have hs := tail_six_v50 R hsub hZU h0 hm hmx hm6
      omega
    have hpair := Rank50.tail_pair R hsub hZU hm (by omega)
    have hs := integer_tangent_v49 (crownTriplesV22 Z).card 4
    have hs6 := integer_tangent_v49 (crownTriplesV22 Z).card 6
    omega
  have h3 : ∀ T∈Y, 3≤(T∩V).card := by
    intro T ht
    obtain ⟨ha,hn⟩ := hYA T ht
    by_cases h7 : R.g=7
    · exact small_join_rank_bound_v50 h0 hZV hr (t:=6) (by omega)
        (trace_join_capacity_bound_v50 hu hQ (fun i hi=> by change freq P i ≤ 6; have := hbudget i hi; omega)
          (by change G.card ≤ 7; omega) (fun _ h=>Finset.mem_filter.mp h) ha hn)
    exact small_join_rank_seven_v50 h0 hZV hr (by omega)
      (trace_join_capacity_seven_v50 hu hQ (fun i hi=> by change freq P i ≤ 5; have := hbudget i hi; omega)
        (by change G.card ≤ 6; omega) (fun _ h=>Finset.mem_filter.mp h) ha hn)
  let W := Y.filter (fun T => M ⊆ T)
  have hw : 3 ≤ W.card := by
    obtain ⟨U,hU⟩ := Finset.card_pos.mp (show 0<G.card by omega)
    obtain ⟨ha,hjU⟩ := Finset.mem_filter.mp hU
    have h' : U∪M∈G := Finset.mem_filter.mpr
      ⟨hu U ha M (hZA hm),Finset.Subset.trans hjU Finset.subset_union_left⟩
    have hn : U∪M ∉ S := fun h => Finset.disjoint_left.mp (selected_full_disjoint hQ) h h'
    have hs : insert (U∪M) S ⊆ insert M W := by
      intro B hb
      have hb' : B∈A ∧ M⊆B := by
        rcases Finset.mem_insert.mp hb with rfl|h
        · exact ⟨(Finset.mem_filter.mp h').1,Finset.subset_union_right⟩
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
        exact ⟨(hQ q hq).1,(hQ q hq).2.2 M (hZA hm)
          (fun h => (Finset.mem_filter.mp hm).2 ⟨q,Finset.mem_inter.mpr ⟨h,hq⟩⟩)⟩
      by_cases hz : B∈Z
      · exact Finset.mem_insert.mpr (Or.inl (Finset.Subset.antisymm (hmx B hz) hb'.2))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hb'.1,hz⟩,hb'.2⟩))
    have hh := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    rw [Finset.card_insert_of_not_mem hn] at hh
    omega
  have hsumY : 3*Y.card + 9 ≤ ∑ T∈Y,(T∩V).card ∧
      (7 ≤ M.card → 3*Y.card + 12 ≤ ∑ T∈Y,(T∩V).card) := by
    have hsum (m : ℕ) (h : 3+m ≤ M.card) : 3*Y.card + m*3 ≤ ∑ T∈Y,(T∩V).card := by
      have hrow : ∀ T∈Y, 3 + (if M ⊆ T then m else 0) ≤ (T∩V).card := by
        intro T ht
        split
        · next hmt => exact h.trans (Finset.card_le_card (Finset.subset_inter hmt hMV))
        simpa using h3 T ht
      have hs := Finset.sum_le_sum hrow
      rw [Finset.sum_add_distrib,←Finset.sum_filter] at hs
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hs
      have hle := Nat.mul_le_mul_right m hw
      unfold W at hle
      rw [Nat.mul_comm m, Nat.mul_comm 3 Y.card]
      omega
    exact ⟨hsum 3 (by omega),fun h=>hsum 4 (by omega)⟩
  have he : (∑ B∈Y,(B∩V).card)+(∑ B∈Z,(B∩V).card) = ∑ B∈A,(B∩V).card :=
    Finset.sum_sdiff hZA
  have hlow : (∑ B∈A,(B∩V).card) ≤ 154 ∧ (M.card=6 → (∑ B∈A,(B∩V).card) ≤ 153) := by
    obtain ⟨u,hU,δ,hδ,hmax,hlo,hhi⟩ := root_residual_offsets R (s:=R.h-14)
      (by omega) (by omega) (by omega)
    have hcap : ∀ x∈V, freq A x ≤ 22 := by
      intro x hx
      have h := hmax x hx
      unfold A
      omega
    have hsum := Finset.sum_le_sum hcap
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hV] at hsum
    have hf : (∑ B∈A,(B∩V).card) = ∑ x∈V, freq A x := by
      rw [←incidence_sum_v17]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.inter_comm]
      rfl
    rw [hf]
    refine ⟨by omega,?_⟩
    intro h6'
    obtain ⟨x,hx,hxm⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hMV, by intro h; rw [h] at h6'; omega⟩)
    have hcol : column A x ⊆ Y := by
      intro B hb
      obtain ⟨ha,hxB⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_sdiff.mpr ⟨ha,fun hz=> hxm (hmx B hz hxB)⟩
    have hf' : freq A x ≤ Y.card := Finset.card_le_card hcol
    have hsum' := Finset.sum_le_sum (s:=V.erase x) (fun i hi => hcap i (Finset.mem_erase.mp hi).2)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsum'
    have hm' := Finset.sum_erase_add V (freq A) hx
    have hc := Finset.card_erase_add_one hx
    omega
  omega

#print axioms root_no_seven_63_v50
end Frankl78
