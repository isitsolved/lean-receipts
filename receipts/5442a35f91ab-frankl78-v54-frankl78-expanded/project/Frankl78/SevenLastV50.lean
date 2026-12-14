import Frankl78.Boundary63V50

/-! At slack two all singleton traces occur. Joining them successively
with the largest empty-trace member gives a large row on every trace.
Only the basic lower column cap is needed. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem large_trace_rows_v50 {A : Family α} {J M : Finset α}
    (hu : UC A) (hs : ∀ i∈J, ({i} : Finset α) ∈ occupied A J)
    (hm : M ∈ zeroTraceV50 A J) :
    2^J.card ≤ ((A \ zeroTraceV50 A J).filter (fun T => M ⊆ T)).card + 1 := by
  let Z := zeroTraceV50 A J
  let W := (A \ Z).filter (fun T => M ⊆ T)
  have hall : ∀ S : Finset α, S ⊆ J → ∃ B∈A, M ⊆ B ∧ traceOf J B = S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨M,(Finset.mem_filter.mp hm).1,Finset.Subset.refl _,(Finset.mem_filter.mp hm).2⟩
    | @insert i S hi ih =>
      intro h
      obtain ⟨B,hB,hMB,he⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) h)
      obtain ⟨U,hU,hu'⟩ := Finset.mem_image.mp (hs i (h (Finset.mem_insert_self i S)))
      refine ⟨U∪B,hu U hU B hB,Finset.Subset.trans hMB Finset.subset_union_right,?_⟩
      rw [trace_union,he,hu']
      ext z; simp
  have hsub : J.powerset ⊆ insert ∅ (occupied W J) := by
    intro S hS
    obtain ⟨B,hB,hMB,he⟩ := hall S (Finset.mem_powerset.mp hS)
    by_cases hn : S = ∅
    · exact Finset.mem_insert.mpr (Or.inl hn)
    have hnot : B∉Z := fun h => hn (he.symm.trans (Finset.mem_filter.mp h).2)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hB,hnot⟩,hMB⟩,he⟩))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hp : (occupied W J).card ≤ W.card := Finset.card_image_le
  rw [Finset.card_powerset] at hc
  change 2^J.card ≤ W.card + 1
  omega

theorem root_seven_last_v50 (R : Root F) (hk : R.k=31) (hj : R.j=3)
    (hd : R.d=7) (hh : R.h=22) (hg : R.g=5) : False := by
  let J := rootCommon F R.z
  let V := rootVarying F R.z
  let A := lower F R.z
  let Z := zeroTraceV50 A J
  let Y := A \ Z
  have ht : R.h+R.j+R.g+2=R.k+1 := by omega
  obtain ⟨hsub,hZU,h0,hgZ,hsize⟩ := root_empty_trace_data_v50 R 2 ht
  have h27 : 27≤Z.card := by
    change 2*R.k+1≤R.h+R.j+R.g+R.j*2+Z.card at hsize
    omega
  change Z ⊆ F at hsub
  change UC Z at hZU
  change ∅∈Z at h0
  have hV : V.card=7 := hd
  have hA : A.card=41 := by
    have h := root_lower_card R
    change A.card+R.h=2*R.k+1 at h
    omega
  have hZA : Z ⊆ A := Finset.filter_subset _ _
  have hZY : Y.card+Z.card=A.card := Finset.card_sdiff_add_card_eq_card hZA
  have hZV : ∀ B∈Z,B⊆V := fun _ hb _ hx => hgZ (mem_activeGround.mpr ⟨_,hb,hx⟩)
  have hr : ∀ B∈Z, B≠∅ → 3≤B.card := fun _ hb => root_nonempty_rank_three R (hsub hb)
  obtain ⟨M,hm,_,hmx⟩ := exists_join_bound hZU ∅ h0 Z (fun _ h=>h)
  have h6 := Rank50.tail_min_top R hsub hr hmx (by omega)
  have hMV := hZV M hm
  have hsumZ : 3*Z.card+20 ≤ ∑ B∈Z,(B∩V).card := by
    have heq : (∑ B∈Z,(B∩V).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hZV B hb)]
    rw [heq]
    obtain ⟨hcnt,he⟩ := Rank50.tail_stats h0 hr (show M∈Z from hm)
    by_cases hm6 : M.card=6
    · have hs := tail_six_v50 R hsub hZU h0 hm hmx hm6
      omega
    have hpair := Rank50.tail_pair R hsub hZU hm (by omega)
    have hs6 := integer_tangent_v49 (crownTriplesV22 Z).card 6
    have h1 : 1≤(Z.filter (fun B=>5≤B.card)).card :=
      Finset.card_pos.mpr ⟨M,Finset.mem_filter.mpr ⟨hm,by omega⟩⟩
    omega
  have hu : UC A := lower_UC R.minimal.1.1 R.z
  have h3 : ∀ T∈Y, 3≤(T∩V).card := by
    obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
    have hc : ∀ q∈J, q≠R.z ∧ ∀ T∈upper F R.z, q∈T :=
      fun _ hq => ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
    have hbudget : ∀ q∈J, freq (properUnselected A J Q) q≤4 := by
      intro q hq
      have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hq
      change R.h+R.j+R.g+freq (properUnselected A J Q) q≤R.k+1 at h
      omega
    intro T hT
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hT
    have hne : (T∩J).Nonempty := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨ha,Finset.not_nonempty_iff_eq_empty.mp h⟩)
    exact small_join_rank_v50 h0 hZV hr (by omega)
      (trace_join_capacity_v50 hu hQ hbudget hg.le
        (fun _ h=>⟨hZA h,Finset.not_nonempty_iff_eq_empty.mpr (Finset.mem_filter.mp h).2⟩) ha hne)
  let W := Y.filter (fun T => M ⊆ T)
  have hw : 7 ≤ W.card := by
    have hs := root_trace_singletons_v50 R (by omega) 2 ht (by decide)
    have h := large_trace_rows_v50 hu hs hm
    change 2^R.j ≤ W.card + 1 at h
    rw [hj] at h
    omega
  have hsumY : 3*Y.card + 21 ≤ ∑ T∈Y,(T∩V).card ∧
      (7 ≤ M.card → 3*Y.card + 28 ≤ ∑ T∈Y,(T∩V).card) := by
    have hsum (m : ℕ) (h : 3+m ≤ M.card) : 3*Y.card + m*7 ≤ ∑ T∈Y,(T∩V).card := by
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
  have hlow : (∑ B∈A,(B∩V).card) ≤ 168 ∧ (M.card=6 → (∑ B∈A,(B∩V).card) ≤ 158) := by
    have hcap : ∀ x∈V, freq A x ≤ 24 := by
      intro x hx
      have h := root_basic_lower_cap R hx
      change freq A x + R.d ≤ R.k at h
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

#print axioms root_seven_last_v50
end Frankl78
