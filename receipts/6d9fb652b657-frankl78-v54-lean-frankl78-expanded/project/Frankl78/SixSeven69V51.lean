import Frankl78.SmallFibreV51
import Frankl78.SmallScalarV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2400000

theorem root_six_seven_69_71_v51 (R : Root F) (hk : R.k=34 ∨ R.k=35)
    (hd : R.d=6 ∨ R.d=7) (hj : 10≤R.d+R.j) : False := by
  have hk0 : 34≤R.k := by omega
  have hk1 : R.k≤35 := by omega
  have hd0 : 6≤R.d := by omega
  have hd1 : R.d≤7 := by omega
  clear hk hd
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have hh := root_near_saturation_v13 R (by omega)
  have hg5 := root_g_ge_five R
  have ht2 := root_slack_two R t (by omega) hs
  have ht4 : 4≤R.j → 4≤t := fun h => root_slack_four_v16 R t h hs
  have ht9 : t≤9 := by omega
  have hj3 : 3≤R.j := by omega
  have hj9 : R.j≤9 := by omega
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
  have hp : (R.j+t≤12 → P.card≤t+20) ∧ P.card≤t+21 ∧
      (R.j+t≤11 → P.card≤2*R.j+3*t-6) := by
    by_cases hp : 3*t<P.card
    · have h0 : ∅∈A := Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩
      obtain ⟨s,m,r,hc⟩ := Low51.scalar hu h0 hQ hbudget hp
      exact small_scalar_v51 (j:=R.j) hc ht2 ht9 hj3 (by omega) hj9
    omega
  have h4p : R.j=4 → P.card≤4*t := by
    intro h
    have := source_unselected_count_v23 hbudget
    change P.card ≤ R.j*t at this
    rwa [h] at this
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
  have hbase : R.k+t ≤ Z.card+P.card := by
    clear hp h4p ht4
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
  have hhmax : R.h≤26 := by omega
  have hhmax6 : R.d=6 → R.h≤23 := by
    intro h6
    have := ht4 (by omega)
    omega
  have h13 : R.j+t≤13 := by omega
  obtain ⟨hp12,hp13,hp11⟩ := hp
  have hl11 : l≤11 := by
    have hg11 : R.g≤11 := by
      by_cases h6 : R.d=6
      · have := ht4 (by omega)
        omega
      omega
    exact max_le hg11 (by omega)
  have hl6 : R.d=6 → l≤10 := by
    intro h6
    have := ht4 (by omega)
    exact max_le (by omega) (by omega)
  have htail : R.d=6 → R.h=23 → 15≤Z.card := by
    intro h6 h23
    have := ht4 (by omega)
    have h4 : R.j=4 := by omega
    have hp := h4p h4
    omega
  have hz : 14≤Z.card := by
    by_cases h12 : R.j+t≤12
    · have := hp12 h12
      omega
    omega
  have hl7 : R.d=7 → 2*R.h≤Z.card+21 ∧ 4*l≤Z.card+17 ∧ (11≤l → 30≤Z.card ∧ R.h=20) := by
    intro h7
    have hp := hp11 (by omega)
    clear hp11 hp12 ht4 h4p hl6 htail hhmax6
    have hz' : 2*R.h ≤ Z.card+21 := by omega
    have hg11 : 11≤l → 30≤Z.card ∧ R.h=20 := by
      intro h
      unfold l at h
      omega
    refine ⟨hz',?_,hg11⟩
    by_cases h10 : R.g≤9
    · have h8 : t≤8 := by omega
      have h9 : l≤9 := max_le h10 (by omega)
      omega
    have h10 : 10≤R.g := by omega
    omega
  clear hp11 hp12 hp13 h4p hS hs ht4 ht9 ht2 hj3 hj9 hg5 hj hbase h13
  have hd : R.d=6 ∨ R.d=7 := by omega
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
  · have hl := hl6 hd
    have h23 := htail hd
    have hmax := hhmax6 hd
    clear hl6 hl7 hl11 htail hhmax6
    have hsix := tail_six_v50 R hsub hZU h0 hm hmx (by omega)
    have hsumY := Small51.balance h6 (w:=29) h0 hm hmx hr hjoin (by
      intro T hT
      have := hcap T hT
      exact Or.inl ⟨rfl,hz,by omega⟩)
    clear hl
    by_cases h' : R.h=23
    · have hl' := hupper 5 (by omega) (by omega)
      rw [hd] at hl'
      omega
    have hlow := hupper 6 (by omega) (by omega)
    rw [hd] at hlow
    omega
  obtain ⟨hzh,hzl,hl30⟩ := hl7 hd
  clear hl6 hl7 htail hhmax6
  have hlow := hupper 5 (by omega) (by omega)
  rw [hd] at hlow
  have hsharp : 22≤R.h ∨ 30≤Z.card →
      (∑ B∈A,(B∩V).card)+2*(R.h-8)+49 ≤ 7*R.k+1 := by
    intro h
    have hh' := hupper 0 (by omega) (by omega)
    rw [hd] at hh'
    exact hh'
  have hsumY := Small51.balance h6 (w:=32) h0 hm hmx hr hjoin (by
    intro T hT
    have := hcap T hT
    exact Or.inr (Or.inl ⟨rfl,by omega,by omega,by omega⟩))
  by_cases hm6 : M.card=6
  · have hsix := tail_six_v50 R hsub hZU h0 hm hmx hm6
    have hf : ∀ x∈M, freq A x≤R.k-7 := by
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
  have hrank : 50*Z.card ≤ 13*crownRankSum Z+45 := by omega
  clear hpair hcnt hstat hs6 h1
  by_cases hl : 11≤l
  · have hz30 := hl30 hl
    have := hsharp (Or.inr hz30.1)
    clear hl hl11 hl30 hzl
    omega
  have hsumY' := Small51.balance h6 (w:=34) h0 hm hmx hr hjoin (by
    intro T hT
    have := hcap T hT
    exact Or.inr (Or.inr ⟨rfl,by omega,by omega,by omega,by omega⟩))
  clear hl hl11 hl30 hzl hsumY
  by_cases h22 : 22≤R.h
  · have := hsharp (Or.inl h22)
    omega
  have h20 : R.h=20 ∨ R.h=21 := by omega
  rcases h20 with h20|h20
  · have hrank' : 70 ≤ crownRankSum Z := by omega
    by_cases hzz : Z.card=19
    · omega
    omega
  · have hrank' : 78 ≤ crownRankSum Z := by omega
    by_cases hzz : Z.card=21
    · omega
    omega

#print axioms root_six_seven_69_71_v51
end Frankl78
