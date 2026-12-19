import Frankl78.PivotV52
import Frankl78.Eight73V51
namespace Frankl78.Pivot52
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 5000000
theorem root_no_eight_73_v51 (R : Pivot52 F) (hk : R.base.k=36) (h27 : R.h=27) (hd : R.d=8)
    (hj : 2≤R.j) (hh25 : R.h≤27) : False := by
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have hh : 2*R.d+6≤R.h := by omega
  have ht2 := root_slack_two R t hj hs
  have ht4 : 4≤R.j → 4≤t := fun h => root_slack_four_v16 R t h hs
  have hg5 := root_g_ge_five R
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
  have hcJ : J.card=R.j := rfl
  rw [hcJ] at hp
  have hG : G.card=R.g := rfl
  have hV : V.card = 8 := hd
  have hS : S.card = R.j := by
    have hi := common_threshold_injective R.base.minimal.1 R.base.supportMinimal R.zActive J hc Q hQ
    exact (Finset.card_image_iff.mpr (fun i hI q hq => hi i hI q hq)).trans rfl
  have hA : A.card+R.h=73 := by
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
  have hzero : ∅∈A := Finset.mem_filter.mpr ⟨R.base.emptyMember,by simp⟩
  have hlowZ : (R.j=2 ∧ 36≤Z.card+t) ∨ (3≤R.j ∧ 2*R.h+2*R.g≤Z.card+32) := by
    by_cases hj2 : R.j=2
    · rw [hj2] at hp
      exact Or.inl ⟨hj2,by omega⟩
    have hp' : P.card≤2*R.j+3*t-6 := by
      by_cases hp' : 3*t<P.card
      · obtain ⟨s,m,r,hc⟩ := Low51.scalar hu hzero hQ hbudget hp'
        have ht' : t≤10 := by omega
        have h := Low51.six_seven_scalar (j:=R.j) hc ht2 ht' (by omega) (by omega) (by omega)
        exact h.2.2.1 (by omega)
      omega
    exact Or.inr ⟨by omega,by omega⟩
  obtain ⟨hZlo,hl,hshort,hw⟩ := Eight51.pass73 (h:=R.h) (j:=R.j) (g:=R.g)
    (t:=t) (z:=Z.card) (by omega) hh25 hj hg5 ht2 (by omega) hlowZ
  have hseven : Z.card≤23 → 7≤(Y.image (fun T=>T∩J)).card := by
    intro h23
    apply Low51.all_singles_cost hu hzero
    by_contra! h
    have h2 := Low51.weighted hbudget
    change 2*P.card+2*(Low51.rich P J (Low51.singles A J)).card ≤
      R.j*t+(Low51.singles A J).card*t at h2
    have := Nat.mul_le_mul_right t (show (Low51.singles A J).card≤2 by omega)
    have hj10 : R.j≤10 := by omega
    interval_cases R.j <;> omega
  clear ht4 ht2 hp hbase hlowZ hs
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
  have h8 : M.card ≤ 8 := (Finset.card_le_card hMV).trans hV.le
  have h36 : Z.card ≤ 46 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
    have hGY : G ⊆ Y := by
      intro T hT
      obtain ⟨ha,hjT⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_sdiff.mpr ⟨ha,fun h => (Finset.mem_filter.mp h).2
        ⟨i,Finset.mem_inter.mpr ⟨hjT hi,hi⟩⟩⟩
    have := Finset.card_le_card hGY
    omega
  have hsumZ : 4*Z.card ≤ (∑ B∈Z,(B∩M).card) + (if M.card=8 then 5 else 16-M.card) := by
    have heq : (∑ B∈Z,(B∩M).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hmx B hb)]
    rw [heq]
    by_cases h : M.card=8
    · rw [if_pos h]
      exact eight_zero_rank_v51 R.base hsub hZU h0 hm h hZlo
    rw [if_neg h]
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
  have hsmall : R.j=2 → I.card≤4 := by
    intro hj2
    have hs : I⊆J.powerset := by
      intro S hS
      obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    have h := Finset.card_le_card hs
    rw [Finset.card_powerset,hcJ,hj2] at h
    exact h
  have he : (∑ B∈Y,(B∩M).card)+(∑ B∈Z,(B∩M).card) = ∑ B∈A,(B∩M).card :=
    Finset.sum_sdiff hZA
  have hlow := projected_cap_v51 R hMV
  change (∑ B∈A,(B∩M).card)+(R.h-R.d-1)+M.card*R.d ≤ _ at hlow
  rw [hk,hd] at hlow
  have hcardI : I.card≤Y.card := Finset.card_image_le
  by_cases h23 : Z.card≤23
  · obtain ⟨hh22,hl8⟩ := hshort h23
    have hi : 7≤I.card := hseven h23
    have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), (7:ℕ)) + 2*M.card ≤
        2*(∑ T∈Y.filter (fun D=>proj D=S),(T∩M).card) + 8 := by
      intro S hS
      obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
      let W := Y.filter (fun D=>proj D=proj X)
      have hc : W.card≤8 := (hcap X hX).trans hl8
      let e := min 4 (8-W.card)
      have hjoin' : ∀ T∈W,∀ B∈Z,B∪T∈W := by
        intro T ht' B hb
        obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht'
        obtain ⟨hmem,heq⟩ := hjoin T hy B hb
        exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
      have h := Eight51.improved_fibre h6 (e:=e) (Y:=W) (Z:=Z) (by unfold e; omega)
        (by unfold e; omega) hZlo (by omega) h0 hm hmx hr hjoin'
        ⟨X,Finset.mem_filter.mpr ⟨hX,rfl⟩⟩
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      unfold e W at *
      omega
    have hsumY := Finset.sum_le_sum hf
    simp only [Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to hproj,
      ←Finset.mul_sum] at hsumY
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsumY
    have hcapV := upper_cap_slack_v51 R 5 (by omega) hZA hZV hr (by omega) (by omega)
    change (∑ B∈A,(B∩V).card) + 2*(R.h-R.d-1)+R.d*R.d ≤ _ at hcapV
    rw [hd,hk] at hcapV
    have hc' : (∑ B∈A,(B∩M).card) ≤ ∑ B∈A,(B∩V).card :=
      Finset.sum_le_sum (fun B _=> Finset.card_le_card
        (Finset.inter_subset_inter (Finset.Subset.refl B) hMV))
    interval_cases M.card <;> norm_num at hsumZ hsumY hlow <;> omega
  obtain ⟨e,u,he4,hu5,huZ,hZhi,hlz,hcases,h25,h27,h24⟩ := hw (by omega)
  clear hshort hseven hw
  have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), (4:ℕ)) + M.card + e ≤
      (∑ T∈Y.filter (fun D=>proj D=S),(T∩M).card) + 8 := by
    intro S hS
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
    have hcap' : (Y.filter (fun D=>proj D=proj X)).card≤max R.g (t+1) := hcap X hX
    have hnew : 4*(Y.filter (fun D=>proj D=proj X)).card+4*e≤Z.card+13 := by omega
    apply Eight51.improved_fibre h6 he4 hnew hZlo (hcap'.trans hl) h0 hm hmx hr _
    · exact ⟨X,Finset.mem_filter.mpr ⟨hX,rfl⟩⟩
    intro T ht' B hb
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht'
    obtain ⟨hmem,heq⟩ := hjoin T hy B hb
    exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
  have hsumY := Finset.sum_le_sum hf
  simp only [Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to hproj] at hsumY
  simp only [
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsumY
  clear hlz hl
  by_cases hm8 : M.card=8
  · clear hsmall hcases h25 h27
    have hbudget' := upper_bound R u hu5 hd hh25 (by omega) hZA hZV hr hZhi huZ
    change (∑ B∈A,(B∩V).card) + 2*(R.h-R.d-1)+R.d*R.d+u ≤ _ at hbudget'
    rw [hd,hk,←Finset.eq_of_subset_of_card_le hMV (by omega)] at hbudget'
    rw [hm8] at hsumY
    rw [if_pos hm8] at hsumZ
    have := Nat.mul_le_mul_right e hI.1
    omega
  clear h24 hu5 huZ
  have hm67 : M.card=6 ∨ M.card=7 := by omega
  rw [if_neg hm8] at hsumZ
  rcases hcases with ⟨he0,hh22,hj2⟩|he1
  · have := hsmall hj2
    rcases hm67 with hm'|hm' <;> rw [hm',he0,mul_zero] at hsumY <;> rw [hm'] at hlow <;> omega
  have hmul := Nat.mul_le_mul_left I.card he1
  have hmul2 := Nat.mul_le_mul_right e hI.1
  have hmul' := Nat.mul_le_mul_left (I.card-2) he1
  simp only [Nat.sub_mul, Nat.mul_one] at hmul'
  rcases hm67 with hm'|hm' <;> rw [hm'] at hlow hsumY <;> omega


#print axioms root_no_eight_73_v51
end Frankl78.Pivot52
