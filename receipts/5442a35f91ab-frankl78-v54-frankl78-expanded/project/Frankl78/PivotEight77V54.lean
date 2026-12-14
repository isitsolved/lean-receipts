import Frankl78.WideScalarV53
import Frankl78.PivotUpperV54
import Frankl78.EightScalarV54
import Frankl78.EightZeroV54
import Frankl78.EightUpperV54
import Frankl78.TinyJointV54
import Frankl78.WideScalarV54
import Frankl78.MissingCapV51
namespace Frankl78.Pivot52
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 7000000
theorem root_no_eight_77_v54 (R : Pivot52 F) (hk : R.base.k=38) (h26 : 26≤R.h) (hd : R.d=8)
    (hj : 2≤R.j) (hh25 : R.h≤29) : False := by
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
  have hA : A.card+R.h=77 := by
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
  have hbase : 38+t≤Z.card+P.card := by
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
  have hpair : ∀ i∈J, 5≤(physicalSources A i).card := by
    intro i hi
    exact common_five_sources R.base.minimal R.base.supportMinimal R.base.k R.base.size
      (root_common_mem.mp hi).2.1 (hc i hi).1 (hc i hi).2
  have hinj := common_threshold_injective R.base.minimal.1 R.base.supportMinimal R.zActive J hc Q hQ
  let s := (Low51.singles A J).card
  have hp' : (R.j=2 ∧ P.card≤2*t) ∨ (3≤R.j ∧ P.card≤3*t) ∨
      (R.j=4 ∧ P.card+6≤4*t ∧ 4≤s) := by
    by_cases hj2 : R.j=2
    · exact Or.inl ⟨hj2, hj2 ▸ hp⟩
    have hj3 : 3≤R.j := by omega
    have hx := Low51.sharp77 hQ hinj hbudget hu hzero hpair hj3
      (by change R.j+t≤16;omega) (by omega)
    change P.card≤3*t ∨ (R.j=4 ∧ P.card+6≤4*t ∧ 4≤s) ∨ (5≤R.j ∧ 10≤t ∧ P.card≤3*t+1) at hx
    omega
  clear hp
  have hz20 : 20≤Z.card := by omega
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
  have hsumZ : 4*Z.card + M.card ≤ (∑ B∈Z,(B∩M).card) + 13 := by
    have heq : (∑ B∈Z,(B∩M).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hmx B hb)]
    rw [heq]
    by_cases h : M.card=8
    · have := eight_zero_rank8_v54 R.base hsub hZU h0 hm h hz20
      omega
    by_cases h7 : M.card=7
    · have := seven_zero_rank_v54 R.base hsub hZU h0 hm h7 hz20
      omega
    obtain ⟨hcnt,he⟩ := Rank50.tail_stats h0 hr hm
    have := tail_six_v50 R.base hsub hZU h0 hm hmx (by omega)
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
  have he : (∑ B∈Y,(B∩M).card)+(∑ B∈Z,(B∩M).card) = ∑ B∈A,(B∩M).card :=
    Finset.sum_sdiff hZA
  have hcomp : (∑ B∈A,(B∩M).card) ≤ ∑ B∈A,(B∩V).card :=
    Finset.sum_le_sum (fun B _ => Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl B) hMV))
  let f := fun T : Finset α=>T∩J
  let I := Y.image f
  have hGY : G⊆Y := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card from lt_of_lt_of_le (by decide) hj)
    intro T hT
    obtain ⟨ha,hjT⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_sdiff.mpr ⟨ha,fun h => (Finset.mem_filter.mp h).2
      ⟨i,Finset.mem_inter.mpr ⟨hjT hi,hi⟩⟩⟩
  have hJ : J∈I := by
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<G.card by omega)
    exact Finset.mem_image.mpr ⟨T,hGY hT,Finset.inter_eq_right.mpr (Finset.mem_filter.mp hT).2⟩
  have hi : Y.card+l≤R.g+I.card*l := by
    have hf : ∀ B∈I, (Y.filter (fun T=>f T=B)).card + (if J=B then l else 0) ≤
        (if J=B then R.g else 0) + l := by
      intro B hB
      by_cases h : J=B
      · subst B
        have hsub : Y.filter (fun T=>f T=J)⊆G := by
          intro T hT
          obtain ⟨hT,he⟩ := Finset.mem_filter.mp hT
          exact Finset.mem_filter.mpr ⟨(hYA T hT).1,Finset.inter_eq_right.mp he⟩
        rw [if_pos rfl,if_pos rfl]
        exact Nat.add_le_add_right ((Finset.card_le_card hsub).trans hG.le) _
      rw [if_neg h,if_neg h,add_zero,zero_add]
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hB
      exact hcap T hT
    have hm : ∀ T∈Y,f T∈I := fun _ h=>Finset.mem_image_of_mem _ h
    have h := Finset.sum_le_sum hf
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hJ,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
      ←Finset.card_eq_sum_card_fiberwise hm] at h
    exact h
  have hs4 : 4≤s → 15≤I.card := Low51.all_four_cost hu hzero J
  have h77 : Y.card+Z.card+R.h=77 := by omega
  have h19 : R.h+R.j+R.g+t=39 := by omega
  have hI : 2≤I.card ∧ (29≤R.h → 3≤I.card) := by
    have hYe : Y=A.filter (fun B => (B∩J).Nonempty) := by
      apply Finset.Subset.antisymm (fun B h=>Finset.mem_filter.mpr (hYA B h))
      intro B h
      obtain ⟨ha,hn⟩ := Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨ha,fun hz=>(Finset.mem_filter.mp hz).2 hn⟩
    unfold I f
    rw [hYe]
    constructor
    · have hGY : G ⊆ Y := by
        obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
        intro T hT
        obtain ⟨ha,hjT⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_sdiff.mpr ⟨ha,fun h => (Finset.mem_filter.mp h).2
          ⟨i,Finset.mem_inter.mpr ⟨hjT hi,hi⟩⟩⟩
      have ht' : ∃ T∈S, T∈Y := by
        by_contra hnone
        have hs' : S ⊆ {M} := by
          intro T hT
          obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hT
          have hmT : T∈A := he ▸ (hQ i hi).1
          have hTz : T∈Z := by
            by_contra hn
            exact hnone ⟨T,hT,Finset.mem_sdiff.mpr ⟨hmT,hn⟩⟩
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
  have hs3 : 3≤s → 7≤I.card := Low51.all_singles_cost hu hzero J
  have hs2 : R.j=4 → 2≤s → 5≤I.card := by
    intro hj4 hs
    exact Wide54.cost5 hu hzero hQ hinj hj4 hs
      (fun T ht hn=>Finset.mem_sdiff.mpr ⟨ht,fun h=>(Finset.mem_filter.mp h).2 hn⟩) hJ
  have hw : 2*P.card≤R.j*t+s*t := by
    have h := Low51.weighted hbudget
    change 2*P.card+2*(Low51.rich P J (Low51.singles A J)).card≤R.j*t+s*t at h
    omega
  obtain ⟨w,hcase,hgoal⟩ := Eight54.pass77 (by omega) hh25 hj hg5 ht2 ht4 h19 hp' hbase h77 hs4
    hs3 hs2 (show l=max R.g (t+1) from rfl) hi hw hI.1 hI.2
  clear hp' ht4 hs4 hs3 hs2 hw hI hi hbase
  have hgoal' := hgoal M.card h6 h8
  have hsumY := Eight54.balance h6 (w:=w) h0 hm hmx hr hjoin
    (fun T hT=>hcase _ (hcap T hT))
  change w*Y.card+I.card*(10*M.card-w) ≤ 10*∑ T∈Y,(T∩M).card at hsumY
  have hlow : (∑ B∈A,(B∩M).card) ≤
      (if M.card=8 then 259-2*R.h-min (R.h-18) (Z.card-20)
      else if M.card=7 then 221-R.h else 193-R.h) := by
    by_cases hm8 : M.card=8
    · have hup := upper_bound54 R hd hh25 (by omega) hZA hZV hr hz20
      change (∑ B∈A,(B∩V).card)+2*(R.h-R.d-1)+R.d*R.d+
        min (R.h-18) (Z.card-20) ≤ R.d*R.base.k+1 at hup
      rw [hd,hk] at hup
      rw [if_pos hm8]
      omega
    rw [if_neg hm8]
    have hlo := projected_cap_v51 R hMV
    change (∑ B∈A,(B∩M).card)+(R.h-R.d-1)+M.card*R.d ≤ _ at hlo
    rw [hk,hd] at hlo
    by_cases hm7 : M.card=7
    · rw [if_pos hm7]
      rw [hm7] at hlo
      omega
    rw [if_neg hm7]
    rw [show M.card=6 by omega] at hlo
    omega
  omega


#print axioms root_no_eight_77_v54
end Frankl78.Pivot52
