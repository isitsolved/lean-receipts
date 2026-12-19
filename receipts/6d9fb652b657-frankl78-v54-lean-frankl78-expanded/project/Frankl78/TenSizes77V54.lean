import Frankl78.NineBalance75V53
import Frankl78.NineEight75V53
import Frankl78.NineTwo75V53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem ten_two_sizes_v54 (R : Root F) (hk : R.k=38) (hj : R.j=2) (_hd : R.d=10)
    (hh : 28≤R.h ∧ R.h≤29) {Y Z : Family α}
    (hy : Y=(lower F R.z).filter (fun T=>(T∩rootCommon F R.z).Nonempty))
    (hz : Z=lower F R.z \ Y) :
    34≤Z.card ∧ 5≤Y.card-R.g ∧
    (∀ T∈Y,(Y.filter (fun D=>D∩rootCommon F R.z=T∩rootCommon F R.z)).card≤7) ∧
    (∀ T∈Y,T∩rootCommon F R.z≠rootCommon F R.z →
      (Y.filter (fun D=>D∩rootCommon F R.z=T∩rootCommon F R.z)).card≤5) ∧ 35≤Z.card+29-R.h := by
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have ht2 := root_slack_two R t (by omega) hs
  have hg5 := root_g_ge_five R
  let J := rootCommon F R.z
  let A := lower F R.z
  let G := fullTrace A J
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
  let S := selected J Q
  let P := properUnselected A J Q
  have hc : ∀ q∈J, q≠R.z ∧ ∀ T∈upper F R.z, q∈T := by
    intro q hq
    exact ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
  have hbudget : ∀ q∈J, freq P q≤t := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hq
    change R.h+R.j+R.g+freq P q≤R.k+1 at h
    omega
  have hp : P.card ≤ J.card*t := source_unselected_count_v23 hbudget
  have hcJ : J.card=R.j := rfl
  rw [hcJ] at hp
  have hG : G.card=R.g := rfl
  have hS : S.card = R.j := by
    have hi := common_threshold_injective R.minimal.1 R.supportMinimal R.zActive J hc Q hQ
    exact (Finset.card_image_iff.mpr (fun i hI q hq => hi i hI q hq)).trans rfl
  have hA : A.card+R.h=77 := by
    have h := root_lower_card R
    change A.card+R.h=2*R.k+1 at h
    omega
  have hYA : ∀ B∈Y, B∈A ∧ (B∩J).Nonempty := by
    intro B hb
    rw [hy] at hb
    exact Finset.mem_filter.mp hb
  have hYA' : Y ⊆ A := fun _ h=>(hYA _ h).1
  have hZY : Z.card + Y.card = A.card := by rw [hz];exact Finset.card_sdiff_add_card_eq_card hYA'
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
  rw [hj] at hp
  refine ⟨by omega,?_,?_,?_,by omega⟩
  · obtain ⟨i,hi,j,hj',hne⟩ := Finset.one_lt_card.mp (show 1<J.card by omega)
    have h5 : 5≤(physicalSources A i).card := common_five_sources R.minimal R.supportMinimal R.k R.size
      (root_common_mem.mp hi).2.1 (hc i hi).1 (hc i hi).2
    have hGY : G ⊆ Y := by
      intro T hT
      obtain ⟨hT,hJ⟩ := Finset.mem_filter.mp hT
      rw [hy]
      exact Finset.mem_filter.mpr ⟨hT,⟨i,Finset.mem_inter.mpr ⟨hJ hi,hi⟩⟩⟩
    have hsub : physicalSources A i ⊆ (Y\G).image (fun T=>T.erase i) := by
      intro T hT
      obtain ⟨ha,hiT,hins⟩ := Finset.mem_filter.mp hT
      by_cases hn : (T∩J).Nonempty
      · have hY : T∈Y := by rw [hy];exact Finset.mem_filter.mpr ⟨ha,hn⟩
        exact Finset.mem_image.mpr ⟨T,Finset.mem_sdiff.mpr ⟨hY,fun h=>hiT
          ((Finset.mem_filter.mp h).2 hi)⟩,Finset.erase_eq_of_not_mem hiT⟩
      have hY : insert i T∈Y := by
        rw [hy]
        exact Finset.mem_filter.mpr ⟨hins,⟨i,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,hi⟩⟩⟩
      refine Finset.mem_image.mpr ⟨_,Finset.mem_sdiff.mpr ⟨hY,?_⟩,Finset.erase_insert hiT⟩
      intro h
      have hjT := (Finset.mem_filter.mp h).2 hj'
      exact hn ⟨j,Finset.mem_inter.mpr ⟨(Finset.mem_insert.mp hjT).resolve_left hne.symm,hj'⟩⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    have := Finset.card_sdiff_add_card_eq_card hGY
    omega
  · intro T hT
    exact trace_fibre_capacity_v50 hQ (t:=6) (fun i hi=>(hbudget i hi).trans (by omega))
      (by change G.card≤_;omega) hYA' (hYA _ hT).2
  intro T hT hne
  exact Nine51.proper75 hQ (t:=4) (fun i hi=>(hbudget i hi).trans (by omega)) hYA'
    (hYA _ hT).2 (fun h=>hne (Finset.inter_eq_right.mpr h))
#print axioms ten_two_sizes_v54
end Frankl78
