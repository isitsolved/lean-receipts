import Frankl78.LowFourProjectedV52
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3500000

theorem Low52.four_terminal (R : Root F) (hk : R.k=38) (hh : R.h=13)
    (hg : R.g=5) (hj : R.j=6) (hd : R.d=4) : False := by
  let V := rootVarying F R.z
  have hv : V.card=4 := hd
  let t : ℕ := 15
  have ht : R.h+R.j+R.g+t=R.k+1 := by unfold t;omega
  let J := rootCommon F R.z
  let A := lower F R.z
  let Z := block F V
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
  have hS : S.card ≤ R.j := Finset.card_image_le
  have hG : G.card = R.g := rfl
  have hsub : A ⊆ ((G ∪ S) ∪ P) ∪ Z := by
    intro T htA
    by_cases hJ : J ⊆ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htA,hJ⟩)))
    by_cases hs : T ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
    by_cases hne : (T ∩ J).Nonempty
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨htA,hne,hJ,hs⟩))
    apply Finset.mem_union_right
    obtain ⟨hf,hz⟩ := Finset.mem_filter.mp htA
    have htv : T ⊆ V := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e => hz (e ▸ hx),crown_member_ground hf hx⟩,?_⟩
      exact fun hj => hne ⟨x,Finset.mem_inter.mpr ⟨hx,hj⟩⟩
    exact Finset.mem_filter.mpr ⟨hf,htv⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (G ∪ S) P
  have h3 := Finset.card_union_le G S
  have hl : A.card + R.h = 2*R.k+1 := root_lower_card R
  have htot : R.k+t ≤ P.card+Z.card := by omega
  have hu : UC A := lower_UC R.minimal.1.1 R.z
  have h0 : ∅∈A := Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩
  have hpair : ∀ i∈J, 5≤(physicalSources A i).card := by
    intro i hi
    exact common_five_sources R.minimal R.supportMinimal R.k R.size
      (root_common_mem.mp hi).2.1 (hc i hi).1 (hc i hi).2
  have hinj := common_threshold_injective R.minimal.1 R.supportMinimal R.zActive J hc Q hQ
  have hb := Low51.cover_bound hQ hinj hbudget hu h0 hpair (show 5≤R.j by omega)
  obtain ⟨C,c⟩ := Low51.exists_cover hQ hinj
  have hz4 : Z.card≤4 := by
    let D := (crownTriplesV22 F).filter (fun T=>T⊆V)
    have hle : D.card≤2 := no_three_in_four_v49 R hv
    have hi : Z⊆insert ∅ (insert V D) := by
      intro T ht
      obtain ⟨hf,hs⟩ := Finset.mem_filter.mp ht
      by_cases he : T=∅
      · exact Finset.mem_insert.mpr (Or.inl he)
      have h3 := root_nonempty_rank_three R hf he
      apply Finset.mem_insert_of_mem
      by_cases h : V.card≤T.card
      · exact Finset.mem_insert.mpr (Or.inl (Finset.eq_of_subset_of_card_le hs h))
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hf,by omega⟩,hs⟩)
    have h1 := (Finset.card_le_card hi).trans (Finset.card_insert_le _ _)
    have h2 := Finset.card_insert_le V D
    omega
  have hp : 49≤P.card := by unfold t at htot;clear hb;omega
  change P.card≤3*t ∨ (P.card+6≤4*t ∧ (P.card+10≤4*t ∨ 2*P.card+8≤7*t)) ∨
      ∃ m, 5≤m ∧ m≤J.card ∧ P.card+m.choose 2+2*m.choose 3≤m*t at hb
  change J.card=6 at hj
  have hp' : P.card≤50 := by
    unfold t at hb
    rcases hb with h|h|⟨m,hm,hm',h⟩
    · omega
    · omega
    have hm6 : m≤6 := by omega
    interval_cases m <;> norm_num [Nat.choose] at h <;> omega
  clear hb
  have hz3 : 3≤Z.card := by unfold t at htot;omega
  have hmass : P.card + (Low51.many P C 2).card + (Low51.many P C 3).card ≤ C.card*15 :=
    c.sum hbudget
  have hC : C.card=4 := by
    have hu := Finset.card_le_card c.sub
    change C.card≤J.card at hu
    by_contra! hn
    have h5 : 5≤C.card := by omega
    have h6 : C.card≤6 := by omega
    have he : P.card+C.card.choose 2+2*C.card.choose 3 ≤ C.card*15 :=
      c.large hbudget (lower_UC R.minimal.1.1 R.z) h0 h5
    interval_cases C.card <;> norm_num [Nat.choose] at he <;> omega
  let Y := P \ Low51.many P C 2
  have hY : Y.card+(Low51.many P C 2).card=P.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hyp : Y⊆P := Finset.sdiff_subset
  apply four_conflict R hk hh hj hd hz3 c.sub hC c.pure
    (Finset.Subset.trans hyp (Finset.filter_subset _ _)) (by omega)
  · intro T ht
    have hn := Finset.card_pos.mpr (c.hit T (hyp ht))
    have hlt : ¬2≤(T∩C).card :=
      fun h=>(Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨hyp ht,h⟩)
    omega
  · exact fun _ hi=>(freq_mono hyp _).trans (hbudget _ hi)

/-- No root with at least eleven active coordinates has fewer than
six varying coordinates throughout the entire 78-member range. -/
theorem root_no_low_77_v52 (R : Root F) (hn : 11≤(activeGround F).card)
    (hk : R.k≤38) : 6≤R.d := by
  by_contra! hd
  have h5 : R.d≠5 := root_no_five_end_v52 R hn hk
  have := root_low_end_v51 R hn hk (by omega)
  exact Low52.four_terminal R (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms Low52.four_terminal
#print axioms root_no_low_77_v52
end Frankl78
