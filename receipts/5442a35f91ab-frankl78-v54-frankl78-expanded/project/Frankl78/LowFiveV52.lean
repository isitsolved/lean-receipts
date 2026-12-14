import Frankl78.LowFiveSumV52
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem Low52.cover_data (R : Root F) (hj : 5≤R.j)
    (t : ℕ) (ht : R.h+R.j+R.g+t=R.k+1) :
    let V := rootVarying F R.z
    ∃ p c : ℕ, R.k+t ≤ p+(block F V).card ∧ p≤c*t ∧
      2^c ≤ (F.image (fun B=>B \ V)).card ∧
      (p≤3*t ∨ (p+6≤4*t ∧ (p+10≤4*t ∨ 2*p+8≤7*t)) ∨
        ∃ m, 5≤m ∧ m≤R.j ∧ p+m.choose 2+2*m.choose 3≤m*t) := by
  intro V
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
  have ha : P.card ≤ C.card*t := by
    have he := c.sum hbudget
    dsimp only at he
    unfold P A
    omega
  refine ⟨P.card,C.card,htot,ha,?_,hb⟩
  let I := F.image (fun T=>T \ V)
  have hi : C.powerset ⊆ occupied I C := by
    intro U hU
    obtain ⟨T,ht,he⟩ := Finset.mem_image.mp
      (Low51.occ_pure hu h0 (Finset.Subset.trans (Finset.mem_powerset.mp hU) c.pure))
    refine Finset.mem_image.mpr ⟨T \ V,Finset.mem_image.mpr
      ⟨T,(Finset.mem_filter.mp ht).1,rfl⟩,?_⟩
    rw [←he]
    ext i
    simp only [traceOf,Finset.mem_inter,Finset.mem_sdiff]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,fun hv=>(Finset.mem_sdiff.mp hv).2 (c.sub h.2)⟩,h.2⟩⟩
  rw [←Finset.card_powerset]
  exact (Finset.card_le_card hi).trans Finset.card_image_le

theorem root_no_five_end_v52 (R : Root F) (hn : 11≤(activeGround F).card)
    (hk : R.k≤38) (hd : R.d=5) : False := by
  let V := rootVarying F R.z
  let Z := Low52.block F V
  have hf := root_low_end_v51 R hn hk (by omega)
  have hg := root_g_ge_five R
  have hh := root_near_saturation_v13 R (by omega)
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  obtain ⟨p,c,hp,hc,hi,hb⟩ := Low52.cover_data R (by omega) t ht
  change R.k+t≤p+Z.card at hp
  have ht' : t=12 ∨ t=13 := by clear hb; omega
  have h9 : 9≤Z.card := by
    rcases hb with h|h|⟨m,hm,hj,h⟩
    · omega
    · omega
    have hm' : m≤6 := by omega
    interval_cases m <;> norm_num [Nat.choose] at h <;> omega
  clear hb
  have hsum := Low52.five_upper R hd h9
  have hs := R.size
  have huv : 3*2^c+2*Z.card ≤ R.k+9 := by
    unfold Z V
    omega
  have h3 : c≤3 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤c by omega)
    omega
  interval_cases c <;> norm_num at huv <;> omega

theorem root_no_low_75_v52 (R : Root F) (hn : 11≤(activeGround F).card)
    (hk : R.k≤37) : 6≤R.d := by
  by_contra! hd
  have h5 : R.d≠5 := root_no_five_end_v52 R hn (by omega)
  have := root_low_end_v51 R hn (by omega) (by omega)
  omega

#print axioms root_no_five_end_v52
#print axioms root_no_low_75_v52
end Frankl78
