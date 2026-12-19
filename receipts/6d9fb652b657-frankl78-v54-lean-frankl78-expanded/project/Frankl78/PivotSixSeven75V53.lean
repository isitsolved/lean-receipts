import Frankl78.PivotUpperV53
import Frankl78.SixSeven75V53
namespace Frankl78.Pivot52
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 9000000
theorem root_six_seven_75_v53 (R : Pivot52 F) (hk : R.base.k=37) (h26 : 26≤R.h)
    (hd : R.d=6 ∨ R.d=7) (hj : 10≤R.d+R.j) : False := by
  have hd0 : 6≤R.d := by omega
  have hd1 : R.d≤7 := by omega
  clear hd
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have hh : 2*R.d+6≤R.h := by omega
  have hg5 := root_g_ge_five R
  have ht2 := root_slack_two R t (by omega) hs
  have ht4 : 4≤R.j → 4≤t := fun h => root_slack_four_v16 R t h hs
  have ht9 : t≤11 := by omega
  have hj3 : 3≤R.j := by omega
  have hj9 : R.j≤11 := by omega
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
  have hzero : ∅∈A := Finset.mem_filter.mpr ⟨R.base.emptyMember,by simp⟩
  have hpair : ∀ i∈J, 5≤(physicalSources A i).card := by
    intro i hi
    exact common_five_sources R.base.minimal R.base.supportMinimal R.base.k R.base.size
      (root_common_mem.mp hi).2.1 (hc i hi).1 (hc i hi).2
  have hinj := common_threshold_injective R.base.minimal.1 R.base.supportMinimal R.zActive J hc Q hQ
  have hp := Low51.sharp75 hQ hinj hbudget hu hzero hpair hj3 (by change R.j+t≤15;omega) ht9
  let s := (Low51.singles A J).card
  change P.card≤3*t ∨ (R.j=4 ∧ P.card+6≤4*t ∧ 4≤s) ∨ (5≤R.j ∧ t=10 ∧ P.card≤31) at hp
  have hG : G.card = R.g := rfl
  have hS : S.card = R.j := by
    have hi := common_threshold_injective R.base.minimal.1 R.base.supportMinimal R.zActive J hc Q hQ
    exact (Finset.card_image_iff.mpr (fun i hI q hq => hi i hI q hq)).trans rfl
  have hA : A.card+R.h=2*R.base.k+1 := root_lower_card R
  have hYA : ∀ B∈Y, B∈A ∧ (B∩J).Nonempty := by
    intro B hb
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hb
    exact ⟨ha,Classical.byContradiction fun h=>hn (Finset.mem_filter.mpr ⟨ha,h⟩)⟩
  have hZA : Z ⊆ A := Finset.filter_subset _ _
  have hZY : Y.card + Z.card = A.card := Finset.card_sdiff_add_card_eq_card hZA
  let l := max R.g (t+1)
  have hbase : R.base.k+t ≤ Z.card+P.card := by
    clear hp ht4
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
  have hhmax : R.h≤28 := by omega
  have hhmax6 : R.d=6 → R.h≤25 := by
    intro h6
    have := ht4 (by omega)
    omega
  have hz : 10≤Z.card := by omega
  have hl6 : R.d=6 → l≤12 ∧ (Z.card≤13 → 15≤(Y.image (fun T=>T∩J)).card) ∧
      (Z.card≤16 → R.h≤20) := by
    intro h6
    have := ht4 (by omega)
    refine ⟨max_le (by omega) (by omega),fun h=>Low51.all_four_cost hu hzero J (by change 4≤s;omega),by omega⟩
  have hl7 : R.d=7 → 16≤Z.card ∧ l≤13 ∧ (11≤l → Z.card≤21 ∨ R.h=20 ∨ 29≤Z.card ∧ R.h≤22) ∧
      (l≤10 → 19≤Z.card → 2*R.h≤Z.card+23) ∧
      ((Z.card≤18 ∨ (11≤l ∧ Z.card≤21) ∨ (R.h=23 ∧ Z.card≤23)) →
        l≤11 ∧ (R.h=20 ∨ R.h=23 ∧ 23≤Z.card) ∧ 7≤(Y.image (fun T=>T∩J)).card) ∧
      (12≤l → 29≤Z.card ∧ R.h≤22) := by
    intro h7
    have ht10 : t≤10 := by omega
    clear hl6 hhmax6 hhmax hA hG hS hZY hz
    have hwide : 12≤l → 29≤Z.card ∧ R.h≤22 := by unfold l;omega
    refine ⟨by omega,max_le (by omega) (by omega),by unfold l;omega,by omega,?_,hwide⟩
    intro hx
    unfold l at hx
    refine ⟨by unfold l;omega,by omega,Low51.all_singles_cost hu hzero J ?_⟩
    change 3≤s
    by_cases hlt : 3≤s
    · exact hlt
    have hw := Low51.weighted hbudget
    change 2*P.card+2*(Low51.rich P J (Low51.singles A J)).card≤R.j*t+s*t at hw
    have := Nat.mul_le_mul_right t (show s≤2 by omega)
    have hj3' : R.j=3 := by omega
    rw [hj3'] at hw
    omega
  clear hp hS hs ht4 ht9 ht2 hj3 hj9 hg5 hj hbase
  have hd : R.d=6 ∨ R.d=7 := by omega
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
  have h5 : 5≤M.card := by
    by_contra! hn
    have h4 : M.card ≤ 4 := by omega
    have hs : Z ⊆ insert ∅ (M.powersetCard 3 ∪ M.powersetCard 4) := by
      intro A hA
      by_cases emp : A=∅
      · simp [emp]
      refine Finset.mem_insert.mpr (Or.inr ?_)
      have hm := hmx A hA
      have hcard := Finset.card_le_card hm
      have h3 := hr A hA emp
      by_cases he : A.card=3
      · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hm,he⟩)
      exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hm,by omega⟩)
    have hl := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    have hu := Finset.card_union_le (M.powersetCard 3) (M.powersetCard 4)
    rw [Finset.card_powersetCard,Finset.card_powersetCard] at hu
    interval_cases M.card <;> norm_num only [Nat.choose] at hu <;> omega
  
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
  have hupper := small_upper53 R hd1 (by omega) hZA hZV hr hz
  change (∑ B∈A,(B∩V).card)+2*(R.h-R.d-1)+R.d*R.d ≤ R.d*R.base.k+6 at hupper
  rw [hk] at hupper
  have hproj := projected_cap_v51 R hMV
  change (∑ B∈A,(B∩M).card)+(R.h-R.d-1)+M.card*R.d ≤ _ at hproj
  rw [hk] at hproj
  rcases hd with hd|hd
  · obtain ⟨hl,hI,htail⟩ := hl6 hd
    have hmax := hhmax6 hd
    clear hl6 hl7 hhmax6
    rw [hd] at hupper hproj
    by_cases hm5 : M.card=5
    · have hz12 : Z.card≤12 := by
        by_contra! h
        have := tail_min_top_v51 R.base hsub hr hmx (by omega)
        omega
      have hi := hI (by omega)
      have h19 := htail (by omega)
      have hc : (crownTriplesV22 Z).filter (fun A => A ⊆ M) = crownTriplesV22 Z :=
        Finset.filter_true_of_mem (fun A hA => hmx A (Finset.mem_filter.mp hA).1)
      have ht := triple_four_incidence_v49 (Rank50.inherited_four R.base hsub) M
      rw [hc,hm5] at ht
      change (crownTriplesV22 Z).card * 2 ≤ 10 at ht
      have hsumY := Wide53.balance h5 (w:=20) (b:=30) h0 hm hmx hr hjoin (by
        intro T hT
        exact Or.inl ⟨h5,hz,(hcap T hT).trans hl,rfl,rfl⟩)
      rw [hm5] at hproj
      omega
    have h6 : M.card=6 := by omega
    have hsix := tail_six_v50 R.base hsub hZU h0 hm hmx h6
    by_cases h13 : Z.card≤13
    · have hi := hI h13
      have h19 := htail (by omega)
      have hsumY := Wide53.balance h5 (w:=20) (b:=30) h0 hm hmx hr hjoin (by
        intro T hT
        exact Or.inl ⟨h5,hz,(hcap T hT).trans hl,rfl,rfl⟩)
      omega
    have hup := small_upper R hd1 (by omega) hZA hZV hr (by omega)
    change (∑ B∈A,(B∩V).card)+2*(R.h-R.d-1)+R.d*R.d ≤ R.d*R.base.k+4 at hup
    rw [hd,hk] at hup
    by_cases h16 : Z.card≤16
    · have h19 := htail h16
      have hsumY := Wide53.balance h5 (w:=28) (b:=0) h0 hm hmx hr hjoin (by
        intro T hT
        exact Or.inr (Or.inl ⟨h6.ge,by omega,(hcap T hT).trans hl,rfl,rfl⟩))
      rw [mul_zero,add_zero] at hsumY
      omega
    have hsumY := Wide53.balance h5 (w:=29) (b:=0) h0 hm hmx hr hjoin (by
      intro T hT
      exact Or.inr (Or.inr (Or.inl ⟨h6.ge,by omega,(hcap T hT).trans hl,rfl,rfl⟩)))
    rw [mul_zero,add_zero] at hsumY
    omega
  obtain ⟨hz16,hl13,hl11,hzh,hI,hl12⟩ := hl7 hd
  clear hl6 hl7 hhmax6 hupper
  have hupper := small_upper R hd1 (by omega) hZA hZV hr (by omega)
  change (∑ B∈A,(B∩V).card)+2*(R.h-R.d-1)+R.d*R.d ≤ R.d*R.base.k+4 at hupper
  rw [hk] at hupper
  have h6 := tail_min_top_v51 R.base hsub hr hmx (by omega)
  rw [hd] at hupper hproj
  by_cases hm6 : M.card=6
  · have hsix := tail_six_v50 R.base hsub hZU h0 hm hmx hm6
    have hsumY := Wide53.balance h5 (w:=30) (b:=0) h0 hm hmx hr hjoin (by
      intro T hT
      have := hcap T hT
      have hl : l≤11 ∨ 29≤Z.card := by
        by_cases hw : l≤11
        · exact Or.inl hw
        exact Or.inr (hl12 (by omega)).1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6,hz16,by omega,rfl,rfl⟩))))))
    rw [mul_zero,add_zero] at hsumY
    rw [hm6] at hproj
    omega
  have hpair := Rank50.tail_pair R.base hsub hZU hm (by omega)
  have hs6 := integer_tangent_v49 (crownTriplesV22 Z).card 6
  have h1 : 1≤(Z.filter (fun B=>5≤B.card)).card :=
    Finset.card_pos.mpr ⟨M,Finset.mem_filter.mpr ⟨hm,by omega⟩⟩
  have hrank : 50*Z.card ≤ 13*crownRankSum Z+45 := by omega
  clear hpair hcnt hstat hs6 h1
  by_cases hshort : Z.card≤18 ∨ (11≤l ∧ Z.card≤21) ∨ (R.h=23 ∧ Z.card≤23)
  · obtain ⟨hl,hx,hi⟩ := hI hshort
    have hsumY := Wide53.balance h5 (w:=27) (b:=40) h0 hm hmx hr hjoin (by
      intro T hT
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,hz16,(hcap T hT).trans hl,rfl,rfl⟩))))
    omega
  clear hI
  by_cases hl : 11≤l
  · rcases hl11 hl with h|h|h
    · omega
    · by_cases h29 : 29≤Z.card
      · have hsumY := Wide53.balance h5 (w:=32) (b:=0) h0 hm hmx hr hjoin (by
          intro T hT
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨by omega,h29,(hcap T hT).trans hl13,rfl,rfl⟩)))))
        rw [mul_zero,add_zero] at hsumY
        omega
      have hl : l≤11 := by
        by_cases hw : l≤11
        · exact hw
        exact False.elim (h29 (hl12 (by omega)).1)
      have hsumY := Wide53.balance h5 (w:=33) (b:=0) h0 hm hmx hr hjoin (by
        intro T hT
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by omega,Or.inr ⟨by omega,(hcap T hT).trans hl⟩,rfl,rfl⟩))))))
      rw [mul_zero,add_zero] at hsumY
      omega
    have hsumY := Wide53.balance h5 (w:=32) (b:=0) h0 hm hmx hr hjoin (by
      intro T hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by omega,h.1,(hcap T hT).trans hl13,rfl,rfl⟩)))))
    rw [mul_zero,add_zero] at hsumY
    have hlow := upper_cap_general_v51 R (by omega) hZA hZV hr (by omega) (by omega)
    change (∑ B∈A,(B∩V).card)+2*(R.h-R.d-1)+R.d*R.d ≤ _ at hlow
    rw [hd,hk] at hlow
    omega
  have hhZ := hzh (by omega) (by omega)
  have hsumY := Stronger51.balance h5 (w:=34) (b:=0) h0 hm hmx hr hjoin (by
    intro T hT
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega,by omega,(hcap T hT).trans (by omega),rfl,rfl⟩))))
  rw [mul_zero,add_zero] at hsumY
  by_cases h23 : 23≤R.h
  · have hlow := upper_cap_general_v51 R (by omega) hZA hZV hr (by omega) (by omega)
    change (∑ B∈A,(B∩V).card)+2*(R.h-R.d-1)+R.d*R.d ≤ _ at hlow
    rw [hd,hk] at hlow
    omega
  omega

#print axioms root_six_seven_75_v53
end Frankl78.Pivot52
