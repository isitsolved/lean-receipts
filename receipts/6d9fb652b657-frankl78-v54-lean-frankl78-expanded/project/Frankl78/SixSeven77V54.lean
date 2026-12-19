import Frankl78.WidestFibreV54
import Frankl78.TinyJointV54
import Frankl78.Rows77V54
import Frankl78.SmallUpperV54
import Frankl78.SmallUpperV53
import Frankl78.SmallUpperV51
import Frankl78.WideScalarV53
import Frankl78.MissingCapV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4800000

theorem root_six_seven_77_v54 (R : Root F) (hk : R.k=38)
    (hd : R.d=6 ∨ R.d=7) (hj : 10≤R.d+R.j) : False := by
  have hd0 : 6≤R.d := by omega
  have hd1 : R.d≤7 := by omega
  clear hd
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have hh := root_near_saturation_v13 R (by omega)
  have hg5 := root_g_ge_five R
  have ht2 := root_slack_two R t (by omega) hs
  have ht4 : 4≤R.j → 4≤t := fun h => root_slack_four_v16 R t h hs
  have ht9 : t≤12 := by omega
  have hj3 : 3≤R.j := by omega
  have hj9 : R.j≤12 := by omega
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
  have hzero : ∅∈A := Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩
  have hpair : ∀ i∈J, 5≤(physicalSources A i).card := by
    intro i hi
    exact common_five_sources R.minimal R.supportMinimal R.k R.size
      (root_common_mem.mp hi).2.1 (hc i hi).1 (hc i hi).2
  have hinj := common_threshold_injective R.minimal.1 R.supportMinimal R.zActive J hc Q hQ
  have hp := Low51.sharp77 hQ hinj hbudget hu hzero hpair hj3 (by change R.j+t≤16;omega) ht9
  let s := (Low51.singles A J).card
  change P.card≤3*t ∨ (R.j=4 ∧ P.card+6≤4*t ∧ 4≤s) ∨ (5≤R.j ∧ 10≤t ∧ P.card≤3*t+1) at hp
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
  have hhmax : R.h≤29 := by omega
  have hz : 8≤Z.card := by omega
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
  let f := fun T : Finset α=>T∩J
  let I := Y.image f
  have hGY : G⊆Y := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card from lt_of_lt_of_le (by decide) hj3)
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
  rw [hk] at hbase
  clear hS hs ht9 hj9
  have hproj := projected_cap_v51 R hMV
  change (∑ B∈A,(B∩M).card)+(R.h-R.d-1)+M.card*R.d ≤ _ at hproj
  rw [hk] at hproj
  have hupper : 12≤Z.card → (∑ B∈A,(B∩V).card)+2*(R.h-R.d-1)+R.d*R.d ≤ R.d*38+4 := by
    intro h12
    have h := Stronger51.small_upper R hd1 (by omega) hZA hZV hr h12
    rw [hk] at h
    exact h
  rcases hd with hd|hd
  · obtain ⟨_,hh26,hl,htiny,h14,h17⟩ := Wide54.rows6 (by omega) (by omega) hg5
      (ht4 (by omega)) h19 hp hbase h77 hs4 rfl hi
    clear hp h19 ht4 ht2 hs4 hi hbase
    rw [hd] at hproj hupper
    by_cases h13 : Z.card≤13
    · obtain ⟨hj4,hi,hg⟩ := htiny h13
      have hcap9 : ∀ T∈Y,(Y.filter (fun D=>D∩J=T∩J)).card≤9 :=
        fun T hT=>Wide54.cap9 R hk (by omega) hj4 ⟨hg5,hg⟩ (show Y⊆A from Finset.sdiff_subset)
          (fun U hU=>(hYA U hU).2) hi hT
      by_cases hm5 : M.card=5
      · have hc : (crownTriplesV22 Z).filter (fun A => A ⊆ M) = crownTriplesV22 Z :=
          Finset.filter_true_of_mem (fun A hA => hmx A (Finset.mem_filter.mp hA).1)
        have ht := triple_four_incidence_v49 (Rank50.inherited_four R hsub) M
        rw [hc,hm5] at ht
        change (crownTriplesV22 Z).card * 2 ≤ 10 at ht
        rw [hm5] at hproj
        have hsumY := Wide54.balance h5 (w:=200) (b:=300) h0 hm hmx hr hjoin (by
          intro T hT
          have := hcap9 T hT
          exact Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩)
        change 200*Y.card+I.card*300≤100*∑ T∈Y,(T∩M).card at hsumY
        omega
      have h6 : M.card=6 := by omega
      have hsix := tail_six_v50 R hsub hZU h0 hm hmx h6
      have hup := Wide54.small_upper R hd1 (by omega) hZA hZV hr hz
      change (∑ B∈A,(B∩V).card)+2*(R.h-R.d-1)+R.d*R.d ≤ R.d*R.k+6 at hup
      rw [hd,hk] at hup
      have hsumY := Wide54.balance h5 (w:=200) (b:=400) h0 hm hmx hr hjoin (by
        intro T hT
        have := hcap9 T hT
        exact Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩))
      change 200*Y.card+I.card*400≤100*∑ T∈Y,(T∩M).card at hsumY
      omega
    have h6 : M.card=6 := by have := tail_min_top_v51 R hsub hr hmx (by omega);omega
    have hsix := tail_six_v50 R hsub hZU h0 hm hmx h6
    have hup := hupper (by omega)
    by_cases hz14 : Z.card=14
    · have hi := h14 hz14
      have hsumY := Wide54.balance h5 (w:=240) (b:=360) h0 hm hmx hr hjoin (by
        intro T hT
        have := hcap T hT
        exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩)))
      change 240*Y.card+I.card*360≤100*∑ T∈Y,(T∩M).card at hsumY
      omega
    by_cases hz17 : Z.card≤17
    · have hi := h17 hz17
      have hsumY := Wide54.balance h5 (w:=260) (b:=200) h0 hm hmx hr hjoin (by
        intro T hT
        have := hcap T hT
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩))))
      change 260*Y.card+I.card*200≤100*∑ T∈Y,(T∩M).card at hsumY
      omega
    have hsumY := Wide54.balance h5 (w:=290) (b:=0) h0 hm hmx hr hjoin (by
      intro T hT
      have := hcap T hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩)))))
    change 290*Y.card+I.card*0≤100*∑ T∈Y,(T∩M).card at hsumY
    omega
  have hs3 : 3≤s → 7≤I.card := Low51.all_singles_cost hu hzero J
  have hs2 : R.j=4 → 2≤s → 5≤I.card := by
    intro hj4 hs
    exact Wide54.cost5 hu hzero hQ hinj hj4 hs
      (fun T ht hn=>Finset.mem_sdiff.mpr ⟨ht,fun h=>(Finset.mem_filter.mp h).2 hn⟩) hJ
  have hw : 2*P.card≤R.j*t+s*t := by
    have h := Low51.weighted hbudget
    change 2*P.card+2*(Low51.rich P J (Low51.singles A J)).card≤R.j*t+s*t at h
    omega
  obtain ⟨hz14,_,hl14,hl12,htiny,h17,h28,h22,h19',hzh⟩ :=
    Wide54.rows7 (by omega) hj3 hg5 ht2 h19 hp hbase h77 hs4 hs3 hs2 rfl hi hw
  clear hp h19 ht4 ht2 hs4 hs3 hs2 hi hbase hw
  have hup := hupper (by omega)
  rw [hd] at hup hproj
  have h6 := tail_min_top_v51 R hsub hr hmx (by omega)
  by_cases hm6 : M.card=6
  · have hsix := tail_six_v50 R hsub hZU h0 hm hmx hm6
    clear h22 h28 hupper hup
    rw [hm6] at hproj
    by_cases h15 : Z.card≤15
    · clear h19' hzh h17
      have hi := htiny h15
      have hl := hl12 (by omega)
      have hsumY := Wide54.balance h5 (w:=240) (b:=360) h0 hm hmx hr hjoin (by
        intro T hT
        have := hcap T hT
        exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩)))
      change 240*Y.card+I.card*360≤100*∑ T∈Y,(T∩M).card at hsumY
      omega
    by_cases hz17 : Z.card≤17
    · clear htiny h19' hzh
      have hi := h17 (by omega) hz17
      have hl := hl12 (by omega)
      have hsumY := Wide54.balance h5 (w:=260) (b:=340) h0 hm hmx hr hjoin (by
        intro T hT
        have := hcap T hT
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩))))))
      change 260*Y.card+I.card*340≤100*∑ T∈Y,(T∩M).card at hsumY
      omega
    have hhZ : 2*R.h≤Z.card+24 := by
      by_cases h : 20≤Z.card
      · exact hzh h
      have := h19' (by omega) (Or.inl (by omega))
      omega
    clear h19' hzh h17 htiny
    have hl : l≤12 ∨ 28≤Z.card := by omega
    have hsumY := Wide54.balance h5 (w:=300) (b:=0) h0 hm hmx hr hjoin (by
      intro T hT
      have := hcap T hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,rfl,rfl⟩)))))))
    change 300*Y.card+I.card*0≤100*∑ T∈Y,(T∩M).card at hsumY
    omega
  have hpair := Rank50.tail_pair R hsub hZU hm (by omega)
  have hs6 := integer_tangent_v49 (crownTriplesV22 Z).card 6
  have h1 : 1≤(Z.filter (fun B=>5≤B.card)).card :=
    Finset.card_pos.mpr ⟨M,Finset.mem_filter.mpr ⟨hm,by omega⟩⟩
  have hrank : 50*Z.card ≤ 13*crownRankSum Z+45 := by
    clear h19' hzh h22 h28 htiny h17;omega
  clear hpair hcnt hstat hs6 h1
  by_cases h15 : Z.card≤15
  · have hi := htiny h15
    clear h19' hzh h17 h22 h28
    have hl := hl12 (by omega)
    have hsumY := Wide54.balance h5 (w:=250) (b:=400) h0 hm hmx hr hjoin (by
      intro T hT
      have := hcap T hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩))))))))
    change 250*Y.card+I.card*400≤100*∑ T∈Y,(T∩M).card at hsumY
    omega
  by_cases hz17 : Z.card≤17
  · have hi := h17 (by omega) hz17
    clear h19' hzh h22 h28 htiny
    have hl := hl12 (by omega)
    have hsumY := Wide54.balance h5 (w:=263) (b:=437) h0 hm hmx hr hjoin (by
      intro T hT
      have := hcap T hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩)))))))))
    change 263*Y.card+I.card*437≤100*∑ T∈Y,(T∩M).card at hsumY
    have hz16 : Z.card=16 ∨ Z.card=17 := by omega
    rcases hz16 with hz|hz <;> omega
  by_cases hx : Z.card≤19 ∨ Z.card≤21 ∧ 11≤l
  · clear htiny h17 h22 h28 hzh
    have hl := hl12 (by omega)
    rcases h19' (by omega) hx with hi|hi
    · clear h19'
      have hsumY := Wide54.balance h5 (w:=263) (b:=437) h0 hm hmx hr hjoin (by
        intro T hT
        have := hcap T hT
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩)))))))))
      change 263*Y.card+I.card*437≤100*∑ T∈Y,(T∩M).card at hsumY
      omega
    · clear h19'
      have hsumY := Wide54.balance h5 (w:=290) (b:=390) h0 hm hmx hr hjoin (by
        intro T hT
        have := hcap T hT
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩))))))))))
      change 290*Y.card+I.card*390≤100*∑ T∈Y,(T∩M).card at hsumY
      omega
  clear htiny h17 h19'
  by_cases h11 : 11≤l
  · by_cases h27 : Z.card≤27
    · have hi := h22 (by omega) h27 h11
      clear h28 hzh
      have hl := hl12 h27
      have hsumY := Wide54.balance h5 (w:=300) (b:=400) h0 hm hmx hr hjoin (by
        intro T hT
        have := hcap T hT
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩))))))))))))
      change 300*Y.card+I.card*400≤100*∑ T∈Y,(T∩M).card at hsumY
      omega
    have hh23 := h28 h11 (by omega)
    clear h22 hzh
    have hsumY := Wide54.balance h5 (w:=325) (b:=0) h0 hm hmx hr hjoin (by
      intro T hT
      have := hcap T hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,rfl,rfl⟩)))))))))))
    change 325*Y.card+I.card*0≤100*∑ T∈Y,(T∩M).card at hsumY
    have hhup := upper_cap_general_v51 R (by omega) hZA hZV hr (by omega) (by omega)
    rw [hk,hd] at hhup
    change (∑ B∈A,(B∩V).card)+2*(R.h-7-1)+7*7≤7*38+1 at hhup
    omega
  have hhZ := hzh (by omega)
  clear h22 h28 hl12 hl14
  have hhigh : 25≤R.h → (∑ B∈A,(B∩V).card)+2*(R.h-7-1)+7*7≤7*38+1 := by
    intro hh25
    have hh := upper_cap_general_v51 R (by omega) hZA hZV hr (by omega) (by omega)
    rw [hk,hd] at hh
    exact hh
  have hsumY := Wide54.balance h5 (w:=350) (b:=0) h0 hm hmx hr hjoin (by
    intro T hT
    have := hcap T hT
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,by omega,by omega,rfl,rfl⟩)))))))))))))
  change 350*Y.card+I.card*0≤100*∑ T∈Y,(T∩M).card at hsumY
  omega
#print axioms root_six_seven_77_v54
end Frankl78
