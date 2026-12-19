import Frankl78.PivotUpperV53
import Frankl78.Eight75V53
namespace Frankl78.Pivot52
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 9000000
theorem root_no_eight_75_v53 (R : Pivot52 F) (hk : R.base.k=37) (h26 : 26≤R.h) (hd : R.d=8)
    (hj : 2≤R.j) (hh25 : R.h≤28) : False := by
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
  have hA : A.card+R.h=75 := by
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
  have hbase : 37+t≤Z.card+P.card := by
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
  have hlowZ : (R.j=2 ∧ 37≤Z.card+t) ∨ (3≤R.j ∧ 37≤Z.card+2*t) ∨
      (R.j=4 ∧ 43≤Z.card+3*t) := by
    by_cases hj2 : R.j=2
    · rw [hj2] at hp
      exact Or.inl ⟨hj2,by omega⟩
    have hpair : ∀ i∈J, 5≤(physicalSources A i).card := by
      intro i hi
      exact common_five_sources R.base.minimal R.base.supportMinimal R.base.k R.base.size
        (root_common_mem.mp hi).2.1 (hc i hi).1 (hc i hi).2
    have hinj := common_threshold_injective R.base.minimal.1 R.base.supportMinimal R.zActive J hc Q hQ
    have hx := Low51.sharp75 hQ hinj hbudget hu hzero hpair (by omega) (by omega) (by omega)
    change P.card≤3*t ∨ (R.j=4 ∧ P.card+6≤4*t ∧ 4≤(Low51.singles A J).card) ∨
      (5≤R.j ∧ t=10 ∧ P.card≤31) at hx
    omega
  have hz22 : Z.card≤22 → R.h=22 := by omega
  obtain ⟨hZlo,hl,hshort,h24,hw⟩ := Eight53.pass75 (h:=R.h) (j:=R.j) (g:=R.g)
    (t:=t) (z:=Z.card) (by omega) hh25 hj hg5 ht2 (by omega) hlowZ
  have hseven : Z.card≤23 → 7≤(Y.image (fun T=>T∩J)).card ∨
      (Z.card=23 ∧ R.h=22 ∧ l≤8) := by
    intro h23
    clear hlowZ hw hl h24 ht4
    obtain ⟨hh23,hl9,hj4,h4⟩ := hshort h23
    by_cases h4z : R.j=4 ∧ Z.card=23
    · right;unfold l;omega
    left
    apply Low51.all_singles_cost hu hzero
    by_contra! h
    have h2 := Low51.weighted hbudget
    change 2*P.card+2*(Low51.rich P J (Low51.singles A J)).card ≤
      R.j*t+(Low51.singles A J).card*t at h2
    have := Nat.mul_le_mul_right t (show (Low51.singles A J).card≤2 by omega)
    interval_cases R.j <;> omega
  clear ht4 ht2 hp hbase hlowZ hs
  have hbundle := fun (_ : True) => And.intro hl (And.intro hshort (And.intro h24 (And.intro hw hseven)))
  clear hl hshort h24 hw hseven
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
  have h36 : Z.card ≤ 48 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<J.card by omega)
    have hGY : G ⊆ Y := by
      intro T hT
      obtain ⟨ha,hjT⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_sdiff.mpr ⟨ha,fun h => (Finset.mem_filter.mp h).2
        ⟨i,Finset.mem_inter.mpr ⟨hjT hi,hi⟩⟩⟩
    have := Finset.card_le_card hGY
    omega
  have hsumZ : 4*Z.card ≤ (∑ B∈Z,(B∩M).card) + (if M.card=8 then 5 else 17-M.card) := by
    clear hbundle
    have heq : (∑ B∈Z,(B∩M).card) = crownRankSum Z := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.inter_eq_left.mpr (hmx B hb)]
    rw [heq]
    by_cases h : M.card=8
    · rw [if_pos h]
      exact eight_zero_rank_v53 R.base hsub hZU h0 hm h hZlo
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
  have hI : 2≤I.card ∧ (28≤R.h → 3≤I.card) := by
    have hYe : Y=A.filter (fun B => (B∩J).Nonempty) := by
      apply Finset.Subset.antisymm (fun B h=>Finset.mem_filter.mpr (hYA B h))
      intro B h
      obtain ⟨ha,hn⟩ := Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨ha,fun hz=>(Finset.mem_filter.mp hz).2 hn⟩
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
  have hsmall : R.j≤3 → I.card≤8 := by
    intro hj2
    have hs : I⊆J.powerset := by
      intro S hS
      obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    have h := Finset.card_le_card hs
    rw [Finset.card_powerset,hcJ] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) hj2)
  have he : (∑ B∈Y,(B∩M).card)+(∑ B∈Z,(B∩M).card) = ∑ B∈A,(B∩M).card :=
    Finset.sum_sdiff hZA
  have hlow := projected_cap_v51 R hMV
  change (∑ B∈A,(B∩M).card)+(R.h-R.d-1)+M.card*R.d ≤ _ at hlow
  rw [hk,hd] at hlow
  have hcardI : I.card≤Y.card := Finset.card_image_le
  have hcount : Y.card ≤ I.card*l := by
    have he' : Y.card = ∑ S∈I,(Y.filter (fun T=>proj T=S)).card :=
      Finset.card_eq_sum_card_fiberwise hproj
    have hle : (∑ S∈I,(Y.filter (fun T=>proj T=S)).card)≤ ∑ _S∈I,l := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
      exact hcap T hT
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hle
    exact he'.trans_le hle
  have h3I : 2*l<Y.card → 3≤I.card := by
    intro hy
    by_contra! h
    have := Nat.mul_le_mul_right l (show I.card≤2 by omega)
    omega
  obtain ⟨hl,hshort,h24,hw,hseven⟩ := hbundle trivial
  by_cases h23 : Z.card≤23 ∨ (Z.card≤25 ∧ R.h=22)
  · clear hw hl h3I hI hsmall
    have hpars : ∃ q e : ℕ, (q=33 ∧ e=5 ∧ 21≤Z.card ∧ R.h≤23 ∧ l≤9 ∧ 7≤I.card) ∨
        (q=36 ∧ e=1 ∧ Z.card=23 ∧ R.h=22 ∧ l≤8 ∧ 4≤I.card) ∨
        (q=35 ∧ e=0 ∧ 24≤Z.card ∧ R.h=22 ∧ l≤9 ∧ 4≤I.card) := by
      by_cases h : Z.card≤23
      · have hseven' : 7≤I.card ∨ (Z.card=23 ∧ R.h=22 ∧ l≤8) := hseven h
        rcases hseven' with h7|⟨h23',h22,hl8⟩
        · have hx := hshort h
          refine ⟨33,5,Or.inl ⟨rfl,rfl,hZlo,hx.1,hx.2.1,h7⟩⟩
        refine ⟨36,1,Or.inr (Or.inl ⟨rfl,rfl,h23',h22,hl8,?_⟩)⟩
        by_contra! hI4
        have := Nat.mul_le_mul_right l (show I.card≤3 by omega)
        omega
      have hm' := h23.resolve_left h
      have hl9 : l≤9 := h24 hm'
      refine ⟨35,0,Or.inr (Or.inr ⟨rfl,rfl,by omega,hm'.2,hl9,?_⟩)⟩
      by_contra! hI4
      have := Nat.mul_le_mul_right l (show I.card≤3 by omega)
      omega
    obtain ⟨q,e,hqe⟩ := hpars
    clear h24 hshort hseven h23 hcount hcardI
    have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), q) + 10*(M.card-4) ≤
        10*(∑ T∈Y.filter (fun D=>proj D=S),(T∩M).card) := by
      intro S hS
      obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
      let W := Y.filter (fun D=>proj D=proj X)
      have hc : W.card≤l := hcap X hX
      have hjoin' : ∀ T∈W,∀ B∈Z,B∪T∈W := by
        intro T ht' B hb
        obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht'
        obtain ⟨hmem,heq⟩ := hjoin T hy B hb
        exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
      exact Eight53.short h6 (q:=q) (Y:=W) (Z:=Z) (by omega) h0 hm hmx hr hjoin'
        ⟨X,Finset.mem_filter.mpr ⟨hX,rfl⟩⟩
    have hsumY := Finset.sum_le_sum hf
    simp only [Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to hproj,←Finset.mul_sum] at hsumY
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsumY
    have hcapV := upper_cap_slack_v51 R e (by omega) hZA hZV hr (by omega) (by omega)
    change (∑ B∈A,(B∩V).card) + 2*(R.h-R.d-1)+R.d*R.d ≤ _ at hcapV
    rw [hd,hk] at hcapV
    have hc' : (∑ B∈A,(B∩M).card) ≤ ∑ B∈A,(B∩V).card :=
      Finset.sum_le_sum (fun B _=> Finset.card_le_card
        (Finset.inter_subset_inter (Finset.Subset.refl B) hMV))
    rcases hqe with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;>
      interval_cases M.card <;> norm_num at hsumZ hsumY hlow <;> omega
  obtain ⟨e,u,he4,hu5,huZ,hZhi,hlz,hcases,h25,hpay⟩ := hw (by omega) (by omega)
  clear hshort hseven hw h24 h23
  have h24 : 2*R.h≤42+I.card*e+u := by
    clear hcases h25 hl hlz
    rcases hpay with h|⟨h,h3⟩
    · have := Nat.mul_le_mul_right e hI.1;omega
    have hI3 : 3≤I.card := by
      rcases h3 with h3|h3
      · exact hI.2 h3.ge
      apply h3I
      change 2*l+Z.card+R.h<75 at h3
      omega
    have := Nat.mul_le_mul_right e hI3
    omega
  clear hpay h3I hcount
  have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), (4:ℕ)) + M.card + e ≤
      (∑ T∈Y.filter (fun D=>proj D=S),(T∩M).card) + 8 := by
    intro S hS
    clear hcases h25 h24
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
    have hcap' : (Y.filter (fun D=>proj D=proj X)).card≤max R.g (t+1) := hcap X hX
    have hnew : 4*(Y.filter (fun D=>proj D=proj X)).card+4*e≤Z.card+13 := by omega
    apply Eight53.improved_fibre h6 he4 hnew hZlo (by omega) h0 hm hmx hr _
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
  · clear hsmall hcases h25
    have hbudget' := upper_bound53 R u hu5 hd hh25 (by omega) hZA hZV hr hZhi huZ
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
  have h28 : R.h=28 → 3≤I.card := fun h=>hI.2 h.ge
  have hmul := Nat.mul_le_mul_left I.card he1
  have hmul2 := Nat.mul_le_mul_right e hI.1
  have hmul' := Nat.mul_le_mul_left (I.card-2) he1
  simp only [Nat.sub_mul, Nat.mul_one] at hmul'
  by_cases hh28 : R.h=28
  · have he : e=4 := by omega
    have := h28 hh28
    rcases hm67 with hm'|hm' <;> rw [hm'] at hlow hsumY <;> rw [he] at hsumY <;> omega
  rcases hm67 with hm'|hm' <;> rw [hm'] at hlow hsumY <;> omega


#print axioms root_no_eight_75_v53
end Frankl78.Pivot52
