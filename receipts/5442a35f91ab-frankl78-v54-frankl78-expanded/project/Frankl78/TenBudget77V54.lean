import Frankl78.TenContextV53
import Frankl78.TenActualRankV53
import Frankl78.ThirteenLostV53
import Frankl78.TenFinishV53

namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem actual_rank77 (R : Root F) (hd : R.d=10) (hj : R.j=2)
    (hh : 28≤R.h ∧ R.h≤29) (C : RootUpperData R) :
    let V := rootVarying F R.z
    let A := lower F R.z
    crownRankSum A + (∑ x∈V,freq C.K x) + (3*R.h-67) ≤ crownRankSum (actualResidualV25 F) := by
  intro V A
  let U := activeGround F
  let J := rootCommon F R.z
  let B := actualCrownV23 F
  have hn : U.card=13 := by have := root_n_identity R;unfold U;omega
  have hz : R.z∈U := mem_activeGround.mpr R.zActive
  have hz1 : (impSuccV23 F R.z).card=2 := by rw [source_common_eq_v23 R.zActive]; exact hj
  have hr : crownRankSum B=∑ x∈U,freq B x :=
    crown_incidence_identity (fun _ hx=>crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hf : crownRankSum F=∑ x∈U,freq F x :=
    crown_incidence_identity (fun _ hx=>crown_member_ground hx)
  have ha : crownRankSum A=∑ x∈U,freq A x :=
    crown_incidence_identity (fun _ hx=>crown_member_ground (Finset.mem_filter.mp hx).1)
  have hv : U.filter (fun x=>x∈V)=V :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (fun x hx=>
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2))
  have hJ : U.filter (fun x=>x∈J)=J :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (fun x hx=>
      mem_activeGround.mpr (root_common_mem.mp hx).2.1))
  have htotal : ∀ x∈U, freq A x + (if x∈V then freq C.K x else 0) + freq B x +
      (R.h-10)*(if x∈J then 1 else 0) + (if R.z=x then R.h-8 else 0) ≤ freq F x+3 := by
    intro x hx
    have hc : freq B x+(impSuccV23 F x).card=13 := (root_crown_freq_v23 R hx).trans hn
    by_cases he : R.z=x
    · subst x
      have h0 : freq A R.z=0 := freq_eq_zero_of_not_active (by
        rintro ⟨T,ht,hT⟩;exact (Finset.mem_filter.mp ht).2 hT)
      have h1 : R.z∉V := fun h=>(Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have h2 : R.z∉J := fun h=>(root_common_mem.mp h).1 rfl
      have h3 : freq F R.z=R.h := (upper_card F R.z).symm
      rw [if_neg h1,if_neg h2,if_pos rfl]
      omega
    rw [if_neg he]
    have hfr : freq A x+freq (upper F R.z) x=freq F x := lower_upper_freq_identity F (Ne.symm he)
    by_cases hxJ : x∈J
    · have hnot : x∉V := fun h=>(Finset.mem_sdiff.mp h).2 hxJ
      have hcol : column (upper F R.z) x=upper F R.z := by
        ext T
        exact ⟨fun h=>(Finset.mem_filter.mp h).1,fun h=>Finset.mem_filter.mpr
          ⟨h,(root_common_mem.mp hxJ).2.2 _ h⟩⟩
      have hh' : freq (upper F R.z) x=R.h := by unfold freq;rw [hcol];rfl
      rw [if_neg hnot,if_pos hxJ];omega
    have hxV : x∈V := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(Ne.symm he),hx⟩,hxJ⟩
    have := varying_unused_v53 R C hxV
    rw [if_pos hxV,if_neg hxJ];omega
  have h := Finset.sum_le_sum htotal
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,if_pos hz,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id,←ha,←hr,←hf] at h
  rw [←Finset.sum_filter,hv,Finset.sum_boole,Nat.cast_id,hJ,hn,show J.card=2 from hj] at h
  have he : crownRankSum (actualResidualV25 F)+crownRankSum B=crownRankSum F :=
    Finset.sum_sdiff (f:=Finset.card) (root_actual_crown_subset_v23 R)
  omega
theorem upper_unused77 (R : Root F) (hk : 37≤R.k ∧ R.k≤38) (hd : R.d=10) (hh : 28≤R.h ∧ R.h≤29)
    (C : RootUpperData R) {Z : Family α} (hz : Z⊆lower F R.z)
    (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : 34≤Z.card) :
    3*(R.h-11)≤8+∑ x∈rootVarying F R.z,freq C.K x := by
  let V := rootVarying F R.z
  let f := fun B : Finset α=> B∩V
  let H := (upper F R.z).image f
  let K := C.K.image f
  have inj : Set.InjOn f (↑(upper F R.z) : Set (Finset α)) :=
    fun _ ha _ hb h=>root_upper_projection_inj ha hb h
  have hi := inj.mono (show (↑C.K : Set (Finset α)) ⊆ ↑(upper F R.z) from C.sub)
  have hc : H.card=R.h := Finset.card_image_of_injOn inj
  have hkc : K.card=C.K.card := Finset.card_image_of_injOn hi
  have hvc : V.card=R.d := rfl
  have hsize := C.size
  have hu : UC H := by
    intro A ha B hb
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_,upper_UC R.minimal.1.1 _ _ hX _ hY,Finset.union_inter_distrib_right _ _ _⟩
  have hsub : ∀ A∈H,A⊆V := by
    intro A ha
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.inter_subset_right
  have habs := cut_absorbs R.minimal.1.1 R.z
  have ha : Absorbs Z H := by
    intro B hb T ht
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_image.mpr ⟨_,habs B (hz hb) X hX,?_⟩
    unfold f
    rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr (hv B hb)]
  have hKH : K⊆H := Finset.image_subset_image C.sub
  have hsmall : ∀ A∈H,A.card≤4 → A∈K := by
    intro A hA hc'
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hA
    rcases C.part T hT with h|h|⟨q,hq,h⟩
    · subst T
      have heq : f C.top=V := Finset.inter_eq_right.mpr (fun x hx=>C.topFull x hx)
      rw [heq] at hc'
      omega
    · exact Finset.mem_image_of_mem f h
    · subst T
      have ht : 5≤(f (C.Q q)).card :=
        ten_threshold_v53 R C hz hv (Finset.Subset.refl V) (by omega) hd hk hh q hq
      omega
  have hmiss : ∀ x∈V, ∃ A∈H,A∉K ∧ x∉A := by
    intro x hx
    have hQ := C.threshold x hx
    refine ⟨_,Finset.mem_image_of_mem f hQ.1,?_,fun h=>hQ.2.1 (Finset.mem_inter.mp h).1⟩
    intro h
    obtain ⟨T,hT,he⟩ := Finset.mem_image.mp h
    exact C.selectedNot x hx (inj (C.sub hT) hQ.1 he ▸ hT)
  have hs := D10V53.rank75 hu hsub hKH (by omega) (by omega) (by omega) hsmall hmiss hv hr (by omega) ha
  have hb : crownRankSum K = ∑ x∈V,freq C.K x := by
    unfold crownRankSum K
    rw [Finset.sum_image hi]
    exact trace_incidence_v50 C.K V
  change 3*(R.h-11)≤8+∑ x∈V,freq C.K x
  omega

theorem trim_excess77 (R : Root F) (hk : R.k=38) (hn : (activeGround F).card=13)
    {Z : Family α} {p : ℕ} (hz : Z⊆F) (hu : ∀ A∈Z,A.card≤10)
    (hp : crownRankSum Z+p+5=5*Z.card)
    (hx : ∀ T∈F,T∉Z→4≤T.card)
    (hx' : ((F \ Z).filter (fun T=>T.card=4)).card≤36-Z.card) :
    let B := tenTrimCrownV53 F
    let G := F \ B
    let l := (tenShortRowsV53 F).card
    G.card=63+l ∧ (crownTriplesV22 G).card≤(crownTriplesV22 Z).card ∧
      (∑ A∈G \ Z,(A.card-5))+crownRankSum (actualCrownV23 F)+325≤
        15+p+5*l+(36-Z.card)+crownRankSum F := by
  intro B G l
  let L := tenShortRowsV53 F
  let X := G \ Z
  have hB : B⊆actualCrownV23 F := Finset.filter_subset _ _
  have hBF := Finset.Subset.trans hB (root_actual_crown_subset_v23 R)
  have hL : L.card+B.card=14 := (Finset.card_sdiff_add_card_eq_card hB).trans
    ((root_actual_crown_card_v23 R).trans (by omega))
  have hG : G.card+B.card=F.card := Finset.card_sdiff_add_card_eq_card hBF
  have hF := R.size
  have hZG : Z⊆G := by
    intro A ha
    exact Finset.mem_sdiff.mpr ⟨hz ha,fun h=>by
      have := (Finset.mem_filter.mp h).2
      have := hu _ ha
      omega⟩
  have hGX : X.card+Z.card=G.card := Finset.card_sdiff_add_card_eq_card hZG
  have hXL : crownRankSum X+crownRankSum Z=crownRankSum G := Finset.sum_sdiff hZG
  have hGL : crownRankSum G+crownRankSum B=crownRankSum F := Finset.sum_sdiff hBF
  have hBL : crownRankSum L+crownRankSum B=crownRankSum (actualCrownV23 F) := Finset.sum_sdiff hB
  have hL' : crownRankSum L≤10*L.card := by
    have h : (∑ A∈L,A.card) ≤ ∑ _A∈L,(10:ℕ) := by
      apply Finset.sum_le_sum
      intro A ha
      obtain ⟨h,hnot⟩ := Finset.mem_sdiff.mp ha
      by_contra! hgt
      exact hnot (Finset.mem_filter.mpr ⟨h,by omega⟩)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] at h
    exact h
  have hX : X⊆F \ Z := fun _ h=>Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1,(Finset.mem_sdiff.mp h).2⟩
  have hX4 := (Finset.card_le_card (Finset.filter_subset_filter (fun A : Finset α=>A.card=4) hX)).trans hx'
  have hX' : (∑ A∈X,((A.card-5)+5)) ≤ ∑ A∈X,(A.card+(if A.card=4 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro A ha
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp (hX ha)
    have := hx A h h'
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    Finset.sum_boole,Nat.cast_id] at hX'
  change (∑ A∈X,(A.card-5))+X.card*5≤crownRankSum X+_ at hX'
  change G.card=63+L.card ∧ _ ∧ (∑ A∈X,(A.card-5))+_+_≤15+p+5*L.card+(36-Z.card)+_
  refine ⟨by omega,Finset.card_le_card ?_,by omega⟩
  intro T ht
  obtain ⟨h,h3⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨?_,h3⟩
  by_contra hnot
  have := hx T (Finset.mem_sdiff.mp h).1 hnot
  omega

theorem lost77 (R : Root F) (hn : (activeGround F).card=13) (hk : R.k=38) (hj : R.j=2) (hh : 28≤R.h ∧ R.h≤29)
    (hp : ∀ p, Active F p → (impSuccV23 F p).card≤2) :
    let B:=actualCrownV23 F
    let D:=169-crownRankSum B
    let S:=(crownSourcesV25 F).card
    2≤D ∧ D≤2*S ∧ 4*S+D+3*max 1 (D-S)+crownRankSum F+(29-R.h)≤494 ∧ crownRankSum B≤169 := by
  classical
  intro B D S
  let U:=activeGround F
  let c:=fun x=>(impSuccV23 F x).card
  let e:=fun x=>if (impSuccV23 F x).Nonempty then 1 else 0
  have hz : R.z∈U := mem_activeGround.mpr R.zActive
  have hz1 : c R.z=2 := by unfold c;rw [source_common_eq_v23 R.zActive];exact hj
  have hr : crownRankSum B=∑ x∈U,freq B x :=
    crown_incidence_identity (fun _ hx=>crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hf : crownRankSum F=∑ x∈U,freq F x := crown_incidence_identity (fun _ hx=>crown_member_ground hx)
  have hu : U.card=13:=hn
  have hs := Finset.sum_congr (s₁:=U) rfl (fun _ hx=>root_crown_freq_v23 R hx)
  change (∑ p∈U,(freq B p+c p))=∑ _x∈U,U.card at hs
  rw [Finset.sum_add_distrib,←hr,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hu] at hs
  have he : (∑ p∈U,e p)=S := by unfold e;rw [Finset.sum_boole,Nat.cast_id];rfl
  have hz2 : freq F R.z=R.h := (upper_card F R.z).symm
  have hl : ∀ p∈U, c p≤2*e p ∧ e p+(if R.z=p then 1 else 0)≤c p ∧
      4*c p+e p+freq F p+(if R.z=p then 29-R.h else 0)≤38 := by
    intro p hx
    have ha:=mem_activeGround.mp hx
    have hb:=hp p ha
    have h0:=root_cap R p
    by_cases hn0 : (impSuccV23 F p).Nonempty
    · have h1 : e p=1:=if_pos hn0
      have h2 : 1≤c p := Finset.card_pos.mpr hn0
      obtain ⟨v,hv⟩:=hn0
      have hgap:=root_imp_gap_v23 R ha (mem_impSucc_v23.mp hv).2
      have hv1:=root_cap R v
      change c p≤2 at hb
      have h3 : R.k≤freq F p+8 → c p≤1 := fun hh=>root_local_succ_v51 R ha hh
      split_ifs <;> (try subst p) <;> omega
    have h1 : e p=0:=if_neg hn0
    have h2 : c p=0:=Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn0)
    split_ifs <;> (try subst p) <;> omega
  have h1:=Finset.sum_le_sum (s:=U) (fun p hx=>(hl p hx).1)
  have h2:=Finset.sum_le_sum (s:=U) (fun p hx=>(hl p hx).2.1)
  have h3:=Finset.sum_le_sum (s:=U) (fun p hx=>(hl p hx).2.2)
  rw [←Finset.mul_sum,he] at h1
  rw [Finset.sum_add_distrib,he] at h2
  simp [hz] at h2
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hz,←Finset.mul_sum,he,←hf,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hu] at h3
  have h4:=Finset.single_le_sum (f:=c) (fun _ _=>Nat.zero_le _) hz
  unfold D
  omega

theorem short_sources77 (R : Root F) (hn : (activeGround F).card=13) (hj : R.j=2)
    (h : 1≤(tenShortRowsV53 F).card) : 2≤(crownSourcesV25 F).card := by
  classical
  have hz := mem_activeGround.mpr R.zActive
  have hz' : 0<(impSuccV23 F R.z).card := by
    rw [source_common_eq_v23 R.zActive];change 0<R.j;omega
  obtain ⟨A,hA⟩ := Finset.card_pos.mp h
  obtain ⟨hb,hnot⟩ := Finset.mem_sdiff.mp hA
  have hlt : A.card<11 := lt_of_not_ge (fun h=>hnot (Finset.mem_filter.mpr ⟨hb,h⟩))
  rcases Finset.mem_insert.mp hb with e|h
  · rw [e] at hlt;omega
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  have hc := Finset.card_sdiff_add_card_eq_card (missing_subset_ground_v23 hx)
  have hpred : ∃ y∈impPredV23 F x,y≠R.z := by
    apply Classical.byContradiction;intro hnot; push_neg at hnot
    have hc1 := Finset.card_le_card (show impPredV23 F x⊆{R.z} from fun y hy=>Finset.mem_singleton.mpr (hnot y hy))
    rw [Finset.card_singleton] at hc1
    have h2 : (missingV23 F x).card≤(impPredV23 F x).card+1 := Finset.card_insert_le _ _
    unfold absenceV23 at hlt
    omega
  obtain ⟨y,hy,hyz⟩ := hpred
  have hyU := (mem_impPred_v23.mp hy).1

  exact Finset.one_lt_card.mpr ⟨y,mem_crown_source_v25.mpr ⟨hyU,x,
    mem_impSucc_v23.mpr ⟨hx,(mem_impPred_v23.mp hy).2⟩⟩,R.z,
    mem_crown_source_v25.mpr ⟨hz,Finset.card_pos.mp hz'⟩,hyz⟩

theorem finish_zero77 (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z⊆F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z)
    (hmax : ∀ B∈Z,B⊆M) (h6 : 6≤M.card) (h9 : M.card≤10) (h37 : Z.card≤39)
    {p : ℕ} (hp : crownRankSum Z+p+5=5*Z.card)
    (h1 : 45+Z.card≤p+7*M.card) :
    let a := (crownTriplesV22 Z).card
    let b := (Z.filter (fun A=>A.card=4)).card
    a≤15 ∧ 70*p+(if M.card=10 then 370 else 140*M.card-960)≤120*a+20*Z.card+630 ∧ p+M.card≤2*a+b+5 := by
  have hr : ∀ A∈Z,A≠∅ → 3≤A.card := fun _ hb=>root_nonempty_rank_three R (hz hb)
  obtain ⟨hs,_,hi,_,_,_⟩ := high_counts_v51 h0 hr
  by_cases h : M.card=6
  · have := tail_six_v50 R hz hu h0 hm hmax h
    omega
  have ht := Rank50.tail_pair R hz hu hm (by omega)
  have hq := variable_quad_v53 hu hm h6 h9
  have hD := Finset.single_le_sum (f:=fun A : Finset α=>A.card-5) (fun _ _=>Nat.zero_le _) hm
  have ha := integer_tangent_v49 (crownTriplesV22 Z).card 14
  have hb := discrete_square_v51 (Z.filter (fun A=>A.card=4)).card 25
  dsimp only at hD hq ⊢
  split_ifs at hq ⊢ <;> omega

end Frankl78.D10V53
