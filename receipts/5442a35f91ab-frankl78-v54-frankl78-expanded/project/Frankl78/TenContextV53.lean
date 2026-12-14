import Frankl78.TenExteriorV53
import Frankl78.TenLossV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3300000

noncomputable def tenTrimCrownV53 (F : Family α) : Family α :=
  (actualCrownV23 F).filter (fun A=>11≤A.card)

noncomputable def tenTrimResidualV53 (F : Family α) : Family α := F \ tenTrimCrownV53 F

noncomputable def tenShortRowsV53 (F : Family α) : Family α := actualCrownV23 F \ tenTrimCrownV53 F

noncomputable def tenElevenRowsV53 (F : Family α) : Family α :=
  (actualCrownV23 F).filter (fun A=>A.card=11)

theorem tenTrim_upward_v53 (R : Root F) (hn : (activeGround F).card=13)
    {A B : Finset α} (ha : A∈tenTrimCrownV53 F) (hb : B∈F) (hsub : A⊆B) :
    B∈tenTrimCrownV53 F := by
  have h8 := (Finset.mem_filter.mp ha).2
  have hcard := Finset.card_le_card hsub
  by_cases hc : B∈actualCrownV23 F
  · exact Finset.mem_filter.mpr ⟨hc,by omega⟩
  have hB := actual_residual_rank_v50 R (Finset.mem_sdiff.mpr ⟨hb,hc⟩)
  have he : A=B := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact he ▸ ha

theorem tenTrim_size_v53 (R : Root F) :
    (tenTrimResidualV53 F).card = (actualResidualV25 F).card + (tenShortRowsV53 F).card := by
  have ht : tenTrimCrownV53 F ⊆ actualCrownV23 F := Finset.filter_subset _ _
  have h := Finset.card_sdiff_add_card_eq_card ht
  have hc := Finset.card_sdiff_add_card_eq_card (root_actual_crown_subset_v23 R)
  have he := Finset.card_sdiff_add_card_eq_card (Finset.Subset.trans ht (root_actual_crown_subset_v23 R))
  unfold tenTrimResidualV53 actualResidualV25 tenShortRowsV53
  omega

theorem tenTrim_freq_v53 (R : Root F) (hn : (activeGround F).card=13)
    {x : α} (hx : x∈activeGround F) :
    freq (tenTrimResidualV53 F) x + 13 ≤ R.k + (tenShortRowsV53 F).card := by
  have ht : tenTrimCrownV53 F ⊆ actualCrownV23 F := Finset.filter_subset _ _
  have h := freq_sdiff_exact_v8 ht x
  have hc := freq_sdiff_exact_v8 (root_actual_crown_subset_v23 R) x
  have he := freq_sdiff_exact_v8 (Finset.Subset.trans ht (root_actual_crown_subset_v23 R)) x
  have hp : freq F x+(impSuccV23 F x).card≤R.k := by
    by_cases h : 1≤(impSuccV23 F x).card
    · have ha := mem_activeGround.mp hx
      rw [source_common_eq_v23 ha] at h ⊢
      have := source_cost_v48 R ha h
      omega
    have := root_cap R x
    omega
  have hf := root_crown_freq_v23 R hx
  have hu : freq (tenShortRowsV53 F) x ≤ (tenShortRowsV53 F).card := Finset.card_filter_le _ _
  unfold tenTrimResidualV53 tenShortRowsV53 at *
  omega

theorem tenTrim_shortfall_v53 (R : Root F) (hn : (activeGround F).card=13) :
    2*(tenShortRowsV53 F).card + (tenElevenRowsV53 F).card + crownRankSum (actualCrownV23 F) ≤ 169 := by
  let B := actualCrownV23 F
  let U := activeGround F
  have ht : U∈B := Finset.mem_insert_self _ _
  have hU : U.card=13 := hn
  have hc : B.card=14 := (root_actual_crown_card_v23 R).trans (by omega)
  have hshort : B.filter (fun A=>A.card<11) = tenShortRowsV53 F := by
    ext A
    simp only [B,tenShortRowsV53,tenTrimCrownV53,Finset.mem_filter,Finset.mem_sdiff,not_and]
    constructor
    · exact fun h => ⟨h.1,fun _ => not_le.mpr h.2⟩
    · exact fun h => ⟨h.1,lt_of_not_ge (h.2 h.1)⟩
  have hsum : (∑ A∈B, (2*(if A.card<11 then 1 else 0) +
      (if A.card=11 then 1 else 0) + A.card)) ≤ ∑ A∈B,(12+(if U=A then 1 else 0 : ℕ)) := by
    apply Finset.sum_le_sum
    intro A hA
    by_cases he : U=A
    · subst A
      simp [hU]
    have hs : A⊆U := crown_member_ground (root_actual_crown_subset_v23 R hA)
    have h9 : A.card<U.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm he⟩)
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,Finset.sum_boole,Finset.sum_boole,Finset.sum_const,
      nsmul_eq_mul,Nat.cast_id,Nat.cast_id,Nat.cast_id,Finset.sum_ite_eq,if_pos ht,hc,hshort] at hsum
  exact hsum



theorem upper_unused (R : Root F) (hk : 37≤R.k ∧ R.k≤38) (hd : R.d=10) (hh : 28≤R.h ∧ R.h≤29)
    (C : RootUpperData R) {Z : Family α} (hz : Z⊆lower F R.z)
    (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : 34≤Z.card) :
    43≤∑ x∈rootVarying F R.z,freq C.K x := by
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
  change 43≤∑ x∈V,freq C.K x
  omega

theorem lower_rank (R : Root F) (hj : R.j=2) {Y Z : Family α} {M : Finset α}
    (hy : Y=(lower F R.z).filter (fun T=>(T∩rootCommon F R.z).Nonempty))
    (hz : Z=lower F R.z \ Y) (hm : M⊆rootVarying F R.z) :
    crownRankSum Z + (∑ T∈Y,(T∩M).card) + Y.card + R.g ≤ crownRankSum (lower F R.z) := by
  let A := lower F R.z
  let J := rootCommon F R.z
  let G := fullTrace A J
  have hJ : J.card=2 := hj
  have hYA : Y⊆A := by rw [hy]; exact Finset.filter_subset _ _
  have hg : Y.filter (fun T=>J⊆T)=G := by
    ext T
    constructor
    · intro ht
      obtain ⟨ha,hh⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hYA ha,hh⟩
    intro ht
    obtain ⟨ha,hh⟩ := Finset.mem_filter.mp ht
    rw [hy]
    have hh' : (T∩J).Nonempty := by
      rw [Finset.inter_eq_right.mpr hh]
      exact Finset.card_pos.mp (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,hh'⟩,hh⟩
  have ht : ∀ T∈Y,(T∩M).card+1+(if J⊆T then 1 else 0) ≤ T.card := by
    intro T ht
    have had : Disjoint (T∩M) (T∩J) := by
      apply Finset.disjoint_left.mpr
      intro x h1 h2
      exact (Finset.mem_sdiff.mp (hm (Finset.mem_inter.mp h1).2)).2 (Finset.mem_inter.mp h2).2
    have hm' := Finset.card_le_card (Finset.union_subset
      (Finset.inter_subset_left : T∩M⊆T) (Finset.inter_subset_left : T∩J⊆T))
    rw [Finset.card_union_of_disjoint had] at hm'
    by_cases h : J⊆T
    · rw [Finset.inter_eq_right.mpr h,hJ] at hm'
      rw [if_pos h]
      omega
    rw [if_neg h]
    rw [hy] at ht
    have hp : 0<(T∩J).card := Finset.card_pos.mpr (Finset.mem_filter.mp ht).2
    omega
  have h := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    Finset.sum_boole,Nat.cast_id,hg] at h
  have he : crownRankSum Z + (∑ T∈Y,T.card) = crownRankSum A := by
    rw [hz]
    exact Finset.sum_sdiff hYA
  have hG : G.card=R.g := rfl
  unfold A at he
  omega

theorem trim_excess (R : Root F) (hk : R.k=37) (hn : (activeGround F).card=13)
    {Z : Family α} {p : ℕ} (hz : Z⊆F) (hu : ∀ A∈Z,A.card≤10)
    (hp : crownRankSum Z+p+5=5*Z.card)
    (hx : ∀ T∈F,T∉Z→4≤T.card)
    (hx' : ((F \ Z).filter (fun T=>T.card=4)).card≤4) :
    let B := tenTrimCrownV53 F
    let G := F \ B
    let l := (tenShortRowsV53 F).card
    G.card=61+l ∧ (crownTriplesV22 G).card≤(crownTriplesV22 Z).card ∧
      (∑ A∈G \ Z,(A.card-5))+crownRankSum (actualCrownV23 F)+312≤
        16+p+5*l+crownRankSum F := by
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
  change G.card=61+L.card ∧ _ ∧ (∑ A∈X,(A.card-5))+_+_≤16+p+5*L.card+_
  refine ⟨by omega,Finset.card_le_card ?_,by omega⟩
  intro T ht
  obtain ⟨h,h3⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨?_,h3⟩
  by_contra hnot
  have := hx T (Finset.mem_sdiff.mp h).1 hnot
  omega

#print axioms upper_unused
#print axioms lower_rank
#print axioms trim_excess
end Frankl78.D10V53
