import Frankl78.PivotUpperV54
import Frankl78.NineCap77V54
import Frankl78.NineTwo77V54
namespace Frankl78.Pivot52
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 7000000
theorem nine_threshold_75_v53 (R : Pivot52 F) (C : RootUpperData R) {Z : Family α} {M : Finset α}
    (hz : Z⊆lower F R.z) (hm : ∀ B∈Z,B⊆M) (_hMV : M ⊆ rootVarying F R.z)
    (hZ : ∀ x∈rootVarying F R.z,freq Z x+5≤Z.card) :
    ∀ q∈rootVarying F R.z, 5≤(C.Q q∩M).card := by
  intro q hq
  have ha := cut_absorbs R.base.minimal.1.1 R.z
  have hcap := hZ q hq
  change (Z.filter (fun A=>q∈A)).card+5≤Z.card at hcap
  have hsum := Finset.card_filter_add_card_filter_not (s:=Z) (fun A=>q∈A)
  let D := C.Q q∩M
  by_contra! h
  have hd' : D.card≤4 := by unfold D; omega
  have ht := tiny_triples_v50 R.base D hd'
  have hb : Z.filter (fun A=>q∉A) ⊆ insert ∅ (insert D ((crownTriplesV22 F).filter (fun A=>A⊆D))) := by
    intro A hA
    obtain ⟨hA,hqA⟩ := Finset.mem_filter.mp hA
    have hf := (Finset.mem_filter.mp (hz hA)).1
    obtain ⟨hQ,hQq,hmx⟩ := C.threshold q hq
    have hsub : A⊆D := by
      refine Finset.subset_inter ?_ (hm A hA)
      exact Finset.Subset.trans (show A⊆A∪C.Q q from Finset.subset_union_left)
        (hmx _ (ha A (hz hA) _ hQ) (by simp [hqA,hQq]))
    by_cases h0 : A=∅
    · exact Finset.mem_insert.mpr (Or.inl h0)
    have h3 := root_nonempty_rank_three R.base hf h0
    by_cases h4 : D.card≤A.card
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inl (Finset.eq_of_subset_of_card_le hsub h4))))
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf,by omega⟩,hsub⟩))))
  have := (Finset.card_le_card hb).trans (Finset.card_insert_le _ _)
  have := Finset.card_insert_le D ((crownTriplesV22 F).filter (fun A=>A⊆D))
  omega

theorem nine_rank_cap_77_v54 (R : Pivot52 F) (hk : R.base.k=38) (hd : R.d=9) (hh : 26≤R.h ∧ R.h≤29)
    {Z : Family α} {M : Finset α} (hz : Z⊆lower F R.z)
    (hM : M⊆rootVarying F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : 28≤Z.card ∧ R.h<Z.card)
    (hfreq : ∀ x∈rootVarying F R.z,freq Z x+5≤Z.card) :
    (∑ B∈lower F R.z,(B∩M).card)+3*(R.h-10) ≤ M.card*29+(9-M.card)*(R.h-10)+7+(R.h+5-Z.card) := by
  obtain ⟨C⟩ := root_upper_data R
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
    exact Finset.mem_image.mpr ⟨_,upper_UC R.base.minimal.1.1 _ _ hX _ hY,Finset.union_inter_distrib_right _ _ _⟩
  have hsub : ∀ A∈H,A⊆V := by
    intro A ha
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.inter_subset_right
  have habs := cut_absorbs R.base.minimal.1.1 R.z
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
        nine_threshold_75_v53 R C hz hv (Finset.Subset.refl V) hfreq q hq
      omega
  have hmiss : ∀ x∈V, ∃ A∈H,A∉K ∧ x∉A := by
    intro x hx
    have hQ := C.threshold x hx
    refine ⟨_,Finset.mem_image_of_mem f hQ.1,?_,fun h=>hQ.2.1 (Finset.mem_inter.mp h).1⟩
    intro h
    obtain ⟨T,hT,he⟩ := Finset.mem_image.mp h
    exact C.selectedNot x hx (inj (C.sub hT) hQ.1 he ▸ hT)
  have hs := Nine51.rank77 hu hsub hKH (by omega) (by omega) (by omega) hsmall hmiss hv hr (by omega) ha
  have hb : crownRankSum K = ∑ x∈V,freq C.K x := by
    unfold crownRankSum K
    rw [Finset.sum_image hi]
    exact trace_incidence_v50 C.K V
  have hcap : ∀ x∈M, freq (lower F R.z) x + freq C.K x ≤ 29 := by
    intro x hx
    have := basic_upper_frequency_budget habs C.sub C.threshold C.inj C.topMem
      C.topFull C.topNot C.selectedNot (fun _ hy=>root_varying_combined_cap R hy) (hM hx)
    change freq (lower F R.z) x + freq C.K x + R.d ≤ R.base.k at this
    omega
  have h := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have hlost : (∑ x∈V\M,freq C.K x) ≤ ∑ _x∈V\M,(R.h-10) := by
    apply Finset.sum_le_sum
    intro x _
    have hlx : freq C.K x ≤ C.K.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hcM : (V\M).card = 9-M.card := by
    have hh' : (V\M).card + M.card = V.card := Finset.card_sdiff_add_card_eq_card hM
    omega
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hcM] at hlost
  have hh' : (∑ x∈V\M,freq C.K x)+(∑ x∈M,freq C.K x) = ∑ x∈V,freq C.K x :=
    Finset.sum_sdiff hM
  rw [trace_incidence_v50]
  have he : K.card=R.h-10 := by omega
  rw [he] at hs
  have h5 : R.h-10+15=R.h+5 := by omega
  rw [h5] at hs
  omega


theorem nine_two_trace_77_v54 (R : Pivot52 F) (hk : R.base.k=38) (hj : 2≤R.j) :
    let J := rootCommon F R.z
    let A := lower F R.z
    let Y := A.filter (fun B => (B∩J).Nonempty)
    (Y.image (fun T => T∩J)).card=2 → R.g+5≤Y.card ∧ R.h+Y.card≤38 := by
  intro J A Y hI
  let I := Y.image (fun T=>T∩J)
  let G := fullTrace A J
  have hJ : J.Nonempty := Finset.card_pos.mp (show 0<J.card from lt_of_lt_of_le (by decide) hj)
  have hG : 5≤G.card := root_g_ge_five R
  have hfull : J∈I := by
    obtain ⟨T,ht⟩ := Finset.card_pos.mp (show 0<G.card by omega)
    obtain ⟨ha,hs⟩ := Finset.mem_filter.mp ht
    have he : T∩J=J := Finset.inter_eq_right.mpr hs
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ha,he.symm ▸ hJ⟩,he⟩
  have hproper : ∃ S∈I,S≠J := by
    by_contra! h
    have hs : I ⊆ {J} := fun _ hx=>Finset.mem_singleton.mpr (h _ hx)
    have hc := Finset.card_le_card hs
    rw [Finset.card_singleton] at hc
    change I.card=2 at hI
    omega
  obtain ⟨S,hS,hne⟩ := hproper
  have heq : ({S,J}: Family α) = I := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hS (Finset.singleton_subset_iff.mpr hfull))
    change I.card=2 at hI
    simp [hne,hI]
  have hs : S ⊆ J ∧ S.Nonempty := by
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hS
    exact ⟨Finset.inter_subset_right,(Finset.mem_filter.mp ht).2⟩
  obtain ⟨x,hx⟩ := hs.2
  have hxJ := hs.1 hx
  obtain ⟨y,hy,hyS⟩ := Finset.not_subset.mp (show ¬J⊆S from fun h=>hne (Finset.Subset.antisymm hs.1 h))
  have hall : ∀ T∈Y,x∈T ∧ (y∈T → J⊆T) := by
    intro T ht
    have h : T∩J∈I := Finset.mem_image.mpr ⟨T,ht,rfl⟩
    rw [←heq,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h
    · exact ⟨(Finset.mem_inter.mp (show x∈T∩J from h.symm ▸ hx)).1,
        fun hyT=>False.elim (hyS (h ▸ Finset.mem_inter.mpr ⟨hyT,hy⟩))⟩
    exact ⟨(Finset.mem_inter.mp (show x∈T∩J from h.symm ▸ hxJ)).1,fun _=>Finset.inter_eq_right.mp h⟩
  have hf : ∀ i∈J, freq A i+R.h=freq F i := by
    intro i hi
    obtain ⟨hn,_,ha⟩ := root_common_mem.mp hi
    have hcol : column (upper F R.z) i=upper F R.z := by
      ext T
      exact ⟨fun h=>(Finset.mem_filter.mp h).1,fun h=>Finset.mem_filter.mpr ⟨h,ha T h⟩⟩
    have hi' := lower_upper_freq_identity F hn
    have hu : freq (upper F R.z) i=R.h := by unfold freq;rw [hcol];rfl
    rw [hu] at hi'
    exact hi'
  have hcolx : column A x=Y :=
    Finset.Subset.antisymm (fun _ ht=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
      ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht).2,hxJ⟩⟩⟩)
      (fun T ht=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,(hall T ht).1⟩)
  have hcoly : column A y=G := by
    apply Finset.Subset.antisymm
    · intro T ht
      obtain ⟨ha,hyT⟩ := Finset.mem_filter.mp ht
      have hm : T∈Y := Finset.mem_filter.mpr ⟨ha,⟨y,Finset.mem_inter.mpr ⟨hyT,hy⟩⟩⟩
      exact Finset.mem_filter.mpr ⟨ha,(hall T hm).2 hyT⟩
    intro T ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2 hy⟩
  have himp : ProperImpliesV23 F y x := by
    refine ⟨fun e=>hyS (e.symm ▸ hx),?_⟩
    intro T ht hyT
    by_cases hz : R.z∈T
    · have hu : T.erase R.z ∈ upper F R.z :=
        Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,hz⟩,rfl⟩
      exact (Finset.mem_erase.mp ((root_common_mem.mp hxJ).2.2 _ hu)).2
    exact (hall T (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht,hz⟩,
      ⟨y,Finset.mem_inter.mpr ⟨hyT,hy⟩⟩⟩)).1
  have hgap := root_imp_gap_v23 R.base (root_common_mem.mp hy).2.1 himp
  have hcap := root_cap R.base x
  have hx' := hf x hxJ
  have hy' := hf y hy
  unfold freq at hx' hy'
  rw [hcolx] at hx'
  rw [hcoly] at hy'
  change Y.card+R.h=freq F x at hx'
  change G.card+R.h=freq F y at hy'
  change G.card+5≤Y.card ∧ R.h+Y.card≤38
  omega


#print axioms nine_rank_cap_77_v54
#print axioms nine_two_trace_77_v54
end Frankl78.Pivot52
