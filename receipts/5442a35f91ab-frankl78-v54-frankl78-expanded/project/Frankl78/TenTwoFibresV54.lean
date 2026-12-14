import Frankl78.TenFibreV54
import Frankl78.NineTwo77V54
import Frankl78.TenSizes77V54
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem ten_two_fibres_v54 (R : Root F) (hk : R.k=38) (hj : R.j=2) (hd : R.d=10)
    (hh : 28≤R.h ∧ R.h≤29) {M : Finset α} {Y Z : Family α}
    (hy : Y=(lower F R.z).filter (fun T=>(T∩rootCommon F R.z).Nonempty))
    (hz : Z=lower F R.z \ Y) (hm : M∈Z) (hmax : ∀ B∈Z,B⊆M) (h6 : 6≤M.card)
    (h34 : 34≤Z.card) (hs : 5≤Y.card-R.g)
    (hcap : ∀ T∈Y,(Y.filter (fun D=>D∩rootCommon F R.z=T∩rootCommon F R.z)).card≤7)
    (hsmall : ∀ T∈Y,T∩rootCommon F R.z≠rootCommon F R.z →
      (Y.filter (fun D=>D∩rootCommon F R.z=T∩rootCommon F R.z)).card≤5) :
    4*Y.card+3*M.card+4 ≤ (∑ T∈Y,(T∩M).card)+12 := by
  let V := rootVarying F R.z
  let J := rootCommon F R.z
  let A := lower F R.z
  let f := fun T : Finset α=>T∩J
  let I := Y.image f
  let W := fun S=>Y.filter (fun T=>f T=S)
  let C := fun S=>(W S).card
  let N := fun S=>∑ T∈W S,(T∩M).card
  have hV : V.card=10 := hd
  have hJ : J.card=2 := hj
  have hu := lower_UC R.minimal.1.1 R.z
  have hYA : Y⊆A := hy.symm ▸ Finset.filter_subset _ _
  have hneY : ∀ T∈Y,(T∩J).Nonempty := by
    intro T ht
    rw [hy] at ht
    exact (Finset.mem_filter.mp ht).2
  have hZA : Z⊆A := hz.symm ▸ Finset.sdiff_subset
  have hsub : Z⊆F := fun _ h=>(Finset.mem_filter.mp (hZA h)).1
  have h0 : ∅∈Z := by
    rw [hz,hy]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩,by simp⟩
  have hz0 : ∀ B∈Z,B∩J=∅ := by
    intro B hb
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro h
    have hy' : B∈Y := hy.symm ▸ Finset.mem_filter.mpr ⟨hZA hb,h⟩
    exact (Finset.mem_sdiff.mp (show B∈A\Y from hz ▸ hb)).2 hy'
  have huZ : UC Z := by
    intro B hb D hd
    have he : (B∪D)∩J=∅ := by rw [Finset.union_inter_distrib_right,hz0 B hb,hz0 D hd,Finset.empty_union]
    rw [hz]
    refine Finset.mem_sdiff.mpr ⟨hu _ (hZA hb) _ (hZA hd),?_⟩
    intro h
    have hne : ((B∪D)∩J).Nonempty := hneY _ h
    exact hne.ne_empty he
  have hcJ : C J=R.g := by
    have he : W J=fullTrace A J := by
      ext T
      constructor
      · intro h
        obtain ⟨ht,he⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hYA ht,Finset.inter_eq_right.mp he⟩
      intro h
      obtain ⟨ht,hs⟩ := Finset.mem_filter.mp h
      have he := Finset.inter_eq_right.mpr hs
      have hne : (T∩J).Nonempty := he.symm ▸ Finset.card_pos.mp (show 0<J.card by omega)
      exact Finset.mem_filter.mpr ⟨hy.symm ▸ Finset.mem_filter.mpr ⟨ht,hne⟩,he⟩
    exact congrArg Finset.card he
  have hg := root_g_ge_five R
  have hJI : J∈I := by
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<(W J).card by change 0<C J;omega)
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mp hT⟩
  have hproj : ∀ T∈Y,f T∈I := fun _ h=>Finset.mem_image_of_mem f h
  have hsize : ∑ S∈I,C S = Y.card := (Finset.card_eq_sum_card_fiberwise hproj).symm
  have hsum : ∑ S∈I,N S=∑ T∈Y,(T∩M).card := Finset.sum_fiberwise_of_maps_to hproj _
  have hcnt : Z.card+Y.card=A.card := by rw [hz];exact Finset.card_sdiff_add_card_eq_card hYA
  have ha : A.card+R.h=2*R.k+1 := root_lower_card R
  have hpair := Finset.card_erase_add_one hJI
  have hi2 : 2≤I.card := by
    by_contra! h
    have he : I.erase J=∅ := Finset.card_eq_zero.mp (by omega)
    have h1 := Finset.sum_erase_add I C hJI
    rw [he,Finset.sum_empty,hsize,hcJ] at h1
    omega
  have hi3 : I.card≤3 := by
    have hsub : I⊆J.powerset.erase ∅ := by
      intro S hS
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
      have hn : (T∩J).Nonempty := hneY _ hT
      exact Finset.mem_erase.mpr ⟨hn.ne_empty,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    have h := Finset.card_le_card hsub
    have he := Finset.card_erase_add_one (show ∅∈J.powerset by simp)
    rw [Finset.card_powerset,hJ] at he
    omega
  have hc : ∀ x∈M,freq Z x≤26 := by
    intro x hx
    have hxV : x∈V := by
      have hz' := (Finset.mem_filter.mp (hZA hm)).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e=>hz' (e ▸ hx),crown_member_ground (hsub hm) hx⟩,
        fun h=>Finset.not_mem_empty x (hz0 M hm ▸ Finset.mem_inter.mpr ⟨hx,h⟩)⟩
    have hle : freq Z x≤freq A x := Finset.card_le_card (Finset.filter_subset_filter _ hZA)
    have h := root_basic_lower_cap R hxV
    change freq A x+R.d≤R.k at h
    have hfy : I⊆(column Y x).image f := by
      intro S hS
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
      have he : (M∪T)∩J=T∩J := by rw [Finset.union_inter_distrib_right,hz0 M hm,Finset.empty_union]
      have hmt : M∪T∈Y := by
        rw [hy]
        exact Finset.mem_filter.mpr ⟨hu _ (hZA hm) _ (hYA hT),by rw [he];exact hneY _ hT⟩
      exact Finset.mem_image.mpr ⟨M∪T,Finset.mem_filter.mpr ⟨hmt,Finset.mem_union_left _ hx⟩,he⟩
    have h2 : I.card≤freq Y x := (Finset.card_le_card hfy).trans Finset.card_image_le
    have heq : freq Z x+freq Y x=freq A x := by rw [hz];exact freq_sdiff_exact_v8 hYA x
    omega
  have hp : ∀ S∈I, C S≤7 ∧ (S≠J → C S≤5) ∧ 1≤C S ∧
      (4*C S+M.card+min 2 (C S-1)≤N S+4 ∨ 12*C S+Z.card+4*M.card≤4*N S+22) ∧
      (C S=5 → Z.card=39 → 4*C S+M.card+6≤N S+4) := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    have hn : (W (f T)).Nonempty := ⟨T,Finset.mem_filter.mpr ⟨hT,rfl⟩⟩
    refine ⟨hcap T hT,hsmall T hT,Finset.card_pos.mpr hn,ten_fibre_v54 R hsub huZ h0 hm hmax h6 h34 hc hn (hcap T hT) ?_⟩
    intro B hB D hD
    obtain ⟨hD,he⟩ := Finset.mem_filter.mp hD
    have hE : f (B∪D)=f T := by unfold f;rw [Finset.union_inter_distrib_right,hz0 B hB,Finset.empty_union];exact he
    have hne : (T∩J).Nonempty := hneY _ hT
    have hne' : ((B∪D)∩J).Nonempty := by change (f (B∪D)).Nonempty;rw [hE];exact hne
    exact Finset.mem_filter.mpr ⟨hy.symm ▸ Finset.mem_filter.mpr ⟨hu _ (hZA hB) _ (hYA hD),hne'⟩,hE⟩
  by_cases hi : I.card=2
  · have h2:=nine_two_trace_77_v54 R hk (by omega)
    have hi' : (Y.image (fun T=>T∩rootCommon F R.z)).card=2 := hi
    rw [hy] at hi'
    have hy' : Y.card+R.h≤38 := by
      have hx := (h2 hi').2
      rw [hy];omega
    obtain ⟨S,heq⟩ := Finset.card_eq_one.mp (show (I.erase J).card=1 by omega)
    have hS := Finset.mem_erase.mp (show S∈I.erase J by rw [heq];simp)
    have heC := Finset.sum_erase_add I C hJI
    have heN := Finset.sum_erase_add I N hJI
    rw [hsize,heq,Finset.sum_singleton] at heC
    rw [hsum,heq,Finset.sum_singleton] at heN
    have hSp := (hp S hS.2).2.2.2.2 (by omega) (by omega)
    have hJp := (hp J hJI).2.2.2.2 (by omega) (by omega)
    have hMV : M⊆V := by
      intro x hx
      have hz' := (Finset.mem_filter.mp (hZA hm)).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e=>hz' (e ▸ hx),crown_member_ground (hsub hm) hx⟩,
        fun h=>Finset.not_mem_empty x (hz0 M hm ▸ Finset.mem_inter.mpr ⟨hx,h⟩)⟩
    have := Finset.card_le_card hMV
    omega
  obtain ⟨S,T,hn,heq⟩ := Finset.card_eq_two.mp (show (I.erase J).card=2 by omega)
  have hS := Finset.mem_erase.mp (show S∈I.erase J by rw [heq];simp)
  have hT := Finset.mem_erase.mp (show T∈I.erase J by rw [heq];simp)
  have heC := Finset.sum_erase_add I C hJI
  have heN := Finset.sum_erase_add I N hJI
  rw [hsize,heq,Finset.sum_pair hn] at heC
  rw [hsum,heq,Finset.sum_pair hn] at heN
  obtain ⟨_,hS4,hS1,hSp,_⟩ := hp S hS.2
  obtain ⟨_,hT4,hT1,hTp,_⟩ := hp T hT.2
  obtain ⟨hJ6,_,_,hJp,_⟩ := hp J hJI
  have h5s := hS4 hS.1
  have h5t := hT4 hT.1
  have hs1 : 4*C S+M.card+min 2 (C S-1)≤N S+4 := by omega
  have ht1 : 4*C T+M.card+min 2 (C T-1)≤N T+4 := by omega
  have h7 : R.g=7 → R.h=28 ∧ C S≤3 ∧ C T≤3 := by
    intro hg7
    obtain ⟨t,ht⟩:=root_common_slack R (by omega)
    have ht2 := root_slack_two R t (by omega) ht
    obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
    have hb : ∀ q∈J,freq (properUnselected A J Q) q≤2 := by
      intro q hq
      have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J
        (fun _ hx=>⟨(root_common_mem.mp hx).1,(root_common_mem.mp hx).2.2⟩) Q hQ hq
      change R.h+R.j+R.g+freq (properUnselected A J Q) q≤R.k+1 at h
      omega
    have h3 : ∀ D∈I,D≠J → C D≤3 := by
      intro D hD hne
      obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hD
      exact Nine51.proper75 hQ hb hYA (hneY _ hB) (fun h=>hne (Finset.inter_eq_right.mpr h))
    exact ⟨by omega,h3 S hS.2 hS.1,h3 T hT.2 hT.1⟩
  clear hSp hTp
  by_cases h7' : R.g=7
  · obtain ⟨h28,hS3,hT3⟩:=h7 h7'
    omega
  omega
#print axioms ten_two_fibres_v54
theorem ten_two_traces_v54 (R : Root F) (hk : R.k=38) (hj : R.j=2) (hd : R.d=10)
    (hh : 28≤R.h ∧ R.h≤29) {Y Z : Family α}
    (hy : Y=(lower F R.z).filter (fun T=>(T∩rootCommon F R.z).Nonempty))
    (hz : Z=lower F R.z \ Y) :
    3≤(Y.image (fun T=>T∩rootCommon F R.z)).card ∨ 39≤Z.card := by
  have hs := (ten_two_sizes_v54 R hk hj hd hh hy hz).2.1
  let V := rootVarying F R.z
  let J := rootCommon F R.z
  let A := lower F R.z
  let f := fun T : Finset α=>T∩J
  let I := Y.image f
  let W := fun S=>Y.filter (fun T=>f T=S)
  let C := fun S=>(W S).card
  have hV : V.card=10 := hd
  have hJ : J.card=2 := hj
  have hu := lower_UC R.minimal.1.1 R.z
  have hYA : Y⊆A := hy.symm ▸ Finset.filter_subset _ _
  have hneY : ∀ T∈Y,(T∩J).Nonempty := by
    intro T ht
    rw [hy] at ht
    exact (Finset.mem_filter.mp ht).2
  have hcJ : C J=R.g := by
    have he : W J=fullTrace A J := by
      ext T
      constructor
      · intro h
        obtain ⟨ht,he⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hYA ht,Finset.inter_eq_right.mp he⟩
      intro h
      obtain ⟨ht,hs⟩ := Finset.mem_filter.mp h
      have he := Finset.inter_eq_right.mpr hs
      have hne : (T∩J).Nonempty := he.symm ▸ Finset.card_pos.mp (show 0<J.card by omega)
      exact Finset.mem_filter.mpr ⟨hy.symm ▸ Finset.mem_filter.mpr ⟨ht,hne⟩,he⟩
    exact congrArg Finset.card he
  have hg := root_g_ge_five R
  have hJI : J∈I := by
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<(W J).card by change 0<C J;omega)
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mp hT⟩
  have hproj : ∀ T∈Y,f T∈I := fun _ h=>Finset.mem_image_of_mem f h
  have hsize : ∑ S∈I,C S = Y.card := (Finset.card_eq_sum_card_fiberwise hproj).symm
  have hcnt : Z.card+Y.card=A.card := by rw [hz];exact Finset.card_sdiff_add_card_eq_card hYA
  have ha : A.card+R.h=2*R.k+1 := root_lower_card R
  have hpair := Finset.card_erase_add_one hJI
  have hi2 : 2≤I.card := by
    by_contra! h
    have he : I.erase J=∅ := Finset.card_eq_zero.mp (by omega)
    have h1 := Finset.sum_erase_add I C hJI
    rw [he,Finset.sum_empty,hsize,hcJ] at h1
    omega
  change 3≤I.card ∨ 39≤Z.card
  by_cases hi : I.card=2
  · have h2 := nine_two_trace_77_v54 R hk (by omega)
    have hi' : (Y.image (fun T=>T∩rootCommon F R.z)).card=2 := hi
    rw [hy] at hi'
    have hy' : Y.card+R.h≤38 := by
      have hx := (h2 hi').2
      rw [hy];omega
    omega
  omega
#print axioms ten_two_traces_v54
end Frankl78
