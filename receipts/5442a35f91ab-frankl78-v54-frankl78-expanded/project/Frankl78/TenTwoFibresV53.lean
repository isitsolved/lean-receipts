import Frankl78.TenFibreV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem ten_two_fibres_v53 (R : Root F) (hk : R.k=37) (hj : R.j=2) (hd : R.d=10)
    (hh : R.h=28) {M : Finset α} {Y Z : Family α}
    (hy : Y=(lower F R.z).filter (fun T=>(T∩rootCommon F R.z).Nonempty))
    (hz : Z=lower F R.z \ Y) (hm : M∈Z) (hmax : ∀ B∈Z,B⊆M) (h6 : 6≤M.card)
    (h34 : 34≤Z.card) (hs : 5≤Y.card-R.g)
    (hcap : ∀ T∈Y,(Y.filter (fun D=>D∩rootCommon F R.z=T∩rootCommon F R.z)).card≤6)
    (hsmall : ∀ T∈Y,T∩rootCommon F R.z≠rootCommon F R.z →
      (Y.filter (fun D=>D∩rootCommon F R.z=T∩rootCommon F R.z)).card≤4) :
    4*Y.card+3*M.card+4+(if Z.card=34 then 1 else 0) ≤ (∑ T∈Y,(T∩M).card)+12 := by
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
  have hc : ∀ x∈M,freq Z x≤27 := by
    intro x hx
    have hxV : x∈V := by
      have hz' := (Finset.mem_filter.mp (hZA hm)).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e=>hz' (e ▸ hx),crown_member_ground (hsub hm) hx⟩,
        fun h=>Finset.not_mem_empty x (hz0 M hm ▸ Finset.mem_inter.mpr ⟨hx,h⟩)⟩
    have hle : freq Z x≤freq A x := Finset.card_le_card (Finset.filter_subset_filter _ hZA)
    have h := root_basic_lower_cap R hxV
    change freq A x+R.d≤R.k at h
    omega
  have hi3 : I.card=3 := by
    have hlow : 3≤I.card := by
      unfold I
      rw [hy]
      exact root_three_traces_v50 R (by omega) (by omega)
    have hsub : I⊆J.powerset.erase ∅ := by
      intro S hS
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
      have hn : (T∩J).Nonempty := hneY _ hT
      exact Finset.mem_erase.mpr ⟨hn.ne_empty,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    have h := Finset.card_le_card hsub
    have he := Finset.card_erase_add_one (show ∅∈J.powerset by simp)
    rw [Finset.card_powerset,hJ] at he
    omega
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
  have hp : ∀ S∈I, C S≤6 ∧ (S≠J → C S≤4) ∧ 1≤C S ∧
      4*C S+M.card+min 2 (C S-1)≤N S+4+(if C S=6 ∧ Z.card=34 then 1 else 0) := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    have hn : (W (f T)).Nonempty := ⟨T,Finset.mem_filter.mpr ⟨hT,rfl⟩⟩
    refine ⟨hcap T hT,hsmall T hT,Finset.card_pos.mpr hn,ten_fibre_v53 R hsub huZ h0 hm hmax h6 h34 hc hn (hcap T hT) ?_⟩
    intro B hB D hD
    obtain ⟨hD,he⟩ := Finset.mem_filter.mp hD
    have hE : f (B∪D)=f T := by unfold f;rw [Finset.union_inter_distrib_right,hz0 B hB,Finset.empty_union];exact he
    have hne : (T∩J).Nonempty := hneY _ hT
    have hne' : ((B∪D)∩J).Nonempty := by change (f (B∪D)).Nonempty;rw [hE];exact hne
    exact Finset.mem_filter.mpr ⟨hy.symm ▸ Finset.mem_filter.mpr ⟨hu _ (hZA hB) _ (hYA hD),hne'⟩,hE⟩
  have hproj : ∀ T∈Y,f T∈I := fun _ h=>Finset.mem_image_of_mem f h
  have hsize : ∑ S∈I,C S = Y.card := (Finset.card_eq_sum_card_fiberwise hproj).symm
  have hsum : ∑ S∈I,N S=∑ T∈Y,(T∩M).card := Finset.sum_fiberwise_of_maps_to hproj _
  have hcnt : Z.card+Y.card=A.card := by rw [hz];exact Finset.card_sdiff_add_card_eq_card hYA
  have ha : A.card+R.h=2*R.k+1 := root_lower_card R
  have hpair := Finset.card_erase_add_one hJI
  obtain ⟨S,T,hn,heq⟩ := Finset.card_eq_two.mp (show (I.erase J).card=2 by omega)
  have hS := Finset.mem_erase.mp (show S∈I.erase J by rw [heq];simp)
  have hT := Finset.mem_erase.mp (show T∈I.erase J by rw [heq];simp)
  have heC := Finset.sum_erase_add I C hJI
  have heN := Finset.sum_erase_add I N hJI
  rw [hsize,heq,Finset.sum_pair hn] at heC
  rw [hsum,heq,Finset.sum_pair hn] at heN
  obtain ⟨_,hS4,hS1,hSp⟩ := hp S hS.2
  obtain ⟨_,hT4,hT1,hTp⟩ := hp T hT.2
  obtain ⟨hJ6,_,_,hJp⟩ := hp J hJI
  have := hS4 hS.1
  have := hT4 hT.1
  rw [if_neg (by omega)] at hSp hTp
  split at hJp <;> split <;> omega
#print axioms ten_two_fibres_v53
end Frankl78
