import Frankl78.TenFiveImagesV54
import Frankl78.TenExteriorUpperV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2700000

theorem exterior77 (R : Root F) (hk : R.k=38) (hj : R.j=2) (hh : 28≤R.h ∧ R.h≤29)
    {Y Z : Family α} {M : Finset α} (hy : Y=(lower F R.z).filter (fun T=>(T∩rootCommon F R.z).Nonempty))
    (hz : Z=lower F R.z \ Y) (h34 : 34≤Z.card) (hv : ∀ A∈Z,A⊆rootVarying F R.z)
    (hcap : ∀ T∈Y,(Y.filter (fun D=>D∩rootCommon F R.z=T∩rootCommon F R.z )).card≤7)
    (hsmall : ∀ T∈Y,T∩rootCommon F R.z≠rootCommon F R.z →
      (Y.filter (fun D=>D∩rootCommon F R.z=T∩rootCommon F R.z )).card≤5)
    (hm : M∈Z) (hmax : ∀ A∈Z,A⊆M) (h0 : ∅∈Z) (hmin : ∀ A∈Z,A≠∅→3≤A.card)
    (hrank : crownRankSum Z+80+5≤5*Z.card+7*M.card)
    (h3 : 3≤(Y.image (fun T=>T∩rootCommon F R.z)).card ∨ 39≤Z.card) :
    (∀ T∈F,T∉Z→4≤T.card) ∧ ((F \ Z).filter (fun T=>T.card=4)).card≤36-Z.card := by
  let V := rootVarying F R.z
  let J := rootCommon F R.z
  let W := insert R.z J
  let H := column F R.z
  have hH : H.card=R.h := (upper_card F R.z).symm
  have hJ : J.card=2 := hj
  have hzJ : R.z∉J := fun h=>(root_common_mem.mp h).1 rfl
  have hW : W.card=3 := by simp [W,hzJ,hJ]
  have hsub : ∀ B∈Z,B∈lower F R.z ∧ B∩J=∅ := by
    intro B hb
    rw [hz] at hb
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hb
    rw [hy] at hn
    exact ⟨ha,Finset.not_nonempty_iff_eq_empty.mp (fun h=>hn (Finset.mem_filter.mpr ⟨ha,h⟩))⟩
  have hv' : ∀ T∈F, (T∩V).card+(T∩W).card≤T.card := by
    intro T _
    have hd : Disjoint (T∩V) (T∩W) := by
      apply Finset.disjoint_left.mpr
      intro x h1 h2
      obtain ⟨hxz,hxj⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2
      exact hxj ((Finset.mem_insert.mp (Finset.mem_inter.mp h2).2).resolve_left (Finset.mem_erase.mp hxz).1)
    rw [←Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hlow : ∀ T∈Y,5≤T.card := by
    intro T ht
    have hY := ht
    rw [hy] at hY
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp hY
    have hm := hv' T (Finset.mem_filter.mp ha).1
    have hsub' : T∩J ⊆ T∩W := Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.subset_insert _ _)
    have hsize := Finset.card_le_card hsub'
    have hpos := Finset.card_pos.mpr hn
    have hjoin : Z.image (fun A=>A∪T) ⊆ Y.filter (fun D=>D∩J=T∩J) := by
      intro D hd
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨ha',h0⟩ := hsub _ hA
      have he : (A∪T)∩J=T∩J := by rw [Finset.union_inter_distrib_right,h0,Finset.empty_union]
      rw [hy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨lower_UC R.minimal.1.1 R.z _ ha' _ ha,he.symm ▸ hn⟩,he⟩
    have h := small_images (T:=T) hv
    by_contra! h4
    change Z.card≤_*2^(T∩V).card at h
    change (T∩J).Nonempty at hn
    have hpos' := Finset.card_pos.mpr hn
    by_cases he : T∩J=J
    · rw [he,hJ] at hsize
      have := Nat.mul_le_mul ((Finset.card_le_card hjoin).trans (hcap T ht))
        (Nat.pow_le_pow_right (by decide : 0<2) (show (T∩V).card≤2 by omega))
      omega
    have hcard := Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl T) (hv M ‹M∈Z›))
    change (T∩M).card≤(T∩V).card at hcard
    exact no_five_images77 (T:=T) h34 ‹M∈Z› hmax h0 hmin hrank (by omega)
      ((Finset.card_le_card hjoin).trans (hsmall T ht he))
  have hhigh : ∀ T∈H, W⊆T ∧ 4≤T.card := by
    intro T ht
    obtain ⟨hf,hzt⟩ := Finset.mem_filter.mp ht
    have ht' : T.erase R.z∈upper F R.z :=
      Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hf,hzt⟩,rfl⟩
    have hw : W⊆T := Finset.insert_subset hzt (fun x hx=>
      (Finset.mem_erase.mp ((root_common_mem.mp hx).2.2 _ ht')).2)
    refine ⟨hw,?_⟩
    have hm := hv' _ hf
    rw [Finset.inter_eq_right.mpr hw,hW] at hm
    by_contra! h3
    have hs : Z.image (fun A=>A∪T)⊆H := by
      intro D hd
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_filter.mpr ⟨R.minimal.1.1 _ (Finset.mem_filter.mp (hsub _ hA).1).1 _ hf,
        Finset.mem_union_right _ hzt⟩
    have h := small_images (T:=T) hv
    rw [show (T∩rootVarying F R.z).card=0 from show (T∩V).card=0 by omega] at h
    have := Finset.card_le_card hs
    omega
  have hx : ∀ T∈F,T∉Z→T∉H→5≤T.card := by
    intro T ht hZ hhn
    apply hlow
    rw [hz] at hZ
    have hA : T∈lower F R.z := Finset.mem_filter.mpr ⟨ht,fun h=>hhn (Finset.mem_filter.mpr ⟨ht,h⟩)⟩
    exact Classical.byContradiction (fun h=>hZ (Finset.mem_sdiff.mpr ⟨hA,h⟩))
  constructor
  · intro T ht hZ
    by_cases h : T∈H
    · exact (hhigh _ h).2
    exact Nat.le_trans (by decide : 4≤5) (hx T ht hZ h)

  have hcol := exterior_upper77b R hk hj (by omega) hy hz h34 hm hv hmax h3
  have hi : (F \ Z).filter (fun T=>T.card=4) ⊆ (column F R.z).filter (fun T=>T.card=4) := by
    intro T ht
    obtain ⟨ht,h4⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp ht
    have hh' : T∈H := Classical.byContradiction (fun h=>by have := hx T hf hn h;omega)
    exact Finset.mem_filter.mpr ⟨hh',h4⟩
  exact (Finset.card_le_card hi).trans (by omega)
#print axioms exterior77
end Frankl78.D10V53
