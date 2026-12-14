import Frankl78.TenTangentsV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2700000

theorem small_images {Z : Family α} {V T : Finset α} (hv : ∀ A∈Z,A⊆V) :
    Z.card≤(Z.image (fun A=>A∪T)).card*2^(T∩V).card := by
  rw [←Finset.card_powerset,←Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun A=>(A∪T,A∩T))
  · intro A ha
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,
      Finset.mem_powerset.mpr (fun x hx => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hx).2,hv A ha (Finset.mem_inter.mp hx).1⟩)⟩
  intro B _ C _ h
  have he : B ∪ T = C ∪ T ∧ B ∩ T = C ∩ T := Prod.mk.inj h
  ext x
  have hu := congrArg (fun D : Finset α => x ∈ D) he.1
  have hi := congrArg (fun D : Finset α => x ∈ D) he.2
  simp only [Finset.mem_union,Finset.mem_inter] at hu hi
  tauto

theorem exterior (R : Root F) (hj : R.j=2) (hh : R.h=28)
    {Y Z : Family α} (hy : Y=(lower F R.z).filter (fun T=>(T∩rootCommon F R.z).Nonempty))
    (hz : Z=lower F R.z \ Y) (h34 : 34≤Z.card) (hv : ∀ A∈Z,A⊆rootVarying F R.z)
    (hcap : ∀ T∈Y,(Y.filter (fun D=>D∩rootCommon F R.z=T∩rootCommon F R.z)).card≤6)
    (hsmall : ∀ T∈Y,T∩rootCommon F R.z≠rootCommon F R.z →
      (Y.filter (fun D=>D∩rootCommon F R.z=T∩rootCommon F R.z)).card≤4) :
    (∀ T∈F,T∉Z→4≤T.card) ∧ ((F \ Z).filter (fun T=>T.card=4)).card≤4 := by
  let V := rootVarying F R.z
  let J := rootCommon F R.z
  let W := insert R.z J
  let H := column F R.z
  have hH : H.card=28 := (upper_card F R.z).symm.trans hh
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
    have := Nat.mul_le_mul ((Finset.card_le_card hjoin).trans (hsmall T ht he))
      (Nat.pow_le_pow_right (by decide : 0<2) (show (T∩V).card≤3 by omega))
    omega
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
  let P := (activeGround F).filter (fun x=>insert x W∈H)
  have hi : (F \ Z).filter (fun T=>T.card=4) ⊆ P.image (fun x=>insert x W) := by
    intro T ht
    obtain ⟨ht,h4⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp ht
    have hh' : T∈H := Classical.byContradiction (fun h=>by have := hx T hf hn h;omega)
    have hw := (hhigh T hh').1
    obtain ⟨x,hx,hxw⟩ := Finset.not_subset.mp (show ¬T⊆W from fun h=>by have := Finset.card_le_card h;omega)
    have heq := Finset.eq_of_subset_of_card_le (Finset.insert_subset hx hw) (by simp [h4,hW,hxw])
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨crown_member_ground hf hx,heq.symm ▸ hh'⟩,heq⟩
  have hP : Disjoint P W := by
    apply Finset.disjoint_left.mpr
    intro x hx hw
    have := (hhigh _ (Finset.mem_filter.mp hx).2).2
    rw [Finset.insert_eq_of_mem hw,hW] at this
    omega
  have hh' : ∀ S⊆P, S∪W∈insert W H := by
    intro S hs
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      have h1 := (Finset.mem_filter.mp (hs (Finset.mem_insert_self x S))).2
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_insert.mp (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)) with h|h
      · simpa [Finset.insert_union,h] using h1
      have h2 := R.minimal.1.1 _ (Finset.mem_filter.mp h1).1 _ (Finset.mem_filter.mp h).1
      have he : insert x S ∪ W = insert x W ∪ (S∪W) := by ext; simp;tauto
      rw [he]
      exact Finset.mem_filter.mpr ⟨h2,Finset.mem_union_left _ (Finset.mem_filter.mp h1).2⟩
  have hpc : P.powerset.card ≤ (insert W H).card := by
    apply Finset.card_le_card_of_injOn (fun S=>S∪W)
    · exact fun S hs=>hh' S (Finset.mem_powerset.mp hs)
    intro S hs T ht he
    have hsd := Finset.disjoint_left.mp (Disjoint.mono_left (Finset.mem_powerset.mp hs) hP)
    have htd := Finset.disjoint_left.mp (Disjoint.mono_left (Finset.mem_powerset.mp ht) hP)
    ext x
    by_cases hw : x∈W
    · exact iff_of_false (fun h=>hsd h hw) (fun h=>htd h hw)
    have he' := congrArg (fun X : Finset α=>x∈X) he
    simpa only [Finset.mem_union,hw,or_false] using Iff.of_eq he'
  rw [Finset.card_powerset] at hpc
  apply ((Finset.card_le_card hi).trans Finset.card_image_le).trans
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤P.card by omega)
  have := Finset.card_insert_le W H
  omega
#print axioms exterior
end Frankl78.D10V53
