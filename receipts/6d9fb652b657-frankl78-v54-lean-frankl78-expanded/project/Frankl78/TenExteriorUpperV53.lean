import Frankl78.TenExteriorV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3900000

theorem exterior_upper77b (R : Root F) (hk : R.k=38) (hj : R.j=2) (hh : R.h=28 ∨ R.h=29)
    {Y Z : Family α} {M : Finset α} (hy : Y=(lower F R.z).filter (fun T=>(T∩rootCommon F R.z).Nonempty))
    (hz : Z=lower F R.z \ Y) (h34 : 34≤Z.card) (hm : M∈Z)
    (hv : ∀ A∈Z,A⊆rootVarying F R.z) (hmax : ∀ A∈Z,A⊆M)
    (h3 : 3≤(Y.image (fun T=>T∩rootCommon F R.z)).card ∨ 39≤Z.card) :
    ((column F R.z).filter (fun T=>T.card=4)).card + Z.card ≤ max 36 Z.card := by
  let V := rootVarying F R.z
  let J := rootCommon F R.z
  let W := insert R.z J
  let H := column F R.z
  let K := H.filter (fun T=>T.card=4)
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
  have hF : Z⊆F := fun _ h=>(Finset.mem_filter.mp (hsub _ h).1).1
  have hZW : ∀ B∈Z,Disjoint B W := by
    intro B hb
    apply Finset.disjoint_left.mpr
    intro x hx hw
    have hi := Finset.mem_sdiff.mp (hv B hb hx)
    exact hi.2 ((Finset.mem_insert.mp hw).resolve_left (Finset.mem_erase.mp hi.1).1)
  have hhigh : ∀ T∈K, W⊆T ∧ T∈F ∧ R.z∈T ∧ T.card=4 := by
    intro T ht
    obtain ⟨ht,h4⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,hzt⟩ := Finset.mem_filter.mp ht
    have ht' : T.erase R.z∈upper F R.z :=
      Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hf,hzt⟩,rfl⟩
    exact ⟨Finset.insert_subset hzt (fun x hx=>
      (Finset.mem_erase.mp ((root_common_mem.mp hx).2.2 _ ht')).2),hf,hzt,h4⟩
  change K.card+Z.card≤_
  by_cases he : K.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    omega
  obtain ⟨T,ht⟩ := he
  obtain ⟨hw,hf,hzt,h4⟩ := hhigh T ht
  obtain ⟨x,hx,hxw⟩ := Finset.not_subset.mp (show ¬T⊆W from fun h=>by have := Finset.card_le_card h;omega)
  have heq : insert x W=T := Finset.eq_of_subset_of_card_le (Finset.insert_subset hx hw) (by simp [h4,hW,hxw])
  have hjoin : ∀ A∈Z,A∪T∈H := fun A ha=>Finset.mem_filter.mpr
    ⟨R.minimal.1.1 A (hF ha) T hf,Finset.mem_union_right _ hzt⟩
  have hdis : ∀ A∈Z,x∉A→Disjoint A T := by
    intro A ha hn
    apply Finset.disjoint_left.mpr
    intro i hi hit
    rw [←heq] at hit
    exact Finset.disjoint_left.mp (hZW A ha) hi ((Finset.mem_insert.mp hit).resolve_left
      (fun e=>hn (e ▸ hi)))
  have hdif : ∀ A∈Z,x∉A → (A∪T)\T=A := by
    intro A ha hn
    ext i
    by_cases h : i∈T
    · simp [h,show i∉A from fun hi=>Finset.disjoint_left.mp (hdis A ha hn) hi h]
    simp [h]
  have hxm : x∈M := by
    by_contra h
    have hi : Z.card≤H.card := by
      apply Finset.card_le_card_of_injOn (fun A=>A∪T) hjoin
      intro A ha B hb he
      exact (hdif A ha (fun h'=>h (hmax A ha h'))).symm.trans
        ((congrArg (fun D=>D \ T) he).trans (hdif B hb (fun h'=>h (hmax B hb h'))))
    omega
  let f := fun A : Finset α=>if x∈A then A else A∪T
  let X := Z.image f
  let L := Y.image (fun A=>M∪A)
  have hf' : ∀ A∈Z,f A∈column F x ∧ f A \ T ⊆ A := by
    intro A ha
    unfold f
    by_cases h : x∈A
    · rw [if_pos h]
      exact ⟨Finset.mem_filter.mpr ⟨hF ha,h⟩,Finset.sdiff_subset⟩
    rw [if_neg h,hdif _ ha h]
    exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hjoin A ha)).1,Finset.mem_union_right _ hx⟩,Finset.Subset.refl _⟩
  have hZ : X.card=Z.card := by
    apply Finset.card_image_of_injOn
    intro A ha B hb he
    have hza := (Finset.mem_filter.mp (hsub _ ha).1).2
    have hzb := (Finset.mem_filter.mp (hsub _ hb).1).2
    unfold f at he
    split_ifs at he with h1 h2 h3
    · exact he
    · exact False.elim (hza (he.symm ▸ Finset.mem_union_right B hzt))
    · exact False.elim (hzb (he ▸ Finset.mem_union_right A hzt))
    · exact (hdif A ha h1).symm.trans ((congrArg (fun D=>D \ T) he).trans (hdif B hb h3))
  have hX : X⊆column F x := by
    intro D hd
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hd
    exact (hf' A ha).1
  have hsizeX : X.card≤38 := (Finset.card_le_card hX).trans ((root_cap R x).trans hk.le)
  have h3 := h3.resolve_right (by omega)
  have hL : 3≤L.card := by
    have hi : Y.image (fun A=>A∩J) ⊆ L.image (fun A=>A∩J) := by
      intro D hd
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨M∪A,Finset.mem_image.mpr ⟨A,ha,rfl⟩,by
        rw [Finset.union_inter_distrib_right,(hsub _ hm).2,Finset.empty_union]⟩
    exact h3.trans ((Finset.card_le_card hi).trans Finset.card_image_le)
  have hYL : ∀ A∈L,A∈column F x ∧ R.z∉A ∧ (A∩J).Nonempty := by
    intro D hd
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hd
    rw [hy] at ha
    obtain ⟨ha,hj⟩ := Finset.mem_filter.mp ha
    obtain ⟨hA,hz⟩ := Finset.mem_filter.mp ha
    have hmz := (Finset.mem_filter.mp (hsub _ hm).1).2
    exact ⟨Finset.mem_filter.mpr ⟨R.minimal.1.1 _ (hF hm) _ hA,Finset.mem_union_left _ hxm⟩,
      by simp [hmz,hz],by rw [Finset.union_inter_distrib_right,(hsub _ hm).2,Finset.empty_union];exact hj⟩
  have hXL : Disjoint X L := by
    apply Finset.disjoint_left.mpr
    intro D hd he
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨_,hn,hj⟩ := hYL _ he
    unfold f at hn hj
    split_ifs at hn hj
    · exact hj.ne_empty (hsub _ ha).2
    exact hn (Finset.mem_union_right _ hzt)
  have hcol : X∪L⊆column F x := by
    refine Finset.union_subset ?_ (fun A ha=>(hYL A ha).1)
    intro D hd
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hd
    exact (hf' A ha).1
  have hsize := Finset.card_le_card hcol
  have hmaxx : (column F x).card≤38 := (root_cap R x).trans hk.le
  have hsize' := Finset.card_union_of_disjoint hXL
  have hK : (K.erase T).card≤(column F x \ (X∪L)).card := by
    apply Finset.card_le_card_of_injOn (fun D=>T∪D)
    · intro D hd
      obtain ⟨hne,hD⟩ := Finset.mem_erase.mp hd
      obtain ⟨hwD,hfD,_,h4D⟩ := hhigh D hD
      have hs : (T∪D).card=5 := by
        have hi := Finset.card_union_add_card_inter T D
        have hv := Finset.card_le_card (Finset.subset_inter hw hwD)
        have hn := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨show T⊆T∪D from Finset.subset_union_left,fun e=>hne
            (Finset.eq_of_subset_of_card_le (show D⊆T from e.symm ▸ (Finset.subset_union_right : D⊆T∪D))
              (by omega))⟩)
        omega
      have hn : T∪D∉X∪L := by
        intro he
        have hzU : R.z∈T∪D := Finset.mem_union_left _ hzt
        rcases Finset.mem_union.mp he with he|he
        · obtain ⟨A,ha,hA⟩ := Finset.mem_image.mp he
          unfold f at hA
          split_ifs at hA with h
          · exact (Finset.mem_filter.mp (hsub _ ha).1).2 (hA.symm ▸ hzU)
          rw [←hA,Finset.card_union_of_disjoint (hdis A ha h)] at hs
          have := root_nonempty_rank_three R (hF ha) (by intro h;rw [h,Finset.card_empty] at hs;omega)
          omega
        exact (hYL _ he).2.1 hzU
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨R.minimal.1.1 _ hf _ hfD,Finset.mem_union_left _ hx⟩,hn⟩
    intro A ha D hd he
    have her : ∀ E∈K.erase T, (T∪E).erase x=E := by
      intro E he
      obtain ⟨hne,he⟩ := Finset.mem_erase.mp he
      obtain ⟨hwE,_,_,h4E⟩ := hhigh _ he
      have hn : x∉E := fun hxE=>hne (Finset.eq_of_subset_of_card_le
        (show T⊆E by rw [←heq];exact Finset.insert_subset hxE hwE) (by omega)).symm
      have hE : T∪E=insert x E := by rw [←heq,Finset.insert_union,Finset.union_eq_right.mpr hwE]
      rw [hE,Finset.erase_insert hn]
    exact (her A ha).symm.trans ((congrArg (fun U : Finset α=>U.erase x) he).trans (her D hd))
  have := Finset.card_erase_add_one ht
  have := Finset.card_sdiff_add_card_eq_card hcol
  omega
theorem exterior_upper77 (R : Root F) (hk : R.k=38) (hj : R.j=2) (hh : R.h=28 ∨ R.h=29)
    {Y Z : Family α} {M : Finset α} (hy : Y=(lower F R.z).filter (fun T=>(T∩rootCommon F R.z).Nonempty))
    (hz : Z=lower F R.z \ Y) (h34 : 34≤Z.card) (hm : M∈Z)
    (hv : ∀ A∈Z,A⊆rootVarying F R.z) (hmax : ∀ A∈Z,A⊆M)
    (h3 : 3≤(Y.image (fun T=>T∩rootCommon F R.z)).card) :
    ((column F R.z).filter (fun T=>T.card=4)).card + Z.card ≤ max 36 Z.card := by
  exact exterior_upper77b R hk hj hh hy hz h34 hm hv hmax (Or.inl h3)
#print axioms exterior_upper77
#print axioms exterior_upper77b
end Frankl78.D10V53
