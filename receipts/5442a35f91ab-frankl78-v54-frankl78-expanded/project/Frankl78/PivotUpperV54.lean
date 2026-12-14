import Frankl78.PivotUpperV53
import Frankl78.EightUpperV54
import Frankl78.SmallUpperV54
import Frankl78.TinyJointV54
namespace Frankl78.Pivot52
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 7000000
private theorem small_singletons54 {K : Family α} (hu : UC K) (hk : K.card≤30)
    (V : Finset α) (hs : ∀ A∈K,A⊆V) :
    (K.filter (fun T=>T.card=1)).card≤4 := by
  let P := V.filter (fun x=>({x} : Finset α)∈K)
  have hinc : K.filter (fun T=>T.card=1) ⊆ P.image (fun x=>({x} : Finset α)) := by
    intro T ht
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ht
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hc
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
      ⟨hs _ hm (Finset.mem_singleton_self _),hm⟩,rfl⟩
  have hsub : P.powerset ⊆ insert ∅ K := by
    intro S hS
    have hd := Finset.mem_powerset.mp hS
    clear hS
    induction S using Finset.induction_on with
    | empty => exact Finset.mem_insert_self _ _
    | @insert x S hx ih =>
      have h1 := (Finset.mem_filter.mp (hd (Finset.mem_insert_self x S))).2
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_insert.mp (ih (Finset.Subset.trans (Finset.subset_insert _ _) hd)) with h|h
      · simpa [h] using h1
      simpa using hu _ h1 S h
  have ht := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_powerset] at ht
  refine (Finset.card_le_card hinc).trans (Finset.card_image_le.trans ?_)
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤P.card by omega)
  omega


theorem small_upper54 (R : Pivot52 F) (_hd : R.d≤7) (hh : R.h≤30) {Z : Family α}
    (hz : Z ⊆ lower F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (_hl : 8≤Z.card) :
    (∑ B∈lower F R.z,(B∩rootVarying F R.z).card)+2*(R.h-R.d-1)+R.d*R.d ≤
      R.d*R.base.k+6 := by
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
  have hs : 2*K.card ≤ crownRankSum K + 6 := by
    have h4 := (Finset.card_le_card
      (Finset.filter_subset_filter (fun T=>T.card=1) hKH)).trans (small_singletons54 hu (by omega) V hsub)
    have hl' : (∑ T∈K,(2+(if 3≤T.card then 1 else 0) : ℕ)) ≤
        ∑ T∈K,(T.card+(if T.card=1 then 1 else 0)+(if T=∅ then 2 else 0)) := by
      apply Finset.sum_le_sum
      intro T _
      by_cases h0 : T=∅
      · simp [h0]
      have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      split_ifs <;> omega
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_boole] at hl'
    unfold crownRankSum
    split at hl'
    next he =>
      have him : Z.erase ∅ ⊆ K.filter (fun T=>3≤T.card) ∪ (H\K) := by
        intro B hB
        obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hB
        by_cases h : B∈K
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hr B hb hne⟩)
        have hBH : B∈H := by simpa using ha B hb ∅ (hKH he)
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hBH,h⟩)
      have hzcard : Z.card≤(Z.erase ∅).card+1 := by
        by_cases h : (∅ : Finset α)∈Z
        · exact (Finset.card_erase_add_one h).symm.le
        rw [Finset.erase_eq_of_not_mem h];omega
      have := Finset.card_sdiff_add_card_eq_card hKH
      have hem := (Finset.card_le_card him).trans (Finset.card_union_le _ _)
      omega
    omega
  have hk : crownRankSum K = ∑ x∈V,freq C.K x := by
    unfold crownRankSum K
    rw [Finset.sum_image hi]
    exact trace_incidence_v50 C.K V
  have hcap : ∀ x∈V, freq (lower F R.z) x + freq C.K x + V.card ≤ R.base.k :=
    fun _ hx=> basic_upper_frequency_budget habs C.sub C.threshold C.inj C.topMem
      C.topFull C.topNot C.selectedNot (fun _ hy=>root_varying_combined_cap R hy) hx
  have h := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,←hk,hvc] at h
  rw [trace_incidence_v50]
  change (∑ x∈V,freq (lower F R.z) x)+2*(R.h-R.d-1)+R.d*R.d≤R.d*R.base.k+6
  omega


theorem upper_bound54 (R : Pivot52 F) (hd : R.d=8) (hh : R.h≤29) (h22 : 22≤R.h) {Z : Family α}
    (hz : Z ⊆ lower F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : 20≤Z.card) :
    (∑ B∈lower F R.z,(B∩rootVarying F R.z).card)+2*(R.h-R.d-1)+R.d*R.d+min (R.h-18) (Z.card-20) ≤
      R.d*R.base.k+1 := by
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
  have hmiss : ∀ x∈V, ∃ A∈H,A∉K ∧ x∉A := by
    intro x hx
    have hQ := C.threshold x hx
    refine ⟨_,Finset.mem_image_of_mem f hQ.1,?_,fun h=>hQ.2.1 (Finset.mem_inter.mp h).1⟩
    intro h
    obtain ⟨T,hT,he⟩ := Finset.mem_image.mp h
    exact C.selectedNot x hx (inj (C.sub hT) hQ.1 he ▸ hT)
  have hs := Eight54.more_rank hu hsub hKH (by omega) (by omega) (by omega)
    (by omega) hv hr hl hmiss ha
  have hk : crownRankSum K = ∑ x∈V,freq C.K x := by
    unfold crownRankSum K
    rw [Finset.sum_image hi]
    exact trace_incidence_v50 C.K V
  have hcap : ∀ x∈V, freq (lower F R.z) x + freq C.K x + V.card ≤ R.base.k :=
    fun _ hx=> basic_upper_frequency_budget habs C.sub C.threshold C.inj C.topMem
      C.topFull C.topNot C.selectedNot (fun _ hy=>root_varying_combined_cap R hy) hx
  have h := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,←hk,hvc] at h
  rw [trace_incidence_v50]
  change (∑ x∈V,freq (lower F R.z) x)+2*(R.h-R.d-1)+R.d*R.d+min (R.h-18) (Z.card-20)≤R.d*R.base.k+1
  omega


theorem cap9 (R : Pivot52 F) {Y : Family α}
    (hk : R.base.k=38) (hh : 18≤R.h) (hj : R.j=4) (hg : 5≤R.g ∧ R.g≤9)
    (hy : Y⊆lower F R.z) (hne : ∀ T∈Y,(T∩rootCommon F R.z).Nonempty)
    (h15 : 15≤(Y.image (fun T=>T∩rootCommon F R.z)).card)
    {T : Finset α} (ht : T∈Y) :
    (Y.filter (fun D=>D∩rootCommon F R.z=T∩rootCommon F R.z)).card ≤9 := by
  let J := rootCommon F R.z
  let A := lower F R.z
  let G := fullTrace A J
  let W := Y.filter (fun D=>D∩J=T∩J)
  let I := Y.image (fun T=>T∩J)
  change W.card≤9
  have hW : ∀ U∈W, U∈Y ∧ U∩J=T∩J := fun U h=>Finset.mem_filter.mp h
  have hG : G.card=R.g := rfl
  by_cases hJ : J⊆T
  · have hsub : W ⊆ G := by
      intro U hU
      exact Finset.mem_filter.mpr ⟨hy (hW U hU).1,Finset.inter_eq_right.mp
        ((hW U hU).2.trans (Finset.inter_eq_right.mpr hJ))⟩
    exact (Finset.card_le_card hsub).trans (by omega)
  obtain ⟨x,hx⟩ := hne T ht
  have hxJ : x∈J := (Finset.mem_inter.mp hx).2
  have hcol : freq A x≤20 := by
    have he : column (upper F R.z) x=upper F R.z :=
      Finset.Subset.antisymm (Finset.filter_subset _ _) (fun B hb=>Finset.mem_filter.mpr
        ⟨hb,(root_common_mem.mp hxJ).2.2 B hb⟩)
    have h := lower_upper_freq_identity F (root_common_mem.mp hxJ).1
    have h2 : freq (upper F R.z) x=R.h := congrArg Finset.card he
    change freq A x+freq (upper F R.z) x=freq F x at h
    have := root_cap R.base x
    omega
  have hd : Disjoint W G := by
    apply Finset.disjoint_left.mpr
    intro U hU h
    exact hJ (Finset.inter_eq_right.mp ((hW U hU).2.symm.trans (Finset.inter_eq_right.mpr (Finset.mem_filter.mp h).2)))
  have hsub : W∪G ⊆ column A x := by
    intro U hU
    rcases Finset.mem_union.mp hU with hw|hg
    · exact Finset.mem_filter.mpr ⟨hy (hW U hw).1,(Finset.mem_inter.mp
        ((hW U hw).2.symm ▸ (show x∈T∩J from hx))).1⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1,(Finset.mem_filter.mp hg).2 hxJ⟩
  let D := column A x \ (W∪G)
  have hsize : D.card+(W∪G).card=freq A x := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_union_of_disjoint hd] at hsize
  let L := (J.erase x).powerset.erase ∅
  have hinc : I⊆insert J (insert (T∩J) (L∪D.image (fun B=>B∩J))) := by
    intro S hS
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hS
    by_cases hxB : x∈B
    · by_cases hBJ : J⊆B
      · exact Finset.mem_insert.mpr (Or.inl (Finset.inter_eq_right.mpr hBJ))
      apply Finset.mem_insert_of_mem
      by_cases he : B∩J=T∩J
      · exact Finset.mem_insert.mpr (Or.inl he)
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨B,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hy hB,hxB⟩,?_⟩,rfl⟩
      intro h
      rcases Finset.mem_union.mp h with h|h
      · exact he (hW _ h).2
      exact hBJ (Finset.mem_filter.mp h).2
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    refine Finset.mem_erase.mpr ⟨(hne B hB).ne_empty,Finset.mem_powerset.mpr ?_⟩
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun e=>hxB (e ▸ (Finset.mem_inter.mp hi).1),(Finset.mem_inter.mp hi).2⟩
  have hL : L.card+1=8 := by
    have h := Finset.card_erase_add_one (show (∅:Finset α)∈(J.erase x).powerset by simp)
    have h4 : J.card=4 := hj
    have h3 : (J.erase x).card=3 := by have := Finset.card_erase_add_one hxJ;omega
    rw [Finset.card_powerset,h3] at h
    exact h
  have := (Finset.card_le_card hinc).trans (Finset.card_insert_le _ _)
  have := Finset.card_insert_le (T∩J) (L∪D.image (fun B=>B∩J))
  have := Finset.card_union_le L (D.image (fun B=>B∩J))
  have hx' : (D.image (fun B=>B∩J)).card ≤ D.card := Finset.card_image_le
  change 15≤I.card at h15
  omega

#print axioms small_upper54
#print axioms upper_bound54
#print axioms cap9
end Frankl78.Pivot52
