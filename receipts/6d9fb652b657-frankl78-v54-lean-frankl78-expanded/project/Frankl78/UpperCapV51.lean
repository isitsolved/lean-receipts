import Frankl78.MainV50
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

private theorem small_singletons {K : Family α} (hu : UC K) (hk : K.card≤30)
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

/-- A singleton in the unused upper family forces many high rows through absorption.
Project everything to the varying points before counting. -/
theorem unused_rank_slack_v51 (e : ℕ) {H K Z : Family α} {V : Finset α}
    (hu : UC H) (hs : ∀ A∈H,A⊆V) (hk : K⊆H)
    (hh : H.card≤30) (he : H.card=K.card+V.card+1)
    (_hz : ∀ B∈Z,B⊆V) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hl : H.card<Z.card) (hl' : 2*V.card+8≤Z.card+e)
    (ha : Absorbs Z H) : 2*K.card ≤ crownRankSum K + 1 + e := by
  have hne : (∅ : Finset α)∉H := by
    intro h0
    have hsub : Z⊆H := fun B hb => by simpa using ha B hb ∅ h0
    exact Nat.not_le.mpr hl (Finset.card_le_card hsub)
  let L := K.filter (fun T=>T.card=1)
  let W := K.filter (fun T=>3≤T.card)
  have h4 : L.card≤4 := (Finset.card_le_card
    (Finset.filter_subset_filter (fun T=>T.card=1) hk)).trans (small_singletons hu hh V hs)
  have hcost : L.card≤W.card+1+e := by
    by_cases hl0 : L.Nonempty
    · obtain ⟨T,hT⟩ := hl0
      obtain ⟨ht,h1⟩ := Finset.mem_filter.mp hT
      let U := H.filter (fun S=>3≤S.card)
      have hpre : (Z.erase ∅).card ≤ (U ×ˢ T.powerset).card := by
        apply Finset.card_le_card_of_injOn (fun B => (B ∪ T, B ∩ T))
        · intro B hB
          obtain ⟨hne',hb⟩ := Finset.mem_erase.mp hB
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha B hb _ (hk ht),
            (hr B hb hne').trans (Finset.card_le_card Finset.subset_union_left)⟩,
            Finset.mem_powerset.mpr Finset.inter_subset_right⟩
        intro B _ C _ h
        obtain ⟨heq,hi⟩ := Prod.mk.inj h
        ext x
        have he1 := congrArg (fun D : Finset α=>x∈D) heq
        have he2 := congrArg (fun D : Finset α=>x∈D) hi
        simp only [Finset.mem_union,Finset.mem_inter] at he1 he2
        tauto
      rw [Finset.card_product,Finset.card_powerset,h1] at hpre
      have hub : U ⊆ W ∪ (H \ K) := by
        intro S hS
        obtain ⟨hm,h3⟩ := Finset.mem_filter.mp hS
        by_cases h : S∈K
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,h3⟩)
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hm,h⟩)
      have huc := (Finset.card_le_card hub).trans (Finset.card_union_le _ _)
      have := Finset.card_sdiff_add_card_eq_card hk
      have hz' : Z.card ≤ (Z.erase ∅).card+1 := by
        by_cases h : (∅:Finset α)∈Z
        · exact (Finset.card_erase_add_one h).symm.le
        rw [Finset.erase_eq_of_not_mem h];omega
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp hl0];simp
  have hsum : (∑ S∈K,(2+(if 3≤S.card then 1 else 0) : ℕ)) ≤
      ∑ S∈K,(S.card+(if S.card=1 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro S hS
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (show S≠∅ from fun h=>hne (h ▸ hk hS)))
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    Finset.sum_boole] at hsum
  unfold L W at hcost
  unfold crownRankSum
  omega

theorem unused_rank_v51 {H K Z : Family α} {V : Finset α}
    (hu : UC H) (hs : ∀ A∈H,A⊆V) (hk : K⊆H)
    (hh : H.card≤30) (he : H.card=K.card+V.card+1)
    (_hz : ∀ B∈Z,B⊆V) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hl : H.card<Z.card) (hl' : 2*V.card+8≤Z.card)
    (ha : Absorbs Z H) : 2*K.card ≤ crownRankSum K + 1 := by
  exact unused_rank_slack_v51 0 hu hs hk hh he _hz hr hl hl' ha

theorem upper_cap_slack_v51 (R : Root F) (e : ℕ) (hh : R.h≤30) {Z : Family α}
    (hz : Z ⊆ lower F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : R.h < Z.card ∨ 5 ≤ e) (hl' : 2*R.d+8≤Z.card+e) :
    (∑ B∈lower F R.z,(B∩rootVarying F R.z).card)+2*(R.h-R.d-1)+R.d*R.d ≤
      R.d*R.k+1+e := by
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
  have hs : 2*K.card ≤ crownRankSum K + 1 + e := by
    rcases hl with hl|hl
    · exact unused_rank_slack_v51 e hu hsub hKH (by omega) (by omega) hv hr (by omega) hl' ha
    have h4 := (Finset.card_le_card
      (Finset.filter_subset_filter (fun T=>T.card=1) hKH)).trans (small_singletons hu (by omega) V hsub)
    have hl' : (∑ _T∈K,(2:ℕ)) ≤
        ∑ T∈K,(T.card+(if T.card=1 then 1 else 0)+(if T=∅ then 2 else 0)) := by
      apply Finset.sum_le_sum
      intro T _
      by_cases h0 : T=∅
      · simp [h0]
      have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      rw [if_neg h0]
      split <;> omega
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_boole] at hl'
    unfold crownRankSum
    split_ifs at hl' <;> omega
  have hk : crownRankSum K = ∑ x∈V,freq C.K x := by
    unfold crownRankSum K
    rw [Finset.sum_image hi]
    exact trace_incidence_v50 C.K V
  have hcap : ∀ x∈V, freq (lower F R.z) x + freq C.K x + V.card ≤ R.k :=
    fun _ hx=> basic_upper_frequency_budget habs C.sub C.threshold C.inj C.topMem
      C.topFull C.topNot C.selectedNot (fun _ hy=>root_varying_combined_cap R hy) hx
  have h := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,←hk,hvc] at h
  rw [trace_incidence_v50]
  change (∑ x∈V,freq (lower F R.z) x)+2*(R.h-R.d-1)+R.d*R.d≤R.d*R.k+1+e
  omega

theorem upper_cap_general_v51 (R : Root F) (hh : R.h≤30) {Z : Family α}
    (hz : Z ⊆ lower F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : R.h < Z.card) (hl' : 2*R.d+8≤Z.card) :
    (∑ B∈lower F R.z,(B∩rootVarying F R.z).card)+2*(R.h-R.d-1)+R.d*R.d ≤
      R.d*R.k+1 := by
  exact upper_cap_slack_v51 R 0 hh hz hv hr (Or.inl hl) hl'

theorem upper_cap_v51 (R : Root F) (hk : R.k=32) (hd : R.d=7 ∨ R.d=8)
    (hh : R.h≤23) {Z : Family α} (hz : Z ⊆ lower F R.z)
    (hv : ∀ B∈Z,B⊆rootVarying F R.z) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hl : R.h < Z.card) (hl' : 2*R.d+8 ≤ Z.card) :
    (∑ B∈lower F R.z,(B∩rootVarying F R.z).card)+2*(R.h-R.d-1) ≤ R.d*(32-R.d)+1 := by
  have h := upper_cap_general_v51 R (by omega) hz hv hr hl hl'
  rcases hd with h'|h' <;> rw [h',hk] at h <;> rw [h'] <;> omega
#print axioms upper_cap_v51
end Frankl78
