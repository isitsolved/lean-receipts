import Frankl78.NineCap75V53
namespace Frankl78.Eight54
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

theorem more_rank {H K Z : Family α} {V : Finset α}
    (hu : UC H) (hs : ∀ A∈H,A⊆V) (hk : K⊆H)
    (hh : H.card≤29) (h22 : 22≤H.card) (hv : V.card=8) (he : H.card=K.card+V.card+1)
    (hz : ∀ B∈Z,B⊆V) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hl : 20≤Z.card) (hmiss : ∀ x∈V, ∃ A∈H,A∉K ∧ x∉A)
    (ha : Absorbs Z H) :
    2*K.card+min (H.card-18) (Z.card-20) ≤ crownRankSum K+1 := by
  by_cases hne : (∅ : Finset α)∈H
  · have h4 := (Finset.card_le_card
      (Finset.filter_subset_filter (fun T=>T.card=1) hk)).trans (small_singletons hu (by omega) V hs)
    have hcard : Z.erase ∅ ⊆ K.filter (fun T=>3≤T.card) ∪ (H\K) := by
      intro B hB
      obtain ⟨hne',hb⟩ := Finset.mem_erase.mp hB
      by_cases h : B∈K
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hr B hb hne'⟩)
      have hBH : B∈H := by simpa using ha B hb ∅ hne
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hBH,h⟩)
    have hzcard : Z.card≤(Z.erase ∅).card+1 := by
      by_cases h : (∅ : Finset α)∈Z
      · exact (Finset.card_erase_add_one h).symm.le
      rw [Finset.erase_eq_of_not_mem h];omega
    have := Finset.card_sdiff_add_card_eq_card hk
    have hem := (Finset.card_le_card hcard).trans (Finset.card_union_le _ _)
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
    split at hl' <;> omega
  let L := K.filter (fun T=>T.card=1)
  have h4 : L.card≤4 := (Finset.card_le_card
    (Finset.filter_subset_filter (fun T=>T.card=1) hk)).trans (small_singletons hu (by omega) V hs)
  by_cases hnon : L.Nonempty
  · obtain ⟨T,hT⟩ := hnon
    obtain ⟨htK,h1⟩ := Finset.mem_filter.mp hT
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h1
    have hxH := hk htK
    have hxV := hs _ hxH (Finset.mem_singleton_self x)
    let T : Finset α := {x}
    let f := fun B : Finset α=>B∪T
    let A := fun D : Finset α=>Z.filter (fun B=>f B=D)
    have hf : ∀ B∈Z,f B∈H := fun B hB=>ha B hB T hxH
    have hsum : (∑ D∈H,(A D).card) = Z.card :=
      (Finset.card_eq_sum_card_fiberwise hf).symm
    have hp : ∀ D∈H,(A D).card≤2 ∧ (D.card≤3 → (A D).card≤1) ∧
        (D.card≤2 → T≠D → (A D).card=0) := by
      intro D hD
      have ht : (T∩V).card=1 := by
        rw [Finset.inter_eq_left.mpr (hs T hxH)]
        exact Finset.card_singleton _
      have h := Small51.preimages (S:=D) (T:=T) (by omega) hz hr
      dsimp only at h
      rw [Finset.inter_eq_left.mpr (hs D hD),ht] at h
      exact h
    have hzero : ∀ D : Finset α, x∉D → (A D).card=0 := by
      intro D h
      apply Finset.card_eq_zero.mpr
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨B,hB⟩
      exact h ((Finset.mem_filter.mp hB).2 ▸ (show x∈f B from
        Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    obtain ⟨Q,hQ,hQK,hxQ⟩ := hmiss x hxV
    have hQ' : Q∈H\K := Finset.mem_sdiff.mpr ⟨hQ,hQK⟩
    have htop : (∑ D∈H\K,(A D).card) ≤ 16 := by
      have hc := Finset.card_sdiff_add_card_eq_card hk
      have her := Finset.card_erase_add_one hQ'
      have h : (∑ D∈(H\K).erase Q,(A D).card) ≤ ∑ _D∈(H\K).erase Q,(2:ℕ) :=
        Finset.sum_le_sum (fun D hD => (hp D
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp hD).2).1).1)
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
      have hs' := Finset.sum_erase_add (H\K) (fun D=>(A D).card) hQ'
      dsimp only at hs'
      rw [hzero Q hxQ] at hs'
      omega
    have hlow : Z.card-16≤∑ D∈K,(A D).card := by
      have hsum2 : (∑ D∈H\K,(A D).card) + (∑ D∈K,(A D).card) = ∑ D∈H,(A D).card := Finset.sum_sdiff hk
      omega
    have hrow : ∀ D∈K,(A D).card + 2 ≤
        D.card+(if D.card=1 then 1 else 0)+(if T=D then 1 else 0) := by
      intro D hD
      obtain ⟨h2,h3,h0⟩ := hp D (hk hD)
      have h1 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
        (show D≠∅ from fun h=>hne (h ▸ hk hD)))
      by_cases hd : T=D
      · rw [if_pos hd]; split <;> omega
      have h0' : D.card≤2 → (A D).card=0 := fun h=>h0 h hd
      rw [if_neg hd];split <;> omega
    have hsum' := Finset.sum_le_sum hrow
    change T∈K at htK
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
      Finset.sum_ite_eq,if_pos htK,Finset.sum_boole] at hsum'
    unfold L at h4
    unfold crownRankSum
    omega
  let W := K.filter (fun T=>3≤T.card)
  have hcost : L.card+min (H.card-18) (Z.card-20) ≤ W.card+1 := by
    have hpair := binary_square_v51 hu
    let P := H.filter (fun X=>X.card=2)
    have h34 : (H.filter (fun X=>X.card=3 ∨ X.card=4)) ⊆ H\P := by
      intro X hX
      obtain ⟨hm,h34⟩ := Finset.mem_filter.mp hX
      exact Finset.mem_sdiff.mpr ⟨hm,fun h=>by have := (Finset.mem_filter.mp h).2; omega⟩
    have hcnt := Finset.card_sdiff_add_card_eq_card (show P⊆H from Finset.filter_subset _ _)
    have hle := Finset.card_le_card h34
    have hi := integer_tangent_v49 P.card 11
    change P.card^2 ≤ P.card + 6*(H.filter (fun X=>X.card=3 ∨ X.card=4)).card at hpair
    have hsub : K ⊆ P∪W := by
      intro X hX
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
        (show X≠∅ from fun h=>hne (h ▸ hk hX)))
      have h1 : X.card≠1 := fun h=>hnon ⟨X,Finset.mem_filter.mpr ⟨hX,h⟩⟩
      by_cases h : X.card=2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk hX,h⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hX,by omega⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.not_nonempty_iff_eq_empty.mp hnon,Finset.card_empty]
    omega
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

theorem upper_bound (R : Root F) (hd : R.d=8) (hh : R.h≤29) (h22 : 22≤R.h) {Z : Family α}
    (hz : Z ⊆ lower F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : 20≤Z.card) :
    (∑ B∈lower F R.z,(B∩rootVarying F R.z).card)+2*(R.h-R.d-1)+R.d*R.d+min (R.h-18) (Z.card-20) ≤
      R.d*R.k+1 := by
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
  have hmiss : ∀ x∈V, ∃ A∈H,A∉K ∧ x∉A := by
    intro x hx
    have hQ := C.threshold x hx
    refine ⟨_,Finset.mem_image_of_mem f hQ.1,?_,fun h=>hQ.2.1 (Finset.mem_inter.mp h).1⟩
    intro h
    obtain ⟨T,hT,he⟩ := Finset.mem_image.mp h
    exact C.selectedNot x hx (inj (C.sub hT) hQ.1 he ▸ hT)
  have hs := more_rank hu hsub hKH (by omega) (by omega) (by omega)
    (by omega) hv hr hl hmiss ha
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
  change (∑ x∈V,freq (lower F R.z) x)+2*(R.h-R.d-1)+R.d*R.d+min (R.h-18) (Z.card-20)≤R.d*R.k+1
  omega

#print axioms upper_bound
end Frankl78.Eight54
