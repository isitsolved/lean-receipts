import Frankl78.FourVariableV49

/-! A low-frequency coordinate rules out realizing all singleton traces.
The remaining common coordinates cover every proper unselected row. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem proper_count_strict_v49 {A : Family α} {J : Finset α} {Q : α → Finset α}
    (hu : UC A) (hj : 0 < J.card) (htop : ∀ i ∈ J, freq A i < 2^(J.card-1))
    {t : ℕ} (hbudget : ∀ i∈J, freq (properUnselected A J Q) i ≤ t) :
    (properUnselected A J Q).card ≤ (J.card-1)*t := by
  classical
  let P := properUnselected A J Q
  have hmiss : ∃ i ∈ J, ({i} : Finset α) ∉ occupied A J := by
    by_contra! h
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hj
    let B := column A i
    have hs : ∀ S : Finset α, S ⊆ J.erase i →
        ∃ T ∈ B, traceOf J T = insert i S := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨T,ht,he⟩ := Finset.mem_image.mp (h i hi)
        have hit : i ∈ traceOf J T := by rw [he]; simp
        exact ⟨T,Finset.mem_filter.mpr ⟨ht,(Finset.mem_inter.mp hit).1⟩,he⟩
      | @insert x S hx ih =>
        intro hs
        obtain ⟨T,ht,he⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
        obtain ⟨U,hw,hu'⟩ := Finset.mem_image.mp
          (h x (Finset.mem_erase.mp (hs (Finset.mem_insert_self x S))).2)
        obtain ⟨hta,hti⟩ := Finset.mem_filter.mp ht
        refine ⟨T ∪ U,Finset.mem_filter.mpr ⟨hu _ hta _ hw,Finset.mem_union_left _ hti⟩,?_⟩
        rw [trace_union,he,hu']
        ext z
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
        tauto
    have hbig : (J.erase i).powerset.card ≤ (occupied B J).card := by
      apply Finset.card_le_card_of_injOn (fun S => insert i S)
      · intro S hS
        exact Finset.mem_image.mpr (hs S (Finset.mem_powerset.mp hS))
      · intro S hS T hT he
        have hu : i ∉ S := fun h => (Finset.mem_erase.mp ((Finset.mem_powerset.mp hS) h)).1 rfl
        have hv : i ∉ T := fun h => (Finset.mem_erase.mp ((Finset.mem_powerset.mp hT) h)).1 rfl
        have := congrArg (fun W : Finset α => W.erase i) he
        simpa [hu,hv] using this
    rw [Finset.card_powerset,Finset.card_erase_of_mem hi] at hbig
    exact (Nat.not_lt_of_ge (hbig.trans Finset.card_image_le)) (htop i hi)
  obtain ⟨i,hi,hm⟩ := hmiss
  have hsub : P ⊆ (J.erase i).biUnion (column P) := by
    intro T ht
    obtain ⟨ha,hne,_⟩ := Finset.mem_filter.mp ht
    by_contra h
    apply hm
    refine Finset.mem_image.mpr ⟨T,ha,?_⟩
    have hx : ∀ x ∈ T ∩ J, x=i := by
      intro x hx
      obtain ⟨hxt,hxj⟩ := Finset.mem_inter.mp hx
      by_contra hn
      exact h (Finset.mem_biUnion.mpr ⟨x,Finset.mem_erase.mpr ⟨hn,hxj⟩,
        Finset.mem_filter.mpr ⟨ht,hxt⟩⟩)
    obtain ⟨x,hx'⟩ := hne
    have hit : i ∈ T ∩ J := (hx x hx') ▸ hx'
    ext z
    rw [Finset.mem_singleton]
    exact ⟨hx z,fun h => h.symm ▸ hit⟩
  calc
    P.card ≤ ∑ x ∈ J.erase i, (column P x).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ J.erase i, t := Finset.sum_le_sum
      (fun x hx => hbudget x (Finset.mem_erase.mp hx).2)
    _ = (J.card-1)*t := by simp [Finset.card_erase_of_mem hi]

theorem root_four_variable_strict_v49 (R : Root F) (hd : R.d=4) (hj : 1≤R.j) (hsmall : R.k < R.h + 2^(R.j-1)) (t : ℕ)
    (ht : R.h+R.j+R.g+t=R.k+1) :
    2*R.k+1 ≤ R.h+R.j+R.g+(R.j-1)*t+4 := by
  let J := rootCommon F R.z
  let V := rootVarying F R.z
  let A := lower F R.z
  let C := (crownTriplesV22 F).filter (fun T => T ⊆ V)
  let G := fullTrace A J
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
  let S := selected J Q
  let P := properUnselected A J Q
  have hc : ∀ q∈J, q≠R.z ∧ ∀ T∈upper F R.z, q∈T := by
    intro q hq
    exact ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
  have hbudget : ∀ q∈J, freq P q≤t := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hq
    change R.h+R.j+R.g+freq P q≤R.k+1 at h
    omega
  have hr : ∀ i ∈ J, freq A i < 2^(J.card-1) := by
    intro i hi
    have htall : column (upper F R.z) i = upper F R.z := by
      ext S
      exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h =>
        Finset.mem_filter.mpr ⟨h,(hc i hi).2 S h⟩⟩
    have eh : freq (upper F R.z) i = R.h := congrArg Finset.card htall
    have hu := lower_upper_freq_identity F (hc i hi).1
    have hcap := root_cap R i
    change freq A i + freq (upper F R.z) i = freq F i at hu
    change freq A i < 2^(R.j-1)
    omega
  have hp : P.card ≤ (R.j-1)*t := proper_count_strict_v49
    (lower_UC R.minimal.1.1 _) hj hr hbudget
  have hv : V.card = 4 := hd
  have hC : C.card ≤ 2 := no_three_in_four_v49 R hv
  have hS : S.card ≤ R.j := Finset.card_image_le
  have hG : G.card = R.g := rfl
  have hsub : A ⊆ ((G ∪ S) ∪ P) ∪ insert ∅ (insert V C) := by
    intro T htA
    by_cases hJ : J ⊆ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htA,hJ⟩)))
    by_cases hs : T ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
    by_cases hne : (T ∩ J).Nonempty
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨htA,hne,hJ,hs⟩))
    apply Finset.mem_union_right
    obtain ⟨hf,hz⟩ := Finset.mem_filter.mp htA
    have htv : T ⊆ V := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e => hz (e ▸ hx),crown_member_ground hf hx⟩,?_⟩
      exact fun hj => hne ⟨x,Finset.mem_inter.mpr ⟨hx,hj⟩⟩
    by_cases h0 : T = ∅
    · exact Finset.mem_insert.mpr (Or.inl h0)
    apply Finset.mem_insert.mpr
    right
    apply Finset.mem_insert.mpr
    by_cases h3 : T.card=3
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf,h3⟩,htv⟩)
    have hmin := root_nonempty_rank_three R hf h0
    exact Or.inl (Finset.eq_of_subset_of_card_le htv (by omega))
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (G ∪ S) P
  have h3 := Finset.card_union_le G S
  have h4 := Finset.card_insert_le (∅ : Finset α) (insert V C)
  have h5 := Finset.card_insert_le V C
  have hl : A.card + R.h = 2*R.k+1 := root_lower_card R
  omega

theorem root_not_four_six_28_v49 (R : Root F) (hd : R.d=4) (hj : R.j=6)
    (hk : R.k≤28) : False := by
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  have hg := root_g_ge_five R
  have hh := root_min_frequency R
  have h := root_four_variable_strict_v49 R hd (by omega)
    (by rw [hj]; change R.k < R.h + 32; omega) t ht
  rw [hj] at h
  omega

#print axioms proper_count_strict_v49
#print axioms root_four_variable_strict_v49
#print axioms root_not_four_six_28_v49
end Frankl78
