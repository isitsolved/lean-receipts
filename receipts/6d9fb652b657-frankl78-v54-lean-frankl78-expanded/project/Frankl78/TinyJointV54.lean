import Frankl78.WideScalarV54
namespace Frankl78.Wide54
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

theorem cost5 {A Y : Family α} {J : Finset α} {Q : α → Finset α}
    (hu : UC A) (h0 : ∅∈A) (hQ : ∀ i∈J,Threshold A i (Q i))
    (hinj : ∀ i∈J,∀ q∈J,Q i=Q q→i=q) (hj : J.card=4)
    (hs : 2≤(Low51.singles A J).card)
    (hY : ∀ T∈A,(T∩J).Nonempty → T∈Y)
    (hJ : J∈Y.image (fun T=>T∩J)) : 5≤(Y.image (fun T=>T∩J)).card := by
  let I := Y.image (fun T=>T∩J)
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hs
  let D : Finset α := {a,b}
  have hd : D⊆Low51.singles A J := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have h2 : D.card=2 := by simp [D,hab]
  have hDJ : D⊆J := Finset.Subset.trans hd (Finset.filter_subset _ _)
  have hpart : D.powerset ⊆ insert ∅ I := by
    intro B hb
    by_cases h : B=∅
    · simp [h]
    obtain ⟨T,ht,he⟩ := Finset.mem_image.mp
      (Low51.occ_pure hu h0 (Finset.Subset.trans (Finset.mem_powerset.mp hb) hd))
    have hne : (T∩J).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun hx=>h (he.symm.trans hx))
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨T,hY T ht hne,he⟩)
  have hcard := Finset.card_sdiff_add_card_eq_card hDJ
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1<(J\D).card by omega)
  obtain ⟨hxJ,hxD⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyJ,hyD⟩ := Finset.mem_sdiff.mp hy
  have hsep : ∃ B∈I,B≠J ∧ ¬B⊆D := by
    by_cases h : y∈Q x
    · have hm := Finset.mem_inter.mpr ⟨h,hyJ⟩
      exact ⟨Q x∩J,Finset.mem_image.mpr ⟨Q x,hY _ (hQ x hxJ).1 ⟨y,hm⟩,rfl⟩,
        fun he=>(hQ x hxJ).2.1 (Finset.inter_eq_right.mp he hxJ),fun h=>hyD (h hm)⟩
    have hx : x∈Q y := by
      by_contra h'
      exact hxy (hinj _ hxJ _ hyJ (Finset.Subset.antisymm
        ((hQ y hyJ).2.2 _ (hQ x hxJ).1 h) ((hQ x hxJ).2.2 _ (hQ y hyJ).1 h')))
    have hm := Finset.mem_inter.mpr ⟨hx,hxJ⟩
    exact ⟨Q y∩J,Finset.mem_image.mpr ⟨Q y,hY _ (hQ y hyJ).1 ⟨x,hm⟩,rfl⟩,
      fun he=>(hQ y hyJ).2.1 (Finset.inter_eq_right.mp he hyJ),fun h=>hxD (h hm)⟩
  obtain ⟨B,hB,hne,hn⟩ := hsep
  have hsub : insert B (insert J D.powerset)⊆ insert ∅ I :=
    Finset.insert_subset (Finset.mem_insert_of_mem hB)
      (Finset.insert_subset (Finset.mem_insert_of_mem hJ) hpart)
  have h := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hjD : J∉D.powerset := fun h=>hxD (Finset.mem_powerset.mp h hxJ)
  rw [Finset.card_insert_of_not_mem (by simp [hne,hn]),Finset.card_insert_of_not_mem hjD,
    Finset.card_powerset,h2] at h
  change 5≤I.card
  omega

theorem cap9 (R : Root F) {Y : Family α}
    (hk : R.k=38) (hh : 18≤R.h) (hj : R.j=4) (hg : 5≤R.g ∧ R.g≤9)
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
    have := root_cap R x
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
#print axioms cap9
end Frankl78.Wide54
