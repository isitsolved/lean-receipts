import Frankl78.LowWeightedV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2500000

theorem selected_singleton (hQ : ∀ i∈J, Threshold A i (Q i))
    {T : Finset α} (hsel : T∈selected J Q) :
    ∃ q∈J, Q q=T ∧ ∀ x∈singles A J,x∉traceOf J T → x=q := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hsel
  refine ⟨q,hq,rfl,?_⟩
  intro x hx hn
  obtain ⟨hxj,hs⟩ := Finset.mem_filter.mp hx
  obtain ⟨B,hb,he⟩ := Finset.mem_image.mp hs
  have hxb : x∈B := (Finset.mem_inter.mp (show x∈traceOf J B by rw [he];simp)).1
  by_contra hne
  have hqb : q∉B := by
    intro h
    have hm : q∈traceOf J B := Finset.mem_inter.mpr ⟨h,hq⟩
    rw [he] at hm
    exact hne (Finset.mem_singleton.mp hm).symm
  exact hn (Finset.mem_inter.mpr ⟨(hQ q hq).2.2 B hb hqb hxb,hxj⟩)

theorem pure_rich {P : Family α} {S : Finset α} {m : ℕ}
    (hp : S.powersetCard m ⊆ occupied P J) (hm : 2≤m) :
    S.powersetCard m ⊆ rich P J S := by
  intro B hb
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hb
  exact Finset.mem_filter.mpr ⟨hp hb,by rw [Finset.inter_eq_left.mpr hs];omega⟩

theorem rich_triple (hu : UC A) (h0 : ∅∈A) (hQ : ∀ i∈J, Threshold A i (Q i))
    (hp : (singles A J).powersetCard 2 ⊆ occupied (properUnselected A J Q) J)
    (hs : 5≤(singles A J).card) :
    let S := singles A J
    S.card.choose 2 + S.card.choose 3 ≤ (rich (properUnselected A J Q) J S).card := by
  intro S
  have h3 : S.powersetCard 3 ⊆ occupied (properUnselected A J Q) J := by
    intro B hB
    obtain ⟨hbs,hc⟩ := Finset.mem_powersetCard.mp hB
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1<B.card by omega)
    have he := Finset.card_sdiff_add_card_eq_card hbs
    change 5 ≤ S.card at hs
    have hh := fee_two hQ (occ_pure hu h0 hbs) hx hy hne (Finset.Subset.refl S) (by omega)
    obtain ⟨T,hT,hEq⟩ := Finset.mem_image.mp hh
    exact Finset.mem_image.mpr ⟨T,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hT).1).1,hEq⟩
  have hdis : Disjoint (S.powersetCard 2) (S.powersetCard 3) := by
    apply Finset.disjoint_left.mpr
    intro B hb hb'
    have h := (Finset.mem_powersetCard.mp hb).2
    have h' := (Finset.mem_powersetCard.mp hb').2
    omega
  have hh := Finset.card_le_card (Finset.union_subset (pure_rich hp (by decide)) (pure_rich h3 (by decide)))
  rw [Finset.card_union_of_disjoint hdis,Finset.card_powersetCard,Finset.card_powersetCard] at hh
  exact hh

theorem rich_join (hu : UC A) (h0 : ∅∈A) (hQ : ∀ i∈J, Threshold A i (Q i))
    (hp : (singles A J).powersetCard 2 ⊆ occupied (properUnselected A J Q) J)
    (l : ℕ) (hl : 1≤l) (hs : l<(singles A J).card) :
    let P := properUnselected A J Q
    let S := singles A J
    S.card.choose 2 + S.card.choose l * (outside P J S).card ≤
      (rich P J S).card + (if S.card=l+1 then S.card else 0) := by
  intro P S
  let K := rich P J S
  let D := outside P J S
  let B := S.powersetCard 2
  let G := S.powersetCard l
  let X := if S.card=l+1 then occupied (selected S Q) J else ∅
  have hx : X.card ≤ (if S.card=l+1 then S.card else 0) := by
    unfold X
    split
    · exact Finset.card_image_le.trans Finset.card_image_le
    · simp
  have hsub : S⊆J := Finset.filter_subset _ _
  have clean : ∀ U∈G, ∀ T∈D, ((U∪T)∩S=U ∧ (U∪T)\S=T) := by
    intro U hU T hT
    have h := (Finset.mem_powersetCard.mp hU).1
    have he := (Finset.mem_filter.mp hT).2
    refine ⟨by rw [Finset.union_inter_distrib_right,he,Finset.union_empty,Finset.inter_eq_left.mpr h],?_⟩
    ext i
    by_cases hi : i∈S
    · have hit : i∉T := fun ht => by
        have hm := Finset.mem_inter.mpr ⟨ht,hi⟩
        rw [he] at hm
        simp at hm
      simp [hi,hit]
    · have hiu : i∉U := fun hu=>hi (h hu)
      simp [hi,hiu]
  have hcount : (G ×ˢ D).card ≤ ((K\B) ∪ X).card := by
    apply Finset.card_le_card_of_injOn (fun p : Finset α × Finset α=>p.1∪p.2)
    · rintro ⟨U,T⟩ hh
      change U∪T∈(K\B) ∪ X
      obtain ⟨hU,hT⟩ := Finset.mem_product.mp hh
      change U ∈ G at hU
      change T ∈ D at hT
      obtain ⟨hUS,hUl⟩ := Finset.mem_powersetCard.mp hU
      obtain ⟨hTp,he⟩ := Finset.mem_filter.mp hT
      obtain ⟨hi,hd⟩ := clean U hU T hT
      have hc : 2≤T.card := by
        have hm := trace_mass (A:=A) (J:=J) (Q:=Q) hTp
        change 2 ≤ T.card + (T∩S).card at hm
        rw [he,Finset.card_empty] at hm
        omega
      have hdis : Disjoint U T := by
        apply Finset.disjoint_left.mpr
        intro i hi hit
        have hm := Finset.mem_inter.mpr ⟨hit,hUS hi⟩
        rw [he] at hm
        simp at hm
      have hcard := Finset.card_union_of_disjoint hdis
      have hmiss := Finset.card_sdiff_add_card_eq_card hUS
      change l<S.card at hs
      obtain ⟨x,hx'⟩ := Finset.card_pos.mp (show 0 < (S\U).card by omega)
      obtain ⟨hxs,hxu⟩ := Finset.mem_sdiff.mp hx'
      have hm : T∈occupied A J := by
        obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hTp
        exact Finset.mem_image.mpr ⟨d,(proper_mem_v17 hd).1,he⟩
      obtain ⟨C,hC,hce⟩ := Finset.mem_image.mp (occ_join hu (occ_pure hu h0 hUS) hm)
      have hnv : ∀ i∈S\U, i∉traceOf J C := by
        intro i hii h
        obtain ⟨his,hin⟩ := Finset.mem_sdiff.mp hii
        rw [hce] at h
        exact hin (hi ▸ Finset.mem_inter.mpr ⟨h,his⟩)
      by_cases hsel : C ∈ selected J Q
      · obtain ⟨q,hq,hqC,hq'⟩ := selected_singleton hQ hsel
        have heq : x=q := hq' x hxs (hnv x hx')
        have h1 : (S\U).card≤1 := Finset.card_le_one.mpr (fun i hi j hj =>
          (hq' i (Finset.mem_sdiff.mp hi).1 (hnv i hi)).trans
            (hq' j (Finset.mem_sdiff.mp hj).1 (hnv j hj)).symm)
        apply Finset.mem_union_right
        unfold X
        rw [if_pos (by omega)]
        exact Finset.mem_image.mpr ⟨C,Finset.mem_image.mpr ⟨q,heq ▸ hxs,hqC⟩,hce⟩
      have hpC : C∈P := Finset.mem_filter.mpr ⟨hC,
        Finset.card_pos.mp (show 0<(traceOf J C).card by rw [hce];omega),
        fun h=>hnv x hx' (Finset.mem_inter.mpr ⟨h (hsub hxs),hsub hxs⟩),hsel⟩
      apply Finset.mem_union_left
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨C,hpC,hce⟩,by rw [hi];omega⟩,?_⟩
      intro h
      have := (Finset.mem_powersetCard.mp h).2
      omega
    · rintro ⟨U,T⟩ h₁ ⟨U',T'⟩ h₂ he
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h₁
      obtain ⟨hc,hd⟩ := Finset.mem_product.mp h₂
      obtain ⟨h1,h2⟩ := clean U ha T hb
      obtain ⟨h3,h4⟩ := clean U' hc T' hd
      change U∪T = U'∪T' at he
      rw [he] at h1 h2
      exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)
  have h := hcount.trans (Finset.card_union_le _ _)
  have hB : B ⊆ K := pure_rich hp (by decide)
  have hh := Finset.card_sdiff_add_card_eq_card hB
  have hGc : G.card = S.card.choose l := Finset.card_powersetCard _ _
  have hBc : B.card = S.card.choose 2 := Finset.card_powersetCard _ _
  rw [Finset.card_product,hGc] at h
  change S.card.choose 2 + S.card.choose l * D.card ≤ K.card + _
  omega
end Frankl78.Low51
