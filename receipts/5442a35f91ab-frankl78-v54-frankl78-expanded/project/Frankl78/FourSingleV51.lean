import Frankl78.LoneTraceV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2000000

theorem four_single (hQ : ∀ i∈J, Threshold A i (Q i))
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ 10)
    (hu : UC A) (h0 : ∅∈A) (hpairs : ∀ i∈J, 5≤(physicalSources A i).card)
    (hj : J.card=5) (hp : 33≤(properUnselected A J Q).card)
    (hs : (singles A J).card=4)
    (hm : (outside (properUnselected A J Q) J (singles A J)).card=0) : False := by
  let P := properUnselected A J Q
  let S := singles A J
  have hsj : S⊆J := Finset.filter_subset _ _
  change S.card=4 at hs
  change 33≤P.card at hp
  have hpair : S.powersetCard 2 ⊆ occupied P J := pure_pairs hu h0 hQ hb
    (show 3*10<P.card by omega)
  have hone : ∀ B∈P, (B∩S).Nonempty := by
    intro B hB
    by_contra h
    have hmem : traceOf J B ∈ outside P J S := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hB, by unfold traceOf
                                        rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hsj,
                                          Finset.not_nonempty_iff_eq_empty.mp h]⟩
    exact (Finset.card_pos.mpr ⟨_,hmem⟩).ne' hm
  have hbound : ∀ B∈P, (B∩S).card ≤ 2 := by
    let K := P.filter (fun B=>2≤(B∩S).card)
    let L := P.filter (fun B=>3≤(B∩S).card)
    have hn : S.powersetCard 2 ⊆ occupied K J := by
      intro U hU
      obtain ⟨hv,hc⟩ := Finset.mem_powersetCard.mp hU
      obtain ⟨T,ht,he⟩ := Finset.mem_image.mp (hpair hU)
      have heq : T∩S=U := by
        rw [←Finset.inter_eq_left.mpr hv,←he]
        unfold traceOf
        rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hsj]
      exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,by rw [heq,hc]⟩,he⟩
    intro B hB
    by_contra! h
    have hL : 1≤L.card := Finset.card_pos.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,h⟩⟩
    have hK : 7≤K.card := by
      have hsub : insert (traceOf J B) (S.powersetCard 2) ⊆ occupied K J :=
        Finset.insert_subset (Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,by omega⟩,rfl⟩) hn
      have hnot : traceOf J B ∉ S.powersetCard 2 := by
        intro h'
        have hh := (Finset.mem_powersetCard.mp h').2
        have hle : (B∩S).card≤(traceOf J B).card := Finset.card_le_card
          (fun _ hi=>Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,hsj (Finset.mem_inter.mp hi).2⟩)
        omega
      have hh := (Finset.card_le_card hsub).trans (show (occupied K J).card ≤ K.card from Finset.card_image_le)
      rw [Finset.card_insert_of_not_mem hnot,Finset.card_powersetCard,hs] at hh
      exact hh
    have hh : (∑ T∈P, (1+(if 2≤(T∩S).card then 1 else 0)+(if 3≤(T∩S).card then 1 else 0) : ℕ)) ≤
        ∑ T∈P,(T∩S).card := by
      apply Finset.sum_le_sum
      intro T ht
      have := Finset.card_pos.mpr (hone T ht)
      split_ifs <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,
      Nat.cast_id,Nat.cast_id,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hh
    have he : P.card+K.card+L.card≤S.card*10 := hh.trans (budget_sum (J:=S) (fun _ hi=>hb _ (hsj hi)))
    omega
  obtain ⟨y,hy,hyS⟩ := pickOutsideV13 (S:=J) (P:=S) (by omega)
  obtain ⟨B,hB⟩ := Finset.card_pos.mp (show 0<(unselectedSources A J Q y).card from
    lt_of_lt_of_le (by decide : 0<4) (four_unselected_sources hQ (hpairs y hy)))
  obtain ⟨hB,hns⟩ := Finset.mem_filter.mp hB
  obtain ⟨hBA,hby,hBA'⟩ := Finset.mem_filter.mp hB
  have hmiss : ¬ S⊆B := by
    intro h
    have hp' : B∈P := Finset.mem_filter.mpr ⟨hBA,Finset.card_pos.mp
      (lt_of_lt_of_le (show 0<S.card by omega)
        (Finset.card_le_card (show S ⊆ B∩J from fun _ hi=>Finset.mem_inter.mpr ⟨h hi,hsj hi⟩))),
      fun h=>hby (h hy),hns⟩
    have hh := hbound B hp'
    rw [Finset.inter_eq_right.mpr h] at hh
    omega
  obtain ⟨x,hx,hxb⟩ := Finset.not_subset.mp hmiss
  have hxy : x≠y := fun e=>hyS (e ▸ hx)
  obtain ⟨T,hT,he⟩ := Finset.mem_image.mp (occ_pure hu h0
    (show S.erase x ⊆ singles A J from Finset.erase_subset _ _))
  have hxT : x∉traceOf J T := by rw [he];simp
  have htQ : T∉selected J Q := by
    intro h
    obtain ⟨q,hq,hqt,hq'⟩ := selected_singleton hQ h
    have hqx := hq' x hx hxT
    subst q
    have hym : y∈Q x := (hQ x hq).2.2 _ hBA' (by simp [hxy,hxb]) (Finset.mem_insert_self _ _)
    rw [hqt] at hym
    have hy' : y∈traceOf J T := Finset.mem_inter.mpr ⟨hym,hy⟩
    rw [he] at hy'
    exact hyS (Finset.mem_erase.mp hy').2
  have hc := Finset.card_erase_add_one hx
  have htp : T∈P := Finset.mem_filter.mpr ⟨hT,Finset.card_pos.mp
    (show 0<(traceOf J T).card by rw [he];omega),
    fun h=>hxT (Finset.mem_inter.mpr ⟨h (hsj hx),hsj hx⟩),htQ⟩
  have hht := hbound T htp
  have hle : S.erase x ⊆ T∩S := fun i hi=>Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp (show i∈traceOf J T by rw [he];exact hi)).1,(Finset.mem_erase.mp hi).2⟩
  have := Finset.card_le_card hle
  omega
end Frankl78.Low51
