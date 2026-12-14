import Frankl78.DoubleJoinV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2500000

theorem extra_cover {P : Family α} {S W T : Finset α} {t : ℕ} (hs : S⊆W) (hw : W⊆J)
    (hb : ∀ i∈J, freq P i ≤ t)
    (hp : S.powersetCard 2 ⊆ occupied P J)
    (ht : T∈occupied P J) (ht2 : 2≤(T∩W).card) (htn : T∉S.powersetCard 2)
    (hc : ∀ B∈P, (B∩W).Nonempty) :
    P.card+S.card.choose 2+1 ≤ W.card*t := by
  let K := P.filter (fun T=>2≤(T∩W).card)
  have hsum : (∑ T∈P,(1+(if 2≤(T∩W).card then 1 else 0) : ℕ)) ≤ ∑ T∈P,(T∩W).card := by
    apply Finset.sum_le_sum
    intro T ht
    have := Finset.card_pos.mpr (hc T ht)
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hsum
  have h : P.card+K.card ≤ W.card*t := hsum.trans (budget_sum (fun _ hi=>hb _ (hw hi)))
  have hsub : insert T (S.powersetCard 2) ⊆ occupied K J := by
    intro B hB
    have hm : B∈occupied P J ∧ 2≤(B∩W).card := by
      rcases Finset.mem_insert.mp hB with rfl|hB
      · exact ⟨ht,ht2⟩
      obtain ⟨hu,hc⟩ := Finset.mem_powersetCard.mp hB
      exact ⟨hp hB,by rw [Finset.inter_eq_left.mpr (Finset.Subset.trans hu hs),hc]⟩
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hm.1
    have hh := hm.2
    unfold traceOf at hh
    rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hw] at hh
    exact Finset.mem_image.mpr ⟨C,Finset.mem_filter.mpr ⟨hC,hh⟩,rfl⟩
  have hh := (Finset.card_le_card hsub).trans (show (occupied K J).card ≤ K.card from Finset.card_image_le)
  rw [Finset.card_insert_of_not_mem htn,Finset.card_powersetCard] at hh
  omega

theorem bonus_three (hu : UC A) (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : (singles A J).powersetCard 2 ⊆ occupied (properUnselected A J Q) J)
    (hs : (singles A J).card = 3)
    (hm : (outside (properUnselected A J Q) J (singles A J)).card=1) :
    (properUnselected A J Q).card+4≤4*t := by
  let P := properUnselected A J Q
  let S := singles A J
  obtain ⟨D,he⟩ := Finset.card_eq_one.mp hm
  have hD : D∈outside P J S := by rw [he];simp
  obtain ⟨hocc,hz⟩ := Finset.mem_filter.mp hD
  have hd := trace_mass (A:=A) (J:=J) (Q:=Q) hocc
  change 2≤D.card+(D∩S).card at hd
  rw [hz,Finset.card_empty] at hd
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<D.card by omega)
  obtain ⟨B,hB,hbe⟩ := Finset.mem_image.mp hocc
  have hyj : y∈J := (Finset.mem_inter.mp (show y∈traceOf J B by rw [hbe];exact hy)).2
  have hdis : Disjoint D S := Finset.disjoint_iff_inter_eq_empty.mpr hz
  have hys : y∉S := Finset.disjoint_left.mp hdis hy
  change S.card=3 at hs
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have hxd : x∉D := fun h=>Finset.disjoint_left.mp hdis h hx
  have hxy : x≠y := fun e=>hys (e ▸ hx)
  have hU : S\insert x D = S.erase x := by
    ext i
    by_cases hi : i∈S
    · simp [hi,show i∉D from fun h=>Finset.disjoint_left.mp hdis h hi]
    · simp [hi]
  have hDo : D∈occupied A J := Finset.mem_image.mpr ⟨B,(proper_mem_v17 hB).1,hbe⟩
  have hf := fee_two hQ (occ_insert hu hx hDo) (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hy) hxy (Finset.Subset.refl S)
    (by rw [hU];have := Finset.card_erase_add_one hx;omega)
  obtain ⟨C,hC,hce⟩ := Finset.mem_image.mp hf
  have ho : insert x D ∈ occupied P J := Finset.mem_image.mpr
    ⟨C,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hC).1).1,hce⟩
  have hsj : S ⊆ J := Finset.filter_subset _ _
  have hh := extra_cover (Finset.subset_insert y S) (Finset.insert_subset hyj hsj) hb hp ho
    (Finset.one_lt_card.mpr ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hx⟩,
      y,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hy,Finset.mem_insert_self _ _⟩,hxy⟩)
    (fun h=>hys ((Finset.mem_powersetCard.mp h).1 (Finset.mem_insert_of_mem hy))) (by
      intro T ht
      by_cases h : (T∩S).Nonempty
      · obtain ⟨i,hi⟩ := h
        exact ⟨i,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,Finset.mem_insert_of_mem (Finset.mem_inter.mp hi).2⟩⟩
      have htd : traceOf J T ∈ outside P J S := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ ht,by
          unfold traceOf
          rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hsj,Finset.not_nonempty_iff_eq_empty.mp h]⟩
      rw [he] at htd
      exact ⟨y,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp
        (show y∈traceOf J T by rw [Finset.mem_singleton.mp htd];exact hy)).1,Finset.mem_insert_self _ _⟩⟩)
  change P.card+S.card.choose 2+1≤(insert y S).card*t at hh
  rw [Finset.card_insert_of_not_mem hys,hs] at hh
  exact hh

theorem bonus_five (hu : UC A) (h0 : ∅∈A) (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : (singles A J).powersetCard 2 ⊆ occupied (properUnselected A J Q) J)
    (hs : (singles A J).card = 5)
    (hm : (outside (properUnselected A J Q) J (singles A J)).card=0) :
    (properUnselected A J Q).card+11≤5*t := by
  let P := properUnselected A J Q
  let S := singles A J
  change S.card=5 at hs
  have hsj : S ⊆ J := Finset.filter_subset _ _
  obtain ⟨B,hbs,hc⟩ := Finset.exists_subset_card_eq (show 3≤S.card by omega)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1<B.card by omega)
  have he := Finset.card_sdiff_add_card_eq_card hbs
  have hh := fee_two hQ (occ_pure hu h0 hbs) hx hy hne (Finset.Subset.refl S) (by omega)
  obtain ⟨T,hT,hEq⟩ := Finset.mem_image.mp hh
  have ho : B∈occupied P J := Finset.mem_image.mpr ⟨T,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hT).1).1,hEq⟩
  have h := extra_cover (Finset.Subset.refl S) hsj hb hp ho (by rw [Finset.inter_eq_left.mpr hbs,hc];decide)
    (by intro h; have := (Finset.mem_powersetCard.mp h).2;omega) (by
      intro U hU
      by_contra h
      have htt : traceOf J U ∈ outside P J S := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ hU,by
          unfold traceOf
          rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hsj,Finset.not_nonempty_iff_eq_empty.mp h]⟩
      exact (Finset.card_pos.mpr ⟨_,htt⟩).ne' hm)
  change P.card+S.card.choose 2+1≤S.card*t at h
  rw [hs] at h
  exact h
end Frankl78.Low51
