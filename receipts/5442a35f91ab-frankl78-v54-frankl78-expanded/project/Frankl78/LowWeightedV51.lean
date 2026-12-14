import Frankl78.SingletonCostV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2300000

def outside (P : Family α) (J S : Finset α) :=
  (occupied P J).filter (fun T => T∩S=∅)

def rich (P : Family α) (J S : Finset α) :=
  (occupied P J).filter (fun T => 4 ≤ T.card + (T∩S).card)

theorem occ_join (hu : UC A) {B D : Finset α} (hB : B∈occupied A J)
    (hD : D∈occupied A J) : B∪D∈occupied A J := by
  obtain ⟨X,hX,hx⟩ := Finset.mem_image.mp hB
  obtain ⟨Y,hY,hy⟩ := Finset.mem_image.mp hD
  exact Finset.mem_image.mpr ⟨X∪Y,hu X hX Y hY,by rw [trace_union,hx,hy]⟩

theorem occ_pure (hu : UC A) (h0 : ∅∈A) {B : Finset α} (hs : B ⊆ singles A J) :
    B ∈ occupied A J := by
  induction B using Finset.induction_on with
  | empty => exact Finset.mem_image.mpr ⟨∅,h0,by simp [traceOf]⟩
  | @insert x B hx ih =>
    exact occ_insert hu (hs (Finset.mem_insert_self _ _))
      (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))

theorem pure_pairs (hu : UC A) (h0 : ∅∈A) (hQ : ∀ i∈J, Threshold A i (Q i))
    {t : ℕ} (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : 3*t < (properUnselected A J Q).card) :
    (singles A J).powersetCard 2 ⊆ occupied (properUnselected A J Q) J := by
  intro B hb'
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hb'
  obtain ⟨T,ht,he⟩ := Finset.mem_image.mp (occ_pure hu h0 hs)
  have hne : (traceOf J T).Nonempty := Finset.card_pos.mp (by rw [he,hc];decide)
  have hbj : B⊆J := Finset.Subset.trans hs (Finset.filter_subset _ _)
  have hpr : ¬ J ⊆ T := by
    intro h
    obtain ⟨D,_,hd,a,ha,haj⟩ := avoid hb hp B hbj (by omega)
    exact hd a (he ▸ (show a∈traceOf J T from Finset.mem_inter.mpr ⟨h haj,haj⟩)) ha
  have hns : T ∉ selected J Q := by
    intro h
    obtain ⟨q,hq,hqt⟩ := Finset.mem_image.mp h
    obtain ⟨D,hd,hd',a,ha,haj⟩ := avoid hb hp (insert q B)
      (Finset.insert_subset hq hbj) ((Finset.card_insert_le _ _).trans (by omega))
    obtain ⟨U,hU,hu'⟩ := Finset.mem_image.mp hd
    have hqU : q∉U := by
      intro hq'
      apply hd' q (Finset.mem_insert_self _ _)
      rw [←hu']
      exact Finset.mem_inter.mpr ⟨hq',hq⟩
    have hsub := (hQ q hq).2.2 U hU hqU
    rw [hqt] at hsub
    have hab : a∈B := by
      rw [←he]
      rw [←hu'] at ha
      exact Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp ha).1,haj⟩
    exact hd' a (Finset.mem_insert_of_mem hab) ha
  exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,hne,hpr,hns⟩,he⟩

theorem budget_sum {P : Family α} {t : ℕ} (hb : ∀ i∈J, freq P i ≤ t) :
    (∑ B∈P,(B∩J).card) ≤ J.card*t := by
  have hs := Finset.sum_le_sum hb
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hs
  rw [trace_incidence_v50]
  exact hs

/-- A trace avoiding every singleton label occurs at most t times. Every
pure pair spends an extra unit of singleton incidence. -/
theorem outside_budget {P : Family α} {S : Finset α} {t : ℕ} (hs : S⊆J)
    (hb : ∀ i∈J, freq P i ≤ t) (hne : ∀ B∈P,(B∩J).Nonempty)
    (hp : S.powersetCard 2 ⊆ occupied P J) :
    P.card + S.card.choose 2 ≤ S.card*t + (outside P J S).card*t := by
  let D := P.filter (fun T => T∩S=∅)
  let H := P.filter (fun T => 2≤(T∩S).card)
  have hsum : (∑ T∈P, (1+(if 2≤(T∩S).card then 1 else 0) : ℕ)) ≤
      ∑ T∈P, ((T∩S).card + (if T∩S=∅ then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    by_cases hh : T∩S=∅
    · simp [hh]
    · have hh' := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hh)
      split_ifs <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,
    Nat.cast_id,Nat.cast_id,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hsum
  change P.card+H.card ≤ (∑ T∈P,(T∩S).card)+D.card at hsum
  have hH : S.powersetCard 2 ⊆ occupied H J := by
    intro B hB
    obtain ⟨hu,hc⟩ := Finset.mem_powersetCard.mp hB
    obtain ⟨T,ht,he⟩ := Finset.mem_image.mp (hp hB)
    have heq : T∩S = B := by
      rw [←Finset.inter_eq_left.mpr hu,←he]
      unfold traceOf
      rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs]
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,by rw [heq,hc]⟩,he⟩
  have h2 := (Finset.card_le_card hH).trans (show (occupied H J).card ≤ H.card from Finset.card_image_le)
  rw [Finset.card_powersetCard] at h2
  have hd : D.card ≤ (outside P J S).card*t := by
    let f := traceOf J
    have maps : ∀ T∈D, f T∈outside P J S := by
      intro T hT
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨T,hm,rfl⟩,by
        unfold f traceOf
        rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs,he]⟩
    have hle : ∀ B∈outside P J S,
        (∑ _T∈D.filter (fun T=>f T=B), (1:ℕ)) ≤ t := by
      intro B hB
      obtain ⟨T,ht,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
      obtain ⟨x,hx⟩ := hne T ht
      have hsub : D.filter (fun T=>f T=B) ⊆ column P x := by
        intro U hU
        obtain ⟨hm,he'⟩ := Finset.mem_filter.mp hU
        have hx' : x∈f U := by rw [he',←he];exact hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,(Finset.mem_inter.mp hx').1⟩
      simpa using (Finset.card_le_card hsub).trans (hb x (Finset.mem_inter.mp hx).2)
    have hh := Finset.sum_le_sum hle
    rw [Finset.sum_fiberwise_of_maps_to maps] at hh
    simpa using hh
  have hx := budget_sum (J:=S) (fun i hi=>hb i (hs hi))
  omega

theorem trace_mass {B : Finset α} (hB : B ∈ occupied (properUnselected A J Q) J) :
    2 ≤ B.card + (B∩singles A J).card := by
  obtain ⟨T,ht,he⟩ := Finset.mem_image.mp hB
  have hp : 0<B.card := by
    rw [←he]
    exact Finset.card_pos.mpr (Finset.mem_filter.mp ht).2.1
  by_cases h1 : B.card=1
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h1
    have hxj : x∈J := (Finset.mem_inter.mp
      (show x∈traceOf J T by rw [he,hx];simp)).2
    have hxs : x∈singles A J := Finset.mem_filter.mpr ⟨hxj,Finset.mem_image.mpr
      ⟨T,(proper_mem_v17 ht).1,he.trans hx⟩⟩
    have hpos : 0<(B∩singles A J).card :=
      Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨by rw [hx];simp,hxs⟩⟩
    omega
  omega

theorem weighted {t : ℕ} (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t) :
    let P := properUnselected A J Q
    let S := singles A J
    2*P.card + 2*(rich P J S).card ≤ J.card*t + S.card*t := by
  intro P S
  have hs : S⊆J := Finset.filter_subset _ _
  let H := P.filter (fun T=>4≤(T∩J).card+(T∩S).card)
  have hsub : rich P J S ⊆ occupied H J := by
    intro B hB
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hB
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hm
    unfold traceOf at hc
    rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs] at hc
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,hc⟩,rfl⟩
  have hcard := (Finset.card_le_card hsub).trans
    (show (occupied H J).card ≤ H.card from Finset.card_image_le)
  have hsum : (∑ T∈P, (2+2*(if 4≤(T∩J).card+(T∩S).card then 1 else 0) : ℕ)) ≤
      ∑ T∈P, ((T∩J).card + (T∩S).card) := by
    apply Finset.sum_le_sum
    intro T hT
    have h := trace_mass (A:=A) (J:=J) (Q:=Q)
      (show traceOf J T ∈ occupied P J from Finset.mem_image_of_mem _ hT)
    change 2 ≤ (T∩J).card + ((T∩J)∩S).card at h
    rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs] at h
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
      Finset.sum_boole,Nat.cast_id,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsum
  change P.card*2+2*H.card ≤ (∑ T∈P,(T∩J).card)+(∑ T∈P,(T∩S).card) at hsum
  have hh : (∑ T∈P,(T∩J).card) ≤ J.card*t := budget_sum hb
  have hh' : (∑ T∈P,(T∩S).card) ≤ S.card*t :=
    budget_sum (J:=S) (fun _ hi=>hb _ (hs hi))
  omega

end Frankl78.Low51
