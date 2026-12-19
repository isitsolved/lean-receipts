import Frankl78.Low67V51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2500000

/-- If an occupied triple were a threshold for q, all proper rows
missing q would be concentrated on those three labels. -/
theorem occthree (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hwide : ((singles A J).card+5)*t < 2*(properUnselected A J Q).card)
    (hj : 4≤J.card) {B : Finset α} (hB : B ∈ occupied A J) (hc : B.card=3) :
    B ∈ occupied (properUnselected A J Q) J := by
  let P := properUnselected A J Q
  let S := singles A J
  obtain ⟨T,ht,he⟩ := Finset.mem_image.mp hB
  have hbj : B⊆J := by rw [←he]; exact Finset.inter_subset_right
  have hpr : ¬ J ⊆ T := by
    intro h
    have hsub : J ⊆ B := by rw [←he]; exact fun _ hi=>Finset.mem_inter.mpr ⟨h hi,hi⟩
    have := Finset.card_le_card hsub
    omega
  have hn : T∉selected J Q := by
    intro h
    obtain ⟨q,hq,hqt⟩ := Finset.mem_image.mp h
    let Z := P \ column P q
    have hs : Z⊆P := Finset.sdiff_subset
    have hzs : Z.card + freq P q=P.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have htq : freq P q ≤ t := hb q hq
    have hsum : (∑ _U∈Z,(2:ℕ)) ≤ ∑ U∈Z, ((U∩B).card+(U∩S).card) := by
      apply Finset.sum_le_sum
      intro U hu
      have hqU : q∉U := fun h=> (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨hs hu,h⟩)
      have hus := (hQ q hq).2.2 U (proper_mem_v17 (hs hu)).1 hqU
      rw [hqt] at hus
      have hh := trace_mass (A:=A) (J:=J) (Q:=Q)
        (show traceOf J U∈occupied P J from Finset.mem_image_of_mem _ (hs hu))
      change 2 ≤ (U∩J).card + ((U∩J)∩S).card at hh
      have heq : U∩B=U∩J := by
        rw [←he]
        unfold traceOf
        rw [←Finset.inter_assoc,Finset.inter_eq_left.mpr hus]
      have hsj : S ⊆ J := Finset.filter_subset _ _
      rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hsj] at hh
      rw [heq]
      exact hh
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib] at hsum
    have h1 := budget_sum (J:=B) (fun i hi => (freq_mono hs i).trans (hb i (hbj hi)))
    have h2 := budget_sum (J:=S) (fun i hi =>
      (freq_mono hs i).trans (hb i (Finset.mem_filter.mp hi).1))
    rw [hc] at h1
    change (S.card+5)*t < 2*P.card at hwide
    rw [Nat.add_mul] at hwide
    omega
  exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,Finset.card_pos.mp
    (show 0<(traceOf J T).card by rw [he,hc];decide),hpr,hn⟩,he⟩

def light (P : Family α) (J S : Finset α) :=
  (outside P J S).filter (fun T=>T.card=2)

def heavy (P : Family α) (J S : Finset α) :=
  P.filter (fun T=>T∩S=∅ ∧ 3≤(T∩J).card)

def innerRich (P : Family α) (J S : Finset α) :=
  (rich P J S).filter (fun T=> T∩S ≠ ∅)

theorem light_budget (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hu : UC A) (h0 : ∅∈A)
    (hp : 3*t < (properUnselected A J Q).card) :
    let P := properUnselected A J Q
    let S := singles A J
    2*P.card + 2*(innerRich P J S).card + (heavy P J S).card ≤ J.card*t+S.card*t ∧
    P.card+S.card.choose 2 ≤ S.card*t + (light P J S).card*t + (heavy P J S).card := by
  intro P S
  let H := heavy P J S
  let L := P \ H
  have hsub : L⊆P := Finset.sdiff_subset
  have hsum : L.card+H.card=P.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hs : S⊆J := Finset.filter_subset _ _
  have hpair := pure_pairs hu h0 hQ hb hp
  constructor
  · let K := P.filter (fun T=>T∩S≠∅ ∧ 4≤(T∩J).card+(T∩S).card)
    have hsub' : innerRich P J S ⊆ occupied K J := by
      intro B hB
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hB
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hm
      obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hm
      unfold traceOf at hc hn
      rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs] at hc hn
      exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,hn,hc⟩,rfl⟩
    have hcard := (Finset.card_le_card hsub').trans
      (show (occupied K J).card ≤ K.card from Finset.card_image_le)
    have hsum' : (∑ T∈P, (2+2*(if T∩S≠∅ ∧ 4≤(T∩J).card+(T∩S).card then 1 else 0) +
        (if T∩S=∅ ∧ 3≤(T∩J).card then 1 else 0) : ℕ)) ≤
        ∑ T∈P, ((T∩J).card + (T∩S).card) := by
      apply Finset.sum_le_sum
      intro T hT
      have h := trace_mass (A:=A) (J:=J) (Q:=Q)
        (show traceOf J T ∈ occupied P J from Finset.mem_image_of_mem _ hT)
      change 2 ≤ (T∩J).card + ((T∩J)∩S).card at h
      rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs] at h
      by_cases e : T∩S=∅ <;> simp only [e, ne_eq, not_true_eq_false, not_false_eq_true, false_and, true_and, if_false] at h ⊢ <;> split_ifs <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
        Finset.sum_boole,Finset.sum_boole,Nat.cast_id,Nat.cast_id,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsum'
    change P.card*2+2*K.card+H.card ≤ (∑ T∈P,(T∩J).card)+(∑ T∈P,(T∩S).card) at hsum'
    have hh : (∑ T∈P,(T∩J).card) ≤ J.card*t := budget_sum hb
    have hh' : (∑ T∈P,(T∩S).card) ≤ S.card*t :=
      budget_sum (J:=S) (fun _ hi=>hb _ (hs hi))
    change 2*P.card + 2*(innerRich P J S).card + H.card ≤ _
    omega
  · have hl : S.powersetCard 2 ⊆ occupied L J := by
      intro B hB
      obtain ⟨T,ht,he⟩ := Finset.mem_image.mp (hpair hB)
      refine Finset.mem_image.mpr ⟨T,Finset.mem_sdiff.mpr ⟨ht,?_⟩,he⟩
      intro h
      have h3 : 3≤(traceOf J T).card := (Finset.mem_filter.mp h).2.2
      rw [he,(Finset.mem_powersetCard.mp hB).2] at h3
      omega
    have ht := outside_budget (P:=L) hs (fun i hi=>(freq_mono hsub i).trans (hb i hi))
      (fun _ h=>(Finset.mem_filter.mp (hsub h)).2.1) hl
    have hout : outside L J S ⊆ light P J S := by
      intro B hB
      obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hB
      obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hm
      have hocc : traceOf J T ∈ occupied P J := Finset.mem_image_of_mem _ (hsub ht)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hocc,hz⟩,?_⟩
      have h2 := trace_mass (A:=A) (J:=J) (Q:=Q) hocc
      change 2 ≤ (traceOf J T).card + (traceOf J T ∩ S).card at h2
      rw [hz,Finset.card_empty] at h2
      unfold traceOf at hz
      rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs] at hz
      have hlt : ¬ 3≤(traceOf J T).card := fun hh => (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr
        ⟨hsub ht,hz,hh⟩)
      change (traceOf J T).card = 2
      omega
    have := Nat.mul_le_mul_right t (Finset.card_le_card hout)
    change P.card+S.card.choose 2 ≤ S.card*t + (light P J S).card*t + H.card
    omega

end Frankl78.Low51
