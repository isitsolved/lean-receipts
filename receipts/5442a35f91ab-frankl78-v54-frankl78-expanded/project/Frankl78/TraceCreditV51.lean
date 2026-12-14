import Frankl78.Low69V51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 3000000

def credit (S B : Finset α) := B.card+(B∩S).card-2

theorem credit_sum {L : Family α} (hs : L⊆properUnselected A J Q) (W : Finset α)
    (hw : W⊆J) (hsub : ∀ T∈L,T∩J ⊆ W) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    {M : Family α} (hm : M⊆occupied L J) :
    let S := singles A J
    2*L.card + (∑ B∈M,credit S B) ≤ (W.card + S.card)*t := by
  intro S
  have hsj : S ⊆ J := Finset.filter_subset _ _
  have hs1 : (∑ B∈M,credit S B) ≤ ∑ T∈L,credit S (traceOf J T) := by
    apply le_trans (Finset.sum_le_sum_of_subset hm)
    exact Finset.sum_image_le_of_nonneg (fun _ _=>Nat.zero_le _)
  have he : (∑ T∈L,(2 + credit S (traceOf J T))) =
      ∑ T∈L, ((T∩W).card+(T∩S).card) := by
    apply Finset.sum_congr rfl
    intro T ht
    have h := trace_mass (A:=A) (J:=J) (Q:=Q) (Finset.mem_image_of_mem (traceOf J) (hs ht))
    have heq : T∩W=T∩J := by
      rw [← Finset.inter_eq_left.mpr (hsub T ht),Finset.inter_assoc,Finset.inter_eq_right.mpr hw]
    unfold credit traceOf
    change 2≤(T∩J).card+((T∩J)∩S).card at h
    rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hsj] at h
    rw [heq,Finset.inter_assoc,Finset.inter_eq_right.mpr hsj]
    omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at he
  have h1 := budget_sum (J:=W) (fun i hi=>(freq_mono hs i).trans (hb i (hw hi)))
  have h2 := budget_sum (J:=S) (fun i hi=>(freq_mono hs i).trans (hb i (hsj hi)))
  rw [Nat.add_mul]
  omega

theorem selected_cost (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t) {T : Finset α}
    (hsel : T∈selected J Q) {M : Family α} (hm : M⊆occupied (properUnselected A J Q) J)
    (hsub : ∀ B∈M,B⊆traceOf J T) :
    let S := singles A J
    2*(properUnselected A J Q).card + (∑ B∈M,credit S B) ≤ ((traceOf J T).card+S.card+2)*t := by
  intro S
  obtain ⟨q,hq,hqt⟩ := Finset.mem_image.mp hsel
  let P := properUnselected A J Q
  let L := P \ column P q
  have hl : L⊆P := Finset.sdiff_subset
  have hc : L.card+freq P q=P.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hlt : ∀ U∈L,U∩J ⊆ traceOf J T := by
    intro U hU i hi
    have hn : q∉U := fun h=>(Finset.mem_sdiff.mp hU).2 (Finset.mem_filter.mpr ⟨hl hU,h⟩)
    have h := (hQ q hq).2.2 U (proper_mem_v17 (hl hU)).1 hn
    rw [hqt] at h
    exact Finset.mem_inter.mpr ⟨h (Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2⟩
  have hml : M ⊆ occupied L J := by
    intro B hB
    obtain ⟨U,hU,he⟩ := Finset.mem_image.mp (hm hB)
    refine Finset.mem_image.mpr ⟨U,Finset.mem_sdiff.mpr ⟨hU,?_⟩,he⟩
    intro h
    have hx : q∈traceOf J U := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h).2,hq⟩
    rw [he] at hx
    have hqT := (Finset.mem_inter.mp (hsub B hB hx)).1
    rw [←hqt] at hqT
    exact (hQ q hq).2.1 hqT
  have he := credit_sum hl (traceOf J T) Finset.inter_subset_right hlt hb hml
  change 2*L.card + (∑ B∈M,credit S B) ≤ ((traceOf J T).card+S.card)*t at he
  have hq' : freq P q≤t := hb q hq
  change 2*P.card + _ ≤ _
  rw [Nat.add_mul]
  omega

theorem rank_ident (J B : Finset α) : traceRankV17 J B = (traceOf J B).card := by
  unfold traceRankV17 traceOf
  rw [Finset.inter_comm]
  rfl

theorem selected_rank (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    {l : ℕ} (h : (l+(singles A J).card+2)*t < 2*(properUnselected A J Q).card) :
    ∀ B∈selected J Q,l+1≤traceRankV17 J B := by
  intro B hB
  have hc := selected_cost hQ hb hB (M:=∅) (Finset.empty_subset _) (by simp)
  dsimp only at hc
  rw [Finset.sum_empty,Nat.add_zero] at hc
  rw [rank_ident]
  by_contra! hlt
  have := Nat.mul_le_mul_right t (show (traceOf J B).card+(singles A J).card+2 ≤
    l+(singles A J).card+2 by omega)
  omega
end Frankl78.Low51
