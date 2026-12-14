import Frankl78.LowFiveV52

namespace Frankl78.Low52
variable {α : Type*} [DecidableEq α] {F : Family α} {V : Finset α}
set_option maxHeartbeats 3000000

theorem four_block (R : Root F) (hv : V.card=4) (hz : 3≤(block F V).card) :
    V∈F ∧ ∃ T∈F,T⊆V ∧ T.card=3 := by
  let Z := block F V
  have he : (∅:Finset α)∈Z := Finset.mem_filter.mpr ⟨R.emptyMember,Finset.empty_subset _⟩
  have hu : UC Z := by
    intro A ha B hb
    obtain ⟨hf,hv⟩ := Finset.mem_filter.mp ha
    obtain ⟨hg,hw⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 _ hf _ hg,Finset.union_subset hv hw⟩
  obtain ⟨D,hD,_,hall⟩ := exists_join_bound hu _ he Z (fun _ h=>h)
  change 3≤Z.card at hz
  obtain ⟨T,hT,hne⟩ := pickOutsideV13 (S:=Z) (P:=({∅,D}:Family α)) (by
    have := Finset.card_insert_le (∅:Finset α) ({D}:Family α)
    rw [Finset.card_singleton] at this
    omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hne
  obtain ⟨hf,hs⟩ := Finset.mem_filter.mp hT
  obtain ⟨hd,hdv⟩ := Finset.mem_filter.mp hD
  have h3 := root_nonempty_rank_three R hf hne.1
  have hle := Finset.card_le_card hdv
  have hlt : T.card<D.card := by
    by_contra! h
    exact hne.2 (Finset.eq_of_subset_of_card_le (hall _ hT) h)
  have heq := Finset.eq_of_subset_of_card_le hdv (by omega)
  exact ⟨heq ▸ hd,T,hf,hs,by omega⟩

private theorem nonempty_subsets_of_singletons_v49 {K : Family α} (hu : UC K)
    {P : Finset α} (hp : ∀ x ∈ P, ({x} : Finset α) ∈ K)
    (S : Finset α) (hs : S ⊆ P) (hne : S.Nonempty) : S ∈ K := by
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert x S hx ih =>
    have h1 := hp x (hs (Finset.mem_insert_self _ _))
    by_cases he : S = ∅
    · simpa [he] using h1
    · have h2 := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
        (Finset.nonempty_iff_ne_empty.mpr he)
      simpa using hu {x} h1 S h2

theorem four_balance {K : Family α} {D : Finset α}
    (hd : D.card = 4) (hU : UC K) (hsub : ∀ S ∈ K, S ⊆ D) (htop : D ∈ K)
    (he : ∅ ∈ K → 1 ≤ (crownTriplesV22 K).card) :
    K.card+3 ≤ crownRankSum K ∧
    (∅∉K → 2*K.card ≤ crownRankSum K) ∧ 6*K.card ≤ 3*crownRankSum K+K.card := by
  let P := D.filter (fun x => ({x} : Finset α) ∈ K)
  let singles := K.filter (fun S => S.card = 1)
  have hP : P.card ≤ 4 := (Finset.card_filter_le _ _).trans hd.le
  have hs : singles.card ≤ P.card := by
    have sub : singles ⊆ P.image (fun x => ({x} : Finset α)) := by
      intro S hS
      obtain ⟨hk,h1⟩ := Finset.mem_filter.mp hS
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h1
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨hsub _ hk (Finset.mem_singleton_self _),hk⟩,rfl⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  have hc : P.card.choose 3 ≤ (crownTriplesV22 K).card := by
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card
    intro T hT
    obtain ⟨h,h3⟩ := Finset.mem_powersetCard.mp hT
    exact Finset.mem_filter.mpr ⟨nonempty_subsets_of_singletons_v49 hU
      (fun x hx => (Finset.mem_filter.mp hx).2) T h
      (Finset.card_pos.mp (by omega)), h3⟩
  have hbalance : singles.card ≤ 2 + (crownTriplesV22 K).card := by
    by_cases h4 : P.card=4
    · rw [h4] at hc; change 4≤_ at hc; omega
    by_cases h3 : P.card=3
    · rw [h3] at hc; change 1≤_ at hc; omega
    omega
  have hineq :
      (∑ S ∈ K, ((2 : ℕ) + (if S.card = 3 then 1 else 0) +
        (if D = S then 2 else 0))) ≤
      ∑ S ∈ K, (S.card + (if S.card = 1 then 1 else 0) +
        (if (∅ : Finset α) = S then 2 else 0)) := by
    apply Finset.sum_le_sum
    intro S hS
    have h0 : (∅ : Finset α) = S ↔ S.card = 0 :=
      eq_comm.trans Finset.card_eq_zero.symm
    simp only [h0]
    by_cases hD : D = S
    · subst S
      simp [hd]
    rw [if_neg hD]
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_eq,if_pos htop,Finset.sum_boole,Nat.cast_id] at hineq
  have hineq' : (∑ S∈K, (1+(if S.card=3 then 2 else 0)+(if D=S then 3 else 0) : ℕ))
      ≤ ∑ S∈K,(S.card+(if (∅:Finset α)=S then 1 else 0) : ℕ) := by
    apply Finset.sum_le_sum
    intro S hs
    have h0 : (∅ : Finset α) = S ↔ S.card = 0 := eq_comm.trans Finset.card_eq_zero.symm
    simp only [h0]
    by_cases hD : D=S
    · subst S; simp [hd]
    rw [if_neg hD]
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq,
    if_pos htop,Nat.cast_id,mul_one] at hineq'
  have h3 : (∑ S∈K,(if S.card=3 then 2 else 0 : ℕ)) = 2*(crownTriplesV22 K).card := by
    simp [crownTriplesV22, ← Finset.sum_filter,Nat.mul_comm]
  rw [h3] at hineq'
  unfold crownRankSum
  by_cases h : ∅∈K
  · have := he h
    unfold singles crownTriplesV22 at *
    rw [if_pos h] at hineq hineq'
    simp only [h,not_true_eq_false,false_implies,and_true,true_and]
    omega
  unfold singles crownTriplesV22 at *
  rw [if_neg h] at hineq hineq'
  omega

end Frankl78.Low52
