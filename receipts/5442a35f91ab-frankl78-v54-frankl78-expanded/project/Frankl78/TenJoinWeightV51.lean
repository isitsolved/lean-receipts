import Frankl78.TenFibreV51

/-! Refine the mean rank of a triple fibre by retaining its intersections
with other triples. The exterior has size n. At n=1 there is at most
one pair trace. At n=2, singleton traces force all their pair unions. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3000000

private theorem singleton_balance_v51 {K : Family α} {T : Finset α}
    (ht : T.card=3) (hu : UC K) (hs : ∀ X∈K,X⊆T) :
    7*(K.filter (fun X=>X.card=1)).card ≤
      10 + 4*(K.filter (fun X=>X.card=2)).card := by
  let L := T.filter (fun x => ({x}:Finset α) ∈ K)
  have h3 : L.card ≤ 3 := (Finset.card_filter_le _ _).trans ht.le
  have hs1 : (K.filter (fun X=>X.card=1)).card ≤ L.card := by
    have hsub : K.filter (fun X=>X.card=1) ⊆ L.image (fun x => ({x}:Finset α)) := by
      intro A ha
      obtain ⟨hf,h1⟩ := Finset.mem_filter.mp ha
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h1
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨hs _ hf (Finset.mem_singleton_self _),hf⟩,rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hp : L.card.choose 2 ≤ (K.filter (fun X=>X.card=2)).card := by
    rw [←Finset.card_powersetCard]
    apply Finset.card_le_card
    intro A hA
    obtain ⟨ha,h2⟩ := Finset.mem_powersetCard.mp hA
    refine Finset.mem_filter.mpr ⟨?_,h2⟩
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h2
    have hx := (Finset.mem_filter.mp (ha (Finset.mem_insert_self x {y}))).2
    have hy := (Finset.mem_filter.mp (ha (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self y)))).2
    simpa using hu {x} hx {y} hy
  have har : ∀ l : ℕ, l≤3 → 7*l ≤ 10 + 4*l.choose 2 := by
    intro l hl
    interval_cases l <;> decide
  have := har L.card h3
  omega

theorem join_weight_v51 {K : Family α} {T : Finset α}
    (ht : T.card=3) (hu : UC K) (hs : ∀ X∈K,X⊆T) (top : T∈K)
    (n : ℕ) (hmin : ∀ X∈K, n+X.card=0 ∨ 3≤n+X.card)
    (hp : n=1 → (K.filter (fun X=>X.card=2)).card ≤ 1) :
    (∑ X∈K,(8 + (if n+X.card=3 then 5*X.card else 0))) ≤
      6*crownRankSum K + (if n=0 then 13 else 0) := by
  have hlt : ∀ X∈K,X≠T → X.card<3 := by
    intro X hX hne
    rw [←ht]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs X hX,hne⟩)
  by_cases h0 : n=0
  · subst n
    have h : (∑ X∈K,(8 + (if 0+X.card=3 then 5*X.card else 0))) ≤
        ∑ X∈K,(6*X.card + (if T=X then 5 else 0) + (if (∅ : Finset α)=X then 8 else 0)) := by
      apply Finset.sum_le_sum
      intro X hX
      have hm := hmin X hX
      have he : (∅ : Finset α) = X ↔ X.card = 0 := eq_comm.trans Finset.card_eq_zero.symm
      simp only [he]
      by_cases hT : T=X
      · subst X; simp [ht]
      have := hlt X hX (Ne.symm hT)
      split_ifs <;> omega
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,if_pos top,
      crownRankSum,if_true] at h ⊢
    split at h <;> omega
  by_cases h1 : n=1
  · subst n
    have h : (∑ X∈K,(8 + (if 1+X.card=3 then 5*X.card else 0) +
          (if T=X then 10 else 0))) ≤
        ∑ X∈K,(6*X.card + 6*(if X.card=2 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro X hX
      have hm := hmin X hX
      by_cases hT : T=X
      · subst X; simp [ht]
      have := hlt X hX (Ne.symm hT)
      split_ifs <;> omega
    have hh := hp rfl
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib (f:=fun X : Finset α=>6*X.card),
      ←Finset.mul_sum,←Finset.mul_sum,Finset.sum_ite_eq,if_pos top,Finset.sum_boole,Nat.cast_id] at h
    unfold crownRankSum
    omega
  by_cases h2 : n=2
  · subst n
    have h : (∑ X∈K,(8 + (if 2+X.card=3 then 5*X.card else 0) +
          (if T=X then 10 else 0) + 4*(if X.card=2 then 1 else 0))) ≤
        ∑ X∈K,(6*X.card + 7*(if X.card=1 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro X hX
      have hm := hmin X hX
      by_cases hT : T=X
      · subst X; simp [ht]
      have := hlt X hX (Ne.symm hT)
      split_ifs <;> omega
    have hh := singleton_balance_v51 ht hu hs
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib (f:=fun X : Finset α=>6*X.card),
      ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_ite_eq,if_pos top,
      Finset.sum_boole,Finset.sum_boole,Nat.cast_id,Nat.cast_id] at h
    unfold crownRankSum
    omega
  have hf := triple_fibre_v50 ht hu hs top
  have he : ∀ X∈K, 8 + (if n+X.card=3 then 5*X.card else 0) = 8 := by
    intro X _
    split <;> omega
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  omega

#print axioms join_weight_v51
end Frankl78
