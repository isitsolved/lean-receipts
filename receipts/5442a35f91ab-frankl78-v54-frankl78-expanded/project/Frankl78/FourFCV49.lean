import Frankl78.TripleCostV48

/-! Three distinct triples inside four points are Frankl-complete.
An exterior fibre has average trace size at least two. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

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

private theorem four_fc_fibre_v49 {K : Family α} {D : Finset α}
    (hd : D.card = 4) (hU : UC K) (hsub : ∀ S ∈ K, S ⊆ D) (htop : D ∈ K)
    (he : ∅ ∈ K → 3 ≤ (crownTriplesV22 K).card) :
    2 * K.card ≤ crownRankSum K := by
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
  have hbalance : 2 * (if (∅ : Finset α) ∈ K then 1 else 0) + singles.card ≤
      2 + (crownTriplesV22 K).card := by
    by_cases h4 : P.card = 4
    · rw [h4] at hc
      change 4 ≤ _ at hc
      split <;> omega
    by_cases hem : (∅ : Finset α) ∈ K
    · have := he hem
      rw [if_pos hem]
      omega
    rw [if_neg hem]
    by_cases h3 : P.card = 3
    · rw [h3] at hc
      change 1 ≤ _ at hc
      omega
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
  unfold crownTriplesV22 singles at hbalance
  unfold crownRankSum
  split at hbalance <;> rename_i h <;> simp only [h,if_true,if_false] at hineq <;> omega


/-- Sum the four-point estimate in each fibre of A ↦ A \\ D. -/
theorem no_three_in_four_v49 (R : Root F) {D : Finset α} (hd : D.card = 4) :
    ((crownTriplesV22 F).filter (fun A => A ⊆ D)).card ≤ 2 := by
  let C := (crownTriplesV22 F).filter (fun A => A ⊆ D)
  by_contra! hn
  have hc : 3 ≤ C.card := hn
  have ci : ∀ X ∈ C, X ∈ F ∧ X.card = 3 ∧ X ⊆ D := by
    intro X h
    obtain ⟨ht,hs⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2,hs⟩
  have hdF : D ∈ F := by
    obtain ⟨X,hX,Y,hY,hnxy⟩ := Finset.one_lt_card.mp (show 1 < C.card by omega)
    obtain ⟨hx,hx3,hxd⟩ := ci X hX
    obtain ⟨hy,hy3,hyd⟩ := ci Y hY
    have hu : X ∪ Y = D := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset hxd hyd)
      by_contra! h
      have ex : X = X ∪ Y := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have ey : Y = X ∪ Y := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact hnxy (ex.trans ey.symm)
    rw [← hu]
    exact R.minimal.1.1 X hx Y hy
  let proj := fun A : Finset α => A \ D
  let trace := fun A : Finset α => A ∩ D
  let I := F.image proj
  have hproj : ∀ A ∈ F, proj A ∈ I := fun A ha => Finset.mem_image_of_mem _ ha
  have hf : ∀ O ∈ I, (∑ _A ∈ F.filter (fun A => proj A = O), (2 : ℕ)) ≤
      ∑ A ∈ F.filter (fun A => proj A = O), (trace A).card := by
    intro O hO
    let J := F.filter (fun A => proj A = O)
    let K := J.image trace
    have hi : Set.InjOn trace (↑J : Set (Finset α)) := by
      intro A ha B hb he
      have h : A \ D = B \ D :=
        (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      calc
        A = (A \ D) ∪ trace A := (Finset.sdiff_union_inter _ _).symm
        _ = (B \ D) ∪ trace B := by rw [h,he]
        _ = B := Finset.sdiff_union_inter _ _
    have hu : UC K := by
      intro X hx Y hy
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hfa,hoa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hfb,hob⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_image.mpr ⟨A ∪ B,Finset.mem_filter.mpr
        ⟨R.minimal.1.1 A hfa B hfb,?_⟩,Finset.union_inter_distrib_right _ _ _⟩
      unfold proj at hoa hob ⊢
      rw [Finset.union_sdiff_distrib,hoa,hob,Finset.union_idempotent]
    have hs : ∀ X ∈ K, X ⊆ D := by
      intro X hx
      obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.inter_subset_right
    have hjoin : ∀ A ∈ J, ∀ X ∈ F, X ⊆ D → trace A ∪ X ∈ K := by
      intro A ha X hx hxd
      obtain ⟨hfa,hoa⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_image.mpr ⟨A ∪ X, Finset.mem_filter.mpr
        ⟨R.minimal.1.1 A hfa X hx,?_⟩,?_⟩
      · unfold proj at hoa ⊢
        rw [Finset.union_sdiff_distrib,hoa,Finset.sdiff_eq_empty_iff_subset.mpr hxd]
        simp
      · unfold trace
        rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hxd]
    have top : D ∈ K := by
      obtain ⟨A,hf,he⟩ := Finset.mem_image.mp hO
      have h := hjoin A (Finset.mem_filter.mpr ⟨hf,he⟩) D hdF (Finset.Subset.refl _)
      rwa [Finset.union_eq_right.mpr (show trace A ⊆ D from Finset.inter_subset_right)] at h
    have hem : ∅ ∈ K → 3 ≤ (crownTriplesV22 K).card := by
      intro he
      obtain ⟨A,ha,hat⟩ := Finset.mem_image.mp he
      apply hc.trans
      apply Finset.card_le_card
      intro X hx
      obtain ⟨hfx,hx3,hxd⟩ := ci X hx
      have h := hjoin A ha X hfx hxd
      rw [hat,Finset.empty_union] at h
      exact Finset.mem_filter.mpr ⟨h,hx3⟩
    have h := four_fc_fibre_v49 hd hu hs top hem
    unfold crownRankSum K at h
    rw [Finset.card_image_of_injOn hi, Finset.sum_image hi] at h
    change (∑ _A ∈ J, (2 : ℕ)) ≤ ∑ A ∈ J, (trace A).card
    rw [Finset.sum_const_nat (m := 2) (fun _ _ => rfl),Nat.mul_comm]
    exact h
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_fiberwise_of_maps_to hproj,Finset.sum_fiberwise_of_maps_to hproj,
      Finset.sum_const_nat (m := 2) (fun _ _ => rfl)] at hall
  have cap : (∑ A ∈ F, (trace A).card) ≤ 4 * R.k := by
    calc
      _ = ∑ A ∈ F, ∑ x ∈ D, (if x ∈ A then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro A _
        have he : D.filter (fun x => x ∈ A) = trace A := by
          ext x
          simp [trace, and_comm]
        rw [Finset.sum_boole,Nat.cast_id,he]
      _ = ∑ x ∈ D, freq F x := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_boole,Nat.cast_id]
        rfl
      _ ≤ ∑ _x ∈ D, R.k := Finset.sum_le_sum (fun x _ => root_cap R x)
      _ = 4 * R.k := by simp [hd]
  have size := R.size
  omega

#print axioms no_three_in_four_v49
end Frankl78
