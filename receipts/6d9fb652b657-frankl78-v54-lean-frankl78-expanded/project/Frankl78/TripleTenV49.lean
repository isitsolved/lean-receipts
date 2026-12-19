import Frankl78.TripleUnionV49

/-! Inside five points count omissions twice. For c triples and omission
counts d(x), the number of full-union ordered pairs is at most
c²+c−∑d(x)² ≤ c²−5c+10 ≤ 10. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

private theorem square_cut_v49 (d : ℕ) : 3*d ≤ d*d + 2 := by
  by_cases h : 3 ≤ d
  · exact (Nat.mul_le_mul_right d h).trans (Nat.le_add_right _ _)
  interval_cases d <;> decide

theorem triple_five_union_v49
    (hfc : ∀ D : Finset α, D.card=4 → ((crownTriplesV22 F).filter (fun A => A ⊆ D)).card ≤ 2)
    (R : Finset α) (hr : R.card = 5) :
    (crownTripleBlockV22 F R).card ≤ 10 := by
  let C := (crownTriplesV22 F).filter (fun T => T ⊆ R)
  let P := C ×ˢ C
  let d := fun x => (C.filter (fun A => x ∉ A)).card
  have mC : ∀ A ∈ C, A ⊆ R ∧ A.card = 3 := by
    intro A ha
    obtain ⟨ht,hs⟩ := Finset.mem_filter.mp ha
    exact ⟨hs,(Finset.mem_filter.mp ht).2⟩
  have h5 : C.card ≤ 5 := by
    have h : C.card * (R.card-3) ≤ R.card.choose 4 * 2 := triple_four_incidence_v49 hfc R
    rw [hr] at h
    change C.card * 2 ≤ 10 at h
    omega
  have hsum : (∑ x∈R, d x) = C.card * 2 := by
    unfold d
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_const_nat
    intro A ha
    rw [Finset.sum_boole, Nat.cast_id]
    have H : R.filter (fun x => x ∉ A) = R \ A := by ext x; simp
    rw [H]
    have h := Finset.card_sdiff_add_card_eq_card (mC A ha).1
    rw [(mC A ha).2,hr] at h
    omega
  have hsq : (∑ x∈R, d x * d x) = ∑ p∈P, (R \ (p.1 ∪ p.2)).card := by
    calc
      _ = ∑ x∈R, ∑ p∈P, (if x ∉ p.1 ∧ x ∉ p.2 then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_boole,Nat.cast_id]
        unfold P d
        rw [Finset.filter_product (fun A => x ∉ A) (fun B => x ∉ B), Finset.card_product]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_boole,Nat.cast_id]
        congr 1
        ext x
        simp [not_or]
  have hcap : ∀ p ∈ P,
      (R \ (p.1 ∪ p.2)).card + (if p.1 ∪ p.2 = R then 1 else 0 : ℕ) ≤
        1 + (if p.1 = p.2 then 1 else 0 : ℕ) := by
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    obtain ⟨hs,ha3⟩ := mC _ ha
    obtain ⟨ht,hb3⟩ := mC _ hb
    have he := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hs ht)
    by_cases hu : p.1 ∪ p.2 = R
    · simp [hu]
    rw [if_neg hu]
    by_cases h : p.1 = p.2
    · simp only [h,Finset.union_idempotent] at he ⊢
      simp only [if_true]
      omega
    rw [if_neg h]
    have hlo : 4 ≤ (p.1 ∪ p.2).card := by
      by_contra hn
      have h1 : p.1 = p.1 ∪ p.2 := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have h2 : p.2 = p.1 ∪ p.2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact h (h1.trans h2.symm)
    omega
  have heq : (∑ p∈P, (if p.1 = p.2 then 1 else 0 : ℕ)) = C.card := by
    unfold P
    rw [Finset.sum_product]
    simp
  have hbound := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←hsq,heq,
      Finset.sum_boole,Nat.cast_id,Finset.sum_const_nat (m:=1) (fun _ _ => rfl),
      mul_one,show P.card = C.card*C.card from Finset.card_product _ _] at hbound
  have hsub : crownTripleBlockV22 F R ⊆ P.filter (fun p => p.1 ∪ p.2 = R) := by
    intro p hp
    obtain ⟨ho,hu⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ho).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨ha,by rw [←hu]; exact Finset.subset_union_left⟩,
        Finset.mem_filter.mpr ⟨hb,by rw [←hu]; exact Finset.subset_union_right⟩⟩,hu⟩
  have hmin := Finset.sum_le_sum (s:=R) (fun x _ => square_cut_v49 (d x))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,hsum,
      Finset.sum_const_nat (m:=2) (fun _ _ => rfl),hr] at hmin
  have := Nat.mul_le_mul_right C.card h5
  exact (Finset.card_le_card hsub).trans (by omega)

#print axioms triple_five_union_v49

theorem triple_union_bound_ten_v49
    (hfc : ∀ D : Finset α, D.card=4 → ((crownTriplesV22 F).filter (fun A => A ⊆ D)).card ≤ 2)
    (R : Finset α) :
    (crownTripleBlockV22 F R).card ≤ (if R.card=4 then 2 else if 5≤R.card then 10 else 0) := by
  by_cases h4 : R.card ≤ 4
  · have := triple_union_bound_v49 hfc R
    split_ifs at * <;> omega
  rw [if_neg (show R.card ≠ 4 by omega),if_pos (show 5 ≤ R.card by omega)]
  by_cases h5 : R.card = 5
  · exact triple_five_union_v49 hfc R h5
  let C := (crownTriplesV22 F).filter (fun T => T ⊆ R)
  let S := crownTripleBlockV22 F R
  have hrow (p : Finset α × Finset α) (hp : p∈S) :
      p.1 ∈ C ∧ R.card = 6 ∧ p.2 = R \ p.1 := by
    obtain ⟨ho,hu⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ho).1
    have ha3 := (Finset.mem_filter.mp ha).2
    have hb3 := (Finset.mem_filter.mp hb).2
    have hs : p.1 ⊆ R := by rw [←hu]; exact Finset.subset_union_left
    have hc := Finset.card_union_add_card_inter p.1 p.2
    rw [hu] at hc
    have hd := Finset.card_sdiff_add_card_eq_card hs
    refine ⟨Finset.mem_filter.mpr ⟨ha,hs⟩,by omega,?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    intro x hx
    obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hx
    rw [←hu] at hr
    exact (Finset.mem_union.mp hr).resolve_left hn
  have hinj : Set.InjOn Prod.fst (↑S : Set (Finset α × Finset α)) := by
    intro p hp q hq he
    change p.1 = q.1 at he
    apply Prod.ext he
    rw [(hrow p hp).2.2,(hrow q hq).2.2,he]
  change S.card ≤ 10
  by_cases h : S.Nonempty
  · obtain ⟨p,hp⟩ := h
    have hi : C.card * (R.card-3) ≤ R.card.choose 4 * 2 := triple_four_incidence_v49 hfc R
    rw [(hrow p hp).2.1] at hi
    change C.card * 3 ≤ 30 at hi
    have hc : S.card ≤ C.card := Finset.card_le_card_of_injOn Prod.fst
      (fun p hp => (hrow p hp).1) hinj
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
  decide

#print axioms triple_union_bound_ten_v49
end Frankl78
