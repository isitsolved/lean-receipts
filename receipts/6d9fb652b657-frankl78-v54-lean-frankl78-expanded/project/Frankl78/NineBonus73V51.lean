import Frankl78.NineJoin73V51
namespace Frankl78.Nine51
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem bonus {Y Z : Family α} {M : Finset α} {b : ℕ} (hm : M.card=9)
    (hy : 5≤Y.card) (hy' : Y.card≤7)
    (h0 : ∅∈Z) (htop : M∈Z) (hsub : ∀ B∈Z,B⊆M)
    (hr : ∀ B∈Z,B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y)
    (havoid : ∀ x∈M, ∃ B∈Z, x∉B ∧ 5≤B.card ∧ (37≤Z.card → 6≤B.card))
    (hb : b≤3) (hb' : 3≤b → 37≤Z.card) (hz : 30≤Z.card)
    (hz' : 4*Y.card+4*b+2≤Z.card)
    (hd : (∑ B∈Z,(B.card-5))≤10 ∨ 4*Y.card+4*b+3≤Z.card) :
    4*Y.card + 5 + b ≤ ∑ T∈Y,(T∩M).card := by
  by_cases h4 : ∀ T∈Y, 4≤(T∩M).card
  · by_cases h2 : b≤2
    · have h := extra hm (q:=5) (Or.inl rfl) hy htop (by
        intro x hx
        obtain ⟨B,hB,hxB,h5,_⟩ := havoid x hx
        exact ⟨B,hB,hxB,h5⟩) hsub hjoin h4
      omega
    have h := extra hm (q:=6) (Or.inr rfl) hy htop (by
      intro x hx
      obtain ⟨B,hB,hxB,_,h6⟩ := havoid x hx
      exact ⟨B,hB,hxB,h6 (hb' (by omega))⟩) hsub hjoin h4
    omega
  have hlo : ∀ T∈Y,3≤(T∩M).card := by
    intro T hT
    apply small_join_rank_bound_v50 h0 hsub hr (t:=6) (by omega)
    apply le_trans _ hy'
    apply Finset.card_le_card
    intro S hS
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hS
    exact hjoin T hT B hB
  push_neg at h4
  obtain ⟨T,hT,h3⟩ := h4
  have ht : (T∩M).card=3 := by have := hlo T hT;omega
  let P := fun S : Finset α => Z.filter (fun B=>B∪T=S)
  have hp : (∑ S∈Y,(P S).card)=Z.card :=
    (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
  have hu := hjoin T hT M htop
  have hlim : (P (M∪T)).card+3≤ ∑ B∈Z,(B.card-5) := by
    have h : ∀ B∈P (M∪T), 1+(if M=B then 3 else 0)≤B.card-5 := by
      intro B hB
      by_cases h : M=B
      · subst B; simp [hm]
      have he := congrArg (fun S=>S∩M) (Finset.mem_filter.mp hB).2
      dsimp only at he
      rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr
          (hsub B (Finset.mem_filter.mp hB).1),Finset.inter_eq_right.mpr Finset.subset_union_left] at he
      have hle := Finset.card_union_le B (T∩M)
      rw [he] at hle
      rw [if_neg h]
      omega
    have H := (Finset.sum_le_sum h).trans (Finset.sum_le_sum_of_subset
      (show P (M∪T) ⊆ Z from Finset.filter_subset _ _))
    have hin : M∈P (M∪T) := Finset.mem_filter.mpr ⟨htop,rfl⟩
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
      Finset.sum_ite_eq,if_pos hin] at H
    exact H
  let r : ℕ := if 4*Y.card+4*b+3≤Z.card then 16 else 17
  have hpay : ∀ S∈Y, (P S).card+12+(if M∪T=S then r else 0) ≤
      4*(S∩M).card+(if T=S then 2 else 0) := by
    intro S hS
    obtain ⟨h8',h⟩ := Eight51.count ht hsub hr (hlo S hS)
    by_cases he : M∪T=S
    · change (P S).card≤8 at h8'
      subst S
      rw [if_pos rfl,Finset.inter_eq_right.mpr Finset.subset_union_left]
      unfold r
      split <;> omega
    rw [if_neg he,add_zero]
    exact h
  have h := Finset.sum_le_sum hpay
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,
    if_pos hT,if_pos hu,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hp] at h
  unfold r at h
  split at h <;> omega

theorem zextra (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z ⊆ F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z)
    (h9 : M.card=9) (hl : 30≤Z.card) (hl' : Z.card≤42) :
    4*Z.card ≤ crownRankSum Z+2 ∧
    (11≤∑ B∈Z,(B.card-5) → 4*Z.card+1≤crownRankSum Z) := by
  have hr : ∀ A∈Z,A≠∅ → 3≤A.card := fun _ h=>root_nonempty_rank_three R (hz h)
  obtain ⟨hs,_,hi,_,_,_⟩ := high_counts_v51 h0 hr
  have ht := Rank50.tail_pair R hz hu hm (by omega)
  have hq := tail_quad_square_v51 hu hm h9
  have hD : 4≤∑ A∈Z,(A.card-5) := by
    have h := Finset.single_le_sum (f:=fun A : Finset α=>A.card-5) (fun _ _=>Nat.zero_le _) hm
    dsimp only at h
    omega
  have ha := integer_tangent_v49 (crownTriplesV22 Z).card 10
  have ha' := integer_tangent_v49 (crownTriplesV22 Z).card 8
  have hb := integer_tangent_v49 (Z.filter (fun A=>A.card=4)).card 14
  have hb' := integer_tangent_v49 (Z.filter (fun A=>A.card=4)).card 17
  have hb'' := integer_tangent_v49 (Z.filter (fun A=>A.card=4)).card 11
  omega

#print axioms bonus
#print axioms zextra
end Frankl78.Nine51
