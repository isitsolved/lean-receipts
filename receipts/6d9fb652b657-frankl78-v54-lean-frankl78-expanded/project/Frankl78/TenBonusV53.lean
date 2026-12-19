import Frankl78.Nine73V51
import Frankl78.TenCapV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3200000

theorem avoidance (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z⊆F) (hu : UC Z) (h0 : ∅∈Z) (_hm : ∀ B∈Z, B⊆M)
    (hl : 33≤Z.card) (hc : ∀ x∈M,freq Z x≤28) :
    ∀ x∈M, ∃ B∈Z, x∉B ∧ 5≤B.card := by
  intro x hx
  let K := Z.filter (fun A=>x∉A)
  have hk : K⊆Z := Finset.filter_subset _ _
  have hU : UC K := by
    intro A hA B hB
    exact Finset.mem_filter.mpr ⟨hu A (hk hA) B (hk hB),by
      simp [(Finset.mem_filter.mp hA).2,(Finset.mem_filter.mp hB).2]⟩
  obtain ⟨B,hB,_,hmax⟩ := exists_join_bound hU ∅ (Finset.mem_filter.mpr ⟨h0,by simp⟩) K (fun _ h=>h)
  have h : freq Z x + K.card=Z.card := Finset.card_filter_add_card_filter_not (s:=Z) (fun A=>x∈A)
  have hc' := hc x hx
  have hs : K⊆F := Finset.Subset.trans hk hz
  exact ⟨B,hk hB,(Finset.mem_filter.mp hB).2,Nine51.top5 R hs hmax (by omega)⟩

theorem extra {Y Z : Family α} {M : Finset α} {q : ℕ} (hm : 6≤M.card)
    (hq : q=5 ∨ q=6) (hy : 5≤Y.card) (htop : M∈Z)
    (havoid : ∀ x∈M, ∃ B∈Z, x∉B ∧ q≤B.card)
    (hsub : ∀ B∈Z,B⊆M) (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y)
    (h4 : ∀ T∈Y,4≤(T∩M).card) :
    4*Y.card + (M.card-4) + 2*(q-4) ≤ ∑ T∈Y,(T∩M).card := by
  by_cases ht : ∀ T∈Y, q≤(T∩M).card
  · obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<Y.card by omega)
    have hu := hjoin T hT M htop
    have he : ∀ S∈Y,q+(if M∪T=S then M.card-q else 0) ≤ (S∩M).card := by
      intro S hs
      by_cases h : M∪T=S
      · rw [if_pos h,←h,Finset.inter_eq_right.mpr Finset.subset_union_left];omega
      rw [if_neg h,add_zero]
      exact ht S hs
    have hh := Finset.sum_le_sum he
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_ite_eq,
      if_pos hu] at hh
    rcases hq with rfl|rfl <;> omega
  push_neg at ht
  obtain ⟨T,hT,hlt⟩ := ht
  have hu := hjoin T hT M htop
  obtain ⟨x,hx,hxt⟩ := Finset.not_subset.mp (show ¬M⊆T from fun h=>by
    rw [Finset.inter_eq_right.mpr h] at hlt;omega)
  obtain ⟨B,hB,hxb,hqB⟩ := havoid x hx
  obtain ⟨y,hy',hyt⟩ := Finset.not_subset.mp (show ¬B⊆T from fun h=>by
    have := Finset.card_le_card (Finset.subset_inter h (hsub B hB));omega)
  obtain ⟨C,hC,hyc,hqC⟩ := havoid y (hsub B hB hy')
  have hB' := hjoin T hT B hB
  have hC' := hjoin T hT C hC
  have h1 : M∪T≠B∪T := by
    intro h
    exact hxb ((Finset.mem_union.mp (h ▸ (Finset.mem_union_left T hx))).resolve_right hxt)
  have h2 : M∪T≠C∪T := by
    intro h
    exact hyc ((Finset.mem_union.mp (h ▸ (Finset.mem_union_left T (hsub B hB hy')))).resolve_right hyt)
  have h3 : B∪T≠C∪T := by
    intro h
    exact hyc ((Finset.mem_union.mp (h ▸ (Finset.mem_union_left T hy'))).resolve_right hyt)
  have he : ∀ S∈Y, 4+(if M∪T=S then M.card-4 else 0)+(if B∪T=S then q-4 else 0)+
      (if C∪T=S then q-4 else 0) ≤ (S∩M).card := by
    intro S hs
    by_cases h : M∪T=S
    · subst S
      rw [if_pos rfl,if_neg h1.symm,if_neg h2.symm,Finset.inter_eq_right.mpr Finset.subset_union_left]
      omega
    rw [if_neg h]
    by_cases h' : B∪T=S
    · subst S
      rw [if_pos rfl,if_neg h3.symm]
      have := Finset.card_le_card (Finset.subset_inter (Finset.subset_union_left : B⊆B∪T) (hsub B hB))
      omega
    rw [if_neg h']
    by_cases h'' : C∪T=S
    · subst S
      rw [if_pos rfl]
      have := Finset.card_le_card (Finset.subset_inter (Finset.subset_union_left : C⊆C∪T) (hsub C hC))
      omega
    rw [if_neg h'']
    have := h4 S hs
    omega
  have hh := Finset.sum_le_sum he
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_ite_eq,
    if_pos hu,if_pos hB',if_pos hC'] at hh
  omega

theorem bonus {Y Z : Family α} {M : Finset α} (hm : 6≤M.card)
    (hy : 5≤Y.card) (hy' : Y.card≤5)
    (h0 : ∅∈Z) (htop : M∈Z) (hsub : ∀ B∈Z,B⊆M)
    (hr : ∀ B∈Z,B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y)
    (havoid : ∀ x∈M, ∃ B∈Z, x∉B ∧ 5≤B.card)
    (hz : 33≤Z.card) :
    4*Y.card + M.card ≤ (∑ T∈Y,(T∩M).card)+2 := by
  by_cases h4 : ∀ T∈Y, 4≤(T∩M).card
  · have := extra hm (q:=5) (Or.inl rfl) hy htop havoid hsub hjoin h4
    omega
  have hlo : ∀ T∈Y,3≤(T∩M).card := by
    intro T hT
    apply small_join_rank_bound_v50 h0 hsub hr (t:=6) (by omega)
    apply le_trans _ (show Y.card≤6+1 by omega)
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
  let r := 4*M.card-20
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
  omega

end Frankl78.D10V53
