import Frankl78.NineCap73V51
import Frankl78.ImprovedFibreV51
namespace Frankl78.Nine51
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

theorem top5 (R : Root F) {T : Family α} (hsub : T ⊆ F)
    {M : Finset α} (hmax : ∀ A ∈ T, A ⊆ M) (hB : 5 ≤ T.card) : 5 ≤ M.card := by
  by_contra! hn
  have ht := tiny_triples_v50 R M (by omega)
  have h : T ⊆ insert ∅ (insert M ((crownTriplesV22 F).filter (fun A=>A⊆M))) := by
    intro A ha
    by_cases h0 : A=∅
    · exact Finset.mem_insert.mpr (Or.inl h0)
    have h3 := root_nonempty_rank_three R (hsub ha) h0
    by_cases h4 : M.card≤A.card
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inl (Finset.eq_of_subset_of_card_le (hmax A ha) h4))))
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub ha,by omega⟩,hmax A ha⟩))))
  have := (Finset.card_le_card h).trans (Finset.card_insert_le _ _)
  have := Finset.card_insert_le M ((crownTriplesV22 F).filter (fun A=>A⊆M))
  omega

theorem top6 (R : Root F) {T : Family α} (hsub : T ⊆ F)
    {M : Finset α} (hmax : ∀ A ∈ T, A ⊆ M) (hB : 13 ≤ T.card) : 6 ≤ M.card := by
  have h5 := top5 R hsub hmax (by omega)
  have hr : ∀ A ∈ T, A≠∅ → 3≤A.card := fun _ ha=>root_nonempty_rank_three R (hsub ha)
  by_contra! hn
  have h5 : M.card=5 := by omega
  have hc : (crownTriplesV22 T).filter (fun A => A ⊆ M) = crownTriplesV22 T :=
    Finset.filter_true_of_mem (fun A hA => hmax A (Finset.mem_filter.mp hA).1)
  have ht := triple_four_incidence_v49 (Rank50.inherited_four R hsub) M
  rw [hc,h5] at ht
  change (crownTriplesV22 T).card * 2 ≤ 10 at ht
  have hs : T ⊆ insert ∅ (crownTriplesV22 T ∪ M.powersetCard 4 ∪ M.powersetCard 5) := by
    intro A hA
    by_cases emp : A=∅
    · simp [emp]
    refine Finset.mem_insert.mpr (Or.inr ?_)
    have hm := hmax A hA
    have hcard := Finset.card_le_card hm
    have h3 := hr A hA emp
    have hp : A.card=3 ∨ A.card=4 ∨ A.card=5 := by omega
    rcases hp with h|h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA,h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hm,h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hm,h⟩)
  have hl := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  have hu := Finset.card_union_le (crownTriplesV22 T ∪ M.powersetCard 4) (M.powersetCard 5)
  have hv := Finset.card_union_le (crownTriplesV22 T) (M.powersetCard 4)
  rw [Finset.card_powersetCard,h5] at hu hv
  norm_num only [Nat.choose] at hu hv
  omega

theorem avoidance (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z⊆F) (hu : UC Z) (h0 : ∅∈Z) (_hm : ∀ B∈Z, B⊆M)
    (hl : 30≤Z.card) (hc : ∀ x∈M,freq Z x≤24) :
    ∀ x∈M, ∃ B∈Z, x∉B ∧ 5≤B.card ∧ (37≤Z.card → 6≤B.card) := by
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
  exact ⟨B,hk hB,(Finset.mem_filter.mp hB).2,top5 R hs hmax (by omega),
    fun _=>top6 R hs hmax (by omega)⟩

theorem extra {Y Z : Family α} {M : Finset α} {q : ℕ} (hm : M.card=9)
    (hq : q=5 ∨ q=6) (hy : 5≤Y.card) (htop : M∈Z)
    (havoid : ∀ x∈M, ∃ B∈Z, x∉B ∧ q≤B.card)
    (hsub : ∀ B∈Z,B⊆M) (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y)
    (h4 : ∀ T∈Y,4≤(T∩M).card) :
    4*Y.card + 5 + 2*(q-4) ≤ ∑ T∈Y,(T∩M).card := by
  by_cases ht : ∀ T∈Y, q≤(T∩M).card
  · obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<Y.card by omega)
    have hu := hjoin T hT M htop
    have he : ∀ S∈Y,q+(if M∪T=S then 9-q else 0) ≤ (S∩M).card := by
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
  have he : ∀ S∈Y, 4+(if M∪T=S then 5 else 0)+(if B∪T=S then q-4 else 0)+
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

#print axioms extra
end Frankl78.Nine51
