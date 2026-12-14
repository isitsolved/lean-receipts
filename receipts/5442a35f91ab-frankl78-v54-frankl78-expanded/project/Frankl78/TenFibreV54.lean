import Frankl78.HeavyAvoidV54
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

theorem ten_fibre_v54 (R : Root F) {M : Finset α} {W Z : Family α}
    (hz : Z⊆F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z)
    (hmax : ∀ B∈Z,B⊆M) (h6 : 6≤M.card) (h34 : 34≤Z.card)
    (hfreq : ∀ x∈M,freq Z x≤26) (hw : W.Nonempty) (hw6 : W.card≤7)
    (ha : Absorbs Z W) :
    let N:=∑ T∈W,(T∩M).card
    (4*W.card+M.card+min 2 (W.card-1) ≤ N+4 ∨
     12*W.card+Z.card+4*M.card≤4*N+22) ∧
    (W.card=5 → Z.card=39 → 4*W.card+M.card+6≤N+4) := by
  intro N
  have hr : ∀ B∈Z,B≠∅ → 3≤B.card := fun _ hb=>root_nonempty_rank_three R (hz hb)
  have hjoin : ∀ T∈W,∀ B∈Z,B∪T∈W := fun T ht B hb=>ha B hb T ht
  by_cases h4 : ∀ T∈W, 4≤(T∩M).card
  · have hav : ∀ x∈M,∃ B∈Z,x∉B ∧ 5≤B.card ∧ (Z.card=39 → 6≤B.card) := by
      intro x hx
      let K := Z.filter (fun A=>x∉A)
      have hk : K⊆Z := Finset.filter_subset _ _
      have hU : UC K := by
        intro A hA B hB
        exact Finset.mem_filter.mpr ⟨hu A (hk hA) B (hk hB),by
          simp [(Finset.mem_filter.mp hA).2,(Finset.mem_filter.mp hB).2]⟩
      obtain ⟨B,hB,_,hmax⟩ := exists_join_bound hU ∅ (Finset.mem_filter.mpr ⟨h0,by simp⟩) K (fun _ h=>h)
      have h : freq Z x + K.card=Z.card := Finset.card_filter_add_card_filter_not (s:=Z) (fun A=>x∈A)
      have hc' := hfreq x hx
      have hs : K⊆F := Finset.Subset.trans hk hz
      exact ⟨B,hk hB,(Finset.mem_filter.mp hB).2,Nine51.top5 R hs hmax (by omega),fun _=>Nine51.top6 R hs hmax (by omega)⟩
    constructor
    · left
      have h:=heavy_avoid_v54 hm hmax ha hw (q:=5) (by
        intro x hx
        obtain ⟨B,hB,hx,h,_⟩:=hav x hx
        exact ⟨B,hB,hx,h⟩) h4 (Or.inl rfl) h6
      unfold N
      split at h <;> omega
    intro he hz39
    have h:=heavy_avoid_v54 hm hmax ha hw (q:=6) (by
      intro x hx
      obtain ⟨B,hB,hx,_,h⟩:=hav x hx
      exact ⟨B,hB,hx,h hz39⟩) h4 (Or.inr rfl) h6
    unfold N
    split at h <;> omega
  have hlo : ∀ T∈W,3≤(T∩M).card := by
    intro T hT
    apply small_join_rank_bound_v50 h0 hmax hr (t:=W.card-1) (by omega)
    apply le_trans _ (show W.card≤W.card-1+1 by omega)
    apply Finset.card_le_card
    intro S hS
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hS
    exact hjoin T hT B hB
  push_neg at h4
  obtain ⟨T,hT,h3⟩ := h4
  have ht : (T∩M).card=3 := by have := hlo T hT;omega
  let P := fun S : Finset α => Z.filter (fun B=>B∪T=S)
  have hp : (∑ S∈W,(P S).card)=Z.card :=
    (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
  have hu := hjoin T hT M hm
  have hpay : ∀ S∈W, (P S).card+12+(if M∪T=S then 4*(M.card-5) else 0) ≤
      4*(S∩M).card+(if T=S then 2 else 0) := by
    intro S hS
    obtain ⟨h8',h⟩ := Eight51.count ht hmax hr (hlo S hS)
    by_cases he : M∪T=S
    · change (P S).card≤8 at h8'
      subst S
      rw [if_pos rfl,Finset.inter_eq_right.mpr Finset.subset_union_left]
      omega
    rw [if_neg he,add_zero]
    exact h
  have h := Finset.sum_le_sum hpay
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,
    if_pos hT,if_pos hu,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hp] at h
  refine ⟨Or.inr (by unfold N;omega),?_⟩
  intro hw5 hz39
  have hb : ∀ S∈W,(P S).card + (if T=S then 6 else 0) ≤ 8 := by
    intro S hS
    obtain ⟨h1,h2⟩ := Eight51.count ht hmax hr (hlo S hS)
    change (P S).card≤8 at h1
    change (P S).card+12≤4*(S∩M).card+(if T=S then 2 else 0) at h2
    by_cases he : T=S
    · subst S;rw [if_pos rfl] at h2 ⊢;omega
    rw [if_neg he];omega
  have hu' := Finset.sum_le_sum hb
  rw [Finset.sum_add_distrib,hp,Finset.sum_ite_eq,if_pos hT,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hu'
  omega

#print axioms ten_fibre_v54
end Frankl78
