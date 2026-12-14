import Frankl78.NinePreimageV54
import Frankl78.NineZ77V54
import Frankl78.NineAvoidV54
namespace Frankl78.Nine51
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

def Paid77 (m y z n : ℕ) : Prop :=
  1≤y ∧ 4*y+m≤n+4 ∧ ((4*y+m+min 2 (y-1)≤n+4 ∧
     (5≤y → 4*y+m≤n+1 ∧ (39≤z → 4*y+m+2≤n))) ∨
     (21*y+2*z+7*m≤7*n+41 ∧ z+6≤8*y))

theorem pay77 (R : Root F) {Y Z : Family α} {M : Finset α}
    (hZF : Z⊆F) (hm : 6≤M.card)
    (hy : Y.Nonempty) (hy' : Y.card≤9)
    (h0 : ∅∈Z) (htop : M∈Z) (hsub : ∀ B∈Z,B⊆M)
    (hr : ∀ B∈Z,B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y)
    (havoid : ∀ x∈M, ∃ B∈Z, x∉B ∧ 5≤B.card ∧ (39≤Z.card → 6≤B.card))
    (hz : 28≤Z.card) (hz' : 4*Y.card≤Z.card) :
    Paid77 M.card Y.card Z.card (∑ T∈Y,(T∩M).card) := by
  have hpos:=Finset.card_pos.mpr hy
  have ha : Absorbs Z Y := fun B hB T hT=>hjoin T hT B hB
  by_cases h4 : ∀ T∈Y, 4≤(T∩M).card
  · have h:=heavy_avoid_v54 htop hsub ha hy (q:=5) (by
      intro x hx
      obtain ⟨B,hB,hx,h,_⟩:=havoid x hx
      exact ⟨B,hB,hx,h⟩) h4 (Or.inl rfl) hm
    refine ⟨hpos,by split at h <;> omega,Or.inl ⟨by split at h <;> omega,?_⟩⟩
    intro hy5
    refine ⟨by split at h <;> omega,?_⟩
    intro h39
    have h':=heavy_avoid_v54 htop hsub ha hy (q:=6) (by
      intro x hx
      obtain ⟨B,hB,hx,_,h⟩:=havoid x hx
      exact ⟨B,hB,hx,h h39⟩) h4 (Or.inr rfl) hm
    split at h' <;> omega
  have hlo : ∀ T∈Y,3≤(T∩M).card := by
    intro T hT
    apply small_join_rank_bound_v50 h0 hsub hr (t:=Y.card-1) (by omega)
    apply le_trans _ (show Y.card≤Y.card-1+1 by omega)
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
  have h0' : ∀ S∈Y, (P S).card+(if T=S then 6 else 0)≤8 := by
    intro S hS
    obtain ⟨h8,h⟩ := Eight51.count ht hsub hr (hlo S hS)
    change (P S).card≤8 at h8
    change (P S).card+12≤_ at h
    by_cases he : T=S
    · subst S
      rw [if_pos rfl] at h ⊢
      omega
    rw [if_neg he];omega
  have h8 := Finset.sum_le_sum h0'
  rw [Finset.sum_add_distrib,hp,Finset.sum_ite_eq,if_pos hT,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h8
  have hpay : ∀ S∈Y, 2*(P S).card+21+(if M∪T=S then 7*M.card-37 else 0) ≤
      7*(S∩M).card+(if T=S then 4 else 0) := by
    intro S hS
    by_cases he : M∪T=S
    · have h8' := (Eight51.count ht hsub hr (hlo S hS)).1
      change (P S).card≤8 at h8'
      subst S
      rw [if_pos rfl,Finset.inter_eq_right.mpr Finset.subset_union_left]
      omega
    rw [if_neg he,add_zero]
    exact Eight51.count77 R hZF ht hsub hr (hlo S hS)
  have h := Finset.sum_le_sum hpay
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,
    if_pos hT,if_pos hu,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hp] at h
  refine ⟨hpos,by omega,Or.inr ⟨by omega,by omega⟩⟩
#print axioms pay77
end Frankl78.Nine51
