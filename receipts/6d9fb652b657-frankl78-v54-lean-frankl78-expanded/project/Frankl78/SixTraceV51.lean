import Frankl78.MainV50

/-! The join map on a trace fibre. In a fibre of at most seven rows,
an empty-trace family of size at least fifteen rules out varying ranks
zero and one. If rank two occurs, its joins force at least four other rows
of rank at least three. The top of rank six then covers all deficits. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 2000000

theorem join_rank_two_v51 {H Z : Family α} {V : Finset α}
    (h15 : 15 ≤ Z.card) (hsub : ∀ B∈Z, B ⊆ V)
    (hcap : H.card ≤ 7) {T : Finset α} (hj : ∀ B∈Z, B∪T ∈ H) :
    2 ≤ (T∩V).card := by
  have hc : Z.card ≤ (H ×ˢ (T∩V).powerset).card := by
    apply Finset.card_le_card_of_injOn (fun B => (B ∪ T,B ∩ T))
    · intro B hB
      exact Finset.mem_product.mpr ⟨hj B hB,Finset.mem_powerset.mpr
        (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,
          hsub B hB (Finset.mem_inter.mp hx).1⟩)⟩
    · intro B _ C _ h
      have he : B ∪ T = C ∪ T ∧ B ∩ T = C ∩ T := Prod.mk.inj h
      ext x
      have hu := congrArg (fun D : Finset α => x ∈ D) he.1
      have hi := congrArg (fun D : Finset α => x ∈ D) he.2
      simp only [Finset.mem_union,Finset.mem_inter] at hu hi
      tauto
  rw [Finset.card_product,Finset.card_powerset] at hc
  by_contra! h
  have h2 := Nat.pow_le_pow_right (by decide : 0<2) (show (T∩V).card≤1 by omega)
  have := hc.trans (Nat.mul_le_mul hcap h2)
  omega

theorem six_fibre_v51 {H Z : Family α} {V : Finset α}
    (hv : V.card=6) (h15 : 15≤Z.card) (h0 : ∅∈Z) (htop : V∈Z)
    (hsub : ∀ B∈Z,B⊆V) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hjoin : ∀ T∈H,∀ B∈Z,B∪T∈H) (hcap : H.card≤7) :
    (∑ _T∈H, (3 : ℕ)) ≤ ∑ T∈H,(T∩V).card := by
  by_cases h3 : ∀ T∈H,3≤(T∩V).card
  · exact Finset.sum_le_sum h3
  push_neg at h3
  obtain ⟨T,hT,h2⟩ := h3
  let K := H.filter (fun S => 3≤(S∩V).card)
  have h4 : 4≤K.card := by
    have him : Z.image (fun B => B∪T) ⊆ insert T K := by
      intro S hS
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hS
      by_cases he : B=∅
      · simp [he]
      have hss : B ⊆ (B∪T) ∩ V := Finset.subset_inter Finset.subset_union_left (hsub B hB)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hjoin T hT B hB,(hr B hB he).trans (Finset.card_le_card hss)⟩))
    have hcard := (Finset.card_le_card him).trans (Finset.card_insert_le _ _)
    by_contra! h
    exact (not_lt_of_ge (small_join_rank_bound_v50 h0 hsub hr (t:=3) (by omega)
      (T:=T) (by omega))) h2
  have hm : V∪T∈H := hjoin T hT V htop
  have hp : ∀ S∈H, 2 + (if 3≤(S∩V).card then 1 else 0 : ℕ) +
      (if V∪T=S then 3 else 0) ≤ (S∩V).card := by
    intro S hS
    by_cases he : V∪T=S
    · subst S
      rw [Finset.inter_eq_right.mpr Finset.subset_union_left,hv]
      simp
    have := join_rank_two_v51 h15 hsub hcap (hjoin S hS)
    rw [if_neg he]
    split <;> omega
  have hs := Finset.sum_le_sum hp
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hm,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id,Finset.sum_boole] at hs ⊢
  unfold K at h4
  omega

theorem six_balance_v51 {Y Z : Family α} {J V : Finset α}
    (hv : V.card=6) (h15 : 15≤Z.card) (h0 : ∅∈Z) (htop : V∈Z)
    (hsub : ∀ B∈Z, B⊆V) (hr : ∀ B∈Z, B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y, ∀ B∈Z, B∪T∈Y ∧ (B∪T)∩J=T∩J)
    (hcap : ∀ T∈Y,(Y.filter (fun D=>D∩J=T∩J)).card≤7) :
    3*Y.card ≤ ∑ T∈Y,(T∩V).card := by
  let proj := fun T : Finset α => T ∩ J
  let I := Y.image proj
  have hproj : ∀ T∈Y, proj T ∈ I := fun _ h => Finset.mem_image_of_mem proj h
  have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), (3 : ℕ)) ≤
      ∑ T∈Y.filter (fun D=>proj D=S),(T∩V).card := by
    intro S hS
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
    apply six_fibre_v51 hv h15 h0 htop hsub hr _ (hcap X hX)
    intro T ht B hb
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmem,heq⟩ := hjoin T hy B hb
    exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_fiberwise_of_maps_to hproj,Finset.sum_fiberwise_of_maps_to hproj,
      Finset.sum_const_nat (m := 3) (fun _ _=>rfl)] at hall
  omega

#print axioms six_balance_v51
end Frankl78
