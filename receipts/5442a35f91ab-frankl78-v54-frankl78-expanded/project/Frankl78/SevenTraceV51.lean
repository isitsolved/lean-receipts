import Frankl78.MainV50

/-! In a nonempty fibre of at most eight rows, 22 empty traces force
at least six higher-rank joins if a row of rank two is present. The
top of rank at least six then pays both deficits and leaves one unit. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 2000000

theorem seven_join_rank_v51 {H Z : Family α} {V : Finset α}
    (h22 : 22 ≤ Z.card) (hsub : ∀ B∈Z, B ⊆ V)
    (hcap : H.card ≤ 8) {T : Finset α} (hj : ∀ B∈Z, B∪T ∈ H) :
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

theorem seven_fibre_v51 {H Z : Family α} {V : Finset α}
    (hv : 6≤V.card) (h22 : 22≤Z.card) (h0 : ∅∈Z) (htop : V∈Z)
    (hsub : ∀ B∈Z,B⊆V) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hjoin : ∀ T∈H,∀ B∈Z,B∪T∈H) (hcap : H.card≤8) :
    (∑ _T∈H, (25 : ℕ)) ≤ 8 * ∑ T∈H,(T∩V).card := by
  by_cases h3 : ∀ T∈H,3≤(T∩V).card
  · by_cases hn : H.Nonempty
    · obtain ⟨T,hT⟩ := hn
      have hu := hjoin T hT V htop
      have hh : ∀ S∈H, 3+(if V∪T=S then 3 else 0) ≤ (S∩V).card := by
        intro S hs
        by_cases he : V∪T=S
        · rw [if_pos he,←he,Finset.inter_eq_right.mpr Finset.subset_union_left];omega
        rw [if_neg he,add_zero]
        exact h3 S hs
      have h := Finset.sum_le_sum hh
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
        Finset.sum_ite_eq,if_pos hu] at h
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  push_neg at h3
  obtain ⟨T,hT,h2⟩ := h3
  let K := H.filter (fun S => 3≤(S∩V).card)
  have h4 : 6≤K.card := by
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
    exact (not_lt_of_ge (small_join_rank_bound_v50 h0 hsub hr (t:=5) (by omega)
      (T:=T) (by omega))) h2
  have hm : V∪T∈H := hjoin T hT V htop
  have hp : ∀ S∈H, 2 + (if 3≤(S∩V).card then 1 else 0 : ℕ) +
      (if V∪T=S then 3 else 0) ≤ (S∩V).card := by
    intro S hS
    by_cases he : V∪T=S
    · subst S
      rw [Finset.inter_eq_right.mpr Finset.subset_union_left,if_pos (show 3≤V.card by omega),if_pos rfl]
      omega
    have := seven_join_rank_v51 h22 hsub hcap (hjoin S hS)
    rw [if_neg he]
    split <;> omega
  have hs := Finset.sum_le_sum hp
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hm,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id,Finset.sum_boole] at hs ⊢
  unfold K at h4
  omega

theorem seven_balance_v51 {Y Z : Family α} {J V : Finset α}
    (hv : 6≤V.card) (h22 : 22≤Z.card) (h0 : ∅∈Z) (htop : V∈Z)
    (hsub : ∀ B∈Z, B⊆V) (hr : ∀ B∈Z, B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y, ∀ B∈Z, B∪T∈Y ∧ (B∪T)∩J=T∩J)
    (hcap : ∀ T∈Y,(Y.filter (fun D=>D∩J=T∩J)).card≤8) :
    25*Y.card ≤ 8*∑ T∈Y,(T∩V).card := by
  let proj := fun T : Finset α => T ∩ J
  let I := Y.image proj
  have hproj : ∀ T∈Y, proj T ∈ I := fun _ h => Finset.mem_image_of_mem proj h
  have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), (25 : ℕ)) ≤
      8*∑ T∈Y.filter (fun D=>proj D=S),(T∩V).card := by
    intro S hS
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
    apply seven_fibre_v51 hv h22 h0 htop hsub hr _ (hcap X hX)
    intro T ht B hb
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmem,heq⟩ := hjoin T hy B hb
    exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_fiberwise_of_maps_to hproj,←Finset.mul_sum,Finset.sum_fiberwise_of_maps_to hproj,
      Finset.sum_const_nat (m := 25) (fun _ _=>rfl)] at hall
  omega

#print axioms seven_balance_v51
end Frankl78
