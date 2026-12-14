import Frankl78.MainV50

/-! In a fibre H absorbing Z, a row of varying rank two forces at
least (|Z|−1)/4 rows of rank three or more. A top row supplies an
additional bonus. We use these bounds in three different ranges. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 2000000

theorem double_join_rank_v51 {Z : Family α} {T V : Finset α}
    (h0 : ∅ ∈ Z) (hsub : ∀ B ∈ Z, B ⊆ V)
    (hr : ∀ B ∈ Z, B≠∅ → 3≤B.card) {t : ℕ} (hs : 2*t+2 ≤ Z.card)
    (hcap : (Z.image (fun B => B ∪ T)).card ≤ t+1) :
    2 ≤ (T ∩ V).card := by
  by_contra! h2
  let H := Z.image (fun B => B ∪ T)
  let X := T ∩ V
  have hT : T ∈ H := Finset.mem_image.mpr ⟨∅,h0,by simp⟩
  have ha : (Z.erase ∅).card ≤ ((H.erase T) ×ˢ X.powerset).card := by
    apply Finset.card_le_card_of_injOn (fun B => (B ∪ T, B ∩ T))
    · intro B hB
      obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hB
      have hbt : B ∪ T ≠ T := by
        intro he
        have hu : B ⊆ T := he ▸ (Finset.subset_union_left : B ⊆ B ∪ T)
        have hc := Finset.card_le_card (Finset.subset_inter hu (hsub B hb))
        have := hr B hb hne
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hbt,Finset.mem_image.mpr ⟨B,hb,rfl⟩⟩,
        Finset.mem_powerset.mpr (fun x hx => Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hx).2,hsub B hb (Finset.mem_inter.mp hx).1⟩)⟩
    · intro B _ C _ h
      have he : B ∪ T = C ∪ T ∧ B ∩ T = C ∩ T := Prod.mk.inj h
      ext x
      have hu := congrArg (fun D : Finset α => x ∈ D) he.1
      have hi := congrArg (fun D : Finset α => x ∈ D) he.2
      simp only [Finset.mem_union,Finset.mem_inter] at hu hi
      tauto
  rw [Finset.card_product,Finset.card_powerset] at ha
  have hc := Finset.card_erase_add_one h0
  have hd := Finset.card_erase_add_one hT
  change H.card ≤ t+1 at hcap
  have hb := Nat.mul_le_mul (show (H.erase T).card ≤ t by omega)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show X.card ≤ 1 by unfold X; omega))
  omega

theorem weighted_trace_fibre_v51 {H Z : Family α} {V : Finset α}
    (hv : 6≤V.card) {w : ℕ} (h0 : ∅∈Z) (htop : V∈Z)
    (hsub : ∀ B∈Z,B⊆V) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hjoin : ∀ T∈H,∀ B∈Z,B∪T∈H) (hcap : H.card≤9)
    (hz : 2*H.card≤Z.card)
    (hw : (w=25 ∧ H.card≤8 ∧ 15≤Z.card) ∨
      (4*H.card≤Z.card+10 ∧ (w=28 ∨ w=29 ∧ 7≤V.card))) :
    (∑ _T∈H, w) ≤ 9 * ∑ T∈H,(T∩V).card := by
  by_cases h3 : ∀ T∈H,3≤(T∩V).card
  · by_cases hn : H.Nonempty
    · obtain ⟨T,hT⟩ := hn
      have hu := hjoin T hT V htop
      have hh : ∀ S∈H, 3+(if V∪T=S then V.card-3 else 0) ≤ (S∩V).card := by
        intro S hs
        by_cases he : V∪T=S
        · rw [if_pos he,←he,Finset.inter_eq_right.mpr Finset.subset_union_left];omega
        rw [if_neg he,add_zero]
        exact h3 S hs
      have h := Finset.sum_le_sum hh
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
        Finset.sum_ite_eq,if_pos hu] at h
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      rcases hw with ⟨rfl,_⟩|⟨_,rfl|⟨rfl,_⟩⟩ <;> omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  push_neg at h3
  obtain ⟨T,hT,h2⟩ := h3
  let K := H.filter (fun S => 3≤(S∩V).card)
  have h4 : Z.card≤4*K.card+1 := by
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
    exact (not_lt_of_ge (small_join_rank_bound_v50 h0 hsub hr (t:=K.card) (by omega)
      (T:=T) (by omega))) h2
  have hm : V∪T∈H := hjoin T hT V htop
  have hp : ∀ S∈H, 2 + (if 3≤(S∩V).card then 1 else 0 : ℕ) +
      (if V∪T=S then V.card-3 else 0) ≤ (S∩V).card := by
    intro S hS
    by_cases he : V∪T=S
    · subst S
      rw [Finset.inter_eq_right.mpr Finset.subset_union_left,if_pos (show 3≤V.card by omega),if_pos rfl]
      omega
    have hpos := Finset.card_pos.mpr (show H.Nonempty from ⟨S,hS⟩)
    have hci : (Z.image (fun B=>B∪S)).card ≤ H.card := by
      apply Finset.card_le_card
      intro L hL
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hL
      exact hjoin S hS B hB
    have := double_join_rank_v51 h0 hsub hr (T:=S) (t:=H.card-1) (by omega) (by omega)
    rw [if_neg he]
    split <;> omega
  have hs := Finset.sum_le_sum hp
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hm,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id,Finset.sum_boole] at hs ⊢
  unfold K at h4
  rcases hw with ⟨rfl,_,_⟩|⟨_,rfl|⟨rfl,_⟩⟩ <;> omega

theorem weighted_balance_v51 {Y Z : Family α} {J V : Finset α}
    (hv : 6≤V.card) {w : ℕ} (h0 : ∅∈Z) (htop : V∈Z)
    (hsub : ∀ B∈Z, B⊆V) (hr : ∀ B∈Z, B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y, ∀ B∈Z, B∪T∈Y ∧ (B∪T)∩J=T∩J)
    (hcap : ∀ T∈Y,let H := Y.filter (fun D=>D∩J=T∩J)
      H.card≤9 ∧ 2*H.card≤Z.card ∧
      ((w=25 ∧ H.card≤8 ∧ 15≤Z.card) ∨
      (4*H.card≤Z.card+10 ∧ (w=28 ∨ w=29 ∧ 7≤V.card)))) :
    w*Y.card ≤ 9*∑ T∈Y,(T∩V).card := by
  let proj := fun T : Finset α => T ∩ J
  let I := Y.image proj
  have hproj : ∀ T∈Y, proj T ∈ I := fun _ h => Finset.mem_image_of_mem proj h
  have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), w) ≤
      9*∑ T∈Y.filter (fun D=>proj D=S),(T∩V).card := by
    intro S hS
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hc,hz,hw⟩ := hcap X hX
    apply weighted_trace_fibre_v51 hv h0 htop hsub hr _ hc hz hw
    intro T ht B hb
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmem,heq⟩ := hjoin T hy B hb
    exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_fiberwise_of_maps_to hproj,←Finset.mul_sum,Finset.sum_fiberwise_of_maps_to hproj,
      Finset.sum_const_nat (m := w) (fun _ _=>rfl)] at hall
  rw [Nat.mul_comm] at hall
  exact hall

#print axioms weighted_balance_v51
end Frankl78
