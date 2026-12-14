import Frankl78.ImprovedFibreV51
namespace Frankl78.Wide54
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3000000

def Case (w b m z h : ℕ) : Prop :=
  (5≤m ∧ 8≤z ∧ h≤9 ∧ w=200 ∧ b=300) ∨
  (6≤m ∧ 8≤z ∧ h≤9 ∧ w=200 ∧ b=400) ∨
  (6≤m ∧ 14≤z ∧ h≤13 ∧ w=240 ∧ b=360) ∨
  (6≤m ∧ 15≤z ∧ h≤13 ∧ w=260 ∧ b=200) ∨
  (6≤m ∧ 18≤z ∧ h≤13 ∧ w=290 ∧ b=0) ∨
  (6≤m ∧ 16≤z ∧ h≤12 ∧ w=260 ∧ b=340) ∨
  (6≤m ∧ (18≤z ∧ h≤12 ∨ 28≤z ∧ h≤14) ∧ w=300 ∧ b=0) ∨
  (7≤m ∧ 14≤z ∧ h≤12 ∧ w=250 ∧ b=400) ∨
  (7≤m ∧ 16≤z ∧ h≤12 ∧ w=263 ∧ b=437) ∨
  (7≤m ∧ 18≤z ∧ h≤11 ∧ w=290 ∧ b=390) ∨
  (7≤m ∧ 28≤z ∧ h≤14 ∧ w=325 ∧ b=0) ∨
  (7≤m ∧ 22≤z ∧ h≤12 ∧ w=300 ∧ b=400) ∨
  (7≤m ∧ 20≤z ∧ h≤10 ∧ w=350 ∧ b=0)

theorem fibre {H Z : Family α} {M : Finset α} {w b : ℕ}
    (hm : 5≤M.card) (h0 : ∅∈Z) (htop : M∈Z)
    (hsub : ∀ B∈Z,B⊆M) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hjoin : ∀ T∈H,∀ B∈Z,B∪T∈H)
    (hw : Case w b M.card Z.card H.card) :
    H.Nonempty →
    (∑ _T∈H, w) + b ≤ 100 * ∑ T∈H,(T∩M).card := by
  intro hn
  have hpos := Finset.card_pos.mpr hn
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  unfold Case at hw
  by_cases h1 : ∀ T∈H,1≤(T∩M).card
  case neg =>
    push_neg at h1
    obtain ⟨T,hT,hlt⟩ := h1
    have he := Finset.card_eq_zero.mp (show (T∩M).card=0 by omega)
    let f := fun B : Finset α => B∪T
    have hi : Set.InjOn f (↑Z : Set (Finset α)) := by
      intro B hB C hC h
      have h' := congrArg (fun D : Finset α=>D∩M) h
      simp only [f,Finset.union_inter_distrib_right,he,Finset.union_empty,
        Finset.inter_eq_left.mpr (hsub B hB),Finset.inter_eq_left.mpr (hsub C hC)] at h'
      exact h'
    have hin : Z.image f ⊆ H := by
      intro D hD
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hD
      exact hjoin T hT B hB
    have hcard := Finset.card_le_card hin
    rw [Finset.card_image_of_injOn hi] at hcard
    have hs : (∑ D∈Z.image f,(D∩M).card) ≤ ∑ D∈H,(D∩M).card := Finset.sum_le_sum_of_subset hin
    rw [Finset.sum_image hi] at hs
    have hr' : ∀ B∈Z,(3:ℕ)+(if M=B then M.card-3 else 0) ≤ (f B∩M).card + if B=∅ then 3 else 0 := by
      intro B hB
      by_cases ht : M=B
      · subst B
        unfold f
        rw [Finset.inter_eq_right.mpr Finset.subset_union_left]
        split_ifs <;> omega
      rw [if_neg ht,add_zero]
      by_cases h : B=∅
      · rw [if_pos h];omega
      rw [if_neg h, add_zero]
      exact (hr B hB h).trans (Finset.card_le_card
        (Finset.subset_inter (Finset.subset_union_left : B⊆B∪T) (hsub B hB)))
    have hrank := Finset.sum_le_sum hr'
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos htop,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos h0,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hrank
    rcases hw with ⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩ <;> omega
  by_cases h3 : ∀ T∈H,3≤(T∩M).card
  ·   by_cases h350 : w=350
      · have hb : b=0 ∧ 7≤M.card ∧ 20≤Z.card ∧ H.card≤10 := by omega
        by_cases h4 : ∀ T∈H,4≤(T∩M).card
        · have h : (∑ _T∈H,(4:ℕ)) ≤ ∑ T∈H,(T∩M).card := Finset.sum_le_sum h4
          rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
          rw [h350];omega
        push_neg at h4
        obtain ⟨T,hT,ht⟩ := h4
        have h3' : (T∩M).card=3 := by have := h3 T hT;omega
        let P := fun S : Finset α => Z.filter (fun B=>B∪T=S)
        have hp : (∑ S∈H,(P S).card)=Z.card :=
          (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
        have hu := hjoin T hT M htop
        have hpay : ∀ S∈H, (P S).card+12+(if M∪T=S then 8 else 0) ≤
            4*(S∩M).card+(if T=S then 2 else 0) := by
          intro S hS
          obtain ⟨h8',h⟩ := Eight51.count h3' hsub hr (h3 S hS)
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
        rw [h350]
        omega
      obtain ⟨T,hT⟩ := hn
      have hu := hjoin T hT M htop
      have hh : ∀ S∈H, 3+(if M∪T=S then M.card-3 else 0) ≤ (S∩M).card := by
        intro S hs
        by_cases he : M∪T=S
        · rw [if_pos he,←he,Finset.inter_eq_right.mpr Finset.subset_union_left];omega
        rw [if_neg he,add_zero]
        exact h3 S hs
      have h := Finset.sum_le_sum hh
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
        Finset.sum_ite_eq,if_pos hu] at h
      rcases hw with ⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩ <;> omega
  let K := H.filter (fun S=>3≤(S∩M).card)
  by_cases h2 : ∀ T∈H,2≤(T∩M).card
  · push_neg at h3
    obtain ⟨T,hT,ht⟩ := h3
    have ht2 : (T∩M).card=2 := by have := h2 T hT; omega
    have hu := hjoin T hT M htop
    let P := fun S : Finset α=>Z.filter (fun B=>B∪T=S)
    have hp : (∑ S∈H,(P S).card)=Z.card :=
      (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
    have hf : ∀ S∈H,(P S).card + 4 + (if 3≤(S∩M).card then 1 else 0) +
          (if M∪T=S then 2*M.card-9 else 0) ≤
        2*(S∩M).card+(if T=S then 1 else 0) := by
      intro S hS
      obtain ⟨h4,hp3,hp2⟩ := Small51.preimages (S:=S) ht2.le hsub hr
      change (P S).card ≤ 2^(T∩M).card at h4
      change (S∩M).card≤3 → (P S).card≤1 at hp3
      change (S∩M).card≤2 → T≠S → (P S).card=0 at hp2
      rw [ht2] at h4
      by_cases he : M∪T=S
      · rw [if_pos he,←he,Finset.inter_eq_right.mpr Finset.subset_union_left]
        rw [←he] at h4
        split_ifs <;> omega
      have h4' : (S∩M).card=4 → (P S).card≤3 := Stronger51.four_preimages ht2 hsub hr
      have := h2 S hS
      rw [if_neg he]
      by_cases hTS : T=S
      · rw [if_pos hTS]; split <;> omega
      have hpp : (S∩M).card≤2 → (P S).card=0 := fun h=>hp2 h hTS
      rw [if_neg hTS]; split <;> omega
    have hs := Finset.sum_le_sum hf
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,if_pos hu,if_pos hT,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_boole,hp] at hs
    have h4 : Z.card≤4*K.card+1 := by
      have him : Z.image (fun B => B∪T) ⊆ insert T K := by
        intro S hS
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hS
        by_cases he : B=∅
        · simp [he]
        have hss : B ⊆ (B∪T) ∩ M := Finset.subset_inter Finset.subset_union_left (hsub B hB)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨hjoin T hT B hB,(hr B hB he).trans (Finset.card_le_card hss)⟩))
      have hcard := (Finset.card_le_card him).trans (Finset.card_insert_le _ _)
      by_contra! h
      exact (not_lt_of_ge (small_join_rank_bound_v50 h0 hsub hr (t:=K.card) (by omega)
        (T:=T) (by omega))) ht
    unfold K at h4
    rcases hw with ⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩ <;> omega
  push_neg at h2
  obtain ⟨T,hT,ht⟩ := h2
  have ht1 : (T∩M).card=1 := by have := h1 T hT; omega
  have hu := hjoin T hT M htop
  let P := fun S : Finset α=>Z.filter (fun B=>B∪T=S)
  have hp : (∑ S∈H,(P S).card)=Z.card :=
    (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
  have hf : ∀ S∈H,(P S).card + 1 + (if 3≤(S∩M).card then 1 else 0) +
        (if M∪T=S then M.card-4 else 0) ≤
      (S∩M).card+(if T=S then 1 else 0) := by
    intro S hS
    obtain ⟨h4,hp3,hp2⟩ := Small51.preimages (S:=S) (T:=T) (by omega) hsub hr
    change (P S).card ≤ 2^(T∩M).card at h4
    change (S∩M).card≤3 → (P S).card≤1 at hp3
    change (S∩M).card≤2 → T≠S → (P S).card=0 at hp2
    rw [ht1] at h4
    by_cases he : M∪T=S
    · rw [if_pos he,←he,Finset.inter_eq_right.mpr Finset.subset_union_left]
      rw [←he] at h4
      split_ifs <;> omega
    have := h1 S hS
    rw [if_neg he]
    by_cases hTS : T=S
    · rw [if_pos hTS]; split <;> omega
    have hpp : (S∩M).card≤2 → (P S).card=0 := fun h=>hp2 h hTS
    rw [if_neg hTS]; split <;> omega
  have hs := Finset.sum_le_sum hf
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hu,if_pos hT,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_boole,hp] at hs
  have h4 : Z.card≤2*K.card+1 := by
    have him : Z.image (fun B => B∪T) ⊆ insert T K := by
      intro S hS
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hS
      by_cases he : B=∅
      · simp [he]
      have hss : B ⊆ (B∪T) ∩ M := Finset.subset_inter Finset.subset_union_left (hsub B hB)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hjoin T hT B hB,(hr B hB he).trans (Finset.card_le_card hss)⟩))
    have hcard := (Finset.card_le_card him).trans (Finset.card_insert_le _ _)
    by_cases hv : Z.card≤2*K.card+1
    · exact hv
    have h : 2*K.card+2≤Z.card := by omega
    exfalso
    exact (not_lt_of_ge (double_join_rank_v51 h0 hsub hr (t:=K.card) h
      (T:=T) (by omega))) ht
  unfold K at h4
  rcases hw with ⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩ <;> omega

theorem balance {Y Z : Family α} {J M : Finset α} {w b : ℕ}
    (hm : 5≤M.card) (h0 : ∅∈Z) (htop : M∈Z)
    (hsub : ∀ B∈Z,B⊆M) (hr : ∀ B∈Z,B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y, ∀ B∈Z, B∪T∈Y ∧ (B∪T)∩J=T∩J)
    (hcap : ∀ T∈Y,Case w b M.card Z.card (Y.filter (fun D=>D∩J=T∩J)).card) :
    w*Y.card + (Y.image (fun T=>T∩J)).card*b ≤ 100*∑ T∈Y,(T∩M).card := by
  let proj := fun T : Finset α => T ∩ J
  let I := Y.image proj
  have hproj : ∀ T∈Y, proj T ∈ I := fun _ h => Finset.mem_image_of_mem proj h
  have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), w) + b ≤
      100*∑ T∈Y.filter (fun D=>proj D=S),(T∩M).card := by
    intro S hS
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
    apply fibre hm h0 htop hsub hr _ (hcap X hX)
    · exact ⟨X,Finset.mem_filter.mpr ⟨hX,rfl⟩⟩
    intro T ht B hb
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmem,heq⟩ := hjoin T hy B hb
    exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to hproj,←Finset.mul_sum,Finset.sum_fiberwise_of_maps_to hproj,
      Finset.sum_const_nat (m := w) (fun _ _=>rfl),Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm Y.card] at hall
  exact hall
#print axioms balance
end Frankl78.Wide54
