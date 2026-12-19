import Frankl78.EightFibreV51
import Frankl78.StrongFibreV51
namespace Frankl78.Eight53
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3000000

theorem improved_fibre {Y Z : Family α} {M : Finset α}
    (hm : 6≤M.card) {e : ℕ} (he : e≤4)
    (hz : 4*Y.card+4*e≤Z.card+13) (h24 : 21≤Z.card)
    (_hl : Y.card≤11 ∨ Y.card≤12 ∧ 34≤Z.card) (h0 : ∅∈Z) (htop : M∈Z)
    (hsub : ∀ B∈Z,B⊆M) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y)  (hne : Y.Nonempty) :
    4*Y.card + M.card+e ≤ (∑ T∈Y,(T∩M).card) + 8 := by
  classical
  have hcY := Finset.card_pos.mpr hne
  have h2 : ∀ T∈Y,2≤(T∩M).card := by
    intro T hT
    apply double_join_rank_v51 h0 hsub hr (t:=Y.card-1) (by omega)
    apply le_trans _ (show Y.card ≤ Y.card-1+1 by omega)
    apply Finset.card_le_card
    intro S hS
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hS
    exact hjoin T hT B hB
  by_cases h3 : ¬∀ T∈Y,3≤(T∩M).card
  · push_neg at h3
    let K := Y.filter (fun S=>3≤(S∩M).card)
    obtain ⟨T,hT,ht⟩ := h3
    have ht2 : (T∩M).card=2 := by have := h2 T hT; omega
    have hu := hjoin T hT M htop
    let P := fun S : Finset α=>Z.filter (fun B=>B∪T=S)
    have hp : (∑ S∈Y,(P S).card)=Z.card :=
      (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
    have hf : ∀ S∈Y,(P S).card + 4 + (if 3≤(S∩M).card then 1 else 0) +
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
      exact (not_lt_of_ge (small_join_rank_bound_v50 h0 hsub hr (t:=K.card) h
        (T:=T) (by omega))) ht
    unfold K at h4
    have hK : K.card < Y.card := by
      have hs' : K⊆Y := Finset.filter_subset _ _
      have hT' : T ∉ K := fun h=>not_lt_of_ge (Finset.mem_filter.mp h).2 ht
      exact Finset.card_lt_card ⟨hs',fun h=>hT' (h hT)⟩
    unfold K at hK
    omega
  have hlo := Classical.byContradiction h3
  by_cases h4 : ∀ T∈Y,4≤(T∩M).card
  · obtain ⟨T,hT⟩ := hne
    have hu := hjoin T hT M htop
    have h : (∑ S∈Y, (4+(if M∪T=S then M.card-4 else 0))) ≤ ∑ S∈Y,(S∩M).card := by
      apply Finset.sum_le_sum
      intro S hS
      by_cases he : M∪T=S
      · rw [if_pos he,←he,Finset.inter_eq_right.mpr Finset.subset_union_left];omega
      rw [if_neg he,add_zero]
      exact h4 S hS
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
      Finset.sum_ite_eq,if_pos hu] at h
    omega
  push_neg at h4
  obtain ⟨T,hT,h3⟩ := h4
  have ht : (T∩M).card=3 := by have := hlo T hT;omega
  let P := fun S : Finset α => Z.filter (fun B=>B∪T=S)
  have hp : (∑ S∈Y,(P S).card)=Z.card :=
    (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
  have hu := hjoin T hT M htop
  have hpay : ∀ S∈Y, (P S).card+12+(if M∪T=S then 4*(M.card-5) else 0) ≤
      4*(S∩M).card+(if T=S then 2 else 0) := by
    intro S hS
    obtain ⟨h8',h⟩ := Eight51.count ht hsub hr (hlo S hS)
    by_cases he : M∪T=S
    · change (P S).card≤8 at h8'
      have heq : S∩M=M := by rw [←he,Finset.inter_eq_right.mpr Finset.subset_union_left]
      rw [if_pos he,heq];omega
    rw [if_neg he,add_zero]
    exact h
  have h := Finset.sum_le_sum hpay
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,
    if_pos hT,if_pos hu,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hp] at h
  omega

theorem short {Y Z : Family α} {M : Finset α}
    (hm : 6≤M.card) {q : ℕ} (hz : (q=33 ∧ 21≤Z.card ∧ Y.card≤9) ∨ (q=36 ∧ 23≤Z.card ∧ Y.card≤8) ∨ (q=35 ∧ 24≤Z.card ∧ Y.card≤9)) (h0 : ∅∈Z) (htop : M∈Z)
    (hsub : ∀ B∈Z,B⊆M) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y)  (hne : Y.Nonempty) :
    q*Y.card + 10*(M.card-4) ≤ 10*(∑ T∈Y,(T∩M).card) := by
  classical
  have hcY := Finset.card_pos.mpr hne
  have h2 : ∀ T∈Y,2≤(T∩M).card := by
    intro T hT
    apply double_join_rank_v51 h0 hsub hr (t:=Y.card-1) (by omega)
    apply le_trans _ (show Y.card ≤ Y.card-1+1 by omega)
    apply Finset.card_le_card
    intro S hS
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hS
    exact hjoin T hT B hB
  by_cases h3 : ¬∀ T∈Y,3≤(T∩M).card
  · push_neg at h3
    let K := Y.filter (fun S=>3≤(S∩M).card)
    obtain ⟨T,hT,ht⟩ := h3
    have ht2 : (T∩M).card=2 := by have := h2 T hT; omega
    have hu := hjoin T hT M htop
    let P := fun S : Finset α=>Z.filter (fun B=>B∪T=S)
    have hp : (∑ S∈Y,(P S).card)=Z.card :=
      (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
    have hf : ∀ S∈Y,(P S).card + 4 + (if 3≤(S∩M).card then 1 else 0) +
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
      exact (not_lt_of_ge (small_join_rank_bound_v50 h0 hsub hr (t:=K.card) h
        (T:=T) (by omega))) ht
    unfold K at h4
    have hK : K.card < Y.card := by
      have hs' : K⊆Y := Finset.filter_subset _ _
      have hT' : T ∉ K := fun h=>not_lt_of_ge (Finset.mem_filter.mp h).2 ht
      exact Finset.card_lt_card ⟨hs',fun h=>hT' (h hT)⟩
    unfold K at hK
    rcases hz with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have hlo := Classical.byContradiction h3
  by_cases h4 : ∀ T∈Y,4≤(T∩M).card
  · obtain ⟨T,hT⟩ := hne
    have hu := hjoin T hT M htop
    have h : (∑ S∈Y, (4+(if M∪T=S then M.card-4 else 0))) ≤ ∑ S∈Y,(S∩M).card := by
      apply Finset.sum_le_sum
      intro S hS
      by_cases he : M∪T=S
      · rw [if_pos he,←he,Finset.inter_eq_right.mpr Finset.subset_union_left];omega
      rw [if_neg he,add_zero]
      exact h4 S hS
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
      Finset.sum_ite_eq,if_pos hu] at h
    rcases hz with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  push_neg at h4
  obtain ⟨T,hT,h3⟩ := h4
  have ht : (T∩M).card=3 := by have := hlo T hT;omega
  let P := fun S : Finset α => Z.filter (fun B=>B∪T=S)
  have hp : (∑ S∈Y,(P S).card)=Z.card :=
    (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
  have hu := hjoin T hT M htop
  have hpay : ∀ S∈Y, (P S).card+12+(if M∪T=S then 4*(M.card-5) else 0) ≤
      4*(S∩M).card+(if T=S then 2 else 0) := by
    intro S hS
    obtain ⟨h8',h⟩ := Eight51.count ht hsub hr (hlo S hS)
    by_cases he : M∪T=S
    · change (P S).card≤8 at h8'
      have heq : S∩M=M := by rw [←he,Finset.inter_eq_right.mpr Finset.subset_union_left]
      rw [if_pos he,heq];omega
    rw [if_neg he,add_zero]
    exact h
  have h := Finset.sum_le_sum hpay
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,
    if_pos hT,if_pos hu,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hp] at h
  rcases hz with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

#print axioms improved_fibre
#print axioms short
end Frankl78.Eight53
