import Frankl78.SmallFibreV51
namespace Frankl78.Stronger51
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3000000

theorem four_preimages {Z : Family α} {T S M : Finset α}
    (ht : (T∩M).card=2) (hsub : ∀ B∈Z,B⊆M)
    (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (h4 : (S∩M).card=4) :
    (Z.filter (fun B=>B∪T=S)).card≤3 := by
  let P := Z.filter (fun B=>B∪T=S)
  let U := S∩M
  let X := T∩M
  have hX : X.card=2 := ht
  have hor : ∀ B∈P, B⊆U ∧ T⊆S ∧ U\B⊆X := by
    intro B hb
    obtain ⟨hB,he⟩ := Finset.mem_filter.mp hb
    refine ⟨Finset.subset_inter (he ▸ (Finset.subset_union_left : B⊆B∪T)) (hsub B hB),
      he ▸ (Finset.subset_union_right : T⊆B∪T),?_⟩
    intro x hx
    obtain ⟨hxU,hxB⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxS,hxM⟩ := Finset.mem_inter.mp hxU
    rw [←he] at hxS
    exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hxS).resolve_left hxB,hxM⟩
  have hi : Set.InjOn (fun B=>U\B) (↑P : Set (Finset α)) := by
    intro B hB C hC he
    change U\B=U\C at he
    have hbu := (hor B hB).1
    have hcu := (hor C hC).1
    ext x
    have hx := congrArg (fun D : Finset α=>x∈D) he
    simp only [Finset.mem_sdiff] at hx
    constructor
    · intro hb
      by_contra hn
      exact (Iff.of_eq hx).mpr ⟨hbu hb,hn⟩ |>.2 hb
    · intro hc
      by_contra hn
      exact (Iff.of_eq hx).mp ⟨hcu hc,hn⟩ |>.2 hc
  have h4 : U.card=4 := h4
  have h : P.card ≤ (insert ∅ (X.powersetCard 1)).card := by
    apply Finset.card_le_card_of_injOn (fun B=>U\B) _ hi
    intro B hb
    have hne : B≠∅ := by
      intro he
      have h := (Finset.mem_filter.mp hb).2
      rw [he,Finset.empty_union] at h
      have heq : X=U := by unfold X U; rw [h]
      rw [heq] at hX
      omega
    have hcard := hr B (Finset.mem_filter.mp hb).1 hne
    have hdiff := Finset.card_sdiff_add_card_eq_card (hor B hb).1
    by_cases h0 : (U\B).card=0
    · exact Finset.mem_insert.mpr (Or.inl (Finset.card_eq_zero.mp h0))
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_powersetCard.mpr
      ⟨(hor B hb).2.2,by change (U\B).card=1;omega⟩))
  have hc := h.trans (Finset.card_insert_le _ _)
  rw [Finset.card_powersetCard,Nat.choose_one_right,hX] at hc
  exact hc

def Case (w b m z h : ℕ) : Prop :=
  (5≤m ∧ 12≤z ∧ h≤11 ∧ w=20 ∧ b=30) ∨
  (6≤m ∧ 12≤z ∧ h≤11 ∧ w=24 ∧ b=36) ∨
  (6≤m ∧ 14≤z ∧ h≤11 ∧ w=29 ∧ b=0) ∨
  (7≤m ∧ 18≤z ∧ h≤10 ∧ w=34 ∧ b=0) ∨
  (7≤m ∧ 30≤z ∧ h≤12 ∧ w=32 ∧ b=0) ∨
  (6≤m ∧ 18≤z ∧ (h≤10 ∨ 30≤z ∧ h≤12) ∧ w=30 ∧ b=0)

theorem fibre {H Z : Family α} {M : Finset α} {w b : ℕ}
    (hm : 5≤M.card) (h0 : ∅∈Z) (htop : M∈Z)
    (hsub : ∀ B∈Z,B⊆M) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hjoin : ∀ T∈H,∀ B∈Z,B∪T∈H)
    (hw : Case w b M.card Z.card H.card) :
    H.Nonempty →
    (∑ _T∈H, w) + b ≤ 10 * ∑ T∈H,(T∩M).card := by
  intro hn
  have hpos := Finset.card_pos.mpr hn
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  unfold Case at hw
  have h1 : ∀ T∈H,1≤(T∩M).card := by
    intro T hT
    by_contra! h0'
    have he := Finset.card_eq_zero.mp (show (T∩M).card=0 by omega)
    have hle : Z.card≤H.card := by
      apply Finset.card_le_card_of_injOn (fun B=>B∪T) (hjoin T hT)
      intro B hB C hC h
      have h' := congrArg (fun D : Finset α=>D∩M) h
      simp only [Finset.union_inter_distrib_right,he,Finset.union_empty,
        Finset.inter_eq_left.mpr (hsub B hB),Finset.inter_eq_left.mpr (hsub C hC)] at h'
      exact h'
    omega
  by_cases h3 : ∀ T∈H,3≤(T∩M).card
  ·   obtain ⟨T,hT⟩ := hn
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
      rcases hw with ⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩ <;> omega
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
      have h4' : (S∩M).card=4 → (P S).card≤3 := four_preimages ht2 hsub hr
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
    rcases hw with ⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩ <;> omega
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
    by_contra! h
    exact (not_lt_of_ge (double_join_rank_v51 h0 hsub hr (t:=K.card) h
      (T:=T) (by omega))) ht
  unfold K at h4
  rcases hw with ⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩ <;> omega

theorem balance {Y Z : Family α} {J M : Finset α} {w b : ℕ}
    (hm : 5≤M.card) (h0 : ∅∈Z) (htop : M∈Z)
    (hsub : ∀ B∈Z,B⊆M) (hr : ∀ B∈Z,B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y, ∀ B∈Z, B∪T∈Y ∧ (B∪T)∩J=T∩J)
    (hcap : ∀ T∈Y,Case w b M.card Z.card (Y.filter (fun D=>D∩J=T∩J)).card) :
    w*Y.card + (Y.image (fun T=>T∩J)).card*b ≤ 10*∑ T∈Y,(T∩M).card := by
  let proj := fun T : Finset α => T ∩ J
  let I := Y.image proj
  have hproj : ∀ T∈Y, proj T ∈ I := fun _ h => Finset.mem_image_of_mem proj h
  have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), w) + b ≤
      10*∑ T∈Y.filter (fun D=>proj D=S),(T∩M).card := by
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
end Frankl78.Stronger51
