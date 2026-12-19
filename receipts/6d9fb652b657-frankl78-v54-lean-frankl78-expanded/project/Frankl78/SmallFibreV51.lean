import Frankl78.SixSeven67V51
namespace Frankl78.Small51
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 4200000

/-- A join of rank three with a low row has a unique possible nonempty
preimage. The other joins have at most two or four preimages. -/
theorem preimages {Z : Family α} {T S M : Finset α}
    (ht : (T∩M).card≤2) (hsub : ∀ B∈Z,B⊆M)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) :
    let P := Z.filter (fun B=>B∪T=S)
    let r := (S∩M).card
    P.card ≤ 2^(T∩M).card ∧
    (r≤3 → P.card ≤ 1) ∧ (r≤2 → T≠S → P.card=0) := by
  intro P r
  have hi : P.card ≤ (T∩M).powerset.card := by
    apply Finset.card_le_card_of_injOn (fun B=>B∩T)
    · intro B hB
      exact Finset.mem_powerset.mpr (fun x hx=>Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hx).2,hsub B (Finset.mem_filter.mp hB).1 (Finset.mem_inter.mp hx).1⟩)
    intro B hB C hC he
    have hjoin := (Finset.mem_filter.mp hB).2.trans (Finset.mem_filter.mp hC).2.symm
    ext x
    have h1 := congrArg (fun D : Finset α=>x∈D) hjoin
    have h2 := congrArg (fun D : Finset α=>x∈D) he
    simp only [Finset.mem_union,Finset.mem_inter] at h1 h2
    tauto
  rw [Finset.card_powerset] at hi
  have hab : ∀ B∈P, (B=∅ ∧ T=S) ∨ (3≤B.card ∧ B⊆S∩M) := by
    intro B hB
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hB
    by_cases h : B=∅
    · exact Or.inl ⟨h,by simpa [h] using he⟩
    exact Or.inr ⟨hr B hb h,Finset.subset_inter
      (he ▸ (Finset.subset_union_left : B ⊆ B∪T)) (hsub B hb)⟩
  refine ⟨hi,?_,?_⟩
  · intro h
    by_cases he : T=S
    · have hsub' : P⊆{∅} := by
        intro B hB
        rcases hab B hB with h'|⟨h3,hb⟩
        · exact Finset.mem_singleton.mpr h'.1
        have := Finset.card_le_card hb
        rw [←he] at this
        omega
      exact (Finset.card_le_card hsub').trans_eq (Finset.card_singleton _)
    have hsub' : P ⊆ {S∩M} := by
      intro B hB
      obtain ⟨h3,hb⟩ := (hab B hB).resolve_left (fun h=>he h.2)
      exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hb (h.trans h3))
    exact (Finset.card_le_card hsub').trans_eq (Finset.card_singleton _)
  · intro h he
    apply Finset.card_eq_zero.mpr
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨B,hB⟩
    obtain ⟨h3,hb⟩ := (hab B hB).resolve_left (fun h=>he h.2)
    exact absurd (h3.trans (Finset.card_le_card hb)) (by change ¬3≤r; omega)

/-- Lower bounds for the sum of ranks of a trace fibre in three ranges. -/
def Range (w m z h : ℕ) : Prop :=
  (w=29 ∧ 14≤z ∧ h≤10) ∨
  (w=32 ∧ 19≤z ∧ h≤11 ∧ 4*h≤z+17) ∨
  (w=34 ∧ 19≤z ∧ h≤10 ∧ 4*h≤z+17 ∧ 7≤m)

theorem fibre {H Z : Family α} {M : Finset α} {w : ℕ}
    (hm : 6≤M.card) (h0 : ∅∈Z) (htop : M∈Z)
    (hsub : ∀ B∈Z,B⊆M) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hjoin : ∀ T∈H,∀ B∈Z,B∪T∈H)
    (hw : Range w M.card Z.card H.card) :
    (∑ _T∈H, w) ≤ 10 * ∑ T∈H,(T∩M).card := by
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  unfold Range at hw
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
  · by_cases hn : H.Nonempty
    · obtain ⟨T,hT⟩ := hn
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
      rcases hw with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  let K := H.filter (fun S=>3≤(S∩M).card)
  by_cases h2 : ∀ T∈H,2≤(T∩M).card
  · push_neg at h3
    obtain ⟨T,hT,ht⟩ := h3
    have ht2 : (T∩M).card=2 := by have := h2 T hT; omega
    have hu := hjoin T hT M htop
    let P := fun S : Finset α=>Z.filter (fun B=>B∪T=S)
    have hp : (∑ S∈H,(P S).card)=Z.card :=
      (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
    have hf : ∀ S∈H,(P S).card + 6 + 2*(if 3≤(S∩M).card then 1 else 0) +
          (if M∪T=S then 3*(M.card-4) else 0) ≤
        3*(S∩M).card+(if T=S then 1 else 0) := by
      intro S hS
      obtain ⟨h4,hp3,hp2⟩ := preimages (S:=S) ht2.le hsub hr
      change (P S).card ≤ 2^(T∩M).card at h4
      change (S∩M).card≤3 → (P S).card≤1 at hp3
      change (S∩M).card≤2 → T≠S → (P S).card=0 at hp2
      rw [ht2] at h4
      by_cases he : M∪T=S
      · rw [if_pos he,←he,Finset.inter_eq_right.mpr Finset.subset_union_left]
        rw [←he] at h4
        split_ifs <;> omega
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
    rcases hw with ⟨rfl,_,_⟩|⟨rfl,_,_,_⟩|⟨rfl,_,_,_,_⟩ <;> omega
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
    obtain ⟨h4,hp3,hp2⟩ := preimages (S:=S) (T:=T) (by omega) hsub hr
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
  rcases hw with ⟨rfl,_,_⟩|⟨rfl,_,_,_⟩|⟨rfl,_,_,_,_⟩ <;> omega

theorem balance {Y Z : Family α} {J M : Finset α} {w : ℕ}
    (hm : 6≤M.card) (h0 : ∅∈Z) (htop : M∈Z)
    (hsub : ∀ B∈Z,B⊆M) (hr : ∀ B∈Z,B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y, ∀ B∈Z, B∪T∈Y ∧ (B∪T)∩J=T∩J)
    (hcap : ∀ T∈Y,Range w M.card Z.card (Y.filter (fun D=>D∩J=T∩J)).card) :
    w*Y.card ≤ 10*∑ T∈Y,(T∩M).card := by
  let proj := fun T : Finset α => T ∩ J
  let I := Y.image proj
  have hproj : ∀ T∈Y, proj T ∈ I := fun _ h => Finset.mem_image_of_mem proj h
  have hf : ∀ S∈I, (∑ _T∈Y.filter (fun D=>proj D=S), w) ≤
      10*∑ T∈Y.filter (fun D=>proj D=S),(T∩M).card := by
    intro S hS
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
    apply fibre hm h0 htop hsub hr _ (hcap X hX)
    intro T ht B hb
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmem,heq⟩ := hjoin T hy B hb
    exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_fiberwise_of_maps_to hproj,←Finset.mul_sum,Finset.sum_fiberwise_of_maps_to hproj,
      Finset.sum_const_nat (m := w) (fun _ _=>rfl),Nat.mul_comm] at hall
  exact hall
#print axioms balance
end Frankl78.Small51
