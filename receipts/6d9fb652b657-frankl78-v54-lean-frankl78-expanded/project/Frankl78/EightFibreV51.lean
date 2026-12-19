import Frankl78.SmallFibreV51
import Frankl78.MissingCapV51

/-! A small nonempty trace fibre absorbing sufficiently many empty-trace
rows has a rank budget of four per row, with a bonus for its top.
The only potentially low rank is three. In that case we count the
preimages of the map sending each empty-trace row to its join with
a fixed row of rank three. -/
namespace Frankl78.Eight51
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3000000

theorem count {Z : Family α} {T S M : Finset α}
    (ht : (T∩M).card=3) (hsub : ∀ B∈Z,B⊆M)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hs : 3≤(S∩M).card) :
    let P := Z.filter (fun B=>B∪T=S)
    P.card ≤ 8 ∧ P.card + 12 ≤ 4*(S∩M).card + (if T=S then 2 else 0) := by
  let P := Z.filter (fun B=>B∪T=S)
  let U := S∩M
  let X := T∩M
  have hX : X.card=3 := ht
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
  have h8 : P.card ≤ 8 := by
    have h : P.card ≤ X.powerset.card := Finset.card_le_card_of_injOn (fun B=>U\B)
      (fun B hb=>Finset.mem_powerset.mpr (hor B hb).2.2) hi
    rw [Finset.card_powerset,hX] at h
    exact h
  change P.card ≤ 8 ∧ P.card + 12 ≤ 4*U.card + (if T=S then 2 else 0)
  refine ⟨h8,?_⟩
  change 3≤U.card at hs
  by_cases h3 : U.card=3
  · by_cases hp : P.Nonempty
    · obtain ⟨B,hB⟩ := hp
      have hTS := (hor B hB).2.1
      have hXU : X ⊆ U := Finset.inter_subset_inter hTS (Finset.Subset.refl _)
      have hXeq : X = U := Finset.eq_of_subset_of_card_le hXU (by omega)
      have hUT : U⊆T := hXeq ▸ (show X⊆T from Finset.inter_subset_left)
      have hBT := Finset.Subset.trans (hor B hB).1 hUT
      have hEq := (Finset.mem_filter.mp hB).2
      rw [Finset.union_eq_right.mpr hBT] at hEq
      have hsub' : P ⊆ {∅,U} := by
        intro C hc
        by_cases h : C=∅
        · exact Finset.mem_insert.mpr (Or.inl h)
        have hC := hr C (Finset.mem_filter.mp hc).1 h
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (Finset.eq_of_subset_of_card_le (hor C hc).1 (by omega))))
      have h2 := (Finset.card_le_card hsub').trans (Finset.card_insert_le _ _)
      rw [Finset.card_singleton] at h2
      rw [if_pos hEq]; omega
    have hz := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hp)
    omega
  by_cases h4 : U.card=4
  · have h : P.card ≤ (insert ∅ (X.powersetCard 1)).card := by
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
    omega
  omega

theorem fibre {Y Z : Family α} {M : Finset α}
    (hm : 6≤M.card) {e : ℕ} (he : e≤2) (hz : 4*Y.card+4*e≤Z.card+4) (h24 : 24≤Z.card) (h0 : ∅∈Z) (htop : M∈Z)
    (hsub : ∀ B∈Z,B⊆M) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y)  (hne : Y.Nonempty) :
    4*Y.card + (M.card-6+e) ≤ ∑ T∈Y,(T∩M).card := by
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
    have hf : ∀ S∈Y,(P S).card + 6 + 2*(if 3≤(S∩M).card then 1 else 0) +
          (if M∪T=S then 3*(M.card-4) else 0) ≤
        3*(S∩M).card+(if T=S then 1 else 0) := by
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
    have h : (∑ S∈Y, (4+(if M∪T=S then M.card-6+e else 0))) ≤ ∑ S∈Y,(S∩M).card := by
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
    obtain ⟨h8',h⟩ := count ht hsub hr (hlo S hS)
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

#print axioms fibre
end Frankl78.Eight51
