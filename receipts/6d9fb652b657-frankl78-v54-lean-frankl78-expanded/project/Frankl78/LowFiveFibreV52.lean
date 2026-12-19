import Frankl78.SmallFibreV51
import Frankl78.Low73V51

namespace Frankl78.Low52
variable {α : Type*} [DecidableEq α] {F : Family α} {V : Finset α}
set_option maxHeartbeats 3000000

def block (F : Family α) (V : Finset α) := F.filter (fun T=>T⊆V)

theorem block_top (R : Root F) (hv : V.card=5) (hz : 9≤(block F V).card) :
    V ∈ block F V := by
  let Z := block F V
  have he : (∅ : Finset α)∈Z := Finset.mem_filter.mpr ⟨R.emptyMember,Finset.empty_subset _⟩
  have hUC : UC Z := by
    intro A ha B hb
    obtain ⟨ha,has⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hbs⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 _ ha _ hb,Finset.union_subset has hbs⟩
  obtain ⟨U,hu,_,hU⟩ := exists_join_bound hUC ∅ he Z (fun _ h=>h)
  suffices U=V by
    change V∈Z
    rw [← this];exact hu
  apply Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hu).2
  by_contra! h
  change U.card < V.card at h
  have h4 : U.card≤4 := by omega
  have ht : Z⊆insert ∅ (U.powersetCard 3 ∪ U.powersetCard 4) := by
    intro T ht
    by_cases h0 : T=∅
    · exact Finset.mem_insert.mpr (Or.inl h0)
    have hlo := root_nonempty_rank_three R (Finset.mem_filter.mp ht).1 h0
    have hhi := Finset.card_le_card (hU _ ht)
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    simp only [Finset.mem_powersetCard]
    by_cases ha : T.card=3
    · exact Or.inl ⟨hU _ ht,ha⟩
    exact Or.inr ⟨hU _ ht,by omega⟩
  have h1 := (Finset.card_le_card ht).trans (Finset.card_insert_le _ _)
  have h2 := Finset.card_union_le (U.powersetCard 3) (U.powersetCard 4)
  rw [Finset.card_powersetCard,Finset.card_powersetCard] at h2
  change 9≤Z.card at hz
  have h3 := h1.trans (Nat.add_le_add_right h2 1)
  interval_cases U.card <;> norm_num [Nat.choose] at h3 <;> omega

theorem block_rank (R : Root F) (hv : V.card=5) (hz : 9≤(block F V).card) :
    4*(block F V).card ≤ (∑ T∈block F V,(T∩V).card)+8 := by
  let Z := block F V
  let C := (crownTriplesV22 F).filter (fun T=>T⊆V)
  have hc : C.card * (V.card-3) ≤ V.card.choose 4 * 2 :=
    triple_four_incidence_v49 (fun _ h=>no_three_in_four_v49 R h) V
  rw [hv] at hc
  norm_num [Nat.choose] at hc
  have h3 : (Z.filter (fun T=>T.card=3)).card≤C.card := by
    apply Finset.card_le_card
    intro T ht
    obtain ⟨hz,h3⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,hv⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf,h3⟩,hv⟩
  have he : ∅∈Z := Finset.mem_filter.mpr ⟨R.emptyMember,Finset.empty_subset _⟩
  have hv' : V∈Z := block_top R hv hz
  have hh : (∑ T∈Z, (4+(if V=T then 1 else 0) : ℕ)) ≤
      ∑ T∈Z, ((T∩V).card+(if (∅:Finset α)=T then 4 else 0)+(if T.card=3 then 1 else 0) : ℕ) := by
    apply Finset.sum_le_sum
    intro T ht
    rw [Finset.inter_eq_left.mpr (Finset.mem_filter.mp ht).2]
    by_cases h0 : T=∅
    · have hvn : V≠∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
      simp [h0,hvn]
    have := root_nonempty_rank_three R (Finset.mem_filter.mp ht).1 h0
    by_cases hT : V=T
    · rw [←hT]; simp [hv]
    rw [if_neg hT]
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_boole,
    Finset.sum_ite_eq,if_pos hv',if_pos he] at hh
  have hpos : 1≤(Z.filter (fun T=>V=T)).card := Finset.card_pos.mpr ⟨V,Finset.mem_filter.mpr ⟨hv',rfl⟩⟩
  change 4*Z.card ≤ (∑ T∈Z,(T∩V).card)+8
  omega

theorem absorb_five {K Z : Family α}
    (hv : V.card=5) (hz : 9≤Z.card) (h0 : ∅∈Z) (htop : V∈Z)
    (hsub : ∀ T∈Z,T⊆V) (hr : ∀ T∈Z,T≠∅→3≤T.card)
    (hK : ∀ T∈K,T⊆V) (hV : V∈K)
    (hjoin : ∀ T∈K,∀ B∈Z,B∪T∈K) :
    2*K.card + 3 ≤ ∑ T∈K,T.card := by
  let H := Z.erase ∅
  have hcard : H.card+1=Z.card := Finset.card_erase_add_one h0
  have h1 : (K.filter (fun T=>T.card=1)).card ≤ 5 := by
    have hi : K.filter (fun T=>T.card=1) ⊆ V.powersetCard 1 := by
      intro T ht
      obtain ⟨hk,h1⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_powersetCard.mpr ⟨hK T hk,h1⟩
    simpa [hv] using Finset.card_le_card hi
  let f := fun T : Finset α=> T.card-2
  have hsum : (∑ T∈K,(2+f T : ℕ)) ≤
      ∑ T∈K,(T.card + (if T.card=1 then 1 else 0) + (if (∅:Finset α)=T then 2 else 0) : ℕ) := by
    apply Finset.sum_le_sum
    intro T _
    unfold f
    simp only [show (∅:Finset α)=T ↔ T.card=0 from eq_comm.trans Finset.card_eq_zero.symm]
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_boole,
    Finset.sum_ite_eq,Nat.cast_id] at hsum
  by_cases he : ∅∈K
  · have hk : H⊆K := by
      intro T ht
      simpa using hjoin ∅ he T (Finset.mem_erase.mp ht).2
    have htv : V∈H := Finset.mem_erase.mpr
      ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)),htop⟩
    have hhi : (∑ T∈H,(1+(if V=T then 2 else 0) : ℕ)) ≤ ∑ T∈K,f T := by
      apply le_trans _ (Finset.sum_le_sum_of_subset hk)
      apply Finset.sum_le_sum
      intro T ht
      have hh := hr T (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1
      unfold f
      split
      · next h => rw [←h,hv]
      · omega
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq,
      if_pos htv,Nat.cast_id,mul_one] at hhi
    rw [if_pos he] at hsum
    omega
  rw [if_neg he] at hsum
  by_cases hnon : (K.filter (fun T=>T.card=1)).Nonempty
  · obtain ⟨T,ht⟩ := hnon
    obtain ⟨hk,hT⟩ := Finset.mem_filter.mp ht
    have ht' : (T∩V).card=1 := by rw [Finset.inter_eq_left.mpr (hK T hk),hT]
    let P := fun S : Finset α=>H.filter (fun B=>B∪T=S)
    have hp : (∑ S∈K,(P S).card)=H.card :=
      (Finset.card_eq_sum_card_fiberwise (fun B (h:B∈H)=>hjoin T hk B (Finset.mem_erase.mp h).2)).symm
    have hhi : (∑ S∈K,(P S).card) ≤ ∑ S∈K,f S := by
      apply Finset.sum_le_sum
      intro S hs
      have hu : ∀ B∈H,B⊆V := fun B hb=>hsub B (Finset.mem_erase.mp hb).2
      obtain ⟨h2,h3,_⟩ := Small51.preimages (S:=S) (show (T∩V).card≤2 by omega)
        hu (fun _ h=>hr _ (Finset.mem_erase.mp h).2)
      change (P S).card ≤ 2^(T∩V).card at h2
      change (S∩V).card≤3 → (P S).card≤1 at h3
      rw [ht'] at h2
      rw [Finset.inter_eq_left.mpr (hK _ hs)] at h3
      unfold f
      by_cases hc : (P S).Nonempty
      · obtain ⟨B,hB⟩ := hc
        obtain ⟨hb,heq⟩ := Finset.mem_filter.mp hB
        have hbs : B⊆S := by rw [← heq];exact Finset.subset_union_left
        have hlo := le_trans (hr B (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1)
          (Finset.card_le_card hbs)
        omega
      rw [Finset.not_nonempty_iff_eq_empty.mp hc]
      simp
    omega
  have hz0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnon)
  have htop' : 3≤∑ S∈K,f S := by
    have := Finset.single_le_sum (f:=f) (fun _ _=>Nat.zero_le _) hV
    simpa [f,hv] using this
  omega
end Frankl78.Low52
