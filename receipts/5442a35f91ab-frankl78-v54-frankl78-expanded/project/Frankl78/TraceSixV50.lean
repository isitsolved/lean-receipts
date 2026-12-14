import Frankl78.SingletonBudgetV50
import Frankl78.TailRankV50

/-! When the empty trace on common labels is large, a small nonempty
trace fibre forces at least three varying labels per row. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

theorem small_join_rank_bound_v50 {Z : Family α} {T V : Finset α}
    (h0 : ∅ ∈ Z) (hsub : ∀ B ∈ Z, B ⊆ V)
    (hr : ∀ B ∈ Z, B≠∅ → 3≤B.card) {t : ℕ} (hs : 4*t+2 ≤ Z.card)
    (hcap : (Z.image (fun B => B ∪ T)).card ≤ t+1) :
    3 ≤ (T ∩ V).card := by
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
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show X.card ≤ 2 by unfold X; omega))
  omega

theorem trace_join_capacity_bound_v50 {A Z : Family α} {J : Finset α} {Q : α → Finset α}
    (hU : UC A) (hQ : ∀ i∈J, Threshold A i (Q i))
    {t : ℕ} (hc : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hg : (fullTrace A J).card ≤ t+1)
    (hz : ∀ B∈Z, B∈A ∧ ¬(B∩J).Nonempty)
    {T : Finset α} (ht : T∈A) (hne : (T∩J).Nonempty) :
    (Z.image (fun B => B ∪ T)).card ≤ t+1 := by
  by_cases hfull : J ⊆ T
  · refine (Finset.card_le_card ?_).trans hg
    intro B hb
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_filter.mpr ⟨hU C (hz C hC).1 T ht,Finset.Subset.trans hfull Finset.subset_union_right⟩
  obtain ⟨q,hq,hqt⟩ := Finset.not_subset.mp hfull
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hxt,hxj⟩ := Finset.mem_inter.mp hx
  let P := properUnselected A J Q
  let S := (selected J Q).filter (fun C => ∀ i ∈ J, i ∈ C ↔ i ∈ T)
  have hS : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro B hb C hh
    obtain ⟨hB,hbt⟩ := Finset.mem_filter.mp hb
    obtain ⟨hC,hct⟩ := Finset.mem_filter.mp hh
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hC
    exact Finset.Subset.antisymm
      ((hQ j hj).2.2 _ (hQ i hi).1 (fun h=>(hQ j hj).2.1 ((hct j hj).mpr ((hbt j hj).mp h))))
      ((hQ i hi).2.2 _ (hQ j hj).1 (fun h=>(hQ i hi).2.1 ((hbt i hi).mpr ((hct i hi).mp h))))
  have sub : Z.image (fun B => B ∪ T) ⊆ S ∪ column P x := by
    intro U hu
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hu
    have hb := hz B hB
    have hrow := hU B hb.1 T ht
    have hq' : q ∉ B ∪ T := fun he => hb.2 ⟨q,Finset.mem_inter.mpr
      ⟨(Finset.mem_union.mp he).resolve_right hqt,hq⟩⟩
    have hx' : x ∈ B ∪ T := Finset.mem_union_right _ hxt
    by_cases hs : B∪T ∈ selected J Q
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,?_⟩)
      intro i hi
      exact ⟨fun h => (Finset.mem_union.mp h).resolve_left
        (fun hh=>hb.2 ⟨i,Finset.mem_inter.mpr ⟨hh,hi⟩⟩),Finset.mem_union_right _⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hrow,⟨x,Finset.mem_inter.mpr ⟨hx',hxj⟩⟩,fun h=>hq' (h hq),hs⟩,hx'⟩))
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hf : (column P x).card ≤ t := hc x hxj
  omega

theorem small_join_rank_v50 {Z : Family α} {T V : Finset α}
    (h0 : ∅ ∈ Z) (hsub : ∀ B ∈ Z, B ⊆ V)
    (hr : ∀ B ∈ Z, B≠∅ → 3≤B.card) (hs : 20 ≤ Z.card)
    (hcap : (Z.image (fun B => B ∪ T)).card ≤ 5) :
    3 ≤ (T ∩ V).card :=
  small_join_rank_bound_v50 h0 hsub hr (t:=4) (by omega) hcap

theorem trace_join_capacity_v50 {A Z : Family α} {J : Finset α} {Q : α → Finset α}
    (hU : UC A) (hQ : ∀ i∈J, Threshold A i (Q i))
    (hc : ∀ i∈J, freq (properUnselected A J Q) i ≤ 4)
    (hg : (fullTrace A J).card ≤ 5)
    (hz : ∀ B∈Z, B∈A ∧ ¬(B∩J).Nonempty)
    {T : Finset α} (ht : T∈A) (hne : (T∩J).Nonempty) :
    (Z.image (fun B => B ∪ T)).card ≤ 5 :=
  trace_join_capacity_bound_v50 hU hQ hc hg hz ht hne
end Frankl78
