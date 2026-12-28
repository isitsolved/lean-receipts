import PermSplit
import PermFamily
import PermSmall
import PermReduction

namespace Blockwise
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000

theorem count_reduction (n : ℕ) (hn : 14 ≤ n) :
    let main := 2*(n+1)*(simples (n-3)).card + 6*(n-4)*(simples (n-4)).card
    main ≤ (event n).card ∧ (event n).card ≤ main + (tailSet n).card +
      2*(n-3)*(broad (n-3)).card + 6*(n-4)*(broad (n-4)).card + 8*(event (n-3)).card := by
  intro main
  have h₁ : n+1=n-3+4 := by omega
  have h₂ : n+1=n-4+5 := by omega
  have h₃ : n+1=4+(n-3) := by omega
  have p : 0 < n-3 := by omega
  have hj : 4 ≤ n-3 := by omega
  have hr : 4 ≤ n-4 := by omega
  let A := goodFamily h₁ (by decide)
  let B := goodFamily h₂ (by decide)
  let C := goodFamily h₃ p
  let D := family h₁ (by decide) (broad (n-3)) (simples 4)
  let E := family h₂ (by decide) (broad (n-4)) (simples 5)
  let F := family h₃ p (simples 4) (event (n-3))
  have hab : Disjoint A B := goodFamily_disjoint _ _ _ _ hj hr (by decide) (by decide)
  have hac : Disjoint A C := goodFamily_disjoint _ _ _ _ hj (by decide) hj (by omega)
  have hbc : Disjoint B C := goodFamily_disjoint _ _ _ _ hr (by decide) hj (by omega)
  have card : (A ∪ B ∪ C).card = main := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hac,hbc⟩),card_union_of_disjoint hab]
    dsimp only [A,B,C,main]
    rw [goodFamily_card h₁ _ hj (by decide),goodFamily_card h₂ _ hr (by decide),
        goodFamily_card h₃ _ (by decide) hj,simples4,simples5]
    rw [show n+1=n-3+4 by omega]
    ring
  have lo : A ∪ B ∪ C ⊆ event n := union_subset
    (union_subset (goodFamily_sub _ _ hj (by decide)) (goodFamily_sub _ _ hr (by decide)))
      (goodFamily_sub _ _ (by decide) hj)
  have hi : event n ⊆ A ∪ B ∪ C ∪ tailSet n ∪ D ∪ E ∪ F := by
    intro π he
    obtain ⟨j,k,size,hk,τ,i,α,hj',hk',hτ,hα,rfl⟩ := split_event he
    simp only [mem_union]
    rcases (show k=4 ∨ k=5 ∨ (6 ≤ k ∧ k ≤ n-4) ∨ k=n-3 by omega) with hc|hc|hc|hc
    · subst k
      have hj₀ : j=n-3 := by omega
      subst j
      have ha := mem_simples.mpr (short_simple hα (by decide))
      rcases hτ with h|h
      · exact .inl (.inl (.inl (.inl (.inl (.inl ((fam_mem h₁ hk _ _).mpr
          ⟨τ,i,α,mem_simples.mpr h,ha,rfl⟩))))))
      · exact .inl (.inl (.inr ((fam_mem h₁ hk _ _).mpr ⟨τ,i,α,h.2,ha,rfl⟩)))
    · subst k
      have hj₀ : j=n-4 := by omega
      subst j
      have ha := mem_simples.mpr (short_simple hα (by decide))
      rcases hτ with h|h
      · exact .inl (.inl (.inl (.inl (.inl (.inr ((fam_mem h₂ hk _ _).mpr
          ⟨τ,i,α,mem_simples.mpr h,ha,rfl⟩))))))
      · exact .inl (.inr ((fam_mem h₂ hk _ _).mpr ⟨τ,i,α,h.2,ha,rfl⟩))
    · have ha := band_mem (show i.val+k ≤ n by omega) (show (τ i).val+k ≤ n by omega)
        (blow_band size hk τ i α)
      exact .inl (.inl (.inl (.inr (mem_biUnion.mpr ⟨k,mem_Icc.mpr hc,ha⟩))))
    · subst k
      have hj₀ : j=4 := by omega
      subst j
      have ht := mem_simples.mpr (hτ.resolve_right (by intro h;omega))
      by_cases ha : Simple α
      · exact .inl (.inl (.inl (.inl (.inr ((fam_mem h₃ hk _ _).mpr
          ⟨τ,i,α,ht,mem_simples.mpr ha,rfl⟩)))))
      · exact .inr ((fam_mem h₃ hk _ _).mpr
          ⟨τ,i,α,ht,mem_filter.mpr ⟨mem_univ _,hα,ha⟩,rfl⟩)
  have hd : D.card ≤ 2*(n-3)*(broad (n-3)).card := by
    apply (family_bound _ _ _ _).trans_eq
    rw [simples4];ring
  have he : E.card ≤ 6*(n-4)*(broad (n-4)).card := by
    apply (family_bound _ _ _ _).trans_eq
    rw [simples5];ring
  have hf : F.card ≤ 8*(event (n-3)).card := by
    apply (family_bound _ _ _ _).trans_eq
    rw [simples4]
  refine ⟨card.ge.trans (card_le_card lo), (card_le_card hi).trans ?_⟩
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ hf)
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ he)
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ hd)
  exact (card_union_le _ _).trans (Nat.add_le_add card.le le_rfl)


end
end Blockwise
#print axioms Blockwise.count_reduction

